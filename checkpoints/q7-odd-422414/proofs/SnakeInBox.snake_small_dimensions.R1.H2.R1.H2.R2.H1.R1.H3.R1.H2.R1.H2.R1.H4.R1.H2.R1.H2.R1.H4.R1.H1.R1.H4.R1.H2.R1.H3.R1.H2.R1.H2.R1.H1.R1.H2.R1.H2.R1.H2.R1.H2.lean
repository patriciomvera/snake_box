import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2209567 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279043) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695688721) (lf 1008925627905638600) (lf 3359007)) (node (lf 43433863536651) (lf 33539064504349) (lf 860261) (lf 3293523)) (node (lf 32437539397643) (lf 15638012041) (lf 110016824881924623227781164) (lf 3424633)) (node (lf 3154452519) (lf 50033618214931) (lf 1135043461982617780) (lf 10469810204))) (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 7718002739) (lf 15101288605) (lf 3440943)) (node (lf 792713258540826760) (lf 1515697) (lf 1908841) (lf 3408225)) (node (lf 10478020867438799962124) (lf 129206375243915) (lf 70926084186161) (lf 3473791)) (node (lf 15637749927) (lf 7852433491) (lf 2072701) (lf 14630469667))) (node (node (node (lf 1138699) (lf 128657893703776) (lf 1138699) (lf 1138699)) (lf 12685058227) (lf 1135030266031079580) (lf 3309881)) (node (lf 14161240211) (lf 14228750536) (lf 136905372803273) (lf 3228009)) (node (lf 1318945) (lf 1679501) (lf 1666395641519816754) (lf 126453501706256)) (node (lf 90068884478223274941366282) (lf 12617996332616565440534) (lf 8658067569) (lf 475182))) (node (node (node (lf 15944059559947) (lf 131957099724906) (lf 15944059559947) (lf 15944059559947)) (lf 3825541145) (lf 12986944728738332016672) (lf 3260741)) (node (lf 188423) (lf 127007486173319) (lf 130307900137643) (lf 3441009)) (node (lf 417827) (lf 62127843434573) (lf 68727597867093) (lf 827416)) (node (lf 12684992653) (lf 48934106505241) (lf 3482023) (lf 14630469690)))) (node (node (node (node (lf 1204363) (lf 119860592590926) (lf 1204363) (lf 1204363)) (lf 132503030833297) (lf 50033349713947) (lf 3490079)) (node (lf 5301985295) (lf 68723570860061) (lf 57731273482279) (lf 3424599)) (node (lf 6107127827) (lf 58829174317131) (lf 139104127639757) (lf 3187075)) (node (lf 6912532487) (lf 102158438002440724053245970) (lf 13872528070710125199416) (lf 133051376877596))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 98968060313746) (lf 14698520733) (lf 3178801)) (node (lf 1204243) (lf 12685025441) (lf 66527500755017) (lf 3539297)) (node (lf 2214813719) (lf 129207314768011) (lf 13577380161132188794928) (lf 9663873040)) (node (lf 12416524425) (lf 1745107) (lf 14020102025498824900668) (lf 1335397))) (node (node (node (lf 2885902347) (lf 138553498501216) (lf 2885902347) (lf 2885902347)) (lf 16443220149) (lf 6510338135) (lf 3473723)) (node (lf 29139004497941) (lf 56630687948871) (lf 1080992019110232232) (lf 3391851)) (node (lf 2214797329) (lf 43435743043599) (lf 134706483716275) (lf 136349106503696)) (node (lf 4094009387) (lf 118761685926086) (lf 8657969249) (lf 14630469678))) (node (node (node (lf 86321394720907) (lf 133057014022256) (lf 86321394720907) (lf 86321394720907)) (lf 16711622837) (lf 15101272225) (lf 3211591)) (node (lf 14362534034) (lf 1035945575462789254) (lf 129758144315562) (lf 3539313)) (node (lf 1466531) (lf 62128917192783) (lf 112434676557187076642734132) (lf 16241279000)) (node (lf 26941189349391) (lf 66526426865689) (lf 3424519) (lf 15704342586)))) (node (node (node (node (lf 1105927) (lf 128656685744206) (lf 1105927) (lf 1105927)) (lf 16174686353) (lf 12765570287405265141786) (lf 3260709)) (node (lf 113259295359110) (lf 16980091061) (lf 1612345298024710182) (lf 3359067)) (node (lf 50031738707979) (lf 58829174300683) (lf 132507057627309) (lf 3416479)) (node (lf 3288670247) (lf 133605361361107) (lf 136905641238713) (lf 1335342))) (node (node (node (lf 13355901063) (lf 126458467762266) (lf 13355901063) (lf 13355901063)) (lf 3825639475) (lf 16980385997) (lf 3359031)) (node (lf 5570256915) (lf 614467) (lf 108807751456828358694338600) (lf 3342691)) (node (lf 6375563279) (lf 1679437) (lf 132506990739632) (lf 9664053264)) (node (lf 32438747504683) (lf 2007253) (lf 16980549869) (lf 16107044899))) (node (node (node (lf 13624254603) (lf 16241279077) (lf 13624254603) (lf 13624254603)) (lf 3422871575) (lf 6376087631) (lf 3277117)) (node (lf 1677910035) (lf 98530627489893313900199942) (lf 59930565173323) (lf 3539307)) (node (lf 53328528777241) (lf 12322848423038629232654) (lf 1099011914909499570) (lf 1335320)) (node (lf 7315267629) (lf 118761685827734) (lf 3195139) (lf 15704342574))) (node (node (node (lf 918828892453707914) (lf 138554706460786) (lf 918828892453707914) (lf 918828892453707914)) (lf 33539064487963) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 84628054252200188107210772) (lf 7047028807) (lf 68727060930667) (lf 3539315)) (node (lf 827433) (lf 62128917192777) (lf 139104664576213) (lf 10940022812)) (node (lf 1360113478899417102) (lf 66526426767385) (lf 3326221) (lf 16912449594)))) (node (node (node (node (lf 4764852231) (lf 138552290541646) (lf 4764852231) (lf 4764852231)) (lf 7717953587) (lf 120410617757850) (lf 3309863)) (node (lf 82209907429036952849072136) (lf 1135011022027194524) (lf 127558852821158) (lf 3490139)) (node (lf 1286173) (lf 120410416455883) (lf 1135039063399170220) (lf 3359103)) (node (lf 7046832169) (lf 981902380739747986) (lf 136905574121656) (lf 13825064995))) (node (node (node (lf 110510650499207) (lf 136354072559706) (lf 110510650499207) (lf 110510650499207)) (lf 4094107701) (lf 16980222109) (lf 3506487)) (node (lf 10403111059) (lf 11953940565911115726914) (lf 132506789404841) (lf 3457383)) (node (lf 1288081172622163990) (lf 1679563) (lf 1990771) (lf 117657408552976)) (node (lf 58827831894059) (lf 47834326425623) (lf 139104597409980) (lf 16643981347))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 170427658059798) (lf 778319) (lf 3547567)) (node (lf 5838675991) (lf 127007486189767) (lf 1630362445917470762) (lf 3342701)) (node (lf 15100813469) (lf 13893189774) (lf 66528306159701) (lf 13825064984)) (node (lf 11611234445) (lf 48934106603545) (lf 3326211) (lf 16912449582))) (node (node (lf 5301739535) (lf 1414163272303001626) (lf 128658297348258) (lf 3490127)) (node (lf 3959660571) (lf 15638012103) (lf 68727060930637) (lf 3342709)) (node (lf 1482921) (lf 63227757764691) (lf 139104933028021) (lf 113260167282716)) (node (lf 26941189365777) (lf 136904298930391) (lf 3375389) (lf 15033172035))))) (node (node (node (node (node (lf 1138823) (lf 16643981379) (lf 1138823) (lf 1138823)) (lf 11216124826914660876304) (lf 1117012018962530504) (lf 3408159)) (node (lf 3154239495) (lf 68723570860085) (lf 893029) (lf 3342675)) (node (lf 50029725442059) (lf 1044953874296258696) (lf 139104396091627) (lf 3449251)) (node (lf 6912548903) (lf 63227757748243) (lf 2039929) (lf 126454307012636))) (node (node (node (lf 10134560903) (lf 128657222615126) (lf 10134560903) (lf 10134560903)) (lf 7717937171) (lf 16980336853) (lf 3457327)) (node (lf 792721505079378060) (lf 1515681) (lf 66528037642343) (lf 3473761)) (node (lf 10537312397) (lf 129207314800843) (lf 70926084153393) (lf 3506559)) (node (lf 12416589993) (lf 7852466261) (lf 70926889558077) (lf 14631067738))) (node (node (node (lf 1812062219) (lf 131956428636256) (lf 1812062219) (lf 1812062219)) (lf 16443154611) (lf 1135026967093543068) (lf 3359035)) (node (lf 14161436819) (lf 1630279) (lf 136905372803241) (lf 3309929)) (node (lf 2214830105) (lf 1695823) (lf 1666395641519685682) (lf 128652524994576)) (node (lf 94569476931722) (lf 119311441748167) (lf 8658067553) (lf 548910))) (node (node (node (lf 24740957921293) (lf 133056611369066) (lf 24740957921293) (lf 24740957921293)) (lf 8120639529) (lf 12987084341976450662432) (lf 3293509)) (node (lf 5838659591) (lf 127008023044231) (lf 129758144512202) (lf 3457393)) (node (lf 811043) (lf 44535523155985) (lf 68727597867061) (lf 15435874328)) (node (lf 15906349229) (lf 66526426882073) (lf 3514795) (lf 15033172026)))) (node (node (node (node (lf 1335435) (lf 123159127523406) (lf 1335435) (lf 1335435)) (lf 11879653521) (lf 1558297154224275530) (lf 3522847)) (node (lf 113809185431691) (lf 11658900734477227950124) (lf 1612345848116297798) (lf 3473751)) (node (lf 3959644171) (lf 58829040082955) (lf 139104127639725) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 102158438020455122562727954) (lf 13872528070710125068344) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 133052988022946) (lf 16980336797) (lf 3211569)) (node (lf 1812127763) (lf 12416589985) (lf 66527500754985) (lf 3162467)) (node (lf 2214813711) (lf 981897982156300426) (lf 13577380161131920359472) (lf 85771570872336)) (node (lf 15637881001) (lf 16443416787) (lf 1711438235534524476) (lf 15436374118))) (node (node (node (lf 5033385995) (lf 15435874405) (lf 5033385995) (lf 5033385995)) (lf 9002857885867424759956) (lf 6510338127) (lf 3506491)) (node (lf 46731190542357) (lf 47834057990151) (lf 1117020816129196200) (lf 3441003)) (node (lf 6509830169) (lf 12322848423588720623686) (lf 134156727894226) (lf 138548129792016)) (node (lf 3020251149) (lf 972895731106496662) (lf 14167680481138641338464) (lf 15033172014))) (node (node (node (lf 112709673787531) (lf 136355548954736) (lf 112709673787531) (lf 112709673787531)) (lf 16711622825) (lf 15101264032) (lf 3342663)) (node (lf 14362534022) (lf 1646665) (lf 1062978719843958954) (lf 3359091)) (node (lf 1859747) (lf 53331750412305) (lf 139104933028083) (lf 16643981336)) (node (lf 26941189316623) (lf 66526963769417) (lf 3391755) (lf 16107044922)))) (node (node (node (node (lf 2617319431) (lf 131955220676686) (lf 2617319431) (lf 2617319431)) (lf 1080961228892078224) (lf 14698569931) (lf 3309861)) (node (lf 1187857) (lf 12684992669) (lf 128108608643271) (lf 3391835)) (node (lf 120407060603027) (lf 99739700883462732043010058) (lf 139104127393965) (lf 3441021)) (node (lf 3825541159) (lf 133605361377491) (lf 136905641107641) (lf 475171))) (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 4094074931) (lf 15101173917) (lf 3408183)) (node (lf 5570453523) (lf 680003) (lf 108807751488355205353373736) (lf 3359079)) (node (lf 6375530511) (lf 5436448843) (lf 16175169712) (lf 9664151568)) (node (lf 58827026571307) (lf 1745045) (lf 139104664527037) (lf 16107462768))) (node (node (node (lf 10403045515) (lf 16643981413) (lf 10403045515) (lf 10403045515)) (lf 170428060811302) (lf 778331) (lf 3309885)) (node (lf 1677910023) (lf 98531217785703672605851654) (lf 59930564976683) (lf 3178861)) (node (lf 53328528744465) (lf 113813078204559) (lf 133605831098546) (lf 376856)) (node (lf 7315365933) (lf 118211594469526) (lf 3227907) (lf 16107044910))) (node (node (node (lf 1171471) (lf 138555109113976) (lf 1171471) (lf 1171471)) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3359055)) (node (lf 84628054252200188107210760) (lf 5973352521) (lf 62129722712109) (lf 3228021)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 139104664576181) (lf 10469359644)) (node (lf 1360113478899384334) (lf 123709622509781) (lf 3457297) (lf 13825065027)))) (node (node (node (node (lf 2617434119) (lf 119861129461846) (lf 2617434119) (lf 2617434119)) (lf 63225878454323) (lf 15101288661) (lf 3326251)) (node (lf 88520417992841) (lf 1548473) (lf 1044962122311188646) (lf 3539291)) (node (lf 33537319477275) (lf 129206509478091) (lf 1974385) (lf 3383707)) (node (lf 7046897705) (lf 1089990970819895442) (lf 136905573990584) (lf 13825761358))) (node (node (node (lf 110512261177481) (lf 138553095848026) (lf 110512261177481) (lf 110512261177481)) (lf 7852204085) (lf 1135030266031145164) (lf 3522871)) (node (lf 12013723795) (lf 1679561) (lf 136904835915977) (lf 3506535)) (node (lf 1288081172622163982) (lf 15906480331) (lf 64329148555347) (lf 119856431841296)) (node (lf 58827026554891) (lf 12617996333166656897094) (lf 1056863) (lf 16644333688))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 1515577) (lf 1843297) (lf 3178821)) (node (lf 188435) (lf 127008023060679) (lf 1630362445917274154) (lf 3285391)) (node (lf 15100813457) (lf 13893157006) (lf 66528306159669) (lf 14362001432)) (node (lf 15906218155) (lf 53332287348809) (lf 3350935) (lf 548922))) (node (node (lf 43433863553039) (lf 1414163272302936090) (lf 133056343859362) (lf 3539279)) (node (lf 6107144219) (lf 13490512009) (lf 68727060930605) (lf 3252619)) (node (lf 1482925) (lf 63228026200147) (lf 136905641074869) (lf 117658213859356)) (node (lf 62125695688749) (lf 136903762043081) (lf 3391773) (lf 15435874371))))) (node (node (node (node (node (lf 1204359) (lf 16912449603) (lf 1204359) (lf 1204359)) (lf 11879686289) (lf 1117015867454554312) (lf 3440927)) (node (lf 5301723143) (lf 33539064438813) (lf 958565) (lf 3359063)) (node (lf 50031738724379) (lf 1663051) (lf 132507057873101) (lf 3506553)) (node (lf 3154436103) (lf 63228026183699) (lf 66528306077785) (lf 128653330300956))) (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 92487031319405306755432466) (lf 14698586269) (lf 3506479)) (node (lf 792721505079378056) (lf 1450145) (lf 62129454243913) (lf 3490145)) (node (lf 12684861581) (lf 120410416439435) (lf 13577380161132188991568) (lf 3539327)) (node (lf 11879653513) (lf 5973385237) (lf 68727329366077) (lf 15033172003))) (node (node (node (lf 2885804043) (lf 133055940280416) (lf 2885804043) (lf 2885804043)) (lf 12685090997) (lf 1135030265628426396) (lf 3391803)) (node (lf 7748434236364146507923) (lf 47834058006599) (lf 132506789159081) (lf 3342697)) (node (lf 2214830097) (lf 44535523139655) (lf 1666395090623021106) (lf 131951059927056)) (node (lf 1417261) (lf 119311441748119) (lf 8658034801) (lf 13825065006))) (node (node (node (lf 9887797121270329483274) (lf 136355146301546) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8120639513) (lf 12987084341976450596896) (lf 3342661)) (node (lf 712727) (lf 963883583378350214) (lf 129758144512170) (lf 3482023)) (node (lf 1368227) (lf 53331750412361) (lf 112434528969722038816768052) (lf 15704342552)) (node (lf 15906218125) (lf 66526963769429) (lf 3547567) (lf 827450)))) (node (node (node (node (lf 1335443) (lf 13825253454) (lf 1335443) (lf 1335443)) (lf 16174686377) (lf 1558297154224275482) (lf 3178789)) (node (lf 113809185431687) (lf 11658900734476825231388) (lf 1612345848116297766) (lf 3490135)) (node (lf 6107127819) (lf 58829979639883) (lf 139104396091597) (lf 3375485)) (node (lf 92370185240710) (lf 120410953392339) (lf 13872528070709319761976) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 123159932829786) (lf 13355835527) (lf 13355835527)) (lf 133052920774802) (lf 16980386005) (lf 3244337)) (node (lf 5570224147) (lf 103366442483872) (lf 66528037642313) (lf 3228003)) (node (lf 2214780943) (lf 1053955576194228362) (lf 132507057856689) (lf 9663963152)) (node (lf 15637749897) (lf 1777877) (lf 1711438235534458940) (lf 15704342563))) (node (node (node (lf 80396297311661228071944203) (lf 15704342629) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 3825623079) (lf 794719) (lf 3522875)) (node (lf 116560313360530) (lf 56630151012359) (lf 1117024664621220008) (lf 3457387)) (node (lf 6509830161) (lf 12322848423588720623630) (lf 134156727894194) (lf 10469212184)) (node (lf 7315234859) (lf 118761685926038) (lf 3162371) (lf 827438))) (node (node (node (lf 95118293082253) (lf 138554572243056) (lf 95118293082253) (lf 95118293082253)) (lf 136351858458792) (lf 1859683) (lf 3162443)) (node (lf 31338296188951) (lf 5436416071) (lf 129207784521898) (lf 3391859)) (node (lf 368681) (lf 62127843434513) (lf 136905641320661) (lf 16912449560)) (node (lf 25841409253391) (lf 53332287234073) (lf 3457291) (lf 16241279034)))) (node (node (node (node (lf 1543626759) (lf 133054732320846) (lf 1543626759) (lf 1543626759)) (lf 1466419) (lf 14698504347) (lf 3326245)) (node (lf 44533509398537) (lf 16980091053) (lf 128108608413863) (lf 3440987)) (node (lf 120407060603019) (lf 99740291179273090748661770) (lf 1080994218401956012) (lf 3473789)) (node (lf 7046766631) (lf 120410953375891) (lf 136904835801273) (lf 1335354))) (node (node (node (lf 13745036271623) (lf 131956025983066) (lf 13745036271623) (lf 13745036271623)) (lf 3557187605) (lf 16980385949) (lf 3424567)) (node (lf 10134659219) (lf 811075) (lf 136905372803303) (lf 3408231)) (node (lf 1288047087359016974) (lf 7315497035) (lf 16175136944) (lf 9664225296)) (node (lf 58827831877675) (lf 1761367) (lf 16980549821) (lf 16241279011))) (node (node (node (lf 11476787339) (lf 16912449637) (lf 11476787339) (lf 11476787339)) (lf 170428060811286) (lf 6376054863) (lf 3326269)) (node (lf 204823) (lf 98531217821732469624815622) (lf 58830516477995) (lf 3244397)) (node (lf 10805813393) (lf 13893189830) (lf 2007157) (lf 475160)) (node (lf 11879686315) (lf 1777753) (lf 3260675) (lf 16241279022))) (node (node (lf 25839664226315) (lf 32439015923739) (lf 106994141370980030466244642) (lf 3440975)) (node (lf 1269787) (lf 7047094345) (lf 68726792478797) (lf 3277173)) (node (lf 1384611) (lf 1728595) (lf 134706483601589) (lf 10469457948)) (node (lf 1360112928808026126) (lf 136903762043093) (lf 3522833) (lf 14362001475)))) (node (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (lf 63225475784723) (lf 15101288653) (lf 3359023)) (node (lf 97317584773263) (lf 1548465) (lf 127558852591782) (lf 3318163)) (node (lf 33537051025421) (lf 113813212455051) (lf 62129722695761) (lf 3408255)) (node (lf 11879653543) (lf 1744981) (lf 136904768684216) (lf 14362001443))) (node (node (node (lf 92368641532038) (lf 15033213024) (lf 92368641532038) (lf 92368641532038)) (lf 7852236853) (lf 1008926177527169180) (lf 3178809)) (node (lf 14161207443) (lf 1745097) (lf 136904835915945) (lf 3539303)) (node (lf 1288081172622131214) (lf 13758980237) (lf 64329148424243) (lf 123154966773776)) (node (lf 58827831861259) (lf 12617996333166656897046) (lf 25636634718) (lf 16912449571))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 3825639449) (lf 53332287299617) (lf 3195205)) (node (lf 5838659603) (lf 127008023109831) (lf 1630361895557480490) (lf 3375473)) (node (lf 319523) (lf 113813011087502) (lf 68727329415253) (lf 14630469656)) (node (lf 12685025453) (lf 66526963769431) (lf 3416479) (lf 13825065018))) (node (node (lf 3154239499) (lf 1414162721943142426) (lf 133056612294818) (lf 3162451)) (node (lf 32437539397651) (lf 15638143177) (lf 110016382146554406048989228) (lf 3375481)) (node (lf 98967590600866) (lf 63227623530515) (lf 1117027414004367540) (lf 119857237147676)) (node (lf 26941189333009) (lf 136904298930389) (lf 3490077) (lf 15704342595))))) (node (node (node (node (node (lf 1335431) (lf 117661569302606) (lf 1335431) (lf 1335431)) (lf 16174686381) (lf 1794139) (lf 3473695)) (node (lf 43433863536647) (lf 68723570860077) (lf 1892455) (lf 3408215)) (node (lf 3959644179) (lf 50033081294923) (lf 132507057873069) (lf 3539321)) (node (lf 6912598055) (lf 102157552558725185994768402) (lf 13872528070710125199448) (lf 131951865233436))) (node (node (node (lf 13355786375) (lf 133055269191766) (lf 13355786375) (lf 13355786375)) (lf 133602810945683) (lf 16980336845) (lf 3522863)) (node (lf 792721505079361672) (lf 12685090993) (lf 62129454243881) (lf 3514795)) (node (lf 6936696433977169445004) (lf 129206509461643) (lf 13577380161132188991536) (lf 3244417)) (node (lf 15637815465) (lf 14564368595) (lf 1711438235534524524) (lf 15033720928))) (node (node (node (lf 5033287691) (lf 136354475212896) (lf 5033287691) (lf 5033287691)) (lf 16443187381) (lf 6510338139) (lf 3440955)) (node (lf 15944596496403) (lf 56630151028807) (lf 136904835670185) (lf 3359083)) (node (lf 6509830173) (lf 44535523139599) (lf 134706483716307) (lf 133050571571216)) (node (lf 3288703019) (lf 118211661586583) (lf 8658034785) (lf 14362001454))) (node (node (node (lf 9887797121271134789642) (lf 138554169589866) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11511308765289616048152) (lf 106390194929471083827036192) (lf 3162439)) (node (lf 10134634630) (lf 1035941177416278150) (lf 1062978719843958954) (lf 3506545)) (node (lf 1400995) (lf 62127843434569) (lf 112434676543674628493180980) (lf 16107044888)) (node (lf 26941189349415) (lf 53332287332377) (lf 3383707) (lf 15435874362)))) (node (node (node (node (lf 89070240874630) (lf 126457662455886) (lf 89070240874630) (lf 89070240874630)) (lf 132503030800529) (lf 1558297154224209946) (lf 3227941)) (node (lf 79174434898054) (lf 12685058205) (lf 1612345848116068390) (lf 3539287)) (node (lf 6107389979) (lf 50033081278475) (lf 139104396091565) (lf 3391869)) (node (lf 1384489) (lf 133605092925651) (lf 136905641238745) (lf 376867))) (node (node (node (lf 11208417415) (lf 14630559834) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 15101239453) (lf 3309875)) (node (lf 3422773267) (lf 581699) (lf 66528037642281) (lf 3309923)) (node (lf 1812127759) (lf 1053962173263995018) (lf 16175169768) (lf 10939924496)) (node (lf 1400875) (lf 16443449557) (lf 1711436585663037500) (lf 15704809578))) (node (node (node (lf 9597722763) (lf 16107044965) (lf 9597722763) (lf 9597722763)) (lf 3825623063) (lf 6376087639) (lf 3178813)) (node (lf 1237015) (lf 56630687883271) (lf 1925227) (lf 3506539)) (node (lf 18143888220177) (lf 12322848423588720590862) (lf 134156727763122) (lf 286744)) (node (lf 4094042157) (lf 972895731106496662) (lf 3187075) (lf 15435874350))) (node (node (node (lf 112710479126669) (lf 136355683172466) (lf 112710479126669) (lf 112710479126669)) (lf 33539064487979) (lf 63229100089443) (lf 3244363)) (node (lf 48932092846089) (lf 5973286983) (lf 1941613) (lf 3424627)) (node (lf 434217) (lf 62128917192781) (lf 136905641320629) (lf 10469269532)) (node (lf 1360113478899417126) (lf 66526963769369) (lf 3244301) (lf 16643981370)))) (node (node (node (node (lf 2617368583) (lf 136353267253326) (lf 2617368583) (lf 2617368583)) (lf 3959857203) (lf 120410684874907) (lf 3211559)) (node (lf 82209907429036952849072140) (lf 16980091037) (lf 127558852821190) (lf 3473755)) (node (lf 85772310036618) (lf 99740291233316286277107722) (lf 1135037413930401964) (lf 3539325)) (node (lf 3825606697) (lf 133605092909203) (lf 136905574121688) (lf 1335363))) (node (node (node (lf 40133852274697) (lf 133055537627226) (lf 40133852274697) (lf 40133852274697)) (lf 7852171315) (lf 16980287645) (lf 3473719)) (node (lf 14161191059) (lf 630857) (lf 132506789404873) (lf 3424615)) (node (lf 10551960966120767406094) (lf 7315529805) (lf 132506990739632) (lf 113259361976336)) (node (lf 32438747488267) (lf 48934106587207) (lf 16980484285) (lf 16241680498))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 170428060712982) (lf 778327) (lf 3350935)) (node (lf 5838675991) (lf 118211393167559) (lf 1630362445917470794) (lf 3309933)) (node (lf 123705863938193) (lf 113813011087502) (lf 68727597867123) (lf 548888)) (node (lf 12684992683) (lf 53332287348821) (lf 3293443) (lf 16643981358))) (node (node (lf 3154255887) (lf 1414163272303001642) (lf 133606435250403) (lf 3457359)) (node (lf 1946378259) (lf 14564270279) (lf 68726792478765) (lf 3309941)) (node (lf 1417385) (lf 50033618231379) (lf 139104933028053) (lf 10469531676)) (node (lf 1450033) (lf 123709622509769) (lf 3424537) (lf 14630469699)))) (node (node (node (node (lf 79187223900077411688054791) (lf 14362124374) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3959840787) (lf 16980386011) (lf 3408175)) (node (lf 720655664502898824) (lf 1548449) (lf 127008761233574) (lf 3375457)) (node (lf 10478020867438799962132) (lf 129207314784459) (lf 62129722695729) (lf 3441023)) (node (lf 12416524455) (lf 5973385299) (lf 1121530463204868280) (lf 14362632278))) (node (node (node (lf 109962438189190) (lf 126458870415456) (lf 109962438189190) (lf 109962438189190)) (lf 12416622771) (lf 1135030266031145116) (lf 3277113)) (node (lf 12013756563) (lf 1745101) (lf 128108608430249) (lf 3178857)) (node (lf 1288081172219478030) (lf 1941709) (lf 1666395641519816786) (lf 9664503824)) (node (lf 90067113590792198824411146) (lf 12617996333166656798742) (lf 8658067577) (lf 16912769148))) (node (node (node (lf 7453250302387237781643) (lf 138553901154406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8120639541) (lf 12987084341976450662480) (lf 3227973)) (node (lf 5838659603) (lf 118211393151111) (lf 130307900334283) (lf 3408241)) (node (lf 352291) (lf 53331750412365) (lf 68727329415221) (lf 15033171992)) (node (lf 15906250925) (lf 53332287348761) (lf 3449251) (lf 14362001466))) (node (node (lf 5301723147) (lf 1548349) (lf 827491) (lf 3277139)) (node (lf 50029725442067) (lf 14564270217) (lf 110016824868412175078228012) (lf 3408249)) (node (lf 1368103) (lf 63228026216531) (lf 1135041812513849524) (lf 123155772080156)) (node (lf 62125695688745) (lf 136904298930377) (lf 3522845) (lf 16107044931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2a43ac3930791 0x13fa43bc73d0402 0x112c1a548798906 0x1dc0f8487b86d2) (w 0x1ace38d86b290fb 0x188243fc71b0c01 0x220e35b88818e06 0x221641f84a3108d)) (q (w 0x21ac42183ef0ecd 0x22260878138910f 0x1c02445c055011d 0x43c3f1488d8e06) (w 0x224623b8496911f 0x161a30ec71b0c39 0x43c3f348938946 0x21fc34f48959062))) (q (q (w 0x16f244cc13d112f 0x1bf244dc5e70e32 0x1c6c34f489d8e36 0x228638d8718913f) (w 0x119c451c5bd0d3e 0x229e35986fc914b 0x1ae2321c71b0c85 0x22ae24888a98bc2)) (q (w 0x16f4450c8a10df9 0x18c2457c893115b 0xfbc3ad489d913a 0x22ce0d084cc9163) (w 0x182a45ac02906b5 0x22e609d88b78bca 0x13fc32f86fb0da9 0x61c0f744ff8572)))) (q (q (q (w 0x22f62a384e29177 0x1d7a30ec61d0db9 0x1c8c2de48bf87c6 0x16f42f287249183) (w 0x1b94303460b8c16 0xb0c1ad48c38c46 0x231e087813a918b 0x232622684531059)) (q (w 0x1602465c1b903e1 0xa0c2d448cd848e 0x4ea467c5bf0ac6 0x35409e48d19186) (w 0x8fc11448d38296 0x235e281852e91ab 0x1df43bc83230f09 0x236e2b5854e91b3))) (q (q (w 0x1a922f3c5e70e19 0x1b9433b48dd8d4e 0x19e2470c72111bf 0x177c31a46798d4e) (w 0x18062f386008bbf 0x3a471c89708c9 0x1a42472c113022a 0x239e34f86918e36)) (q (w 0x1912474c5e30c95 0x23b630188eb8e22 0x3a474c8e90d31 0x1a4438647a38f46) (w 0x23c63d3800e91df 0x19923cac795001d 0x23ce30a82b90bb6 0x16f247ac2dd06a9))))) (q (q (q (q (w 0x10b416048f78e3e 0x178431148f98862 0x116422b880691f7 0x23fe38d863091fb) (w 0x9e2480c89d04ad 0x178c31c4903842a 0x241e3048257120b 0x1814484c7030d11)) (q (w 0x1a12486c3bf1217 0x1812342c6fd0e36 0x1b94390490f8bbe 0x7cc311c5bd0c46) (w 0x189e2f286269223 0x109c160491383e6 0x245e388870e922b 0x4da2f1c5e30c11))) (q (q (w 0x1e7c0be4137921a 0x246632d82b88f3f 0x18523dfc7bf02f9 0x166a2edc1730bb6) (w 0x23ac31946158ad6 0x247612c82791237 0x139248fc56b0a99 0x1a4c206492188ee)) (q (w 0x1c6c33945dd8bba 0x1a4a491c69f0ce7 0x249e34389258e22 0xd6a494c90f0269) (w 0xb5c1ad492b85ba 0x24be2b58596925b 0xd3c498c8df0c0d 0x209425a88209267)))) (q (q (q (w 0x170c2df8846926b 0x17142e48846926f 0x18d644086349273 0x17043b3488183e6) (w 0x115c3e3493b8eda 0xd5402b808e927b 0xce4160493f86b6 0x4f24a1c3551283)) (q (w 0x25163e3890d921a 0x1f1233ac7030ce9 0x114c40d494788b2 0x114c41c494988ae) (w 0x2536251848e9297 0x3a4a7c459102d 0x1e6c00749518f22 0x115c226881c8f37))) (q (q (w 0x2556226883e92a7 0x1134422846f1081 0x1e9e22687a692af 0x256641f85c710b9) (w 0x256e0f988c30279 0x25760ce81a10a69 0x257e3f380f90f05 0x1824391c6a70e45)) (q (w 0x2586305813c8c13 0x24e442185c710d5 0x258e17e85349273 0x1f5a4b2c5e10dc5) (w 0x13a24b3c7c707ba 0x1b1a0ebc1d703c6 0xb841ad46c78e36 0xa240dc827a92d3)))))) (q (q (q (q (q (w 0x5dc0bd826c92d7 0x1bbe38186ee92db 0x14c24b7c71b0dd5 0xb7c1ad497189de) (w 0x106419c832c92e7 0x25d60c38830865b 0x25de37687110c65 0x16322f3c5e70dd5)) (q (w 0x245c37f46eb8dfa 0x94a37fc5890b4e 0x25ee0fa89798c6a 0x17324bec63503e9) (w 0x4306897f8e12 0x6cc0dd898182e6 0x261625085889307 0x1bb24c3c3ef0b15))) (q (q (w 0x25dc12a49898e22 0x14cc42149778a82 0x26360fb85329317 0x1d7a4c7c1b903e9) (w 0xc1426b499184ca 0x173c2e680009327 0x173e48b86de8b9b 0x163236fc5570a85)) (q (w 0x187a44ec257113a 0x191632289958e22 0x265e3f781b90fad 0x3a4ccc0550385) (w 0x9f24cdc0290172 0x61c0fa499d8442 0x17962f2864c933f 0x261a326c2890ef9)))) (q (q (q (w 0x61c248498784ca 0x11ee0b5847a9343 0x18da4d1c6430e19 0xc8c1ae45e18bc2) (w 0x15402b84ec934b 0x187630e81f2934f 0x1632375c4a30dd5 0x140c27249a98946)) (q (w 0x26b62aa85409357 0x26be22684591015 0x1d624d8c8c90646 0x9943ad49b384ca) (w 0x26de226875e936b 0x24524dcc2210a89 0x1e9c00749bb8846 0x35449482548f4f))) (q (q (w 0x1c24306492984ca 0x1bb24dec1730cfa 0x11343e546ed932a 0x27062268840937f) (w 0x19244e1c6e50d99 0x17862f086b8938b 0x9e24e3c49104a6 0x6e426d49c98442)) (q (w 0x273638886c89397 0x179413b49cf8c66 0x274e25b852e93a3 0x1b2224dc17f0935) (w 0x13bc29746c9932a 0x25e60c38978932b 0x19f632d87090cf9 0x1062336c7090cd9))))) (q (q (q (q (w 0x12842c649d58646 0x276617f80a693af 0x95a4d4c5bb1351 0x13c42d649db82fe) (w 0x277e16c835a93bb 0xf3416b83f30581 0xb5c1e849e187a6 0xea416049e387ee)) (q (w 0x279e1c9841893cb 0x1ada4f4c4f10a51 0x14c1ac49eb8e06 0x27be20e82c093db) (w 0x27c6017803307a5 0xd524f9c3ad0581 0xbdc1e649f585ae 0x14cc0d384ca93ef))) (q (q (w 0xfdc16049f98a5e 0xb7c1e949fb87e6 0x27fe31a81ee93fb 0xb02500c3ff0581) (w 0x27ec1e54a0385ee 0x15fa1e5c3390826 0x28162cb859d048e 0x162a503c41b13dd)) (q (w 0x178412b4a0987c6 0x15542cb4a0b891e 0x1322507c4a1141b 0x28462cb859b0356) (w 0x95a3a8c751001d 0x25fc32d46358c6a 0xd432dc2b90002 0x3cc06580c7006e)))) (q (q (q (w 0x260201bc14f01e2 0x3a078c217043e 0x100c235417582ea 0x16624bfc2bb057e) (w 0x19144ce4a138942 0x23ce4798172933b 0x28563e284550f8d 0x1f224ffc9ff04b1)) (q (w 0xb0250bc7c7089e 0x112c3e5403b8076 0xafc2204a198f8a 0x1a9c373443f887e) (w 0x286e1c983cc8883 0xe4450ec3b10a95 0x28861918354943f 0x1f3c1648a238f8a))) (q (q (w 0x165a512c2c308ee 0x166a263c4c707f6 0xf4a513c5970356 0x225c23149f793ee) (w 0x225e4f380f50272 0x45a514c3390831 0x35c09c4a2b817e 0xa2413d4a2d88ae)) (q (w 0x28c63888602945f 0x28ce2de88a10b15 0x228c2314a358aae 0x28e6492871c946f) (w 0x170c51dc5bd0816 0xc3c32d4a3d888e 0x11dc2a54a3f860e 0x290e476827a9483))))))) (q (q (q (q (q (q (w 0xf32522c0f9145a 0x243c09e4a4787f2 0xcfc28b4a4984aa 0x293610685309497) (w 0xfa527c4f109ad 0x6a4013c02705f6 0x294625a853485f7 0x2224518ca310d25)) (q (w 0x196a529c10f081e 0xeec06e8a5586ee 0xe0452a4a57877e 0x296639085bc94ab) (w 0x297635c8a5b8dca 0x280252fc4a10a69 0x3ec2074a0187fa 0x77c5254a61861a))) (q (q (w 0x2302531c5350a5e 0x1a5a532c6990d4e 0x4e2366c6cd0dca 0xe341954a6781f2) (w 0x5143a64a698582 0x8401f4a6b8e52 0xf4a536c0a70146 0xac49f4a6f85ba)) (q (w 0x16c4f64a7186b6 0x239e473846293db 0x18262de86090275 0x1a92539c50909c5) (w 0xdc429244418882 0x3543a94a75894a 0x29e610a854e94ef 0x1a3253dc14b0ea5)))) (q (q (q (w 0x29f612a8905920a 0x95253cc55514f1 0x2a0609c8a7f921e 0x5f2541c5030fb1) (w 0x289c508823f0a0e 0x3643a94a858b36 0x16fc54187d2950f 0x242c09e4a838b8a)) (q (w 0xda4292490b877a 0x2a2e25c84989513 0xefc2de87230d19 0x2a3630588888e47) (w 0xf3a547c71d0b79 0x2a343e043cf85ce 0x2a4e1f787529523 0x1c3e38787110e39))) (q (q (w 0x2a5e2d38a958b7a 0xefa332c6650571 0xf8c3a94a99950e 0x2a7630581389537) (w 0x128c54fca5d0915 0x23542cd4aa18fa6 0x2a961e680bb1547 0x2a9e2b683f50a9e)) (q (w 0x954231889f0c61 0x854318c0d50296 0x39a44fc265088e 0x227c3a94aa98176) (w 0x227e1d8854f07aa 0x534398808b06b1 0xf3406784471522 0x227c1e680bb001e))))) (q (q (q (q (w 0x2a9c3eb83b10a9e 0x278244fc7c90f22 0x153c44f87cb1552 0x1d4a44fc2bf0762) (w 0x296c3714a9184ca 0xd5252dc5250dc7 0x153a44fc89f05d2 0xf241d78aa79552)) (q (w 0xf5454c4aab87a6 0x122c25085971533 0x1c7c38186890d6e 0xb242288aad8b7a) (w 0x1d4a557c56d0f9e 0xff45424ab187be 0x11b45574a858f96 0x1a32557c56d0a96))) (q (q (w 0x394391468d8d4e 0x2ace16484510e47 0x1c3e2de870f0b59 0x2ace3e78ab30f89) (w 0x1f1a550caa10f9d 0x227c1738aab1566 0x2abc3eb8a9b0f92 0x1f141738aab0f8e)) (q (w 0x1c9244fc7c9113e 0x16f413e8aab8bca 0x9e44d185ac955f 0x8543e08ab58512) (w 0x1e44472877301ea 0x108c1d887d90a9e 0x227e277889f0832 0xb9c05d8327001d)))) (q (q (q (w 0x1f4a472c3c9079a 0x137c50e4ab7915e 0x196431d489f913e 0x16f412a87250c77) (w 0x2aee06c82651573 0x1c3a55ec2890ee5 0xc41e64abf8512 0x99431840318792)) (q (w 0x1f2c1fa87d70ea6 0x153c10a82bf13f6 0xf542238031075e 0xafc01889fb0f96) (w 0x2b0616183548c63 0x2b0e1ac802d06a9 0x2aca562c8a308bd 0x1f2431887c71586))) (q (q (w 0x2ac43e34ab3913e 0x2b2654d87d6958f 0x2a8c5644acb8ada 0x143c88acb0a9e) (w 0xf5444f86310f8e 0xd72318c7c91566 0x27f64fe82df0052 0x154c2ba87910451)) (q (w 0x18c4559c4df0a96 0x45a318c89f000a 0x9e208bc0050006 0x109408b4ac98512) (w 0x2acc318889f0832 0x117a08bc89f000a 0x1a52318c5250882 0x962380c7010e06)))))) (q (q (q (q (q (w 0x11dc50e489f8c76 0x28043e54117822e 0x2ace3e98a110b92 0x140c3ec85c31509) (w 0x152c2a784771566 0x45c54187d70ada 0xf2208bc791057e 0xf22542c03105ce)) (q (w 0x2b0c1744ab387aa 0xfe450842e986aa 0x2b3622985bc9597 0x1c8a567c3cd0f8d) (w 0xb02568ca1107aa 0x45e08b8ad3867e 0x279256ac0e50271 0x122a08bc117067e))) (q (q (w 0x67c2ce4ad78946 0xae256cc4bd0932 0xda4562465f8cbe 0x14942e785a695b7) (w 0x126401982e495bb 0x22cc24f4adf892e 0x12d42cb48b3892e 0x2b8e087827c95c3)) (q (w 0x13a4572c05506b1 0x2ba653d8a3695cf 0x1cc4b04aeb888e 0x1192576c45d06b2) (w 0x1a7c5768aef94f6 0x111c2de87190e36 0xf541e680cf0636 0xc142744aeb95d6)))) (q (q (q (w 0x111c5624aed835e 0xf543e987c506d2 0x2b161608aeb150a 0x51c1ea8a77112d) (w 0x27b44cd89bf079a 0x225e22d879106b2 0x13a40d78a2f0f81 0x117c35286a70c96)) (q (w 0x2864542836907aa 0x1dcc3ec88970f8a 0xc7c07a84291376 0x116c56287c91452) (w 0x225e3e982c1022e 0x1f244cdc45312c1 0x11ac039841d0282 0x2a14067831b06b2))) (q (q (w 0x225c3e583f9079a 0x1a7c57748978582 0x28be2de87190e36 0x17243ec88f90f95) (w 0x37c1e04a778b82 0x62452a8a3f158b 0x1a7435784750922 0xf5c18782b90cc6)) (q (w 0x19dc22f887b07b6 0x1b9434f86890d6e 0x1c7c390871b0e06 0xda416484490e32) (w 0x2bc618d82e895d7 0x1f0c2de8aeb0f8a 0xcc426787cd0f1e 0x11243e787d30582))))) (q (q (q (q (w 0x2ac422f4af38f8e 0x1c6438d869f15eb 0x2bde1b485bd0892 0x1f2418f82e90f8a) (w 0x1f4c160844915e6 0x2bc416044498f8e 0x169c2aa8ad095e7 0x138c236848b0a3a)) (q (w 0x1c6c38682c90672 0x1c7c38186b70e32 0x1f4c53b87cf0b7a 0x2a1c1e04ad1822e) (w 0x1244252818914aa 0xc3c271846d0916 0x19dc568834b060a 0x1c0c37286890d6e))) (q (q (w 0x1f0c2de871f0e42 0xb0419887cd0f1e 0x2bcc3e282c9142a 0x1f4c53b88970f8e) (w 0x1f22252c7cf022e 0x1f2c2528677883a 0x225c16085390892 0x16f2224c7d314ee)) (q (w 0x285c3e587c515d6 0x26ec21882e90f92 0x1f0c22487d90672 0x133c29c87cd0f1e) (w 0x225c3e382c10662 0x11263e787d314ee 0x295c51f810d081d 0xefc1c0837701c6)))) (q (q (q (w 0x1c7438886930776 0x129638f87030d12 0x103a344c46d0915 0x10141e44693821e) (w 0x1c0c35b848b0586 0x111c38ec5bd0e3e 0x1f2c3eb84a30b8a 0xb0418d84e308da)) (q (w 0x5ec2c04897822e 0x3c05f81c30a9e 0x225c3e48a2900b2 0x1e4418d89fd09d2) (w 0x225e2d082c1022e 0xb1c52bc6630571 0x11b4309848b0d3a 0x158c0cb854b02e6))) (q (q (w 0x163429585550ac2 0x1c1435d86e71126 0x117c27d86a50d4e 0xda425185c50c62) (w 0x286454283d50c63 0x1f0c3e588970f8a 0xcc43e787cd0f1e 0x11243eb87d30582)) (q (w 0x1c8456686768d4b 0xb0c24586b90dca 0xc6c271835508da 0x1f3c3e984a30b8a) (w 0x2b34450858c8dcf 0x11b42a5470584ca 0x224c24585550e43 0x1c6c38186fd0d6e)))))))) (q (q (q (q (q (q (q (w 0x128c2e287190e3e 0x154c1218580912f 0x225c2de48a18a96 0x1c1244bc7d70b8a) (w 0x2b363eb84a30b8a 0x994456c8ad0b19 0x1f3c56687d295a3 0x2a141ea87530cee)) (q (w 0xb0408b86a50dce 0x2a7a352c4490fae 0x113c57987c50592 0x1f4c3eb84a30b8a) (w 0x1684450846d0f9e 0x1b9e35287c70892 0x1f1450a89670c61 0xc7c20e82e90f96))) (q (q (w 0x1f0c35286e70f92 0xcc43e787cd0f1e 0x11243eb87d30582 0x138c236871c8c63) (w 0x111c16081170636 0x101454246a58f96 0x1f5c25185c50d4a 0x23e43e787d30892)) (q (w 0x225a352c6310fb2 0xb243e387d71536 0x1f1c50b8af30f8a 0x1f644dd87c90d4a) (w 0x1f4c22487cf0c62 0x13fe0e884fe8893 0xd6429981d51331 0x28da318c31b09d2)))) (q (q (q (w 0xf5457446a58296 0x1f142288a850dcf 0xd94252471d8b86 0x1f343c787c308be) (w 0x1c6c34f85c308a2 0x65425944a58e32 0x11d40cac48b0922 0x198c34e86af0d86)) (q (w 0x12941ed83d70572 0x16f438f87030d6e 0x170c38e87c70592 0x14e43e6878f0f86) (w 0x160c28d8331099e 0x18c43e284510f9e 0x1e4408b82c10892 0x198e1fc8a84894b))) (q (q (w 0x139419081d50385 0x2a64235471989c6 0x1b9434582a50e37 0x1c64236848b0d72) (w 0x128433187c70592 0x12943e5852f0a66 0x1e4431887c508a2 0x112416087cf022e)) (q (w 0x112408b89f8894b 0x130c0be44a5894a 0xce412081d70a5e 0x27e42b5854f0b72) (w 0x45c3c884a50fb2 0x1f02252c4490582 0x7542994631821e 0x28a402c81c30d73))))) (q (q (q (q (w 0x1c6618f84e90f22 0x1f2233ec67d0571 0xb0422484a50e32 0xfd45524449822e) (w 0x284238cc791094b 0x1cc238ec56d075a 0x225e0a6871f8422 0x28dc1ea82a10b35)) (q (w 0x1c742b68533112e 0x1c7608b8407142e 0x122c4b3c4a10a5d 0x1a6635386989533) (w 0xc1413c88e9081d 0x5f43e081d7020a 0x9fc1208a270ee6 0x1e442dc83ad086e))) (q (q (w 0x1c720ebc2150ada 0x45c0eb87d90b86 0x75e3e58407142e 0x28442cd82a10a65) (w 0x45c38c81d71402 0x11242b6854f057e 0x2fc1d68aa283af 0x106c3e547198832)) (q (w 0xb2450a8aad0b86 0x1f1c38c83230f8a 0x12963e78791094a 0x1f6238ccaab0b79) (w 0x75c3e48423094a 0x15b42a5846d0a9e 0x39412a41d78892 0x129655b87ce8847)))) (q (q (q (w 0x112238ec4530f91 0xeb42244a9b8762 0x85455d8752953f 0x4143e04aa38a9e) (w 0x2a6c55187d6954b 0x9e2551c7c703ae 0x2b9c00747198e32 0xc454280bb11ca)) (q (w 0x45c3c88aa3079a 0x1e4654f8a9b0a9e 0x13a420c80591455 0x2a12472c323084a) (w 0x286450a8a2b87e6 0x2854472871c942b 0x45c54d854f0f22 0x17419547918892))) (q (q (w 0x1f4a472c4e509c6 0x1ada50ac7cf15ae 0x10b43e546758cea 0x1e442df85c70fb2) (w 0x75e22481d70fae 0x11262de8a390819 0xd2a35bc3ad08d5 0x28744a047918592)) (q (w 0x45c0eb847709c6 0x286616e83c883af 0x16f251cc4b50a5d 0x56c39848e191c2) (w 0x2a7e03c813a9537 0x24cc09d4aa381f6 0x27940eb493380f2 0x11e60b584789557)))))) (q (q (q (q (q (w 0x11f20c6c1650319 0x59c0e1447d82d6 0x8b60b4822c8387 0x8a2115c1690455) (w 0x5a446a422982d2 0x7060af81c091ab 0x159a449c5c51125 0xabc16a4567890a)) (q (w 0xc5e158831685ab 0xc4a18ac2b10629 0x120425843138562 0x12ce24084b28963) (w 0x15922b4c4850ad1 0x5841124565890a 0x14062418500844b 0xe2a27ec48309f9))) (q (q (w 0xacc1c3438b8566 0xe261598388870f 0x62a0dfc15f037d 0xabc169418b82ba) (w 0xb4615782d085a7 0x11c2239c16308e5 0x58c23a447182c6 0x234e22688d288eb)) (q (w 0x22224c3c5c7130d 0x111c207488988a6 0x2ade4da8828955b 0x260a4ccc1671331) (w 0xac451f498382be 0x2b362238a36947f 0x24ca52ac2b314a9 0xaec4a1493388b2)))) (q (q (q (w 0x24f649e894495d7 0x24a2c1491111 0x176400045d78bae 0x17462e880008bb3) (w 0x22e9c5d30001 0x17a400f40018baa 0x17562f6804c803f 0x5ca026c5eb0099)) (q (w 0x183c0b945e98c1a 0x17b630881728bd7 0xae20b9c61302e5 0x198415c460d8cba) (w 0x16f639285bc8573 0x17ea2e5c7270b95 0x1c4402645fb8e22 0x17de38185f6809b))) (q (q (w 0x17ca00fc703003d 0x1b942ea45f38dca 0x17f635385fc8bab 0x17fa2fac6590be9) (w 0x1c2435545ff8cb2 0x184638486668c1f 0x18322e8c70b0ba1 0x1bec356460d8e16)) (q (w 0x196637d86c08c27 0x174a32ec6fb0de5 0x1bec2f545d38df6 0x197e37d865e8bd7) (w 0x17b2000c6db0001 0x1b6c15c45ed8db6 0x198634e86808573 0x295a2ebc69d0bad))))) (q (q (q (q (w 0x195c2f846678d3a 0x186e32b861a8be3 0x176232ac6570ca9 0x59400745d98cae) (w 0x5ae0b5800e82cb 0x3a0b3c167001d 0x1e5c007416982d2 0x1a063d4800e8caf)) (q (w 0x3a34ec7ab001d 0x1ecc00746a78f6e 0x1ab63b8800e8d57 0x3a360c7bb001d) (w 0x1cbc00746db8f5e 0x1e003817c801f 0x5f2005c00b02f9 0xad4239400d801a))) (q (q (w 0x11c615a847082fb 0x5f2239c2b508e9 0x11fc238417d88fe 0x11ce23f847288e3) (w 0x294a23ac45715a9 0x50c52246e588a6 0x1bee2e18acc8de7 0x2852381c4570e45)) (q (w 0x12842cb87d713f2 0x27ac1dd848b07aa 0x153423688f71212 0x1f3c0eb8375022e) (w 0x151c19c84e28e13 0x2aac08b87090e17 0x92c006470983ae 0x1f4c14e82a1040e)))) (q (q (q (w 0x14cc0d3870b14ee 0x1c2453b87d30a5e 0x2dc06187c50592 0x285c3e3839915e6) (w 0xafc3e781d7022e 0x2a9422447099556 0x1c4621987730e17 0x1c8e0eb8aab06ea)) (q (w 0x1561ac805512a1 0x11aa391c4530e45 0x27e41fc8725854a 0x1c8c53b87d30a66) (w 0x10743e481170e12 0x23542cd47099556 0x1c9e15285328e47 0x75c397c33913c9))) (q (q (w 0x1c2408b847709c6 0x1dc618687908e13 0x77c0bb84cb0a69 0x1e5e4fc87918a2e) (w 0x152a3d4c1051591 0xec43d5c70908f2 0x1ebe16083a90582 0x1ece005800702d1)) (q (w 0x5043a9810f1459 0xd64039899a8f6f 0x2ec4a88141063a 0xc4542846b019e) (w 0x4143b947bb879a 0x1dca4cdc433081a 0x23ac3d48a158866 0x114c3884a45951e))))))) (q (q (q (q (q (q (w 0x1532388c7af06ea 0xfe4529c3990186 0x1f2438887aa94af 0x1eae19f85328e23) (w 0x2aae235859b0556 0x2b262df88f90fb1 0x28445648aab0fad 0x1ebc3888ac90fae)) (q (w 0x152c56487d714ae 0x1ebc15f84790e22 0x10c445047118e12 0xbcc4794a57857e) (w 0x161c1d281cb032e 0x9ec29285270b12 0x2594446811f0242 0x1c5438985ff0bca))) (q (q (w 0x128c27885ab0e2e 0x1dcc3e98289020a 0x1f0c3e6843314c6 0x1f643e883310f1e) (w 0x1ebc23c8a56874b 0x14344fc47158e12 0x226c3dd8a1694af 0x11e42a987c90e1a)) (q (w 0x1f023ddc7090f5e 0x1eec2d58aab8512 0x1f642aa84330ee6 0x1ebc38887150ad6) (w 0x285c52287c08f77 0x154c10a87bb07f2 0x1c243e487af08f2 0x1c4438a856b0fb2)))) (q (q (q (w 0x10cc55e85aa8e2b 0x132c1d287c08f77 0x23e42c08179045e 0x155438487c9057e) (w 0x50438887cf0fae 0x266a1d2c7af08d6 0x1eec386869108a6 0x1f641ba87c90f82)) (q (w 0x291613984da8f77 0x1ebc1d2856b0f75 0xe9638887150aaa 0x226c37e8a910b15) (w 0x114c3eb87bb87aa 0xe9438885550f92 0x1a3406b83bc957b 0x285c3a98ac99182))) (q (q (w 0xf5455e83f90f8e 0xe9638a8375074a 0x17143ec8a570fa5 0x1ebc38ac7d70b7e) (w 0x28b40678ace957b 0x16ba566c5bb14ce 0x245c13d840f09a6 0x1d4a567c8eb124a)) (q (w 0x2b362358141159a 0x2b3456ac58f14c5 0x4141448acf0c06 0x15543e884330ee6) (w 0x1f642e087d30b76 0x1c2455e856b0f82 0x28c409d4abd8f5e 0x18be2eb862e959b))))) (q (q (q (q (w 0x5043a980d50dc9 0x16bc2698ad508d6 0xa242f2870d04f6 0x1dcc34d8691020a) (w 0x1f443e484331336 0x1f043ec83750aaa 0x15ac3ec85c10fa6 0xe942dd8abd0e2a)) (q (w 0x1f243d787090e22 0x162c34283bc874b 0x1a1618c82e889a7 0xe963d7841d0749) (w 0x154a388c3a91439 0x4ea38ac54d0756 0x2a9420747af9262 0x266e18688c10d32))) (q (q (w 0x2a3c47587a90f81 0x2af602b832e943b 0x1f62567c35b06aa 0x153c10a87c9143a) (w 0x285c50c87c4943b 0x1dcc50e8a1788a2 0x10bc1d483b10f92 0x28761d6841b085a)) (q (w 0x2b561e6803101cd 0x14bc29a81df0a2d 0x2be64e18a5895e7 0x2bee3e887d3149e) (w 0xe9257ec2410451 0x103a50ec2c1143a 0xa2408285ad11de 0x2c062b68ae095ff)))) (q (q (q (w 0x2c0e16582c50cb5 0x2a6a390c3750e41 0x1a6c45b813b00f2 0x11ac0a080fb14c2) (w 0x1f4450e84330ee6 0x2a943044b058e12 0x10cc1ac877300e6 0x182623581410672)) (q (w 0x1f12583ca710939 0x182650e8b050c12 0x100a582c0bd0731 0x154a584ca1d057e) (w 0x17643584b0b88da 0x173c2d44b0d82fa 0xc3457f87c0961f 0x1f4c2788a1d142a))) (q (q (w 0x1c0a50ac7090fa2 0x23d41aa87c70586 0xe9450a87c50672 0x285630483d5143a) (w 0x2c24588c4b514c5 0x2c261d285a10e12 0x251438fc71f0a69 0x230438285e30942)) (q (w 0x1a0a4a2c7c101aa 0x25143a94b138bb2 0xf5458483f90fae 0x2542304c609142a) (w 0x2516005800d000e 0x85450ac3750a9d 0x12840bf849c9613 0x182421887d8962b)))))) (q (q (q (q (q (w 0x1ebc1a64609943a 0x2c5e1328a328f5f 0x1ebe03c836d0f5d 0x2c2e10a83751615) (w 0x1dcc58cc0fb1459 0x2c6e0a081590ea6 0x1f443e984f10e1d 0x2c764d1827a8e1f)) (q (w 0x1f4a58fc1490f5d 0x2a1c1de4b2189e2 0x2c9629787d29647 0x182650e86090ced) (w 0x14d233bc3d51645 0x107438e4b23854a 0x2c02304ca1d0c12 0x2c443eb4a1d87fa))) (q (q (w 0x29dc3ec87d30b7e 0x18241d2870911f2 0x1c261bf870a8c13 0x16aa385c1451265) (w 0x1c044494a77952a 0x1c061bf83e3081a 0x2a144f080cf1539 0x1d4c07d87010f8e)) (q (w 0x10bc3b983a9075a 0x1f542ab841b0f92 0xb0421687d90c12 0x11ac0a087d30f9e) (w 0x169a380c2c1075a 0x114c3804b0189de 0x1c06160841b0f92 0xef2477c8ef0819)))) (q (q (q (w 0xf8c06b840d124e 0x18042d34b2786fe 0x33c4fc84ef0272 0x2c9c3e38a8513c2) (w 0x155c1d4875301f6 0x11ac0a086090faa 0x10b43ec842f0ee6 0x1f5c380841b0f92)) (q (w 0x1032300c2c1075a 0x114c3004701954a 0x1806160841b0f92 0x1f04144870d0b55) (w 0x2c9e3b987d91136 0x1f543eb8557085e 0xb0421687d90c12 0x285e50b87c89653))) (q (q (w 0x2ca2269c0d909a5 0xea41d68601142e 0x1dca300c2c10836 0x14f42ee4a178e12) (w 0x2a9455c8b27151e 0x285c3e383cd019e 0xeb42cd825b0ee6 0x10bc1d883a9085a)) (q (w 0x1f54160841b0f92 0x25122eec6010c12 0x1032300c26904d6 0x1d4c07d8a2d1462) (w 0x114c2ee4a178282 0x1776160841b0f92 0x1dca477c8ef0b55 0x28b61bf8159142e))))) (q (q (q (q (w 0x2a02593c4ef09c5 0x2a443e080d50442 0x2a0655281410ea6 0x13b4548c1db0a31) (w 0xf42595c4e31653 0x9942694b2d819e 0x11b42aa853e89a7 0x2cc633386c2965f)) (q (w 0xf8c06b81491215 0x13f433386d69667 0x564540877289fb 0x135c4e1868a9503) (w 0xc34164846f0776 0x15c4a84b3586fe 0xb2403c8136966f 0x1d4c03c8b32826f))) (q (q (w 0x2c5e2ab8b169667 0x1cc43b980f9153d 0x2ce60a0815b02b2 0x2cee27d84f911e5) (w 0xb4a59ec4f10a49 0x1f0259fc5d90cd6 0x2d062de88b71672 0xeac5a1c2a30b35)) (q (w 0x2cae1918b2a968b 0x2b725a3c3750799 0x23b43d44add8aaa 0x3ec06a82210272) (w 0x2d2607d840c8f53 0x56c45b8aa30e61 0x5643b981410b7a 0x55c59987309547)))) (q (q (q (w 0x2d2e07d84489667 0x1f242358aa30f89 0x2d3601683d29547 0x18243ea85570f75) (w 0x10c42ee47bb8fae 0x1eee55187bb0fb2 0xf225a7c66905a9 0x102c1618b5186ea)) (q (w 0x19cc3488b5390f6 0x2d5e108853696ab 0x7745acc2911289 0x16e429785330972) (w 0x19f41c44b5b8a1a 0x19f62b989448713 0x117a51dc30d1475 0x23741dd840b068a))) (q (q (w 0x2a3c4608909124a 0x6416a4b5d91ee 0xb561b4834d10f6 0x14ca5afc0850cb5) (w 0xdfc5ae4b618422 0x642ec866a96bb 0xd3416a83850086 0xda4205840f10f6)) (q (w 0x10dc21c82c085ab 0x2d8e1ba840a8cd7 0x2d9627183050815 0x2d9e0eb847706ea) (w 0x1b625b4c2bf0809 0x52c2314b6b8bb6 0x2dbe104894496db 0xe6a5b8c4f10b4d))))))))) (q (q (q (q (q (q (q (q (w 0x2dce1e883c9017a 0x2dd616d84b7092d 0x26525bbca930fad 0xb6c5b949958942) (w 0xb6c24b4b79857a 0x2df615d88e496f7 0x2d9a5bfc2f90a5d 0x2d9e203847716fa)) (q (w 0x2ba25bec2110a69 0x11dc4504b7796ee 0xefc00a83509703 0x11dc27142cb8596) (w 0x163411d85669707 0x15c41c7854a970b 0x2e165c28586970f 0x75a5c4c5730a99))) (q (q (w 0x152a5c5c2c10722 0x2cc1c34b8d86ea 0x138a5c7c5410a7e 0x1c7a5c8c505063e) (w 0x11c18b471f86d6 0x10125c9c34f0696 0xe544a84b9585ee 0x196632c86d4972f)) (q (w 0x2e2a5ccc2110559 0xbc0c64b9b863e 0x2e7e16d83c8973b 0x2e865c082bd03ad) (w 0xb6c44882fd0791 0x155c5b84ba383ae 0x2e9608a89e696e3 0x1462574ca9315d1)))) (q (q (q (w 0x13b408b81db0576 0x12625d3c4771706 0x196a5d4c49f05f2 0xce44724bab80fe) (w 0x2ebe23b8b83175b 0x2da25d8c2e307a1 0x2dfc1e44b698576 0x2ed647181389767)) (q (w 0x2ecc5dbc2fd11ad 0x151c2dc4bb38a06 0xa2453b4bb991ca 0x1f5c2ab84210ee6) (w 0x1f643ea8b770f96 0x103413885aa94ef 0x1bbc49289170a86 0x1f241bf88f7151e))) (q (q (w 0x1f542ab87c714ee 0x2bca53bc7d70fb2 0x29dc3e04bbb85fa 0x2ef628f858894ef) (w 0x14bc17e8b3908d5 0x22dc48b85ad09de 0x182414485bd151e 0x1f2c53b84210ee6)) (q (w 0x2ce63e087d916ee 0x4fc13d807f0381 0x2a825dfca8701f2 0x2efa5e0c7cf0592) (w 0x13e42b086650c36 0x245c2d685ab09f6 0x16f454788b70bca 0x2ce43e9870f099e))))) (q (q (q (q (w 0x1f3421087730512 0x1f1c3ec87d70f86 0x29dc30482eb0f82 0x11aa59ccb770f96) (w 0x22441ba82f71666 0x1f1c3eb8ba1096e 0x1edc38d4b338c12 0x16f447b88b71212)) (q (w 0x110c59987cf0592 0x1f2415d87c10f8e 0x1f2c30482bd1672 0x11aa38dca7716ee) (w 0x1f043e387b71776 0x182459c87c90576 0x22dc5bb87cb14ee 0x2d8a38dc71b0b7a))) (q (q (w 0x1ede5d38ba1060a 0x149c0e281910bb5 0x23942778519119e 0x11b4239848f0d62) (w 0x1f3c5e082c90946 0x1e3c3e684cf0f6e 0x1f1c3ec87d70686 0x182415d85390f82)) (q (w 0x1f245bb87cb14ee 0x249447b89eb1672 0x29644b28a8f122e 0x103a3dbc71b0fa6) (w 0x1c3c18684f1148a 0x1f043ec87b70fa2 0x27344928b390f92 0x1c6e38d87d3151e)))) (q (q (q (w 0x2582071c0e3147d 0xf8c58b47b781ae 0x5f2467c7d90ea6 0x22443e74a458c1e) (w 0x2cce341838a94ef 0x2ce65d384131701 0x2d8e1b084f90a49 0x1eec5d0c3f708d5)) (q (w 0xaec25b8af28f77 0x2efe0678b469777 0x2a8e2ee841d1545 0x2a8c20e84690f75) (w 0x1f2c38d83430bba 0x2d0423547bb96ee 0x1c6c3dd83f71547 0x11aa38dcb770f96))) (q (q (w 0x18c420647bb82b2 0x2f0606789609683 0x1c025e1cbb708d5 0x2e843e34701924a) (w 0x107c3b987c90e12 0x1f2c38d88f9086a 0x11ea5d0c7d516ee 0x140c46b88e5096e)) (q (w 0xe140698a3e978b 0x1034207813906f6 0x1e3c3e6875301f6 0x2a043e440d38282) (w 0x1f2c38d8ba1083e 0xe163eb87d516ee 0x2f0c4cdc99b0fa1 0x107c3e484350ee6)))))) (q (q (q (q (q (w 0x2ddc3e583850c12 0x11ac3e54a818e36 0x9942c64ba196ee 0x1f5c44887cf0946) (w 0x1f4c47b888d070a 0xbdc17e87531336 0x10d43b98ba107aa 0xe14304841f0f92)) (q (w 0x2a0438d8b770f96 0x19f633e85b89337 0xe0454e80e3081d 0x24945a580fb06ee) (w 0xbac3c787cd151e 0x1f2421a87730282 0xe14304899b083e 0x38e38d8b770f96))) (q (q (w 0x2a741c2cbbf0819 0x504547892501f6 0x1f2421a877308d2 0x2ddc3e5899b083e) (w 0x38e07187c70e36 0xb0238dcab1146d 0x1c6a4cdc429084a 0xcfc548471b94f6)) (q (w 0x1f4a540c4e309da 0x15542cc4a9195ee 0x2d2e451846495ef 0x2e865c9866d1231) (w 0x12c25e3c14708c9 0xcc0c64bc99662 0x1f4a019c499092e 0x2f1a5e5c3691622)))) (q (q (q (w 0x2f1e1b488c111ba 0x2d5a5e6c3d50b35 0x1cc426085970b62 0xda41b583d50fa6) (w 0x23740718465146e 0x2b640194bcf9182 0x2f4e282852e97a3 0xeea1c1c3831589)) (q (w 0x1f1c1648ac59562 0x138a5eac3750f9e 0x13041604bd78a0a 0x2eaa5edca0517b3) (w 0xd441bc836506be 0xb2c1c183bb0696 0xfd416042cb8592 0x1640e1437987f6))) (q (q (w 0x2f7625d84969757 0x117a5bdc4bb16f5 0x8843e04bdf87ae 0x125c17b8ade97c3) (w 0xf5c03f8b5e95bf 0xb241c182cb06a2 0x1c7a165c35f06ca 0x281238fc0e3096a)) (q (w 0x12d45708b5f8762 0x2f96300859897c7 0x13bc28385a70aaa 0x117c35089170a5e) (w 0x12d438f8be307aa 0x2eaa38fc0e30fb2 0x138c27684190a0e 0x1f1c5ea82cb060a))))) (q (q (q (q (w 0x1f543c787c30f9a 0x28125d5c47b0f9e 0x2a125eac2bd0982 0x2eac5ea89e593ca) (w 0x38c23d8b910686 0x296446f88f71212 0x230446e8aef0e3e 0xb0444b89629757)) (q (w 0x2eac1ea83ad08c6 0x11ec5c888c111ba 0x12ec502471f8e3e 0x1f4c1b48a2e912f) (w 0x1f243e5871f1757 0x2f9e0d189448e3f 0x2fa60d182071289 0x51c5e74beb8a66))) (q (q (w 0x2f3e4dd842b0ee6 0x1c7e3e587c90e3e 0xf225f6c4b517a1 0x6645e44b97972e) (w 0x2bc03f85cc9793 0x15025f7c961153a 0x176c0df855f0436 0x6fe3c787cd0c36)) (q (w 0x6fc332855d0b4d 0x149429481c7094e 0xc441848a7509b2 0x1f4c57d836909e2) (w 0x1b7423787c30f9a 0x23dc377889b0e1a 0x6fe3e88a8f139a 0x1a3433c82cb0695)))) (q (q (q (w 0xb2438141c78592 0x38c5e58a2e8597 0x199c36181948abf 0xb2c18483db07ae) (w 0x1f0c3e682c9038e 0x2fba0e3c46f0f1e 0xb0c16683d1019e 0xcc41b2848b1232)) (q (w 0xb04232855d0942 0x51c29f8545140a 0x2a143b983750752 0x71c3e38bd51336) (w 0x146c34f89eb0dde 0x6fc44d88c111ee 0x1f342af87cf08de 0x160c1a1878f0f86))) (q (q (w 0x1f643e887d501c6 0x1f2438f8bcf0dce 0xc7c53941bf8f96 0x130429287d2838f) (w 0x1cc05042cb8942 0x1b9e1b68a9a8abf 0x1fc04285d90ce1 0xb241c1834f1726)) (q (w 0x33c53387c08707 0x1b9c1c187c707a2 0xbe43e9814116c6 0x28145ea846b0942) (w 0x1dcc3ec878f0f86 0x178c44d86dd0842 0x1f54460868d0cf2 0x10742ee88970f9e))))))) (q (q (q (q (q (q (w 0x38c0df87c90836 0x12845024383899e 0x1b9c27882ca8e3f 0x28145ea846b0fa6) (w 0x226c36e87d90fa2 0x1f2420d841d0bba 0x107c1c180e3037e 0x2802165c7c9037e)) (q (w 0xb2c3e48383883a 0x2d720dfc1bf01c6 0x1f2c0df87d51562 0x1b9e580852e8597) (w 0x12d45708a2f8aaa 0xda45774a738fb2 0x1c3434f8a730fa6 0x29ce07187cb1136))) (q (q (w 0x2f5454283751681 0x230434c80e30686 0x1f1c5398bab037e 0x4e2165c7cb0596) (w 0x12842474385870a 0x169c507852494e7 0x1a8448b86a312ca 0x283e124857e8d43)) (q (w 0x2fa254dcad91289 0x2b84298859d0af2 0x2c060718503096a 0x2eaa5a0c6010b39) (w 0x2c063e582cb1602 0x25125aec26b0b39 0x2eb42714bab8af2 0x12845a04bad8a06)))) (q (q (q (w 0x2d06277850b0a4a 0x2f1c3b9843911c9 0x2eb43e983691682 0x1b741a1840708f6) (w 0xb2c58081bf1136 0x2d92472c0e30f96 0x12d423d88c10d32 0x177415f8505140a)) (q (w 0xdfc07188e517aa 0x1772580c1bf0faa 0x15125a0c2bd057e 0xc14271846d17c2) (w 0x177419f837f0816 0x23dc3778699112e 0x23940718b411182 0x28fa5d6c7d5037e))) (q (q (w 0x169c292855d06ce 0x123c055801b164e 0x1f3c23d82c90782 0x10342058305175a) (w 0x1c34346869913d6 0x226c46088f70dba 0x2c0450287d30942 0x2d04071878f0f9a)) (q (w 0x1f541bf87d911ca 0x11ec271401b837e 0x12d4282833906cf 0x138a2aec2f90bba) (w 0x177419f83390926 0x6fc2038b7305f2 0x6c3e38b41140a 0x15fa580c8e501c6))))) (q (q (q (q (w 0x2b2c593c4c902f2 0x2dcc17c855d1602 0x101c00d87c7140a 0x23945a080e3037e) (w 0x10d406987728037 0x1a6447c82eb08d6 0x1f540df88c10bc6 0xb5200dc8e50036)) (q (w 0x28ec56d837f05de 0x121c25a87d310f6 0xc34071878f0f86 0x230434c86790f96) (w 0x1f540df801b0fa2 0x1f1c5a88a3a81a7 0x11bc24582c30592 0x23dc4f580d30f9e))) (q (q (w 0x6fc00d87d10faa 0x143c54d40d38942 0x14941788bc885ab 0x1f4c1b4887b0a52) (w 0x1f0c3e684ef05aa 0x2c9216ac4870b06 0xb0419882d516a6 0xdfc1bd87c716f2)) (q (w 0x28ec36e86790d32 0x1f54203889b1182 0x6c3e8830d08fa 0x15e42bb87cb037e) (w 0xb2c07180d30b2e 0x150413a87c08597 0x103c26e85970aaa 0x2a3c34c86ef139a)))) (q (q (q (w 0x1f3c23788c111ee 0x1f5407180d30596 0x6fc00d87d1061a 0x28ec29d85a681a7) (w 0x1f5444d8afb0e1a 0x1f4c27881bf061a 0x281425a801b0fa2 0x1f640698b4101c6)) (q (w 0xb245b987c68597 0x13bc54c82d58586 0x2bec4f589cd09ae 0x1f3c23788f7151e) (w 0x1f5420387d90596 0x6fc00d87d1061a 0x23e4165c0d31682 0x2f4407184bb01a6))) (q (q (w 0xdee071801b08fa 0x7340ca86590a01 0x137417a83370a3a 0x27341a5848b09ae) (w 0x23dc547867913d6 0x1f3c23782d51182 0x2d0416585a106f6 0x6c3e8830d01a6)) (q (w 0x101c07185830f9a 0x1d4a00dc7d5037e 0x1a7c3e583d516da 0x65600d80d39136) (w 0x226c34f8b6d0f95 0xf5456442cb8ea6 0xfe43e3837f0ea6 0x1f5400d80e3032a)))))) (q (q (q (q (q (w 0xdfc564401b837e 0xbe41e441958ea6 0x82439841bf83ae 0x6fa19bc36b0a66) (w 0x2e6c5d3437b8726 0x11dc5e8451d8976 0x157627785b88a77 0x91612282951289)) (q (w 0x2b7232cc0d50271 0x124c3e9854b09e2 0xbe45428bcb096a 0x1f643e883430942) (w 0xda459e48e58792 0x226c38686e69533 0x22a424546e78aaa 0x152c1ba8a3a9537))) (q (q (w 0x109c1bc4ac988f2 0x12d43738ae0884f 0x34c0718adb0fa6 0x13bc5b346e78f96) (w 0xda454c85250fa2 0x23043e986dd0d32 0xd0c25084b51136 0x2b763e5801b01c6)) (q (w 0xe241b282ef0695 0x13d4556839f0162 0x2d9c3e8830d1476 0x165c2aa85a709de) (w 0x230438686790d32 0xd0c3e187cd1136 0x34c071801b0a72 0xbbe56e86e70f96)))) (q (q (q (w 0x10ea373cac90fa1 0x1324564c2bb057a 0x289c3ec82ef080e 0x180257dc0e301a6) (w 0x102c18284e90d72 0x1b9c0eb811706ea 0x6c2cd8afb0982 0x230434c80d301c6)) (q (w 0xab2373c7d905de 0x14ac23281f70282 0x2d9257dc27f06d2 0x75c580c3750a8e) (w 0x2cf61ba8a84964b 0x130459287d11476 0x16ac2778afb0fa6 0x1b9c2aa85910b4e))) (q (q (w 0x34c071801b0686 0x1b7434f87c70f96 0x230434c889b0e1a 0xbbe3ec84a105de) (w 0x13bc46086991601 0x15542d384f10fa2 0x1b9e00d889b0e1a 0x1b9c0eb82bb0875)) (q (w 0x15b420384f10fa2 0xbbc2cb85550b4e 0x1c34071801b01a6 0x2faa373c7d91136) (w 0x2c0600d80e30ade 0x14dc39881a316dd 0x2c043e941a386d6 0x15542d384ef0dce))))) (q (q (q (q (w 0x1c3417785970b3a 0x1f6406980e31136 0xf5c183866685df 0xdd41dd840b07b6) (w 0x133c239854b0d5e 0x196a373c46d0a72 0xd941af8043002e 0x2ab41a883770702)) (q (w 0x19e41868a3b0ee2 0x1dc616488c10d32 0x1f4a592c4c11649 0x16ac2778b2515f6) (w 0x1b9c2aa85910b4e 0x122c24787710fa2 0x1a3434c89eb0592 0x1f3c34f86dd0e1a))) (q (q (w 0x2b7444d88c111ee 0x1e3c3e187cd0942 0x1b9e3e580e30036 0x1dc6069859701c5) (w 0x38c2ce8b011521 0x15542d384ef01a6 0x226c38686e70ee2 0xbbe3ec82ef0f96)) (q (w 0xdee1c9837b11c9 0xf9c0c48bef1231 0x1d4c12a825706be 0xbac3e7846308ca) (w 0x1f340eb8ba314f6 0x23dc2ef878f0f86 0x96c1c983cd019e 0xbbc3e4837b0b3a)))) (q (q (q (w 0x1f2c44d869f01a6 0x2ae2373c0e30036 0x2c4423c8553042a 0x1b9c3e884f10fa6) (w 0x16742aa825b0b4e 0xf34067837b0b2e 0x34c3e580e30726 0x6c17787c90fb2)) (q (w 0x2e421bdc89b0e1a 0x1f3c5c582c90d12 0x1a2625084b50982 0x2e4c164851d0f9d) (w 0x2f7c1ed865f0cde 0x1f4c1b48adb16c6 0x1f0c3e684cf0d12 0x1f243ec87cb01c6))) (q (q (w 0x1b7434f801b05de 0x27ac46086791136 0x12841bd87c711ee 0x152c1ba8ac48a3b) (w 0x1a26164801b0f96 0x13bc26883370695 0x15542b785a7128a 0x11e4164848b0d12)) (q (w 0x1f4c25a84c30f9e 0x128428e87d11532 0x1f643e5801b01c6 0x19e444d870d0dba) (w 0x23dc4f588c10d1a 0x29da19bc37b0f8e 0x2e821a5c2c30592 0x165c2aa85a709f2)))))))) (q (q (q (q (q (q (q (w 0xda456d8bdf07b6 0x1f2c07187c30f9a 0x1a7c17787d901a6 0x230433c889b0e1a) (w 0x1f1c19b834b099e 0x165a177c01b06f6 0x38c17787d3145e 0x226c38687d901a6)) (q (w 0x28342d342ef866e 0x1f6406980e309e2 0x1f4419b889b0e1a 0x68c57a42ef85de) (w 0x15542b785a709de 0xbbc3e985970b3a 0x1c341bd87c7066e 0x38c00d889b0d3e))) (q (q (w 0x68e3ec80d30f96 0x14bc29a850717cd 0x1494122855c85df 0xda444d83378dba) (w 0x12842cd8a270f96 0x6c069856b0b2e 0x16e21a5c0e30346 0x1804122837b8a1e)) (q (w 0x289c1a587d30a3b 0x34c0d1856b0b36 0x152a0d1c0e30036 0xffc551434b94a6) (w 0x38c00d81a30c12 0x38e0ad846a8037 0x15ac0d1cb4308d5 0x1a261828ac08abb)))) (q (q (q (w 0xba2373c2dd092d 0x4ea3b8c35505ee 0xc6c16048e580e6 0xade15b82d2941b) (w 0x122a169c1db0385 0x23d416187cf08de 0x18c41c24a2f86aa 0x230434c85e314f6)) (q (w 0x18c62bd859a870b 0x22d616f88b507a1 0x294e15e85771421 0xe1253bc3ab0581) (w 0x25421c2c7cb01a6 0x652548c08d0116 0x16e20cac7d51562 0x18041228a998a16))) (q (q (w 0xe140ca87c6848b 0x6c51141958f96 0x27ac18c8a2e870b 0x1b9c47b82c10942) (w 0xe143e8847d16f6 0x1f1c50c82dd071a 0xe1600d87c50faa 0xe12511c4bb1375)) (q (w 0x1f2406987cb0e36 0x26641ac4385832a 0x266627184ed03b6 0x2bcc5904aa38646) (w 0x28142aa82bf0b4e 0x2b163ec87d10b2e 0x122c19282c3172d 0x2b7645a846f145e))))) (q (q (q (q (w 0xf2457ac2d71375 0x2b142aa853f06ea 0x11bc56e84a10b2e 0x27ac37787d50fa2) (w 0x2a8c44d88f70e1a 0x1f2400d87c50f8e 0xe143e7847b0e36 0x34e06987cb032a)) (q (w 0x23d445a8b3706b5 0xc8c540419585ba 0x1c6e07a88e4870b 0xb740ca80bd07a1) (w 0x33c09e41959432 0xb5c5b94ac580e6 0x2b942764add857a 0x2f5a580c32715f7))) (q (q (w 0xac0c64b218636 0x68416e835b164b 0x2d462ab85aa966f 0x1f2a306c60d0cd1) (w 0x2d62069c0d316ee 0xaf421e4b53852a 0x12ac0c1848c96b3 0x2d96072813c8307)) (q (w 0x75a5b3c30506b1 0x1bdc2b241d785ae 0x289c1224b6d8cce 0xce44f942458b36) (w 0x2dde16c835496df 0x2b1a5bdc4a10939 0x1cc1ac4b8b832a 0x6c5c587c4972f)))) (q (q (q (w 0xe8c5b64b8b87aa 0xc9c1ac4b9b847a 0x1cc454889511743 0x152a5d1c373116a) (w 0x2eb61c78ba78ada 0x2e6e2d68b9b0b4d 0x2bba0ebc1d70791 0x1f1c0eb83971746)) (q (w 0x34c3e5801b0f8a 0x2bbe16583d50fa6 0x2bba5d1ca3d0f91 0x1f2c16588a31562) (w 0x129c0e785ec9147 0x159429285290dea 0x2e6c1d1823d06de 0x1b743868a750b4e))) (q (q (w 0x1f44278889b0e1e 0x1f645c587cf1146 0x1f2c3c787c30f9a 0xb2c3e980d30a72) (w 0x15942b582448acb 0x1f5c16583d501a6 0x6c0ca87c4848b 0x1f2c56382cb07aa)) (q (w 0x102c3e441958596 0x2a441ab83050826 0xcdc34c83730e62 0x6c3e2889b1182) (w 0x30c1ba856b0fa6 0x11e417c854b0a9a 0x128412281951422 0x15ac2cd8597144e)))))) (q (q (q (q (q (w 0x34c3e587d70aca 0xd620cac2cb07aa 0x2a4c0ca42458636 0xd520cac7cb0596) (w 0x151c37343378636 0x159625a8ae11432 0x1bd616084c115e5 0x45c27488b500a9)) (q (w 0x14ea02ac1d7072e 0xaec5784117896a 0x16742b782ee8a77 0xc9c02a42ef8b2e) (w 0x22d417789510982 0x2e8a02ac1d7072e 0xf3426883750726 0xd641618ac50916))) (q (q (w 0xe7c1c441d786aa 0x1f244a8840b0152 0x75c1828319063a 0x2e6c277852f0942) (w 0x1f0c3e6846505e6 0x1a7c45a83b50a72 0x1a642f1889b0e1a 0x1f3c47b89eb1182)) (q (w 0xf5402a87d10aca 0xcc400d87c50fae 0x2eb437a40a994f6 0x15423c87d90152) (w 0x1f143eb83d50aca 0x1f2c1658ac70036 0x16e202ac19501a6 0xde42868533053a)))) (q (q (q (w 0x1a1423c834a8153 0xaec15f8b5b0a76 0xb2e5db89f283af 0x13044b182a10b31) (w 0x2a40eb89f289a3 0x1f142b584d10ad6 0x289c28e40a98036 0x154054856b0b36)) (q (w 0x1560ca80d30fae 0xb7447a8abd06b5 0x34e07288888153 0xaec0cac2d7159d) (w 0x27e419d879083af 0x147625c8a4c89a3 0x15602a8ae90f95 0x1bda2b2c4bb0b2d))) (q (q (w 0x1104233478f8cce 0x2cdc24f45258a4a 0x2bca3c8c2dd0dce 0x6f426e47cd8942) (w 0xf4405e8a18837b 0x2e453748a385ba 0x23941ac49518182 0xf440d08b9c91cb)) (q (w 0xbf44594a4d892e 0xb645ee4a75892e 0x1106220852a94f7 0xeea548c37f0779) (w 0x1edc3e34a9386fe 0x2ac62ab84a48f6f 0x22443e784a30e09 0x2df43e98b170faa))))) (q (q (q (q (w 0x1f5c3a987c9159e 0x280421082fd05ee 0x11ac21983d50bba 0x55c3ec801b0f8a) (w 0xe5c1e4470580aa 0xdfc4854abd85ae 0x226c375490b81ae 0x27ec3db87528dd7)) (q (w 0x11ac17b835b00e6 0x1f1402a84330bba 0x1cc43a981490036 0x22d449f47058e0a) (w 0x56438247b785ae 0xc6c23e470580aa 0x24fe15d88b306aa 0xb743eb89f91561))) (q (q (w 0x6c3e2805507f2 0x1c043434ab187aa 0x2ac43e3837f1526 0xaec575833f0586) (w 0x2d0423583d50886 0x1f2400d87c500aa 0x1a1e38287730fb2 0x1f1425282dd127d)) (q (w 0x29c2252c7d70036 0x11f4299849f013a 0xd5418d833b09a2 0x13bc54b470186b6) (w 0x155c25287011562 0xfe41fb89fb0fae 0x14e400d87c500aa 0x12961ea86870fb2)))) (q (q (q (w 0x1c063e3837f142d 0x1c143b987c9094a 0x1c7c3eb44a58d0e 0x138c3e88b71145e) (w 0x23dc54789eb122e 0x11ec19f87d90fa6 0x110c19c88f50a72 0x1545a084a50e0a)) (q (w 0xd9a252c01b0f8a 0x6c3e288f50a72 0x1f4452e8a2e86cf 0x129429784a106ce) (w 0x1c142218339067e 0x15400d87c51682 0x1296474827a86cf 0x1f2434383670e01))) (q (q (w 0x27ea1b3c7050ee6 0x1c0602a8687883a 0x280438fc8cf0fad 0x1c043e38055083a) (w 0x2884579470186ce 0x233e2ee82fd05ee 0x24fe1aa84130791 0x177400d87c505ae)) (q (w 0x1c3a50bc055083a 0x11ec1c2870f9556 0x1f1429c87050ee6 0xe163ec83670036) (w 0x1f1c1c288970e3d 0x10742ee8539142e 0x1541b38b410e02 0xf2c0398bc0870b))))))) (q (q (q (q (q (w 0x1f1416b835b06aa 0x10742ee81410036 0x14e45ea43cb80aa 0x27604e888a8e3f) (w 0xbe423d853509da 0x2b0c1aa835905b2 0x161a44bc5390646 0x2234245853f076e)) (q (w 0x11bc47b89eb0dde 0x2eec53187cf0942 0x1f5c2ab88970fa2 0xe141e587c70e3e) (w 0x1c04235841d0bba 0x6c3e2805506ce 0x2d0422143678fb2 0x1f5430482bb0e0a))) (q (q (w 0x1c3a1c2c05506ce 0xbdc46783550646 0x1dcc3ec801b0f8a 0x1f5430482bb0e0a) (w 0xede1c2805506ce 0xf2e1db8a170709 0x22dc2a3871b0831 0xd6417c85bd0b2e)) (q (w 0xaec1918b2b06aa 0xe141db846b0282 0x6c3e280550c12 0x1f6438783670faa) (w 0x2a822eec7050ee6 0x2ce4595846d144a 0x1f541c286090576 0x6c3e28b4106ce)))) (q (q (q (w 0x1f5c1e587c700aa 0x1dcc3ec870f0bba 0xbbc37a45dd8e0a 0x24f2177c2bb0982) (w 0x5043a983e301ae 0xd6416180730f8e 0x11e445046f586aa 0xc8c2098bbb0e03)) (q (w 0x177417787d70dea 0x1f541c286090796 0x2d041db846b06ce 0xd9e02a801b0f8a) (w 0xe161c982d70791 0x102c34a89090ced 0x1f1c1aa837f060a 0x1f1447c83f705ee))) (q (q (w 0x1f5402a83670036 0xf2e17b8ace876f 0x23e21dbc3b70f91 0x2edc56745dd87fe) (w 0x1f1a33bc2bb05ee 0x23e43e48add0e12 0xedc21a87730faa 0xd9c02a801b0f8a)) (q (w 0x1a562d88596876f 0x1bd647c84c10a5e 0x1d4c1ff82650fad 0x1f3c25188ad0c12) (w 0x6c3e28acf1122 0xbf41ea87d30576 0x18241ff87d705ee 0x2392382c055076e))))) (q (q (q (q (w 0x504552840f060a 0x1f1421a877308d6 0x1a641b380550036 0x1f242de88c1116e) (w 0x2b3420747058e0a 0x1c260398141154a 0x1c22387c6e50f81 0xbe41aa835b060a)) (q (w 0x1dcc23587c911ae 0x18243828677086a 0x15400d87c5076e 0x16c41a5470986ce) (w 0xb5c16c8b7f08f2 0xaec3828709159e 0x1f145a083b70c12 0x107c02a83670036))) (q (q (w 0x16e200dc05506ce 0x163c1608b53067e 0x1561d682fd0986 0x14bc2d8850f17c9) (w 0x1f4c2e387d700aa 0xd9e2e187d90b92 0x18044a285790b3d 0x14bc29a850f041a)) (q (w 0x16e41038baa876f 0x166a382cb530a66 0x1c142d8850f0c02 0xd9c1dbc3b70986) (w 0x17243e985c70fae 0x16621b3c5c30fb2 0xd9c3e54705875e 0x25142bc859886cf)))) (q (q (q (w 0x1c26103820d0c02 0x1d4c03c81491215 0x1f541ea83f90f8e 0x1f5c26084b5074a) (w 0x1f4c10887310b7e 0x1c6e392801b0b82 0x14143e38b350fa1 0x1f4c1ea8a0107f2)) (q (w 0x13bc2df87d70b82 0xdfc54287c68e3f 0x2a7c3018925081a 0x1dcc39883a901f6) (w 0x5040ac815b0582 0x14cc38f846b067e 0x1f3c1d287d50e36 0x1f4c3e284b50982))) (q (q (w 0x6c2df87d70b82 0x1f5c19f8a00874b 0x15ec221471b8b7e 0x11ac2cf833f02b2) (w 0x83430089450e36 0xe942978535040e 0x17043e983670f92 0x6c3ec85bf0fae)) (q (w 0x1cc407d8b1e874b 0x5640ad87530ee6 0x167e2ee846a8af7 0xb2416a81bf0f8d) (w 0x103425d83750f9e 0x1f24234842d11f2 0x6fe1b3859f0f8a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,8590704686),(15,127242025229758921382625287),(19,13356040329),(24,118761685926023),(25,127558852821160),(27,3122240455364105195389349438561857214248787978),(29,954875282531164297),(38,126033247002113479417102347),(42,9335174030111037661230),(78,797231153094451334),(84,8634116677871190270156),(105,1288079527045980192),(113,15101264017),(120,2028404386283890317982686632820742),(139,9187573055923731357912),(155,2089320948503085825950879716655121),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(185,14905419600110310195234),(186,92918531571846),(190,194621209362531),(193,1612355193965133865),(197,10847144907794660253702),(198,11275657350),(202,8634058129426230116553),(209,136905574064344),(222,13355924648406880313355),(223,3858373326478110105219021247747289640333590554),(224,10994736874783114616842),(225,11544125578),(227,1139539913509396685),(235,1053962174002225353),(274,11289920815357093109778),(276,12081062034),(277,16241819827),(278,16241811602),(290,129206509478030),(347,12027736546106740891654),(348,14794739153262386675778),(357,1139543212648243404),(360,12027664488512367419398),(361,15906201738),(372,1035945575932575944),(375,623997044398305775309806968878),(381,13356179593),(393,12175256455500821782538),(394,12175328513094859710474),(395,12175328519691929477130),(406,8634062630277010899082),(411,129206509478086),(421,9003105606939157643476),(435,15033442350),(444,136903762043084),(445,1139544862318100653),(449,136904298946777),(450,8966104026902922125513),(451,12470404365078758055954),(452,2312442308819152052944432278290450),(453,12470512453668838203410),(466,1135026966689988654),(475,1139547611097399342),(485,8634058130525741744329),(487,569517707998579937309006938246),(529,170430141235250),(531,1139547609621012695),(543,138553499271324),(544,13023977838920633810992),(548,576512435457507354),(568,194620672491619),(569,194621209395299),(570,157236001505306),(572,15705358563),(573,16242229475),(574,16242262243),(589,1044962122311188519),(594,1562782060006162458),(600,13282196222757367775272),(601,13282196226605859799080),(611,1121530462063894697),(616,76171477306278366437531848),(617,316949224343168704756650229785),(638,2271899778577775247328590166507564),(639,2515288693821595292415957181939761),(640,13429788193594314162220),(654,132506990731433),(658,2596428236361126799470541478166560),(669,1058472370632253645),(686,1139547611231690968),(687,792713258406576143),(690,1121530463137759433),(691,13724936101522781667380),(692,13724936103172250435636),(701,557121681112048161585300586542),(719,139104932864160),(734,28992077918),(741,14610402338907670577248),(742,14351864145614343323654),(743,3121521),(744,14499438098204019736582),(745,14647012050793696149510),(746,128451098641342737766514699),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,139104932864217),(751,3449143),(752,2941239),(753,3514655),(754,3547451),(755,3121523),(756,14315123789751604543522),(757,14647165183078376472610),(758,14794739135668052885538),(760,3350797),(761,3481873),(762,3547409),(763,3449113),(765,3416349),(766,3514653),(767,3547421),(768,136901614207022),(772,133605763907630),(773,19261292638),(774,12064621030353373036610),(775,3187043),(776,3187015),(777,3252579),(778,1139547611231617208),(781,3350827),(782,1661854653933207566),(785,20335034462),(787,3547439),(791,11326598117525976858630),(792,1121515068766748853),(794,166579770015766),(797,3547447),(801,3383611),(802,2580783),(806,8043483046404751335483),(810,3350845),(811,80273610948675),(812,1288081172622163993),(813,2028448957264014187361744988487686),(814,3252597),(815,14647165200672710262850),(816,3318099),(817,75264118786712700272099528),(818,15052993570294320398402),(819,14942313105852063088706),(821,16980181149),(822,3187019),(825,3383631),(826,2941263),(827,9335137988668561154249),(828,3514703),(830,76473524271197995838799918),(832,80273610948709),(834,8486488679886425268424),(835,123709756743895),(836,13892149319),(838,3514711),(840,3383643),(841,1558297154224209979),(842,1139547610829095128),(844,3514715),(846,1035908187906162790),(848,874060931337319454066797805648),(850,576514084926324761),(851,1089951383434608754),(853,1080944184179867760),(854,702641815480746012),(857,3383655),(859,15101239456),(860,132506990256299),(864,1116972981198831736),(867,3383659),(868,2973999),(870,2974043),(877,1053922586415644778),(879,13651153631026661179442),(881,24764219486),(882,409868251980627990),(883,1044962122311327951),(885,38690090848697360352739384),(886,3039535),(887,3449203),(889,3210003717241516040217),(890,1139547611097473240),(893,563003285842886688),(895,38690238458685894813351992),(896,76171477315285565692346578),(897,70374650470470),(898,1121523865128444088),(900,9335174030110970224686),(901,2951834874648943869969),(903,409868251108212758),(904,16309305557),(906,133605831123122),(908,4722789854223926706202),(910,14630510638),(912,134156726853715),(913,1121530462130823314),(914,15101264049),(915,16175169697),(919,14161633480),(936,80273610948632),(952,1035947225669820618),(967,13761721485134651785282),(968,127008761372879),(970,80273610948666),(971,76171477306278366437540040),(973,927821796849270862),(975,963869287847886934),(977,981864992377716826),(979,1008886590141939807),(980,309519769907056735174781018137),(981,16174915760),(983,34155622747824186221346833),(985,810746350761476242),(987,972895730905194640),(989,15101264029),(991,1135006073687965820),(998,1135039612953657449),(1082,1094495120471548102),(1083,1008885488952279089),(1084,13429788191944845393964),(1085,12322934001327489499206),(1086,1360113478899417105),(1087,3383583),(1088,1400645875545718798),(1089,2941231),(1090,9150621011627119288416),(1091,1117024664016519257),(1092,1288079525166710806),(1093,94017909022854),(1094,3449209),(1095,123151745507355),(1096,1094503917638443206),(1097,13872496542763753201752),(1098,126458467762203),(1100,1589822347655954446),(1101,27717009502),(1102,38690090808156714818650134),(1103,238047623168022),(1104,9298276039463033012434),(1105,1040450275608486035),(1106,4722803383716452892704),(1107,3088743),(1108,3481959),(1109,1914086473058533414),(1110,4722911475605470642232),(1111,38690090862213657397018712),(1112,963836847221055574),(1113,9150666051479267770566),(1114,118761685901447),(1115,3547423),(1116,1950110317845626894),(1117,1360143715536330794),(1118,9039999100585275711690),(1119,1008872843427651671),(1120,28723642462),(1121,2482463),(1122,13892698183),(1123,10551960998558575099918),(1124,15034171487),(1125,11142315338119512449038),(1126,1135043461982617785),(1128,1364642366287462414),(1129,157236672536590),(1130,12416606354),(1131,139104396075240),(1132,7490080713748104462364),(1133,1139547611231568050),(1134,3514721),(1135,3481935),(1136,22482518110),(1137,10589007612394208886816),(1139,12802616901239355146272),(1140,2842939),(1141,3416379),(1142,2580767),(1143,316950433268988321034756653082),(1144,1008886590141939808),(1145,2028448957264014187371642338213922),(1146,127008023109834),(1147,28186771550),(1148,16980385992),(1149,3481903),(1150,14362984543),(1151,3383607),(1152,207261700243478),(1153,1414228693312036890),(1154,2810167),(1155,157783676993558),(1156,3449175),(1158,28413003779752411122548750),(1159,2547999),(1160,4722789847626051534862),(1161,1950085030084919310),(1162,139102919491784),(1163,3416445),(1164,14315123807345938333762),(1165,2580791),(1166,2213875028713502097430),(1167,1139547611231699122),(1168,1094504467595583658),(1169,2892111),(1170,3416411),(1171,2842967),(1172,4464337263413011095566),(1173,127008023109774),(1174,118211393167502),(1175,1139547611231748312),(1176,2744607),(1177,2951834874649145196561),(1178,9187528005075795230806),(1179,136354475286653),(1180,136355549806721),(1181,138554572283928),(1183,986407080080040134),(1184,14228742344),(1185,116562125717702),(1186,98967590600750),(1187,13825204270),(1188,14631485535),(1189,136354072559711),(1190,13208413754460270542886),(1191,136353267253343),(1192,1040449725315375251),(1193,15034138719),(1194,126458870415455),(1195,8929278097140443013215),(1196,1117019166458519654),(1197,28411527860064937077555214),(1198,16174620839),(1199,126454307012635),(1200,576512431497592846),(1201,132505715417264),(1202,3481969),(1203,16175169641),(1204,127007485706375),(1205,94905289007684416478355482),(1206,16644513965),(1207,3383667),(1208,132506721845357),(1209,118211392684167),(1210,1035947767102824487),(1211,4280162592937591848982),(1212,1364647315700596783),(1213,2066260542078180442126),(1214,1400645325454360590),(1215,1117016417008984224),(1216,2028404384168011861222355525255174),(1217,2170465435547780508135207559380998),(1218,13873000952519625441336),(1219,1693419988130209817),(1220,3416435),(1221,1062972669173825632),(1222,16175169585),(1223,11142315338119445266446),(1224,123153423269945),(1225,1630414672786972770),(1226,16174129257),(1227,136347495784491),(1228,129207784562890),(1229,14698479773),(1230,1364653912971624474),(1231,1360143715469180942),(1232,1612345298024710191),(1233,3121467),(1234,1058466322848465038),(1235,129207784038539),(1236,113643491664804369251631160),(1237,1139543212648317098),(1238,1666466560019808306),(1239,15034073183),(1240,129207650312287),(1241,113257818472505),(1242,117655865049145),(1243,15033163800),(1244,1666395090623021115),(1245,16980336840),(1246,12507342870528068485154),(1247,15033163822),(1248,128657893703775),(1249,3481963),(1250,2974011),(1251,3800470670434315419686),(1252,1414193508939948058),(1253,13355929156954310008879),(1254,3416427),(1255,2974007),(1256,1950091627960090666),(1257,132506990731465),(1258,1058466323049865370),(1259,13873000952519625211960),(1260,8006792248282808721548),(1261,170435509944342),(1262,14020102025498623565884),(1263,127007486189710),(1264,8302003222551797006486),(1265,1013428127551529110),(1266,8486475169637231853768),(1267,1094495120404332698),(1268,111225898334040836727767088),(1269,3449191),(1270,13892804747),(1271,123709756702920),(1272,118211594215559),(1273,14564294856),(1274,118211393175753),(1275,118211594494102),(1276,1117025214578606280),(1277,123709622509772),(1278,968389382498762887),(1279,1844890605994411081750),(1280,136904298930380),(1281,119311240364231),(1282,9298280542513307254996),(1283,15101288648),(1284,113643749955257344492765209),(1285,3837386676579871277078),(1286,1058462474557808840),(1287,1135041812513849533),(1288,9187577558973267247304),(1289,136905573728361),(1290,134156727500883),(1292,1040450275608510671),(1293,1094495120471548054),(1294,9187573055923462873301),(1295,133605831172309),(1296,129207314800838),(1297,1139547610560651483),(1299,136905573990569),(1300,120410617782426),(1301,69521536631065378811396296),(1302,68008017722880265854574638),(1304,2842911),(1305,4722911482202540408888),(1306,38690238458685344117882936),(1307,576514084926324768),(1308,136905372827879),(1309,4722848419712927940687),(1310,563003285842837578),(1311,2028466290842674116885172300431366),(1312,1099011915513651410),(1313,1292566082363932698),(1314,213862662848611),(1315,1121520016703504534),(1316,3468240114926466809870),(1317,138554371817644),(1318,8523413694331284406439),(1319,13356005721448725102666),(1320,136905372786864),(1321,9335174029561080512725),(1322,2028466291749516060052333485178886),(1323,9335169526511208865992),(1324,28455207006),(1325,4722875449008146071632),(1327,16174678121),(1328,12765628835850292420637),(1329,138554640253160),(1330,23287824478),(1331,10551960980964577091606),(1332,64987548258139110620332170),(1333,85771570913304),(1334,7379490355387953193100),(1335,1040449725517127830),(1336,113812742398096),(1337,1612416766616059942),(1338,9150666051479267909830),(1339,134704336044232),(1340,133604756594739),(1341,1121523315976560841),(1342,188570002669590),(1343,157783677091862),(1344,1135039063265132746),(1345,1067482312961105966),(1346,8486475169637500305608),(1347,5838848023),(1348,111225898279994892219064399),(1349,1085494518957285542),(1350,4722789871266356789270),(1351,27918336094),(1352,103367400751576146292432918),(1354,25569525854),(1355,576529479565672542),(1356,1139544861915447469),(1357,1914087023150121030),(1358,576512431497625622),(1359,10551960991959693344785),(1361,129207784661199),(1363,1099011913835274374),(1364,12013723782),(1366,1558298803491651610),(1367,4722789853673566847002),(1369,118211594469465),(1370,38690238400107759683215386),(1371,136353803845689),(1372,576512433108434966),(1373,4722911470107442429977),(1374,8966090515553747280019),(1375,4722929492203003142173),(1376,13893189703),(1377,13893189767),(1380,138553499271369),(1381,75264635363109005894017224),(1382,1562800749891764238),(1383,1053962173465329862),(1384,4722911475605470642201),(1385,15906537672),(1386,118761685926034),(1387,13208413754460270772294),(1388,1121523315976634537),(1389,4722875442960160981071),(1390,8929206035155875651785),(1391,8560329705974532849870),(1392,1121530463808970968),(1393,1414180314733232170),(1394,113813010866315),(1395,1062978718568890507),(1397,116562125758662),(1398,129758143275051),(1401,1135039612953886924),(1402,1139531116678078663),(1403,136904768422005),(1404,24361566302),(1405,1058470171139195019),(1406,12685041810),(1407,316950432973840415854866948125),(1408,129207784562827),(1409,16617114724944771795730637837180223498),(1410,981902380739747991),(1411,1044962121036120208),(1412,134156726722611),(1413,133597307232307),(1414,282281160218219458583758716934),(1415,13614273655877214765116),(1416,1135044011470176487),(1417,12507189738243388162054),(1418,127006881423399),(1420,10551947485558857768985),(1421,10552551008594815541294),(1422,1715904447336759322),(1424,1085496717980852429),(1425,16175136929),(1426,11275657359),(1427,623995835435588178280642674888),(1428,76171182140359338062610634),(1430,118761685827607),(1431,1666466567536140370),(1432,13318999627365622546498),(1433,15053056623988175429650),(1437,20771479616325677961960456857401491490),(1438,8486475169637231820883),(1439,2068998919981883390543564107759622),(1441,136905573990561),(1442,1121515068766970017),(1443,118761685434451),(1444,1558297154224275485),(1445,576514084926259232),(1446,968389378673074311),(1447,14462706768234112671750),(1448,14020102025499160502332),(1450,8377170021389043374716794710909002),(1451,132506990739601),(1452,1008926176990273692),(1454,136904768684201),(1455,9298280544163245916376),(1456,16175169681),(1457,111225898334040836526432333),(1458,1288081176313200654),(1459,13892698187),(1460,136354476007629),(1461,13466573562360965169186),(1462,2434178864865468816033824912195636),(1463,14564286664),(1464,114852675792889122835538027),(1465,8929206035155875692742),(1466,1085494518957662409),(1467,127007486197961),(1468,8929264583050610270409),(1469,127006881923177),(1470,16175136913),(1471,132506990485703),(1472,76171477315286115515269330),(1473,1094504467595583690),(1474,7627107077052457967525339046019156),(1475,1139544311555875029),(1476,1139544311555596466),(1478,134156727894099),(1479,916177787583101432530488442964),(1480,1085496717980950733),(1481,6775141880085588885621298107613254),(1482,1117015867454554311),(1483,13893189647),(1484,1085470876638642321),(1485,517250467903357363642553964614383215116354),(1487,1040450275608510665),(1488,129206508961931),(1490,8966104026352293486731),(1491,1121529913046376658),(1492,127008761258150),(1495,8966180598543021719758),(1496,1040450275608019079),(1497,9335137998014275797193),(1498,38689205319400780829245462),(1500,5132051339918259620950751416254652),(1501,1135039612953878729),(1502,930969599633468180381940777009),(1503,118761684885527),(1505,9335137998014946812064),(1506,626470808782878213465056051401),(1510,136905573728345),(1512,1121523866068074712),(1513,132506923630797),(1514,9298280542513911234761),(1516,1121528814004502732),(1517,76171514204273960835252428),(1521,9298280542513911357656),(1526,1121528813870399704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209567,get4 s2209567 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209567 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a416ac2a30b39 0x24cc3018925037e 0x3ec1b687d1153e 0x15ec3b98731061a) (w 0x167c0a0815902b6 0xe941b387c50f92 0x6fe00d85c50fae 0x1f4a2bdc0d51491)) (q (w 0x11a437a41bf837e 0x1c6e1b386f58b3e 0x1c3a38fc2fd11f1 0x10d43b9814f150e) (w 0xc344fd87c70ea6 0x2df43e8850d0e62 0x1c3e38f88d70a5e 0x19f23e7c5730b71))) (q (q (w 0x14cc26281d50552 0x2a0c46b84e9178a 0x103c53083050fa2 0x3ec54f8603124a) (w 0x23e421887730e62 0x11ac0a0815902b6 0x1f2438d87d70e1e 0xe9400d83670f8a)) (q (w 0x2b3453041bf837e 0xd9e2f2827a8553 0x14ba1d2c63b04ad 0x15433ec2c1067e) (w 0x171c3eb83ad0cee 0x17243e985c30fb2 0x180628786008e1f 0x1f4c3ec870f076d)))) (q (q (q (w 0x171c2e485c30fae 0x1f1a387c1bf0036 0x28e43b8471b945a 0xfe419c8731867e) (w 0x1f4c2df87d71402 0x1f2c0df801b0b82 0x1ea43e047c58e1e 0x1dcc3a981410f92)) (q (w 0x1f643e2846b02b2 0xbba3d4c70f0f96 0x1ea43ea8609057a 0x16fc3e987d70f8a) (w 0x1f2c00d87d90b82 0x17743e542ef8e1e 0x23e23d4c2ef0e1e 0x17143e986778cee))) (q (q (w 0x6fc00d87a90fae 0x1ea6177870f0f96 0x1f243ea8add0e35 0x23e40df87a908d6) (w 0x1c6e38787cb05de 0x11ac38d856b1685 0xbbc38787cb0f52 0x103c34483be8e37)) (q (w 0x180c30289251212 0x1f1c1f18b1b01ae 0x56c3a980fb0f6e 0x10d43b9871b0fae) (w 0x1ea423587c911f2 0x1c3c3e581bf05de 0x1f5c3848962837f 0x1f4c2e187d90b8e))))) (q (q (q (q (w 0x1f5c4dd80550b92 0x1f642e487d30b8e 0x1560df801b0b86 0xbbe2df83830fad) (w 0x1f2c177841f0fb1 0x1560df801b00aa 0x1f5c3e983b70fb1 0xbbe2e385c90b86)) (q (w 0x1f4c3eb84c105a9 0x1f6416085c10b7e 0x11ac20f841b083a 0x6fc00d82ef0f96) (w 0x12d416a401b80aa 0x6fe0ef85b880ab 0x1664177c3af0afd 0x158c2b08b3a876f))) (q (q (w 0x158e082840c8ac3 0x592344c4771165 0x13b2384c02f017a 0xa242d6470f88ee) (w 0x12b42578b3a8e37 0x41c08585d8895b 0x10cc21782c08ee7 0xbec0d6859c885f)) (q (w 0xe9c2a547a9804e 0x1f0623b87b7875e 0x24323e2c3ad13dd 0x2f4c50047cb81ae) (w 0x1f5e1d38b048fa3 0x9a3c7c78f1709 0x9e04f80a3034a 0x29c0d6830114d9)))) (q (q (q (w 0x2e0c23b8b28834b 0x233e17e82c0912f 0x239623b87c115be 0x4ea390c721149d) (w 0xb02485c0fb08a6 0x2e5c09a490d85b2 0x26bc13c864b0bc6 0x16ac0d78b1c927b)) (q (w 0x27be23c855509d2 0x88442285530a9e 0x26ec4248289127a 0x3d42dd8319067e) (w 0xf4c16b8951017e 0x254c4d783950172 0x23243f181130efe 0x26dc06a814313e6))) (q (q (w 0xb5c1e681130efe 0x23241ca80b907a6 0xd6249ec953135e 0x2e43d34a17811e) (w 0x25ac4d189dc944b 0x2341ad49a38512 0xc941aa4a2d85be 0x293e5af8596945f)) (q (w 0x284252ec2210a81 0x1e9a541ca05164e 0x26bc4a982df1602 0xe541c9847b1442) (w 0x2a1e46489af12a6 0x26bc4a98af51441 0x1c241e84a939192 0x5fc44e4aa18792)))))) (q (q (q (q (q (w 0x227624b849f0942 0x23fc24e86fd13ad 0x2ec0b4825513e2 0x227423e854f042a) (w 0xfd44db884704ca 0x33c51085bb075e 0xb7450c8a2f07aa 0x254c53788c9089a)) (q (w 0x5fc480489d935e 0x211c24e82650b16 0x1554160837905fa 0x16ec4f3854f0632) (w 0x2ec4a883d5019e 0xd6c01487a7136e 0xb7450c8a2f113a 0x254c53788c9089a))) (q (q (w 0xc6447a4901935e 0x11f424b82fd0582 0x2864510889d1202 0x23244d7895305ba) (w 0x24061aa89ae913b 0x254612b8187137d 0x12842c687070c76 0x211c1ea89550b76)) (q (w 0x14bc42149d7889a 0x1bf426b89a909de 0x254431b88ff1386 0x22744aa895713ae) (w 0x33c1ea8a211382 0xde44238265060a 0x240418c89b707a6 0x254c1e488c9135e)))) (q (q (q (w 0xa40b448ff889a 0x23fc2a9835b0176 0x28841e98479145e 0x227446489af12a6) (w 0x153c14489ee91ff 0x1e9c05f87e30aa6 0x21244cd89ed0efe 0x28a419f89bb01ea)) (q (w 0x227422685bb0632 0x26bc47f82d705be 0x2ad2480c8c912a6 0x16427487e309de) (w 0x1dfc05c82150f4e 0x10941e6854f01ea 0xeb41d889e71092 0xb7c2dd89b11526))) (q (q (w 0xb5c48082c11192 0x11344a989af11fe 0x254423c871092a3 0xb5c44e89010582) (w 0x24064a989af11fe 0x178612b85e10921 0x10942d582890efd 0x3e4212877e92a3)) (q (w 0x13642d2827a936f 0x1ad44e686bd0bca 0x275c0dc89be93af 0x275e4aa84a10916) (w 0x26ec1fa8901149d 0x254c4d788ff05ae 0x245c4a843f59192 0x12844eb848b0d6a))))) (q (q (q (q (w 0xb0c2dd89b707ea 0x255448089571382 0xb5c4dd8849113a 0x113446489af11fe) (w 0x12ac4de43f592a6 0x122c5c781b50436 0x1acc4b7827b04f2 0x1c5c38682890bca)) (q (w 0x16ec21289510efe 0x20f4464840708ae 0x155c1ce844d0f4a 0x1f8c4db83f5108e) (w 0x27044ab89bb1092 0xb0c44e89551192 0x254c4d788ff05ae 0x86e2268901108a))) (q (q (w 0x10641e680591449 0x86c4d883ad09da 0x254c47f82df1192 0x2274480847b135e) (w 0x27b449e87a680b3 0xb0418c82df0832 0x254c47f82d700b2 0x1664d788c9089a)) (q (w 0x7cc0fb88771315 0x61c24886bd0c4e 0x22c16089bf067e 0x1e9c16182d700e6) (w 0x1134561835506b2 0x23d44aa838d072a 0x232402c8413135e 0xe4c543895712a6)))) (q (q (q (w 0x104c4d788f512aa 0x1664a988c900b2 0x8a210dc0bb02d1 0x154c2a583f58486) (w 0x22761c985528f4f 0xe4c2a582430aa5 0x23fe0e489809193 0xe4c46482290aa5)) (q (w 0x240651489f29193 0x125c24f81a10319 0x2546322827a927b 0x254e3f181b91081) (w 0x24024aac46d09b9 0x9da480c3cd13ee 0x255e0f886458c8a 0x138a4c5c99d03e1))) (q (q (w 0x136a169c4ed05a6 0x26be0f8899d8d92 0x127a4d8c2fd0939 0xb0c24849b785ba) (w 0x270616d82c0937f 0x10f24ebc2dd1279 0x14fa4f7c5b9067e 0x80439949f188de)) (q (w 0x15545878526944b 0x2a1e2ce859b0942 0x1836157860d05a1 0x150a453c8a71351) (w 0x189c0f749a99312 0x2a9611082529527 0x2602555c3c306b5 0x1272558c2b508fe))))))) (q (q (q (q (q (q (w 0xbe41e84ab585ba 0x61c2384ac585fa 0x2b7e4e686b4958f 0x13ae18f833f09d5) (w 0x127a322c64503e9 0x149a015c02b005a 0xb6c1e84ae98942 0x2bc60c3883e95df)) (q (w 0x2bd657982f906b5 0x1c12582c4b50931 0x12640198bd1033e 0x85c14182768e0b) (w 0x26c616c89b0961f 0x260258bc2d911f1 0x47a031c06100c6 0x150207fc0ff018e))) (q (q (w 0x13042974b1b88de 0x23544678598963b 0x152c0618723119f 0x16e258fc56b0a9a) (w 0x2c7a593c50915fa 0x30c59387230f6e 0x2c7e2b5854d0a96 0x15342a580c3119d)) (q (w 0xcec27648cf8f6e 0xf0c1724b2789ca 0x70c0018b01127a 0x5e415d85050992) (w 0x30c593822902f6 0x138c19081c285cb 0x23540bd859905ca 0x30c4678b270452)))) (q (q (q (w 0x1cda172c54d0a96 0x6a467c08900ee 0xdb42954947928e 0x17241b485249653) (w 0x2cae04489608a4b 0x1de259ac0e50779 0x1e1a59bc7dd01f2 0x1c8a59cc7eb01f2)) (q (w 0x15342a580c305ca 0x1c8e0728a4885cb 0x2a225a0c3690699 0x27442de4a898b92) (w 0x2c00386a693a3 0x2c003879496a7 0x1c544664b5b801a 0x11dc24f48cd8a9a))) (q (q (w 0x2e1623b849896bf 0x15f224fc2c3093d 0xfbc3ae457d8762 0x140c2984b8b9072) (w 0x2e76358817c971f 0x2e8e134826b000d 0x29525d5c56b0b71 0x145252ac30f060e)) (q (w 0x155450a4bad867e 0xaec15e8442942b 0x2eb65d685b8976f 0x15325e0c36908c9) (w 0x149a5e3c247047e 0x257424c4bc98946 0x6741564bcb898a 0x12d42984bcf833e))))) (q (q (q (q (w 0x2f76377854497af 0x16e25efc4c316b9 0x9a42cd4be18a06 0x2a3c4e684d897cb) (w 0x9ac2cc4be78372 0x2fae186840e97d3 0xe6c5b9800505cd 0x17042788a5a97df)) (q (w 0x2fc623b82e494b7 0x22425f9c1b909b1 0x70a5fac2fd05ee 0x241144bf780ba) (w 0x2fee0ce803297f3 0x8a2269c3e309a5 0x11dc58f4bfd8186 0x141425b82c097ff))) (q (q (w 0x300e001893c9803 0xd62602c4bb0581 0x171c4394c078646 0x2962604c9371092) (w 0x1d52455c46f1156 0x22fa605c7ef07c6 0xf7c42348bf87ba 0x207245fc8bf0ed6)) (q (w 0x22c645f88291162 0x22fe3ac83df100d 0x2a12606c5e70b51 0x1d92607c3c905f2) (w 0x2112608c84107be 0xfd2609c76907be 0xe3c1e6854b0176 0x2bd21fac7150f6e)))) (q (q (q (w 0x130c29a4af58576 0x305e0a18658982b 0x2e8c005800d0db5 0x167260cc26b04d2) (w 0x1cc260dc3c905f2 0x27ec235473196de 0x307e5618a16983b 0x30861fe83b10b35)) (q (w 0x1a4a3ebc3c50fad 0x17044f4469388a6 0x1ece00687b293d3 0x27725a8c5bf16a1) (w 0x115c59a49dd8b82 0x113e2278a90966b 0x2d22530c45114c1 0x116454f4a9188a6))) (q (q (w 0x231e22988c6953f 0x2d9258cc1431631 0x112c2924b4988ae 0x2ac60b18ab08a4b) (w 0x306a5b2c5c91781 0xafc5754bc187f6 0xe26159838895d7 0x268a5b6c48516d9)) (q (w 0x171445749a38b82 0x28d62df8a34915f 0x2b6a342c2bb0d09 0x11643d74adb8b92) (w 0x2cee2418b3a8f5f 0x1582256c4810959 0x115c3e545618906 0x4de22a81368f97)))))) (q (q (q (q (q (w 0x2a1a350c5c10d41 0x140754a878b82 0x17045b140e981d2 0x2d8e1fd8adc81d7) (w 0x2d925a0c44b1681 0x17145b84b658896 0x2b6e2258ada96e3 0x2f1251dc4511475)) (q (w 0x10541974bc58576 0x51c3c6405b80b6 0x16042a644159092 0xa45a64c1b8e2a) (w 0x308e06a8754969b 0x1d2a612c46f0919 0x123a613c81906d6 0x1ac42394c298592))) (q (q (w 0x19d633a834e9857 0x30b624c8ba90999 0x2fde2728bf709c5 0x2e0c02e81d50385) (w 0x291426c4c2f9242 0x2c9c28c4a458bd2 0x343604c3189ca 0x2072360c0070016)) (q (w 0x30ce422882d089e 0x30d641385571055 0xfa61bc0b901cd 0x1b3426e43018602) (w 0x30e61bf853e8d9b 0x5aa61dc43313f5 0x30f6003800b001a 0x20522bfc3ab0afd)))) (q (q (q (w 0x113a61fc74706da 0xec45414c4181ae 0x310e25185889507 0x47c06380c900c5) (w 0xe4c2a54c458242 0x31261c98030988f 0x173e4ee85cf13d1 0xf341e982f713e5)) (q (w 0x312e1988a0093d3 0x166a626c3e3089d 0x14ca627c577075a 0x77c2724c518a22) (w 0x2a545a84c539862 0x28542d54c558b7e 0x1a643868a15881a 0x14ca62bc8c11136))) (q (q (w 0xc8c1744c59841a 0x1664177859c98b7 0x952177c26b097a 0x30342a04c5d8442) (w 0x317e1348c3c981b 0x280a5f4c59917d2 0x1c1625a8bd10e0a 0xd6a5e8c4570eb5)) (q (w 0x27ec49f4c6185f6 0x106c1608bd105ae 0x1d7249fc059083a 0x24fe49f8bd188a6) (w 0x24fc631c4590eb1 0x2c0068750927f 0x1c36d4c65800e 0x59a36dc00d0016))))) (q (q (q (q (w 0x1e6a633c00d000e 0x1e6e006800b000e 0x14c2634c187101d 0x3052635c5990b66) (w 0x14342994c6d841a 0x31c62bb82c118df 0x16e42868c4f0581 0x313e29a84c118e2)) (q (w 0x31c62dc852d0b31 0x1df2639c88303e5 0x4ec4638c7581f2 0x6e44ce88ca98ef) (w 0x31c66388c4e933b 0x7ba63cc4b50065 0x11bc0c385410dda 0x7dc1108c790d3a))) (q (q (w 0x81c4a281b9187a 0x59c4d586db0f2a 0x34005800716a6 0x15542b58579187a) (w 0x313c1038c6d18e2 0x15042508af68ddb 0x61c45486ef091a 0x1a74324864708de)) (q (w 0x8840dc8c7904ee 0x9fc4d586db128a 0x247c5a9816716b6 0x2c0038c3d0f66) (w 0x1bb41488295001a 0x2bde37786048f2b 0x3e43c24c4f8a82 0x31c62b5859898db)))) (q (q (q (w 0x20b263dc92308c1 0x31d263ec80b061a 0x130c6354c75821e 0x1bb63768795041a) (w 0x94a3cac2a10a61 0x273e0c38bf3139e 0x1e7c072830d0dc9 0x69460f8c0f0f36)) (q (w 0xa8c2ca826904d6 0xcbc03886ad02a2 0x26ec33583a90f46 0x130425a82c116b6) (w 0x23c4632850d0a5a 0x1c28186db0dea 0x9ac287800b001a 0x1bb260fc6ed04d2))) (q (q (w 0x11bc4e746018c02 0x1a745ad89cf8442 0x1a9c60f86010066 0x3400386db123e) (w 0x143c61e800b0f66 0x9a412d84ef0a06 0x2cc2300c6ed04d6 0x66425983350742)) (q (w 0x13742a2854105e2 0x273c0f7848d0922 0x22a447d846f0372 0x18cc4c486371386) (w 0x1a9e0c3822104a6 0x2d6c35389ab1831 0x195c34e891f16a6 0x146c0b481670d02)))))))) (q (q (q (q (q (q (q (w 0x9ac61e825b0b06 0x9a400386ed04d2 0x9ac00586ed04d6 0x9a400686ed04d2) (w 0x30f463c86ed04d6 0x2514376826904d6 0x195e376826b04d2 0x1bb4298859106f5)) (q (w 0x180432b8295040e 0x180603d88148a63 0x195e07280d50eb5 0x9f2340c1871415) (w 0x28da353c2551236 0x1f8c3aa85c707de 0x1c47846ed80b2 0x1dd2478c00b001a))) (q (q (w 0x35c3ef494581f6 0x3543b14a0b8eaa 0x5240a5873c9663 0x7c446188c696a7) (w 0x3e005800e9833 0x2c00680070d39 0x307e13287648d3b 0x61c4ad4c6b90ca)) (q (w 0x1ccc3f380d500ee 0x1dc60c4c7f8eaa 0x2a4e54985bc9903 0x5346404c83830e) (w 0xe4c4804c858372 0xbe417e8874990f 0x5a41928c0e9913 0x21d42a784930176)))) (q (q (q (w 0x2dbc1d887111892 0x321c4f38c890582 0x22620b4c3931452 0x296244ccb650112) (w 0x39412b4c8b8b82 0x7bc02288fe991b 0x96c156404583e6 0x177c0a0825311ff)) (q (w 0x9fc13988f70276 0x324607c8c16991f 0x96210dc21b0799 0x32560558c93843e) (w 0x12140c9823b02e5 0x2d7625e8b5c992f 0x2a4264cc0891015 0x12245524c9b9462))) (q (q (w 0x16f437e863b0b12 0x15545e644899136 0x232c0c38856979b 0x13c45f94c9d83e6) (w 0x3286164834e993f 0x4ea252c4a5081d 0x1c92651c10f00ee 0xb0417c853505ee)) (q (w 0x6e4640472586aa 0x50410887c70e72 0xc8c4034ca583ee 0x16962d28588994f) (w 0x306a654c8b10b19 0x73443c42498492 0x736295852706de 0x32ae131825f0bb5))))) (q (q (q (q (w 0x1232656cba90581 0x2972657c4a3030e 0xd6a658c827186a 0x2344b44cb380e6) (w 0x32d60398b6692d3 0x1d6a65bc10f070d 0x270c26c4987930e 0x26f64de83869973)) (q (w 0x2b0a384c3250e11 0x11dc5454ac38646 0x2a2e0bf81871042 0x173265dc32506b1) (w 0x12d42cc4cbd8216 0x13c465c8c8a997f 0x14d4249835a9983 0xd9e1b385bc9987))) (q (q (w 0xc8c40d810f1559 0xaf43924cc5860a 0x12844b8472585d2 0x331e18d84e892e3) (w 0xc8c4a44cc98a0a 0x15542d54ccb91fa 0x333644d870d0a9a 0x206c4a4810f0e31)) (q (w 0x154c38a8398999f 0x334e32b825699a3 0x23be1ba855511dd 0x285648b89251429) (w 0x3e466ac4210ef5 0x9ec476813e99af 0x43c66b881a99b3 0x2f962b78be499af)))) (q (q (q (w 0x2ed266dc0e10b99 0x2ed62e1844d021e 0x29824c2c5551309 0x9c455c4cdd9462) (w 0x33860cc858899bf 0x25222b4c3a10ad1 0x2aba671c059083e 0x182c54f4ce58222)) (q (w 0x33a645b8a9e99cf 0x14d2675c2950f3d 0x1c12676c825126a 0x1c1623b88911642) (w 0x123424882f10965 0x87c64a87188967 0x2fca64ac5bd0c76 0x11cc0c14cef89de))) (q (q (w 0x17342eb85e90d5e 0x14cc4b18ad299e3 0x33d60d2853699e7 0xca67bc21114bd) (w 0x11dc6178cf98a5a 0x33f6131898099f7 0x178c67fc8d30eb5 0x6040e889809a03)) (q (w 0x7c40fa85ad030a 0x87c085835900e6 0x1fd413b8b0f04f6 0x33c2681c79d103e) (w 0x85c13a813f01c2 0x38412f8cfc99e3 0x3254678825904a6 0x18ec46085e3030e)))))) (q (q (q (q (q (w 0x6dc47b89eb0b7a 0x22467f4cf18362 0x11dc4cc4cfd900e 0x98c0c082529333) (w 0x1c545dd82c09a0b 0x1374278846d104a 0x340c182831909b6 0x206c4158277042a)) (q (w 0x208c0dc827b021e 0x340668088c09a07 0x17a45f981990b49 0x87c46685cd08da) (w 0xab412d8253042a 0x9fc0dc81ef03ee 0x87c55745a5850e 0x6042d24d07820e))) (q (q (w 0x7d409782588b4b 0x6140c08ab09a13 0x9dc08582871a12 0x189c5878d07155e) (w 0x342e2de85e50c76 0x98c06d80e11561 0x18ec0c3848904b2 0x2a92244c2210b7a)) (q (w 0x1ac465585db0302 0x3154141848908e2 0x18ec3ce881f099e 0x342c0d881b70b7a) (w 0x6e441144898442 0x201c66283589a17 0x33fc662c0730112 0x11cc0cc848c99ff)))) (q (q (q (w 0x17642e686b10bd2 0x7bc0fa807d0106 0x94409f4d0d830e 0x1f1a688c1f51a1f) (w 0x230434c85e319fe 0x344e3ef882b0b86 0x65c27884f70405 0x174412b85a90c56)) (q (w 0x20c03b812f0aaa 0x11e40f781f50a9a 0x33f2315c487030e 0x85431588211a06) (w 0x1fd413d82770216 0x208c41585c30f3a 0x17a40cb8cd28c57 0x7d403e80830b9a))) (q (q (w 0x1e7440f87f503de 0x1f46878aae99fb 0x6042f485cd0216 0x18ac1438cfd030a) (w 0x1c344e68b0f1a26 0x178c313863b0bca 0x16f444d8a8f1a0e 0x1e7440f87f51182)) (q (w 0x20ac2e187df0f8e 0x32f60838cbc8c57 0x20742e180591a01 0x1a640dc8823198a) (w 0x20742e180591182 0x16440e862b1056 0x17a2315c7c70fbe 0xa1c0c28181197a))))) (q (q (q (q (w 0x2abc13b8b0f1a12 0x16f42f2863b0c4e 0x1a642f18cfe998b 0x33140dc88231182) (w 0x207c3ce85c30442 0x207431588270fea 0x1f7c41587c700b2 0x1f463e8859c8c57)) (q (w 0x1f1c4cf89991041 0x23f4665864911f6 0x20a42df88eb151e 0x23f46658b971056) (w 0x20a42df88eb151e 0x14cc41249999056 0x7dc2d684ef09e2 0x192447d85bf03e2))) (q (q (w 0x16b613d86430e1a 0x1f144ee8af51049 0x1dc39c815b08d6 0x266441185ad00e6) (w 0x1c3454788fd1292 0x1f1c13d864311d6 0x16fc3ef862b19ae 0x14622d6c82b1052)) (q (w 0x5ec617843319f6 0x233460d82ad02f2 0x133c686882108ee 0x1f1c3ce881f0fea) (w 0xa0c143827f0a72 0x16b4144877b02b2 0x27ac2de86271a0e 0x16fc557821511ee)))) (q (q (q (w 0x18ac66b882b1052 0x169407845198fbe 0x208c688807d0106 0x18ec37e89cd0a32) (w 0x2a3c55785e30c4e 0x1fd446085bd1136 0x335c3e3879d103e 0xa0c14388290b7e)) (q (w 0x16b4144877b02b2 0x146631587df1056 0x1dec28c84211291 0x20ac3ef85ad0512) (w 0x11dc66645198c56 0x207c3fa8cf11042 0x6e441185390f3a 0x16962df8719042a))) (q (q (w 0x7b4078826319a5 0x1fd438c85a50106 0x6dc66b879d103e 0x16fc2de863b0362) (w 0x16b606d8cda8b4b 0x16b409f81ed04b1 0xa0c1378d050bd2 0x16f42f1863b0b4a)) (q (w 0x1e7440f87f51182 0x6c40db85bf19ae 0x1dc407187388b4b 0x1acc36e8bc90402) (w 0x1c9441284a3091a 0x1a1423684ef030e 0x1c3c27684e91042 0x169447e89491996))))))) (q (q (q (q (q (q (w 0x14640d781b91046 0x20ac3e388290b7e 0x33b228cc7df0c56 0x7c40fa81f7030e) (w 0x266635b8cf28b4b 0x2e5e235899f8422 0x2f2603b873902b6 0x2a3c2e088250b4a)) (q (w 0x333632488eb11f6 0x178c66dc657027d 0x280267ec62519e3 0x56467fc46b0866) (w 0x9ec144877b1a03 0x11aa666ccd7199a 0x341e0ad8d038706 0x34360f882010b49))) (q (q (w 0x1dec686828912a1 0x341c39c842100ee 0x333666b8ccd1292 0x2302686c4730919) (w 0x11cc2594d0f99e2 0x176c35886c51a23 0x7cc0fb81fd19da 0x160c29c879d103e)) (q (w 0x6140c080f09a27 0x4fa68ac1b1036e 0x1af42f488b70b5a 0x207c3fa8d1303fa) (w 0x38a689c1f30f3a 0x1ce429985051402 0x34540f981f71a26 0x85c68785c1104a)))) (q (q (q (w 0x335c3ce881f0fea 0x6e441181b1036e 0x9e4678864a9a1f 0x33f46874cf199ae) (w 0x33ea678ccd719e2 0x20944108ced1516 0x230412c85c1030e 0x4fc30285e30bbe)) (q (w 0x335c678826f0cae 0x146466681b91046 0x1f1c3ef882b0c56 0x33b6500846a9517) (w 0x201c39c815b048a 0x33c6039808900ee 0x7cc12d86570c69 0x1c944128201150e))) (q (q (w 0x13bc14481871402 0x1ce43bd88210d0a 0x341c210870f09d2 0x2a2c47e89491996) (w 0x6bc0dc882319e2 0x20ac3e38519199a 0x2d4228cc7df0c56 0x9dc31ac6430e1a)) (q (w 0xa2466a47258442 0x33144a4872511fb 0x1e7440f87f50b7e 0x1c9641382211056) (w 0x169632488fb0b49 0x56c2358b6f06b1 0x33c4403873915ea 0x1694039808900ee))))) (q (q (q (q (w 0x8844128cd704fa 0x1dc10089568b4b 0x341c3bd87390512 0x170466289490842) (w 0x1fd439288290b4a 0x884415879d103e 0x1bbc65845a5904e 0x16fc41388f70912)) (q (w 0x3032244cc351056 0x13b4277846d11fa 0x12244a48ccb09d2 0x88441585bf186a) (w 0x335c38c4489904e 0x1c941398cda8e4b 0x209c11088c10bc6 0x61c5f688208e4b))) (q (q (w 0x8843e3865704b2 0x23f45938a0091fb 0x9e42d1854108da 0x181447589890bbe) (w 0x209466b8cdb0c06 0x88441587250b82 0x12244148cf1104e 0x16940dc8823035e)) (q (w 0x80429347258f8e 0x165c4b284a1126a 0x121c4e485550c92 0x11b423d8289181a) (w 0x13b43bd873909de 0x341c2748a0119ae 0x2524665841d0842 0x122441487250b76)))) (q (q (q (w 0x16940d781b91046 0x18ac28c88270442 0x122641587c70fbe 0x95a1f5c3eb08bd) (w 0x6e44e84519936a 0x176461581828b4b 0x16920c1c21f01e2 0x2c7c48f8823042a)) (q (w 0x1664250848d08da 0x23dc4f581870ad6 0x1c965c788248c57 0x15a62a085690a89) (w 0x24d637c88fd88e2 0x255e2f485db0c1e 0x11dc2a689850931 0x175c0db8ce4930b))) (q (q (w 0x15142ac80ad070e 0x198454789890a82 0x444215881a8cc3 0x7d409785188223) (w 0x27460c3851984f6 0x7dc25084a30e49 0x5400e81f3091e 0x7cc0fb8b8e803b)) (q (w 0x12842518019104a 0x1ac4239848d0922 0x60c00e82571956 0x208c4e881b70362) (w 0x61c3ce881f0fea 0x14660dc85188307 0x6c412f801d1301 0x34141298259036e)))))) (q (q (q (q (q (w 0x1e7440f87f504ee 0x8840c1401d830e 0x27ac28c8823003a 0x325447586270c76) (w 0x61c54785bd11ee 0x60e1488cea803b 0x8542a68555130d 0x208c23b88f7111a)) (q (w 0x2a3c47586270a32 0x7441085bd0c76 0x26d412945198b8e 0x171c2de863b0a32) (w 0x1c9607c877a8a33 0x13cc41289d30cd5 0x1abc0be8bf309de 0x1c9408885d701e2))) (q (q (w 0x34544c2827b1046 0x1fd410a821f049a 0x208429c879d103e 0x1c960c0818502fe) (w 0x13bc25085271049 0x11dc49084991356 0x208c0d781e71303 0x5fc39285a504ee)) (q (w 0x23ac00e88210a32 0x23dc4468a8f139a 0x14662e3889b0dba 0x15024c3c9b51549) (w 0x1abc0b984710ab6 0x274408385d693a3 0x6dc0d88987030a 0x27242d282771a0a)))) (q (q (q (w 0x18ec28c88270442 0x2a3c2de88eb1312 0x1e7440f87f5003a 0x16424487c70fbe) (w 0x7640e88290b8e 0x209428cc5030a65 0x2e3a4c3c1f703f6 0x12842518825041a)) (q (w 0x1e7c28187ce950f 0x128c54388250306 0x20941038b8e950f 0x2a1e25084a3150e) (w 0x21c49e82d9100d 0xb4a043c7c70022 0x3c40208081194e 0x7d40f78987010e))) (q (q (w 0x1f7c3ce881f0fea 0x85438a82c10f8e 0x10623b8489038e 0x2eac48f850b08f1) (w 0x94c0c1879f042a 0x18ac12d826904d6 0x16f431d8187090e 0xc8c5a088068103)) (q (w 0x333c2768087860a 0x9640978823035e 0x8844e485a504ee 0x18ec040882708f6) (w 0x2a3c2de867911d6 0x172424381871182 0x2fa2040c531104a 0xa540c1862b897a))))) (q (q (q (q (w 0x2fcc2778baa930f 0x2a2e2b5846d130e 0xd2c46a8a2318e1 0x2a2c2a587110186) (w 0x85413b86491386 0x2ffc41181b90ad6 0x2d463e387df0912 0x2d4448f8af91515)) (q (w 0x20942e48bff1046 0x207404088210a62 0x1f7c3e3848900b2 0xe844de4af9803a) (w 0x11b42a085450476 0x333c203808709da 0x96409781f303fe 0x1e7440f8aa5192a))) (q (q (w 0x262446086790e32 0x208c2de863b0c4e 0x9dc0d881af0b4a 0x8842e48a8f11d6) (w 0x7342508be8810f 0x175c2dc86d70a16 0x15142aa80b1130e 0x1e743fa846d0a82)) (q (w 0x14c441285c90b42 0x13bc57446d79046 0x79c36b84e50932 0x6dc043817f030a) (w 0x1b744118277035e 0x169438c88eb1312 0x209c1108a8f1136 0x1f7c040882115f2)))) (q (q (q (w 0x20942e487c700b2 0x2074244801d0a62 0x20c03e85d6803b 0x7fc043c1730103) (w 0x73c0d881ee8daf 0x20a42e38ca8930f 0x1d410149bd903a 0x12ac2f580f10c5a)) (q (w 0x95c00a89bd0946 0x61c3ce881f0fea 0x21a03ac2171052 0x1e7440f87f504c6) (w 0x7d40f78075010f 0x20a410b821f04de 0x1d60c38987111a 0x14e42678a871a19))) (q (q (w 0x2abc09781f484c7 0x98c41181b90957 0x94c12c8cab0d62 0x18ec4f5898700ea) (w 0x171c2de88f70c4e 0x1643ce881f1052 0x1e7a03ac187103a 0x1284638826904d6)) (q (w 0x2c7c285846d091a 0x152c0bd8bfc84c7 0x11e428ac515123e 0x172447b89eb04c6) (w 0x15ac5d58825067e 0x12243ef80750a62 0x7413f881d00b2 0x1d63e38187090e))))))))) (q (q (q (q (q (q (q (q (w 0x98e2de86270955 0x16f431d8ab71549 0xb42255c8290b8e 0xda41b886d30c22) (w 0x1724247852b039a 0x18fc068826685a3 0xb4425385ed008a 0x8e40c381f3002a)) (q (w 0x7dc0f48c8e81a3 0x96413181b901a2 0x27ac36e8987154a 0x226c2f186270c76) (w 0x172446085bd11ee 0x12ac2c18531104a 0x61c03a88270442 0x1f7c3ce881f0fea))) (q (q (w 0x16424485a10f8e 0x104203ac01d103a 0x104078881b008e 0x15541ba85890332) (w 0x1fd423b854d0aa6 0x230434c879d103e 0x7bc10a88f7111a 0x7d431d8257002a)) (q (w 0x1f7c2de86270f8e 0x3c42aa8ce08083 0x137427780470b72 0x20435740d197e6) (w 0x208c06881e982fa 0x21c12b80150082 0x9c413781f503de 0x207c3fa8217043e)))) (q (q (q (w 0x2a3c4e6827f0f3a 0x261c47b888d0c76 0x20a42e385bd0c4e 0x1d441084ab104e) (w 0x1f1c02c881d003a 0x94a020c4890fbe 0x16f431d8041156e 0x16440e88290b8e)) (q (w 0x2fcc0238b0c8083 0x73c0e988cb09b6 0x232c2aa8bbc810f 0xcd402385b90a02) (w 0x5f45f984dd09de 0x17a42ed860f0db2 0x2614411808701e2 0x85c10f826f049a))) (q (q (w 0x1e7440f87f5042a 0x5fc410827f0b42 0x34629c8181030a 0x2ea408789bb1035) (w 0x147c28042d188ee 0x17642aa86d90b12 0x13bc19a804b0b72 0x12e2d08bf309ba)) (q (w 0x44608081110ef5 0x21c2ec8b9d0095 0x95409780ab1196 0x9fc088879d0fea) (w 0x194407e828c8097 0x208c4da804a810f 0x27344108aaf05a2 0x16f431d8627151e))))) (q (q (q (q (w 0x12e29c88f7111a 0x6e40f389811045 0x2084068804b035e 0x16f43138a8f139a) (w 0x226c36e88f7111a 0x175a025c18502fe 0x7c40e789d10216 0x207c3fa812f0156)) (q (w 0x189c54789890f3a 0x171c1108aaf0b7a 0x3444da8cde81a3 0x171c1108aaf099e) (w 0x150c1f28cb681a3 0x1a0c2f4823d1466 0x232c2ec85cd039e 0x1fd462e812f0156))) (q (q (w 0x2a3c4c4879d103e 0x171c2de863b0c4e 0x208c08889b50442 0x8842e38aaf01a2) (w 0x156c2ed40ab904e 0x2b423885430d62 0x2a3c4c489d10cc2 0x34455b8ab881a3)) (q (w 0x6dc0d889d10bae 0x209c11080ab0372 0x1040c281810096 0x20a42e38a8f1312) (w 0x1f7c3ce881f0fea 0x207402c84890f8e 0x208a020c075003a 0x209c5ff891f1516)))) (q (q (q (w 0x1452055c2150442 0x2eac411833f1516 0x1f1c3ef8bff0ad6 0x1224298801d04fe) (w 0x34603a88210082 0x1b4a168c6b11269 0x65c0cd81cd0b5a 0x6e40db82d10bb6)) (q (w 0x94c12c823904c6 0x1e7440f87f5130e 0x18ec3138a8f1312 0x172444d86dd0b7a) (w 0x1e743fa8772839b 0x149c17a84b084c7 0x74e0e781d30a52 0x74c2f680871561))) (q (q (w 0x1b1437c85690222 0x195c66f823904c6 0x16843ce881f155e 0x262429888250b06) (w 0x2734055889b0dba 0x3172043c821151e 0x1ac42ec8239015a 0x8f42a0854308e2)) (q (w 0x6e40db81b112ae 0x7340c28181010e 0x18ec05580d1104e 0x2a3c2de89cd1312) (w 0x1f7c3ce881f0fea 0x208400e80590b42 0x17243e380750b06 0x12240208531104a)))))) (q (q (q (q (q (w 0x15c4656401d903a 0x335c13d404188ee 0x95a03ac61f11d6 0x23ac31d827b025e) (w 0x2522043ca8f0b7a 0x1bf4160889b038e 0x11dc4c28ba90e2a 0x209c0bf81871042)) (q (w 0x34631d8cd28157 0x1e7a088c0ab0b7a 0x81c10681830f9e 0x4420e6c5030a32) (w 0x88410a882319c6 0x9ec48d82568223 0x7d404381310266 0x1c92043c1b900ea))) (q (q (w 0x23dc47589cd111a 0x61c1108827151e 0x21e088808719c6 0x56c088c99908d5) (w 0x7dc03b87390263 0x6e403a81f503de 0x4ce1d68cf280eb 0x94466b8bc919b1)) (q (w 0x73441181b900ea 0x21c2dd85c5104a 0x7ba03ac221104e 0x189c4c381f50dae) (w 0x21e3ce881f0fea 0x21c131cce30b79 0x73441285c50156 0x3441314087904e)))) (q (q (q (w 0x61c671804a8157 0x88403a88270156 0x204329828c8097 0x178c4c381f5182e) (w 0x95c31b863911f6 0x1e743fa875b0cae 0xbdc23540ab8b42 0x206c29a849d194a)) (q (w 0x208447c841f096e 0x2094055817f030e 0x208c02585bb0b8a 0x1d4138826f010e) (w 0x87c10b82151052 0x182c09f404b8442 0x1f7c4da804a80eb 0x20a400e84890f8e))) (q (q (w 0x21e32b82548097 0x98a055c6470bbe 0x1a9a068c0870c76 0x208c0dc8cd70cae) (w 0x3442e28825039a 0x12243e387df136a 0x7360258829003a 0x2742055c0ab1391)) (q (w 0x341412985d7030e 0x36c0dc81b70362 0x2abc4c4863b01c2 0x98e54785bd1572) (w 0x2ae4138cd70155 0x26ac2dc846d1359 0x6bc0dc88230a06 0xb46475898904fa))))) (q (q (q (q (w 0x9fc1688633010d 0x98c2e288250156 0x207c3fa8cd719c6 0x1f1c41388290f3a) (w 0x20a402581cd136a 0x12e00e84890fbe 0xd2c500856508f1 0x142c28988f9085a)) (q (w 0x60c3cf8bab083e 0x21e2b5826904d6 0x21c055c5dd0c29 0x21e025801d0912) (w 0x333a068c22101a1 0x255a0c1c221083e 0x6e40d88259030e 0x18144c589890bbe))) (q (q (w 0x52410081350c06 0x167a09ac22100ee 0x98409a873902b6 0x60c11c875b0cae) (w 0x16843ce881f01a2 0x335c29888250b06 0x305c21a877a81a3 0x272432585e30eb6)) (q (w 0x4d606885bb19ae 0x4fc13e8cf11a15 0x18e431985e311d6 0x23ec46589568307) (w 0x1dc10082851312 0x1ce43bd86030c0e 0x5040ad81590272 0x61c2cf879d103e)))) (q (q (q (w 0x317412c823904c2 0x4d43ad86570306 0x168466b80d10b76 0x88429888250b06) (w 0x1f7c0258087104e 0x7600e84890f8e 0x2852025c8c303e1 0xc342524087821e)) (q (w 0x43c481808681a3 0x4d61868692810f 0x60e0ea81df09d1 0x14cc29a851117b1) (w 0x77e0dc8276839b 0x185463882fd0cd5 0xb4603d834c84c7 0x159a020c5090081))) (q (q (w 0xbd62c4858d0746 0x14d21b8cb6b0a01 0xbdc24e43a3896e 0x12ae2bc8bac8913) (w 0x231a258c2c70915 0x131416045118112 0x145618689ca8a27 0x232a2adccb509b5)) (q (w 0x8922b3c1b912a2 0x12e429a42258c5e 0x4f446181f48ad3 0xabc15983c08c23) (w 0x58405782248c5f 0x39453f8474815f 0x18fe45b8474844b 0x2f5a330c2c91341))))))) (q (q (q (q (q (q (w 0x150a353c1e303ba 0x1dc39546d7979a 0x1be62e088428db3 0x16641d682fd0801) (w 0x83c29a47258b36 0x22409e420f8986 0x1c123cec0d70eb7 0x2c6334705896a)) (q (w 0x1f1e2848cc68f3f 0x14aa40eca0d09c5 0x61c48846e38dc6 0x21ac28188649043) (w 0xda42208b649207 0x1e1c07d88348883 0x246e66e890a9223 0xacc3fb8a3b0ff9))) (q (q (w 0x254645b890a926b 0x26060c38c73091d 0x1de24c2c2150e31 0x161a4c3c809020a) (w 0x7c24c5c4850902 0x12d42ce49ab84e6 0x26d62f1890a935b 0x2d2c4928333081d)) (q (w 0x3400749bd951e 0x90c3d9400f800e 0x28562bb859a9397 0x9624cbc99710c9) (w 0x1a404f497d92fa 0x2a2e1108718950f 0x166a1f5c36507d5 0x61c6144ab78ade)))) (q (q (q (w 0x2044278881295d3 0x1c00686ac95f3 0x3435546ad8016 0x1512355c00b000e) (w 0x23ca586c22106fe 0x23ce3d8884f0ffe 0x16625a8cb270581 0x6e45714b6b8ade)) (q (w 0x6e4366869295c7 0x7560ea879e8d9b 0x1a6a5c7c1871849 0x29840a3895192a2) (w 0x21842988864977b 0x3ec3d74bc990ce 0x3466847af861a 0x328c3a14bcd8f66))) (q (q (w 0x51c63b4bd98fd2 0x1f84404877d0112 0x2fb61038c3c97d3 0x2ff614a82911879) (w 0x30360a3814d0e55 0x30a60bd82911759 0x25aa615c18d1859 0x1fbc439878b01f2)) (q (w 0x17242e1886c986b 0x1fac0dc886098cf 0x323e46387f098e7 0x84e0bc817b0425) (w 0x191264ac0890fb9 0x28943f546458372 0x32960a38a66944b 0x1caa653c1450efd))))) (q (q (q (q (w 0x2ce4100873301f2 0x2f665ec88329953 0x1e8a656c3df146d 0x1e006800b000e) (w 0x2e0a581470e99 0x2a72658c5030a39 0xfbc40b4cb5966e 0x144441a43ef8eb2)) (q (w 0x43c3f74cb78fd6 0x1dc3994cc79072 0xfbc1b488869997 0xfbe22d846308ca) (w 0x221e0a6814b0e51 0x33363ac81510ef1 0x333e3b381510f0d 0x33609383b30199))) (q (q (w 0xece0aa82050559 0x32d2668c7b3123d 0x140c5fb4cb59656 0x33561fd84c899a7) (w 0xeca647cc8f1075 0xfb41c443b38526 0x103423180b307ce 0x23ac492869f15c6)) (q (w 0x2ed4301887f0666 0x43c0a588890dca 0x1fc4087883a8dcb 0x335e53a83d0976b) (w 0xfc17d82ff07a1 0x1cec087873285f7 0x336e09e813900ee 0x21924d1c9a30ef1)))) (q (q (q (w 0x125429a4c35986a 0x335e16e8cd6892b 0x33763f881b910cd 0x28645bc870911e9) (w 0x30b416e8a751166 0x22ce0fb89128e13 0x22464a810f1011 0x2eb2489c13d0272)) (q (w 0xa5454c41bf837e 0xf345ca83d29433 0x15f62be8a189533 0x1f825cac20d0ad1) (w 0x33863ba8cdf81f6 0x1b8a671c0910145 0x22243be46e38946 0x13c454b4ce594ce))) (q (q (w 0x234646881f099d7 0x33c63b383df1049 0x1f7a411cc111045 0x1fba608c75507be) (w 0x18043a346ed8dda 0x16e19c805a8c03 0x325a0d6c1ad0601 0x1154650430182ba)) (q (w 0x32862238562992f 0x15f2226c44d1949 0x5e4177457d82f6 0xfae2e383ea85df) (w 0x1c8a27ec48309f9 0x58468a472388ae 0x115622a879c994b 0xdc23cec1450f5d)))))) (q (q (q (q (q (w 0x112c44c43718906 0x5b60b681d28f5f 0x2caa078c16101e1 0x116467341d388b2) (w 0x1e3e4c5878e9133 0x21a595c14f1889 0x112c1f54087888e 0x111e2288bea87d7)) (q (w 0x1102225c4531945 0x8240e644418b92 0x21e2e180868413 0x1e7a228c36b0699) (w 0x1ec22841db83b6 0x15323cfc7330fba 0x13c44204beb8b66 0x1d241f18728988b))) (q (q (w 0x339e51885629947 0x1d0a679c0d714cd 0x33ee0dc8c730402 0x33f603b82010acd) (w 0x100e23586b70805 0x1e32685cc0b0fbd 0x5243ae4d0d820a 0x5243954d0f8e76)) (q (w 0x1dc0a2890a9a27 0x34563a5883b0f1a 0x1e1a68bc1430f19 0xa3c4784d198286) (w 0x29ac0a18d129a37 0x23042f18c7694d7 0x11ac1e584029a27 0x325e1b68c968797)))) (q (q (q (w 0x1fd21e5c97f0795 0x2764536462f8c5e 0x78c61849d988d6 0x1f7c1ee87e29a3b) (w 0x347e45b8c768fbf 0x1da2690c5570ed9 0x329c39e4d2387c6 0x34643b34c0d981a)) (q (w 0x349643b8842994f 0x161a693c1430efd 0x223404c858901de 0x2ca437486e10bea) (w 0x2cb2077c4a306da 0x2a7c3a246e18586 0x2c242b14b2d9672 0x34a6321869104f2))) (q (q (w 0xe4c20e89fb1509 0x5040ad8b2c9a57 0x335c0d08708965b 0x9e2373c6e7136e) (w 0x1e22384c28901f2 0xb0266bc7690286 0xf545a34b9f973e 0x1cc49588ce968f)) (q (w 0x1dc4854d2d972e 0x242e3f087750e66 0x1f72697c21515c5 0x3be3f787eb01de) (w 0x286461e87b30a99 0x289407787329a63 0x1d02077cd130eaa 0x3bc407895f1132))))) (q (q (q (q (w 0x1f7c3f740ef919e 0x34ce08284468fbf 0x1e0a69ac1591659 0x314c1564d3794ce) (w 0x34ee1d8854e9a73 0x202248ac2d71229 0x2e8269ec7dd151a 0x2d1c2064ba18116)) (q (w 0x33c4608699146e 0x58c2a24b47953a 0x1745724d3f82c2 0x350652b82c095cb) (w 0xd5415d833b13f1 0xbb42474d43959e 0x2fc060855285db 0x3516388843a8183))) (q (q (w 0x202201bc331006d 0x11ea6a3c45308b2 0xc8c4d282d305c2 0x116440742e18006) (w 0x352e22c88129a93 0x20ea6a6c4531061 0x116440c4d4f88a6 0x354e22987a29aa3)) (q (w 0x33f26aac4531069 0x1f243f0873b18ea 0xd6a3e4c4531066 0xf1c1aa4cfd80ae) (w 0x1f2432687e09aaf 0x1640ac815b08a6 0xf1c67e8d568c9b 0xb0c1ba8ab28f93)))) (q (q (q (w 0x223456b89f10b0e 0x1c3438986b312de 0x161e251846f0b76 0x20ca559c453106d) (w 0x114c39d4d5788a6 0x161e2c38b709ab3 0x20426adc4591029 0x155c2c34d5d88b2)) (q (w 0x169c2f389f08b0f 0xfdc56e45e78b76 0x35541008d589abf 0xf243e48d529ab3) (w 0x27e419f87968f93 0x14ca3cbcd4305ae 0x33241ac809d813a 0x358617c82e69aa7))) (q (q (w 0x358e3bc871b0fb9 0x228c550816b136d 0x11643ee48a385ba 0x358e57c8d6288b3) (w 0x116224dc4a10935 0x35964b786df0442 0x2b52631c26518c5 0x115c00e40b98172)) (q (w 0x359e4fd805888af 0x228a6b4c31b13f5 0x23d41938d69116a 0x61c38e4d6980b2) (w 0x114e22987e09ad7 0x39a6b3cd671291 0x9945e84d6d8052 0x7431d842297a3)))))))) (q (q (q (q (q (q (q (w 0xc744514d6f8da2 0x228a6b8c8f50152 0x35ce45a88f5064e 0x12ec27885e71a91) (w 0x16746a583750aaa 0x253c5ea8bc10b36 0x96c6a88d5b18c6 0x95c24d85889aeb)) (q (w 0x1c5c389863b111a 0x352c1e88b71019e 0x35742dd8bbb05b6 0x2bca24dcd510aae) (w 0x10744fd841f181e 0x1f342c4471380b2 0xdd44f8896f0dfa 0x16ec2c38d4b0e26))) (q (q (w 0x107c6a88557083a 0x126c6ae8d4900b2 0x27ec20d82c1083e 0x2d0a24dc059083a) (w 0x35241ba85e70aaa 0x352c25d8c0f09e2 0x126c4a78bd5140a 0x11f46a88d5b08d6)) (q (w 0x106c1608d5d1aea 0x16420f841d13f6 0x12ec23d8a808937 0x2f545e0859d0826) (w 0x27ec20f8c63129e 0x16420d841d0582 0x6322f3c25b0936 0x1274181895d004a)))) (q (q (q (w 0x2c542c44025896e 0x25bc31d86fd04ae 0x2a04236853f0de2 0xdd420980cf004a) (w 0x16ec16d83c907a2 0x2c8a29fc059083e 0x35943864713981e 0x104c27184ef0b4e)) (q (w 0x11ac2dd871306ea 0x107c6a885570a7e 0x10744fd841b0582 0x317422c471380b2) (w 0x2a0420989e9019e 0x18ec02c841d083e 0x352c25185890e0e 0x14fc6a4847b0e26))) (q (q (w 0x107416089fb0b76 0x155c2f3849b0836 0x356c02c841f1aa2 0x11ec2098a8088b3) (w 0x2f5450284bb181e 0x27ec20f8459129e 0x16420d841d0582 0x35b41ab44598936)) (q (w 0x278c1e483950826 0x16224dc2c105ae 0x107424d453f8d0e 0x16422c853f0836) (w 0x227405d8ad488b3 0xe4c20e89fb13d2 0x2e44f3449b80b2 0x11e44f48b7f09be))))) (q (q (q (q (w 0x27ec43a82db0936 0x16420d841d0582 0x162205cc4590726 0x18ec37e825514f2) (w 0x128c56b86bd0d66 0x251a29fc5bb18c6 0x2f0412d85e1030e 0x2e46a5853f129e)) (q (w 0x27a4067849b08da 0x21d416d8d490586 0x106c20e82c113f6 0x2e622c839300b2) (w 0x2e44fd83850581 0x16420d841d08b2 0xbe459140b988ae 0x1166209835688af))) (q (q (w 0x126e47a83390151 0x2e46a389490f2e 0x1b9c2c38d4c8a7f 0x355c23e853f1aaa) (w 0x23e46a78ab31296 0x1644a48d471abe 0x23d44fc45878172 0x95a2f0c339067e)) (q (w 0x169c38b863b1ad6 0x35344fc80cf09de 0xea46b989e917a2 0x16ec2f082c113f6) (w 0x23e46a785571292 0x2e46a3894b00b2 0xafc19f881c8bcf 0x1c72373c0b91a8e)))) (q (q (q (w 0xb0c05c8bd10d02 0xea44f483c9019e 0x128c37382c113f6 0x252c6b48d4d08f6) (w 0x357c2c385e71aaa 0x2acc02c89491a8e 0x10c40ca45878172 0x252402c853f11f2)) (q (w 0x1c020cac0b91a8e 0x2dbc57588f50786 0x161c6a383ad13f6 0x2e402c88f91292) (w 0x353c05c864c8a7f 0x6546aa805911f2 0x16429f846b0172 0x2e46a3894903ae))) (q (q (w 0x8546b589c6832b 0xf242a7846d0586 0xb041c783b10e22 0x35344a58bd10bc2) (w 0x65402c84691ae6 0x2e44a48d470b0e 0x22843978a8083af 0x35449f453f8e22)) (q (w 0x123435e863b04ae 0x35542518bd1030e 0x14fc236871d0172 0x11a46b98d4d03ae) (w 0x6544a485871296 0x2e402c88f91a8e 0x17862f08c1c83af 0xb0c13288a715ad)))))) (q (q (q (q (q (w 0xf546b38aeb127e 0x11ac05c8d471296 0x14fc23684771a9a 0x23e40eb85e11aaa) (w 0x6542c3894900b2 0x1f220cac0b91a8e 0xb5c55e89e3116a 0x161c02c819507ee)) (q (w 0x65605c8d471292 0x262458d822108a5 0x2dcc161848b0d6a 0x96c2cd85550762) (w 0x293c2508ab308de 0x23e44a4819507f2 0x7ca0ebc0590172 0xb04039833f131a))) (q (q (w 0xf3439783a906b2 0x189c31d8257019e 0x351c0c3848d0d7a 0x252402c819507f2) (w 0x11bc0eb871d0172 0x12846ab8d4d1566 0x22d46b888f9149e 0x351c0ca805907f2)) (q (w 0x28420ebc0b91292 0x23e40eb84539506 0x1641fc88b51ae2 0x2e44a48d47032a) (w 0x7dc4c0871c83af 0xd6429982c300e6 0x353419c833f06aa 0x35c447c8a630942)))) (q (q (q (w 0x65402c83f9116a 0x122e05c89491a8e 0x61c0f9815b1ab1 0x189c38e80b900b2) (w 0x13c42aa85a70e2e 0xd646aa8a1100e6 0x1c4416083390916 0x35c46a6847903ae)) (q (w 0x11ac6a385bb116a 0x353c4a4819507f2 0x2e46ab805911f2 0xce419f84e283af) (w 0x139a245c3b10582 0xce419f8359013a 0x33c1618680813b 0xb041d483cd0792))) (q (q (w 0x122c2cd825b013a 0x353445a846b0e3a 0x351c0eb8d7308f6 0x6541fc8a4f0942) (w 0x16405c88f91292 0xce419f8d52813b 0x96c10a89c689cf 0x166c2a7846d0586)) (q (w 0xe3c1d887110792 0x1c740c384e70582 0x35cc6a688b508d6 0x351c02c819507f2) (w 0x75c04e80b91292 0x13a40ad888a813b 0xb0419c833f06b2 0x22d404e8a110762))))) (q (q (q (q (w 0x11ac6a381d71ae6 0x65405c894907f2 0x22d4073409d80b2 0x2b7455e89e303af) (w 0x6541fc8d47013a 0x16605c894900b2 0x173204ec63b13b5 0x1d6205cc0fd0202)) (q (w 0x261c13d40fd87c6 0x6564e088748203 0x305222cc4590791 0x31e425a8499033a) (w 0x14fe132876689cf 0x161e2e285bf10d9 0x219c40c84471075 0x1786686883a8b77))) (q (q (w 0xf422f3ca65088d 0x1e12014c02d0052 0xa243bc877d088e 0x180c475892504f6) (w 0xb602c8c7519ca 0x193645b8c170ea9 0x1a062df85c110d5 0x2a546b185c11025)) (q (w 0x1cea35ac0590d02 0x164546896100f2 0x1032373c0591a7a 0x1d2a380c059021e) (w 0x1c02389c34d00f2 0x1cda38ec8891462 0x202c4088809190a 0x1c0dc8c188f2f)))) (q (q (q (w 0x1f2610681f70db6 0x1f364438b530ebd 0x1d9a40ec14b0eb1 0x52c3ae48878296) (w 0x22360a5876c9117 0x6e42df828906cd 0x206440b8779130e 0x1292453c0591022)) (q (w 0x24fe02c81050512 0x1643c58ad10e99 0x252e186893e9293 0x252c41c8ad10eb9) (w 0x1e2a4a7c0591292 0x253c2df88391296 0x1df42788abe929f 0x257602c8681106a))) (q (q (w 0x136c223827313b9 0x226c4e186990e1a 0x13c42e08c8b1182 0x16451b496f80b2) (w 0x4d609a88349303 0x315a4c6ca650ac5 0x110a4c2c059130a 0x2ebc23b833f0e22)) (q (w 0x271e08289849383 0xb466c81411a59 0xdd41e68a85019e 0x6e432586990ac6) (w 0x2044144894712d6 0x20644048779130e 0x23b463b402d80b2 0x16463a808912d6))))))) (q (q (q (w 0x1e2c2df8a8e93b7 0x111c0dc8925127e 0x24fe02c810f061a 0x219414485bf1309) (w 0x24fe087893f0f0a 0x103434d88b70a21 0x2c440a08a8506ea 0xb4087893f08d6)) (q (w 0x261602c8947176e 0x276c4f8c14108d5 0x251c4c288330efa 0x34524c2cbb7005a) (w 0x22dc4a38a4f81c6 0x20ec2f084470d36 0x2edc016898510ce 0x1c9e19f8726805b))) (q (q (w 0x2a141d4846b0886 0x1eec5db802d1382 0x1374585840a805b 0x190c18681b903be) (w 0x190e02c86c70d22 0x320a4c2c3751475 0x1d2a53cc1af03ee 0x16440c8c2705a2)) (q (w 0x2a0e518844685a3 0x1640c3862303e9 0x2a5608785e68c47 0x2ebc23b833f1a89) (w 0x10ec1d48a849567 0x2b461a38692957f 0x179e40585e71081 0x585c059021e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,981883686357368922),(5,10469777441),(6,98967590600851),(7,810742502202146832),(13,770094),(14,1753174),(15,127242025229758921382625287),(18,1085494518286459078),(19,896304296508899468),(20,118761685377159),(21,127008760782983),(22,5111768931825396290166365825384507),(24,118761685926023),(25,127558852821160),(27,3122383375952297372136621685297776514333548554),(29,954875282531164297),(32,76473598089726430331855014),(34,3367548648892260790728930442054176270729756678),(37,1292559484488859662),(38,126033247002113479417102347),(42,1121528813870317729),(44,95),(45,15705137307),(49,16616688715103144019930474951534026758),(58,576512431094939662),(64,14942159963120948363279),(67,1032536902406527520764768780347),(78,238055475052566),(84,8634116677871190270156),(85,1139547611231690936),(87,282270278373146871828672757766),(92,117570471193471488559898630),(96,133605830647955),(102,56826155070416369027793036),(104,264947581521495561389027442714),(105,1288079527045980192),(113,15101264017),(116,1753239),(117,13577366650333038239821),(119,2765619113909768324663730921348866362954866720),(120,247607957310045204831870730246),(126,927808049665204302),(127,85837090770293658317168659),(128,777492238729148972721857060906),(136,132506252083360),(139,9187573055923731357912),(152,132506252083345),(153,16175014064),(154,104580938815667102796079163),(155,255042247670909129261018431505),(178,91819019944070),(179,94018043199622),(180,1094502817254269082),(181,124804368777350),(182,911232676960712175905661231149),(185,14905419600110310195234),(186,92918531571846),(190,194621209362531),(193,129206173704365),(197,10847144907794660253702),(198,11275657350),(202,73450766923757856256327884),(209,136905574064344),(210,1049435480939176076),(214,15637487750),(222,13355924648406880313355),(223,9335151511563211866289),(224,10994736874783114616842),(225,11544125578),(227,1139539913509396685),(230,1121528812594921645),(233,576504186167099414),(234,98967926169768),(235,972895730904785042),(237,130304208887976),(239,11585037196439035723823),(244,282281160218219465731658104847),(260,1121528812594897041),(263,136905372278929),(265,131953543487632),(269,7969961829223145488518),(274,391843957262516250),(276,12081062034),(277,16241819827),(278,16241811602),(290,129206509478030),(292,76171477324297712480788658),(305,1139547611231355037),(340,264947581521495545993851256846),(347,12027736546106740891654),(348,14794739153262386675778),(357,1139543212648243404),(360,827020116169976890161529176111),(361,129207784521866),(362,136904768684193),(368,8929282597998270988423),(370,1121530463943221474),(372,1035945575932575944),(374,13208337187767570735142),(375,1135044011537260713),(378,7627107077052457967525339045756980),(381,7932933209995214921862),(384,1819518574713471015),(393,12175256455500821782538),(394,12175328513094859710474),(395,12175328519691929477130),(406,8634062630277010899082),(411,129206509478086),(421,9003105606939157643476),(435,4722789854223926640666),(440,307042983687456028022492430370),(444,136903762043084),(445,1139544862318100653),(449,136904298946777),(450,8966104026902922125513),(451,12470404365078758055954),(452,282280555275775397087943393298),(453,12470512453668838203410),(465,132506654941360),(466,238048025821206),(473,101166680875153),(475,76171514204269013099806900),(485,74962034905763282190721184),(487,569517707998579937309006938246),(501,1585333595798102089),(503,871584749913088787816892842016),(506,133605831139541),(513,1117016417008943264),(522,1135030261869674529),(529,170430141235250),(531,1139547609621012695),(535,15101132957),(543,138553499271324),(544,4169432588351221137440),(547,1558304301049831450),(548,576512435457507354),(549,10551947470166701637649),(550,1288082823701569558),(551,12618090910408166268950),(552,100948885029553636389298190),(553,76171514204273412018995400),(554,10551929466763308433433),(555,132504641659041),(556,8080646800015688777870),(568,194620672491619),(569,194621209395299),(570,157236001505306),(572,15705358563),(573,16242229475),(574,16242262243),(580,1044962121707233446),(581,134705946837192),(586,1085494517145403559),(589,1053969321029198031),(591,127008760971335),(594,28413114401664562478006298),(597,76473745650166568704188588),(598,2535600816102142132265419658395682),(600,13208337187768711635017),(601,891425031574052344718489354278),(611,1121530462063894697),(616,76171477306278366437531848),(617,38690090862203210962714649),(627,136905372786914),(629,1058470171944525994),(638,277331515939597768003812868140),(639,2515288693821595292415957181939761),(640,13429788193594314162220),(648,10551947481162623344672),(649,1085495617529675945),(650,109411771653779054783848495),(652,139104396075184),(654,132506990731433),(658,34156139369260888915304480),(664,16980582641),(669,1058472370632253645),(671,131949516423225),(685,13356375013869389955087),(686,1139547611231690968),(687,792713258406576143),(688,2535600817311215543840439949131810),(689,12765570287405265018909),(690,1121530463137759433),(691,32340979549718945017839630),(692,132506654736553),(701,3468240114926466834446),(702,1139547061408850093),(703,1135041812513841332),(707,138554572284025),(719,139104932864160),(722,38689574254271261716135983),(726,1751936541212729354),(733,104581381609640746623664154),(734,28992077918),(741,14610402338907670577248),(742,14351864145614343323654),(743,4612194984014522056752),(744,14499438098204019736582),(745,14647012050793696149510),(746,128451098641342737766514699),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,139104932864217),(751,3449143),(752,9298140883638609731611),(753,3514655),(754,3547451),(755,579423645832091459790079483930),(756,14315123789751604543522),(757,14647165183078376472610),(758,14794739135668052885538),(760,3350797),(761,3481873),(762,3547409),(763,3449113),(765,3416349),(766,3514653),(767,3547421),(768,8929151952371149299727),(772,133605763907630),(773,19261292638),(774,247614002861602096447494873094),(775,3187043),(776,28411490944058791521599502),(777,3252579),(778,1139547611231617208),(781,3350827),(782,1661854653933207566),(785,576517380306714638),(787,3547439),(789,9187577554025263235241),(791,1540348726613663766),(792,1121515068766748853),(794,1418702610219556924),(797,3547447),(799,238050106146842),(801,1022611918641278798563711082543),(802,32340979549720044529565710),(806,1950110319590481946),(810,3350845),(811,1753111),(812,1288081172622163993),(813,2028448957264014187361744988487686),(814,3252597),(815,14647165200672710262850),(816,13208332681419566997551),(817,75264118786712700272099528),(818,15052993570294320398402),(819,14942313105852063088706),(821,16980181149),(822,3187019),(825,3383631),(826,13245185627274198171662),(827,9335137992516919042255),(828,3514703),(830,132506722140360),(832,136355549028477),(834,1035948325181448397),(835,123709756743895),(836,74962367014719950362837190),(838,3514711),(840,3383643),(841,190221619118139),(842,1139547610829095128),(844,3514715),(846,1035926881885814886),(848,106696891032385978597474384),(850,576514084926324761),(851,1121528813870096557),(853,1080962878159519856),(854,810742502202245148),(857,3383655),(858,74962256307217962388922446),(859,15101239456),(860,132506990256299),(864,1116991675178483832),(867,3383659),(868,2973999),(870,3948044634570071957551),(875,111834825621627465345155122),(876,702640709861343247),(877,1053941280395296874),(879,13651153631026661179442),(880,118761684787223),(881,38690090848697360352673840),(882,11693407050408671278448536379124075963422142046230),(883,65894057876144377401966614),(885,38690090848697360352739384),(886,136354474704928),(887,3449203),(889,3210003717241516040217),(890,139104932995297),(892,1080987064529297504),(893,563003285842886688),(895,38690238458685894813351992),(896,190221619183675),(897,70374650470470),(898,9187573055923731357903),(900,1414199006430904349),(901,2951834874648943869969),(903,1094503917571096746),(904,16309305557),(905,827020113882490536535182139466),(906,133605831123122),(908,4722789854223926706202),(909,14020102025498287628317),(910,409872650027139094),(911,139103859122393),(912,896342341883292443312474710090),(913,391843957262516238),(914,1121530462667980984),(915,16174915745),(919,14161633480),(920,75264524579052974906122440),(936,80273610948632),(941,10551960991960700026902),(952,1035947225669820618),(953,15089733922307694616582),(967,511805950012342414503419243233543486767170),(968,127008761372879),(970,132506990739641),(971,4746638510286148605683701219983407),(973,927840490828922958),(974,4169446095851568209937),(975,827006211235443371109331189807),(977,981864992377716826),(979,133605831098514),(980,136903694803081),(981,16174915760),(983,4169401053256077279254),(985,98968060395688),(987,133605831155925),(989,15101264029),(991,1135006073687965820),(992,1094503917571219669),(994,123709756743880),(995,1139539912234213546),(996,40047739996664110483336903184462643214),(997,3247018808625516978190),(998,15033565217),(999,1139544312226742453),(1000,9187564045425740357816),(1003,119861331779735),(1007,1117015867252219962),(1038,113256207859745),(1040,4722830405311532490766),(1041,1053965472469172313),(1082,1094495120471548102),(1083,1008885488952279089),(1084,13429788191944845393964),(1085,12322934001327489499206),(1086,1360113478899417105),(1087,3383583),(1088,1400645875545718798),(1089,2941231),(1090,9150621011627119288416),(1091,131948912320545),(1092,1288079525166710806),(1093,119853277724705),(1094,138546787393569),(1095,123151745507355),(1096,1094503917638443206),(1097,13872496542763753201752),(1098,126458467762203),(1099,76171292834334579537576138),(1100,576504185160417297),(1101,27717009502),(1102,1094498968963571890),(1103,238047623168022),(1104,9298276039463033012434),(1105,8523368657784717525126),(1106,4722803383716452892704),(1107,5111781309109910651150291754770479),(1108,3481959),(1109,38689869460746878073749542),(1110,4722911475605470642232),(1111,4464634545523806421080),(1112,136354475982937),(1113,1950155948584910862),(1114,118761685901447),(1115,3547423),(1116,1950110317845626894),(1117,1360143715536330794),(1118,9039999100585275711690),(1119,963883576465236046),(1120,28723642462),(1121,2482463),(1122,13892698183),(1123,1288079525166710798),(1124,1094498968963571858),(1125,11142315338119512449038),(1126,9298276039463032791218),(1127,113259361722383),(1128,28411527860067136100843534),(1129,157236672536590),(1130,12416606354),(1131,139104396075240),(1132,7490080713748104462364),(1133,1139547611231568050),(1134,3514721),(1135,3481935),(1136,22482518110),(1137,10589007612394208886816),(1138,73450914551754191149842636),(1139,12802616901239355146272),(1140,2842939),(1141,3416379),(1142,2580767),(1143,606654394809750490895757049882),(1144,1008905284121591904),(1145,594245071879327059109264850984),(1146,127008023109834),(1147,28186771550),(1148,16980385992),(1149,3481903),(1150,61816607172050968150277726847409487922),(1151,103365905481785),(1152,986406529988247702),(1153,9335169524304802873450),(1154,2810167),(1155,157783676993558),(1156,3449175),(1157,86446239585502833955692576),(1158,1040448076048335047),(1159,2547999),(1160,1080983767806246939),(1161,86446239810655326795202582),(1162,9335038907827156017351),(1163,3416445),(1164,14315123807345938333762),(1165,3948013102772791779342),(1166,2213875028713502097430),(1167,1139547611231699122),(1168,1094504467595583658),(1169,2892111),(1170,3416411),(1171,2842967),(1172,4464337263413011095566),(1173,127008023109774),(1174,118211393167502),(1175,1139547611231748312),(1176,2744607),(1177,2951834874649145196561),(1178,1053962168162705475),(1179,136354475286653),(1180,136355549806721),(1181,138554572283928),(1182,127008761233542),(1183,5030639291292623354559309896179759),(1184,14228742344),(1185,116562125717702),(1186,85768014348315),(1187,1687598),(1188,9150287692477531619356),(1189,37782879876059936313393181),(1190,13208413754460270542886),(1191,41210489820901063261143696818611642410),(1192,1562799100624347150),(1193,1053965464549842987),(1194,1630427866859126826),(1195,4125806661722910743014263376384913609589063714),(1196,1117019166458519654),(1197,28411527860064937077555214),(1198,614090803078208540506340409403),(1199,126454307012635),(1200,576512431497592846),(1201,132505715417264),(1202,3481969),(1203,16175169641),(1204,127007485730951),(1205,94905289007684416478355482),(1206,16644513965),(1207,37783101309053013278146619),(1208,132502963200105),(1209,118211392684167),(1210,1035947767102824487),(1211,4280162592937591848982),(1212,1364647315700596783),(1213,2066260542078180442126),(1214,1844886099645736075278),(1215,1117016417008984224),(1216,70375254458400),(1217,2170465435547780508135207559380998),(1218,950329897300746319),(1219,8043708243427744768027),(1220,3416435),(1221,1693423836756484184),(1222,4722789871267900514333),(1223,11142315338119445266446),(1224,123153423269945),(1225,1630414672786972770),(1226,16174129257),(1227,136355146301483),(1228,1085491219818479776),(1229,14698479773),(1230,32644945066125572801159182),(1231,1085491219818348689),(1232,1612345298024710191),(1233,4178562653427602455024767401844762),(1234,1058466322848465038),(1235,129207784038539),(1236,1878064824006098994),(1237,91276150149420264703877134),(1238,1121528813870317752),(1239,32644945066119525420056590),(1240,1040450824827379878),(1241,113257818472505),(1242,1932094270068727822),(1243,1040455773166624934),(1244,1666395090623021115),(1245,16980336840),(1246,38689205319406831163146266),(1247,1612398074918617126),(1248,76171292811814381505069212),(1249,3481963),(1250,2974011),(1251,73446966471071577236004893),(1252,1414193508939948058),(1253,134702188298408),(1254,3416427),(1255,34760602292582298973306927),(1256,549957784193497929607120731413282958934050),(1257,132506990731465),(1258,1058466323049865370),(1259,1040455773166624902),(1260,8301827559073430773900),(1261,4421951568671201013072014170390557),(1262,1711436585461702716),(1263,127007486189710),(1264,8302003222551797006486),(1265,1013428127551529110),(1266,8486475169637231853768),(1267,1094495120404332698),(1268,118211594518678),(1269,3449191),(1270,13892804747),(1271,76473561110659443088392348),(1272,15101263905),(1273,14564294856),(1274,118211393175753),(1275,118211594494102),(1276,1117025214578606280),(1277,123709622509772),(1278,968389382498762887),(1279,1844890605994411081750),(1280,136904298930380),(1281,119311240364231),(1282,9298280542513307254996),(1283,15101288648),(1284,113643749955257344492765209),(1285,14361772055),(1286,1058462474557808840),(1287,1135041812513849533),(1288,9187577558973267247304),(1289,136905573728361),(1290,1139547609419653304),(1291,932356183204905094),(1292,139104597401773),(1293,1094495120471548054),(1294,9187573055923462873301),(1295,133605831172309),(1296,129207314800838),(1297,1139547610560651483),(1298,1080943079298834479),(1299,136905573990569),(1300,120410617782426),(1301,69521536631065378811396296),(1302,118211392708743),(1303,120410416398475),(1304,2842911),(1305,4722911482202540408888),(1306,4612231017210527285304),(1307,576514084926324768),(1308,136905372827879),(1309,576519582283087951),(1310,563003285842837578),(1311,2028466290842674116885172300431366),(1312,1099011915513651410),(1313,1292566082363932698),(1314,492747810991224017340240771176099479879714),(1315,1121520016703504534),(1316,3468240114926466809870),(1317,138554371817644),(1318,8523413694331284406439),(1319,708177873099889975526096338991),(1320,136905372786864),(1321,9335174029561080512725),(1322,2028466291749516073564784185065478),(1323,9335169526511208865992),(1324,28455207006),(1325,4612194984016132948048),(1326,1666395641519816763),(1327,16174678121),(1328,1558304301049831453),(1329,138554640253160),(1330,23287824478),(1331,10551960980964577091606),(1332,64987548258139110620332170),(1333,10470162465),(1334,7379490355387953193100),(1335,1040449725517127830),(1336,113812742398096),(1337,1612416766616059942),(1338,9150666051479267909830),(1339,134704336044232),(1340,6530917588005118787631),(1341,1121523315976560841),(1342,188570002669590),(1343,157783677091862),(1344,1135039063265132746),(1345,1292591923034972186),(1346,8486475169637500305608),(1347,5903665248452677296264),(1348,13577312604388730871887),(1349,4722884448507866341402),(1350,4722789871266356789270),(1351,27918336094),(1352,190221619183645),(1353,4722789847626051567654),(1354,4722848419712927916091),(1355,576529479565672542),(1356,9150593985088197378198),(1357,1914087023150121030),(1358,576512431497625622),(1359,1288072926284955665),(1360,972895730300936330),(1361,129207784661199),(1362,1396179110363332646),(1363,1099011913835274374),(1364,12013723782),(1365,977399330801049742),(1366,1558298803491651610),(1367,4722789853673566847002),(1368,29922832695026112912244742),(1369,76171292811814381907820750),(1370,1044962121573064870),(1371,1121529912375050421),(1372,576512433108434966),(1373,4722911470107442429977),(1374,8966090515553747280019),(1375,5111736740246181873492262907379912),(1376,13893189703),(1377,129207314800775),(1378,128107534688406),(1379,1594332548849590311),(1380,138553499271369),(1381,75264635363109005894017224),(1382,1562800749891764238),(1383,1053962173465329862),(1384,12765556771108623441935),(1385,15906537672),(1386,118761685926034),(1387,13208413754460270772294),(1388,1121523315976634537),(1389,62128917250127),(1390,8929206035155875651785),(1391,2974055),(1392,1121530463808970968),(1393,11585037213481465954351),(1394,13892935819),(1395,1062978718568890507),(1396,13208337187767973437487),(1397,13893214406),(1398,129758143275051),(1399,1040450275608436886),(1400,1035951066040360999),(1401,1135039612953886924),(1402,9298244509316563935374),(1403,3039519),(1404,8855491110951476633678),(1405,1058470171139195019),(1406,12685041810),(1407,316950432973840415854866948125),(1408,129207784562827),(1409,16617114724944771795730637837180223498),(1410,1121528813870399654),(1411,1044962121036120208),(1412,134156726722611),(1413,70730425516612727025131579),(1414,13651108582384393183291),(1415,1414199006430928938),(1416,1135044011470176487),(1417,12507189738243388162054),(1419,1139537714418933959),(1420,1288079527045734425),(1422,136905372827849),(1423,1139547611231772898),(1424,1085496717980852429),(1425,16175136929),(1426,11275657359),(1427,129207784546474),(1428,111225898279992691517685777),(1429,386577385510921004679042050606237191643142),(1430,86447051552999803890565199),(1431,1666466567536140370),(1432,15435874327),(1433,15053056623988175429650),(1434,188022394642514),(1435,113260167282715),(1436,131951865233435),(1437,2535581007851665260734022372622370),(1438,8486475169637231820883),(1439,2068998919981883390543564107759622),(1440,12322934001327489499150),(1441,136905573990561),(1442,1121515068766970017),(1443,64984485607670034794283034),(1444,157236001505294),(1445,576514084926259232),(1446,118211594018951),(1447,14462706768234112671750),(1448,1058470171474722986),(1449,123154966257689),(1450,8377170021389043374716794710909002),(1451,132506990739601),(1452,1008926176990273692),(1453,98967590600762),(1454,136904701575337),(1455,1094503917571063974),(1456,16175169681),(1457,9187568539678377894089),(1458,1585329197751590944),(1459,13892698187),(1460,136354476007629),(1461,1121529913448792245),(1462,297140974714950986839901093940),(1463,14564286664),(1465,8929206035155875692742),(1466,1085494518957662409),(1467,127007486197961),(1468,8929264583050610270409),(1469,127006881923177),(1470,16175136913),(1472,76171477315286115515269330),(1473,1094504467595583690),(1474,1094503917638443174),(1475,1139544311555875029),(1476,1139544311555596466),(1477,1117012560865607769),(1478,134156727894099),(1479,13208386729564038815791),(1480,1085496717980950733),(1481,6775141880085588885621298107613254),(1482,16175128745),(1483,132506251952273),(1484,1085470876638642321),(1485,517250467903357363642553964614383215116354),(1486,224308023312483),(1487,8523368657785053659340),(1488,129206508986507),(1489,136901614207111),(1490,8966104026352293486731),(1491,1121529913046376658),(1492,127008761258150),(1493,1139547611231781052),(1494,9335151511563211866284),(1495,8966180598543021719758),(1496,1040450275608019079),(1497,9335137998014275797193),(1498,138553095847963),(1499,138553096478876),(1500,5132051339918259620950751416254652),(1501,1135039612953878729),(1502,3948040130970779885582),(1503,118761684885527),(1505,9335137998014946812064),(1506,76473487400253688167121097),(1507,133605830893749),(1508,1053910490579599466),(1509,1085494518957547689),(1510,73450582451812417672675496),(1511,103365435777184),(1513,132506923630797),(1514,9298280542513911234761),(1515,1121528814205984944),(1516,708172432675113965813150113824),(1517,76171514204273960835252428),(1518,1896078671618916402),(1519,136905372663977),(1520,1139544862318485692),(1521,9298280542513911357656),(1522,136905506881717),(1523,38689611206327097360867375),(1524,708167596529167687775148523567),(1525,9335147006313780191410),(1526,1085492316847087784),(1527,4908912642396202648349303235002568),(1528,1121530463943221479),(1529,13355929156955920621615),(1530,1094503917571219657),(1531,129758144512172),(1532,12081062027),(1533,1044962122311016615),(1534,139103456174248),(1535,1139547611231772903),(1536,8892398125847945208020),(1537,127008761233547),(1538,1121524415823773900),(1539,129207314800782),(1540,138555109933185),(1541,136345415245882),(1542,123155772473377),(1544,117654254460986),(1545,1089994262777110615),(1546,136905372336297),(1547,1288081172420837401),(1548,27505239328232134907527182),(1549,9298276039463032750258),(1550,123709488201888),(1551,128650981490745),(1552,136904298897592),(1553,475159),(1554,13208386729564038815782),(1555,9298086833846011830353),(1556,1139544862251368629),(1557,9150666051479267508358),(1558,9150666051479267508390),(1559,1094504467595583665),(1560,9298240006267967209642),(1561,846824135148410040490903928854),(1562,94909975115782900746747951),(1563,10403111046),(1564,13651113095330339184727),(1565,123709622509725),(1566,124806650757288),(1567,8929151952371149840465),(1568,12618090910408166268953),(1569,113643749955257346237980728),(1570,8634085101539662078048),(1571,1099011914909573335),(1572,1094495120471548039),(1573,136904298930253),(1574,103367622207080622914215958),(1575,1292596872448065586),(1576,132504909906093),(1577,9298240006267967250602),(1578,563016481593081916),(1580,16175169705),(1581,8671005662968670707912),(1582,1396179110363332630),(1583,1121521114201555112),(1584,113811869778057),(1586,98967590600728),(1587,138554572284001),(1588,1035941169227751463),(1589,136355146186809),(1590,1053928081825685531),(1591,139104395829424),(1592,1139547611231748280),(1593,1080992560945946667),(1594,119857236893723),(1595,86446239585475346231984142),(1597,12359755430232207261728),(1598,8265123242997524987979),(1599,69518547713504659928113184),(1600,27505239328232134907527185),(1603,1094495120403939478),(1604,1094502817254269129),(1605,233104854622302),(1606,170430141235238),(1607,10552672637123050078222),(1608,1288081174434127897),(1609,1396148322628190227),(1610,113253590360079),(1611,100949475365900790123339790),(1612,1008919572671488015),(1613,157786026164253),(1614,91282533492991351870316558),(1615,109412398870107956040917039),(1616,12765583798204147130397),(1617,1116971878398484496),(1618,30225580726323877744304167),(1619,131951865233441),(1620,8855139796090580492315),(1621,15089981642828732006434),(1622,4722803383716385390617),(1623,13208413754460270772271),(1624,1139543212648358057),(1625,13893156879),(1626,62265435670816832381779990),(1627,86447051521447663296176160),(1628,1914089222441812010),(1629,120410415939723),(1630,14351864159359312551942),(1631,1121530463808970936),(1632,4612194984015730294826),(1633,8892371099850389192846),(1634,21270183481375530474336862734947532834),(1635,136354072559643),(1636,1085496716705767594),(1637,79168729899023),(1638,927827291655487521),(1639,1080949679992872993),(1640,76473745663672969002844328),(1641,1139543212648317100),(1642,75264487757631218289139880),(1643,133051376877601),(1644,28411970635968100255842318),(1645,86446239531432149898231830),(1646,1135035757279698987),(1647,119850659979291),(1648,119857236885531),(1649,62266173684723012628201606),(1650,86446239585475346231984150),(1651,10588854486707537928221),(1652,1950102071508418577),(1653,4722929496602325114974),(1654,136904298823840),(1655,13356510121307851415599),(1656,1080981565830078553),(1657,86441664482177448709169177),(1658,8892393589807825166476),(1659,16174424169),(1660,8892398123648451748008),(1661,72544182901655031775617067),(1662,113813078196363),(1663,136904298463389),(1664,16711950493),(1665,136904298946720),(1666,1396182408294162473),(1667,136904298946705),(1668,93702893078760104319565851),(1669,136353803870266),(1671,119856431841313),(1672,59822521789457141373682874577469112358),(1673,65892213129660720711204878),(1674,86447494243329625943932975),(1675,1134992876326101017),(1676,1080949679992348697),(1677,8264992619920727711840),(1678,76171182140359338062487722),(1679,130874263456312968402436110),(1680,1134973634403524632),(1681,1089937637928280151),(1682,1080987065535692849),(1683,1008892084880678937),(1684,8377239354493023089999500712058906),(1685,73450730057292955868840136),(1687,11585361481452877209647),(1688,9335151513212546351272),(1689,12765628834200219508765),(1690,10552618597778296012879),(1691,708171221461708928260222746646),(1692,623994324019996167825358405792),(1693,133604958683314),(1695,203417369329699),(1696,9335169526511208923336),(1697,74962293200719308108980422),(1712,1049465170840576134),(1719,199575722197042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209567 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c560878059168d 0x1642f34b1b9616 0x249422387648bcf 0x1d6402c810f151e) (w 0x43c58d85e70296 0x2c6e19f89f88bcf 0x1a6c45b85110035 0x43c4058841088e)) (q (w 0x1e5c4a34b4780b2 0x179a3cbc1f70422 0x1e446545e7805a 0x7dc108873d128e) (w 0x189c21d87ab1016 0x1a4c23c869b0e22 0x24dc4208c7d1622 0x179e01685e70b86))) (q (q (w 0x2acc5648b1b157d 0x249459e8700926f 0x2acc5648abf951e 0x16401685e7167b) (w 0xce40c187aa96e3 0xaac55b8c3c96ff 0x1eac271820d040e 0x22cc3d54ab7867e)) (q (w 0x61c380843b0d36 0x251c1ba83a90112 0x170c405883f150a 0x2b242f38ab316e2) (w 0x2ec1e745e7805a 0x2e2c51b43cf800a 0x222c459c059105a 0x6e43114947905a)))) (q (q (q (w 0x55467a4b718112 0x2f061a0833f0422 0x1cec1b5814d1695 0x11e4388843b1782) (w 0x20b421f89471622 0x170c49b80591012 0x24de01685e7105a 0x2e6c39d84ef16c1)) (q (w 0x28dc1af836506d6 0x245c41787f71696 0x222c02c85c3151e 0x20b440489370b06) (w 0x179e01685390bce 0x22dc4928ad1191d 0x20ec2de8a8f1696 0xf3c46a493780b2))) (q (q (w 0x30244468936879f 0xb42f388191092 0x2f046138712926f 0x11e446f87110876) (w 0x16ec588830d0d2e 0x2064424843f10ce 0x12ca389c0591076 0x7040b7809703ce)) (q (w 0x9e40e4828d00ce 0x1b0c059847304fa 0x17c430d86550c1e 0x199448c8667147e) (w 0x11841878307073e 0x17cc34f86930e02 0x21fc475892513d6 0xb1c30186050c0e))))) (q (q (q (q (w 0x24cc03c8a9f059a 0x20143de8c270e96 0x164087881910aa 0x153c1e7859a80cf) (w 0x19a0b7c3a90762 0x10ec5e0874b029a 0x133c559885f02de 0x43c49b85830e26)) (q (w 0x2b242f388491076 0x146c016843f0232 0xc344b7402d8a72 0x7263c3878500cf) (w 0x271a1e7c7bb0d69 0x1eec0e445e78512 0xb434083cf0bce 0x11b45f9801a8393))) (q (q (w 0x155438083750a96 0x249457c8811152e 0x1643408a8f139a 0x19e0338134879f) (w 0x2abc09f80890381 0x199405980ad0c36 0xc3c18382870712 0x1a4c380808707ca)) (q (w 0x219456d83eb021e 0x19c420884d10c2 0x249446e83cf126a 0x2a3c46088b70bca) (w 0x1a0429c83b50b7a 0x270c28a406780b2 0xb40e48066826b 0x20cc3dd895c80cf)))) (q (q (q (w 0x33ac2c28a5a8383 0x20b402c836915b6 0x20d441c88330382 0xb434080671012) (w 0x2a3c492870080cf 0x2edc4e08abe8383 0x164033802d0d02 0xc1e1cb82288393)) (q (w 0x27020e4c7bb0391 0x72459e430f8f76 0x164016868100ce 0x1d640a583ee8393) (w 0x2aca1e7c0591016 0x32443ae430f861e 0x1eec02c877d0b0b 0x17c602c85bd116e))) (q (q (w 0x2cec2d582390b11 0x11cc24681910ac2 0x14ac1f289190c1e 0xda456d8a8907d6) (w 0x27ac07585f1105a 0x245c46e86dd0dfa 0x2a3c460889b11ee 0x20bc3fb84cf0a72)) (q (w 0x20c425188090f42 0x20d43408067061e 0x1640e48839005a 0x204c4d1881080cf) (w 0x1e1c639894a81d7 0x31cc06841c990c2 0x2352068c05910c2 0x23bc508430f8176)))))) (q (q (q (q (q (w 0x1645db810f0cc6 0x1c5c0a08d1e8ac3 0x68c2aa85ab08d6 0x43c00d80eb0112) (w 0x4d434b41a380b2 0x7243c2844709e2 0x43c0d180eb0512 0x19c00d802d1382)) (q (w 0x21a075c7bb00b2 0xd040d2408791d6 0x165c249854a826b 0x17c606a86e48347) (w 0x202c40688110eb2 0x34bc2a6461b80b2 0x1b3434d846d0bca 0x1956087830d088e))) (q (q (w 0x1eba35ac0591529 0x1d94361c14b01aa 0x1ad443088410d9b 0x14e41da801b0c36) (w 0xb40758ab300b2 0x1534134830681d7 0x6a183c59b0a96 0x34045db461b8112)) (q (w 0x3543a646b59596 0xa240a083750e3a 0x2edc2b0846b150a 0x1eec016806701d6) (w 0x1b9602c81c08ac3 0x15845648a8506ea 0x27040e440eb81d6 0x210c409801b0f76)))) (q (q (q (w 0xb407585c30b82 0xdd467341c980b2 0x11ac3c386631a6a 0x1640168813176e) (w 0x170442181c90f76 0x19c01680eb0b86 0x20cc0a089da81d7 0x1df44e0846b0036)) (q (w 0x16407588090f76 0x1c5c63a8ce88393 0x5040ad85ab0e76 0x20243be846b0512) (w 0x72435a85550f76 0xb407588350b82 0x222c5b241c980ce 0x2acc41984f10d42))) (q (q (w 0x724416836900ce 0xb407588351012 0x2a0467588328ac3 0x20d42e08a850a8e) (w 0xb4508855501d6 0x15840b7843b0672 0x1640e480671592 0x3ae02c8b5480cf)) (q (w 0x16ec34d88b7149d 0x16400d89c10bc2 0x2d920b7c0670f76 0x3ac0e4c69f111a) (w 0x21245598867061a 0xb4436883b02de 0x1d2a075c0671032 0x5040ad88b7153e))))) (q (q (q (q (w 0xdd42b1846b0d36 0x2edc3c685e1150a 0x5be02c883b1032 0x5ba2b0c58710e5) (w 0x5be07580670f76 0xdd438086910391 0x5bc5648849150a 0xb4436883b01d6)) (q (w 0x6a016c0671032 0x298a033c059127e 0x6e44ae894f0942 0x270445380671066) (w 0xb400d83f907aa 0x27e43c3406780b2 0x1e2c3c189490946 0x27e434040eb8bce))) (q (q (w 0x27e441a40eb81d6 0x20c42df82650dd6 0xcfc07588390eba 0xfdc61d89fb00ce) (w 0x16401683d507f2 0x3ae622884280cf 0x2d1a0b7cb8d1475 0x17044218bc10f9a)) (q (w 0x10ec21f882d1616 0x13c428a41c9875a 0x1aa445b86588d23 0x1d640a5810f08c6) (w 0x196602c85c307aa 0x1a865e087cd146d 0x213c2f846b580b2 0x1642e1876710c2)))) (q (q (q (w 0x1b1c34886cc8be3 0x17c41b4845f0d3e 0x1642e185390036 0xf541da86590d6a) (w 0x170c1d6843b087e 0x1a943ae45f18392 0xf540e485c30be2 0x72602c802d00ce)) (q (w 0x17c640483691069 0x23042f1861b027d 0x1d7c02c810f01aa 0x6c0d78c808c37) (w 0x1cf43e684e903ee 0x17044218bc10266 0xce4416880b0c36 0x10fc21d833f0392))) (q (q (w 0x16401683ad00ce 0x1641ea86a08393 0x16435287588c37 0x28dc56d88868cb3) (w 0x186e30d869180b2 0x7241ea85c30cb2 0xeb4033843f0876 0x14444164067805a)) (q (w 0xab41088d148393 0x11b413f8215119a 0x337426e827b04fa 0x16443385e10036) (w 0x19642c38a8e8cb3 0x249445b85e51386 0x16ec186869b0d2e 0x21cc41d881910ce))))))) (q (q (q (q (q (q (w 0x1baa32cc0590bc2 0x161c43686a184ca 0x19644e08b1b10be 0x30ec4fd88730eda) (w 0xf541fc83f708d2 0x11a602c8067005a 0x239a2c3c9851141 0x219c18686930296)) (q (w 0x196602c88191076 0x6c0a98c7b05a1 0x319c5e08c270e96 0x20ec433830d0cb2) (w 0x1db41ea80591032 0x21241ea861a85a3 0x6bc60c461b9032 0x7dc3ec815300f6))) (q (q (w 0x2f04099874b09d2 0x2dbc424861b18ce 0xb4440c876d067e 0x10fc56488490876) (w 0xeb4033883b08d2 0x158c3c2402d805a 0x2a3c49280591476 0xb6c012406780b2)) (q (w 0xb4602c889a82a7 0x1dfa234cd330efd 0x414161878710f6 0x19e41ba84470792) (w 0x2a3c4608067124a 0x1de230dc059061a 0x196640588091942 0x1a964208c7d0d25)))) (q (q (q (w 0x154a35ac1530cd5 0x1b1e1e687a70176 0x249446e83ef0d49 0xfbe02c8a8f1182) (w 0x1de41c480ad14cd 0x31da366c059101a 0xbcc1cf86cd068e 0x103c2328463137a)) (q (w 0x178c46e86a50e02 0x43c54788c1124a 0x241c09c434780b2 0x299435246cd80b2) (w 0x2e1c21e471380b2 0x1c5e5d78477067e 0x10f23d7c2bb16b1 0x23e45428b1b0752))) (q (q (w 0x1644c6877e8fb3 0x2a2427f852a90f7 0xda456d84a307ca 0x1ddc3c3878307d6) (w 0x158c32c878b0f02 0x230434f86dd0d32 0xf9602c845b1136 0x210441686551015)) (q (w 0x204c32a886089ff 0x171c305452b906a 0x182e02c883917d2 0x13fc3058539068d) (w 0x205c32a8bc8868f 0x2c1a348878b8e 0x13fc3058887068f 0x6c28d85a1076a))))) (q (q (q (q (w 0x54c47c488d80b2 0x20e2446c02d111a 0x221e27f85c7110e 0x23e44f782910451) (w 0x152c1cb854d170e 0x229e016888d08f2 0x17945ec81b904f9 0x43c206869b116e)) (q (w 0x23b413e48cd80b2 0x6e463a8c7711cf 0x56c46788cd1066 0x229c3d7846b0282) (w 0x15342a5821506ea 0x16400d888d08f2 0x210430d880a911b 0xd1c27f48a79272))) (q (q (w 0x23e449c801b076a 0xd1e02c802d111a 0x13fe40b85c51025 0x233643285c510c1) (w 0x23be41c85c51069 0x241e1e68031154d 0x202463a808900e9 0x20e203ac0590dca)) (q (w 0x171427f88cd0caa 0xb6c1e880cf00ea 0xe5c114854d08f2 0x6c295890706ea) (w 0x11e203ac0591852 0xaec2a5852b973e 0x1d41a34655857a 0x11e203ac02d111a)))) (q (q (q (w 0x2dc441843478d6a 0x1a6438088091066 0x2dd435ac0591182 0x146c00d8887068e) (w 0x19541ba84350b42 0x16403a802d0cd6 0x5044b682ac868f 0xa5c0df8bad07de)) (q (w 0xd1c03a84351272 0x2f9c41943ef805a 0x6c2a6846d07de 0xd1c61489390452) (w 0x13bc3358655072e 0x1d421a82970b72 0x205a03ac059005a 0x1b021a3c80b0b8e))) (q (q (w 0x81c1f7c8f10b8e 0x2ef44784655841a 0x233c35680070db6 0x1eac1088797040e) (w 0xb0447c89f90a3a 0x1d42b985b10ae2 0x1e5e02c802d0036 0x233c0878acd0819)) (q (w 0x354308488d80b2 0x20c43ae81b9030e 0x1b1c1ba888d1066 0x5040ad8479119e) (w 0x1e5c3d7846b02a6 0x19620a9c0590036 0x32d232cc05914ca 0x1e5e02c8779028e)))))) (q (q (q (q (q (w 0x186c2f1844d0f09 0x229c3cb80591182 0x182c416444d9272 0xf34067801b089a) (w 0x24e4033444d80b2 0x20d40a38b6480cf 0x1a7c033882d0efa 0x11341ba865905a2)) (q (w 0x54c01688f91272 0x113629586c680cf 0x1df446085e30b09 0x1d22295c0590dca) (w 0x11ac0ad8b2d0b8a 0x1a6c45b89f1153e 0x13fc4778701021e 0xaec22683750a56))) (q (q (w 0x15c40a980670f5e 0x2102033c02d00ea 0x6c0dc89970b8e 0x171c416415380b2) (w 0x2494380852b9072 0x61c0a981f50c3e 0x1ad44ac83470112 0x161602c8b750036)) (q (w 0x182e02c81c11011 0x70602c89390381 0x20b441a8b8b15b5 0x161449c860b0382) (w 0x15c422683750a8e 0x19c3358439086a 0x14da033c075005a 0xa9428c4075840e)))) (q (q (q (w 0x140c5d787d91786 0x151c3d787d88a8f 0x153a2a3c503175e 0x3bc56a85550176) (w 0x2e7c235814102b6 0x2ea2077c059079a 0x161623b82db149a 0x1df439d81451a25)) (q (w 0x1b9402c88090112 0x3be07180ef06ea 0x182e42e85c510b1 0x4fc30289eb1341) (w 0x1b1c06782c308da 0x186e02c83cd0792 0x1a6c45b89f1118d 0x182c30d83750e02))) (q (q (w 0x233c07788ef021e 0x10b447c858501c6 0x19c2a3801b0862 0x21ea077c059005a) (w 0x238a1f2c93907ca 0x20d41b48be9028e 0xf94404882d0efa 0xdd41d4843d0662)) (q (w 0x1ebc38b8939150a 0x133c2d0854701de 0x16401680670036 0x2ee45d982c081df) (w 0x2b5c40743e58a06 0x4fc04488171026 0x23dc2f189eb021e 0x2b5a30dc0591182))))) (q (q (q (q (w 0x20c404483690cea 0x202441c882d106a 0x33c161846d0c36 0x6c1e683c90d8e) (w 0x161421a83e51272 0x10e421b82970582 0x164033802d01de 0x20d4361875c8c37)) (q (w 0xdd40e08809105a 0x10dc14b83e50c36 0x6c07784350872 0x19e02c802d00ce) (w 0x3be2e2836d0e91 0x43c04480d5027d 0x9e20e0c0590ebe 0xea41e4461b821e))) (q (q (w 0xcfc25d84930582 0x2ff450c8bab08f2 0x289c1838269187a 0x19c2b586150b2e) (w 0xfdc47c4067805a 0xeb43d78404860f 0x1ebc38b8b1a8cb3 0x1ad60dc89548ceb)) (q (w 0x249442084691015 0x11a602c8a8f060e 0x23c4372c2070a65 0x15cc28a8371031e) (w 0xa0434b89ef1386 0x1294223827f050a 0x31f4198833f020a 0x210421e877f02a6)))) (q (q (q (w 0x11a418387a51016 0x19c1d685a10036 0x11a602c851b005a 0x202c3528a310381) (w 0x1d20e0c0590036 0x10d40e040758a1e 0x1c4a0e0c02d08d2 0x19c0e083071272)) (q (w 0x10e433a41c1805a 0x11b425844698596 0x1bf44f5854b0f1e 0x226c47b85550742) (w 0x22141988375115e 0x1c5c21e887b107e 0xeb41ea85a10a72 0x210c49c87f9108e))) (q (q (w 0x704183880b08d2 0x12c602c802d00ce 0x2fd43af86a1107d 0x24e442184b10cd6) (w 0x704183884708d2 0x164016806707aa 0x116c32c80668383 0x2df43e644698382)) (q (w 0x101417e83d5146e 0x12c602c845b075a 0x16c42b987c90a6d 0x1dac443814b0112) (w 0x1d425885c7068e 0xeb42d0840505fa 0x146c0e0845b00ce 0x101602c802d0036)))))))) (q (q (q (q (q (q (q (w 0x230446e8691079d 0xf3e02c845b1272 0x70403383d5080a 0x10e416583ce880b) (w 0xb40e0840508d2 0x22ca0e0c06707aa 0x20e441685c70296 0xb403383070eba)) (q (w 0x6e400d41c18382 0x1dfc63e8105094a 0xf3e02c83f91082 0x1a7c2f286430201) (w 0x118c080c1b90d52 0x101602c8811199a 0x1e14234c1051a51 0x40602c869f0202))) (q (q (w 0x118c22f8369199d 0x342202c059080a 0x17244098787020a 0x11e2068c101080a) (w 0x34400d41018c56 0x9fc1ea83cf0a62 0xb42b583ad13de 0x16403381c107f2)) (q (w 0x14c456d883481a3 0xf540688809105a 0xb40e0806707f2 0x7041fd802d0cd6) (w 0x34a43bc40d180ce 0x11a21e7c059130e 0x2c24380440580b2 0x180c47589250c36)))) (q (q (q (w 0x202c00d81430392 0x15ac3af80590efe 0x101456d87868393 0xe2438043cf879e) (w 0x3fc30180cb124a 0x1d9c65b8365023e 0x1724409884f0f0e 0x2c087846308c2)) (q (w 0x14e41e785f90d3e 0x14c40e4801b00b2 0x15ac1fc83d5076a 0x47a065c05904fe) (w 0x2e4c06482cd0172 0x1b4c36a866d0bd6 0x2a2422081d110f2 0x17fc33989650942))) (q (q (w 0x1aa434f86a318e2 0xda45b2818f04d6 0x28641488835000e 0x1df441881510a62) (w 0x1e84404882d0eba 0x9fc06587f7105e 0x1c5c21e89ef0662 0x15ac1fc83ad0b42)) (q (w 0x133c03381c1005a 0xfec335805901a2 0xb601680670382 0x28ec4e685550e41) (w 0x19e1868a8f19d6 0x2e658d89fb13c9 0x2982065c3a91455 0x1f743f08a8f124a))))) (q (q (q (q (w 0x16401687750fd2 0x19e02c806681a3 0x1fc43f785bf01a1 0x254454840d1805a) (w 0x72634085608383 0xb363bc81430eb1 0x1dd407d864d0b79 0xb405c80590392)) (q (w 0x2edc21f80d11382 0x242a05cc02d0fc2 0x3463f087751936 0x18221e7ca910ef1) (w 0x198c1ba815b01a2 0xb42358b110282 0x2e421f83f9176e 0x1fac3ce873281a3))) (q (q (w 0x10f63ee87e90eea 0x16443089110551 0x4ec08e80968553 0x173c37488b70bea) (w 0x17041b682010a52 0x20cc41a873b09e2 0x10f4404883b0efa 0x56c0a08609119e)) (q (w 0xb4068846b00b2 0x10fc05c83f9176e 0x198c3978ab6812f 0x2704065846b0886) (w 0x2e41fc8bb7012e 0x61c3a040d1887e 0x34445e8a10823b 0x32c3978443067e)))) (q (q (q (w 0xfe404b89c10cc6 0x25e5db843f0172 0x2e616083a91a75 0x4ea065cbbb085d) (w 0x135a068c0591506 0x1c441c4846d09ea 0x8443d5843b073a 0x111c1f5879f0162)) (q (w 0x24944e6869f11be 0x28f4547889b14b2 0x14e41da80cb0fc6 0xc3404b801b0fca) (w 0x1fc42df87dd0fd2 0x161a065c059005a 0x16fc06584790e22 0x1f743f487f10fde))) (q (q (w 0xfe43dd40cb805a 0x2f04470879e8713 0xe243f1843b0b86 0x1fa43f8801b061a) (w 0x20621c4c0590fba 0xe221cec80b0b86 0xb458884790e22 0xb43f080970196)) (q (w 0x204457c84d88197 0x3ac42443899032 0x10f606a872887d7 0x19a21fc6c30ea9) (w 0x1fac3ee87e90b82 0x1f84065802d0fe2 0x11b41694067805a 0x118661d87ba8197)))))) (q (q (q (q (q (w 0x234c3aa4469812e 0x1643f1801b192a 0x16fc23488c10bc6 0x16401687f10fde) (w 0xea41d68a848963 0x13d60c3885889af 0x1eac2748a790035 0x158602c8339067e)) (q (w 0x16ac07a827f0199 0xe5c2aa856f081a 0x5045428a1106ea 0x2d2c1ea8925122e) (w 0x1fac1b48adb151e 0x1f9c3f185c30ac2 0x25c01687dd0fe2 0x2acc26b843b0682))) (q (q (w 0x19c25884691592 0x1be4424406780b2 0x52c3aa409798ce 0x19c01687e0819b) (w 0x11ac0a0890a80cf 0x22dc07180590036 0xdd4186840b0d36 0x10c43f0844d0fd2)) (q (w 0x1641838435085a 0x11a603c87328877 0x1714251861d1651 0x1fbc2a387eb144a) (w 0xb43ee873300f6 0x12c602c80670036 0x18542638a1918bd 0x61c258856b163e)))) (q (q (q (w 0x38c00d85850fce 0x10d447c83070876 0x16401687dd00ce 0x1fa423c816e8877) (w 0x1f7464a8bbc82df 0x1bb40a887548963 0x10ec01687750fc6 0xf540668a368a8f)) (q (w 0x1fa451d8375089a 0x10dc02c87ef0b8e 0x10ec3f185470872 0x19c01687dd0fc2) (w 0x1fa4258801a889b 0x16401687750fc2 0xde42b2816e8963 0x172425884390cd6))) (q (q (w 0x11342b585310fd6 0x1f8c3ee87e100ce 0x1faa0b7c02d0876 0x1f741f2801b087e) (w 0x10e421d87e302de 0x151c14b802d086e 0x47a1f2c05900ce 0x17342f581030192)) (q (w 0x21e40c486d30daa 0x1104292848d03a2 0x63c1358c710942 0x5442ff86b301fe) (w 0x1aa434f827f17fa 0x117c4f787550662 0x28441ea83ad06f2 0x1e4c2d087af0eea))))) (q (q (q (q (w 0x15ac3ed87e50fc2 0xda42e487e708da 0x1643f185310fd6 0x98c1348d308193) (w 0x2ffc064866b098e 0x133c1f2856b163e 0xb43ee843b02de 0x22dc368402d80ce)) (q (w 0x32602c844880cf 0x2fba07fcc3d19a1 0x40e0168a8509ae 0x4e20a8c63504f1) (w 0x16409e413980b2 0x5be02c83ba827b 0x118a1ddc05908cd 0x16409d43e580b2))) (q (q (w 0x4fe02c813e8277 0x1032207c059081d 0x164205440d80b2 0x10de02c84648817) (w 0xf021dfc059077d 0x1641de43c180b2 0x104602c8410877b 0xd3a1a6c0590699)) (q (w 0x1641a8434f80b2 0x10e602c896086a3 0x292221dc05912b5 0x16451a443f80b2) (w 0x112602c8a668883 0x2aea226c0591571 0x164519445f80b2 0x119602c85bc88c7)))) (q (q (q (w 0x2a3a233c05911ed 0x16446044b180b2 0x135e02c8a58898f 0x2aba269c05909a5) (w 0x16454e452580b2 0x158602c8afe8a8f 0x229200dc0590035 0x1642b1456580b2)) (q (w 0x161602c88aa8ac7 0x22ba2c3c0591695 0x16460b45bd80b2 0x17d602c8a968b9f) (w 0x31fa2fcc05918ed 0x16462a45ff80b2 0x187602c87188c13 0x3242252c0590949))) (q (q (w 0x164645463580b2 0x193602c8cc08c87 0x33122d2c0590b49 0x16466c465980b2) (w 0x19b602c8a928cc7 0x26f2339c0591041 0x1641b3467580b2 0x1a4602c88b886cf)) (q (w 0x15ea350c0591959 0x164545457b80b2 0x1a9602c88d08d47 0x33aa354c0590dd5) (w 0x16430846b380b2 0x114602c84508c23 0x336a361c05919c9 0x16467946e980b2))))))) (q (q (q (q (q (q (w 0x1bb602c88ac8dd7 0x244a37cc0591969 0x164317471380b2 0x1b8e02c86e28c5f) (w 0x1d6a38bc0591519 0x16469b471980b2 0x1c864da84c680b3 0x170c434853110e1)) (q (w 0x61c21d475b8b92 0xc14518840e8f1f 0xec45a147979632 0x11ac393846b0582) (w 0xfe43988a008e4f 0x1a545ea47278e4e 0x1c9c1ff8b1d0982 0x11f415587d08d2b))) (q (q (w 0x216c25a84970a6a 0x1e43e581370586 0x1a5440a815b0e8e 0x216a09bc76901ae) (w 0xaae1ea82c917c6 0x72c5b684fd0b5d 0x298408f8121046a 0x2cc15c867f0716)) (q (w 0xaac49983c106c6 0x1bcc09b83e107b2 0x146c384828901f2 0x17ec40088510b06) (w 0x180c48b892511d6 0x35c09e86051212 0x56c3a380790ed2 0x1bd44388695102a)))) (q (q (q (w 0x281c08140b38fda 0x209c1fc8bd517c6 0x4dc0a080b2826f 0x1f2a059c6950dea) (w 0x1f5442d86010592 0xcfc3b482111472 0x11ac1ea8a010266 0x1a5437a8137102a)) (q (w 0x46466b40b38166 0x34043c440b38166 0x9a431840b38166 0x9ac1db8bde826f) (w 0x72e29881790986 0xefa11ac89f0d79 0xae635d82ab8d1a 0x1d8c3a0814908a9))) (q (q (w 0x13a418283510592 0x7c40f981af18d2 0x1a2c31388b711be 0xd8e46783bd0d1e) (w 0x25f21dbca7d0779 0x81c0e643d9830e 0xd2c2b78bcc839b 0x141c0c1853287c3)) (q (w 0x1e0c14487e68307 0x130416a846a88ab 0xa943d582c089fb 0x16be61e871108d6) (w 0x11e4300c5070a65 0x16bc1038a1d0e22 0x2cc5ef84fd17ca 0x16bc10387ab0582))))) (q (q (q (q (w 0x2cc5f284fd17be 0x1fa448d877489fb 0x1622d7c7e10fba 0x18944be85e3030e) (w 0x6bc2a781f1042a 0x233c1b184e906ea 0x1dc42c785ff08f2 0x28e42978a6b07c2)) (q (w 0xcfc0fb8211041a 0x10bc0e682c10266 0x6c5b7801d0cae 0xfe41fe83d50166) (w 0xffc3e284fd07fe 0x2f54503405989fa 0x16429c85310706 0xb2415c86608167))) (q (q (w 0x1f9c2b388568573 0x10321b1c45512be 0xf3a1c1c603124a 0xf3e403880906fe) (w 0xa2430188eb1391 0x1df441d875d0dd6 0x56402c8c750a62 0x25121f0c0b30282)) (q (w 0x125a22ac1391112 0xf541618ae1165e 0x2624484844f0782 0x195c22a86030c0a) (w 0x5040ac83b5096a 0x1e0a24bc05906fe 0xed41e782c91522 0xc1420543cf86fe)))) (q (q (q (w 0xf0416183cf06aa 0x180c30289251212 0x2cc1bf849708aa 0xf3e0a0815900b2) (w 0xf8605983e10fc1 0xed41f08657079d 0x285a1f0c01d079f 0x1400481030e5e)) (q (w 0x166c25a83ab0736 0x14c45ea815b0b3a 0xfe41e682a307f2 0x16429c80b307c2) (w 0x2f45a2839a8207 0x16429c80b30fae 0x15417343ab8206 0x14c401883c917aa))) (q (q (w 0xf3c00e80590a72 0xb9e1fc801c80ab 0x1561d583cf00aa 0xce4197848b1685) (w 0x39c004808f06b2 0xeac081815b0062 0x11ec0598159176e 0x14e4298805517c6)) (q (w 0xb9c1e7801d00b2 0x1dc39c4031879e 0x20941bf81c080ab 0x40e2e088350f0e) (w 0xd3a0e0c0790279 0xfb433242e78dc2 0x23e422943ab87ce 0xb5c22c8b62879f)))))) (q (q (q (q (q (w 0x10da1e7c3f9079e 0x29da1f0c36f0d3e 0xf9e2ce859b0982 0x10da1f6c089069d) (w 0x24c41a7440b86be 0x114e56284c8886f 0x4f222cc0f90275 0x122e03b804b8096)) (q (w 0x29224bc19303dd 0xe5453744fd835a 0x18c60a587688acf 0x216c24e809d08c9) (w 0x22dc232409d8d52 0x27234ac13f0cc3 0x99420182f705fa 0x21bc4cf88690b8a))) (q (q (w 0x27ec4138a0101ae 0x504219846b07aa 0x2763b48631108a 0x1d1a318cca504ad) (w 0x335c3b4809d0292 0x1b8665281f2813b 0x1332375c08b150d 0xbfc01f46f382f2)) (q (w 0x1bd60dc8524807f 0xda41dd8923069d 0x1c9e17b8a208777 0x21f2350c5c90d41) (w 0x3543b4472f8402 0x171c3ad886e8e63 0x1d6e2ab8a088e73 0x89611080f90449)))) (q (q (q (w 0xafc5e984b91a81 0x144c46b479d8576 0x1c2e1b6870a8f3f 0x10de03c84370381) (w 0x16e23d7cb17159d 0x8841db47c58b22 0x1f261108258876f 0x1f4620f8bc511f1)) (q (w 0x4ea3eac2210af5 0x19cc3f347d780ee 0x16c06247d9993a 0x11543f0405b8826) (w 0x170440c40c58d86 0x201e34683c08ff3 0x1372410c9a90961 0x4fa43cc15f02c6))) (q (q (w 0xd241e0487b8112 0x173a1a4c411027e 0x9a45b540fb81f6 0x22164e184d690fb) (w 0xd641ad83191219 0x12ae0bd84aa910f 0x2821d1c3a311f1 0x23ec26b40a1835a)) (q (w 0x7d467d8a24835b 0x11c32d488983e6 0x158c34980ad073e 0x4ec00a86990cea) (w 0x3e42a384c70bc6 0x562c3898105e6 0x2b61eb83db0cc9 0xaae16482ab098d))))) (q (q (q (q (w 0x2dba2fac5570be9 0x2243e9465b85ee 0xd6c32d846a8ceb 0x19d4409865b86b2) (w 0x1dc3e9467580e6 0x19d633a815b0e8a 0x223621a8cff0391 0x107c50383ff0391)) (q (w 0xfe418381c89137 0x2bac16187ca914b 0xf545008767194e 0x1d9c3cb8354914f) (w 0x229c0e488f905ee 0x1e1c41a8911104a 0x11ac446889b114a 0x20d4488840e8f2f))) (q (q (w 0xd143018925083e 0x204c68c87cb027a 0x35c0e486750f2e 0x1d9c446886b07c6) (w 0xb245d78858868b 0x40c15487cb10d2 0x20d43b38ca7067e 0x11ac44d83d51402)) (q (w 0x204c3c3859f10da 0xd141da86750f2e 0x11aa081c34519fe 0x40c41242a9914a) (w 0x23ca081c8430552 0x175417983e90666 0xa1404a80f101e6 0x18c331804b0bee)))) (q (q (q (w 0x60465286050c0e 0x6142248217043e 0x99406a89290d9a 0x1ffc3e987eb1672) (w 0x21ac3c3884f0f62 0x1d140ac81410cea 0x210c081876702b6 0x26c010803c80c7)) (q (w 0xc0c24e835b033e 0x12ec16c846b0b3a 0xcd41b8402187fe 0x25644284dc807b) (w 0x26e3be86930ee9 0x1faa079c09d1691 0x292a081c835021e 0x1192154c1e30b6e))) (q (q (w 0x88429242f3913e 0x3ee64d80fa8607 0x18d4199c8ed0e11 0x23b409f43458442) (w 0x16de38480f90a4b 0x844050c0a10a69 0xd6c16f835900a2 0x1c40aa84fc80a3)) (q (w 0x14cc050833b03ca 0xb7c1ac82110a6a 0x2c52028c05106b6 0x2740ad88450b92) (w 0x1ea415080a48143 0x7961bc859d05aa 0xcf441b80a1004d 0x21bc25081e50632))))))))) (q (q (q (q (q (q (q (q (w 0x119c4f5894d091e 0x21a40c387ed0586 0x216c00d835900a2 0x2112013c35b05ba) (w 0x17142e4886f079e 0xb740288869004e 0x804339402786b6 0x1724028c01b00ee)) (q (w 0x1d1c28d83cf108a 0xd6c16e885b004e 0x21bc2e280508143 0xb743a3885b0142) (w 0x2cca028c35b004e 0x41c1e085d9073e 0x34c072808300fa 0x6c07984750e06))) (q (q (w 0x119c2328909116e 0x1fb404e87b51002 0x144413835b0586 0xf041cf838a80a3) (w 0x13bc2b040a1877e 0x14cc3c48837060a 0xa945f18a0705d2 0x2054609846b1a02)) (q (w 0x14c44388bd503a6 0x6c04e83d5076a 0x3ce691886e81a7 0x16407940d381a6) (w 0x34e0698739108a 0x4e2079c661118d 0x198409d41e58e62 0x2ea44cd878885bf)))) (q (q (q (w 0x4ec0bf883701f2 0x22dc42d81f50a22 0x27423286230c4e 0x133c23e81b90112) (w 0x21a402c886e85d3 0x20da18cc5c10b7e 0x1e2420f80f901a2 0x211418c8871086a)) (q (w 0x22404e82e90e72 0x295441340d18036 0xb0c0f9801316e6 0x30fc38582010132) (w 0x21bc1ff80e30e8e 0x1c043e888690b8a 0x107c17588370d26 0x1ed442888f9085a))) (q (q (w 0x17cc30189250686 0x3e409d860711f6 0x6c04484350f12 0x4ec2f184c7013a) (w 0x27421a878901f2 0x344431801b0112 0x26639881d28027 0x27400988450e72)) (q (w 0x170c04c40138036 0x4c438801b013a 0x211418c809881a3 0x274009887101a2) (w 0x108441b40138036 0x26604e81e5021e 0x22dc3f686350ed1 0x2643c440d188ca))))) (q (q (q (q (w 0x1fb423288b701a2 0x14cc67788628133 0x5f435281f70a32 0x17a4078860f00fa) (w 0x614652827b050a 0x95c10b81870302 0x14c4437826504aa 0x2743da88511002)) (q (w 0x23ac07c80d50036 0x18142ef8603139a 0x10d43c487690c6a 0x216c01088f881a3) (w 0x1dc100843b030e 0x2742cf815b0e8e 0x21bc3b480d50036 0x21c406888690b8a))) (q (q (w 0x4c40a80990632 0x234c3b440998fda 0x34639c8465116e 0x21a4068807300a1) (w 0x1ce43f68013102a 0x1c0a028c099108a 0x209c16180e501a6 0x1dc3a3802706b6)) (q (w 0x4c40a801b00e6 0x26442287390fda 0x1cc421c401380a2 0x211439c8013013a) (w 0x13c03840138132 0x2bea013c0a5014e 0x35438b404f8646 0x14640d388d680a3)))) (q (q (q (w 0x26603b86a480e3 0x16642bb8a030b39 0x3460448350813b 0x27a069c0770875) (w 0x52c3b140398072 0x10c419741e5907e 0x33c442142e9883e 0xc661fe8a1485d7)) (q (w 0x1e32191c48b0e81 0x4f2197c7f108b2 0x1f34069433b81ae 0x1f8a19ec73d10ee) (w 0x54e4cb81530b8e 0xd1e1a385310739 0x5043c384490fd5 0xff62b581be879f))) (q (q (w 0xcea199c3330891 0x1cac3a6877b00ee 0x1aac2e286c08677 0x15863fc881289fb) (w 0x175636085bf0f7d 0x1522f9c4590675 0x282a02ac0771946 0x1d222f9c13d0be6)) (q (w 0x262330c73d0b8e 0x107c33b409981f2 0x16fc40b467588d6 0x144e28985348cef) (w 0x153a360c2bd1375 0x152a385c5710722 0x16fc3ad472b8ad6 0xf862e483e08e63)))))) (q (q (q (q (q (w 0x2c6a17dc1a905f5 0x170435947398576 0x1b8e2e286e28d67 0x1aa219dca6b0675) (w 0x17241dd46a98b8a 0x17d62df85f48777 0x2eaa350c14b0d41 0x1b240fa4747867e)) (q (w 0x3bc031475b89b6 0x1e2c07c87ee80c7 0x1d12077cb390b8a 0x20ea3b4c7490b8a) (w 0x1d223bdc8390b7e 0x4f23c4c74b0b7e 0x16fc3f84797819e 0x16fc3c547a98fde))) (q (q (w 0x17863bd81050bc2 0x1cec41a8c971061 0x17143c347b59036 0x31d466f47cb8f16) (w 0x1fac2e287ee8fa3 0x43c292861a8fa7 0x1e342e087868a4b 0x1fb6016834a8c37)) (q (w 0x1d7a0d1c56d0345 0x4ea3fcc00b1a4e 0x1d62400c40d1462 0x3543ae481581aa) (w 0x99406a844c9037 0x16ea412c75f108e 0x99423145bb976a 0x202408787dc904f)))) (q (q (q (w 0x31d452185f8906f 0x216e1328838908b 0x4ea431cbf90385 0x18422fcc5f919c2) (w 0x3542a3486981aa 0x8c405748718ebe 0x16061d7858090ef 0x20243ee80510eb1)) (q (w 0x22360448812910b 0x13b20b7c2c902dd 0x123a0edc4e303b6 0x23a413e44ed8586) (w 0x226e1bf82210822 0x229612c89050781 0x2e9233ec3ad0cf9 0x2b640ed48a78652))) (q (q (w 0x15bc17248ab88ee 0x27d2457c1db115b 0x3072459c2d719fa 0x2ec11644338866) (w 0x12d433e8be29173 0x128427786fe917b 0x11aa37fc5350a66 0x2a6c26b48c187f2)) (q (w 0x10d453548d188da 0x235e186834c91a7 0x1e12470cc7519c1 0x9a471c743028a) (w 0x4e2013c20b0076 0x23a61bf83838706 0xd9a479c4bb11f1 0x10b43cf48f78372))))) (q (q (q (q (w 0x2416100886a8f3f 0x2c32483c0310c35 0x262413e841109aa 0xdfc30188eb124a) (w 0x1e143be88e1018a 0x228a26ac7750442 0x22d447a835b00ae 0xb3c0c484909147)) (q (w 0x113c49385628313 0x9943a642cf86fe 0x37e06f8c929217 0x66e0cd81930919) (w 0xb6c5fa8aa11751 0x1edc10d490d88ee 0x2fb210dc38f0e2a 0x6e445d47b7972a))) (q (q (w 0xeb439382c09223 0x244e33c8350875b 0x1c9248bc3931699 0x246e2b586151402) (w 0xb645678a7116bd 0x1f045fa82c09247 0x24c608784108f83 0x132e26582fd08d5)) (q (w 0x20bc4288c39103d 0x1d1240fc48508fe 0x31043b5485180ee 0x20a6414886f1072) (w 0x21be0d781f70cd9 0xef249ac31b05a5 0xc9c57349378d1a 0x171c2e18bc8864f)))) (q (q (q (w 0x14de19f8536927f 0xc740358ae500bd 0x30b2035c08b13da 0x32aa18ec4990356) (w 0x1dbc3c08775050e 0x12b411989d0928b 0x17142c48c43095e 0x199c4a284fb0aae)) (q (w 0x17d437784f90cca 0x1dbc3c084670c12 0x155c35985c50eee 0x1714485858a895b) (w 0xb4437e44af8aae 0x12be3c585c5095e 0x1d321f8c3f10e99 0x1bf41f884ad07d2))) (q (q (w 0x1e2c2e284af05a2 0xfc668e84e487d3 0x6e446588bb03d1 0x204311817c83d3) (w 0x7fc2f481730c1e 0x6e464f81e903f6 0xede1bf83b683d3 0x5fc0d78ba916a1)) (q (w 0x275c5928972895b 0x2fd45b744af936e 0xb741aa88a30936 0x60c0e144f9805a) (w 0x320c1ccc90636 0xf222c4c28f0526 0x68e1bc82c10346 0x162e1e484930d8d))))))) (q (q (q (q (q (q (w 0x153c24980bb07a5 0x163c2c544938a96 0x55c21944938926 0x199e06a848a8b17) (w 0x3542e7826514fd 0x1b1e0a287d68d67 0x2623bbc2010915 0x116430388fb0dc2)) (q (w 0x10e44e1855a8dc3 0x35438c455b89ae 0x102c1d58980928b 0x95a1d5c4c711ba) (w 0x12541ad440b84ca 0xe0406e8348892b 0xd26582840281bb 0x70246ec2bb14ad))) (q (q (w 0x43c09f49478292 0x8741be85449293 0x1b4c36a85cd0cbe 0x66428f850106e2) (w 0xbc4023801903a2 0x189c61281f50cda 0x262426b88a908ca 0x11bc04a83350962)) (q (w 0x23e469085bc808f 0x2282178c76b043b 0x1db219ac5a111a2 0xbc4009833511f2) (w 0xb0c1e187630946 0xf5418d833711ea 0x17141f989fb07ee 0xbc63ac83f90ed6)))) (q (q (q (w 0x228219ac33913f5 0xd541fc83f30786 0x11e43ac8307066a 0x22a45608ad6866b) (w 0x1dac3ac85c509ae 0x13bc2fa433787f2 0x1dac52b89f90eda 0x1d9c19c833686fb)) (q (w 0xcd4009846f06fa 0x27ec1fc83f70ec6 0xce447a43358eca 0xcd63ac89fb066a) (w 0x23d439c82f10ecd 0xfe43ac83350636 0x34ac01642f193f6 0xcd6178834307ee))) (q (q (w 0xcd43b5821d0025 0xfe43b183f707aa 0x87439c8766843b 0x1d5210ec9fb07f2) (w 0x2ebc00986090512 0x281c19f876d0e9a 0xd0c10e88f9085e 0x27ec1fc876b05e2)) (q (w 0xa24304421d87ee 0x10bc27c874d0026 0x1d541fc876b07ee 0xcd6183876d0d0e) (w 0xcde2aa8c470059 0xbc41a183d50b7a 0xfe43b5821d08f2 0xdf63b383350ec6))))) (q (q (q (q (w 0x176c27981b509b1 0x270c56b82c70cca 0x27ac11d819b0ab2 0x119c37685bd09ae) (w 0xdf4009846f0eaa 0x1d3c3b385c50946 0xcc41ea87610eae 0xbc410e876513f6)) (q (w 0xfe43b583350ec6 0x119c3778a5c858f 0x23743b685bf0aae 0x1dac3b1801308de) (w 0x169c27789f88663 0xfdc163876b0b7e 0xcd42df82d10e1a 0x1db419b83f90ed6))) (q (q (w 0x1d5419884790686 0x1d941788335058e 0x23741fc89fb043a 0xb1c1fc833513f6) (w 0xa243dd874c843b 0xb44386821d0b56 0x1d543b5876d0b7e 0x286c6248aa6858f)) (q (w 0x1c32178c21d0726 0x1d34144871b080a 0x16fc4fc842f09de 0x1554178875d0eaa) (w 0x1db416385570026 0x22cc3a843318ed6 0x22d41988337957a 0x155c00982f1005a)))) (q (q (q (w 0x1db410e82c70aaa 0xc423542c78ed6 0x228a163c21d058e 0x21d427c42f185ba) (w 0x2dcc0128a068663 0xcc61e483a90662 0x56c39480790e41 0x2f8c3b585bf0282)) (q (w 0x281c3a6875d09f2 0x11ac19882db085e 0xb1c17887590eda 0x22d419b42c7843a) (w 0xb1c47c841f005a 0x2c8c2354331843a 0xcc447c8b7305f2 0x10b4163821d083e))) (q (q (w 0x23cc49742c7858e 0x1d740678a1a8663 0xdf61cd8ad4866f 0xb9e03c82e70381) (w 0x107c3b685c10d29 0x33c1ba87010eba 0xb0c49283d10792 0x3e422c89330c06)) (q (w 0x1d34394836d00f2 0x11ac680814102b6 0xb1c3b3821d0eb2 0xa2430e436d8eaa) (w 0x107c56e439b8b82 0x8841cd876d11f2 0xdb416387670026 0x34043a6821d01f2)))))) (q (q (q (q (q (w 0xcdc2a3436d8eaa 0x1db42e080f90bce 0x5043a6836d0aba 0x1d9c10e846b1a02) (w 0x24b219bc755058e 0x1db422c88f900e6 0x884232839b116e 0x50419b876b0b8a)) (q (w 0x11ac0ac874d01f2 0xb1c3b3821d0eaa 0x1d741ba856286db 0x1a640678a1b079a) (w 0xdb400984c70a8e 0x1dac16387670b8a 0x1d3407c8141066e 0x1d5410e846b02b2))) (q (q (w 0xdb444c875886db 0x56c3a6872901f2 0x1714235814102b2 0x1d9c3aa83370ed6) (w 0x145210ec21d058e 0x2d7c00942c789de 0x270c16385b8866f 0x111c252869704fe)) (q (w 0x1962163c1b9061a 0x6bc32c436d8372 0xdb43b2832900be 0x17e3a787570ec2) (w 0x269c2368bdd08cd 0x170c1b6876500be 0xdd4110842b0eda 0x39c64389010026)))) (q (q (q (w 0xc0048069022a 0x1d4c3b087570e9e 0x13ac1bc405f8eaa 0x1b7c2a2876b08da) (w 0xa65a6802906ea 0x1d44048839513a9 0xa7405140298052 0xe5448080b5024e)) (q (w 0x2404011809e80d3 0x13ac01c8a688047 0xdd42a2846d05a6 0x301c03487510046) (w 0x4c3aa82210052 0xf9c61840238eda 0x1dac23683fb1746 0xe3436f85450582))) (q (q (w 0x1d54110876d06ea 0x2d045be87668073 0xc144cd82fd00d3 0x1401c841915aa) (w 0x1d9a01cc7530112 0x11345a0825b1732 0x10640678305024a 0xe43a883951202)) (q (w 0x224011806d00de 0x17c0148c070eb2 0x119c37784c70cf2 0x4c1108659035e) (w 0x1d5c3aa87530ec2 0x8e3b685c30e9e 0x1a5406789f71335 0x2d3417087590112))))) (q (q (q (q (w 0x32c2a240298ea6 0x1d440148375082e 0x1bbc01180f50226 0x1d54009822108ce) (w 0x8e3b685c300be 0x96434a82750c45 0xf4c3ac80cf0112 0x61c24882c3134a)) (q (w 0x232423684770ec6 0xe4c3aa8005122e 0x135c45484650c76 0x1d6404480688053) (w 0x279c0b489d5060a 0x19e401487510226 0xe4c3b685c3098e 0x8e02f87530046))) (q (q (w 0x88410b821f03d1 0x135c1b686271386 0xde40ca402988ca 0x1d9a01cc429084a) (w 0x2bcc2e187650052 0x10ac644876d0046 0x1d5c3a7899b0852 0x17e3aa87530ec2)) (q (w 0x8c2e1836d0ec9 0x1d843ab874f0eda 0x88421587550ea6 0x8e3aa805f0026) (w 0x1d9a02fc89d0025 0x171c2e4876b0a62 0x1fe401187cc80d3 0xab2011c1410ebe)))) (q (q (q (w 0x1a43b6406f84da 0x8e42f440698b86 0x21e04380128123 0x6c2e48af10679) (w 0x214427a897c813f 0x1d7a04fc01b013e 0x1ddc39d406980d2 0x53442340b5906a)) (q (w 0x172441640cb8e92 0x122c39e40e7906a 0x45620f87ae8227 0xdfc3ae83e31071) (w 0x30ca093c3bf0782 0x332a0f4c75f01b2 0x1b642a3843901f2 0x17244a9426d8872))) (q (q (w 0x6c0a9853118e6 0x265c2ee833082a7 0x6246468857183e 0x181423985df13d6) (w 0x4c2ed813f0d62 0x394110821704ea 0x21340d8815f003a 0x61404181530372)) (q (w 0x10d43c241898036 0x622170c13f01f2 0x96464681f3032e 0x181430385df11f6) (w 0x394041818505c2 0x54c00d81b9003a 0x32340cb81f28313 0x23ec30285df0302)))))))) (q (q (q (q (q (q (w 0x107c0a943298c0e 0xe042b1828c8663 0x5cc2f685d70ca2 0x20cc08782790472) (w 0x168407884230662 0x21340db81b102be 0x23ac00d81b90ffa 0x18142ef8603124a)) (q (w 0x323413087648663 0x18142ef83310302 0x2332198c01b0372 0x1d0c0ad859f0cea) (w 0xcf604480771022 0x3e413286310d65 0x7418386148703 0x255c0a983310026))) (q (q (w 0x26240c3858319ba 0x32f40f6813f0c06 0x57c0d881810bd2 0x1ff44268ca5030a) (w 0x1621cac01b0372 0x168c4208c730a82 0x9e41ca85c30b82 0x4fc30188eb1312)) (q (w 0x17a43588cbd08e2 0x7b40d8815f0bb6 0x32940c381850302 0x6c0dc87fd109a) (w 0xe6e2e4893e872b 0x230448e80d90039 0x33fc3c281050512 0x139c3b28857030e)))) (q (q (q (w 0x884681847d1066 0x1640188bc90a72 0x21841cd88410b06 0x1e1408786b287cf) (w 0xfce1cd884102b2 0x35462e890f05c1 0xb861cd8841067a 0xeda183c30708d5)) (q (w 0xf54183801d01b2 0xe6c42083f308d6 0xb821dbc22104ca 0x177c1c042e184ca) (w 0x1e1431a80d50c0a 0x21043fe884d02b2 0xcc409f43818736 0x210419e810f0312))) (q (q (w 0x20cc06c801d0736 0xe04183841f003a 0x33743b2839b1082 0x1fa41f389970b7e) (w 0x96c12e83948313 0x354370843b0af6 0x1e143a18cfb067a 0x5040ac815b0eca)) (q (w 0x219c3f487fd109a 0x62428d88cd0b82 0x23342cf839b1082 0x6242e088670a36) (w 0x33720c4c39b1082 0x6e40a987e30b86 0xdfc00e41538312 0x33fc3ba88c101f6))))) (q (q (q (q (w 0x1fac68180590fc2 0x1d5466e87a90b82 0x3ee0c481b902a6 0x10d42d781430ee9) (w 0x167c0a94331883e 0x3254198433d81f6 0x3ec19e87d30cea 0x6240dc81530eaa)) (q (w 0xcc633b881881f7 0xcf63a585c10e89 0x61411182191305 0xe0612b82550302) (w 0xe5647885c30f7d 0xfce42785c110a9 0x21b442f82010f1d 0xa2c08f440580ee))) (q (q (w 0x260c32880c701ee 0x57c2bd825d0bda 0x6042e081b30372 0x180c2fd843b030a) (w 0x31e03b80d5027a 0x15741ea80371401 0x31c12683810026 0x10ec30285f70bbe)) (q (w 0x337406a8077027a 0x1d543ba8733144a 0x1f4c0ac815b0b82 0x1f943ed815318e6) (w 0x6240dd81b902be 0xe8a01bc0fb0282 0x95c0c387e7054a 0x99409e86050bbe)))) (q (q (q (w 0x1ccc4cb87a900ee 0x54c0ad80310eaa 0x3ec0a081890372 0x170c42f4037806e) (w 0x16fc3b540c7907e 0x170c39e40f78eda 0x308c01b40fb8e96 0x210201bc1890372)) (q (w 0x220c5c7411f8736 0x62650981539176 0x9640d9c0d500d1 0x22ec0c386210bbe) (w 0x9a41218cbf018e 0x7dc10a8c09072a 0x122a0ddc207041a 0x14c401b87490196))) (q (q (w 0x171c3e681128197 0xdc0dd81b30196 0xc8a065c1f70422 0x23e417b8a6b093a) (w 0x10d44ff817f030e 0x44c18386568227 0x90c2dc852d08d6 0x85401b82a50f66)) (q (w 0x81c108820d03ee 0xd6c46741138196 0x25e445d41bb80e6 0x30f42ea84e70d3a) (w 0x85401b825b047e 0x936103820d03ee 0xc407b86670f11 0x15ec3a6428b8282)))))) (q (q (q (q (w 0x10845358c351216 0x9f407c810f0ef6 0x1dc0f8861f11d6 0xc1e01b87890f52) (w 0x10bc08e8a6b0915 0xfe41ff865713fe 0x9341838cbf0b36 0x81c06589cb0226)) (q (w 0x85401b820d0422 0x33fc30d40cb83ee 0x329c2e0876c8227 0x1582126c61b0286) (w 0xc1e03980890cb6 0xfe432b824d0096 0xa9467f832388d6 0xe060e4809703ee))) (q (q (w 0x95400e80d50439 0x7c431085df0846 0xdc1c0439b80ee 0x2643b443818196) (w 0x5040ac815b0f96 0x2660a28098882f 0x182c3b4820b1859 0x7bc45d86c702fe)) (q (w 0x192432588fb0bc6 0x10d43e580ef04fa 0xff42a489390fa6 0xe040df82430456) (w 0x85401b81f70196 0x61c18e860a8197 0x191c2ef825302fe 0x10d412d80ef04fa)))) (q (q (q (w 0x21aa0dfc7d3055a 0x80403b87671252 0x56c20b80ef0ed2 0x1f4c0df814102b2) (w 0x143428989ca837f 0x15c40df85330a1e 0x2b8a1c0c2150a92 0x233447784d9138a)) (q (w 0x11e427783a30fa6 0x107c2a585b908da 0x8ac11480c30702 0xe060658215006e) (w 0xbe423c8d430fd9 0xff621688f90746 0x129647088e70bf1 0xbe41aa81bb0b5e))) (q (w 0x8b400488f905d2 0x5040ad853507fa 0x2eb4156841f086a 0xe040bd823f0486) (w 0xba60658215006e 0xe063a38a010ab9 0xba429884ab0456 0x5d3)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,981883686357368922),(5,10469777441),(6,98967590600851),(7,810742502202146832),(9,1982578),(10,2596396046595079620666413895909405),(13,46),(14,1753174),(15,127242025229758921382625287),(16,1121523315909451977),(17,1008926727482908696),(18,1085494518286459078),(19,64080595485869475135455377),(20,2596457948433337617075271555735586),(21,127008760782983),(22,133605294268622),(24,136905372737697),(25,127558852821160),(27,128651517878315),(28,9187573050425099346077),(29,954875282531164297),(30,307042983687451524422865059874),(31,119308287025286),(32,76473598089726430331855014),(34,3367548648892260790728930442054176270729756678),(35,11693395901397533929811390012770551132068507861026),(37,1771099123350495215630),(38,126033247002113479417102347),(39,1058470171944542347),(40,576510784042172441),(42,9150548910051005161487),(44,136905372737650),(45,70730241035688682462544019),(47,1017933926738837618),(49,74962255901851660701016143),(51,2973983),(52,15033442328),(53,113813211979915),(55,9150431836257742291104),(56,139104396075177),(58,139104396050605),(64,14942159963120948363279),(67,126035128894307208792604731),(72,117269494126184688160931874),(74,576519582752784426),(75,138554573062273),(76,2176931999321182937105),(77,1558365328307208220),(78,9335174025161289031864),(79,594280740356400307419201486870),(80,846853145309220564801958363154),(84,8634116677871190270156),(85,1139547611231690936),(86,123314123386405015691821122),(87,282270278373146871828672757766),(89,136905372737755),(90,594277110627219172277757411350),(92,133604354621618),(96,133605830647955),(98,1288149350664634390),(99,1135033564968001638),(100,70374851756058),(101,8633923001644185821231),(102,6510034977),(104,1504245711217672239),(105,1771099121151471960081),(110,856757880895007686586643202067),(111,1396163717200396307),(113,15101264017),(115,1080987070502019162),(116,1753239),(117,8855491120847081283680),(119,1117024659453255707),(120,247607957310045204831870730246),(121,576510784042172430),(123,138555109154840),(125,1135030261064409104),(126,927808049665204302),(127,9335174031206992150696),(128,9187577555674530676905),(129,131956025983003),(136,132506252083360),(137,76171514195257961728712732),(138,9335106470618532012236),(139,9187573055923731357912),(142,1035907082286850064),(143,128657893892202),(147,103372308143959300899389462),(152,132506252083345),(153,16175014064),(154,1049451424931643537),(155,136903694917813),(156,157232310468630),(157,157232310468622),(158,157232310435854),(159,157231907782670),(168,37783396492969945877331994),(169,34760565385583351933820970),(178,91819019944070),(179,94018043199622),(180,1094502817254269082),(181,124804368777350),(182,911232676960712175905661231149),(183,12618036865563303231567),(185,14905419600110310195234),(186,92918531571846),(190,194621209362531),(193,1085496716705767562),(196,5050924161663268136488699775279146),(197,10847144907794660253702),(198,11275657350),(202,73450766923757856256327884),(205,1612345298024603689),(209,75264598429080214484648136),(210,1049435480939176076),(214,2482304),(217,15033442327),(221,108861315211279),(222,13355924648406880313355),(223,344406966260196979200167136170474975125546),(224,1288072926284922897),(225,11544125578),(227,1139539913509396685),(228,138555110064257),(229,136905439977641),(230,136905372631213),(233,576504186167099414),(234,98967926169768),(235,972895730904785042),(237,1058470170803470504),(239,11585037196439035723823),(242,126458870415393),(244,846824135148410040490903928919),(260,1121528812594897041),(263,136905372278929),(265,131953543487632),(269,8966135551550423122054),(270,15101255704),(274,4243142982560129482781),(276,12081062034),(277,16241819827),(278,16241811602),(282,197365692940310),(290,129206509478030),(292,76171477324297712480788658),(294,1135039057962737697),(305,1139547611231355037),(310,5756032739715620012054),(325,5111763975227174353631102317748266),(340,15906717885),(341,4722830402015615115286),(347,12027736546106740891654),(348,31133455813279749587197974),(355,626471408301412014253217800218),(357,1139543212648243404),(358,113260167282721),(359,34759975017706603835269142),(360,3383424),(361,129207784521866),(362,136904768684193),(367,70370891874318),(368,5132029024654580487837171184951321),(370,1121530463943221474),(371,827030392408698227366784401425),(372,76473192180265073635237935),(373,1080987070233444441),(374,13208337187767570735142),(375,1135044011537260713),(376,127008090284239),(377,70372099932182),(378,7627107077052457967525339045756980),(381,968375634777677958),(384,1819518574713471015),(385,576523978181787674),(387,76171182086274904337276943),(391,12416606359),(393,12175256455500821782538),(394,12175328513094859710474),(395,12175328519691929477130),(396,1139547610023633080),(398,9150666051479267647654),(401,41875732781495386100402076157705838634),(403,129758144356491),(404,1292580924965593102),(406,8634062630277010899082),(407,10552672603038189617166),(408,1135043459364692046),(409,4611951758295341178902),(410,1040455223545094168),(411,1058472919313989746),(413,10552501466253691838492),(414,1135039057157431312),(418,563013179299569689),(419,1085490669324083278),(420,596756922740577786230260154528),(421,9003105606939157643476),(422,1504246261309063182),(423,1504246261309030414),(424,1504245711217672206),(433,579425457376132966859451785230),(435,576493741612023834),(438,2596457946619690480110059634679842),(440,307042983687456028022492430370),(444,136903762043084),(445,1139544862318100653),(446,8929206035155875692690),(448,1139547611231690940),(449,409872648215150614),(450,8966104026902922125513),(451,12470404365078758055954),(452,896344759624742151614636867626),(453,12470512453668838203410),(458,9298167918433735606401),(461,68004143613865519349055505),(462,1135030265225158734),(465,1139543212379873456),(466,238048025821206),(469,1010197761372883679792179970073),(470,1058466323519627468),(473,101166680875153),(475,5132029024654580487837173332533273),(477,34155733468823776454246414),(478,1540279456911474710),(479,1540279456911376406),(480,1540278906820018198),(485,74962034905763282190721184),(487,10552618562593588379670),(492,3800254485006878162958),(496,1855545175393804320),(498,1585337444088872992),(499,75264265928263093891588143),(500,9150287690829002579996),(501,9298240005718076661856),(502,1504246261309030447),(503,9150593965844059193473),(504,9298240006267967348906),(505,138554572284005),(506,133605831139541),(513,1117016417008943264),(514,623994323835069282400499580945),(517,1396182407488675862),(518,190221619183642),(519,190221619118106),(520,1558295504352788506),(522,1135030261869674529),(523,5030631860932489033582286196826154),(529,170430141235250),(531,1139547609621012695),(535,15101132957),(537,123709487841437),(539,2951834874649145163793),(540,70370891841550),(541,1771099121151471960078),(542,9663864848),(543,252229069071106062),(544,563016481593032760),(547,1558304301049831450),(548,1288061931168702486),(549,10551947470166701637649),(550,70372502683670),(551,12618090910408166268950),(552,12322861933837510909966),(553,8855486620552029077654),(554,1288115261442097174),(555,132504641659041),(556,1288061931168702478),(559,576527278595784729),(560,15101255837),(561,576527280542253112),(562,3539072),(563,3440768),(564,79170139275279),(568,194620672491619),(569,194621209395299),(570,157236001505306),(572,15705358563),(573,16242229475),(574,16242262243),(580,1044962121707233446),(581,1771099123350495215633),(585,75264598438096210168004755),(586,8892371088853192466574),(587,11142090152090762821673),(589,1053969321029198031),(591,127008760971335),(594,65892212818888156025978894),(597,9335174029561348718773),(598,8671010170416453214247),(599,1040455773166624936),(600,3408000),(601,891425031574052344718489354278),(611,3506304),(613,9150634525732052992160),(616,76171477306278366437531848),(617,4722911482202070597657),(618,579421830598629078728242855958),(619,3473536),(627,136905372786914),(630,1612398074985766950),(634,1080990361922691111),(636,133606166708439),(638,9150666023438097121409),(639,1117024662808698958),(648,10551947481162623344672),(649,1085484072120484009),(650,109411771653779054783848495),(652,139104396075184),(654,132506990731433),(658,3357577669831729266702),(661,1117015867520983130),(664,16980582641),(667,132506722082992),(669,1058472370632253645),(671,131949516423225),(675,70370891874326),(685,62566634017987515883192342),(687,792713258406576143),(688,1135039061318180942),(690,576514084523606048),(691,8523382168583599734931),(692,132506654736553),(701,252229069071130638),(702,1139547061408850093),(703,1135041812513841332),(704,1135043461982658740),(706,4722884455657577693222),(707,70375254392864),(708,103915124400275),(709,123709487816849),(719,139104932864160),(722,4722848401019082522671),(726,1751936541212729354),(731,4611951758295139794958),(733,12766281934770598953084),(741,14610402338907670577248),(742,14351864145614343323654),(743,157232109142041),(744,14499438098204019736582),(745,14647012050793696149510),(746,9298276004824792498305),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(751,3449143),(752,76171477202652687275352091),(753,3514655),(754,3547451),(756,14315123789751604543522),(757,14647165183078376472610),(760,8855419053355559501905),(761,86446092011550243540959246),(764,1288149350664634382),(765,3416349),(766,3514653),(767,8486150824141793910816),(768,132506923172013),(773,1117024664419311718),(774,247614002861602096447494873094),(775,3187043),(776,1734183115005916004366),(777,3252579),(778,1139547611231617208),(781,1135039057962737692),(782,576493741612089370),(785,576517380306714638),(787,3547439),(789,9187577554025263235241),(791,188030850195478),(794,157234122432537),(797,3547447),(799,238050106146842),(801,28455182449),(802,32340979549720044529565710),(806,563012083009732650),(810,9150670551227517247617),(811,1753111),(812,2596457944502815885657300934148130),(813,123708950970510),(814,3252597),(816,1117015862554927120),(817,2213875024314650247182),(819,1771099123350495240209),(821,16980181149),(822,576487143736950822),(825,576517380373864462),(826,1139543211977072800),(828,3514703),(830,132506722181320),(832,136355549028477),(834,1035948325181448397),(835,123709756743895),(836,74962367014719950362837190),(838,3514711),(840,238046415110158),(841,190221619118139),(842,70370489188366),(844,3514715),(846,1035926881885814886),(848,62128917241881),(849,576523978249035802),(850,1771099123350495248398),(851,1121528813870096557),(852,544997684231733304),(853,1080962878159519856),(854,810742502202245148),(857,544963044648894489),(858,13356465085309967097903),(859,15101239456),(860,132506990256299),(864,16980336853),(865,10552519480646496944150),(867,1288055333897584657),(868,2973999),(870,252222472001372182),(875,111834825621627465345155122),(877,1053941280395296874),(880,16616688732437629632519645584899055630),(881,544997684231667760),(882,16175169709),(883,65894057876144377401966614),(884,10552519474048621871126),(885,7637672708777528352904),(886,576527279736946744),(887,3449203),(889,1117024664621220021),(890,4722848400468722704410),(892,7600761190282103619606),(893,563003285842886688),(895,72844274462224833439498296),(896,190221619183675),(897,70374650470470),(898,9187573055923731357903),(900,1414199006430904349),(901,1139544311086096562),(903,1094503917571096746),(904,16309305557),(905,10552519508133482332182),(906,133605831123122),(907,576510784042172438),(908,1288072927291637782),(909,14020102025498287628317),(910,409872650027139094),(911,139103859122393),(913,391843957262516238),(914,1121530462667980984),(915,1058466323519627465),(917,1139547611231699154),(919,1360149213027319825),(920,113643639274792352479641625),(931,1139547611231527100),(941,32644945066118975328665614),(948,1117024658647949328),(952,1035947225669820618),(953,15089733922307694616582),(957,1135043460169998426),(964,1135043455203942416),(968,127008761372879),(970,132506990739641),(971,157240296472590),(973,927840490828922958),(974,9335169526511544410281),(975,9335137998014946836649),(977,981864992377716826),(979,133605831098514),(980,138555109154874),(981,16174915760),(985,98968060395688),(986,6774919088359793276237139554197518),(987,1085494519024484529),(989,15101264029),(992,1094503917571219660),(994,9335174027362258354361),(995,1139539912234213546),(996,1396179110363185174),(997,1117024659453255708),(998,15033565217),(999,1139544312226742453),(1000,119857236647963),(1001,136355549028410),(1002,4243016880119684997134),(1003,1288055334098911249),(1004,91282533493029285021474830),(1007,1117015867252219962),(1020,15033663521),(1024,409872648215150606),(1027,1932092074401251350),(1034,13825064983),(1037,14630469655),(1038,113256207859745),(1039,1666464917665529957),(1040,576524531696025650),(1041,1053965472469172313),(1042,1117015861480914994),(1043,576527280542253081),(1044,103372308252102325328347224),(1051,119860592492571),(1058,65892212823396703455674382),(1064,1080943082922696719),(1069,1117012560395575321),(1073,98968060395691),(1076,1734183115005916028942),(1079,797231150879072294),(1080,1008876691717881882),(1082,1094495120471548102),(1083,282270278373169389826809610246),(1084,199018785882147),(1085,1288072927291588630),(1086,136905507012789),(1087,3383583),(1088,1400645875545718798),(1090,981897977055002656),(1091,1040451924674601102),(1092,91282754871981364071415822),(1093,119853277724705),(1094,1080977167783157775),(1095,123151745507355),(1096,1094503917638443206),(1097,13872496542763753201752),(1098,126458467762203),(1099,76171292834334579537576138),(1101,34759975013195857382424602),(1102,1094498968963571890),(1103,238047623168022),(1104,9298276039463033012434),(1106,3210102802481169088534),(1107,8966176086146227085451),(1108,3481959),(1109,75264598447103409489789108),(1110,1121529913650462901),(1111,9187573052624592257192),(1112,136354475982937),(1115,3547423),(1116,16241811607),(1117,1360143715536330794),(1118,9298280542513911357640),(1119,963883576465236046),(1120,136904298913952),(1121,2482463),(1122,13892698183),(1123,1288079525166710798),(1124,1094498968963571858),(1125,11142315338119512449038),(1126,1117024664687747178),(1127,113259361722383),(1129,139103321587745),(1130,12416606354),(1131,12322906976431257542670),(1132,7490080713748104462364),(1133,1139547611231568050),(1135,3481935),(1136,14631010331),(1137,1053928084376207393),(1138,73450914551754191149842636),(1139,1292565532004139034),(1140,4243161012350191091734),(1141,3416379),(1142,2580767),(1143,1117024663614005338),(1144,1008905284121591904),(1145,1139547610560651489),(1146,127008023109834),(1147,4722848401019082498074),(1148,16980385992),(1149,3481903),(1150,61816607172050968150277726847409487922),(1151,103365905481785),(1153,9335169524304802873450),(1154,9150665990444492906513),(1155,76171514127668782677631004),(1156,3449175),(1158,8966176092743297212554),(1160,11142315362309506465839),(1161,1932087675817869326),(1162,9335038907827156017351),(1164,14315123807345938333762),(1165,9335174031209274114232),(1166,2213875028713502097430),(1167,1139547611231699122),(1168,1094504467595583658),(1169,73450766919249308088344720),(1170,3416411),(1171,2842967),(1172,4464337263413011095566),(1173,127008023109774),(1174,118211393167502),(1175,1139547611231748312),(1176,1558295504352788539),(1178,1058470171139219594),(1179,1932092624492707862),(1180,136355549806721),(1181,138554572283928),(1182,127008761233542),(1184,14228742344),(1185,116562125717702),(1186,1288072927291637785),(1187,1288072925815160849),(1188,1288079525166628878),(1195,4125806661722910743014263376384913609589063714),(1196,1117019166458519654),(1199,126454307012635),(1201,132505715417264),(1203,16175169641),(1204,127007485730951),(1205,94905289007684416478355482),(1206,16644513965),(1208,132502963200105),(1210,1035947767102824487),(1211,4280162592937591848982),(1213,2066260542078180442126),(1214,1844886099645736075278),(1215,1117016417008984224),(1216,70375254458400),(1217,2170465435547780508135207559380998),(1220,3416435),(1221,1693423836756484184),(1223,11142315338119445266446),(1224,123153423269945),(1225,1630414672786972770),(1226,16174129257),(1228,1085491219818479776),(1229,14698479773),(1230,32644945066125572801159182),(1232,1612345298024710191),(1234,1058466322848465038),(1237,91276150149420264703877134),(1238,1121528813870317752),(1239,32644945066119525420056590),(1240,1040450824827379878),(1241,113257818472505),(1243,1040455773166624934),(1244,1666395090623021115),(1245,16980336840),(1247,1612398074918617126),(1249,3481963),(1252,1414193508939948058),(1253,134702188298408),(1254,3416427),(1255,34760602292582298973306927),(1257,132506990731465),(1260,8301827559073430773900),(1262,1711436585461702716),(1263,127007486189710),(1264,8302003222551797006486),(1265,1013428127551529110),(1267,1094495120404332698),(1268,118211594518678),(1269,3449191),(1273,14564294856),(1274,118211393175753),(1277,123709622509772),(1278,968389382498762887),(1280,136904298930380),(1282,9298280542513307254996),(1283,15101288648),(1286,1058462474557808840),(1287,1135041812513849533),(1288,9187577558973267247304),(1292,139104597401773),(1293,1094495120471548054),(1295,133605831172309),(1296,129207314800838),(1297,1139547610560651483),(1298,1080943079298834479),(1299,136905573990569),(1300,120410617782426),(1302,118211392708743),(1303,120410416398475),(1312,1099011915513651410),(1313,1292566082363932698),(1314,492747810991224017340240771176099479879714),(1315,1121520016703504534),(1317,138554371817644),(1320,136905372786864),(1321,9335174029561080512725),(1326,1666395641519816763),(1327,16174678121),(1329,138554640253160),(1333,10470162465),(1334,7379490355387953193100),(1335,1040449725517127830),(1337,1612416766616059942),(1338,9150666051479267909830),(1341,1121523315976560841),(1344,1135039063265132746),(1356,9150593985088197378198),(1361,129207784661199),(1362,1396179110363332646),(1364,12013723782),(1365,977399330801049742),(1366,1558298803491651610),(1368,29922832695026112912244742),(1370,1044962121573064870),(1377,129207314800775),(1379,1594332548849590311),(1380,138553499271369),(1383,1053962173465329862),(1385,15906537672),(1391,2974055),(1393,11585037213481465954351),(1396,13208337187767973437487),(1397,13893214406),(1398,129758143275051),(1399,1040450275608436886),(1400,1035951066040360999),(1402,9298244509316563935374),(1403,3039519),(1406,12685041810),(1408,129207784562827),(1409,16617114724944771795730637837180223498),(1411,1044962121036120208),(1415,1414199006430928938),(1416,1135044011470176487),(1417,12507189738243388162054),(1419,1139537714418933959),(1423,1139547611231772898),(1424,1085496717980852429),(1427,129207784546474),(1429,386577385510921004679042050606237191643142),(1432,15435874327),(1434,188022394642514),(1435,113260167282715),(1436,131951865233435),(1439,2068998919981883390543564107759622),(1440,12322934001327489499150),(1444,157236001505294),(1446,118211594018951),(1447,14462706768234112671750),(1449,123154966257689),(1451,132506990739601),(1453,98967590600762),(1454,136904701575337),(1455,1094503917571063974),(1456,16175169681),(1457,9187568539678377894089),(1458,1585329197751590944),(1459,13892698187),(1460,136354476007629),(1463,14564286664),(1465,8929206035155875692742),(1467,127007486197961),(1468,8929264583050610270409),(1469,127006881923177),(1470,16175136913),(1471,132506923409581),(1472,76171477315286115515269330),(1473,1094504467595583690),(1474,1094503917638443174),(1475,1139544311555875029),(1476,1139544311555596466),(1479,13208386729564038815791),(1480,1085496717980950733),(1482,16175128745),(1483,132506251952273),(1484,1085470876638642321),(1486,224308023312483),(1488,129206508986507),(1491,1121529913046376658),(1492,127008761258150),(1493,1139547611231781052),(1495,8966180598543021719758),(1496,1040450275608019079),(1498,138553095847963),(1499,138553096478876),(1501,1135039612953878729),(1503,118761684885527),(1505,9335137998014946812064),(1507,133605830893749),(1509,1085494518957547689),(1511,103365435777184),(1515,1121528814205984944),(1517,76171514204273960835252428),(1519,136905372663977),(1520,1139544862318485692),(1522,136905506881717),(1525,9335147006313780191410),(1528,1121530463943221479),(1529,13355929156955920621615),(1531,129758144512172),(1533,1044962122311016615),(1534,139103456174248),(1535,1139547611231772903),(1536,8892398125847945208020),(1537,127008761233547),(1538,1121524415823773900),(1539,129207314800782),(1540,138555109933185),(1541,136345415245882),(1542,123155772473377),(1544,117654254460986),(1546,136905372336297),(1549,9298276039463032750258),(1550,123709488201888),(1552,136904298897592),(1553,475159),(1554,13208386729564038815782),(1556,1139544862251368629),(1557,9150666051479267508358),(1558,9150666051479267508390),(1559,1094504467595583665),(1562,94909975115782900746747951),(1563,10403111046),(1566,124806650757288),(1572,1094495120471548039),(1573,136904298930253),(1574,103367622207080622914215958),(1575,1292596872448065586),(1576,132504909906093),(1577,9298240006267967250602),(1580,16175169705),(1581,8671005662968670707912),(1582,1396179110363332630),(1584,113811869778057),(1586,98967590600728),(1588,1035941169227751463),(1589,136355146186809),(1590,1053928081825685531),(1591,139104395829424),(1594,119857236893723),(1603,1094495120403939478),(1606,170430141235238),(1610,113253590360079),(1611,100949475365900790123339790),(1612,1008919572671488015),(1615,109412398870107956040917039),(1616,12765583798204147130397),(1618,30225580726323877744304167),(1619,131951865233441),(1620,8855139796090580492315),(1623,13208413754460270772271),(1624,1139543212648358057),(1625,13893156879),(1628,1914089222441812010),(1629,120410415939723),(1630,14351864159359312551942),(1631,1121530463808970936),(1633,8892371099850389192846),(1635,136354072559643),(1639,1080949679992872993),(1641,1139543212648317100),(1642,75264487757631218289139880),(1649,62266173684723012628201606),(1654,136904298823840),(1659,16174424169),(1660,8892398123648451748008),(1663,136904298463389),(1664,16711950493),(1666,1396182408294162473),(1667,136904298946705),(1668,93702893078760104319565851),(1669,136353803870266),(1671,119856431841313),(1672,59822521789457141373682874577469112358),(1675,1134992876326101017),(1677,8264992619920727711840),(1682,1080987065535692849),(1692,623994324019996167825358405792),(1695,203417369329699),(1696,9335169526511208923336),(1697,74962293200719308108980422),(1712,1049465170840576134),(1719,199575722197042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209567 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b412d8d6f09b1 0x13bc4f4854b1236 0x1d1c5d580bb0186 0x12ac11582290ad6) (w 0xff608f82151272 0x152c3d98b9508f1 0xdee11480c306f6 0x143c4e584c50a69)) (q (w 0xdec2b882c10a66 0xba401b83fd0196 0x1b4431f801c86f7 0x11b423c84d909f2) (w 0x26ec335871111c2 0x350c01644c58582 0xd541a344eb90ea 0x39445284130592))) (q (q (w 0xdd4275801d0696 0x11e44ac854b030e 0xaf429a84b705f2 0x4cc0a084ef098a) (w 0x8fc12182ad0b72 0x32c10a8c6f06f6 0xdc1fe8531023e 0x8d45c7424385d2)) (q (w 0x14d44ac84a1030e 0x242441442359752 0x1a445886050d66 0x19ac06284d511c2) (w 0x7407282351376 0x1eac0c689e90282 0x8fc00280c3055a 0x8ac11688b902f2)))) (q (q (q (w 0x14c4121801308fa 0xdc174811f07fa 0x1d9a116c0cb042a 0xe6c03b82010af6) (w 0x3dc03b857a846b 0x90e0ad81410f12 0x90c01882350679 0x31a11ac14102b6)) (q (w 0x96c4bd81871622 0x25c6048215006e 0x152423e42e9845a 0xf621bdc4e7197e) (w 0xba41bd80c70366 0x302404b8215006e 0x2b7c26d41b3845a 0xb0c1828187091e))) (q (q (w 0xd6427784a1018e 0x14cc5be8a5106b6 0x22403b839d01f6 0x47c60481b300e6) (w 0x8b40658037012e 0xab42ca846a8367 0x13441ac42e98062 0xba4044833115ea)) (q (w 0xab2174c0730a6a 0xcf40ad80a518c2 0x1cc04480770ac2 0x56c25783488737) (w 0xcc43c48cc3092a 0x2e54528808900ee 0x1cc1cd82e91776 0x10bc53584a485d3))))) (q (q (q (q (w 0x8545dd8349940e 0x22821cdc1310f52 0xaf411582290186 0x11e4525834902f6) (w 0x85429981310736 0x8fc11543498f52 0xc402c82ad0a72 0x16dc43643498692)) (q (w 0xe6e0258201144a 0x3541fec21d0cad 0x241c19e839b0827 0x7240a0815902b6) (w 0x1c8c67f824c892b 0xc3c0618a47003a 0x1254156825b11aa 0x6cc17483490392))) (q (q (w 0x85401b80cb045a 0xcf40a2839a8197 0x276419e80770367 0x186c14c817703c2) (w 0x291c00e80e519fe 0x9a0f0c29f0392 0x196c46780a30682 0x10c4013422d80e6)) (q (w 0x1f4c0a28844804f 0xcb405587690f96 0x8b4013808f0cb6 0xa5c14a842d0f66) (w 0x2ec05f80c303c2 0x2bf411580050012 0x85401b829f0536 0x2ae065824104fe)))) (q (q (q (w 0x2fe42f85c110b1 0x2ae065829d0155 0x90402c85390455 0x17ca0f0c0ab0196) (w 0x78c299430f8282 0x2ac06582410baa 0x1c44450432d83c2 0x2e5423c8afd0186)) (q (w 0x784055832d0196 0x78606582410456 0x1641bd81890d39 0x8342ea86db1396) (w 0x7840fb82a703ba 0x2ac0658241006e 0x36106800c8313 0x77603b81450d49))) (q (q (w 0x11e42a585b318b1 0x30c00687b30ad2 0xa54055822b15fa 0x2ae06582410312) (w 0x2bf400682a90a65 0x360658241052a 0x83c29981e30729 0x302403b80fb0422)) (q (w 0x2ac0658241001a 0x1f8c2e387ee8313 0x61c35380c683c3 0x302413f86450532) (w 0x1f8c2e187f083c7 0x31c5ca8394841f 0x19140f181870526 0x8540c4800d041e)))))) (q (q (q (q (q (w 0x47c065824104fe 0x18ac61e400d8156 0x30c2b5872b08f2 0x25c14a8afd0456) (w 0x2ac00682411272 0x21f423e400d8196 0x9f2055c4b509ce 0x189c31d85e51a12)) (q (w 0x30944b884d88187 0x88406186bd0da2 0xdc009846f041e 0xe52065c187023e) (w 0x30542b78189839a 0x3024006854d0e2a 0x32e065848708f2 0x78e3c685c30efd))) (q (q (w 0x1a43e680d50875 0x7dc10880fb00ee 0x14d2065c1870196 0x12d427380ab0f6e) (w 0x3ec06580c681f7 0x1dc43440cb9812 0xc407b8789030e 0x9242a640fb8282)) (q (w 0x23ac13b82210026 0x61c03b81f50c3e 0x3401b87890f52 0x8ae243847904fe) (w 0x14e450789990b35 0xa6c11580591842 0x8ae01b80cb01f6 0x90642f85bf10b9)))) (q (q (q (w 0x92606580310221 0x198a14cc1110195 0xa9e03b80f901aa 0xa640ac80f70f16) (w 0x1e2413f80370b7e 0xa6606582490f52 0x56407b82a70f19 0x5145218458854f)) (q (w 0x1e340a2c07701f2 0xa4c2ea432d8f52 0x2e5414c832d051e 0x8ac12487890482) (w 0x32a115c27f006e 0x219a115c22b0262 0x8842df8855148a 0x58401b87a9186a))) (q (q (w 0x92401e804c8493 0x3c4138823300c2 0x2014153878d046a 0x30d42df826510aa) (w 0x61430188eb139a 0x354308813d02ba 0x3ec3d481f903fa 0xc407b828b0f12)) (q (w 0xdc0a0815902b6 0x8ac06582e90a36 0xd8a026c0cb0222 0x7dc1458cff00ee) (w 0x217c01b804d0422 0x16429c847d09ce 0x139c08e80618196 0x32c02c853908fa))))) (q (q (q (q (w 0x8ae0c3804d0422 0x1362119c3e70fd1 0x1642378153132a 0x7be0f7861f139a) (w 0x8cc0f780610e81 0x14e423e84e70456 0x32c0fb851b00b2 0x18601b804d0422)) (q (w 0x7be43385bf10c9 0x4a115c4cb14c5 0x83411542338aa6 0xdc06581f70516) (w 0x8ae030804d0422 0x10bc3bd85e1088d 0x7c430f8925140e 0x1e2401b81f700f6))) (q (q (w 0x1ea40f7804d0422 0x32c1158bbb00c2 0x281c24d897e83df 0x7bc19886b70582) (w 0xa2c030822b1776 0x32c02681f70422 0x115c567404d806e 0x10c447c841f0cea)) (q (w 0xe8c6344061809a 0x354025861103ee 0x11ac0718141119e 0x26439b40cb8eb2) (w 0x1f7409981f70422 0xdc03087790196 0xfba030c04d086a 0x2e3a065c2950522)))) (q (q (q (w 0x1dc35e866119ee 0x8840c383d90186 0x14ac3fc88e88187 0x744dd866b11c2) (w 0x256401984af096e 0x47c01b81e10186 0x35429c847d068e 0x184026853100d2)) (q (w 0x4ce37283ee8187 0x14c42a68b890b62 0xb645be8b0683df 0x14341d482c1096e) (w 0x4ca115c5b90a9e 0x11e411585b10ae6 0x32c061801303de 0x14c40308347001a))) (q (q (w 0x16c411540c3809a 0x14ca099c51d0552 0x4cc23c854d0b62 0x1dc3304133841a) (w 0x7d45c784a116fa 0x1b44365862713d6 0x25640c3846f09b2 0x14c408f84ef172a)) (q (w 0xd1c06181330026 0xdc006804d00c2 0x5ba030c0c318b2 0x2ba2061c3751162) (w 0x14ac44e801d14be 0x1d6c310830d13d6 0x3401b808903ea 0x13bc106811f00c2))))))) (q (q (q (q (q (q (w 0x134298818718b2 0x2562099c48708f2 0x1342988133172a 0x5be2b489588267) (w 0x11bc0fa86c909b1 0x2240b781ef830e 0x316427781330026 0x47c0308037041a)) (q (w 0x1542099c04d0a62 0x1d41f785730186 0x227400e8ae90942 0xc3448489eb0a56) (w 0x7d43ad80130c42 0x11e44ac818703de 0x47c030800d006e 0x1d602685310266))) (q (q (w 0x273426c846d0065 0x14d40fb81f10c3e 0x4cc08f8037096e 0x127c1a840c380ea) (w 0x1d6c367817f0cf2 0x14aa0b7c30d09b6 0x14e423e816f1376 0x14c408f8061006e)) (q (w 0x1d603a80c3009a 0xb041f7820718dd 0x5be29887151712 0x7c40fb8c6f0171) (w 0x11b426c86d10c4e 0x30c03a801302de 0x4cc08f800d006e 0x4140f04075809a)))) (q (q (q (w 0x14ac33584470efe 0xc3422885311376 0x47c4e989bb0a56 0x2e629882110cc2) (w 0x2e44ac896702a5 0x19e430f8925023e 0xdc0fb81f10c4a 0x81c1f787cf0026)) (q (w 0x184044807509de 0x13429881330196 0x22403a84ef0a66 0x2645ad407580c2) (w 0x844103800f0d5a 0x1f3c21a853303ee 0xc3420f80068133 0x3c5ad807b133a))) (q (q (w 0xa8412540078db6 0xb42a78399016e 0x1c2b9841f085a 0x13bc00681f70422) (w 0xd0c03a80990a1e 0x1e026803700c2 0x2dc23c8bc70495 0xb42a783990746)) (q (w 0x342b9841f085a 0x13403a80610686 0x30f42d8854c801f 0x2642878007001e) (w 0x13403a800d006e 0x240c1db8764800f 0x14c428d810f058e 0x273a007c061009a))))) (q (q (q (q (w 0x20e4418875d04ca 0x134298800f1066 0x32540f7400f89de 0xe8c00787e90fce) (w 0xd0c01b841f0b62 0x1d402684ef00c2 0x1d92007c0070026 0x14c428d890305c2)) (q (w 0x343c4a24099809a 0x178c04c85150eba 0x7c430f8625139a 0x1841a18037119e) (w 0x7dc00384ef0026 0x26ba003c00f0422 0x1f84399830d00f6 0x84420f80070fd2))) (q (q (w 0xdc277800f03ee 0x1e03a8061009a 0x14bc152871f08d5 0x13403a80070a66) (w 0x198c06a8c64800f 0x1ab45ad808901f2 0x9fc14b82950522 0x1840268037000e)) (q (w 0x31bc2168512800f 0x13403a8007041a 0x13741858370800f 0x6140be85d717e6) (w 0x1292007c21f030e 0x23843528a250442 0x1f8a026c007006e 0x1dfa030c7eb0b92)))) (q (q (q (w 0x1d5203ac7870b92 0x17043f540998286 0x56430d832f08b2 0x218205bc0970282) (w 0x2da05cc8670b82 0xdc0fa86250bc6 0x3c413b40c3800e 0x1aac2e488f08267)) (q (w 0x47410084f482a7 0x1c01b81f503e2 0x5be0a28768823b 0x1c49c803702b6) (w 0x41420f88ee83c3 0x167c19e41059272 0x1dc19e41ef80ee 0x8d614884aa8457))) (q (q (w 0x1dc39e85c910a1 0x81410581528493 0x20fc2e488588497 0x5fc5d4866a8527) (w 0x554124809f0c22 0xa660a08007006e 0x1d431a80f911cd 0x11f401b80d50532)) (q (w 0x1c03080130442 0x10ac03a429980d2 0x2b8c07c82a781ce 0x7c430f88eb04fa) (w 0xdc0fb824b0492 0x1840098221046a 0x10ac0734235800e 0x18d457182a68493)))))) (q (q (q (q (q (w 0x18e431985e311d6 0x96c03480d518ba 0x88414c8235055a 0x8d600380610026) (w 0xf541fd8b350039 0x12ec36585971212 0xdd41d482c109b2 0x1d1c236847909de)) (q (w 0x247c5d5856b11b6 0x8d60068037046a 0x2b3c0a088cf0099 0x107c21882f90b3e) (w 0x92e1ff80e3086a 0xb540f788d30099 0x10d420f80070496 0x4c47c83ff01c6))) (q (q (w 0x7be11a804d8702 0x1360f7804d023d 0x47e10081490915 0x247c2b5810101fd) (w 0x13414f859e81ff 0x178c31a80688203 0x4c11082770c96 0xdc030807501fe)) (q (w 0xa5413f8007001a 0x40402682970522 0x3bc3638768801b 0x10d401385e30f96) (w 0xdc45d84170c4a 0x1c49c87d3085a 0x230c363404d801a 0x1f2c3b480ff823a)))) (q (q (q (w 0x10b421a8027045a 0x40600680071272 0x1da43e5807701fd 0x9c4080815b02b2) (w 0x11e402681f7037e 0x24e43e98037090e 0x1362026c00d000e 0x5f401ec4dd007a)) (q (w 0x180c2f489cd0c1e 0x1b1c14087b1109e 0x1da465487cb0402 0x168401b815b02b2) (w 0x24e40c787d3119a 0x3fe0e7800d000e 0x1ec430189cd0079 0xa0410086c708da))) (q (q (w 0x1f2c0778769063a 0x10d45e78027055a 0xdc0fb81cf01fe 0x1f4c21688cd0b42) (w 0x1343058939031e 0x1da201ec007001a 0x9c3e580ef03ba 0x10b401b8417086a)) (q (w 0x3400389390fa6 0x9c0b787ca809b 0x10b401b843501ff 0x3400389390fa6) (w 0x5640f087ca8203 0x24e4026803d0202 0xf600680070fa6 0x9fc14b829f01fd))))) (q (q (q (q (w 0x24e42168037007a 0xf600680070fa6 0x1ba026c5731851 0x1ba07fc295040a) (w 0xa5401b81dd03ee 0x13427e80ff0ed2 0x1c00687d3020a 0x40621a87ca80df)) (q (w 0x1c006893900de 0x7d4307800e80df 0x5cc2f482650af6 0x21ac3b389cd11f6) (w 0x181c3d8884f0ffe 0xa040fe82010c06 0x3bc03b81dd0d8e 0x5643b487cb03c2))) (q (q (w 0x714037814102b6 0x24e42d0803709fa 0x13400687d3119a 0xf2007c0070026) (w 0x4fa007c00f02ee 0x1c006893907fa 0x22432d84fe807b 0x1da40ad803d00e6)) (q (w 0x192c2f186350d8e 0x24e401b80ef04fa 0x1f2c00787d30442 0x24e421a8007001a) (w 0x512006c007001a 0x1cbc512886d0512 0x181c12888fb0916 0x50401b80b7092a)))) (q (q (q (w 0x30c0ac861b067a 0x1c04b815b0456 0x23b42e7400f801a 0x2ce43f5876712d6) (w 0x524333403d90da 0xdc0fb832280df 0x3404b81c919fe 0x291205bc00f000e)) (q (w 0x184429081ff030e 0x9fc14282e903e2 0x9f413d8221042e 0x181c47589cd11f6) (w 0x1fc407c86350c06 0xf406a85c10f7a 0xfcc01b824d1276 0x3c67f861b0172))) (q (q (w 0x3400380970392 0x16445c24007816e 0x36156801317e2 0x198c13e827f0442) (w 0x61427a85e9197a 0x1c3088b0f02fe 0x1ec409e860311d6 0x12cc05f400f8ffe)) (q (w 0x1b141f8847308ee 0x4c2ed82ad0d62 0x95c110821704b6 0x3c0d781e704b2) (w 0x7e451287b110da 0x133c0fb81fd0402 0xcf41f98583000e 0x4f430289eb0bbe)))))))) (q (q (q (q (q (q (q (w 0x1c24089400f8456 0xfcc2e087ff194a 0x23ec0f9860311d6 0x1bc115813d0c0e) (w 0xcf406a8149001e 0x11dc13f8d38806f 0x255c65e801304f2 0x10fc12d825d0bd2)) (q (w 0x6c401b8805194a 0xfcc2c18007099e 0x57c301898911d6 0x6140c0806f035e) (w 0x3c0f98187017e 0x8ac09e860711f6 0x3e19e814901aa 0xde3f585c10fe1))) (q (q (w 0x18b4040820303e5 0x95c13085eb02e6 0x87c10b8ca50362 0xccc3d887ff04f6) (w 0x3e406a85c10512 0x18142ef860311d6 0xf631a860711f6 0x17bc2358c4b00c9)) (q (w 0x9bc10b81210bd6 0x314a032c09304b2 0x255c156801308ee 0x9e412d825d04fe) (w 0x61c65280bf087e 0x3542c184cf00ca 0x262447585fb01f2 0x18d430285df0c06)))) (q (q (q (w 0x186c01e88050f7a 0x3c049800719fe 0x6dc0d881af07e6 0x98412b400f806e) (w 0x3405f403d8302 0x5fc0c3827f0442 0x1844331827d03ee 0x23ac07c800f0096)) (q (w 0x18142ef803d0c06 0x1c67f861b0c6a 0x93418380d5006e 0x362cf893b19fe) (w 0x734221850517ed 0x22f423d86b70a62 0x2cc67f8539176e 0x1c006853100b2))) (q (q (w 0x4c11c8956801b 0x6c45ff825504f2 0x26242ef80f90dc2 0x18143aa876311d6) (w 0x17040c081870c06 0x804025843b1692 0x24ec00e865700ee 0x1d3c394874d0ece)) (q (w 0x133c3ab8761043a 0x56c0a08583000e 0x3e006803102b2 0x133c4ab86910de1) (w 0x2bdc31a404b800e 0x884242847f0a82 0x604440803c80b3 0x1f1c160404b8096))))) (q (q (q (q (w 0x6bc02588cf0042 0x1684243858302be 0x2ffc00980590442 0xa14140811f000e) (w 0x9744ab40218402 0x10fc19489890362 0xcec301811f00ee 0x1c267876f0f02)) (q (w 0x1961108657003a 0x17f4346862f1655 0x192c0ae8181030a 0x88401089c9123a) (w 0x1c5ff801300b2 0x5042c1806501f2 0x121c007815902b6 0x1c5ff80130b42))) (q (q (w 0x3432b82a30632 0x1f841bf840c8043 0x180c492841f0fa2 0x843ba8077061e) (w 0x2ffc009815902b6 0x86006801d000e 0x8844c4825d11f9 0x180c11286130cba)) (q (w 0xf3c3c385cb0fd6 0xdfc38e40658282 0x84399841f0e76 0x133c00e865700ca) (w 0x56c0a0858308b6 0x121c007803102b2 0x1c5ff80130b42 0x23cc16a4021801a)))) (q (q (q (w 0x86006802107f2 0x2e0c2368a5d0025 0x19619f833909c6 0x155403283b10581) (w 0xb5401b859b0976 0x1961fc80310546 0x1ef412e828512ad 0x8841a282251392)) (q (w 0x12b412c40b381f2 0x3c205bc0070366 0x198c49e81b70022 0x21b41e082890586) (w 0x154c10081f906ea 0x15b405b82150dc2 0x2cc009847705ca 0xdc00e862f01f2))) (q (q (w 0x177c484803d00ca 0x180c30288eb1312 0x8ac30d80d5027a 0x121c01083f3067a) (w 0x5042c18007099e 0x34018815902b6 0x88401b4021801e 0x1ac436284b308e6)) (q (w 0x96412b82310bb6 0x7f40fc85df13d6 0x170421d86050f62 0x3542028187027a) (w 0xfcc19e822b017e 0x17fa01bc007099e 0x226c05a403d944a 0x7432b84e5035e)))))) (q (q (q (q (q (w 0xb042cd8b630b62 0xb4c49a83051402 0x5645518b0118ea 0x4c1518319007a) (w 0x1c14f838108f6 0x56c018800f006e 0x842c1800d0282 0x1bc436b8b3480cb)) (q (w 0x741bf86910d1e 0x2ce467803d0442 0xdf416a80051ac1 0x202205ac3f916e6) (w 0x1a44059867b0f6a 0xf40ac8c75016a 0xe0400982a30632 0x3c0108037053e))) (q (q (w 0x233c2c181410062 0x107c006815b00ca 0x5042c18021006e 0x3c006803102b6) (w 0x2ba40fb8a5e801b 0x1a2c31388a903e6 0x34a007c1870d1e 0x1e24010c0d50292)) (q (w 0xc60e481f70422 0x340e480f70222 0x9041618b5e806f 0xd4246818d003e) (w 0x3c400984730022 0x12843d481b70442 0x214c2ed86b10a6a 0x96412b82651006)))) (q (q (q (w 0x18140af85df13d6 0x4f40fe81f90c22 0x8403b80d50062 0xdc0a0815b0f12) (w 0x1c26781c901ee 0x241200fc22f001a 0x354366802104ca 0x56428c80ef0ed2)) (q (w 0x1c156814102b6 0x1f2c0a186cc8063 0x23bc21a80d5021e 0x96c1238be1083e) (w 0xd614880070062 0x1c01a85190fa5 0xde2e28766806b 0x1c01a876b0a32))) (q (q (w 0x274c23d4035801a 0x334c28187cf11f2 0x343b585c50ece 0xf6148800702f6) (w 0x19647c82a51785 0x2ce00f8035000e 0x137c3b882b909fd 0x1f04305834b08da)) (q (w 0xb3c00985730f9e 0xf5400e80d90fa6 0x23bc3e580e3183a 0x10c420f842d086a) (w 0x3401e8291000e 0xd4059821302b6 0x19428c401f803e 0x1f543d44035800e))))) (q (q (q (q (w 0x2ce5d7801280cb 0x3dc132814900c9 0x4c0068b610f12 0x2de23b8bf6816b) (w 0x340c38241016a 0x196a05ac00702f6 0x7b40f583310516 0x1e2405a807300f6)) (q (w 0xcc205ac00d16c2 0x2e5c3c440b98cb6 0x1cc00680b900f6 0x1ec0ad828a80f7) (w 0x300203dc1ed03d6 0x4c5c284770e2a 0x504121821500ca 0x61c120817f000e))) (q (q (w 0x2e6296811080cb 0x2fe23584890cf9 0x2d403d80650172 0x90407b817f04ca) (w 0xd4006801f030e 0x9040bf80be80cb 0x3401a801f030e 0x1e2c1a287a880f7)) (q (w 0x3dc03d80b582b2 0x34032803510e6 0x1ec05a80b880f7 0xd4032887301ee) (w 0x1c44600407b801a 0x1ec0098b8508ee 0x61c120817f000e 0x1ee01a800d003e)))) (q (q (q (w 0x341a2842f0f15 0x1ea4006887301ee 0x90405b8013096e 0x34003817b030e) (w 0x1ec00f80350a5e 0x1acc4ab403580ca 0x262413e81b100b2 0x50c224860311d6)) (q (w 0x88421a87cb01de 0x30b423b80d50026 0x6040c3860b0fa6 0xd40e48681007a) (w 0x8bc00f817f02ba 0x7e003800d099e 0x1f045d780e31245 0x1a4c57681f4806b))) (q (q (w 0x1a44303869b11f6 0x1da453580770896 0xf63058187000e 0xd401e815b01fd) (w 0x10c42be87d318ea 0x107c47788f9086a 0x1c00f84fd0a16 0x30f46694035801a)) (q (w 0x81c28c403d800e 0x7c0038035007a 0xf61038600806b 0x7c01a81c90baa) (w 0x214a00fc00d000e 0x72201ac8550b7e 0x2e540e440658222 0x344203dc00d003e))))))) (q (q (q (q (q (q (w 0x1ea430786c5068a 0x17a42ed88730f16 0x57c0fc825d04ca 0x61c07d802104ae) (w 0x1940ac807b0482 0xd428d818f099e 0x4f430289eb0bbe 0x3dc0a4807701aa)) (q (w 0x7c10681310f12 0xd600680070392 0x19624e84bf11f1 0xd40bf819f0061) (w 0x10da018c00d003e 0xb0c16e84ff00c6 0x32c422d80650126 0x1c006801f006a))) (q (q (w 0x43c1bf880080c7 0x196009841f11de 0x1041e083751481 0x11dc5af8bf70586) (w 0xc4031801d00ca 0x52409e86051212 0x32c43e9817701aa 0x3400f803500ee)) (q (w 0xdc3b54031800e 0x9e35b8026806f 0xc43b4815b086a 0xd4658803702ee) (w 0xc60068007003e 0x5740d882810095 0x1dc49480590a4a 0x29ac06a80210916)))) (q (q (q (w 0x168421a810f0f96 0x1da40fb8037090e 0x23bc3e980130442 0x6740d38b85083e) (w 0x32c400680310416 0x86003801f006a 0x85423b8beb1241 0x23ac4e482790026)) (q (w 0x4f40a28603035e 0x53c08280d500ee 0x9fc01b87d30ed2 0x3401082970f96) (w 0x1c00f80351962 0xc40ad80268063 0x7c0bb8021052e 0x148c2464021806a))) (q (q (w 0x20c307843b08e6 0x6dc0d880f10bd2 0x8840c38007099e 0x1f40fd80f0804f) (w 0x9c0fa88bb0106 0x21ac40188530f72 0x23ec12e826504b2 0x181c36685df13d6)) (q (w 0x18d40a180f90c0a 0x40406a87d3030e 0x182c01a801f031e 0x1e7a010c021001a) (w 0x8401b40278f3a 0x3400f8035004e 0x301423d400d800e 0x75427484e50672))))) (q (q (q (q (w 0x16c42da82ad034e 0x3404b85790c2a 0x7e2cd83b1000e 0x138c1ca8be508f5) (w 0xb04282833916fe 0x14c45ef89ad0982 0x1c00683b1003e 0x11ec5fb401f8b36)) (q (w 0xefa010c17b17ca 0x2f6a007c2c9001e 0x9e2988be5026e 0x1c013803d0729) (w 0x9e006853117be 0x2f7c24380210311 0x141415f800d0a62 0x2812010c007004e))) (q (q (w 0x840638117096a 0x1c2988027057e 0x11b44bb4021801a 0x1674019855504b6) (w 0x1f12013cb5d0b2e 0x11b462740318536 0xce40a084e30d86 0x155400f866b1376)) (q (w 0xaec28480310b36 0x4c0308221004e 0x35404b800717fe 0x7e006802100d2) (w 0x15dc09b8a1902a5 0x9c00f84bb0582 0x2ffc5ae80130442 0x3540308097000e)))) (q (q (q (w 0x7e00680690042 0x166c513826902a5 0x3404b80071432 0x741bf8248804f) (w 0x4c2a183750792 0x11b41618075163e 0x2624246848f0c6a 0x18e431988a90bc6)) (q (w 0x18400382590c6e 0xa4c0c3806901aa 0x25c0138555003e 0xc6250800d0042) (w 0xc14215869301cd 0x9ac31a81db00ea 0x18e42ce85e30d32 0x11ec11082590062))) (q (q (w 0x9c2bc856b0026 0x35400f8293030e 0x1c010809700c2 0x27a00fc00d00d2) (w 0x76417f83d90abe 0x13945b781af03aa 0x354243847b03b6 0x54c003850b00d2)) (q (w 0x1ba2010c00d012e 0x1d41d9842b16a6 0x150437888b70c6a 0x84149803308da) (w 0x163c2b580130442 0x54c50c85550b26 0x18404b801f000e 0x86006806901aa)))))) (q (q (q (q (q (w 0x16e417e850913e5 0x9a414885790b32 0x70c193802c804f 0x142427184e908f6) (w 0x12f41bc8b6f1376 0x5dc2cc872505fa 0x5fc244866a8063 0x18ec31a825900ea)) (q (w 0x11ec2a086f1116e 0x4c5fb822108da 0x15542c7856b0b62 0x1a406a80610062) (w 0x9c010826b02ee 0x1c00f800d012e 0x20ec2e181e88043 0x2ba4227834718b6))) (q (q (w 0x18dc31c88a90d1a 0x128417e818704b2 0x9a465f8599018e 0x4c0e58221072a) (w 0x14c406a820f07aa 0x74283800d00d2 0x8400f850506f2 0x2240074027800e)) (q (w 0x31c26f8771073a 0x7401387c105ca 0x7c1ea850506f2 0x8429880d5000e) (w 0x1f32007c00d00d2 0x1ba2013c1411732 0x82468d403196c2 0xc43e6814b004e)))) (q (q (q (w 0x153c1d384010726 0x18d412c81e3042a 0x123435e88b70c76 0x12842ca82fd0986) (w 0x1a406a820f003e 0x31c0c3846d001e 0x14c400382e508ee 0x1662018c00d0042)) (q (w 0x1ae45fb40358f2a 0x12d4018847b09ca 0x84003800f006a 0x61c24e80c6801f) (w 0x9c0dd843b02fe 0x7dc14e821105ee 0x14bc28285350582 0x3c2c983af0b1e))) (q (q (w 0x7c010853101aa 0x3e006800700d2 0x1a200fc0891291 0x84433081f700de) (w 0xce427481af0a32 0x32c5f083b10582 0x302449c85031962 0x274c003800d001e)) (q (w 0x24e40038c090a06 0x2fda010c00d001e 0xc62818519040e 0x340078c091272) (w 0x1c45fe4035800e 0x3c49c80071812 0x195201bc035001a 0x11ec01b85190f9e))))) (q (q (q (q (w 0x30242818021006a 0x1c006800f1272 0x3603c8c96800f 0x452003c0070035) (w 0x22416f400f8862 0x5744be4021800e 0x37201ac15f02c2 0x15d452040378212)) (q (w 0x7b4179403d9702 0x10600383030442 0x9da025c4771159 0x7b436285e902da) (w 0x1dcc65e8193030e 0x20540208c5d04b2 0x1fcc40687991026 0x160c11780890106))) (q (q (w 0x325416886dd0442 0x11942f284670bbe 0x1660098211000e 0x233a030ca730b39) (w 0xe4c009405980b2 0x196113801280c7 0x4a034c5730025 0x153c009406f8a9a)) (q (w 0x1d623b801280e3 0xf9203cc53908f9 0x1c2c6407b800e 0x27e1c78012812f) (w 0x4a05ac3910025 0x1c29440b9872e 0x30e0038526817f 0x4a063c0070b51)))) (q (q (q (w 0x1c21c40cb8ada 0x3764f3801281a7 0x2602073c53908f5 0x287c00940ef800e) (w 0x3ee003844c81ef 0x1c0a07fc00708bd 0x2e040094101800e 0x44e5c38012820b)) (q (w 0xb4208ac8910025 0x1c2314117800e 0x47e0038464823b 0x12c2090c00708cd) (w 0x1c2634131800e 0x53e00384d6828b 0x4a0a9c00709a5 0x1c54009416d8e22))) (q (q (w 0x5ee003854682df 0x2de20c4cb830025 0xd2c009419d8a72 0x6ce3448012834f) (w 0x4a0ddc3850025 0xb9400941bf9192 0x72600385648387 0x4a0e6c8970025)) (q (w 0x1c2c241d591ca 0x76e48f801283b3 0x4a0eecc1b0025 0x1c2c341e19892) (w 0x7a61fa801283c7 0x4a0f5c53905dd 0x1c30e41ef8f4e 0x5a60b4801283f3))))))))) (q (q (q (q (q (q (q (q (w 0x16920fecc870025 0x98c0094209800e 0x84e6178012841f 0x4a112cbff0025) (w 0x1c17a42278e0a 0x8b600386588457 0x19b211ac70f0025 0x1c4c54241800e)) (q (w 0x92600386728487 0xd9a0e9c00703a5 0x1c351424b800e 0x9565208012849b) (w 0x1c6a12ec0070dd9 0x1c37c4263800e 0x9ee003871684df 0x4a060c0c10025))) (q (q (w 0x1c311402d805a 0x6560ca801284fb 0x1b9a064c0070191 0x14e40e54281800e) (w 0xa1600387d88397 0x4a144c92f0025 0x14e42bf428b97ca 0x6b600381ac8523)) (q (w 0x142149c0070605 0x2e140094051800e 0xa6600382aa852b 0x25214ec87d0025) (w 0x1c00a4095800e 0xa7e0038694802b 0x4a151c0071041 0x2e9c00942a58e16)))) (q (q (q (w 0xaa64558012854f 0x1bfa155c8ad0025 0x1c37a42b9800e 0xb1e0038826857f) (w 0x3ca167c0071049 0x1c44240f3800e 0xb56453801285a3 0x4a16fc00710e1)) (q (w 0x243400942e1915e 0xba600388f685cb 0x4a177c7c10025 0x14e440f41a38346) (w 0xbd600383aa85e7 0x4a17bc00710dd 0x286c009421b8436 0xc0e249801285ff))) (q (q (w 0x11a183c0070ab5 0x1c1b64047800e 0xa600380288617 0x9b201cc0390025) (w 0x1340094007800e 0x2de05b8012809b 0x4a01ec03d0025 0x14e402c40138096)) (q (w 0x53c2378cb88097 0x20b41ee883880b3 0x1fa40ec87e684db 0x211c650878a83b3) (w 0x1fa45c787e6861f 0xc7611080fa8633 0xafa191c1470f09 0xf5407743298442))))) (q (q (q (q (w 0xcbe4848120865b 0x33c54c4331889e 0xce610a80708667 0x11aa19dc65701a5) (w 0x22dc08f415782ae 0xd06454814e867b 0xc3c41c4345891a 0xd1e5e7818c861f)) (q (w 0x47a020c041053d 0x51c41643498c76 0x7fc0f9434b8efa 0x4b42d685e90302) (w 0xa340e781f0825b 0x15020f9c2730472 0x6c4180c4710602 0x194c0f982770412))) (q (q (w 0x61c0c285d70d5e 0x964085812b020e 0x189c110804101f6 0x1bbc08f85e50c76) (w 0x2b1c2a041f38242 0x1abc11c823d154a 0x6c40db85d7025a 0x4a415f824d0526)) (q (w 0x1bbc0f980e101b6 0x47c09086270c76 0x2ec0fe41298442 0x17e0df805f0182) (w 0x54a05dc5550671 0x99422040c18aae 0xcc441d883902a7 0x1bbc09041bf81b2)))) (q (q (q (w 0x8f645f880a83e7 0x162060c37f0181 0x237c0a7433989e2 0xd9e65980d286c7) (w 0x75a1b6c8070289 0x2f607483c5017a 0x1cb43a180290e95 0x75e39987350e7e)) (q (w 0x2442187c30f0fdd 0x20fc3f188430402 0x78c31388410e7a 0xdcc27a4201823e) (w 0x6c467829e86e3 0x81e1038c5086e7 0xe2a1bdc0d90815 0xdb41cf80b11626))) (q (q (w 0x10c04282c90532 0x342058c0d302f6 0xdf63f9836386c6 0x139c5eb80ab0f6d) (w 0x1fd4072862e8157 0xe160dc80948703 0x1f6c15a82b10036 0xe3e1bc82f08717)) (q (w 0xe4615982b51371 0xe4e03a8b2105dd 0x39420889270c5d 0xbc43fb87f5021e) (w 0xacc15883931546 0xdf41c587fd00ea 0xdf63e182b1055e 0xace15982b11261)))))) (q (q (q (q (q (w 0xdf40f9c1f30721 0xac4157836286fb 0xd8e1be87da8563 0x12420f9c1f30fb5) (w 0x1fec3e181870682 0xd0615a82af06c6 0xabe15a82af1341 0x2a8a158c2b10f85)) (q (w 0x1d43c842b580ea 0x26ec39381ba86c7 0x190c15988050fee 0xabc35d88a90d32) (w 0x1ff41c083630ff6 0x1fcc1c581f3065e 0x1ffc3e187db0562 0x30dc51441f38682))) (q (q (w 0x1d400281ee855f 0xace03a816c8563 0x2c9c60082f70a65 0xe6417282c10366) (w 0x4540bf82b10566 0x6c001800500ea 0x32c4a04005866e 0x140e184bb05c2)) (q (w 0xcdc08a81a100ea 0x1403a893c800b 0x241cc81ee800b 0xb0416c82db0656) (w 0x1403a8b27046a 0x7ba065c07502da 0xb40d341a180ea 0x1d458b816d0b62)))) (q (q (q (w 0xb6450641a7800a 0x10b40c480b38166 0x120d3c005034e 0x1d40b681890166) (w 0x1d40bc80328167 0x2b4c059416d8452 0x2fec29a42358566 0xaec5d482f9039a)) (q (w 0x13840d3800500ea 0x1611a80cb0166 0x1fe03f810d0275 0x21da059c4b70939) (w 0x2d2412c8c8d0086 0x7cc45b863b08ea 0xb74080801c8197 0x162c3a541a78586))) (q (q (w 0x345c0a581491092 0xbfc0e382ee839b 0xbbc577423580ea 0xc6c01642b18582) (w 0xac411a85090312 0x2da11ac0750226 0x2de0d98505040e 0x45405b858f0385)) (q (w 0x2ec417182e505de 0x412001c0750006 0x1d400480b90436 0x8a4379816c816f) (w 0x7740bc8c2a820b 0x27c15882bb020a 0xc05b807503de 0x5b604f83cc820b))))) (q (q (q (q (w 0x4120d9c2ef0562 0x1740c481b30a0a 0x2c9c00180b702ce 0xaa202ec0750366) (w 0x24f40f783c30556 0x6cc00180090642 0x2de11a805d00ea 0x1940c6817710c5)) (q (w 0x2e41818233052a 0xc02e80b702ce 0x8d403a81b3164e 0x42400c8b3e80bb) (w 0x5ec1b683db0086 0x7cc1bf833101a6 0x25e251809680cb 0xf601e806904a9))) (q (q (w 0xd442e88365169d 0x34c33c80e1069a 0x2c0a034c1f3028a 0xf1c11940b783e6) (w 0x41602e8075022a 0xc01782e3066d 0xbe5bd825c8007 0x9da08ac1ad1195)) (q (w 0x61c1bd416784fe 0x6ce446829e835b 0x1ea0e1c41302f5 0x260a03dc87f0d3e) (w 0x7cc2e941ef83e6 0x60f98000840f 0x176210dc1f30bad 0x7cc48c422983e6)))) (q (q (q (w 0x9560f985cc846b 0x1dca12ec1f30ba1 0x7cc02242a983e6 0x8b60f9822c808b) (w 0x16b2040c1f30101 0x7cc07842ab83e6 0xac60f98cbc81e3 0x2b2057c1f3015d)) (q (w 0x7cc00a40ad83e6 0xace0f982f4802b 0x11a014c1f30051 0x7cc099404783e6) (w 0xb6e0f9830a8267 0x4a2096c1f30259 0x7cc058412983e6 0x7ce1d2811e8163))) (q (q (w 0x3ea170c01b09ea 0x5205dc11d0176 0x22c4444015828e 0x75c3a2411d80e6) (w 0x1dfc13187e283af 0x1f32131c3eb1092 0x29ac2108cbb0116 0xcea171ccbb0116)) (q (w 0xb9665d82e300e6 0xbbe1928a0713ea 0x474131837103ad 0xb8c65d808b0402) (w 0x1c3408f862705de 0x6c073804f022e 0x1eaa045c32501ba 0x47c313828503ee))))))) (q (q (q (q (q (q (w 0xb5c4cd82c10116 0x39c0278a2f122a 0x32ec039801b11ea 0x10641c6832501ba) (w 0x32ea027c2e5064a 0x1dd2027c04f00a6 0x12a417640538132 0x2cd429e80708117)) (q (w 0x3fc09082151212 0xf8c1d383af058e 0x33fc43981571056 0x24940ea85ba8133) (w 0xa6442f8131037e 0x21cc1f180d71032 0xcc4002411d9056 0x21b4354885f0796))) (q (q (w 0x108441d811d16fa 0x99404c82c105fa 0x35c43983e302ae 0x345c415874b19fe) (w 0x5043b681cd0292 0x141419381828133 0x51429e8936823b 0x99406c82c701f6)) (q (w 0x60e0a580ee81b3 0x6f20dfc27b1071 0x12413c41bd8622 0x26cc40b404984ee) (w 0x1d467c82128403 0x11e02380588427 0x16616489130289 0x9620f1c35f03c5)))) (q (q (q (w 0x18ec1108aa501da 0xb540f08ce281db 0xe4214847906f2 0x4b201cc02d00be) (w 0xa4c3138283036e 0x4a4020811f049a 0x4b43008766825b 0x1d5408783290eca)) (q (w 0x1d840e282050036 0x71608c875d0e9e 0x3194134828f004d 0xa1c12641cb8396) (w 0xab2096c129025a 0x4b20f0c20b04d6 0x6c3aa8263821e 0x1d840e281cb0ece))) (q (q (w 0x4643e6875d0e9e 0x4c0148764838b 0xfec3b687670992 0xa2c3aa820f004e) (w 0x5e4134828f053a 0x2c0e2874f0ec2 0x6c22d814b0046 0x1db404381308397)) (q (w 0x21e13f82970eaa 0x5040e58c6503c2 0x2c0e287cd0eba 0x72e22d814b0046) (w 0x1cc17d80cf053d 0xe451680a3014e 0x8141d98755021e 0x5040e281cb00da))))) (q (q (q (q (w 0x116c3e680230eba 0xeca051c14b0016 0x21c15641c592da 0x322043c75d0416) (w 0x183409588930742 0x11741b4836f0032 0x1b8c24782490116 0x45c37e81870946)) (q (w 0x2a200cc12113d6 0x22e1b182f116d2 0xc1427781890ec9 0xda45a080bf11ae) (w 0x1d8c04587590112 0x51436e86790032 0x1d743b083b5022e 0x1d9c156801b03ee))) (q (q (w 0x21c632828f004e 0x7140a080230ed6 0x116c00587cd0146 0xccc14f40198296) (w 0x2940ba80730172 0x1c2043c1a90dd6 0x32ba045c247047e 0x7a43b3876308da)) (q (w 0x6ac0438b7d156a 0x27f41a3808b18ca 0x1c04150830506ea 0x7143aa810f0d26) (w 0x1d7400c87cd0016 0x1a6400d845b0046 0x50409089eb028a 0xb40a580a30ed6)))) (q (q (q (w 0xa6c22d814b0046 0x8840a840198032 0xa5c3aa876d021e 0x4b400d408784fe) (w 0x6c13180cc814b 0x1d3c3b080270ece 0x2c043811908b6 0x1d3c3b080a4804f)) (q (w 0x43c00c800b0232 0x52c22d80230eba 0x1db42ab82b88017 0x6c19487650a32) (w 0x43c00587670422 0x64013825b0f9a 0x8c3ae80a30ed6 0x2e066814b08b6))) (q (q (w 0x17a200cc21d0ebd 0x6dc2a08255090a 0x8e0af82210362 0x9e3f781530fe1) (w 0x132a011cab10045 0x19f45b7820d11ea 0x11ac08883f707f2 0x28e13286a8810f)) (q (w 0x92c0d881b701e1 0x29608f85e504f2 0x20b2054caf104ad 0x1a641ba80630e02) (w 0x1f8c18e81450116 0x2a603a80a88117 0x23c4147808b0559 0x35442381c504ca)))))) (q (q (q (q (q (w 0xecc68d408b8032 0x6ec56440bf855a 0x694536803f0512 0xc7401c8a2d014e) (w 0x96c13488f100da 0x5043f1808b017e 0xe6005801901aa 0x7c40e882710265)) (q (w 0x326426c887b037a 0x126455a846d1016 0x270c12b8af1030a 0x178c313863b0bca) (w 0xb3c0a2811f029e 0x35441e87e30372 0x9ac00d88410032 0x63c12d81ab033e))) (q (q (w 0x7742b48478807f 0xb3c01482151086 0x21040bc883d0f4a 0xa4421406d9092) (w 0x210441e87a5182a 0x884036408b9092 0x1f8c14b808b059e 0x2c0a0803f055a)) (q (w 0x77201fc0390036 0x854110863b0152 0x211c167811f04ca 0x2040b9406d81aa) (w 0x31c28f84fb0492 0x14d42cc88430aaa 0x212441e87a50942 0x13bc2aa80c68117)))) (q (q (q (w 0x1232037cbf700de 0x1d441f8af10116 0x1c344f5806f08da 0x1be42481170242) (w 0x1ba045c4bd0209 0x854110821f042e 0x47a037c18f02ee 0x22a054caf1113e)) (q (w 0x7ac001805d1552 0x6c036806f0152 0x5e4005801901aa 0x504156829704fe) (w 0xfc01c800b0fc6 0x1be57881f280db 0x67c3f1831d052a 0xfc036825b0356))) (q (q (w 0x2c00c80d50072 0x6a01cc58b0036 0xa4424403f80de 0x136420804d00db) (w 0x20f43d2803f0006 0x6c42187e3063a 0x81410588f10422 0x2104255806c80df)) (q (w 0x22e421883d0f4a 0x8b415881b10bd1 0x2fe0948221025a 0xa2c14e800319a9) (w 0x984423808b017e 0x464008806f04ca 0x354421883d0f4a 0x1f8c478828f045e))))) (q (q (q (q (w 0x84410582050b16 0x2c00c801b0072 0xa740098cd48007 0x61407640118516) (w 0x22c00880bf023e 0x641328261108e 0x6c421883d0f4a 0x4e00587e3045e)) (q (w 0x44107806d1081 0x210c41e87a504d2 0x132008c7e30036 0x1f8c421883d0f4a) (w 0x1741e38336809b 0x4401f804d007a 0xc0c68013063a 0x23c406a828f0fc6))) (q (q (w 0x84410582050b16 0x2c00c81190072 0x1d401940038036 0x1dbc1f481288023) (w 0x1d402f40138f02 0x95c0c38783000a 0x1dd4009811f0c76 0x2c00c814301aa)) (q (w 0x4e00d80030ff2 0x23e40e680290ee9 0x1e1400d87810ede 0x2c00c87f90286) (w 0x38a009c0030026 0x994009403387ee 0x5040a188c10f16 0x6400187f90066)))) (q (q (q (w 0x4d429b400b8016 0x2c6538211183a 0xe0a080030ff2 0x1f3453581410865) (w 0xc8c42040038006 0x4e66788428017 0x1f8a019c14d03ad 0xf2201cc841022a)) (q (w 0xf64f182d7017a 0xfe03982490035 0x1361e88aab07a5 0x322036c14b0ec9) (w 0x4f2037c17b177e 0xd6c03980d500f6 0x1b417882dd07aa 0x1443f4407b8eca))) (q (q (w 0x22e419876500da 0xf2412d82c300c1 0x18606780bd04ae 0x17c11080d504b1) (w 0x22c08f863b0fd2 0x1ec23c8857030e 0x1d9203dc01b0eca 0x116c03d88230306)) (q (w 0x5142f1894480f7 0x1ec408876500da 0x4240bd407b8036 0x2f60cb84968117) (w 0x6fa05fca230511 0x20ea06bc3e301ae 0x1a3c383844f0e62 0xcc4077882c81db)))))))) (q (q (q (q (q (q (w 0x42603d8840820b 0x4560c5821b0c31 0x1cca094c88f1059 0x3943e4412d8382) (w 0x57c0ae81f4826b 0x11d40328128829f 0x178c4c48d3f01ca 0x741bf81450262)) (q (w 0x5461ee80ee80cb 0x1ac20a9c23b018d 0x1f9a0bac4730452 0x214a00fc831003e) (w 0xa441941778486 0x6261ea82e68307 0x720c6c58b0039 0x17606780e500ba))) (q (q (w 0x2b3a0b2c165136d 0xb0c050419f95d6 0x31340c684548353 0x63639987550826) (w 0x622035c06b1269 0x5140e488b70cf2 0x1d407b4189823e 0x6261b581888357)) (q (w 0x4f20dbc32d05e1 0x7f400e41bb81c2 0x9616c8024837b 0x233a0dfc27504b1) (w 0x178c09e826f0b16 0x1084137413d828a 0x107434381948383 0x327c43941c58836)))) (q (q (q (w 0x16020e4c86510d6 0xdd4266807102f2 0x26c40d38b35093a 0x177c10a8c8d02fe) (w 0x51409080fb0d1a 0x1362038c3d501ca 0x13620bcc1b509ee 0x31720dac1b503a2)) (q (w 0x3940de41cb8826 0x24b416041bd819e 0x350c16b8d40839b 0xb02089c4790226) (w 0x47416b82cb02da 0x1ba089c113009a 0x31a0b6c6fb07aa 0x4fa063c4850906))) (q (q (w 0xb0c1dc835b00e6 0x16420483c0827f 0x2140dd40598592 0xf3445b8796810b) (w 0xeec1a783d50cf6 0x109c05f41bb86d2 0xaf41fd8194817f 0x19343de41d18576)) (q (w 0x75e0af81630f5a 0xcd40e5805110b5 0x23e2028c1210bbe 0x251c0c6419d833a) (w 0xcd420987ef0fc2 0x1a342f1819d00a2 0x1eec062418d828a 0x9c19a41cb8826))))) (q (q (q (q (w 0x178c0e583d500a2 0x1443ee4027828a 0x9e013819d031a 0x394028c7130035) (w 0x178c013818d803a 0x162c1404027828a 0x9e013802c833b 0xb60a285e300a1)) (q (w 0x9c028c01d01ca 0x64c0ae8114804f 0x104c09e801a822b 0x62c0e98200827b) (w 0x5c0c9825d0c2e 0x10c083813502ba 0x484069817b0bbe 0x62e072822101f6))) (q (q (w 0x1fbc3aa8c0b01b1 0x121c09e801d0316 0x70206cc027038a 0x6c06c801d01ca) (w 0xfe40e54027804e 0x9c0a285e3031a 0x3660e0801a804f 0x4f609e801d01ca)) (q (w 0x74c00d4027804e 0x6c288881a8317 0x5b20c6c1450bc6 0x206c3af876d021e) (w 0x3540c687588383 0xacc3aa402d805a 0x1e4c3f2808b0452 0x308c0a285e300fe)))) (q (q (q (w 0x1f8c3f087dd010a 0x5142f18027005a 0x1fe010801a805b 0x22e3f18221059d) (w 0x2d94101418d804e 0x263c4658181039e 0x18a403483170412 0xaa4158810b0ce2)) (q (w 0x2240a7802103c6 0x1a7c31380698036 0x88408b811f0312 0x36c0728407090e) (w 0x35400e875501c2 0x62c0c6802d01ca 0x3ea0e5c815031b 0x1f7411081cb0402))) (q (q (w 0x3d403f418d831a 0x740c6802d03fa 0x3543ac80cf01ca 0x6520e5c18b00ff) (w 0x3bc51483d5084a 0x2cdc0a8801d00c6 0x205c405817b01ea 0x9c0c6807f0396)) (q (w 0x884034407f805a 0x45c34f8407090e 0x178c042811f0c4e 0x1d5400e8189028a) (w 0x39406d80d50ebe 0x962034c02d004e 0x88462e8107022a 0x1a6034818a810b)))))) (q (w 0xab40f0804b0f35 0xecc0aa827704fe 0x5c04288cf03da 0x9640218b3704b6) (w 0x2054069817b18ba 0x179403487dd0442 0x121c090811f0bbe 0x4b80fe)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,1761313),(2,1058472921126355058),(3,702640709861376022),(5,1053965468576858145),(6,12322934004626561294353),(7,1139539364089176271),(8,1058473471284412530),(9,1080987066341130273),(10,3689785713937504026653),(12,14429192216),(13,46),(14,1753174),(15,86446682586560691547004950),(16,43433863675930),(17,503637011892219260677503533414140478570502),(18,1085494518286508233),(19,127008694190112),(20,37783101309057959738073122),(21,127008760782983),(22,127008224428064),(23,8523287566047618203704),(24,139104396075234),(25,76171182126798502743105569),(26,25840872243214),(27,104584702257691367991533587),(28,8634085085592380891150),(29,954875282531164297),(30,1013428677844263113),(31,9597411376),(32,517946395894956054),(34,411077715827796721407849408258558233034758),(35,20605366676720917908702815054700265506),(36,1414163272303001611),(37,127007418376224),(38,968387732626915470),(39,14698537099),(40,119861130412064),(41,10469457953),(42,9150548910051005161487),(44,846782120068754462747490697230),(45,70730241035688682462544019),(46,129208119345175),(47,124259512541298),(48,7261870236195257180381791541583910),(49,120410953375858),(50,554663031952743794030865399840),(51,2973983),(53,1058470171139219601),(54,128649974784033),(55,972895723119181850),(56,5111781310923779045485787828903992),(58,129208120270962),(60,15705333875),(61,15704342625),(63,136354945679392),(64,1823983689890152463),(67,1085491219684516000),(69,136354475171936),(72,117269494126184688160931874),(74,58830449360938),(75,13872496541113814548536),(76,1135030814846713889),(77,1558365328307208220),(78,9335174025161289031864),(79,118211795902578),(80,846853145309220564801958363154),(81,544997684231733273),(82,30225359365392793736527878),(84,8486511133002838695958),(85,1121528814206009575),(86,15052993577442018517068),(87,34456525915544701768908806),(88,282281462117727569246540791830),(89,1085494517279801510),(90,120410819158130),(91,2028456387322359838346022978994186),(92,118211661160562),(93,7748177509190992330774),(94,1360118426701742121),(95,9335174024612539981938),(96,4612231017210325950489),(97,1657386792527921200),(98,1288149350664634390),(99,208915598712892),(100,6107578394),(101,1072090531616993033490838765574),(102,6510034977),(104,1504245711217672239),(105,2147663886),(107,74961443997391345747755033),(108,1013430326506291222),(110,986406529451376754),(111,1396163717200396307),(113,15101264017),(115,15436898419),(116,1753239),(117,8855491120847081283680),(118,71783423479384008735369059903935291414),(119,6510280736),(120,30225322435874200030887942),(121,50031738748942),(123,124259512524914),(125,3758506006),(126,927808049665204302),(127,66526292361241),(128,5906292806),(129,131956025983003),(130,67707889196797712646012950),(132,15705309290),(136,132506252083360),(137,42041866001036290308777974745378439282),(139,413),(142,132506923425997),(143,432),(144,420),(147,103372308143959300899389462),(148,123159932829723),(150,10552186171942806749206),(152,416),(153,6368924221690545797376028109258758),(154,1396179112242405414),(155,136903694917813),(156,157232310468630),(157,157232310468622),(158,123709756653600),(159,10552469903119055642650),(162,428),(167,166029410197518),(168,66526963752992),(169,14020088505350335438901),(171,123709554925713),(178,69823804979453880693768326),(179,1414234190802993194),(180,1049459124130234482),(181,124804368777350),(182,7932662954980949622810),(183,124259109585010),(185,14905419600110310195234),(186,34458297014635613919461382),(187,206724829847640),(188,13356005718149585920045),(189,2147696662),(190,194621209362531),(193,4746623626894720582530777607430178),(196,968327251500466193),(197,5301862422),(205,1612345298024603689),(206,557138912068617900528595370006),(207,128657491878086),(208,1058472920119132274),(209,75264155635162102235725938),(210,1049435480939176076),(211,127007486173272),(212,846853148445275145374047322130),(213,1058472920723660914),(214,11437526317885521518617),(217,8855364958479628582934),(218,13355924648405873598509),(219,1040449725314900000),(221,532377689667644339495916273678),(222,120406858940439),(223,11437247061719987216406),(224,623989487689478800277932015639),(225,15099756570),(226,1040455223679311986),(227,1139539913509396685),(228,7342856273263960832298133620219951),(230,968390482010407054),(232,9187519000632232583282),(233,43433863675926),(234,71032915275520298536501362),(235,138554169499683),(236,8634112117636982063142),(237,1139547610090455154),(239,11585037196439035723823),(241,53331616178208),(242,126458870415393),(247,264949393471234821048244518918),(252,32989308665882),(256,136353266909241),(259,1787947744971800582),(260,481918149437308975),(265,8892389116445908598898),(269,1823976541990764550),(274,1139547610694869106),(275,9187564045425673101426),(276,1841990940500246534),(277,931043344219167655751412285492),(278,37782621477511772579905570),(281,124258908258418),(282,1747451636638908488),(286,1008923978100318286),(288,26391433527334),(290,129206509478030),(292,56628070440974),(293,32989308600346),(294,63225945612314),(298,1751918947952836614),(302,1769933346462318598),(310,9150593986729276547159),(317,50031738748950),(318,56628003291150),(320,8043708236829399711766),(328,1135041810433212531),(329,63225878364186),(330,1058473471284396146),(332,463919145969901590),(335,1745010702),(337,63779392602162),(338,1139531116543623282),(339,1121520566325100658),(340,1842004685469474822),(341,213857293492234),(343,986403780873609350),(344,1751932692922064902),(346,1058472920723611762),(347,12027736546106740891654),(351,481917599077490714),(355,66528238829593),(358,113260167282721),(360,119860592492576),(361,129207784521866),(365,37782879916581337239511074),(367,123151745024026),(368,1080990361922764822),(372,481918149437284378),(373,1080987070233444441),(376,127008090284239),(377,1666451723256750181),(383,986407080079573106),(384,67133519155187911042231414372339908647),(387,7637438494102201303062),(391,104581233990652157318070354),(393,12175256455500821782538),(394,12175328513094859710474),(395,12175328519691929477130),(396,108207494967626950399967279),(404,517972784979501082),(406,14563418144),(408,517963990832963606),(411,1058472919313989746),(412,4612203994514123972650),(414,287),(418,57181517660198),(419,103365301502086),(420,311),(421,1008926173768138785),(435,113812741292054),(441,113259361550358),(444,136903762043084),(445,1396182410777116697),(449,409872648215150614),(450,481939041164943407),(451,12470404365078758055954),(452,896344759624742151614636867626),(455,1121523315238363340),(470,1058466323519627468),(473,101166680875153),(478,1540279456911474710),(479,1540279456911376406),(485,74962034905763282190721184),(496,1855545175393804320),(502,1504246261309030447),(513,1117016417008943264),(519,190221619118106),(521,1843223),(522,1135030261869674529),(529,170430141235250),(542,9663864848),(548,1288061931168702486),(553,8855486620552029077654),(560,15101255837),(564,79170139275279),(568,194620672491619),(570,157236001505306),(572,15705358563),(601,891425031574052344718489354278),(630,1612398074985766950),(664,16980582641),(669,1058472370632253645),(671,131949516423225),(691,8523382168583599734931),(708,103915124400275),(709,123709487816849),(751,3449143),(753,3514655),(754,3547451),(756,14315123789751604543522),(760,8855419053355559501905),(764,1288149350664634382),(787,3547439),(797,3547447),(811,1753111),(813,123708950970510),(826,1139543211977072800),(828,3514703),(834,1035948325181448397),(838,3514711),(841,190221619118139),(844,3514715),(848,62128917241881),(858,13356465085309967097903),(859,15101239456),(864,16980336853),(884,10552519474048621871126),(887,3449203),(908,1288072927291637782),(952,1035947225669820618),(977,981864992377716826),(981,16174915760),(986,6774919088359793276237139554197518),(995,1139539912234213546),(998,15033565217),(1003,1288055334098911249),(1007,1117015867252219962),(1020,15033663521),(1034,13825064983),(1037,14630469655),(1038,113256207859745),(1051,119860592492571),(1084,199018785882147),(1085,1288072927291588630),(1091,1040451924674601102),(1093,119853277724705),(1098,126458467762203),(1112,136354475982937),(1117,1360143715536330794),(1122,13892698183),(1123,1288079525166710798),(1125,11142315338119512449038),(1127,113259361722383),(1131,12322906976431257542670),(1132,7490080713748104462364),(1136,14631010331),(1137,1053928084376207393),(1146,127008023109834),(1151,103365905481785),(1160,11142315362309506465839),(1173,127008023109774),(1182,127008761233542),(1185,116562125717702),(1199,126454307012635),(1201,132505715417264),(1204,127007485730951),(1210,1035947767102824487),(1215,1117016417008984224),(1223,11142315338119445266446),(1224,123153423269945),(1225,1630414672786972770),(1229,14698479773),(1234,1058466322848465038),(1237,91276150149420264703877134),(1238,1121528813870317752),(1245,16980336840),(1247,1612398074918617126),(1254,3416427),(1262,1711436585461702716),(1263,127007486189710),(1264,8302003222551797006486),(1269,3449191),(1277,123709622509772),(1280,136904298930380),(1283,15101288648),(1288,9187577558973267247304),(1296,129207314800838),(1300,120410617782426),(1321,9335174029561080512725),(1333,10470162465),(1335,1040449725517127830),(1338,9150666051479267909830),(1341,1121523315976560841),(1344,1135039063265132746),(1361,129207784661199),(1362,1396179110363332646),(1366,1558298803491651610),(1377,129207314800775),(1393,11585037213481465954351),(1397,13893214406),(1400,1035951066040360999),(1402,9298244509316563935374),(1415,1414199006430928938),(1424,1085496717980852429),(1432,15435874327),(1434,188022394642514),(1436,131951865233435),(1440,12322934001327489499150),(1444,157236001505294),(1446,118211594018951),(1451,132506990739601),(1459,13892698187),(1467,127007486197961),(1470,16175136913),(1480,1085496717980950733),(1483,132506251952273),(1486,224308023312483),(1488,129206508986507),(1492,127008761258150),(1498,138553095847963),(1501,1135039612953878729),(1509,1085494518957547689),(1529,13355929156955920621615),(1531,129758144512172),(1537,127008761233547),(1539,129207314800782),(1541,136345415245882),(1542,123155772473377),(1544,117654254460986),(1553,475159),(1562,94909975115782900746747951),(1582,1396179110363332630),(1588,1035941169227751463),(1589,136355146186809),(1590,1053928081825685531),(1606,170430141235238),(1610,113253590360079),(1612,1008919572671488015),(1615,109412398870107956040917039),(1619,131951865233441),(1625,13893156879),(1635,136354072559643),(1654,136904298823840),(1659,16174424169),(1663,136904298463389),(1664,16711950493),(1666,1396182408294162473),(1667,136904298946705),(1668,93702893078760104319565851),(1669,136353803870266),(1671,119856431841313),(1682,1080987065535692849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209567 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2ac3af81bb0ecd 0x68c1e9833f0586 0x35400e806303a2 0x9c067805d01ca) (w 0x1fc016801b0112 0x3ac5f940698096 0x34a042c7e31092 0x1a600d808900d2)) (q (w 0x6e409c80670711 0xcfc08480f50156 0x68c23680751452 0x18c02f80bf03a2) (w 0x3ba033c7dd0036 0x20540338089847a 0x1fc02580691016 0x4a2013c02d004e))) (q (q (w 0x4ec2fc846101de 0xbc41ea81450bc6 0x74016c92b00e6 0x592025c02701ca) (w 0x288403c406782d6 0x13c2b380670056 0x7416e892b0096 0x12e01380cf01ca)) (q (w 0x24ac00e88c5024d 0x514069868d00e6 0x32ca033c04b004e 0x9c034c0d305ba) (w 0x1fbc1bd875480ff 0x2fe0d383668157 0x1561ea80e300a9 0x154075c1a706b5)))) (q (q (q (w 0x34c039808b00ab 0x6c025807f004e 0x8e432082668117 0x1ee410480bd0102) (w 0x88462e81070372 0x743ef83dd07be 0x301c03d80bf08b6 0x5ec2ef862700e6)) (q (w 0x9c090811f01a6 0x6c025806700fe 0x231c3aa40678116 0x7449580731036) (w 0x2b203fc0e501aa 0x26b4154883507c2 0x317409a825b002e 0x4a43f087a107aa))) (q (q (w 0xbcc6808065020a 0x314039892b003a 0x121c03f80d302f6 0x178c08b80270686) (w 0x48437785df028a 0x1b04443406580ce 0x6c11082db1092 0x4243f187a5107a)) (q (w 0x29ec503407f80e6 0x1cc0328c0700f2 0x9c033804b01a6 0x95431e826680f3) (w 0x8240ae81930472 0x88462e8107026a 0xf7c00d80831822 0x1e4084807f017e))))) (q (q (q (q (w 0x10c603892b003a 0x12c069817b00e6 0x160c09085df00ca 0x221a025c02700ce) (w 0x6e404a846d01ee 0xd64603830500f6 0x12c0138b4900e6 0x19600d833d003a)) (q (w 0x7403281510fdd 0x21040be838480cb 0xaa460383050d62 0x11d4039808306b2) (w 0x6c19e87a51692 0x740258027090e 0x1cc02a406780ca 0x6c00e80271692))) (q (q (w 0x19c3f14055867a 0x2ea02ac06500aa 0x7140db88471322 0x29bc06782f107aa) (w 0x154013804b00c6 0x69c0bf802e80ab 0x1d741f1837b04ca 0x9ec41c81210bbe)) (q (w 0x740728055004e 0x8dc00b80ae805f 0x302c07f82c706f6 0x5ec2ef80430eaa) (w 0xbc3f7812101a6 0x5e025801d01ca 0x1e8c01586b50035 0x2e4182805701e6)))) (q (q (q (w 0x29bc03d88f500e6 0x2734067805d1256 0x1540258131017e 0x9c00b82f107aa) (w 0x6606a80188057 0x9c00b802b00d2 0x9c0db80168057 0x118403985f8805f)) (q (w 0x178c01787e31256 0x15400b802b028a 0x8a45ce4017804e 0x27340dc8879012a) (w 0x340446c402b8262 0x41c07c802b0212 0xa9a017c3050686 0x221c04a80b508da))) (q (q (w 0xbc06587e903da 0x20c1ac8c07060a 0x5ec08f80730086 0x9c24380e501a6) (w 0x12c00b801b080e 0x29bc5a682ae805f 0x741c780631256 0x5c0258027005e)) (q (w 0x1d740878c10805f 0x340409480bf07be 0x74072817b11c2 0x5e0178017004e) (w 0x9c00b802f0059 0x9e07e8816802f 0x4625b8bcb0021 0x1d40d58b910582)))))) (q (q (q (q (q (w 0xbe0ac83ca805b 0x99462e863b01d9 0x19d4072875d07c6 0x232c03680388087) (w 0x12e06687e28073 0xcc402ac3d508d5 0x1ccc0a4875480af 0x18e68088e080bb)) (q (w 0x7dc0f381670559 0x86c358830080cb 0x9dc08382a90362 0x88412681df0092) (w 0x47c2f281210dde 0x26aa024c18502ba 0x19402480410256 0x96c09a801b0083))) (q (q (w 0x3ec2ef86270bca 0x3940a08121023e 0x121c1108003003a 0x222c0944049802e) (w 0x1f3400b4067821e 0x5c024804a80d3 0x189c0a0804080f3 0x3ec12d811f0bca)) (q (w 0x177c09a822101ca 0x106001801d0242 0x1d540a184210ee9 0x3940a0805680f7) (w 0x12403c807b0fc2 0x12600b8003003a 0x15e0a08b9700b9 0x127402d81230349)))) (q (q (q (w 0xa6c07d8347042a 0xec053405b84b6 0x16c1568589024a 0x23449e816b01d2) (w 0xb644ef8b771442 0x13c4cd84250852 0x16e03688408077 0x7407281410075)) (q (w 0x221a01dc0170006 0x7dc01c8073084a 0x5c08f803b0c4e 0xee02482b50036) (w 0x4cc15880910845 0x6440fd818501e2 0xd40f8898f0f02 0x39409580f90216))) (q (q (w 0x179431381210bbe 0x6e4001801d023e 0x11b464f841480db 0x854443816f054a) (w 0x1b414f82bf00e6 0x39401d80130016 0xad409889cd0036 0x5c001801d0092)) (q (w 0x349421580328017 0x189c00d812b0072 0xaa019cc0d023e 0xee10f8359060a) (w 0x1f403b8743057e 0xcc14f80730106 0x121c00d82b50016 0x5c001801d01ca))))) (q (q (q (q (w 0x20bc0c1400b8092 0x43c0818bb5006a 0xc00e80e50256 0x3c412d84228067) (w 0x7fc0fd8185055a 0x263c417829703ee 0x42c08180330072 0x177c0a0812b021e)) (q (w 0x7408f86270242 0xea03cc05b0006 0xee039808300fa 0x1e403dc29f057e) (w 0xc00e80e5090e 0x16c024801b0016 0xec14f407f802e 0x1fc1a588e115c6))) (q (q (w 0x2c072848700b6 0x47c2f280490036 0x2e00b8003003a 0x277c04683531279) (w 0x1ac5d082c105a6 0x13bc06182ea8077 0x1fe403a83b317ee 0xa5419b84a1034e)) (q (w 0x96412d817f00ca 0xec0b782150846 0x177c2f2800b00ea 0x45c090811f0dba) (w 0xc00e80e50282 0x1a4024801b002e 0x120c1eb82348017 0x2fcc1628b350612)))) (q (q (q (w 0x2841ba8389010a 0x1ac4341841902fa 0xac15882a9060a 0x41c01a898f030a) (w 0x39407a812b0216 0x514346805b0372 0x4c44e6811f0c4e 0xee2038003003a)) (q (w 0x75c40680291031 0xec032c1b310f6 0x5142f1805b01ca 0x4a01dc003003a) (w 0x3262009c42b00da 0x1a614f887b103a 0x394243803b0026 0x16c00d800b0092))) (q (q (w 0xc00e81450bc6 0xcc032403b802e 0x740a285e301ca 0x1e447040658006) (w 0x178c01d806900d7 0xc00e80e5028a 0xee00d800b002e 0x5fc12c827503e9)) (q (w 0x2a0418f82c11752 0x4842ef80e50256 0xc00e811f0c4e 0x1d400d80e500d2) (w 0xc00e81450bc6 0xdd44588b3480f3 0x5fc12c82150466 0x8940e382c11752))))))) (q (q (q (q (q (q (w 0x48434685df00f2 0xc00e80e5028a 0x2c00b81ab00ea 0xb4a03cc0490076) (w 0xfb418282c31806 0x20dc09485f11682 0x6c095810f0206 0xb4c00481a080ff)) (q (w 0x2ab4064830506ea 0x20240a2869900ea 0x19e403f80688013 0x7407281450bc6) (w 0x6c00580170006 0x1e4024803b00ea 0x2d43d584448017 0xc145bb84191336))) (q (q (w 0x263c0fb81850056 0x4ac08581070072 0x189c02d848701ea 0x6a41ae403b823e) (w 0xac00083050cfe 0x20c03e8161043e 0x39414f82bf00e6 0x9203cc1450d1a)) (q (w 0xe44dd81f712c6 0x101c03c812b0076 0x2c024801b090e 0x7408f862700b6) (w 0x1ea012c0170006 0x9403380e5090e 0x6c0248003003a 0xb02012c01700b6)))) (q (q (q (w 0x2d43d582c30166 0xc1434184190142 0x5fc0c2802b0552 0xd401c898f03ee) (w 0x3d4095810b020e 0x1a3402d80e5090e 0x7408f8627028a 0x39403484070006)) (q (w 0x178c00580490036 0x5c001801d028a 0x5f40da403b804a 0xaa431486b10406) (w 0x5340c881850562 0x4a401a8039131e 0x189c02d80e50256 0x7409889cd023e))) (q (q (w 0x9401d80690006 0x39424381450bc6 0x12400b8003003a 0x9600d800b0a36) (w 0xb02008c0750021 0xe603a81ab1722 0xab4087827f03f1 0x12e40d3821304da)) (q (w 0x96c0bf8295066e 0x5bc10a80fb04b2 0x5041138b210582 0xe409085df01ca) (w 0x2c02480750022 0x5c001801d004a 0x21ec0048c988077 0x178c01d8067053e))))) (q (q (q (q (w 0x940088039028a 0xc00e80e50036 0x12c0058049002e 0x14fc0e44009802e) (w 0x264635846d193e 0x2bac500807114ea 0x107c23583d5034e 0x4c44e6801b0282)) (q (w 0x3aa005c003003a 0xcc14f807300aa 0xc00e80e50282 0x5c005800f0036) (w 0x238a005c0090092 0xdcc2108ca700da 0x6c001801d01ca 0x21ec0148c6c8023))) (q (q (w 0xb340bb809903ae 0x107c21083d5194e 0x4468380e3083a 0x45c37e801b01ca) (w 0x7400481450bc6 0x4600580170006 0xcc032887b1021 0x740a285e301ca)) (q (w 0x21ec16640258006 0x9421a803391c2 0x5142f1800b0022 0xc00e80e50036) (w 0x12005c009002e 0x25fc0ea40118842 0x445358d0701c6 0x5040058005056a)))) (q (q (q (w 0x2402480170006 0xf540d389428017 0x11ac33a86b71776 0x2eec50340258282) (w 0xc2014039883e 0x2eea01dc14119fe 0xe4019803b086a 0x6c01281450bc6)) (q (w 0x5c001801d01ca 0x12012c0090016 0x1240058025005a 0x11b44c940058012) (w 0x1fc449e835509e2 0x25a41ea800f034e 0x1fa40a0805d08d6 0x5c09889cd000a))) (q (q (w 0x27743f8400b8012 0x10843ba841f0236 0xf541bb8b34801f 0xd84068846b016e) (w 0xdc46b830d021a 0x325443d800f0fc2 0x50400d800b0fba 0x1fa43c987e501ca)) (q (w 0x178c08b870d000a 0x51434c868d0cf2 0x5c001801d0012 0x14a005c0050fd6) (w 0x12400b800b0022 0x1402b80050012 0x217a002c0170012 0x5740c3884b05b6)))))) (q (q (q (q (q (w 0x6e411083291a12 0x47c31381210bbe 0x61c21587828013 0x8841948d0901f2) (w 0x189c09085df0372 0x4240028009023e 0x1040c381348013 0x3422005c003003a)) (q (w 0x8841948ae312ea 0x177c31385e50012 0x6e40028121023e 0xa442f40098212) (w 0x31c42a400f9096 0x7ec12c827101e2 0x3c488818703fe 0x99a008c10b03ae))) (q (q (w 0x2c3c320801787be 0x2040778151017a 0x1ec442182e110da 0x1c3408481b90022) (w 0x189c09085df022e 0x41c072811f0bca 0x178c5a4808308ea 0x3c2008c01b028a)) (q (w 0x2ce4012c1ff03f6 0x1e04488818704b2 0x20c008842b0f06 0x11d45a484490216) (w 0x17c00e810901ca 0x5142f1801b0012 0x47c31381210bbe 0x2162008c00508f2)))) (q (q (q (w 0x9f401a802d801e 0x23fc12b40378372 0xe6488818703ee 0xba40b0827f005a) (w 0x177c01b812b057e 0x50408f86270242 0x28415b8312805b 0x19fc33786690056)) (q (w 0x4103825d0072 0x1f40b0821f04fe 0xa7c15f82e90106 0x394016801310f6) (w 0x177c31380110282 0x48408f85e30d1a 0x101c02f801d028a 0x24084800508f2))) (q (q (w 0x20bc01440018036 0x43c0818bb50f42 0x120423f848c8023 0x4844f5800f004a) (w 0x3e0dc824102c2 0x210c436816d1069 0x384128807d001e 0x5ec15f813b003a)) (q (w 0x5142f1801108ea 0x34240418024801f 0x24440c3827d105e 0x2254087810b0206) (w 0x189c09085df0372 0x6640784011823e 0x464187822b0902 0x1bdc1ba81cf051a))))) (q (q (q (q (w 0x76c11982410ca6 0x944127807d0102 0x3840b08215042e 0xafc174813b01b6) (w 0x3c2d0801102f6 0x51437e85e30d32 0x6e40028479022e 0x400d80090212)) (q (w 0x2fcc279828c801f 0x20fc42c817d028e 0x20401c86af0ca6 0x177c31389cd0b42) (w 0x58410b821f04fe 0x47c098802d053e 0x39415f82e90242 0x504001801d00d6))) (q (q (w 0x6c0048001001e 0xe1a000c109000a 0x262a285410742 0x202a007c0d50381) (w 0x217a008c073180e 0x1d9a009c83102da 0xaa433883171682 0x35440a814f03c6)) (q (w 0x51433c812f01c2 0xa6085811f0c4e 0xb60e98c6904b1 0xb420384cf0051) (w 0x88400080e71546 0x1400d81210bbe 0xde01087588053 0x2a8c01680d50052)))) (q (q (q (w 0x4842ef801b0002 0xa6110800501ce 0x43c4ba881b04b1 0x1409085df0036) (w 0x274026403b8442 0x20540c787c708a6 0x42c18267001e 0x96c06a80cf000a)) (q (w 0xf8418a8aac8083 0x8a024c86b1072 0x8e402080491a0a 0x81c552863d0cde) (w 0x6bc0d881ed04aa 0x1cc03e801d02be 0x93414980db01c2 0x840bd813b08ea))) (q (q (w 0x133c11080290076 0x178c08b801b0002 0x1bbc2ef81450d32 0x9445d40238242) (w 0x2034409802984ea 0x20c603802d101e 0x6f406981d300e6 0x4842ef80f50216)) (q (w 0xbfa020c11f0c4e 0x33c00e8049865a 0x178c020817b08ea 0x43c40d404b828a) (w 0x964041802880a7 0x25d4417805301a6 0x43c08588950206 0x47c31381210bbe)))))))) (q (q (q (q (q (q (q (w 0x58c0ba4029800a 0x1340c389be80a7 0x14c01b8b3100ab 0x354039807d003a) (w 0x11d406780db01c2 0x12c014817b0276 0x6c00084cf0046 0x4844f581450bc6)) (q (w 0x640544023800a 0x2bc409a801d0442 0x1409085df0036 0x10401440198046) (w 0x6416f8029800a 0x6600d80010046 0xf3452982911421 0x2a011c2bd026e))) (q (q (w 0x792005c01b0692 0x6fc13e4037800a 0x4ac01b8041830e 0x177c00d801d01ca) (w 0x6401bc0030242 0x66c25182668097 0x2040298641091a 0x96412b80df042e)) (q (w 0x6cc407879918d2 0x21ec09089eb0bbe 0x1f404181450bc6 0x1cc60380e5053e) (w 0x2c00d804b053e 0x1400084cf0296 0x64001801d01ca 0x39409580408097)))) (q (q (q (w 0x269202bc003003a 0x1f464c8053137e 0x15c14f80730106 0x6c0548af1043e) (w 0x4842ef89eb0016 0x4267804b107e 0xc00e80e5000a 0x2c00c404b8032)) (q (w 0x12c087888a80b7 0x73c02240658032 0x66c24080a501e2 0x58410b8053068a) (w 0x61c12c825701be 0x116041807d03ca 0x16c032829f0036 0x47c2ef89eb0c4e))) (q (q (w 0x1400084cf0242 0x64001801d01ca 0x6c40cd80f080cb 0x87c12b824100a6) (w 0x2bc4041807d004a 0x177c4f5801b0152 0x4a4090805b053e 0x19441e883f1086)) (q (w 0x1400084cf0096 0x64001801d01ca 0x1cec0c488368003 0x3d407281bd003a) (w 0xb6c215885e8033 0x25d40c3884b12be 0x8840878d0902ba 0x4842ef81b90652))))) (q (q (q (q (w 0x96002811f0c4e 0x66467801901a5 0x4bc0de827d1061 0x2bd44cd404b81ea) (w 0x34c374842b00e6 0x43c00c804b000e 0x140a285e30372 0x5ea00cc01b004a)) (q (w 0x178c00c87d7087a 0x5a00cc01b028a 0x7407781510c7a 0x85c12b82b1032e) (w 0x31a43cc891100be 0x177c4078837005a 0x1c6408f86270242 0x34c04181450bc6))) (q (q (w 0x6e4012810f0096 0x13bc1834017800a 0x43c02580170a66 0x84401280050372) (w 0x540b6828c802f 0x123c161804c802b 0x66400a88311012 0x193c0e7820302e2)) (q (w 0xaac120805f0c52 0x33c00e807300fa 0x4ec0b0821704a2 0x84174817b08ea) (w 0x640498017057e 0x4842f189eb004a 0x1423c851b028a 0x4084801b0372)))) (q (q (q (w 0xe1c1cf80ee802b 0x65c0b9823b0546 0x9f41248aa50362 0x2423f8471030e) (w 0xaa410d86b10d06 0x884070812f029e 0x177c083810b021e 0x47c31381210dde)) (q (w 0x96455189748013 0x2200bc01b005a 0x4842ef801701ca 0x39c00d84cf021e) (w 0x2a8c40a40098442 0x39400e8021001e 0x6c07380310012 0x5ec0028001002a))) (q (q (w 0x2600280150012 0x66c0b9825f0965 0x4842ef89eb04a6 0x14c13a81b10d7e) (w 0x20bc02582ab0436 0x6f44ba87a11062 0x36c07a810f0216 0x1543ac400f81c2)) (q (w 0x4844f580210026 0x5142f1813b00e6 0x205408e8378802f 0x33c298801705fe) (w 0x84072801d01aa 0x178c09d807d00a6 0x38400d8005028a 0xf4200bc4cf01b6)))))) (q (q (q (q (q (w 0x61c24882c3065a 0x4e09089eb0026 0x12400981130eb1 0x1cc03e8053002e) (w 0x133c0a285e30276 0x35407080db019e 0x1401080e5003a 0x146c002800f0036)) (q (w 0x233a007c01b099e 0x301c0b484df16ae 0x4e039805f01ba 0x25d439d8cf70919) (w 0x14c0098017912a 0x34c4f5808300ee 0x3d426780050242 0x74c60380888027))) (q (q (w 0x14c00b80d300e6 0x34c4f5808300ee 0x4c26780050242 0x6c087810b020e) (w 0x400a8009001e 0x4004800f02f6 0x9400d4009802a 0x13bc0a9400f8212)) (q (w 0x2a940cb84e50bd2 0x9240d782730362 0xaac116870d0bbe 0x212408b81211932) (w 0xc455180a915e2 0x20f408581290036 0x14073883f0f4a 0x4004800f0442)))) (q (q (q (w 0x145a007c00905be 0x7dc21485330766 0x2444215873d04b6 0x189c03b8af1191a) (w 0x34c00d801d0bbe 0x42402f8121023e 0x1441f800108f2 0x4a40de80f90efe)) (q (w 0x4e00480f5001e 0x6c0e9801101a5 0x3d409481bd0026 0x2416f800f0012) (w 0x5e2005c00b0013 0x18a4358820302fa 0x10ac15882a910be 0x257c44a8181030a))) (q (q (w 0x15c01a81f1131e 0x6e400e80e50256 0x47c31381210bbe 0x140018131139a) (w 0xac5b3880e801f 0x1cc041807d0072 0xa7c43d821f04fe 0x189c00782bf05d2)) (q (w 0x48408f85e30bbe 0x146c084801b028a 0x39400281410002 0x240a68003003a) (w 0xdc00440018016 0x27ac3138044801f 0x48408f829f0bbe 0x46001801d01ca))))) (q (q (q (q (w 0x4267801b001e 0x600480050016 0x15c01c827f0495 0x6c2ef86270372) (w 0x5040848121023e 0x20fc001801d01ca 0x2a411080108017 0x2c267800f0036)) (q (w 0xc00e80e50002 0x308c000c0050012 0x2e19c80468013 0x20c111821903dd) (w 0x4842ef80d304b2 0x764253800b1846 0x1fa43c987e50632 0x1f9c0c3812113d6))) (q (q (w 0x8c4057400b800a 0x96412b808300fa 0x3e004817b01a6 0x1f9c00d81870016) (w 0x1fac00281210bbe 0x43f180cd0002 0x1f9c0c3800e8017 0x1400081210bbe)) (q (w 0x2df4399400f8036 0x1418c80770942 0x3c00480d30036 0x2c000812113d6) (w 0x2e00087e3019a 0x43f180cd001d 0xde40308022801f 0x99400e87ef039a)))) (q (q (q (w 0x95c12287550d42 0x1f8c3f3801b030e 0x177c3f5800f0016 0x34c039812113d6) (w 0x2e00280010012 0x34c0058c950035 0x1f8c06680010012 0x13b41ad400b8002)) (q (w 0x1dc3998b7d0942 0x1cc00d8187192a 0x4844f5800901a6 0x2c00080050fce) (w 0x600087e3019a 0x28c3aa40098826 0x340423087ef1a16 0x34c0398c07018a))) (q (q (w 0x178c3f380011846 0x62a005c005028a 0x2c007c7dd1846 0x1184470400b8fd6) (w 0x240bd40118002 0x39c551803b0027 0x28a00ac00b000a 0x2254663875d01ae)) (q (w 0x5e0bd827b0206 0x54005802902f5 0x200ac0090036 0xec0bd401981b2) (w 0x2c00a80090032 0x162c058801c8043 0x238444a88370f42 0x140bd827b0502))))))) (q (q (q (q (q (q (w 0x2400c80210002 0x25a005c00b002a 0x203c40b8201004e 0x38c04740159026) (w 0x2b0c603841d075a 0x86000813d009e 0x5ea00cc0090031 0x4230802391c2)) (q (w 0x3045da40259846 0x56468086750fde 0xe0c3f0800111c2 0x1d54012801d06fe) (w 0x843f08c230016 0x444fd806e804b 0x401086571036 0x564021801c804f))) (q (q (w 0x238403180111072 0x5ea008c001021e 0x840128011004e 0x140738b210016) (w 0xfc32d40118016 0x22540ac811103ee 0x96000800511c2 0xf44f0809f0581)) (q (w 0x9e067865713f6 0x9c010802502f5 0x40058011023a 0x8a007c00f0017) (w 0x840008413033a 0x84028800f0016 0x38c399400b8016 0x1f7414c800d07aa)))) (q (q (q (w 0x39400087e70fd6 0xc0a28679003a 0x1a141d6400d800a 0x61c055400f88d6) (w 0x18ec00d853b19da 0x50400087e7023e 0x140058003003a 0x4fc02b88308023)) (q (w 0xc141df83bd0d26 0x504235877107aa 0x6c001801d01ca 0x178c34686990c76) (w 0xc0078145023e 0x400580110282 0x10844af400f800a 0x541ea829910f6))) (q (q (w 0x39400080e31a0e 0x1bf40a285e3003a 0x460028003022e 0x3e402b84210f05) (w 0x400888cf053e 0x18ec006801d01ca 0x360028003023e 0x46007800b0036)) (q (w 0x445cb842114d5 0x4600581410002 0x541ea8299003d 0x5142f180e502ae) (w 0xca00ac1170dfa 0x178c008801d01ca 0x2c001800f028a 0x5667f8014803f))))) (q (q (q (q (w 0x225441b80590f69 0x7c00a88cf053e 0x7407281410002 0x51434686790022) (w 0x140058003001e 0x15c3f0401f8036 0x18ec44a883700b2 0x51408f829f0d1a)) (q (w 0x7c5cb801b119e 0x504000800f0022 0xc00e80e5000a 0x1084000400b8016) (w 0x34c039865a801f 0x1a008c0090002 0x3c008815b0012 0x1d52003c01b0002))) (q (q (w 0x30d44af8041035a 0x107c210813f00e6 0x40459a82c306b6 0x1a1407283d51402) (w 0x504001801d08d6 0x51434685e3000e 0x408f85e50c76 0x1e00d80050016)) (q (w 0x1c00680118032 0x2e5c53540078036 0x1c00780110282 0x28c3f740078002) (w 0x363f387eb0eaa 0x3e6808461005d 0x4600580070002 0x44009c8e10025)))) (q (q (q (w 0x50c3ae4019800e 0xd5c182840f0136 0x11ac1ea81010586 0x238414f80730282) (w 0x1a6400e80e5000e 0x640008003028a 0x5c00640118022 0x55c00e865707aa)) (q (w 0x564003858b19fe 0x20da006c0050002 0x2409c8281025a 0x178c0088007001a) (w 0x5400d4009828a 0x140ac8011000e 0x40048003003a 0x233c0208894801b))) (q (q (w 0x47c31d801b06e6 0x74072800d00ba 0x1400380090006 0x1c00980098022) (w 0x44019801a801b 0x7407281450bc6 0x3400180070012 0x360ac8b968013)) (q (w 0xb44069828108d1 0x225402c88368023 0x4e001801d0256 0xdca00ac8cf0035) (w 0x1a340088d0f0026 0x104c006800f028a 0x1c000800b000a 0xd4c3b8400d8012)))))) (q (q (w 0x21c235819f0cb6 0x3447081c2801f 0x52008c001000e 0x74072829f172e) (w 0x1400780110006 0x238400480010016 0x42000c007001a 0x10282)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h27 h55 h59 h61 h76 h95 h96 h97 h104 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2209567 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4097,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1192,(R Z2271 u76 76),Z3460⟩,⟨Z316,Z1506,(R u34 (R u18 Z2557 18) 34),Z3704⟩,⟨Z626,(R u98 Z1841 98),Z2779,Z3860⟩,⟨(R u27 Z922 27),Z2077,(R Z3017 u114 114),Z3953⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4118,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z1248 27),(R u110 Z2359 110),Z3539⟩,⟨(R Z402 u104 104),(R u96 (R u95 Z1637 95) 96),Z2647,Z3759⟩,⟨(R Z695 u46 46),Z1888,Z2874,Z3884⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),Z3177,Z3997⟩⟩,⟨⟨⟨Z194,Z4136,Z194,Z194⟩,(R u82 Z1319 82),(R u110 Z2379 110),Z3586⟩,⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2690,Z3795⟩,⟨Z777,(R u110 (R u98 Z1949 98) 110),(R (R Z2934 u59 59) u61 61),Z3912⟩,⟨Z1046,(R Z2196 u59 59),(R u63 Z3266 63),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨Z249,Z4158,Z249,Z249⟩,(R u27 Z1402 27),(R Z2457 u46 46),Z3637⟩,⟨(R u27 (R u15 Z529 15) 27),Z1791,Z2736,Z3828⟩,⟨(R u18 (R u1 Z838 1) 18),Z2014,Z2977,(R Z3932 u76 76)⟩,⟨(R u82 Z1119 82),Z2232,Z3335,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1224,Z2294,Z3465⟩,⟨(R u15 Z320 15),Z1510,Z2598,Z3719⟩,⟨(R u15 Z631 15),Z1855,Z2787,Z3866⟩,⟨(R u27 Z937 27),Z2088,(R Z3093 u59 59),Z3958⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1282 u91 91) u93 93),(R u110 Z2364 110),Z3545⟩,⟨Z406,(R u96 Z1646 96),Z2655,Z3764⟩,⟨(R u15 Z725 15),Z1898,(R Z2883 u55 55),(R Z3895 u76 76)⟩,⟨(R u82 Z1010 82),(R u110 (R u98 Z2148 98) 110),(R Z3199 u61 61),Z4003⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4140,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1332 82),(R u63 Z2388 63),Z3594⟩,⟨Z471,Z1763,(R Z2696 u114 114),Z3803⟩,⟨(R u15 Z782 15),Z1971,Z2947,Z3916⟩,⟨(R u18 Z1081 18),(R (R Z2217 u111 111) u123 123),(R u63 Z3272 63),(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z275,Z4162,Z275,Z275⟩,(R u96 Z1433 96),(R u110 Z2474 110),Z3644⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R Z1796 u97 97),(R (R Z2750 u119 119) u125 125),Z3832⟩,⟨(R u82 (R u65 Z864 65) 82),Z2019,Z2991,(R Z3937 u76 76)⟩,⟨Z1132,Z2239,Z3343,(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4109,Z88,Z88⟩,(R u96 Z1228 96),(R Z2302 u61 61),Z3493⟩,⟨(R (R Z352 u79 79) u87 87),(R u96 Z1539 96),(R (R Z2620 u55 55) u59 59),Z3733⟩,⟨Z638,Z1868,Z2795,Z3875⟩,⟨(R u18 Z971 18),Z2096,Z3112,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1290 18),(R u110 Z2369 110),Z3572⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1666 1) 34),Z2671,Z3774⟩,⟨(R u15 Z739 15),Z1905,(R (R Z2907 u119 119) u128 128),(R Z3900 u87 87)⟩,⟨Z1025,(R u110 (R u98 Z2160 98) 110),(R u110 Z3220 110),Z4009⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4147,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u27 Z1355 27),(R u63 Z2396 63),Z3602⟩,⟨(R u27 Z515 27),Z1768,Z2706,Z3809⟩,⟨Z790,(R Z1984 u55 55),(R Z2963 u125 125),(R Z3921 u76 76)⟩,⟨(R u18 Z1089 18),(R (R Z2221 u111 111) u123 123),Z3319,(R Z4029 u87 87)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4166,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1453,Z2511,Z3670⟩,⟨Z588,(R u34 Z1802 34),Z2755,Z3841⟩,⟨(R u18 Z893 18),Z2028,Z2997,Z3942⟩,⟨(R (R Z1153 u31 31) u55 55),Z2243,Z3380,(R Z4064 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4113,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u27 Z1239 27),(R (R Z2328 u111 111) u125 125),Z3505⟩,⟨Z378,(R Z1551 u93 93),(R (R Z2642 u119 119) u123 123),Z3739⟩,⟨Z671,Z1880,(R Z2805 u114 114),Z3880⟩,⟨(R u18 Z983 18),(R Z2112 u97 97),(R (R Z3119 u123 123) u128 128),Z3993⟩⟩,⟨⟨⟨Z174,Z4131,Z174,Z174⟩,(R u18 Z1299 18),(R u110 Z2375 110),Z3578⟩,⟨(R u65 Z443 65),(R u34 (R Z1729 u2 2) 34),Z2680,Z3789⟩,⟨(R (R u15 Z747 15) u31 31),(R u110 (R u98 Z1936 98) 110),Z2912,Z3907⟩,⟨Z1038,Z2185,(R (R Z3225 u125 125) u128 128),Z4013⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3620⟩,⟨(R u27 Z522 27),Z1778,(R (R Z2722 u55 55) u61 61),Z3817⟩,⟨(R u96 Z819 96),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2968,(R Z3928 u76 76)⟩,⟨(R u82 Z1108 82),Z2227,Z3327,(R Z4033 u87 87)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1470 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3686⟩,⟨(R u15 Z621 15),(R u98 Z1828 98),Z2767,Z3849⟩,⟨(R u82 Z907 82),Z2067,Z3004,Z3949⟩,⟨Z1185,Z2255,Z3451,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1208 u32 32),(R Z2273 u76 76),Z3462⟩,⟨(R u15 Z317 15),Z1507,(R u34 (R u18 Z2560 18) 34),Z3706⟩,⟨Z627,(R Z1850 u104 104),Z2781,Z3861⟩,⟨(R u27 Z926 27),Z2080,Z3071,Z3955⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4119,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1251 27),(R u110 Z2361 110),Z3540⟩,⟨(R Z403 u104 104),(R u96 (R u95 Z1638 95) 96),Z2652,Z3761⟩,⟨(R u110 Z715 110),Z1892,Z2877,Z3885⟩,⟨(R u82 Z1007 82),(R u34 Z2131 34),Z3190,Z3998⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4137,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1323 82),(R u110 Z2380 110),Z3589⟩,⟨(R u65 Z452 65),Z1746,Z2691,Z3799⟩,⟨(R u15 Z778 15),Z1958,(R (R Z2935 u59 59) u61 61),Z3913⟩,⟨(R (R Z1070 u87 87) u93 93),Z2198,(R u63 Z3267 63),(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z261,Z4159,Z261,Z261⟩,(R u27 Z1403 27),(R Z2458 u46 46),Z3639⟩,⟨(R u15 Z530 15),Z1792,(R (R Z2747 u119 119) u125 125),Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),Z2015,Z2978,(R Z3934 u76 76)⟩,⟨(R u82 Z1120 82),Z2233,Z3337,(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4105,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1225 96),(R (R Z2297 u46 46) u61 61),Z3467⟩,⟨Z330,(R Z1522 u32 32),(R (R Z2615 u55 55) u59 59),Z3721⟩,⟨(R u15 Z632 15),Z1862,Z2788,Z3868⟩,⟨Z940,Z2089,(R Z3094 u59 59),Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1283 u91 91) u93 93),(R u110 Z2365 110),Z3546⟩,⟨(R u1 Z417 1),(R u96 Z1649 96),Z2656,Z3765⟩,⟨(R u15 Z726 15),(R Z1900 u97 97),(R Z2884 u55 55),Z3896⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),(R (R Z3200 u46 46) u61 61),Z4006⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4141,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1337,(R u63 Z2390 63),Z3595⟩,⟨Z472,Z1764,(R Z2697 u114 114),Z3805⟩,⟨(R u15 Z784 15),(R Z1979 u55 55),(R (R Z2959 u123 123) u125 125),Z3917⟩,⟨(R u18 Z1082 18),(R Z2218 u111 111),(R Z3290 u32 32),(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z277,Z4163,Z277,Z277⟩,(R u96 Z1438 96),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3651⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1799,(R Z2751 u125 125),Z3833⟩,⟨(R u82 (R u65 Z866 65) 82),Z2020,Z2992,(R Z3938 u76 76)⟩,⟨Z1135,Z2240,Z3363,(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4110,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1231 u87 87),(R u110 Z2307 110),Z3495⟩,⟨Z353,(R u96 Z1540 96),Z2623,Z3735⟩,⟨Z651,Z1874,Z2799,Z3876⟩,⟨(R u18 Z972 18),Z2102,Z3113,(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1293 18),(R u110 Z2370 110),Z3574⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1668 1) 34),Z2673,Z3784⟩,⟨(R u15 Z742 15),(R u34 Z1906 34),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3902 u93 93)⟩,⟨Z1027,(R u110 (R u98 Z2161 98) 110),Z3221,Z4010⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4149,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R u27 Z1363 27) u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),Z3603⟩,⟨(R u15 Z517 15),Z1769,Z2710,Z3810⟩,⟨Z795,Z1997,(R (R Z2964 u123 123) u125 125),(R (R Z3922 u76 76) u87 87)⟩,⟨(R u18 Z1094 18),(R (R Z2222 u111 111) u123 123),Z3321,(R Z4030 u87 87)⟩⟩,⟨⟨⟨Z300,Z4167,Z300,Z300⟩,Z1455,Z2512,Z3680⟩,⟨Z590,(R u34 Z1810 34),Z2757,Z3845⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,Z2998,(R Z3943 u87 87)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2250,Z3395,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4114,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1242,(R u110 Z2356 110),Z3525⟩,⟨Z384,(R u96 (R u95 Z1633 95) 96),(R Z2643 u119 119),Z3741⟩,⟨Z674,Z1881,Z2859,Z3881⟩,⟨(R u18 Z985 18),(R Z2115 u97 97),(R (R Z3120 u123 123) u128 128),Z3994⟩⟩,⟨⟨⟨Z186,Z4132,Z186,Z186⟩,(R u18 Z1303 18),(R u110 Z2376 110),Z3579⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),Z2681,Z3791⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1937 98),Z2920,Z3908⟩,⟨Z1039,(R Z2191 u59 59),(R u63 Z3235 63),Z4014⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1394,Z2435,Z3632⟩,⟨(R u27 (R u15 Z524 15) 27),Z1780,(R (R Z2724 u55 55) u61 61),Z3823⟩,⟨(R u96 Z823 96),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2969,(R Z3929 u76 76)⟩,⟨(R u82 Z1109 82),Z2228,Z3328,(R Z4051 u93 93)⟩⟩,⟨⟨Z310,(R (R Z1471 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3688⟩,⟨(R u15 Z622 15),(R u98 Z1829 98),Z2768,Z3854⟩,⟨(R u82 Z910 82),Z2070,Z3007,Z3950⟩,⟨Z1186,Z2257,Z3452,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1222 96),(R Z2275 u76 76),Z3463⟩,⟨(R u15 Z318 15),Z1508,(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨Z628,Z1852,Z2782,Z3863⟩,⟨(R u27 Z934 27),Z2083,Z3085,Z3956⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1260,(R u110 Z2362 110),Z3542⟩,⟨(R Z404 u104 104),(R u96 (R u95 Z1640 95) 96),Z2653,Z3762⟩,⟨(R u110 Z717 110),Z1893,(R Z2880 u55 55),Z3886⟩,⟨(R u82 Z1008 82),(R u34 Z2132 34),Z3195,Z3999⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4138,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1325 82),(R u110 Z2381 110),Z3591⟩,⟨Z455,Z1751,Z2692,Z3800⟩,⟨(R u15 Z779 15),Z1959,(R (R Z2938 u59 59) u61 61),Z3914⟩,⟨Z1076,Z2200,(R u63 Z3269 63),(R Z4022 u87 87)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4160,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u27 Z1404 27),(R Z2459 u46 46),Z3641⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125),Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),Z2016,Z2989,(R Z3935 u76 76)⟩,⟨(R u82 Z1121 82),Z2235,Z3339,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1226 96),(R (R Z2299 u46 46) u61 61),Z3488⟩,⟨Z333,(R Z1526 u32 32),(R (R Z2616 u55 55) u59 59),Z3722⟩,⟨(R u15 Z633 15),Z1866,Z2793,Z3873⟩,⟨(R (R Z964 u87 87) u91 91),Z2091,(R Z3096 u59 59),Z3960⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1287 u91 91) u93 93),(R u110 Z2367 110),Z3547⟩,⟨(R u1 Z421 1),(R (R u96 Z1658 96) u128 128),Z2664,Z3769⟩,⟨(R u15 Z729 15),(R Z1901 u97 97),Z2898,Z3898⟩,⟨(R u82 Z1012 82),(R u110 (R u98 Z2154 98) 110),(R (R Z3201 u46 46) u61 61),Z4007⟩⟩,⟨⟨⟨Z218,Z4143,Z218,Z218⟩,(R u27 Z1343 27),(R u63 (R u15 Z2392 15) 63),Z3596⟩,⟨(R (R Z509 u66 66) u76 76),Z1765,(R Z2699 u114 114),Z3806⟩,⟨(R u15 Z786 15),(R Z1982 u55 55),(R (R Z2960 u123 123) u125 125),(R Z3918 u76 76)⟩,⟨(R u18 Z1083 18),(R (R Z2219 u111 111) u123 123),Z3317,(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z287,Z4164,Z287,Z287⟩,(R (R Z1444 u76 76) u91 91),Z2488,Z3661⟩,⟨Z571,(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3835⟩,⟨(R u18 Z890 18),Z2021,Z2994,(R Z3939 u76 76)⟩,⟨Z1141,Z2241,Z3366,(R Z4062 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4111,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1235,(R u110 Z2311 110),Z3496⟩,⟨Z372,(R u96 Z1541 96),Z2630,Z3737⟩,⟨Z653,Z1875,(R Z2802 u114 114),Z3877⟩,⟨(R u18 Z974 18),Z2103,Z3117,(R Z3986 u93 93)⟩⟩,⟨⟨⟨Z146,Z4129,Z146,Z146⟩,(R u18 Z1296 18),(R u110 Z2371 110),Z3575⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1669 1) 34),Z2678,Z3786⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1911 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3904⟩,⟨Z1032,Z2170,(R u110 Z3222 110),Z4011⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4151,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R u27 Z1364 27) u31 31) u59 59),(R u63 Z2399 63),Z3604⟩,⟨(R u27 (R u15 Z518 15) 27),Z1770,Z2719,Z3813⟩,⟨(R u96 Z817 96),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2965,(R (R Z3924 u76 76) u93 93)⟩,⟨(R u82 Z1103 82),Z2223,Z3323,(R Z4031 u87 87)⟩⟩,⟨⟨Z303,Z1464,Z2513,Z3683⟩,⟨Z618,(R u34 Z1811 34),Z2761,Z3847⟩,⟨(R u82 Z901 82),Z2064,Z3001,(R Z3945 u93 93)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2252,Z3399,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4115,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1245,(R u110 Z2357 110),Z3536⟩,⟨Z387,(R u96 (R u95 Z1634 95) 96),(R (R Z2645 u119 119) u123 123),Z3756⟩,⟨Z679,Z1882,Z2871,Z3882⟩,⟨(R u82 Z997 82),Z2117,(R (R Z3122 u123 123) u128 128),Z3995⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4133,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u18 Z1306 18),(R u110 Z2377 110),Z3581⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),Z2682,Z3792⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1938 98),Z2922,Z3909⟩,⟨Z1043,(R Z2193 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4015⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u27 Z1397 27),Z2453,Z3633⟩,⟨(R u15 Z525 15),Z1789,(R (R Z2726 u55 55) u61 61),Z3826⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),Z2971,(R Z3930 u76 76)⟩,⟨(R u82 Z1113 82),Z2229,Z3331,(R Z4053 u93 93)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1473 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3697⟩,⟨Z624,(R u98 Z1839 98),Z2776,Z3858⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2074,(R Z3015 u114 114),Z3951⟩,⟨Z1188,Z2261,Z3456,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1223 96),Z2276,Z3464⟩,⟨Z319,Z1509,Z2594,Z3718⟩,⟨(R u15 Z630 15),Z1854,Z2783,Z3864⟩,⟨(R u27 Z935 27),Z2086,(R Z3092 u59 59),Z3957⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4121,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1271,(R u110 Z2363 110),Z3543⟩,⟨(R Z405 u104 104),(R u96 Z1643 96),Z2654,Z3763⟩,⟨Z718,Z1894,(R Z2881 u55 55),Z3889⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),(R (R Z3198 u46 46) u61 61),Z4000⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4139,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1329 82),(R u63 Z2385 63),Z3593⟩,⟨Z460,Z1752,Z2693,Z3801⟩,⟨(R u15 Z781 15),Z1962,Z2946,Z3915⟩,⟨(R u18 Z1077 18),Z2211,(R u63 Z3270 63),(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4161,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1420 u32 32),Z2460,Z3642⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R Z1795 u97 97),(R Z2749 u119 119),Z3831⟩,⟨(R u82 (R u65 Z862 65) 82),Z2017,Z2990,(R Z3936 u76 76)⟩,⟨Z1130,Z2236,Z3341,(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4108,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1227,(R (R Z2300 u46 46) u61 61),Z3491⟩,⟨(R (R Z347 u79 79) u87 87),(R u96 Z1538 96),(R (R Z2619 u55 55) u59 59),Z3724⟩,⟨(R u15 Z634 15),Z1867,Z2794,Z3874⟩,⟨Z970,Z2093,Z3111,(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4125,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,(R u110 Z2368 110),Z3560⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1663 1) 34),Z2665,Z3773⟩,⟨(R u15 Z735 15),(R Z1903 u97 97),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3899⟩,⟨Z1023,(R u98 Z2157 98),(R (R Z3202 u46 46) u61 61),Z4008⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4145,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u27 Z1344 27),(R u63 Z2394 63),Z3598⟩,⟨Z512,Z1766,Z2700,Z3808⟩,⟨Z788,(R Z1983 u55 55),(R (R Z2961 u123 123) u125 125),(R Z3920 u76 76)⟩,⟨(R u18 Z1087 18),(R Z2220 u123 123),Z3318,(R Z4028 u87 87)⟩⟩,⟨⟨⟨Z288,Z4165,Z288,Z288⟩,Z1452,Z2499,Z3665⟩,⟨Z585,(R u34 Z1801 34),Z2753,Z3837⟩,⟨(R u18 Z891 18),Z2025,Z2995,Z3941⟩,⟨(R (R Z1151 u31 31) u55 55),Z2242,Z3375,(R Z4063 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4112,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u27 Z1236 27),Z2320,Z3500⟩,⟨Z377,(R u96 Z1542 96),(R (R Z2641 u119 119) u123 123),Z3738⟩,⟨(R (R Z665 u79 79) u93 93),Z1877,(R Z2804 u114 114),Z3879⟩,⟨(R u18 Z981 18),Z2106,(R (R Z3118 u123 123) u128 128),Z3991⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,(R u18 Z1297 18),(R u110 Z2374 110),Z3577⟩,⟨(R u65 Z441 65),(R u34 Z1719 34),Z2679,Z3787⟩,⟨(R u15 Z746 15),(R u34 Z1917 34),(R (R Z2911 u104 104) u128 128),Z3906⟩,⟨Z1037,Z2172,(R u110 Z3223 110),Z4012⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R u27 Z1366 27) u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3613⟩,⟨(R u15 Z519 15),Z1777,(R (R Z2721 u55 55) u61 61),Z3816⟩,⟨Z818,(R (R Z2006 u104 104) u111 111),Z2966,(R Z3926 u76 76)⟩,⟨(R u82 Z1107 82),Z2224,Z3325,(R Z4032 u87 87)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1469 u31 31) u61 61),Z2525,Z3684⟩,⟨(R u15 Z619 15),(R u98 Z1827 98),Z2762,Z3848⟩,⟨(R u82 Z906 82),Z2065,Z3003,Z3947⟩,⟨Z1182,Z2254,Z3434,Z4083⟩⟩⟩,⟨⟨⟨⟨Z113,Z4116,Z113,Z113⟩,(R u27 Z1247 27),(R u110 Z2358 110),Z3538⟩,⟨(R Z401 u104 104),(R u96 (R u95 Z1635 95) 96),(R (R Z2646 u119 119) u123 123),Z3758⟩,⟨(R Z694 u46 46),Z1886,Z2872,Z3883⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),(R Z3123 u128 128),Z3996⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4135,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1316 82),(R u110 Z2378 110),Z3585⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),Z2683,Z3793⟩,⟨(R (R u15 Z750 15) u31 31),(R u110 (R u98 Z1948 98) 110),(R (R Z2933 u59 59) u61 61),Z3910⟩,⟨Z1044,(R Z2195 u59 59),(R u63 Z3265 63),Z4016⟩⟩,⟨⟨⟨Z244,Z4157,Z244,Z244⟩,(R u27 Z1398 27),(R Z2456 u46 46),Z3635⟩,⟨(R u27 Z528 27),Z1790,Z2732,Z3827⟩,⟨(R u18 (R u1 Z836 1) 18),Z2013,Z2972,(R Z3931 u76 76)⟩,⟨(R u82 Z1115 82),Z2230,Z3333,(R Z4054 u93 93)⟩⟩,⟨⟨(R u15 Z315 15),Z1500,(R u34 (R u18 Z2551 18) 34),Z3703⟩,⟨Z625,(R u98 Z1840 98),Z2778,Z3859⟩,⟨Z917,Z2076,(R Z3016 u114 114),Z3952⟩,⟨Z1189,Z2266,Z3458,Z4095⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
