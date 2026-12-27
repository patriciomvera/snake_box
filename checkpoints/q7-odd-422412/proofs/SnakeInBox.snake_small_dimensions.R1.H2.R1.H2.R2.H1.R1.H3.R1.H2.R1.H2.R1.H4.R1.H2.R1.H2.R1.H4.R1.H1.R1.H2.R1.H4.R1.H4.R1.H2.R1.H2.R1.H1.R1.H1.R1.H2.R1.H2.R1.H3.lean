import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2377796 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9664503824) (lf 286739) (lf 286739)) (lf 15637749927) (lf 1053955576194228362) (lf 139104127393965)) (node (node (lf 936845490254913672) (lf 14362632278) (lf 936845490254913672) (lf 936845490254913672)) (lf 8855301943827497287824) (lf 102157552558725185994768402) (lf 14020102025498824900700)) (node (node (lf 101715631349911) (lf 128656685744206) (lf 101715631349911) (lf 101715631349911)) (lf 12953526453) (lf 990912328639266970) (lf 3424567)) (node (lf 35736342749201) (lf 1876169) (lf 1612345848116297766) (lf 3162467))) (node (node (node (lf 13355786375) (lf 119856968712216) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 15906513101) (lf 132507057856689)) (node (node (lf 12013723795) (lf 1425475) (lf 12013723795) (lf 12013723795)) (lf 1089971177395601554) (lf 1089990970819895442) (lf 1056893)) (node (node (lf 6107160603) (lf 131956025983066) (lf 6107160603) (lf 6107160603)) (lf 1548349) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 106113677893777) (lf 118211393167559) (lf 13282160193960214593576) (lf 3506539))) (node (node (node (lf 5033385995) (lf 119857237147676) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 13960339654) (lf 1666395090623021106)) (node (node (lf 17044108140551) (lf 12214640694) (lf 17044108140551) (lf 17044108140551)) (lf 9002857885867424759956) (lf 1761367) (lf 3547567)) (node (node (lf 33537319477275) (lf 133056611369066) (lf 33537319477275) (lf 33537319477275)) (lf 139100905971869) (lf 778271) (lf 3440975)) (node (lf 1482915) (lf 7047028807) (lf 1630362445917274154) (lf 3277173))) (node (node (node (lf 2080514059) (lf 10604027934) (lf 2080514059) (lf 2080514059)) (lf 132503030849709) (lf 132505178595529) (lf 139104664576213)) (node (node (lf 118208171548823) (lf 133053792796736) (lf 118208171548823) (lf 118208171548823)) (lf 12282388631) (lf 696345) (lf 3178789)) (node (lf 1302559) (lf 11806208974138999439392) (lf 133606435250403) (lf 3178841)) (node (lf 127005875364007) (lf 58829979607051) (lf 68727060930637) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 6241755211) (lf 9298226494919463764140)) (node (node (lf 5570207763) (lf 15435874339) (lf 5570207763) (lf 5570207763)) (lf 7717953587) (lf 133605092925651) (lf 139104664527069)) (node (node (lf 828750302635278484) (lf 119861129461846) (lf 828750302635278484) (lf 828750302635278484)) (lf 12953526425) (lf 120410617757850) (lf 3211577)) (node (lf 35736342732817) (lf 125358554317000) (lf 128108608643239) (lf 3408231))) (node (node (node (lf 84122371432583) (lf 131951596797976) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 15906480269) (lf 132506990739632)) (node (node (lf 14161436819) (lf 1425509) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 7852433491) (lf 1056833)) (node (node (lf 87421711769747) (lf 15704342629) (lf 87421711769747) (lf 87421711769747)) (lf 8389140541) (lf 121510733389981) (lf 3260741)) (node (lf 864779649745617040) (lf 118210990497927) (lf 15638257865) (lf 3342701))) (node (node (node (lf 13624254603) (lf 131951865233436) (lf 13624254603) (lf 13624254603)) (lf 11879702695) (lf 62127843434573) (lf 134156727894226)) (node (node (lf 30238650327059) (lf 131953610063926) (lf 30238650327059) (lf 30238650327059)) (lf 31339772698647) (lf 47834326425623) (lf 3211543)) (node (node (lf 85837127663781805736280076) (lf 138554706460786) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1581239) (lf 6376054863) (lf 3211601)) (node (lf 1482925) (lf 14027399367) (lf 129207851638955) (lf 3449251))) (node (node (node (lf 5301854215) (lf 131951999451166) (lf 5301854215) (lf 5301854215)) (lf 132504104607919) (lf 132505178546321) (lf 16443416757)) (node (node (lf 118209782145171) (lf 14630469699) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558569) (lf 51133398278219) (lf 3309861)) (node (lf 2080595991) (lf 11806492703664302850080) (lf 827491) (lf 3391835)) (node (lf 8486285992611741450374) (lf 120410416455883) (lf 110016382146554406048989228) (lf 83572547584016)))) (node (node (node (node (lf 89070240874630) (lf 86871619387416) (lf 89070240874630) (lf 89070240874630)) (lf 7181017131) (lf 5436448781) (lf 62129722695729)) (node (node (lf 3422773267) (lf 16107044899) (lf 3422773267) (lf 3422773267)) (lf 7717937171) (lf 133604958691475) (lf 139104597410012)) (node (node (lf 1269787) (lf 128657222615126) (lf 1269787) (lf 1269787)) (lf 4094058523) (lf 8389369947) (lf 3506491)) (node (lf 4362346521) (lf 56629748359175) (lf 1044962122311188646) (lf 3539303))) (node (node (node (lf 900812294115631238) (lf 10469269532) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 5436465227) (lf 1990771)) (node (node (lf 10182981059645284720658) (lf 16107552880) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7852236853) (lf 7852499029) (lf 3227907)) (node (node (lf 120407060603019) (lf 16241279077) (lf 120407060603019) (lf 120407060603019)) (lf 68723839311925) (lf 1135028616763703500) (lf 3342663)) (node (lf 417827) (lf 127007486173319) (lf 15638012073) (lf 3457393))) (node (node (node (lf 909820593553113227) (lf 10940039198) (lf 909820593553113227) (lf 909820593553113227)) (lf 35737416605713) (lf 7583965261) (lf 2007157)) (node (node (lf 47830836371463) (lf 113262583201856) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501730326) (lf 118211594469526) (lf 3490077)) (node (lf 103914386137229) (lf 1499295) (lf 761889) (lf 3293523)) (node (lf 1368103) (lf 1044949476249747592) (lf 129758144315562) (lf 3391869))) (node (node (node (lf 114908697043081) (lf 1425571) (lf 114908697043081) (lf 114908697043081)) (lf 132503030833297) (lf 1728595) (lf 16376463544)) (node (node (lf 6715326495144419672198) (lf 16107044931) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11511056563710483300376) (lf 12765570287955625001034) (lf 3162411)) (node (lf 10671579287) (lf 581699) (lf 1876195) (lf 3244381)) (node (lf 3288670247) (lf 120410282221707) (lf 132507057873101) (lf 10939924496)))) (node (node (node (node (lf 581639) (lf 100065759117336) (lf 581639) (lf 581639)) (lf 129204227498123) (lf 14832738507) (lf 13577380161132188991536)) (node (node (lf 10403094675) (lf 16912449571) (lf 10403094675) (lf 10403094675)) (lf 133602945163411) (lf 133605361344659) (lf 1139544861982818492)) (node (node (lf 2080595987) (lf 14630559834) (lf 2080595987) (lf 2080595987)) (lf 172627352502314) (lf 6241820701) (lf 3408193)) (node (lf 106113677910173) (lf 56630687883271) (lf 1908841) (lf 3359083))) (node (node (node (lf 221195) (lf 105563585773596) (lf 221195) (lf 221195)) (lf 12685025453) (lf 114363102478534) (lf 63228563054643)) (node (node (lf 954862087250813074) (lf 12214362166) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685090997) (lf 14295916693) (lf 3350935)) (node (node (lf 981871590655615122) (lf 128658296356966) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472885) (lf 1135028616360984732) (lf 3342667)) (node (lf 1466531) (lf 1035945575462789254) (lf 59930565173291) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 10603749406) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446929) (lf 7583965201) (lf 13724936101521842143284)) (node (node (lf 87421443301523) (lf 15369502784) (lf 87421443301523) (lf 87421443301523)) (lf 101717107957911) (lf 118211594469526) (lf 3440927)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 1859683) (lf 3424599)) (node (lf 10847144904496058220550) (lf 58829979623499) (lf 68727060930667) (lf 3539325))) (node (node (node (lf 792721505079361672) (lf 12886237248) (lf 792721505079361672) (lf 792721505079361672)) (lf 132504104607889) (lf 63228026216531) (lf 16376463544)) (node (node (lf 1253401) (lf 119860592590926) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 121510733439179) (lf 3244337)) (node (lf 35736342749213) (lf 696393) (lf 1892455) (lf 3408225)) (node (lf 7046832169) (lf 129206509461643) (lf 130307900154029) (lf 9664225296))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369109520) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 1053962173263995018) (lf 9298240007368016167116)) (node (node (lf 7674638256168252833928) (lf 14630469667) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827363070096) (lf 102158438002440724053245970) (lf 14020102025498824900668)) (node (node (lf 101715094462601) (lf 131955220676686) (lf 101715094462601) (lf 101715094462601)) (lf 12416622745) (lf 120960977617050) (lf 3473719)) (node (lf 2214846481) (lf 1745101) (lf 1612345848116068390) (lf 3309923))) (node (node (node (lf 11208417415) (lf 10201374744) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 14027432077) (lf 132507057660081)) (node (node (lf 14161207443) (lf 13825851470) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 1089990970954113170) (lf 8658067521)) (node (node (lf 6107127827) (lf 133055537627226) (lf 6107127827) (lf 6107127827)) (lf 4362575925) (lf 139103053766869) (lf 3178821)) (node (lf 106113677861009) (lf 127007486189767) (lf 16175145191) (lf 3178861))) (node (node (node (lf 5033517067) (lf 10469810204) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 13893189830) (lf 134706483716307)) (node (node (lf 30238650343447) (lf 15369420854) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 5839151175) (lf 3383707)) (node (node (lf 51131384569883) (lf 138554169589866) (lf 51131384569883) (lf 51131384569883)) (lf 139100905906333) (lf 6376087639) (lf 3457359)) (node (lf 1417385) (lf 663625) (lf 1630361895557480490) (lf 3309941))) (node (node (node (lf 2080514055) (lf 15369224222) (lf 2080514055) (lf 2080514055)) (lf 97318524493969) (lf 114912858284177) (lf 139104664576181)) (node (node (lf 118207768879239) (lf 138551351017536) (lf 118207768879239) (lf 118207768879239)) (lf 828762948696850582) (lf 598041) (lf 3195173)) (node (lf 18144022454295) (lf 11806492703664571351088) (lf 1053968771944571042) (lf 3211609)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 68727060930605) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 133050571571216) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 7315497035) (lf 9298240007367613317292)) (node (node (lf 1812127763) (lf 15436374118) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 118211795902611) (lf 139104664527037)) (node (node (lf 828746454143238280) (lf 14362124374) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416524441) (lf 1810525) (lf 3277113)) (node (lf 2214830097) (lf 1630279) (lf 128108608413863) (lf 3424615))) (node (node (node (lf 110511187370119) (lf 133051108442136) (lf 110511187370119) (lf 110511187370119)) (lf 3288702989) (lf 8707854109071898132620) (lf 132506990543024)) (node (node (lf 7748434236364146507923) (lf 1876142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094107701) (lf 761941) (lf 3162371)) (node (node (lf 87421711769739) (lf 15705350250) (lf 87421711769739) (lf 87421711769739)) (lf 8389107765) (lf 139103053766813) (lf 3293509)) (node (lf 1335331) (lf 127007083520135) (lf 15638257833) (lf 3285391))) (node (node (node (lf 11476885643) (lf 133051376877596) (lf 11476885643) (lf 11476885643)) (lf 11745452199) (lf 5436465225) (lf 134156727894194)) (node (node (lf 47830836371475) (lf 133053121708086) (lf 47830836371475) (lf 47830836371475)) (lf 11437233557518980268054) (lf 12617996332616565440534) (lf 3277083)) (node (lf 86322065875085) (lf 1581231) (lf 6376054815) (lf 3244369)) (node (lf 1876141) (lf 15638012103) (lf 129758144512202) (lf 3187075))) (node (node (node (lf 1216014781417340934) (lf 133051511095326) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 132503030849681) (lf 1080978823360118984) (lf 9298262528114529304756)) (node (node (lf 118208171532423) (lf 827459) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558553) (lf 51133398278171) (lf 3326245)) (node (lf 10551960966121102983190) (lf 12953559217) (lf 860261) (lf 3490139)) (node (lf 8486322021408760414342) (lf 129206509478091) (lf 110016824868412175078228012) (lf 85771570872336)))) (node (node (node (node (lf 1105927) (lf 10200834072) (lf 1105927) (lf 1105927)) (lf 7181000715) (lf 7315628109) (lf 62129722499121)) (node (node (lf 5570256915) (lf 16107462768) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 133605361377491) (lf 139104597409980)) (node (node (lf 2080612379) (lf 131955757547606) (lf 2080612379) (lf 2080612379)) (lf 4093992987) (lf 6241869853) (lf 3522875)) (node (lf 4362346513) (lf 56630687948871) (lf 1044962122311188646) (lf 3178857))) (node (node (node (lf 900812294652502150) (lf 10940022812) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 5302214727) (lf 64329148555347)) (node (node (lf 86321931657363) (lf 16241770610) (lf 86321931657363) (lf 86321931657363)) (lf 12416622771) (lf 7852433429) (lf 3260675)) (node (node (lf 120407194820755) (lf 16242221170) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311917) (lf 995415378645057692) (lf 3162443)) (node (lf 811043) (lf 127008023044231) (lf 8855486620552901755048) (lf 3482023))) (node (node (node (lf 86321394720907) (lf 11678236702) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446957) (lf 5436448785) (lf 68727329415253)) (node (node (lf 47832447049751) (lf 117660629778496) (lf 47832447049751) (lf 47832447049751)) (lf 1396146124410372118) (lf 14430126230) (lf 3522845)) (node (lf 121508719730837) (lf 1433759) (lf 6241787937) (lf 3342675)) (node (lf 56628540153895) (lf 1663051) (lf 1062978719843958954) (lf 3416479))) (node (node (node (lf 114909770817677) (lf 12214255651) (lf 114909770817677) (lf 114909770817677)) (lf 106114751733905) (lf 50033618231379) (lf 1999032)) (node (node (lf 7896026205551489900690) (lf 16241279043) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12416639157) (lf 12765570287955625000986) (lf 3244331)) (node (lf 87971601793174) (lf 614467) (lf 1908965) (lf 3342685)) (node (lf 3825541159) (lf 129206375243915) (lf 132507057873069) (lf 11678122000)))) (node (node (node (node (lf 2617434119) (lf 105563317338136) (lf 2617434119) (lf 2617434119)) (lf 129204361715851) (lf 15906480331) (lf 13577380161132188794928)) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (lf 819754100241744018) (lf 1089990970954121427) (lf 1056863)) (node (node (lf 50029859659795) (lf 15369715802) (lf 50029859659795) (lf 50029859659795)) (lf 172627352502298) (lf 8389369933) (lf 3473729)) (node (lf 88521357598865) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3391851))) (node (node (node (lf 352267) (lf 10469531676) (lf 352267) (lf 352267)) (lf 11879686285) (lf 114363102478534) (lf 1666395641519816786)) (node (node (lf 954862087519248530) (lf 113261912113206) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 16443482325) (lf 3449251)) (node (node (lf 981871590655615114) (lf 131956831289446) (lf 981871590655615114) (lf 981871590655615114)) (lf 106115557073053) (lf 778331) (lf 3375437)) (node (lf 1859747) (lf 1035945575865442438) (lf 59930564976683) (lf 3506547))) (node (node (node (lf 112711552966797) (lf 113260301500446) (lf 112711552966797) (lf 112711552966797)) (lf 11215908654132547092496) (lf 101553901283135817486237712) (lf 16980549875)) (node (node (lf 118207768879251) (lf 126456722931776) (lf 118207768879251) (lf 118207768879251)) (lf 12416639143) (lf 712789) (lf 3473695)) (node (lf 8117414157133615939724) (lf 35738222010401) (lf 63229100089443) (lf 3473751)) (node (lf 127005338443943) (lf 58829979639883) (lf 62129722712141) (lf 3359103))) (node (node (node (lf 936836693155217544) (lf 13825064995) (lf 936836693155217544) (lf 936836693155217544)) (lf 7084346957107568115856) (lf 50033618214931) (lf 2072701)) (node (node (lf 3825410069) (lf 13825253454) (lf 3825410069) (lf 3825410069)) (lf 12416639145) (lf 121510733373595) (lf 3326259)) (node (lf 2214846493) (lf 11953940565911115726914) (lf 57731273482311) (lf 3490145)) (node (lf 7046897705) (lf 129207314768011) (lf 139104396091597) (lf 113259361976336))))) (node (node (node (node (node (lf 1138823) (lf 126453501706256) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 1679437) (lf 9298240007368016167084)) (node (node (lf 1204243) (lf 14631067738) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 102158438020455122562727954) (lf 14020102025498824769596)) (node (node (lf 6789122479188201341064) (lf 133054732320846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 120960977551514) (lf 3506487)) (node (lf 4362346527) (lf 1876173) (lf 1612345298024710182) (lf 3342691))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 15906611405) (lf 132506789224625)) (node (node (lf 12013756563) (lf 14362722390) (lf 12013756563) (lf 12013756563)) (lf 3825639475) (lf 1744981) (lf 1056881)) (node (node (lf 6107127819) (lf 138553095848026) (lf 6107127819) (lf 6107127819)) (lf 4362575917) (lf 121510733455517) (lf 3195205)) (node (lf 864779649745649816) (lf 113812943986823) (lf 132506789404873) (lf 3244397))) (node (node (node (lf 10403029131) (lf 126454307012636) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 1712209) (lf 134706483716275)) (node (node (lf 47830836387863) (lf 126456051843126) (lf 47830836387863) (lf 47830836387863)) (lf 31339772796967) (lf 5839151127) (lf 3244303)) (node (node (lf 33537319477261) (lf 133057014022256) (lf 33537319477261) (lf 33537319477261)) (lf 864795044384964764) (lf 6376087631) (lf 3490127)) (node (lf 1482921) (lf 7047094345) (lf 130307900334283) (lf 3342709))) (node (node (node (lf 5301854225) (lf 126454441230366) (lf 5301854225) (lf 5301854225)) (lf 132503030849705) (lf 132505178595473) (lf 16980549845)) (node (node (lf 118209782161559) (lf 13825065027) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 1549285556453179416) (lf 3227941)) (node (lf 2214846491) (lf 11806492703664571351072) (lf 1089997568963535010) (lf 3293529)) (node (lf 127005875298439) (lf 99740291179273090748661770) (lf 62129722466349) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 138548129792016) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 6241787981) (lf 1974385)) (node (node (lf 3422740499) (lf 15704342563) (lf 3422740499) (lf 3422740499)) (lf 7717969971) (lf 133605361361107) (lf 139104664395965)) (node (node (lf 828750302635278472) (lf 15369683030) (lf 828750302635278472) (lf 828750302635278472)) (lf 7084382990303170461848) (lf 6241869909) (lf 3359035)) (node (lf 4362346525) (lf 47834058006599) (lf 127558852821190) (lf 3457383))) (node (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 1695823) (lf 132506722107568)) (node (node (lf 15944596496403) (lf 15436464230) (lf 15944596496403) (lf 15944596496403)) (lf 3825639445) (lf 958549) (lf 3187075)) (node (node (lf 120407194837147) (lf 16107044965) (lf 120407194837147) (lf 120407194837147)) (lf 8389107757) (lf 139103053717661) (lf 3342661)) (node (lf 319523) (lf 127008023109831) (lf 16175145161) (lf 3375473))) (node (node (node (lf 13624369291) (lf 138548935098396) (lf 13624369291) (lf 13624369291)) (lf 96768768688294) (lf 7583965263) (lf 134156727763122)) (node (node (lf 47832446984211) (lf 138550679928886) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501828646) (lf 118211661586583) (lf 3293467)) (node (lf 103914386186389) (lf 1581215) (lf 6375989279) (lf 3162451)) (node (lf 1876149) (lf 13490512009) (lf 129758144512170) (lf 3219847))) (node (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 941365585509941392) (lf 16443580601)) (node (node (lf 118209782210711) (lf 15435874371) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542169) (lf 51133398212635) (lf 3162407)) (node (lf 10805829787) (lf 12953526449) (lf 893029) (lf 3539291)) (node (lf 8486322024707295297670) (lf 113813212455051) (lf 110016824881924623227781164) (lf 86871082516496)))) (node (node (node (node (lf 188423) (lf 10939990040) (lf 188423) (lf 188423)) (lf 10994736873683535806474) (lf 100344827939109294114947084) (lf 62129454063665)) (node (node (lf 5570453523) (lf 16241279011) (lf 5570453523) (lf 5570453523)) (lf 133602945179827) (lf 120410953375891) (lf 139104597278908)) (node (node (lf 50029725442067) (lf 133055269191766) (lf 50029725442067) (lf 50029725442067)) (lf 3422904347) (lf 68725718605853) (lf 3350935)) (node (lf 88521357631641) (lf 47834057990151) (lf 127558852591782) (lf 3309929))) (node (node (node (lf 1138699) (lf 11678220316) (lf 1138699) (lf 1138699)) (lf 11611234445) (lf 12322848423588720623686) (lf 64329148555315)) (node (node (lf 99516339658901) (lf 16912859260) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 14832804051) (lf 3293443)) (node (node (lf 120407194820747) (lf 16912449637) (lf 120407194820747) (lf 120407194820747)) (lf 68723839311901) (lf 1135028616763703452) (lf 3195211)) (node (lf 1368227) (lf 963883583378350214) (lf 1925227) (lf 3539313))) (node (node (node (lf 112709673787531) (lf 100066161770526) (lf 112709673787531) (lf 112709673787531)) (lf 35737416572945) (lf 7583965257) (lf 68727329415221)) (node (node (lf 47832446984199) (lf 119859653066816) (lf 47832446984199) (lf 47832446984199)) (lf 12416639155) (lf 118211594469526) (lf 3359007)) (node (lf 6936696433977169445004) (lf 105565331505310) (lf 663585) (lf 3359063)) (node (lf 56628540137479) (lf 50033081294923) (lf 129207784521898) (lf 3473789))) (node (node (node (lf 114910844559501) (lf 12215148598) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607913) (lf 63227757764691) (lf 16376463544)) (node (node (lf 7896026205551489900678) (lf 16912449603) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719513) (lf 12765570287955624935450) (lf 3309867)) (node (lf 1318945) (lf 680003) (lf 1941733) (lf 3318163)) (node (lf 7046766631) (lf 129207314800843) (lf 139104127639757) (lf 100065222246416)))) (node (node (node (node (lf 4765048839) (lf 113259898847256) (lf 4765048839) (lf 4765048839)) (lf 783720904639398026) (lf 13758980237) (lf 13577380161131920359472)) (node (node (lf 14161191059) (lf 12215238710) (lf 14161191059) (lf 14161191059)) (lf 1089971177462849698) (lf 981902380739747986) (lf 25636634718)) (node (node (lf 2080595979) (lf 126458467762266) (lf 2080595979) (lf 2080595979)) (lf 172627352436762) (lf 6241755165) (lf 3506497)) (node (lf 106113677910169) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3441003))) (node (node (node (lf 614411) (lf 113260167282716) (lf 614411) (lf 614411)) (lf 15906250925) (lf 114363102478534) (lf 1666395641519816754)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 16443416725) (lf 3482023)) (node (node (lf 981871590588432522) (lf 138553901154406) (lf 981871590588432522) (lf 981871590588432522)) (lf 139101174472877) (lf 778327) (lf 3359055)) (node (lf 10773348927599370633250) (lf 1646665) (lf 1630362445917470794) (lf 3539315))) (node (node (node (lf 918828891648401546) (lf 117658348077086) (lf 918828891648401546) (lf 918828891648401546)) (lf 11216124826914660876304) (lf 132505178595533) (lf 16443662549)) (node (node (lf 87421443301511) (lf 128655746220096) (lf 87421443301511) (lf 87421443301511)) (lf 12416639127) (lf 712777) (lf 3490079)) (node (lf 8117414155484147122316) (lf 35738221944865) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 127005875314855) (lf 50033081278475) (lf 68726792478797) (lf 3383707))) (node (node (node (lf 936845489248239752) (lf 13825761358) (lf 936845489248239752) (lf 936845489248239752)) (lf 8855301943827497320616) (lf 63227757748243) (lf 68727329366109)) (node (node (lf 84122774184073) (lf 15369617486) (lf 84122774184073) (lf 84122774184073)) (lf 12416639129) (lf 120410684874907) (lf 3359031)) (node (lf 35736342749209) (lf 1679561) (lf 57731273482279) (lf 3514795)) (node (lf 11879653543) (lf 1053962173398221003) (lf 139104396091565) (lf 117657408552976))))) (node (node (node (node (node (lf 1204359) (lf 128652524994576) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 5436448843) (lf 8855504637150434525356)) (node (node (lf 1543675923) (lf 1876131) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 120410953392339) (lf 14020102025498287898684)) (node (node (lf 720660063086346376) (lf 138552290541646) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953526441) (lf 990912328639266970) (lf 3522871)) (node (lf 2214830105) (lf 1876181) (lf 128108608643271) (lf 3359079))) (node (node (node (lf 13356032135) (lf 128653061865496) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 14832738445) (lf 132506990739664)) (node (node (lf 14161240211) (lf 14631157850) (lf 14161240211) (lf 14161240211)) (lf 4094074931) (lf 696403) (lf 8657969217)) (node (node (lf 85232590831888008332066826) (lf 15436914790) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 4362575901) (lf 139103053766861) (lf 3227973)) (node (lf 864779649745649808) (lf 127008023060679) (lf 132506789404841) (lf 3309933))) (node (node (node (lf 11476770955) (lf 128653330300956) (lf 11476770955) (lf 11476770955)) (lf 11879702699) (lf 5436465229) (lf 134706483585203)) (node (node (lf 47832447000599) (lf 128655075131446) (lf 47832447000599) (lf 47832447000599)) (lf 31339772796951) (lf 5839052823) (lf 3277077)) (node (node (lf 85837127663781805736280084) (lf 138554572243056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1135012671898681516) (lf 6376087583) (lf 3539279)) (node (lf 1876137) (lf 860233) (lf 130307900137643) (lf 3252619))) (node (node (node (lf 5301854219) (lf 128653464518686) (lf 5301854219) (lf 5301854219)) (lf 106114751783057) (lf 132505178579089) (lf 16980549813)) (node (node (lf 118208171532435) (lf 14362001475) (lf 118208171532435) (lf 118208171532435)) (lf 35737953558581) (lf 1794139) (lf 3260709)) (node (lf 2214846487) (lf 11806492703664571285536) (lf 1089999767986790562) (lf 3359067)) (node (lf 6715398561535624495238) (lf 99740291233316286277107722) (lf 68726792233005) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 7315529805) (lf 62129722695761)) (node (node (lf 5570224147) (lf 15704809578) (lf 5570224147) (lf 5570224147)) (lf 63225610002451) (lf 120410819158163) (lf 139104127525053)) (node (node (lf 828750302635262088) (lf 126458199326806) (lf 828750302635262088) (lf 828750302635262088)) (lf 4094058539) (lf 6241869901) (lf 3391803)) (node (lf 2214797329) (lf 56630151028807) (lf 127558852821158) (lf 3506535))) (node (node (node (lf 110511187435657) (lf 86871887822876) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 44535523139655) (lf 1085497268139327664)) (node (node (lf 46731190542357) (lf 15704899690) (lf 46731190542357) (lf 46731190542357)) (lf 7852204085) (lf 696341) (lf 3195139)) (node (node (lf 120407060603027) (lf 16108003440) (lf 120407060603027) (lf 120407060603027)) (lf 8389107741) (lf 139103053652125) (lf 3162439)) (node (lf 352291) (lf 118211393151111) (lf 16175145129) (lf 3408241))) (node (node (node (lf 13624500363) (lf 10603487262) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 5436465169) (lf 133605831098546)) (node (node (lf 30238650327047) (lf 12885450816) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501828630) (lf 14430126278) (lf 3391773)) (node (lf 121506572230805) (lf 1499311) (lf 761937) (lf 3277139)) (node (lf 1026919682631073954) (lf 15638077641) (lf 1062978719843958954) (lf 3375485))) (node (node (node (lf 97316510998665) (lf 1425443) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607917) (lf 1080978823225868432) (lf 1999080)) (node (node (lf 118209782145159) (lf 15704342595) (lf 118209782145159) (lf 118209782145159)) (lf 11511025036863824265240) (lf 50033349713947) (lf 3309863)) (node (lf 10805829783) (lf 869298094524989600) (lf 958565) (lf 3178845)) (node (lf 1384489) (lf 129207314784459) (lf 139104396091627) (lf 9663963152)))) (node (node (node (node (lf 319495) (lf 11678187544) (lf 319495) (lf 319495)) (lf 129204361732267) (lf 14027432139) (lf 13577380161132188991568)) (node (node (lf 10134659219) (lf 16241680498) (lf 10134659219) (lf 10134659219)) (lf 133602810945683) (lf 133605092909203) (lf 139104060407996)) (node (node (lf 6107144219) (lf 138552827412566) (lf 6107144219) (lf 6107144219)) (lf 1414163271698956314) (lf 8389369941) (lf 3375425)) (node (lf 88521357631633) (lf 56630151012359) (lf 127008761233574) (lf 3342697))) (node (node (node (lf 106507) (lf 100066027552796) (lf 106507) (lf 106507)) (lf 15906218155) (lf 114912858300615) (lf 64329148424243)) (node (node (lf 117108525703317) (lf 105565330604086) (lf 117108525703317) (lf 117108525703317)) (lf 16443154611) (lf 16443416787) (lf 3326211)) (node (node (lf 711654513434574986) (lf 16913309820) (lf 711654513434574986) (lf 711654513434574986)) (lf 106115557138589) (lf 1135028616763637916) (lf 3244363)) (node (lf 1400995) (lf 1035941177416278150) (lf 59930565173323) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 105563719991326) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446953) (lf 5436416017) (lf 13724904574675183108148)) (node (node (lf 84023517546404981246148614) (lf 12885729344) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101717107957927) (lf 14430027926) (lf 3408159)) (node (lf 8117288054694580748428) (lf 1581121) (lf 12987084340327048937504) (lf 3408215)) (node (lf 10846928731713944436742) (lf 58829174317131) (lf 1941613) (lf 3506557))) (node (node (node (lf 114910844559497) (lf 12885426211) (lf 114910844559497) (lf 114910844559497)) (lf 132503030800529) (lf 63228026200147) (lf 1900728)) (node (node (lf 7896026205551422750854) (lf 117661569302606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953526455) (lf 12765570287405265141786) (lf 3211569)) (node (lf 18144022470681) (lf 811075) (lf 2007269) (lf 3375457)) (node (lf 3825606697) (lf 120410416439435) (lf 139104127639725) (lf 105562780467216)))) (node (node (node (node (lf 10134560903) (lf 117657945423896) (lf 10134560903) (lf 10134560903)) (lf 1053936882281627786) (lf 14832771277) (lf 132507057856721)) (node (node (lf 10403111059) (lf 12886327360) (lf 10403111059) (lf 10403111059)) (lf 1089970077883973778) (lf 1089988771796639890) (lf 8658067569)) (node (node (lf 50029859659787) (lf 128657491050586) (lf 50029859659787) (lf 50029859659787)) (lf 172626681348122) (lf 8389369885) (lf 3522881)) (node (lf 88521223381137) (lf 98531217821732469624815622) (lf 13282128667113555558440) (lf 3457387))) (node (node (node (lf 2885902347) (lf 117658213859356) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 13960339658) (lf 1666395641519685682)) (node (node (lf 17044108140563) (lf 119858981978166) (lf 17044108140563) (lf 17044108140563)) (lf 16443220149) (lf 1098999269653364884) (lf 3514795)) (node (node (lf 1286173) (lf 131957099724906) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 778319) (lf 3408207)) (node (lf 1417379) (lf 598087) (lf 1630362445917470762) (lf 3178869))) (node (node (node (lf 918828892453707914) (lf 119857371365406) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524526737) (lf 114912858316945) (lf 16443662517)) (node (node (lf 100615985504407) (lf 131954281152576) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 712729) (lf 3522847)) (node (lf 8117414157133615890572) (lf 35737953509409) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 127004935774343) (lf 58829174300683) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 936845490254913676) (lf 14362001443) (lf 936845490254913676) (lf 936845490254913676)) (lf 8855301943827497320592) (lf 63228026183699) (lf 68727329235005)) (node (node (lf 101715094462613) (lf 126457662455886) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703129) (lf 120960977617098) (lf 3408183)) (node (lf 2214846489) (lf 1745097) (lf 1612345848116297798) (lf 3539297)) (node (lf 12416524455) (lf 981897982156300426) (lf 132507057627309) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17aa4a5c493099d 0x96444f494d8ada 0x14fc21a494f8fe6 0x15fa4a9c44d12a3) (w 0x16024aac37106ee 0x10fa4abc1ad0366 0xf2421f4959888a 0x1f743c3495b8886)) (q (w 0x1b563ee86d48f0f 0x1f7438b495d8e2e 0x2586090816a92bf 0x1c7a4b1c45f087d) (w 0x9641b4471f8d82 0x259e2b0858c92cb 0x24724b4c3cf0881 0x1b543bb496b8242))) (q (q (w 0x1b0c3ed869c92db 0x1ddc3ee87da92df 0x1c324b9c69d12e3 0x11643f649758fba) (w 0x1dd4374497790d2 0x25e61bd81bd0e56 0x16144bdc6bd0f19 0x25fe1fa84fe92fb)) (q (w 0x110a4c0c4cd0885 0xfb40084983875e 0x26161d083af0712 0xe224c3c4170881) (w 0xe224c4c45f08c6 0x1b0436f498b87da 0x1c9c3e387a4931b 0x1a722f5c37b0bd6)))) (q (q (q (w 0x1b043f347e58fca 0x258236fc6df0d3a 0x263e29e818501a6 0x11024c8c3271091) (w 0x38c26b49938716 0x14ec2a0885e932b 0x26661948362932f 0xe224cdc3c909ad)) (q (w 0x26761e483b708ba 0x1a4a4cfc2b30535 0x1c5a4d0c233046e 0x17bc31349a392ea) (w 0x269e32d864c934b 0x26a63e887d30ef1 0x214a4d5c5ad0cdd 0x424d6c34d0696))) (q (q (w 0x1df43bd49af9102 0x155c4d9c71d1363 0x26de3d98742936b 0x1d124dcc6a910ad) (w 0x1aec38047458efa 0x1c064b685568d77 0x25b63e887d30e31 0x424ddc54310bd)) (q (w 0x1d9a4dec12f0262 0x27063bb89bf8fba 0x1c3a4e1c6bf0e21 0x271636b870f8fa6) (w 0x23524e1c9c30ed5 0x221400849c78d52 0x27264df87ce910b 0x424e5c89b0021))))) (q (q (q (q (w 0x1eac37349cd90f2 0x2c605881bd0d8e 0x1a72363c3ad0871 0xfdc46849cf8fc2) (w 0x274e4d9836693a3 0x4e24eac53d11a5 0x23da09cc13b0016 0x217209dc85b0a96)) (q (w 0x4ee09d854d0a92 0xe24443c8870021 0x4cc09a801093af 0x276e3ee86fc93b3) (w 0x15dc34849dd8e2e 0x1f243ac49df8aea 0x1d524f1c6d913c3 0x1aec36c47558fba))) (q (q (w 0x21d643a801093cb 0x1f424f3c5270711 0xc2408749e98fa6 0x1afe35f86dc93d7) (w 0x6f438487cd0dc5 0x243444081ce8dbb 0x27b6391837a9103 0x27be2ba85770d25)) (q (w 0x226e49b889b039d 0x1ae60de86b90dd5 0x19ca375c0a30a05 0x196c32549f18cb6) (w 0x27d62b085cc93e7 0x1cf24fbc53d0aad 0x1f4c3b4473d8fba 0x27ee1d6844093f3)))) (q (q (q (w 0x19ba4fec3a10881 0x168c48749ff8cb6 0x17ec3154a019226 0x228c2a688529407) (w 0x26ee4dd885c940b 0x26ec2a585471211 0x281e1fb84fe9377 0x282619483271099)) (q (w 0x1a741b3895f0fb5 0x282e193884a92bf 0x283641a83351169 0x42507c8710021) (w 0x150442e487d90fa 0x15044324a118a7a 0x28562ad88669427 0x28662a08a1790d6))) (q (q (w 0x214250dc54110c5 0x15dc3244a1d8a82 0x17e42e74a1f8ae2 0x134a510c3eb042e) (w 0x6d40f44a238916 0x7f4100862c83d3 0x15cc2bb8670944b 0x28a635e87b0944f)) (q (w 0x28ae02685d10acd 0x28b611982410ba1 0x28be2ba84210c15 0x28c61bf838308dd) (w 0x14223ccc7dd0f31 0x1f243dc4a3388e2 0x11e0238078946b 0x9ea51bc3af0881)))))) (q (q (q (q (q (w 0x25b41b24a398406 0x1e643e74a3b8d0a 0x1f4c37f4a3d8b7a 0x82c1e84a3f8f6e) (w 0x3ac07380109483 0x29162ba86089487 0xd944d1c9a30635 0x29263e586aa948f)) (q (w 0x292e0de80030dc2 0xa3dbc7d30f6d 0xee2355c6ad0d56 0x27a43d746ad8792) (w 0x293e0128440949b 0x1ab622186ad087d 0xe22528c3e90885 0x1b043894a5388c2))) (q (q (w 0x147c19786848d83 0xfd44c14a558d36 0x6ec2b8856494af 0x296619488d08acb) (w 0xc6c52dc9750f9d 0x1c0e35e870294bb 0x175252fc3f90885 0xb32530c04b009a)) (q (w 0xfd42214a638afa 0x18ac1e7846c94cb 0x17bc2e64a678c52 0x1af635e871a94d3) (w 0x1c6e29f854110b5 0x1a42535c99707ea 0xc9c5234a6d8ca2 0x1af43d84a478d36)))) (q (q (q (w 0x29be2f786908d7b 0x2042523c28d148d 0x150442a4a718a82 0x29d6146864094e7) (w 0x13fc4f3c52313cd 0x287650e801094ef 0x134253cc9dd059d 0x175c53644d181b6)) (q (w 0x15044294a6d8c76 0x29f62a0886694f7 0x1a423cfc7b30f3d 0x1e3253fc697057e) (w 0xa3418d47038e06 0x2a062eb86908f1b 0x127a3cdc7d30f35 0x9cc03c4a83896e))) (q (q (w 0x2a1e2308440950b 0x2a2606e80d90021 0x1a5a545c55b0b85 0x1f243ce4a8d8bae) (w 0x1ee631d85bd0f72 0x189a547c6c10631 0x93c3164a918bae 0x1d363e5874c9527)) (q (w 0x1f2c3994a958e46 0xdec1f187230e67 0x2a661fa8508952f 0x1a524b2c69b12c9) (w 0x253c4584a9b8cca 0x2a7e2ec8686953b 0x135a550c3a30881 0x124c2844aa38742))))) (q (q (q (q (w 0x2a9e2ec861a954b 0x110a554c7c90f15 0xcbc41c4aab875a 0x2abe1d08438955b) (w 0x2352558c53b11a9 0x274629d853f13a2 0x1362559c4d713a9 0x261426b44d9875e)) (q (w 0x21e446c8487092a 0x275429f88d109a6 0x12d41c449859562 0x19dc15e866a956b) (w 0xad41a24ab78cde 0xa040e1827e9573 0x107c55a84d284ff 0x10fc140c3a10a0a))) (q (q (w 0x234442b83af13b2 0x14ec29f854111aa 0x23644c28ab313aa 0x27444c0498590f2) (w 0x150442b88791486 0x14244c2853f11a2 0x215c52189d1026a 0x21e64c288790a82)) (q (w 0x261646d855b11b9 0x133a4e8c3e90875 0x29b42de4ab3886e 0x2aee026843e94db) (w 0x166455ec6510cdd 0x2b062cc8676957f 0xacc1864ac385ca 0x19cc10585b2958b)))) (q (q (q (w 0x21e45584ac78cde 0x1a6c51e868690f3 0x2ac63cf85c0947b 0x4243cc87913a9) (w 0x1f3c3434815902a 0x292439146c38d86 0x292a391c37b0006 0x2ada4eac2870516)) (q (w 0x1a5a524c66f0aee 0x15244524ac98642 0x150c4534acb9146 0x15c42b14543914a) (w 0x2b3629f88a28ac7 0x2b3e35086a911c5 0x14d629a83830a6d 0x141229bc49309a5))) (q (q (w 0x1922568c52707de 0x12342818ad38976 0x2b5e1fa843895ab 0x82e337820b0ce5) (w 0x2b6628484190a05 0x2b6e2a580c502d5 0x1f7a56ec7d30dad 0x1a742788adf93f2)) (q (w 0x14ec350851115c3 0xf541ee872295c7 0xf3c1e4859495cb 0x2ba62b0864895cf) (w 0x1002575c9c50639 0x2bb628184ff009a 0x1a4415c8241039d 0xd92577c6730416))))))) (q (q (q (q (q (q (w 0x1822578c6a3066a 0xc543204609884a 0x1b0c3b34af38b86 0x133425f4af589e2) (w 0x2be613a862895ef 0xca57dc5d90b79 0x8241e6c021079a 0x2bf62d1862c8413)) (q (w 0x25843b4cadd0ed1 0x1c8a56ec12109ea 0x75a57fc47b08e6 0x75e2c2857f0b3a) (w 0x1ecc580c7e30d39 0x189c11e86089607 0x1df43f246098c5a 0x44c0b54b058ed6))) (q (q (w 0xe2424383fe960f 0x2c2e28884f49613 0x1eea586c3d3087d 0x2c3e3b5863b0efa) (w 0xf9435b87150e71 0x17d42e54b118006 0x185a58ac3eb1627 0x229a2cdc59b08aa)) (q (w 0x27941674b178926 0x73a58dc16b1633 0x113430b4b1d8be6 0x2c860298050963f) (w 0x2582591c17f102d 0x1f7c34e4b258dbe 0x1f443e987de964f 0x1a043efc69d0fa3)))) (q (q (q (w 0x1cb6396837a9653 0x1922595c7cf0d05 0x2cbe2b08b2d8cba 0x197432682e109a5) (w 0x1b7e36f816a9663 0x2c761058b1d158d 0x284599c99f0ce5 0x2cd632e864d09a6)) (q (w 0x227a4b6c96d0d0d 0x11142ab4b37935a 0x2cc44388b349673 0x2cd630f866e9663) (w 0x110a59dc329113d 0x19ba598cb310772 0x1e2c59ec57f0b32 0x2cfe34e87e10f92))) (q (q (w 0x197445683930a8a 0x2d0e4558ac69683 0x197432485591681 0x1d763be875c9683) (w 0x227c3ed83290d85 0x1a1a361c9ad0d3a 0x22925a2c69d0fa2 0x228c1db84cf1682)) (q (w 0x872598c8a71662 0x10d25a0c29b0016 0x1b043f34b47888a 0x2d2e34e831f1693) (w 0xcbc18d8a5b0d0d 0x26f441a8111050a 0x12ec45a864d10e2 0x142427f850b0a46))))) (q (q (q (q (w 0x2cb24dec5d71662 0x1c1a4dec9bd0b8a 0xb3c3f387078e42 0x942694a5b8d3a) (w 0x111421c4b31899e 0x19744388b32969b 0x2d3c17e8672969f 0x137c32e88170c9a)) (q (w 0x26f459888a5000e 0x2d3e4d68b3a937b 0x1a0a59dc3491675 0xc6a3e8c69d0fa2) (w 0x10fc4514b51865e 0x26f659789bc96a7 0x22d25aac6a51161 0x2d542f78b578d42))) (q (q (w 0xedc26749bd937a 0x19445944b559662 0x22d434f864916b3 0x2d763228b4296b7) (w 0x19325afc349113d 0x175c5ad8b5d16b2 0x14ec2f888b10d3e 0xe242fa88b50a22)) (q (w 0x186a5adc8ab137a 0x12c10e4b5d889a 0x2d8e554857e96c3 0x106c5ad84ff114d) (w 0x22ac4de8389084a 0x163c0ee8b4096b7 0x175415b81cf0b56 0x2d6c2b086490c9e)))) (q (q (q (w 0x26f41c4841b0bf2 0x2d624dec8ab10e2 0x22c42eb8b430d4a 0x2d664e085569683) (w 0x2d6e090818509e6 0xd441a48853113e 0xbf440b4b658a76 0x22d42888b4096cf)) (q (w 0x2b1a5a0c53b0bea 0x2d045b4c389096e 0x1ec25a0c9bd1156 0x2c0e30b87b19606) (w 0xc0c5b5c4df102d 0x22ac4388673163a 0xe2424484b7114a 0x26f44558b410be2))) (q (q (w 0x190c5b085d4963b 0x17e4212850510e2 0x22ac24683890836 0x2d064de8b1d114e) (w 0x2b1a5b6c0d302d5 0x12341c485f11682 0x22ac4de8b1d114e 0x2d0616a8672963b)) (q (w 0x2dbe2c781ff0ced 0x2ccc3254b718b56 0x2d945b881cf0cbe 0x228c22688ab10e2) (w 0x106c21085f90d8e 0xe242fc81ce96cb 0x192a5b9c4b70cbe 0x7742c74b7585aa)))))) (q (q (q (q (q (w 0xa543254b778b56 0x2bbc34a4b798cbe 0x17d432d8389096a 0x2d9e5b3889c95df) (w 0x17e42ea8b610a09 0x12341c4841b084a 0x1c9c1bd4b618ac2 0x15845b88b728e4f)) (q (w 0x21c445589bd163a 0xe245b2849c96e7 0x139c58e856108e2 0x22ac57788b50a22) (w 0x2d964de80a910e2 0x5140ba815f1069 0xdec22884150aae 0x195c3e087ab0e52))) (q (q (w 0x1ddc3e786810562 0x2bd43b387dd0e76 0x13742ea83d309e2 0x229411b82410486) (w 0x122425c84b50c16 0x192c5b28383094a 0x228429d851116e6 0x11c42eb86311152)) (q (w 0x22d44588b1d0ac2 0x21c445589bd15de 0x5145b088a6828b 0x2c744de88ab10e2) (w 0x185c5268680828b 0x163c01383b4882b 0x165a526c58d0e77 0x166430b4b618762)))) (q (q (q (w 0x2dce2d1866e96cb 0x2dca5bdc3f9087d 0x5142f88389096e 0x51658e89bd1156) (w 0x21c40a28aef16ad 0x2c320a2c9bd1156 0x4845a749bd888a 0x2c7618c831f15df)) (q (w 0x214a5abc65b0d21 0x290c06d8b239646 0x2cda521c8710022 0x1fcc5bec1830326) (w 0x155c21f845f16ff 0x1f6c3ee877712b2 0xfac29d85110d3a 0x22d432d8ac692b3))) (q (q (w 0x256645589591703 0x2d525c1c3d30ba1 0x2566455838912b2 0x13fc20f843f16a9) (w 0xe244ac88a707de 0xfac21f49599156 0x2b9406684ca970b 0x157c2c281d515fe)) (q (w 0xdec39587750f06 0x254c26e84db07ba 0x1ecc3ac878b0e86 0x14f43f087e30f92) (w 0x2dfc4fb47598726 0xfac21f844508be 0x1d643ee88a30eee 0x2284288869d0fb6))))) (q (q (q (q (w 0x10142da88a910de 0x22b445888ab0712 0x2e1e452853d113a 0x27645c4c02900f5) (w 0x62c40b88530fe6 0x27dc26f817502f6 0x21c43ed87dd0eee 0x10fc451844d0d3a)) (q (w 0x14a4213841f106a 0x2b641f784ff0a16 0xe2429e8b87114e 0x276645288b11156) (w 0x2762506ca0d113d 0x22c435289590c62 0x228c3ac869c93b3 0x279c21f88a70a86))) (q (q (w 0x22d45ab8419083e 0x21bc450889d13b2 0x10142da86311152 0x256445288ab0712) (w 0x22b40a288b10d4a 0x75c00b85848eb3 0x1dd43c186ef0abe 0x137426d837b0e56)) (q (w 0x22843f087c90f16 0x75e1c988a910de 0xfac21f844513ed 0x6143ee88a30eee) (w 0x214c44f87db03ae 0x14441a883490d3a 0x1a9420285b50c62 0x14f416188ad1162)))) (q (q (q (w 0x75c34e47db914a 0x13fc20f843f1146 0x14f43ed88a707de 0xe2420285b50c62) (w 0x1a944ac88a51156 0x1d6416188ad1162 0x1d66328868483af 0x75e45581d71701)) (q (w 0x15fa21ec38b0879 0x48427a47db8ab2 0x2766395837a92b3 0xd9a4fbc5470d39) (w 0x8b42f54b818d7a 0x2e2e22e843e970f 0x64459b4b8d87d6 0x7d42d04b8f82fe))) (q (q (w 0x157c5c8c57f0b0a 0x1cac3ba87830f2a 0x1e2c26e84db06f6 0xe4c34e87e10f92) (w 0x22843508b55114a 0x16d431888a910de 0x1514456860d080a 0xe240eb8b8d1146)) (q (w 0x2e341c4472b9156 0x189c2d781ce9727 0x106420f82b5145a 0x196c5ab864d0d26) (w 0x514438872b116a 0x1cae0eb88ab0712 0x107c10e82310c55 0x21c456c84ff0096)))))))) (q (q (q (q (q (q (q (w 0xdea5cac3ef0ba2 0x2e544534a95952a 0x22ac1c481d70e56 0xb8459941d7828a) (w 0x21c4170c4d30142 0x2d0e32e8b428e57 0x1fca5cac367113d 0x6140c1889f04f2)) (q (w 0xee40108106972f 0x20d42208a89016e 0x227c0c8818d102e 0x5d45cb8853135a) (w 0x13142784a8990e2 0x1f7437e8767059e 0x227444f83690e2e 0x19cc17282d506da))) (q (q (w 0x93c1e983f91512 0xa1432e862b087e 0x139c2a188a51686 0x2c721b6c511028a) (w 0x227237ec285041e 0x19cc17282d5059e 0x17441e984f1098a 0x1c1438887670dfa)) (q (w 0x1dec3bb877d0fba 0x11943f98b7d0aae 0xa1432e836d088a 0x139c2a188a51686) (w 0x189a1b6c511028a 0x17442cc83d3168e 0x1e2c3a186fd0afe 0x1c843e487b30e26)))) (q (q (q (w 0x1a743f387e10fc6 0x2d0c1b688a30726 0x139c2a188ad114a 0x1df43b5436d828a) (w 0xc6c4e184f48e27 0x73c516811707a6 0xc8415a820b106a 0x2d5c349850b0a5a)) (q (w 0xa1432e88ab10e2 0x22d4350836c8e87 0x139c2a181450e86 0x193432485590e56) (w 0x2cca1b6c1d70cba 0x150e28480a51682 0x2cfa395c52316ad 0x228c1c98acb0d42))) (q (q (w 0xb84452854307ea 0x1a72170c8ad10e2 0xb8445a45439692 0x5141b688a70e56) (w 0x197432485590c9a 0x34c16741d783ae 0xdb605b84be85c3 0xffa2a1c5430635)) (q (w 0x1d0e2e685cb009e 0x1d9e2ac83d30b95 0x14444fb89710aad 0x1a7456f84f28ef7) (w 0x1ece1c984348f17 0x8723e4c39312a5 0x2bbc58547e18466 0x1df43e7876b0d0a))))) (q (q (q (q (w 0x1bf438687110fba 0x133a37ec5110a76 0x2cbc0eb470d875a 0x1a5c37e88b48ed7) (w 0xe241f78419114e 0x192432888ab0ed6 0x172c02787e107a6 0x75c4fa85610c9e)) (q (w 0x189a37ec871028a 0x196c45a476b8b46 0x158432486fd0d42 0xbdc33941d783ae) (w 0x158e0dd85628dfb 0x79a14fc1b9053d 0x6d40f641e7836a 0x19ae2bb866a83db))) (q (q (w 0x8722b3c1bb0acd 0x6dc10f421d836e 0x7ae0da81ea843f 0xa72150c1b90541) (w 0x6e414d429d8372 0x181e2ba86068537 0x182a2d9c5730b65 0x15d4301460b8aea)) (q (w 0x18162ba86048c07 0x2a723eec1b9133d 0x6bc10a47e186ae 0xe7e1b8839e842b) (w 0xf921f3c37307cd 0xdcc1f143e586e6 0x167e2b5859e87c7 0x19622d0c56b0b41)))) (q (q (q (w 0x15bc32b46598ade 0xa4e0d882928caf 0x17a22f6c56d0bd9 0xdd424245e98ada) (w 0x12061ba8480890b 0x762241c3750905 0xdc41ce41d9835a 0xe6e1b8839a873b)) (q (w 0x157a2aec1b30ab9 0x36c511455f8366 0x21c62a389608fc7 0x2c424b0c53b1615) (w 0x6ec515497186e6 0x27de1b98ae4933f 0x1dea511c37515fd 0x1ad4001477b8a82))) (q (q (w 0x1ade35b80028d6b 0xa357c6af0005 0x1acc00146b18d62 0x1ace37081bc8007) (w 0x6f2370c6e30379 0x1b9c0de46e38dca 0x6f637481bc8dcb 0xdea373c72506f5)) (q (w 0x1f9c34e437b8e52 0x1b3e3e986ce8d3b 0x1b4a368c77d0da1 0x1f2c3c046d38e42) (w 0x1c863e5872e8dd3 0x1bc2376c7cb0dd9 0x1f3439a46f18f96 0x1abe3e686ae8e4b)))))) (q (q (q (q (q (w 0x1b9a370c7cd0dc1 0x1f1c35846e78f9a 0x1b8e3e386e28d63 0xa393c7c70e4d) (w 0x1eac37240038f56 0xdee3d5837a8dcb 0x1d42366c7750d99 0x1dd43b247298eea)) (q (w 0x1ad63ba86b48e5f 0x1bea39ac77513b1 0x1c5435b46fb8e2a 0x6d60da80108d6f) (w 0x420e0c1c10021 0x6ac00841bb8376 0x6de0db80108357 0x420dcc1b90021))) (q (q (w 0x214400841bf837e 0x1d4644580108e2b 0x423b2c8970021 0x20cc00847759126) (w 0x1e0644780108efb 0x73a008c7f10021 0x340e740098012 0x3e00781ce801b)) (q (w 0x157a0e7c3770ab9 0x15a40e7455d86ee 0x15762b4855c839f 0x26622afc5710acd) (w 0x152c5b645678d46 0x1f1e2a38adc8f57 0x1dea3e5c04b133d 0x79414d477b8d42)))) (q (q (q (w 0x1ece1ed87b28f9b 0xc6a3e9c9f90e7d 0x45c5a847e78e1e 0x20ce16c87dc8fe3) (w 0x214600680090371 0x10fa445c3ed087d 0xc9c1b2488f8832 0x225e08b88349127)) (q (w 0x266624e80a90c95 0x1c5a4cfc4250c55 0x1ec430d49d992de 0x28ae194831a8f63) (w 0x2a2619381130635 0x1b5a54ec3e9087d 0x12d456947e78fce 0x192c25b864e9597))) (q (q (w 0x18b411e8a4495a7 0x1e7c5804add8c4e 0x2b7e45788b115f6 0x2b9634a82410c0d) (w 0x13d2199c3330d71 0x145408b86871392 0x19745b94515865e 0xe541c6872295df)) (q (w 0x2c2e1948b8095ff 0xda2588c4890e19 0x25b41b34b1d93b2 0x2cbe35b875292db) (w 0x340078009141d 0x2cfe238864c9667 0x2d125a1c21112f1 0x2d2645788b10bb2))))) (q (q (q (q (w 0x25b25a8c5a30c11 0x189c31685d7049e 0x1764458496d8b46 0x2e062ec87b096db) (w 0x2e6608884710a05 0x10d25cdc47f13ed 0x1f7c3424b9d8716 0x2e7e2eb86808fbf)) (q (w 0x13c43c7c7130f1d 0x2e861ed83930afe 0x22ac18083071665 0x27664ec83649747) (w 0x2e9600283b90881 0x1a125d3c43f0806 0xe2c26546378c6e 0x175c2e54ba98886))) (q (q (w 0x2eb625b86949757 0x214a58dc28d1635 0x8dc3054baf82d6 0x172c5d9c5d51763) (w 0x1c3421b8565176b 0x2f426b4bb7899e 0x2eee328863a9773 0x1cd43ca4bbd8ab2)) (q (w 0x2f062f78742977f 0x17a45e1c7350f4d 0x27c5074bc5845e 0x1345e3c4d31662) (w 0x121c5e4c4ff0a06 0x2f361c58a649797 0x1f425e7c4fd087d 0x17844bc47d18bb2)))) (q (q (q (w 0x4cc50745e38bc6 0x176430b4bd1826a 0x1fc636087f097a7 0x1a542fb82b91665) (w 0x199410586730d22 0x1cc41ce4bd59156 0x2b94348439d8d6e 0x140a5ecc66517af)) (q (w 0x1eac5b34bdb8222 0x2f76332869096cf 0x11c45efc3d309fd 0x27843a284cb086a) (w 0x2ed25f0c9cf0fca 0x11c42694bb587ea 0x2f96328867297c7 0xb7c2694be785ca))) (q (q (w 0x2fae328841497d3 0x2fb61b486bd0c39 0x13c25f7c2bf0d2d 0x11c42674b0f961e) (w 0x254c278838b17e3 0x1cf639e89bf17e7 0x2cca5fac4190b95 0x2a542414b339156)) (q (w 0x2a561ed8ae08907 0xe7e4a98019073d 0x2272570c0690e45 0x2fe61a88bf7851a) (w 0xe400c86b70e61 0x13d44a9839f08fe 0x384269439f89e2 0x14b4297838897f7))))))) (q (q (q (q (q (q (w 0x227c19f869717fb 0x22ac0bd8185106a 0x13cc088817297ff 0x214c0708bfb08e2) (w 0x14bc3a14bff97fe 0x26c45ff85569803 0x2ffe59387e513f2 0x300e2e583d309e1)) (q (w 0x30160eb856108e2 0x301e330848906d9 0x13da604c2711665 0x64440b4c0b95e6) (w 0x303e0c88364981b 0x135c26780a30941 0x17a2609c3a71823 0x30563408685045e))) (q (q (w 0x16322f4c7a50bd1 0x2a423d2c3a70b4a 0xdfc6094a918b32 0x305e2ac863c9827) (w 0x6760ca819d1419 0x283601180e503cd 0x135a60cc3a70b19 0xe9c26b4c1b81ca)) (q (w 0x307e1be8742983b 0x189a610c5610f49 0x18a2611c3cb0792 0x135a612c62b079e) (w 0xda444f4c2781c2 0x3012614c24f04f2 0x30162738561183e 0x172a615c0e102e5)))) (q (q (q (w 0x93c4af4c2d8ac2 0x19842448648985f 0x17bc2fd8aec9863 0x103420484349867) (w 0xf400a86b6986b 0x63459b4c37886a 0x30ee5cb8b4e9873 0x30f609883fb0a09)) (q (w 0x22ac1c4848d03ad 0x31060518a0e987f 0x283a621c3411665 0x1dc42904c45825e) (w 0x11c432447718e4e 0x18ec04a8480988f 0xfec5e34c498c7a 0x172a625c4ff0a06))) (q (q (w 0x283a626c5f107de 0x13fc28284950262 0x10d401e83e6989f 0x314e20e807a98a3) (w 0x290c07580e31645 0x2c8e24a8a0e9487 0x312e1fd8c4b132a 0x185c30e8413170d)) (q (w 0x8cc1fd821c970f 0x17bc34b85cb0b9a 0x104c20485bc98ab 0x2f262498bc898af) (w 0x30fa62cc6b90f2d 0x4c429c4c5b87de 0xe9c2674c5d954a 0xdfc62e4c5f83ae))))) (q (q (q (q (w 0x124c0eb83fb06fa 0xe242cc8c1898bb 0x172c2eb85f50c2e 0x254c4f38bde98c3) (w 0x2f7e267838b074e 0x2a92631c0e517ed 0xdf43054c658262 0x30b42ea8145046e)) (q (w 0xf2c2c74c678ac2 0x10643a14c698b2e 0x135a635c561185a 0x308c2674c6d8766) (w 0x1c06380816a98df 0x1a4a637c5ef18dd 0x1c5c1b44c718c86 0x38c06d8a0e98e7))) (q (q (w 0x31c6638874298eb 0x31de28280a7093d 0x257a63cc5b90631 0x2c24e4c7b8652) (w 0x3444fb4c7d87fe 0x13cc26584f10236 0x32064b388ac98ff 0x112622485e10c2d)) (q (w 0x320e1bf83c91821 0x18fa642c0bd17c5 0x32262818c8788e2 0x1412645c3d30a09) (w 0x127c00580a70802 0x32142794c8d95da 0x5cc0968834991f 0x26c405e85570a3e)))) (q (q (q (w 0x32461c987e517c2 0xfec0b980dd1881 0x205c09685030a0a 0x5d40c68191106a) (w 0xb941b24b37966e 0x26b4339889f169e 0x173410783189883 0x1b0c44e85d7051a)) (q (w 0x1c3c4298b4f06a2 0x14941c44c93964e 0x15946494c958a52 0x32542d48ab6992f) (w 0x63464cc8350a4a 0x326e45589ad113e 0x172c2ea84251761 0x327632886709763))) (q (q (w 0xd943428c9f85ca 0x1dfc3bc871f13d2 0x25b64b684450aae 0x328637186f30429) (w 0xfc0fb82e70446 0xc6418d836506ce 0x2c9c34e870f0e3e 0x2d3c1a8889d051a)) (q (w 0x21bc45489ad113e 0x22d42da88531166 0x32960758c6c9947 0x283c1d480eb09ad) (w 0x328a653c3fb1612 0x25b2651c853166e 0x227c64b896d8b46 0x32a645989ad169e)))))) (q (q (q (q (q (w 0x1134655c9730aad 0x142c45a8ca91162 0x326c64b4ca99946 0x22d4651850b1952) (w 0x80c33b4ca39166 0x199c11c8b331953 0x29bc2d186970c52 0x16a455e4cad8bde)) (q (w 0x2b4423883890c7e 0xc9c41a4caf8a06 0x32bc088812d0636 0x2c9c51a870f17aa) (w 0xd4444e828d139e 0x214c45589ad113e 0x2be41278b94995f 0xe2459985ad184a))) (q (q (w 0x199c19083ef0466 0x1a5c2e585cd0cca 0x32c645585ef14de 0x32ce628873313d9) (w 0x1f2426e83930812 0x329a65ac4ab089a 0x140c2828ad1092a 0xc9c18d4ad19156)) (q (w 0xd4444f889d051a 0xa4431f4ca7869a 0xf439b86510d62 0xea44a98c51158e) (w 0x147426b84710716 0x4c41a80eb1662 0x22945688bd1025a 0x22c42268557196a)))) (q (q (q (w 0x26dc4d8871f1962 0x2c043f2869d146a 0x32bc4568565139e 0x21bc45088a91156) (w 0x229c42988b3085a 0x229c4298b370b6a 0x22c42d689a495a3 0x155a59bc445089a)) (q (w 0x1f944d88b371872 0x142c4f3852b106a 0x229c4558ca315a2 0x105c522862895a3) (w 0x14140e181fd144a 0xd440138bd103ce 0x2cde2d1858d0b1e 0x146c5dfcbbf0b3d))) (q (q (w 0x155c0fc83c70a2e 0x28a44d886170c36 0x17645e8cb010fca 0x2cdc458844d1873) (w 0x22bc45088a90af2 0x2e643204ca3916a 0xd4444e828d0636 0x16f25ccc853169e)) (q (w 0x11c41e9863b0cfa 0x20d409685030a0a 0x1c3c5cc4caf8a3e 0x156c4e78b27146a) (w 0x229c6518cb1915a 0x328e45a88af10a6 0xcbc2ab89a90d0d 0x328c45949a98a3e))))) (q (q (q (q (w 0x32c2651cad10abe 0x214c22688b1166e 0xb3265bc8b5115e 0x227431a81d106be) (w 0x2e642c78683113e 0x214c5a7834d06a2 0x28a430b861b0b32 0x1aec51a870f13d2)) (q (w 0x17644e78b271602 0x214c59b88af1162 0x22bc6588cb7116a 0x229c4598ca3116a) (w 0x79a5cccad10abe 0xd445128ca3804e 0x32c62d1858f0b1a 0x194457685fb0d21))) (q (q (w 0x32de320863d08e2 0x141423883d314d9 0x2fe465b4a6d8a06 0x22b42ad89cf146a) (w 0x111422688b11962 0x1632658c8af085a 0x18f2651c58f1946 0x1a5c328832118f2)) (q (w 0x22c430b85d70d22 0x2dc465185990b46 0x1c3c514835117f2 0x273c5938b01146a) (w 0x329c41a4cb79166 0x1e6c5368111025a 0x273c5938a350e1e 0x32c465b88ad0ab6)))) (q (q (q (w 0x229c457855f1166 0x16bc18586709963 0x214c6588b98996f 0x9dc3f94b9995a2) (w 0x25b40c986291946 0x2d2444f85d70b46 0x2d3c1a683510d86 0x2d4445846c390a6)) (q (w 0x32c64558445089a 0x1b0e45a850b0d85 0x194434e871f1881 0x2c9c4f48b4f0d0a) (w 0xbc23483d09973 0x38464a83bb0b5a 0x5cc40b88350fe6 0x5d45c7818d0326))) (q (q (w 0x142420080051972 0x1904088847115b2 0x2fe45a4889f0636 0x10b44558b4f069a) (w 0x28d42ad850b10a6 0x22b4593870f139e 0xeee45a86c3115e 0xd44361cb711945)) (q (w 0xc2440b4cbb8b52 0x61c33b8cbd913e 0x1f944d88557031a 0xb943394cbf889a) (w 0x330e32883651983 0x227c31e8327031a 0x273c51a834d17f2 0x18ba662c69d0e3e))))))))) (q (q (q (q (q (q (q (q (w 0x19dc34482e51852 0x22c43f985ad0cde 0x155c222844d089e 0x1c7c3f289b10a16) (w 0x156c6624c298d3a 0x14ac41a8cbb115a 0x157c5cc83bb13ce 0x22cc4558ad1115e)) (q (w 0x2ada1ddc8a710a6 0x2b462d18b73096e 0x2dc433b82db1945 0x30242364b998b1e) (w 0x32ee31486270406 0xe0c33484ff0b8a 0x2adc33b8ad106fe 0x22ac2d18b9916e6))) (q (q (w 0x17c42338626998b 0x33162168cc4998f 0x19040f2828f1139 0x73c042847d141e) (w 0xe344f686e90d56 0x12945e58597114a 0xe241c5801900ce 0xf4c1f783fb12a6)) (q (w 0x185c22485d70b96 0x22ac5cc85990b52 0x16d443788a11152 0x19020f2c44d0af2) (w 0x27b4355847d0522 0xe3400c8067094a 0xfbc45289530712 0x22ac27f84cf07a6)))) (q (q (q (w 0xe3643788a11152 0x32f2664c309113d 0x19cc2ab817f030a 0x11c431d86510cfa) (w 0x161c30b8449071a 0x273c51a85990b52 0x26c45808a29136e 0xe362ac844d0fca)) (q (w 0x13fc1e984c312a5 0x194425b88a50c76 0xe3455b866f1796 0x22cc45581e50ab2) (w 0x26dc4e78a35116a 0x13fa0f2cb011452 0x794458438d88e2 0x32c26541e5998a))) (q (q (w 0x194c60a4cbd88fa 0x1aac3d389ed0a2e 0x19c0348cbd0d6a 0xe4c21a844b088e) (w 0xf4c1fd8bc7114a 0x228445484ff0a06 0xb8a3d3c5b510de 0x16bc15b800703d2)) (q (w 0x19dc25b866b1506 0x205c44e82fd0ce6 0x132c26f80bd01a6 0x11c445688a50726) (w 0x30562f885ca83d3 0x2adc662c5ad0711 0x22ac3d381e91796 0x183445688b51166))))) (q (q (q (q (w 0x155a0f4c565189a 0xe4c5f08167196a 0x26c458089b70b6a 0x1aaa0b3c44d0fca) (w 0x22744f6863f051e 0x155c07784e10cfa 0x11c424a8a43141e 0x312c26784d7102e)) (q (w 0xe2c1cb838f00ce 0x172c1e983fb12a6 0x166430b84490bae 0x22a44558bcb156e) (w 0x22d4459886f1142 0x22c40b388a5089a 0x794456856503d2 0x27a44db8a291362))) (q (q (w 0x2c043f289e1146a 0x228445489cf164e 0x8720f2c8a70776 0x16a42c641e98096) (w 0x2f862d48c188f4f 0x133a60cc0ef18d9 0xe2450783a7092a 0x332e45583ef07f6)) (q (w 0x32f426d806715c1 0x2b86223844b0726 0x2dcc666c4bb156d 0x33464558ccf8b46) (w 0x22844548ae11149 0x334e45688b310de 0x33561bf85ad156d 0x334c66a8ab516a9)))) (q (q (q (w 0x1594626842d1156 0x334666889cf13c2 0xc241b78153021d 0x205c44f8c95005e) (w 0x6145cb88350fe6 0x5d40bd818302fe 0x142c4558cd10aae 0x32620a9c7e51362)) (q (w 0x1a1264cc8ab02f6 0x227c661c3291986 0x44c18e4cd18692 0x2d4335867299a7) (w 0x32540178309021e 0x1fcc40b889f0a4a 0x60c0bf8185106a 0x26c42ab817502f6))) (q (q (w 0x54c458844d0fca 0xeec0f2850b1156 0x80c5994153914e 0x2ef65de866e83cb) (w 0xe2426185a91732 0x335e1e983ef086a 0x335c63bcc7709fd 0x335e45988ab114a)) (q (w 0xecc2d480230b29 0xfbc665838918da 0xae45994ccb9156 0x19cc1058a2d19b3) (w 0x156431d86510d2a 0x2f7c2388ccb18c2 0x2f5445988ab19ae 0x318665688b1089a)))))) (q (q (q (q (q (w 0x332e2fb8a2d0d2d 0x19dc333830b1665 0x205c5c385990cde 0x155c25584df09ba) (w 0x335e33d88a11152 0x28d44db8a2918c1 0x19ba630c9cf1602 0x2e1c2cc857b1776)) (q (w 0x11c4521855709c2 0x312c26784d7102e 0xfec21a838b071e 0x16d445088a907a6) (w 0x7a42ea4c4b889a 0x312c0f4c5051996 0x22844548167114a 0x26dc4e78a350cf6))) (q (q (w 0x1f944d88b011452 0x59e4538c551162 0x59a625c3090ced 0x22cc63088ad0aca) (w 0x59e0a988a70776 0xda4599826f113d 0xb94612824f0406 0x20d40bd8c2898ab)) (q (w 0x59c614c9e70a56 0xeec45388ab02a6 0x328c2438be882a7 0x2adc52686770b1e) (w 0x59e2d18cd516e2 0x205c44f85991895 0x1eb40bf81850c2e 0x2284454896f17a2)))) (q (q (q (w 0x2c8c2674bd18af2 0x2fa619483649647 0xf1c5dfc1f9177d 0x2d7a630c6170c36) (w 0x11345e84b5f830a 0x22ac21681671162 0x4bc2814cdb916a 0xfc4507849519bb)) (q (w 0x176466d4cdf989e 0x10b445581671162 0x337c41a4cdb916a 0x338e194836699c3) (w 0x336e457855f19b5 0x19bc1c184b715d9 0x1aaa672c8ab156e 0x339e36f809100ce))) (q (q (w 0x290c0bd800519c1 0x101432989ed19ce 0xe2405e863b0c82 0x133c5e584d708e2) (w 0xe4c1cb838f114a 0x33942cc857f0716 0x228445488ab19aa 0x156c45a842d10de)) (q (w 0x22b44e78a351552 0x338645788b319b6 0x1ae432a82890c79 0x1a02672c86f1152) (w 0x339439685170ca6 0x185c30d82230b3a 0x17641eb859b0b7e 0x22a44588adf089a))))) (q (q (q (q (w 0x1f3c3d6855b1142 0x1e6c4e78a3512de 0x3384672c8af164e 0x22cc45a8cdb115a) (w 0x336e0a983bb114e 0x10d2670c5a31731 0xe4c3ae874515c2 0x44456d8b6695c3)) (q (w 0x11c457083d30a0e 0x19dc33786510c76 0x22a41c9857f0b32 0x2b6e35f886f1142) (w 0xe2c31d8abf0afd 0x2f426984d708e2 0x229453681110dbe 0x28d455487e515b6))) (q (q (w 0x156c593879b139e 0xcfc184836e95b7 0x2e5c41a8817113e 0x5d40bd817f030a) (w 0x2d9e67088ad15b6 0xf4c4a984c7160d 0x1a443b8866518ee 0x166430b85d70bb6)) (q (w 0x229c33d88a11152 0x229426e84ab089a 0x2b265648364972f 0x2ccc44f8c8d0c02) (w 0xaf4184830b0cca 0x2e5c33b866f05ca 0x229c45783bb085a 0x1c5c45284df102e)))) (q (q (q (w 0x1f943a286bf0f5a 0x2d9c458844d0aae 0x229c1dd855f19b6 0x22bc4b787771166) (w 0x334c41a4b9782a6 0x18ec59985b90686 0x1a5c32886670642 0x16ac30b85d70d22)) (q (w 0x2f7c2388b990b32 0x25bc3d688ab172e 0x273c51a87e50e8a 0x22c42268b270e1e) (w 0x22bc2af8cdb16ce 0x22cc45383bb02a6 0x19dc2eb8b64972f 0x227c19f83090d2e))) (q (q (w 0x5fc0c28835102e 0x1eb45cb8b6582f6 0x2d9c458844d12de 0x54c457855f19b6) (w 0x2e5e45988a70776 0x2e5c4568b6515b5 0x1eb45b388b1089a 0x157c1dd88b312de)) (q (w 0x229c66d8153115e 0x140c1f88bc695b7 0xbcc3384b6589fe 0x17645e84b678cce) (w 0x22ac65881671162 0x22d4457855f085a 0x1cd43ca8b9082cf 0x2b841eb84dd09b6))))))) (q (q (q (q (q (q (w 0x21bc45088a90726 0x2f467343d78ab6 0x27b41c5839709ae 0x1664202844b0afe) (w 0x2adc1c485570ca6 0x12d40bd863b0c82 0x32545aa883508e2 0x28d41eb88a519aa)) (q (w 0x273c30687771552 0x156c672896f0fca 0x22a44558167115a 0x22cc216886f1142) (w 0x30a445a850b115e 0x229c455815315b6 0xfbc58941538776 0x16b430b88b082cf))) (q (q (w 0xf3c55b43bb8b32 0x184c34343d786fe 0x1a435b873895b7 0xe4c65e8c5100ce) (w 0x273c51a863a95c3 0x2f7e2cc858c972f 0x15e40e78bf90c81 0x1cd43c18c970b6a)) (q (w 0x273c5718a3507aa 0x137423c88a11152 0x22cc0a9851109b6 0x46c4fb4c2990a6) (w 0x1c4c63f84f3072a 0x1f945718c290eba 0x137423c886f1152 0x54c45a851109b6)))) (q (q (q (w 0x11c45fd4c299166 0x15645c78641102e 0x214c6498bf91972 0x144445989cf146a) (w 0x30a445288b502a6 0xe0c5cf8cba98ff 0x2adc33b86510cd2 0x22d445585a316e6)) (q (w 0x25843b3863c973f 0x19cc090828d0ca2 0x205c44f889d0612 0x5fc0c28b5f0bae) (w 0x22c4226855717a2 0x31fc2168c13173e 0x1c4c4b787cf0eee 0x22944e78a350fca))) (q (q (w 0x22cc45a85111852 0x13ca3b3c15309ce 0x2d542388b5f8242 0x144421688ab19aa) (w 0x54c3f28713116a 0x185c1e98baa973f 0x19dc090859912c2 0x61440b889f0612)) (q (w 0x22c4226855702fe 0x1c4c3b38565173e 0x25bc3f287770f5a 0x144461488a518fe) (w 0x5aa3b3c153116a 0x30dc2654b9f991e 0x27dc4588395089a 0x1904328809116e6))))) (q (q (q (q (w 0x21bc2bc81cf0c76 0x1cd43c1872d08f2 0xe5645088a907aa 0x19aa5d5c2f30ce5) (w 0x2dc45994c29857e 0x2e0e1188b8298ff 0x80c2ac8b33161e 0x19dc5cc86510cce)) (q (w 0x168c5b986290a16 0x323e23c85ef195a 0x17dc64bc3430d2d 0x17441e98b0e99a7) (w 0x2ccc3a182310ab2 0x19443338203083e 0x18a42858677134a 0x17bc65685a316e6))) (q (q (w 0x335a587c47909ce 0x144c41a8cd30aa2 0x22c422685b50a16 0xe52587c42d161e) (w 0x13cc27884dd09b6 0x1d743898a35161e 0x273c3bb87ad0e8a 0x54c23c896f0fca)) (q (w 0xe563b385b51166 0x64c2ab89b318a9 0x11a413787f3113e 0x111420f8cbb1666) (w 0x142c33b86670406 0x168c5b986290c4e 0x26ce21685ef195a 0x2c3e34a820b1885)))) (q (q (q (w 0xe2438b85f51591 0x16540c883a712de 0xc2c0ff889f102e 0x16ac33b82e51746) (w 0x334c58786671666 0x142c2898bd5106a 0x19943374ac99156 0x185c1c485991887)) (q (w 0x205c5ff85d70bea 0x139c4558c13171e 0x1ddc2ab81750f5a 0xe544528ac912de) (w 0x26cc458844d02a6 0xbec59943958ece 0x185c2cc867716ce 0x2c3a4d9c5d70bee))) (q (q (w 0x30dc046863f0ca2 0x132c2a784dd0e5a 0x228445484790726 0x1434287850b10de) (w 0x18a2564c513106a 0x32a62f785af1952 0x6f41538a630c79 0x227c0c8825306ca)) (q (w 0xb941858307102e 0x227439a85990cee 0x26cc2cd861b0c2e 0x21bc45088a90bae) (w 0x26ce65488b103de 0x13b437882150639 0x25344a987a307ba 0x16645c38617071e)))))) (q (q (q (q (q (w 0xd9c17282530cee 0x143c45088a906ca 0x432276c44d0a1a 0x1e8e18586f1805a) (w 0x214c40b87f301c2 0x5d40c281910326 0xc8419f889f09da 0x22c422689b30d2e)) (q (w 0x19443338b331952 0x334c56488a5161e 0x143c2868513106a 0x1d9c33d85b50a16) (w 0x1d144b787ad0e2e 0x28d435d87e50eba 0x54c593870f139e 0x13b61ca88ad1166))) (q (q (w 0x160c45885991349 0x30dc00d8445089a 0x22c1ea872d13ee 0x13c426584dd09b6) (w 0x22a423c839309e6 0x1d743a2886f1142 0x273c55487e50e26 0x2cca045c8b302a6)) (q (w 0x29bc11889b38cce 0x173420b84190c56 0x17bc65485cb0e86 0x227c1858c0c94c7) (w 0x2c3e5d18b331593 0x166433786770cce 0x2e1e2eb85f70c2e 0x253427084e31785)))) (q (q (q (w 0xe241168817080a 0x16c430e861717fe 0x228445488ab0b32 0x155c0ba87ad0cf6) (w 0x54c4b78777089a 0x2f0e606889e929b 0x253433b8ba31591 0x1ddc22685571666)) (q (w 0x2536333866512de 0x2b262b28c1f0b65 0x32fc41a8c0119a5 0x16d44a681c31592) (w 0x11343bb8557170e 0x139c2b28a631162 0x13b404588a5085a 0x22b40a9896f0f5a))) (q (q (w 0x2b22045c767072a 0x2e1c045866f0416 0x298c458844d0aae 0x25bc3bb87ad09da) (w 0x10b43b383950aca 0x172a045c15309ce 0x2c2c30e43958aca 0x16cc0e2866a89db)) (q (w 0x174e1e985d28ecf 0x11342ec86330829 0x2a541ed88b115be 0x22bc45981530a22) (w 0xfc2ee8722882b 0x170c2de8397071e 0x168c456855b0afe 0x2aa43cd8961082a))))) (q (q (q (q (w 0x2c9c23b847f0e26 0x22a454a87e5139e 0xf6c459886f1142 0x16640a98511115e) (w 0x176465d88b0882b 0x194433486810bae 0x19bc33b837f0706 0x22ac4b787cf156e)) (q (w 0x54c28888af085a 0x105604588b5082a 0x18ce1a083431665 0x142c28988350d2e) (w 0x11e41df839e929b 0x185c2eb894d152a 0x16ac458844d12a6 0x21bc45085790b46))) (q (q (w 0x1eb42cc841507b6 0x1f94389874512de 0x22cc0a9808b115e 0x84c23f86b6873f) (w 0x143c286872d1816 0x170c43788a11152 0x298c5f88a9494c7 0xe4c1cb838f114a)) (q (w 0x22b42ad857f0716 0x2aa451a879b073e 0x1f944e78b270e26 0x22c45783db1166) (w 0x31fa1cfc59902a6 0xf045df4ac98bfa 0x11344a9861b0c2e 0x22a42eb8ac91162)))) (q (q (q (w 0x2e72564c5791142 0x2c2e313858d088a 0xe2c4a681ff0b25 0x2b2458588b112a6) (w 0x143c33786770cce 0x303c44f45938a1a 0x227417e82f7102e 0xb9431e830f051a)) (q (w 0x170c33786770ca2 0x1e6c2c988ad0ab6 0x1c5c3d68745146a 0x25bc3f289cf164e) (w 0x22bc1ed855f1166 0xe7c20a81530116 0x2fcc58588b08b27 0x304c1c484051592))) (q (q (w 0x1c4c23c8477114a 0x1f9454a87ad0e8a 0x22cc27388ab12de 0x22c45783db0abe) (w 0x199c332859302a6 0x105620a839f0cde 0x19bc32883150c79 0x28d43cd84f50b86)) (q (w 0x1f944e78b270e26 0x164c20a88ad0ab6 0x22bc1ed88b3073e 0x2e6a045c1530116) (w 0x3b45d7415388ee 0x5d403d439f817a 0x20d43198694882b 0x20d22c9c50b0a26)))))))) (q (q (q (q (q (q (q (w 0x2536285851319a6 0x1352564c7b7164d 0x18aa585c1d70796 0xf2c2674b9b888a) (w 0x197c5d54b9d83ae 0x18ac13887f29757 0x28ea5d7c445089e 0x227c40b81910652)) (q (w 0x28ee17282f705fa 0x319a5cec4931739 0x2e625dfc5a918b6 0x279c5ab4bf38ac2) (w 0x3006138862e97ff 0x1a524b6c32912d9 0x17fc5994c0b8482 0x303e2eb8692981b))) (q (q (w 0x20d419e818d113d 0x307e15c86331666 0xde632b83790b3d 0x13fa62dc0c302d5) (w 0x2faa63fc4250836 0x161c45886490bb2 0xf2c5aa8cb10b46 0x22d4457842d0b32)) (q (w 0xe225f5c4cf0a16 0xe9c5a88cad883e 0x32ee17e8b6a9963 0x301265fc44d17a5) (w 0x32fc30b88af0bae 0x22c43d68713089a 0x16642d1896f0fca 0x336e288808b085a)))) (q (q (q (w 0x120c22583bf0869 0x17744b084a70126 0x301445783db152a 0x19bc32886810bae) (w 0x1f943e787450e26 0x10b445088a912de 0x336c288808b0c62 0x158c6238a9499cb)) (q (w 0x296c44e4c47915e 0xa1405e82d985b2 0x22c172864d1616 0x2e8c1818bc29617) (w 0x56c44b4bc39666 0x4442e88a2d046a 0x13c41e98bc3046b 0x5d4585847109e6))) (q (q (w 0x155c45785310bae 0x32fc1be837f0776 0x139c45885b3089a 0x1eb43bb88a50a22) (w 0x33943f2871312de 0x82c3398599116a 0x8c420f862a912f 0x155c0ba8bc3046a)) (q (w 0x17442ac857f085e 0x13c41c483d30b96 0x514238848909e6 0x16b462388ab03ae) (w 0x22c339820b112e 0x25bc3bb88a50a22 0x273c55487e50e26 0x166445a8ce5115a))))) (q (q (q (q (w 0x5d41b7889e885f 0x18742ab824f06ba 0x300a44bc321089a 0x75c585c4710c86) (w 0x33a62388b549807 0x16b460188af152a 0x1a142eb88971162 0x10bc328866d0d02)) (q (w 0x2294288808b085a 0x25bc3e787ad0eee 0x166467287e50e26 0x1c4c585442f916a) (w 0x176445785d70fca 0x25bc3e786510d02 0x296a585c08b0a22 0x129c2418095011e))) (q (q (w 0xf4c11a8b0e99cb 0x14c467284f309e2 0x2c2c0eb837d077a 0x22bc0ba8a3b113a) (w 0x11342ec85e10aae 0x139c31888a11152 0x197c32e87e50e26 0x1a042eb867705ca)) (q (w 0x22c217866f0ca2 0x25bc3e785110eee 0x30ec6124235916a 0x197c2888c0318aa) (w 0xefc2414b0b8116 0x3022587c435094e 0x113c31787f30406 0x24c587862f888a)))) (q (q (q (w 0xf6c54a85dd12c2 0x8d44588b0b115e 0x197c34086850bae 0x10bc33786770ca2) (w 0x1c5c3e787450e26 0x2284454896f0fca 0x22d4288808b0c62 0x136c1ea8734846b)) (q (w 0x1e0c23884f109ba 0x18c42da855d0c92 0x5c391442f8ab2 0x11ec22584470072) (w 0x2a543d9896108e6 0x1c4c3a2851107b6 0x16b46014b0f8fca 0x300c44b88b09807))) (q (q (w 0x19b434086850bae 0x2c3c457842f0ca2 0x2aa41c9857f0b06 0x1ddc3d687cf0e26) (w 0x25bc3f289cf115a 0x2284454859919b6 0x10be288808b10de 0x15fc198859d0bc5)) (q (w 0x1e0c184855d113e 0x137426f8735102e 0x2c2c45885e109b6 0x21bc45088a90cee) (w 0x273c55487170c62 0x22b41c985b50d0a 0x1a042eb808b180a 0x1f3c217866f0ca2)))))) (q (q (q (q (q (w 0x1f94389851112de 0x130c5a34897885a 0x1f3c34085d70c4e 0x2a542ec88b10a22) (w 0x1a0444b88af07b6 0x1f3c3a2866f0ca2 0x10bc288896f0fca 0x2faa11ac8b5046a)) (q (w 0x10be2498bc9173a 0x13840ea8ce713d9 0xb3c168844710a6 0x22742ab80e7102e) (w 0x283c63a83bd115a 0x75c62f8a3b1486 0x21bc45088a918ba 0x2f244e786bb116a))) (q (q (w 0x124c26980bd1662 0x19dc172866f0ca2 0x1ddc11a88a7085e 0xb6244bc08b12de) (w 0x32c42b1864f050a 0x225c45785d91162 0x194432e82e50d02 0x2f4217866f0cee)) (q (w 0x2f2424984cf09a6 0x8d445388b51156 0xb664b787cf0116 0x30fc1c987db1899) (w 0x16642d185ad115a 0xe4c5df88ac885f 0x1374393873718a2 0x22c4226844909b6)))) (q (q (q (w 0x228445485b5085e 0x22c11a88a7116a 0x1f943a2896f0f5a 0xb6445289cf1552) (w 0x15541b244498b32 0x33435c8c370662 0xbf444f889d03a6 0x88439688170612)) (q (w 0x137426d84df080a 0xacc26583891666 0x192c1728471091a 0x22a445586730c92) (w 0x229c45a886f1142 0x225e1c9808b046a 0x175c2db8baf0869 0x194432f86811666))) (q (q (w 0xe4c2bf8583112e 0x16bc2d688ad0ac6 0x22bc65f88b10b46 0x22d404585990892) (w 0x25bc3e787ad0e2e 0x2aa43f2875d0e8a 0x112616c88a5139e 0x28ee1c583931901)) (q (w 0x194434085e11965 0x113426d84dd0cde 0x8d445a88a11152 0x1f943a2896f0f9e) (w 0x22942248a3b0b6a 0x2f0a585c08b05b2 0x80c2ab84351706 0x175c3138629088a))))) (q (q (q (q (w 0x19bc33b86510d02 0x22d451d8b0b1162 0x25bc3e787770116 0xb6445287e50e8a) (w 0x2af43404a3b8892 0x25bc3e788b50bb2 0x28ee51d88af0892 0x227c55ec185169d)) (q (w 0x155c26f88170612 0x1a142eb862f116a 0x19dc328865f0d02 0x112451d88b10cde) (w 0x1ddc3e782d9114a 0xb6645a808b12de 0x22bc5df8cb51159 0x2284454860d197e))) (q (q (w 0x1d144b787ad116a 0x142c5e488a50fca 0x22c11a88a705b2 0x67464844498b32) (w 0x119c3f9806510a6 0x16dc40b842b0d06 0x10d426f855107a6 0x19442bf88af0f9e)) (q (w 0x22d428f883500b6 0xe2432f8b330bfe 0xe4c2c188970cba 0x2aa421785630b32) (w 0x16bc2d188ad139e 0xb642858bc9114a 0x1c5c3f287450eba 0x22c11a88a712de)))) (q (q (q (w 0x22ac22488b10b5a 0x227a02dc2d90a9e 0x154440b830917d2 0xb944b7871709be) (w 0x2f24452805b0cee 0x229c16c88b50a16 0x1e202dc08b046a 0x17cc0f2419d80ae)) (q (w 0x19da0f2c6270c5a 0x307c607423585ca 0x1ddc3d685570c2e 0x82c226896f05b3) (w 0x196c33785990ce6 0x1a4a217c05b0116 0x2f0c60f84498bfa 0x22c42d18c468c5f))) (q (q (w 0x22c32d866f085e 0x2ebc66c489780b6 0x2d5a51dc5ef0d26 0x279c585c3890bf6) (w 0x225c4534b0f891a 0x28ec2b18649161e 0x16b431789730aae 0x22ac21788b10b46)) (q (w 0x196c339866f0416 0x3362217c08b00b6 0x142c5ab86950482 0x196c1058673085e) (w 0x192202dc08b00b6 0x15845f0408b9332 0x10f61e9843c885f 0x31da445c88b0711))))))) (q (q (q (q (w 0x225e5da8bb10706 0x2d4a4ccc3f5087d 0xeb42c64a3b80b6 0x2a5e0218a96961f) (w 0x31da5a3c3d30871 0x8dc10e4b5387d2 0x2b8c5218be29707 0x2e7621f83d307f2)) (q (w 0xe2c456855b0afd 0x2efe21c86c7175f 0x11c43868baf099d 0x2efc1e98ae3175f) (w 0x32e40908b9e97d7 0x228c5f588af173a 0x1c4c35f859900b6 0x22cc4e78aa90fca))) (q (q (w 0x2fae0f88978973f 0x2e8c59986690ce5 0x1b8437b4c0384de 0x22d2602c25d0def) (w 0x18e42bf4b9f973e 0x22743078ae314b6 0x2e7416e877b07a6 0x17644578c930b96)) (q (w 0x19dc17286271162 0x228c3868565115a 0x2f4267838b00b6 0x22ac55b84b709a6) (w 0x1a042eb89cf1552 0x1944459896f0f9e 0x18e645a8b9f0cde 0xe245cec665158d)))) (q (w 0x15942e585f50bde 0x1b1e21c86c70742 0xe245cfc52d17a9 0x45c26788350742) (w 0xfac27884f508e2 0x302645586c707a6 0x2efc1e98baf09e1 0x175f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(35,6494024117452704669832),(45,95666102321231),(69,9003105606939157643476),(88,2028448950009426134912252296470546),(156,119857371906203),(157,117661569892447),(162,1094505017351143598),(169,2332724719933924086383570313297926),(179,1139539913509396685),(206,6494033124652764766344),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,95117554827398),(224,99515601338502),(231,194620672491619),(235,1094503916161794222),(236,1324114368224616454),(242,72846451646445526441164974),(243,819750800968704134),(244,76473229078274415552708782),(245,1035927981128999046),(246,1035927981531652230),(260,109413823348873),(261,1999017),(266,1342130966025822218),(270,95669055742090),(271,128654404575370),(282,1900601),(319,1080969475564880016),(320,4624931672357262328885694738677910),(329,11289920813158069854226),(333,100067639189650),(334,133053122248883),(335,133052988022930),(336,133053122240658),(364,4594297917197838904951905860474425898384982096),(368,11437373169657520209951),(409,1012672734756945604285477224482),(438,9003002017000365203609),(444,921136196869139822487433281576),(445,14794739153262386675778),(454,120960977551443),(458,1090000867968205002),(461,12027664488512367419398),(462,2068998919981883390543564107759622),(463,708166688986333843892734263322),(477,111229772492603423927926864),(486,109412682498185),(491,1135040162306859209),(497,12175256455500821782538),(498,12175328513094859710474),(499,12175328519691929477130),(522,936828446482432033),(535,1094503917571203273),(542,114363101438023),(548,1139544862318100653),(576,12470404365078758055954),(577,2312442308819152052944432278290450),(578,12470512453668838203410),(616,968389381894381715),(620,968389382498336903),(630,316950433158352886540318146592),(650,38690238400127003888533533),(666,138553297944732),(667,133605361377430),(673,576512433376870426),(686,194621209395299),(687,16242262243),(689,15705358563),(690,16242229475),(691,1441220604597829680),(713,9335151475274898186331),(717,13577380161132188983369),(719,1621353597059530792),(720,1621357445551554600),(729,1080992019110232232),(745,1062978719843696715),(753,20771479616325677961960456857401491490),(756,14610325769466728251436),(757,2515288693821595292415957181939756),(758,13429788193594314162220),(769,1135039063399416012),(770,1135039063399415980),(771,1080994218401956012),(772,76171219020335037466517712),(773,1135039063399170220),(791,76473561187202492261531681),(793,1139514621251879069),(795,940873120095320660024565923891),(796,5111766448086672504405450029760603),(811,1675403390463148084),(812,1675407238955171892),(821,1135041812513849524),(846,28992077918),(853,14351864145614343323654),(854,1035945575932575878),(855,14499438098204019736582),(856,14647012050793696149510),(857,14315123789751604543522),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,3449143),(862,3023169),(863,3514655),(864,3547451),(865,1044962122311057582),(867,626470808561485757734016639178),(870,3318043),(871,3416349),(872,3514653),(873,3547421),(874,3383583),(878,11548112178695171801122),(879,4722789838828884672534),(880,14499591230488700059682),(881,14647165183078376472610),(882,14794739135668052885538),(883,14499591248083033849922),(884,3187043),(885,990912324880752787),(886,3186983),(888,6789163015433339715729),(891,11252964273515818975266),(893,3350835),(894,16376144055),(896,316941063208379509286795165718),(897,2941239),(899,3547447),(902,127008023134415),(903,3416379),(905,3514715),(906,711649014735487006),(909,13825720415),(911,3547457),(912,3187015),(913,2028448957264014187361744988487686),(914,3219787),(915,14647165200672710262850),(916,3318099),(917,1139544312226996437),(918,15052993570294320398402),(919,3318105),(921,3187019),(922,14942313105852063088706),(925,70126220951341723301773511),(926,1022603456381915942991790989386),(929,8707921672962785788108),(930,3514703),(934,3187027),(936,1035908187906162790),(938,3383639),(940,14020628948305098539068),(942,3514711),(946,1089951383434608754),(947,623995835435588178280642674888),(948,2842911),(949,132506990731472),(952,2515266406971510306941989988876316),(954,1080944184179867760),(957,562999986569347103),(958,702641815480746012),(960,1053922586415644778),(963,3383655),(965,4722789871818260496410),(966,1414193508939915290),(967,2941275),(972,3383659),(973,3416427),(975,3481963),(977,761196308224721041),(978,1085494518957662409),(979,127008761258182),(981,10551929453568162258970),(984,4722875449007474868272),(985,826976288808761382545797021775),(987,3416435),(988,35063092006408789468790858),(995,3394610777812726177814),(996,12322934004626561294410),(997,8929287106547042967691),(998,8523206508404238598279),(1000,38690238436166247341867068),(1001,2842959),(1005,1612413468148555846),(1006,101717040849042),(1007,4722929496601049923644),(1008,1080959577744744497),(1009,118211795427475),(1010,28723642462),(1011,157783945527322),(1016,1950127364235477021),(1034,684627416971264024),(1049,101716839293074),(1064,8412526043962317013138),(1080,1288079523354763286),(1082,819735405792378934),(1084,12885680192),(1086,927821796849270862),(1088,963869287847886934),(1090,981864992377716826),(1091,125903880405126),(1093,8412670175095660544139),(1095,121509995208909),(1097,11806492703664302719005),(1099,5111766455643455235414079143796938),(1101,1135006073687965820),(1189,133605361377478),(1190,9335110942878587396187),(1191,864786795631353905),(1192,1504246261309063238),(1193,1504264403250921542),(1194,196819561537603),(1195,196819561537571),(1196,12765570287955624935455),(1197,13893189833),(1198,2629919),(1199,4722789856972772868128),(1200,1558314196654440474),(1201,113813212446865),(1202,96718234961208694821617681),(1203,1094503917638443206),(1204,128106997817542),(1205,1035947767907999771),(1206,596756919124565521842504736800),(1207,27717009502),(1208,262466865186225991416331452422),(1209,23690477662),(1210,3383611),(1211,1080950781651853342),(1212,2028448957264014187371642338213922),(1213,3481959),(1214,1914086473058533414),(1215,1058466873409683663),(1216,968389932254576791),(1217,118211393175687),(1218,8634112159971199967296),(1219,113813212455110),(1220,1026937277300465809),(1221,8412670174545636294795),(1222,3547423),(1223,10551947485561072574495),(1224,1080949679992610877),(1225,13960339527),(1226,118210788794503),(1227,14631026783),(1228,129207314809039),(1229,118211527385238),(1230,72846267160992591470190726),(1231,1085489020191482032),(1232,139104596893867),(1233,176475643199514),(1234,1139543212648366288),(1235,139104530088114),(1236,38690238400127003149991965),(1237,16376537289),(1238,1581086),(1239,963850593868234838),(1240,3514721),(1241,1139545407577489576),(1242,11843386207757056737312),(1243,3481935),(1244,105563720523806),(1245,119861130018911),(1246,13892198475),(1247,3383643),(1248,2892123),(1249,2842939),(1250,2580767),(1251,119859653386330),(1252,3121499),(1253,1134987379708313724),(1254,864771402066083904),(1255,28186771550),(1256,986402681496641734),(1257,13023977812529401692192),(1258,2028404385074964498368057458114566),(1259,7822338331537795268742),(1260,4722789856972772933664),(1261,3383607),(1262,2629943),(1263,16980418780),(1264,3449175),(1265,2810143),(1266,2547999),(1267,1139536064883155144),(1268,3416445),(1269,869282699281596552),(1270,14315123807345938333762),(1271,16980418748),(1272,16980533432),(1273,139104530219186),(1274,1094504467595583658),(1275,2028466290842674116885172300431366),(1276,3416411),(1277,127008023118031),(1278,118211460325577),(1279,16980533480),(1280,1049456368438526038),(1281,1139543210836205744),(1282,113261375897695),(1283,990912328639307915),(1284,138548934615101),(1285,1089956879381569597),(1286,7932883670400454828183),(1287,95667310641286),(1288,14362591327),(1289,126454441230431),(1290,8633787858466026315806),(1291,8929278060856559296542),(1292,8929278060856559296607),(1293,15369224287),(1294,711649014735487071),(1295,16309330130),(1296,8670987641972487217325),(1297,2028466291749516060052333485178886),(1298,132505111175335),(1299,1876152),(1300,3481969),(1301,1414199006833557530),(1302,129206173802669),(1303,1135039063399211180),(1304,131955691233424),(1305,120410080493651),(1306,3449203),(1307,118211460325511),(1308,7084382987553988771984),(1309,936859784845459550),(1310,309517654766519300482801418300),(1311,3039543),(1312,7674750867052342616200),(1313,968369587530842145),(1314,1135037413930401964),(1315,284754923422182272069789786138),(1316,138554707345620),(1317,2028404384168011861222355525255174),(1318,8560329705974331457736),(1319,114363102060679),(1320,120410416455878),(1321,8892357580805304344780),(1322,1711436585662930973),(1323,1058466323385409671),(1324,927847084743835709),(1325,4722789852024635015190),(1326,209460992032794),(1327,129206509420683),(1328,129207784136843),(1329,33801262269137772886478038285617666133936902307846),(1330,129207314800838),(1331,8892393606303452627088),(1332,1139543212648317098),(1333,129206240657503),(1334,7505387898412236316570225952514146),(1335,1139544862318485724),(1336,86871619919896),(1337,100066162106422),(1338,1666395090623021111),(1339,9335079442422691348680),(1340,1445686270402904086),(1341,11678236767),(1342,128653464518751),(1343,139104060407989),(1344,139104597278829),(1345,1103514963975757970),(1346,7121204408759574691976),(1347,132505044328646),(1348,1414166020477935645),(1349,13355960682153647882282),(1350,139102986403949),(1351,238048294354986),(1352,132505110683753),(1353,132506722107441),(1354,38689574254288856049926223),(1355,2028463814962558657141726528421931),(1356,1058466323049865370),(1357,139102986608828),(1358,120410483581133),(1359,114852675792884724251983932),(1360,127007553347785),(1361,118211393167510),(1362,1094495120404332698),(1363,111225898334040836727767088),(1364,3449191),(1365,127008023109834),(1366,864776898751234109),(1367,968388282987135177),(1368,1914089222441615402),(1369,968389382633021643),(1370,1026942225236984008),(1371,1135040162575450324),(1372,864795044317855900),(1373,114363102093451),(1374,783695059001778209),(1375,958569),(1376,1507433),(1377,860217),(1378,7084382990303103352984),(1379,1099010265910640840),(1380,24898437214),(1381,133605831188693),(1382,13825851487),(1383,16913006721),(1384,9298249016766092837075),(1385,133605831123122),(1386,1094498968963555482),(1387,1058466322915647686),(1388,120410617782426),(1389,940873120095311652825176965169),(1390,9298244509318241714380),(1391,594281947437473454887581499466),(1392,255945292832306852942358054504686526229012144997023775),(1393,68725584314442),(1394,76473561182727483963441356),(1395,127007620407462),(1396,1099011915513651410),(1397,157783945461786),(1398,8634067138824709456076),(1399,133606837903573),(1400,11806479192865420607517),(1401,916185041101089603360561643547),(1402,2596457946921700691196017059119164),(1403,73752592532275843088703636),(1404,1085497268139204777),(1405,13356005721448725102666),(1406,132506654998704),(1407,16617114724944771795730637837180223498),(1408,28455207006),(1409,4722875449008146071632),(1410,23287824478),(1411,10551960966121103007766),(1412,564565645462391544464620978314),(1413,76473524293737987429793992),(1414,13960339531),(1415,1044962122311327951),(1416,1094501717474189519),(1417,1139539913509281994),(1418,1139539913509298381),(1419,1094492921112412250),(1420,1292563883072307222),(1421,284754620858681458841645957142),(1422,4722789856972504432672),(1423,13577380161132188991567),(1424,7453250304037310570635),(1425,8080642287067997487238),(1426,4722789871264544841750),(1427,27918336094),(1428,4722929496601989464156),(1429,15200693646216236204092),(1430,133605831123154),(1431,12507189738243388162054),(1432,14430126215),(1433,98967724851368),(1434,134156593766609),(1435,5111763977949840361279545998164127),(1436,12987449150588697935904),(1437,100616991907901),(1438,1612422813930242118),(1439,134156727500883),(1440,16376062131),(1441,17780452892580513814275791073520713762),(1442,4722929492203003412540),(1443,114363102445643),(1444,594281947437473454887313047612),(1445,576512432705716250),(1446,113813011087441),(1447,95665900724254),(1448,76171219020334487710703824),(1449,73148129640483477639520461),(1450,1035946125889749192),(1451,139104530301148),(1452,12802616899589953421344),(1453,316941063208429076373775589407),(1454,13577380161132188786736),(1455,12765570287955625000991),(1456,1040455772629418119),(1457,1896072624640639046),(1458,8117553798962191376558),(1459,139103791669429),(1460,8855473108653367197896),(1461,11678187607),(1462,1080959576470036587),(1463,127558852821161),(1464,15503999145),(1465,16376537319),(1466,1099011914909294775),(1467,127008761110697),(1468,133605830877365),(1469,129206576603275),(1470,11677212689),(1471,11678122017),(1472,38690238422652149052342320),(1473,130303806234762),(1474,129206576603341),(1475,7464553203441218684009821011312673),(1476,7674566194725924208775),(1477,132505044361418),(1478,132506923425997),(1479,11677212697),(1480,891425031278863905493223014470),(1481,8892389114798990287048),(1482,96721149902591346377883680),(1483,4722888963654916227154),(1484,127558852821166),(1485,132506990280785),(1486,9335133491666741797064),(1487,1139539912636612765),(1488,17780534069267299817583672046115242063),(1489,106115288645804),(1490,8486466158589753491595),(1491,579425459663930110651060027592),(1492,103370795438876117806235670),(1493,16308953269),(1494,1139531666299707580),(1495,3992304377060021761645269293532487521653194843),(1496,9298240006267967611082),(1497,76171182140359338062610634),(1498,76171182131347190535807180),(1499,5111766455643455185869535104852172),(1500,14430027799),(1501,1666466560019808338),(1502,1666459420710559826),(1503,7261635015195971207121345381752936),(1504,76473450479738995181469900),(1505,833261600119259169),(1506,2271899778577775247328590166507581),(1507,968389380283785354),(1508,1094495670428688558),(1509,990912328974901422),(1510,129207314800711),(1511,986404330831208603),(1512,4685667460267445602920178750455839),(1513,111225898334040836727963728),(1514,1139539913106694318),(1515,9335151511563212128460),(1516,9335133493865228181708),(1517,120960977616923),(1518,139104060408021),(1519,127008761233513),(1520,127008761372873),(1521,14429634643),(1522,1507445),(1523,958521),(1524,11806492736650255728672),(1525,16617053857906804222948496783695994914),(1526,316946806048744554688024018976),(1527,1139545411738632373),(1528,14430027859),(1529,1094503917638443182),(1530,1062978719844114637),(1531,100067236012083),(1532,95668182868019),(1533,118211594150041),(1534,1139536064882999453),(1535,9335147005764158841032),(1536,8892393620597372199057),(1537,8892290016363385569448),(1538,277328793864097631546246447120),(1539,76473524199155247959220377),(1540,470992837562870552287396993070053970378843),(1541,1139544862049927341),(1542,8892398109351713554600),(1544,1089990971021230278),(1545,1089998118048161993),(1546,1085496717980836042),(1547,1666456664482406450),(1548,127008022913159),(1549,118210789040281),(1550,127008023060630),(1551,9334903783343110029345),(1552,8966203116541158547657),(1553,132506990485703),(1554,132506990485680),(1555,118210788843673),(1556,1135041812513849533),(1557,968361891486449817),(1558,1094504467595583690),(1559,6530723914526893768736),(1560,1139544311555875029),(1561,76473450488742895968469198),(1562,12322848430735546228806),(1563,67963555842068352477073370509482319890),(1564,21270183513565901833020742510423064608),(1565,8892127876327949180961),(1566,1058466873409249419),(1567,8966176086145489240238),(1568,96723068363975016533196830),(1569,16980443349),(1570,8080457616942011859078),(1572,916177787583101432530488442964),(1573,15570837657),(1574,1085496717980950733),(1575,66499000721093871629738118),(1576,6775141880085588885621298107613254),(1577,7674768884197953249416),(1579,1630361895557636173),(1580,13318999609771288756258),(1581,86441664338047417159204889),(1582,623995230714338377843613221003),(1584,61147084234342491206601124320322879554),(1585,7932883662153043566643),(1586,8966104026352293486731),(1587,76171292834334579537559726),(1588,127008761258150),(1589,73450951463264434129682638),(1590,127008022642823),(1591,9335137998014275797193),(1592,5132051339918259620950751416254652),(1593,15200693613226860347424),(1595,8929215044004330766538),(1596,11585046229479498154034),(1597,4722929484504475500576),(1598,65894353330339971014951115),(1599,130306826453197),(1601,1089990971021205705),(1602,14429085719),(1603,1666447868389384242),(1604,111833755868118619438080050),(1605,120960977158219),(1606,599233709292125307270466224332),(1607,5132046387855723252362237170114647),(1609,4766925858348895624244278850191390),(1610,1026942225773822109),(1611,1139540462862180509),(1612,623994928335309521593890512927),(1613,623994928335309521593890512926),(1614,15570763893),(1615,15570214969),(1616,262473513392650549699564290058),(1617,8560329705972183711912),(1618,127008022716551),(1619,11585338992043653046298),(1620,139104396075177),(1621,576512435524599840),(1622,1026942225304133832),(1623,503678055072470576503757586962286996373597),(1625,3724368744495445259213762556098501381221564482),(1627,134156593209497),(1629,101717107916887),(1630,103367400751573946060759059),(1631,111225898334040836727963727),(1632,1998905),(1633,114859759356126423664828448),(1634,1085495618603483340),(1635,1085496718383489169),(1636,101716503765056),(1637,1139539913106604205),(1638,9298262528114797871325),(1639,9298249016766092837085),(1640,940931150674750206947302801440),(1641,1139539913106366621),(1642,1135040163179430089),(1643,4103816276142624271258191774691304150466691104),(1646,990912328638898323),(1647,66499000721095520897179782),(1648,132506655146158),(1649,11806492736650255663136),(1652,1035946125621264467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2377796,get4 s2377796 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2377796 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c426982dd17ed 0x22b42ad863b0c7a 0x19bc33b8b0f0ca2 0x22bc2af8baf0b32) (w 0x18e402d88a31812 0x28d455487e50e26 0x2e7231cc8b3139e 0x75444e4b9d86fe)) (q (w 0x30261e98442975f 0x1c341d6847115c6 0x311e25b8388981f 0x119422f8b69176d) (w 0x159464981830fe6 0x22cc02d88a31156 0x11144b787770aae 0x18e46418c0f116a))) (q (q (w 0x22d402d88a309ce 0x1c843b084e496d3 0xefc608839b094a 0x16042bf801d0716) (w 0x303c456855b0e43 0x139c45988a30b32 0x2af434247618982 0x19bc6258651113e)) (q (w 0x2da43b088ae957b 0x22d455e89cf1552 0x1ddc2ab8b8f102e 0x25bc3e78639088a) (w 0x12d45ea476180b6 0x2af638683ad1822 0x30441c484371625 0x82c3174b139906)))) (q (q (q (w 0x2c4c3328b9d0ce6 0x18be4558abd0aca 0x16ac26b8a0d0b2d 0x1c82506c3ad161e) (w 0x2fe442947218982 0x194444f863d030a 0x1c842cc866f1896 0x157c50688ad0ab6)) (q (w 0x205c459862f115e 0x155c3b088a3171e 0x273c3bb8aa9146a 0x139c31c844512de) (w 0x3024278462f80b6 0x27b439983e48c73 0x64c02b87f287cb 0x2f0c05b889f02aa))) (q (q (w 0x19cc10588350612 0xe2432883210282 0x22d41eb86810d0e 0x5060ba81111156) (w 0x185c2e585991779 0x17bc1ca4721970e 0x50439088b1191e 0x102c2038557087e)) (q (w 0x22a42da83e5080a 0x22cc23c88a31142 0x22c20a0c04107a6 0xe562cc85a317a6) (w 0xe5433b8cbb0d85 0x16641cc857e872b 0x1944048866f0d56 0xf962ad863b0c82))))) (q (q (q (q (w 0x18ec32082a90cb1 0x1c8633283888553 0x22c422e8b7308c2 0x22d415485b718c2) (w 0x11141f288ad072a 0x27b41bd87c11476 0x504457855f07b2 0x21bc45088a91156)) (q (w 0x136c26e805b1146 0x25bc3e787ad0eee 0x205c4e78a351552 0x13cc02083d309be) (w 0x11e43f2871309e2 0x32ec5fb40419166 0x18ec32086510ce6 0xf962fb86928283))) (q (q (w 0x2292399c3a30885 0x228a020c62f0082 0x2efa317c05b14ca 0x2aa45c783e91672) (w 0x205c1c485990eee 0x2f84587896f139e 0x18bc457855f141a 0x229438683ad090e)) (q (w 0x16c45188b31156 0x28365ea8c768ec3 0x25fa51dc8ab13ce 0x214a55ec4bb096e) (w 0x44441a87ab194e 0x22ac4bf8509192a 0x2d3c3ac4b3987ea 0x27a43bf871f1882)))) (q (q (q (w 0x34c5d44b698ef2 0x227459c847116d2 0x16c45183f519a2 0x1dfc360898d0e3e) (w 0x1de44f487770eaa 0x1de664c8c9a8eab 0x2ed433785870885 0x31dc5688383096e)) (q (w 0x1d543bcc77912fe 0x266445588b507ae 0x228c3b083f50982 0x10445388b300b6) (w 0x1d543bc85568eab 0x266422287331476 0x16c45188ab07ea 0x10445387610982))) (q (q (w 0x19dc17e86c28e67 0x19cc12b8cc88d87 0x8a432886550d72 0x114430c86810e5a) (w 0x168c4588b490bb2 0x137c40b86c30b32 0x228445484dd09b6 0x1eb41ca87cf10de)) (q (w 0xe221cac8af12de 0xe0c5a9475597b2 0x168c4f387550ef3 0x2b462af8b990b52) (w 0x157c56883951169 0x22ac3b084c10e66 0x229c459805b1146 0x12ec5e543958082)))))) (q (q (q (q (q (w 0x28bc1eb8b350712 0x19ba399c4211156 0x279c3b0c689079e 0x8dc21f873303d2) (w 0x22ac1fa85cb0baa 0x1a0456e8b6c8e67 0x19bc55b86510706 0x2ce645a88af1156)) (q (w 0x15fc1fb838b1645 0x2c8e51b855b177e 0xe844f38b650711 0x199431d8471099e) (w 0x16643378b390ca2 0x22bc2ad88ab1646 0xa3c35b4b239166 0x1cc4320889d006a))) (q (q (w 0xe6c23880e51486 0xefc00e84cf09ae 0x22842bf85810716 0x2f8a00ec8a510de) (w 0x194431d863d18c6 0x205c00e85990cde 0x764528557171e 0x28d400e84451645)) (q (w 0x273c3bb87cf1552 0x1ccc457855b12de 0x229c02d88a3114a 0x2af459a401d9166) (w 0xf5c5178389051f 0x1d8451d439b8842 0x8dc4cc839b03d2 0x22ac1fa85cb0baa)))) (q (q (q (w 0x264c2bf439b8aca 0x279c5ee83888e63 0xc8460f8b948e67 0xb6434983090c26) (w 0x2dac2eb87170ce6 0x2fdc31e476192de 0x19bc33b86511976 0x504261857f0b32)) (q (w 0x156c4e78aa9146a 0x74260839b115e 0x229c1ca88ad0aca 0x22cc02d88a30082) (w 0x1065868ae2803b 0x225a0a0c2e50ce9 0x3254282439587ea 0xdfc1d08c108737))) (q (q (w 0x228c1d6862e912f 0xfac60a462f80b6 0x2dec51b8a0e9327 0x25fc5e785049477) (w 0xce45994b0d87ea 0xdfc2994b23867a 0x94c12b86b89673 0x2d9619f869496a7)) (q (w 0xe840eb84710081 0xe840eb40418882 0x2dae248838896d3 0xec41d18a0f03ae) (w 0xf2c2204b6d9156 0x1f141bc4b879896 0x7e411486b90f2e 0xde615886170c36))))) (q (q (q (q (w 0x2e3e39a87c30cad 0x5141c483eb1859 0x1584455842f1862 0x1ddc4df8638972b) (w 0x1c342388b17075a 0x118c58883888c73 0x2df44fd87f308be 0x2b945ab4b119156)) (q (w 0x2b9632d83e909f2 0x14e258bc3f518cd 0xdf41bf8c5d188a 0x75c4bf89830a12) (w 0x10e25ccc49307ea 0x30fc1d18967079e 0x2ea62b083f502ce 0xde41588451171d))) (q (q (w 0x2c442ab43798d02 0x2b8a588c9fb088a 0x259c2d481d708e2 0xfac1fc88a716da) (w 0x22d46338b1707a6 0x1eb43e78378962f 0x22bc2ec8b4912de 0x21bc45088a9162e)) (q (w 0x13742bc88b10c62 0x25cc58888a509b6 0xde602d88a3116a 0x2c5e15884ad171d) (w 0x28ea5b6cb7b141d 0x12245964a3b888a 0x1a1c58b8680977b 0x2da65b484ce962f)))) (q (q (q (w 0x2dfc45589890081 0x125c2448a3b0aae 0x22945cc88a716d2 0x22d400e805b1146) (w 0xfd457188a68083 0xe2c261843907a6 0x183c3c1855d0afe 0x11142288b170e6a)) (q (w 0x13742da88a11152 0xe945b6460f89b6 0x2b1a51dc4630882 0x28ec0eb849d0cba) (w 0x139c02d88a31156 0x2cc06c810696db 0x6340c2883510a6 0xbc2318b87113e))) (q (q (w 0x2dfe5be87f302ea 0x2b8c1c483d312c5 0x2dfc0eb84710922 0x2df43f988ab16da) (w 0x30fa5b6c05b1146 0xfd451d843f08be 0x12645bf81d69477 0x1fcc5b688a71476)) (q (w 0x2aa4307855716fa 0x18c44b789cf0f9e 0x16c45188ad1162 0x10426f88170982) (w 0x7445a837912e6 0x167411486e48083 0x195c30b861b0f82 0x2c5c25682b108a2))))))) (q (q (q (q (q (q (w 0x1eb43e7859b0d02 0x22bc2ec896f1692 0x22d41bc88ad0082 0x18c443788a11152) (w 0x2d5a020c8b1003a 0x2ba40a2808b096a 0x16a42b08b951752 0xf2c4b443798cb6)) (q (w 0x228c4558379158e 0x10432d866f00b6 0x18e45884379803a 0x183e00e805b1146) (w 0xb3c16680d503b1 0x1cb435c86ef054e 0x114412b83650e6a 0xb6435d86190aaa))) (q (q (w 0x273c3b087170f5a 0x21bc45088a912de 0x1374337859905ca 0x2274184889f09b6) (w 0xc0c599822105fa 0x82c33984df102e 0x22c42bc860f114a 0xa9e00e80410cb6)) (q (w 0xf4c57284f1114d 0x228c3f287130876 0xf3c324847100b6 0xa9c56385630796) (w 0x10432d866f06f2 0x258a020c01d1156 0x106c21f42a787d6 0xde622e8a5285b3)))) (q (q (q (w 0x2dcc3868643161d 0x16b456e443b8b46 0xe22307c38908c2 0x2da424488ab1716) (w 0x1d862308aae8c73 0x283c4b4c49709a5 0x25ce21f83ed1486 0x79251dc5a317e5)) (q (w 0x79633786770cbe 0x2b7432f82031819 0x2dcc33b86270c5a 0x12343244a438b46) (w 0x197421f8ba50806 0x18e2529c60f06fe 0x79450785ad07f2 0xde45b48497146e))) (q (q (w 0x18e64558b690912 0x13c404284a70905 0xfa41f688a7141e 0x155c1e1843f07a6) (w 0x130431888a11152 0x1c4c4b78777146e 0x101402d88a30fca 0x16c4518a3712e6)) (q (w 0x2abe5de860e92e7 0x18e42b188ab12e6 0x25ce02d88a30876 0x158c4b9845d155d) (w 0x228c455843b0c72 0x30ec1b1443b80b6 0x1db4172871f06d2 0x300c2788673113e))))) (q (q (q (q (w 0x229c32e83d3049e 0xe2421f84710c56 0x16bc0eb8145187e 0x22ac5c281e50b5a) (w 0x1ada0a2c05b1146 0x2d3c44e811f03aa 0x22c32886851676 0x11ec26185990b06)) (q (w 0x106c27884f50c4e 0x10fc39688a707a6 0x22a41c18405153a 0x136c26e886f1142) (w 0x2aa452988ad114a 0x1f944e787cf0e26 0x514521856312de 0x228c21d88b51156))) (q (q (w 0x244355414580b6 0xe403186b30123 0x1eac1988255059e 0xd941b4822101a6) (w 0x227444f8b331882 0xc0c38f898d0e0e 0x1dfc17282fd0612 0x19742ab86730416)) (q (w 0x11843f9838916fa 0x514222846508ba 0x10ec45284df102e 0x228445488ab116a) (w 0x16c451801d10de 0x80c31641458082 0x29bc25a81d683cb 0x75c2b18aca83af)))) (q (q (q (w 0x117459a838916ae 0x19bc2d68b731156 0x8e434941d78cb6 0x17ec599843b8c56) (w 0x30c432583890566 0x19cc45586390ac6 0x19bc2d68b730416 0x10ea31cc1d70cb6)) (q (w 0x205c1818b330bfa 0x75c31c88a509be 0x51432d86730416 0x16c4518041003a) (w 0x1060698870803b 0x11020a2c2b50535 0x106455a41d788ca 0x18e622e8a9c8877))) (q (q (w 0x2a5a3f9c45d0c1d 0x1e6c51485bf0b36 0x156c5938b0115be 0x176402d88a11152) (w 0x2c3a4b9c8af1162 0x166456e4a438b46 0x10fc1c583e90afe 0x260c6274a538882)) (q (w 0x337c1c44a9787ea 0x135c2cb83cf0046 0xeb45878bcb13f6 0x2a5c2af8973115a) (w 0x146c28b850b1156 0x1444453851f106a 0x16c451801d116a 0xec42214a979166)))))) (q (q (q (q (q (w 0x29c0988a0f153b 0xfd41ca85050aca 0x153c5e84aaf92fe 0x22bc4b985d9115a) (w 0x228c4588a97155e 0x146c28b850b00b6 0x147c41a8511114e 0x25ce45a88b3003a)) (q (w 0x172c2ea85f30439 0x4c455e8b730aca 0x117423085050712 0x142c4558b0d07ea) (w 0x1444453851f106a 0x2a5e02d88a3003a 0x22ac5298bcb0fe5 0x22b42ad89cf1552))) (q (q (w 0x229c28588a51486 0x16c451801d0a22 0x2423f9c8af116a 0xe6432086df0072) (w 0x2aa45c884c3098e 0x156c59389cf0f6e 0x1cd43ca8ce1115a 0x157c3f984dd13da)) (q (w 0x25cc3068a97115e 0x145c43788a11152 0x22d4459801d0a36 0xe6610985c28123) (w 0x2c9c3cd87b7195d 0x14141fa88af0ab6 0x142c28f8835025a 0x228c00e8511114e)))) (q (q (q (w 0x30e4458479580b6 0x1e54456854f166e 0x14141fa88af0abe 0x22cc0488853025a) (w 0x20d428588a11152 0x22d428888a70a3e 0x24602d88a3003a 0x2443cac50b1791)) (q (w 0x7445a8511114e 0x25ce24c8cdc8fe7 0x312c1e88463129d 0x17643d683bb0c36) (w 0x22c41d2802b12de 0x22bc507860f0712 0xfd41fb83e9091a 0x22d445585050a06))) (q (q (w 0xa4a015c05b1146 0xec18f831d0656 0x1c3c06980cb0d6e 0x4c37d8b270dbe) (w 0x4c40968a0f10a6 0x1cb440b802b0222 0x25cc2a784dd09be 0x24431887f3114a)) (q (w 0x145c28d88a7106a 0x22a445a85110a3e 0x74285886f1142 0x2461d68a5e8057) (w 0xeb426b80a30e19 0x17341fc821c8527 0xeee2f7894d0b96 0x1bee1d68b9f1821))))) (q (q (q (q (w 0xe2458983eb0d8d 0x1bec2b28b9f112e 0x229c28988351156 0x1b1e02d88a3003a) (w 0x8c0f382df0ce5 0x304426b84b70402 0xeb438685970b1a 0x298c1cf8bae85bf)) (q (w 0x11c427484eb09a6 0xf1c33786510c76 0x742bf85850b32 0x1f9438986bf0ab6) (w 0x2aa459387b70f36 0xaa21cfc8ad139e 0xefc39a87c317e2 0x2284454839f0716))) (q (q (w 0x1434287802b0cf6 0x1edc2ad88a5003a 0x157c16f88ad164e 0x228c45286c7115e) (w 0x229c459802b00b6 0xe7e185867685bf 0x26cc2c944e98b56 0x2a3430b44eb929a)) (q (w 0x142c458896f0f5a 0x1b0c2d18599003a 0x13a431984eb0abe 0x13ae00e8513106a) (w 0x25bc3bb87ad19ad 0x16d44a683bb1162 0x74015805b1146 0x2c9c3db82a88777)))) (q (q (q (w 0x15941dd88af0ab6 0x205c3e184eb115a 0x153c26e84df0e6a 0x143c28682df08f2) (w 0x7445088a9114e 0xb7e459802b0cf6 0xf3c5e58a510711 0x18bc2af8b0f13f6)) (q (w 0x7428588ab075a 0xeee02d88a305be 0x7428583f51419 0xac16f805b1146) (w 0xe8c3d344eb8776 0xeec2758ad08c5f 0x228c16f802b1156 0xfd40f443bb80b6))) (q (q (w 0xb7c02d88a30a16 0x741dd85650056 0x312c17e835483d3 0x1dc440b8677194e) (w 0x15fc26e84df0b32 0x11045e3838b114a 0x22844548bcf1576 0x315c25584e70cf6)) (q (w 0x2f1a275c1110ab6 0x10841c446c3940e 0x19441e486910d8f 0x11c427e863b0886) (w 0x1b0e4558bcb0d86 0xaa442984c50dbd 0x1cd43b887c3194e 0x13ac36188a509ba)))))))) (q (q (q (q (q (q (q (w 0x139c33d88a11152 0x273c554870f0956 0x1e6c536811118ae 0x2c9c3db802b0ab6) (w 0x7a4457801d0a16 0xb7c45983bb115a 0x164a02dc05b1146 0x16c015865b0416)) (q (w 0x720f4c01d114e 0x7a60f4805b0f2a 0xd1216fc3a50881 0x18cc18183090482) (w 0x82c33988170d2a 0x229426f865b16ae 0x142c015805b03d2 0x154400e402b803a))) (q (q (w 0xfdc507401d8056 0xe8424b84ce8057 0x7a64e1831c80b7 0x124c1ddc3a1099d) (w 0x164e344866e89d7 0x1c82319c6670ce5 0x2c8c34b86950bf6 0x1b0e45585ad0b5e)) (q (w 0x2e8c59986670cf1 0x189c31685fd04ea 0x1c8613789b28df7 0x1e56591862b0d26) (w 0x1a242fe8ba30ce5 0x1bec2d786c30f2a 0x1a9445886a9113e 0xe2237dc6a1116a)))) (q (q (q (w 0x2c8c20f86930976 0xf3c30f85af0d86 0x199c349461f9156 0x2be41378b231666) (w 0x2e8c33b46c38c52 0x1bec30f86c30bfa 0x1a9445886a9113e 0x7600e86a1116a)) (q (w 0xe2230fc6c10639 0x1c0c2bf46c3911e 0x1c0e18386768df7 0x6d23cac11709e5) (w 0x2c23d3c0230146 0x3ec25782ad0112 0x51c27981f70456 0x26fc1b283670292))) (q (q (w 0x1dfc3bb871f0da6 0x4a443a4089864e 0x3ee2ec88c68163 0x4a628889b519c5) (w 0x1a1a156c5610ba9 0x13f422144af865e 0x135a26cc4d9075e 0x4ac05846d3875e)) (q (w 0x1fce35e8aa68163 0x20d608c811d0d6d 0xcc41b282af0d09 0xc8c176836490df) (w 0x22a62968a9a913f 0x19da456c4671405 0x8261e68209041a 0x230c007800d10e9))))) (q (q (q (q (w 0x22be1248594841b 0x22ea106c0090419 0xd4c42a48b180ca 0x21541a688b6916b) (w 0x253e0c18193129b 0x13fa4b9c03d12e1 0x10fa4d9c505014e 0xd0434a49b58806)) (q (w 0x280e2eb8b9a93f7 0x832506c4170805 0x1aa43f2420d9186 0x1fc10283cc94a3) (w 0xcdc106420580f6 0x2640af43cd8676 0x8f434b409982b6 0x8040f54a638472))) (q (q (w 0x30b42b08bb2951b 0x2a6e11c862a952f 0x55c0ac823f00b9 0x27c55d8874955f) (w 0xbfc182820c956b 0x2b7e1d1838895a3 0x21e2572c43f0e35 0x2aac5084ae9935a)) (q (w 0xa1452e4af98e36 0x175c52ec64d0d0e 0x932586c5d1176e 0x29ec588c1d1049e) (w 0x1e1c5148585154e 0x2b2c3e787d51432 0x2c3453e8563153e 0x28741c5804b065e)))) (q (q (q (w 0x2cc4436882f1426 0x44457c809f099e 0x142c25d89e7192a 0x111434d84ff0a12) (w 0xe2424384d310d2 0x286c508871b132e 0xe24243871b1566 0x11944cb8a111436)) (q (w 0x117e38d845f08c6 0xcbc417478795ca 0x2a9e04f84d28fab 0x28dc50e8ae5892a) (w 0x1e1c1fb8a1108be 0x140a57cc71b132e 0x2bc45744b0d93ce 0x19cc3c882e50e3e))) (q (q (w 0x20bc0c38a5394a6 0x29c42818c950976 0xe2456a8a190fc6 0x284c535856307d2) (w 0x2be4586886d075a 0x287424a84410742 0x1e1c1fb845f146e 0x286c4cb8a110e36)) (q (w 0x1c6c22f844095d3 0x3a40778a1c95e3 0xe8457840e99422 0x29b2077ca110e36) (w 0xf42536c79b0f6e 0x133c50843d18b32 0x2be65538a1c95e3 0x2c4e2818af1075e)))))) (q (q (q (q (q (w 0x3bc1c489e7090e 0xfdc1f48a111436 0x3be38d89970f0e 0x21e451e8335105d) (w 0x140c4d6850b192a 0x12545728ad51432 0x284c2b18a1d0712 0x286c1d683af0742)) (q (w 0xfdc1f483d31422 0x21b42ec871b132e 0x29f4574886901de 0x1c6a077c78714d6) (w 0x117c07783358882 0x134c04f850881df 0x2bc41d78997143a 0x3c222fca110e36))) (q (q (w 0xd9443c82f70612 0x2954328867305ca 0x1e443c4871f13d2 0xbde436832f0d36) (w 0x16643c3cccd0cdd 0xebc1c582f70afe 0xe8464a882f0316 0x286c4cb8a110e36)) (q (w 0xbde50c80ef0fda 0xbda3c4c509132d 0x107c26983891596 0x158c50d87891576) (w 0x1c6c57883a10af2 0x281c22f800b1422 0xbde4cb871b08be 0x28645298579158d)))) (q (q (q (w 0x325456584bb105e 0x10dc2bc856310da 0xe243f18a71031e 0x287450d83a107d2) (w 0xebc4cb82f707ee 0x1fb438d8a1115e2 0x2a9c281445f81de 0xfdc50e845f0f13)) (q (w 0x2bc41d7899705ee 0x2b1a17bc71b1422 0x222a22fcab70ece 0xebc1d08a1d133a) (w 0x121c24a85791436 0x1c6c508899705ee 0x1d9c1bc83348ecf 0xbdc243871b1436))) (q (q (w 0xe2219aca11132e 0xdf422f476787ae 0x124c2438a1b0ece 0x1c6a3b3ca11132e) (w 0x2bea3c8c99713a2 0x185c3d68799168e 0x1fb422c871b0d36 0x28723ccc5d901de)) (q (w 0xf4400f843907ee 0x1e441c484d70f32 0x15e438d8a1b0ece 0x29f44368487092a) (w 0x124c50c833510d2 0xf4617b8a11132e 0xcd41e883a108bd 0x286c17b8493090e))))) (q (q (q (q (w 0x15e44cb871b1422 0xcd62108b7a85ef 0xebc1d08a1d0712 0x1c6c2e58a111436) (w 0x1d841c443d194d6 0xf4456b8421145e 0x15942e585d5046e 0x286c24a8493090e)) (q (w 0x29ac4cb871b1422 0x175c1978a5c8ecf 0x12c2ea85d10aca 0x27c1c48a1d157a) (w 0x260c34d84d3083e 0x29ac28481110a16 0x133c1d08c95105e 0x265c38d897f1422))) (q (q (w 0x2aec57c469b9436 0x1d9c4c185090d36 0x284443682f714d6 0xbde2bc89970e36) (w 0x1a6e26783a114ed 0x121c2b283d10885 0x29ac34d84950926 0x265c38d8a111436)) (q (w 0x1a6e221871a87a3 0xb4239bc6e30e6d 0x1944172863b147e 0x9323b3c66f0cee) (w 0xd140e1823903d6 0xd3c1a586670f23 0x2aec21086910d2e 0x1414025813114f6)))) (q (q (q (w 0xe8450e89e70712 0x1c6c50d869b075e 0x121c24a82f70af2 0x259234dc9971422) (w 0xd2c38c887905d6 0x21a40748a7314da 0x29f422084611336 0xf442498a1910d6)) (q (w 0x13e427e857905ee 0x28744ca8a71031e 0xe241d0849507ee 0x1a6c1f48a1b090e) (w 0x1fb450889970e36 0x2c4a074ca7b01de 0x265c38d8a11140e 0x3bc1dd89e681df))) (q (q (w 0x284450d82f701d2 0x2192074c9970e36 0x284438d80e90e1a 0x3a4555886481df) (w 0x31a217bca110e36 0xfdc2af83890f4e 0x135c17b8a6b07d2 0x286c0778493090e)) (q (w 0x3a443283ad132e 0x135a074ca110e36 0x3a2077c4cf0f4e 0x105c23640e98a82) (w 0x6e605081b885ef 0x142428284b51959 0x192415b829a8777 0x283422043d18c9e))))))) (q (q (q (q (q (q (w 0x177c341469b8886 0x1e66249864e8e37 0x124c32482b70c9d 0x222c14d864e9117) (w 0x1fcc671488b8926 0x100428047f384b2 0x260e1a980e892cb 0x16342cb820103cd)) (q (w 0x26764c188a6932f 0x20824d6c12b02e5 0x14ec4ce49d18322 0x17545c185ca933b) (w 0x28461d68596941b 0x2fec08484870175 0x205617282eb102a 0x1d9440a818d148d))) (q (q (w 0x1df40dd81c11116 0x1364451481590ea 0xd4429f8983102a 0x5cc09a812d0222) (w 0x3a41a68879133a 0x136629e8983114a 0x205629e89831149 0x110c21f83c90775)) (q (w 0x283c1fb81350777 0x2604284487981d6 0x21e2507c3f7026a 0x21e60758a0f110e) (w 0x228a443c3a70711 0x3a426c881510f2 0x136629f899d1306 0x4cc0b980e71149)))) (q (q (q (w 0x26744c180e909b2 0xeb44cb44d98a7a 0x21e623886408a7b 0x1a5434984250a65) (w 0x283e146863e933b 0x5b626c816d01d1 0x3a626c816f01d1 0xa0621f82810885)) (q (w 0x18fa26cc41f08dd 0xa341664a138f6e 0xa0424a802a9433 0x14ec36988a709a6) (w 0x5b44c180e91156 0x15cc58789268057 0xeb426b40e98ae2 0xddc2b48a4a82db))) (q (q (w 0x229e1e584d68503 0xae4c1802b1599 0x2052455c68d1851 0xe94543402b8056) (w 0x20562d1858e874b 0x260e143832b0631 0xee250dc55b123d 0x2b40a34a1d8796)) (q (w 0x156c31e40ad822a 0x28be2d68626822b 0x192405487dd0ce5 0x28fe32d8a3d8c96) (w 0x291e2e6841b0ba9 0x1fda502ca050039 0x20f2529c8570306 0x212252ac85b0226))))) (q (q (q (q (w 0x173252ec8690226 0xac00e4a6b8be6 0x29c634f861694db 0x1a72539c6a5163d) (w 0x1d9253dc329151e 0x1d96499800d0012 0x218c004800d0e29 0x273253ec863001e)) (q (w 0x2364004800d001e 0x2a3e2108a44950f 0xed2553c6290c5a 0x15842cb4ab798d2) (w 0x236c1c988d2959b 0x2b962b0858e95af 0x1a42574c4b50939 0x17dc2e64af19816))) (q (q (w 0x11644814af9842e 0x144c4264b13889e 0x17bc3144b1f8a22 0x2cde1ed84349647) (w 0x2cee2848ad90801 0x2c7c420851f1249 0x2d1e32d8692963f 0x17a5a4c55b1189)) (q (w 0x2d3e03c80810846 0xf761ee83d51445 0x2cfa303c4250c0d 0x17644334a238ca2) (w 0x1a4c3038694967f 0x134c59880f08c0f 0x2db611b8a7c96d3 0x2ff420f89e70a65)))) (q (q (q (w 0x17cc2e84b7d8976 0x29ae10b8a6a96ff 0x11b25c1c1310a09 0x80c3144b878706) (w 0x2e4622685569717 0x2e56138827714f9 0x29ba5ccc02f020d 0x1a5a5cdc5ef17de)) (q (w 0x18a25bec69316fa 0x17f454d4b9f8b46 0x309413088529537 0x43c4084ba38bfa) (w 0x1442a803105d6 0x26cc05d8137069e 0xb940e181c90a0a 0xd942ab851310be))) (q (q (w 0x1a743f2871f1362 0xbdc3548383083e 0x214c015846d034e 0x1fb40c48321088a) (w 0xcf442b8343105e 0x218c2fe8ba316fa 0x218c22e87328063 0x45c04485568177)) (q (w 0x2ec42f80898a26 0x624018802b0d52 0x1114430884f0fda 0xcf442b8343105e) (w 0x218c2fe8ba316fa 0x218442780888063 0x4da044c6a9031a 0x1ccc42f40bb809a)))))) (q (q (q (q (q (w 0xc4233802b0112 0xd0c19e882f10ae 0x218c2228ba316fa 0x199c33740318bfa) (w 0x6262d781e48113 0xa3450b8ac90c79 0xbec2c7885510ca 0x32a433b855f03fe)) (q (w 0x196c43586510b5e 0x1aa43818856834f 0x82c01585af034e 0xf0c26f8482834f) (w 0x155c1468411015e 0x1e540568149028e 0x26fc36789b10636 0x1c5c38c871d12ea))) (q (q (w 0x20bc193811706ca 0x142c4f38bfd10be 0xac35481910d2a 0xbcc42b881110aa) (w 0xb9415c83010606 0x199c430885910c6 0x17bc34940ad8b5a 0x2240568672815f)) (q (w 0x2b60d38a7d0cce 0xe220d3c3db09e9 0x1c1db41e588d2 0x2c0a367c4a11822) (w 0x192a381c69f0bb2 0x2b262e28a3d1682 0x2c0e2b08b751479 0x214a5bac1930fd9)))) (q (q (q (w 0x144442f4ba3869e 0x2ebe4db89529753 0x76c14d800b1419 0x193c32f8a7d03ba) (w 0x29f20eec5610c92 0x158432f8bb396e2 0xfe419a8c2c976f 0xa545bb8a7c866b)) (q (w 0xfe419a8a97147e 0x192c5b980a90e2a 0xcd61d88561176e 0x30b438a83eb16d5) (w 0x218c19a82370432 0x1c5219ac3a30762 0x291c1fc83890922 0x158443183350baa))) (q (q (w 0x163a19ac3a30762 0x77453e83b18b56 0xfac61685f903bb 0x192432e865f0712) (w 0xe8c2b08863066a 0x9040ae882e866b 0x175c30585150486 0x5743ea43a390da)) (q (w 0xed4003849c87d7 0xecc24b8714876b 0xe241f783b48a2b 0x12641fd8714876b) (w 0x86c42945f998fa 0x175411b8bb28fab 0xdf41d585f9185a 0x197c32e83350ac2))))) (q (q (q (q (w 0x30b42d58b6c952f 0xe241da8a4d148e 0x15844318515152e 0xed632f865d066a) (w 0x1584616823703b9 0x163c0ed821c83bb 0x14562b08a7d0b56 0x328c01382990e29)) (q (w 0x1fc43a34a978b1e 0x26c0ae8953105e 0x216c1c58715014a 0x2e8c14d4747850a) (w 0x14541198747000e 0x107442f876b10d2 0xfbc20b84190836 0xe2452381dd07a6))) (q (q (w 0x197c32e833510c6 0xfaa0eec5610c9e 0x1f3c34086830a16 0x25bc2eb82430482) (w 0x85c43485cd0d3e 0x15840e18a9714d6 0x1c54052809b1766 0x16a41d383ab0276)) (q (w 0x197c1da864f03ba 0x21b419a85610ca2 0x192c14a8a3c83bb 0xa6a1dac5610757) (w 0x192432580a91682 0x7760ee83b50ac2 0x29f42fb89a113e9 0x28fc325829516ee)))) (q (q (q (w 0x17521dac5610cb6 0x77410c85cd1592 0x19da1f5c561076a 0xe242d48c6905ae) (w 0x86452383eb0cba 0x218c14a8b7714fa 0xa562b083b503ba 0x774005865f0535)) (q (w 0xa5451e8295076a 0xe9c2fc42958ac2 0x218c2ea8a470712 0xed40ee8005066a) (w 0x158414a8ad30c9e 0x7761da81dd0faa 0x8644cb8b7914f9 0x165c10080050436))) (q (q (w 0x8660ee89670ac2 0x87405481e30e29 0x72432f86490c96 0x8640ee85610b2e) (w 0xa563e687148433 0xa540038299132d 0xc431542958b2e 0x29f410b88528063)) (q (w 0x15842cb82010432 0xa6a100c1dd12ce 0xe8a0f0c1c903c2 0xac42f8295009a) (w 0x19240f0848d0972 0xe2432e8acb15a6 0x182c34f81c90b52 0x165c4b3886310d2))))))))) (q (q (q (q (q (q (q (q (w 0xf4c52385cd03ba 0x21b42b082010baa 0x7744b385a3076a 0x8662d4838883c3) (w 0x218c05486490cba 0x80452381dd12ce 0x8620f0c1e10ac2 0x80452381e115a6)) (q (w 0x218c2b081dd12ce 0x786026813c83bb 0x8065fe83430d31 0x64435482eb1639) (w 0x156c4be8b008433 0x191c054829e852b 0x29c269429f856e 0x133c1e58b5485af))) (q (q (w 0xe8e26f882a866b 0x2a9a1dac42900b9 0x9643d843eb8b5e 0x5dc62d441d8d4e) (w 0x133c1e5867682ef 0x17e60c28b748a2b 0x2272323c5f50d2d 0x113445d47478696)) (q (w 0x44c41b47b19192 0x9b4139820c8f9b 0x1fc605a810e8fab 0x1fc2415c8b10fe9) (w 0x5c40aa48538606 0x2d43f881070572 0x36406e88749163 0x22ae25d88aa92fb)))) (q (q (q (w 0x2b423a3c3490e8d 0x17e452942f585ea 0x37e06f897c932f 0x25624bec6a319c5) (w 0x3c42849598a8e 0x294e2308a2e90a3 0x2dfa54bc69f153d 0x15c43e54a9f842e)) (q (w 0x1ece2a287b28f97 0x32f2564c38119a9 0x1504528454b8a96 0xa060d9828094a3) (w 0x120a568c6a51721 0xe1c5ce448386ea 0x2d062b78b8e963b 0x1fca5b5c6a5197d))) (q (q (w 0x72c10047f38d4e 0xfae0e183ea8403 0x13b2458c1951161 0x15b42f144ed8d3e) (w 0x4a629d81288bc7 0x2e82437c6a310dd 0x153457045498a92 0x3cc00380f48a9b)) (q (w 0x3d6352859a81e7 0x2b422cdc52d180d 0x151454a4ad18a7e 0x26a635089a8952b) (w 0x31ea094c6a90251 0x1a8c53d4ae18d46 0x25b6354896c94f7 0x1aa5b6c32712bd))))) (q (q (q (q (w 0x21325bac6b10d8a 0x1c09b4b7782f6 0x158439d4b7f800a 0x156c2c0473b92ce) (w 0x2e461fa83ba971f 0x2e76013858b1519 0x18a25d0c41707fd 0x135a5d1c5730aea)) (q (w 0x13c3564bb3876e 0x2efe0c38838976f 0x167a5e1c05700fd 0xfd44ad459f98b2) (w 0x1734523860a978f 0x2ade55b85969793 0xc25e5c3db0b85 0x10a402f40318bfa))) (q (q (w 0x2f4623c863a979f 0x6ea5e9c4f9099d 0x15c4004800d001e 0x2f5600781b48ae3) (w 0x292a335c4b70cd5 0x12ec22f4bd980c6 0x96e37b825a88bf 0x1ada37bc4931661)) (q (w 0x1d6433940c18182 0x2f765a9872c8eb3 0x19da5f7c6650ce5 0x1edc31e4bf1879e) (w 0x152623c854897e7 0x1f3c2798a230d09 0x288e3f2896f0e26 0x219a5fbc39310b5)))) (q (q (q (w 0xb3a0eec86b03ba 0x13c5524bf9851a 0xd4c40b4c038096 0x340048780902f) (w 0x6da495c92b001e 0x21f2603c00f0012 0x23f4007800d0012 0x19c4345862890fb)) (q (w 0x302e2d786768d17 0xe242fd8b7d0c55 0x2fbc1c44c0d8cca 0x16b460686930bf6) (w 0x19c2606ca270cee 0x2102607c6930c42 0x156c2a44c158226 0x303e6078c0c8a93))) (q (q (w 0x303a60fc5a31945 0x3034605834b0e42 0x30361a58b328e43 0xce63908339067a) (w 0x3052607c65b0ce1 0x16bc3454c158242 0x9d6390833904ea 0x303219cc66d0d25)) (q (w 0x9d418383010bfa 0xc1c1808c0c8d17 0x19b4224430184ea 0x9be13782750c52) (w 0x9d63458301067a 0xc0606980c3103d 0x243be818b0021 0x172183c00d001e)))))) (q (q (q (q (q (w 0x1760af8159008a 0x112608b8121105d 0xc0440c80c51179 0x3c0048750818b) (w 0x1d92180c927001a 0x1194316468b801e 0x1d9634f8b008e43 0x5da493c0d305a1)) (q (w 0x5f41b241778226 0xfc10a4c0d85d6 0x182a614c3190636 0xabc0de44298852) (w 0x3c261cc56f03e6 0x2c002830305e6 0x30fe3338ace9877 0x1a52507c479141d))) (q (q (w 0x245c484883f0a56 0x15dc2b9866e9883 0x313e101827c988b 0x2c6a62ac00b0535) (w 0x1fa58dc8bd018a 0x1cd262cc243047a 0xcc41994c5b8a2e 0x31765a987c48667)) (q (w 0x1f3c56dcadb1955 0xabc5a04c5f92de 0x1a0c1b2851b0a2e 0x1cb2630c5d9152e) (w 0x2d02631c51b0a2e 0x32ac5948451095a 0x31841988b5318c6 0x1c5c3d687cf01ea)))) (q (q (q (w 0x195a198c5d912de 0x175262ec2af18ba 0x146c62d4c6187f6 0x2d860f18b6098b7) (w 0x260a00dc01b03b1 0x14c0aa4c67841e 0x17ae20985ea98eb 0x26ca63dc79f0b7d)) (q (w 0x4743554c7d87ea 0xa2c18e86b31903 0x29ec360825304ae 0x242c473869d15c2) (w 0x150419486a310fe 0x168c3384c8f830a 0xca435189d89923 0x3304649c1850a82))) (q (q (w 0x76c1d84c9991a6 0x288a1d8c56103b7 0xca435185110242 0x1a45254c9b8a82) (w 0x1a0c18e822d023a 0x2b843e786c10516 0x23dc4b7869d14f6 0x1a8c43f890b11ce)) (q (w 0xb9c0c285410652 0x4c64789129947 0xfd44cc86ad06f2 0xb9c64d89091946) (w 0x2444107890d1926 0x197444081ef0762 0x22f464c86510cbe 0x323e488821711a6))))) (q (q (q (q (w 0x29ea2f4c6e30bd1 0x15046478915051a 0x217410788d3117a 0x2e7c11b8aa6991f) (w 0x15e44898a01154f 0x176463d87649403 0x32645b989129933 0x1a7264dc20f0a82)) (q (w 0x326c42e461f8c3e 0x192c2da85630ab2 0xde43154c9b991e 0x244c1748ca30bae) (w 0x93c19883650d06 0x25bc57087170f9e 0x243448588e7121e 0x150419486a310fe))) (q (q (w 0x9844404ca3830a 0x244c5008ca784ca 0x197c32e8ca30fa2 0x1a8c33d88bd0a82) (w 0x16d410788d30652 0x323c42e86510c62 0x6144ec47d19936 0xac53d4a018a82)) (q (w 0x2454146820f191f 0x1f4646988bd0fa2 0x1a8c1948a0110b9 0x174420b862a9937) (w 0x22041c485f304c2 0x197c32e85af0b5a 0x326c17286730cee 0xefc2bf4cad921a)))) (q (q (q (w 0x1e14631855d195f 0x25ec570868516a6 0x25bc58081850f9e 0x21fc48588e70056) (w 0x19442cc83290d46 0xb9417386730cee 0x243c65689131936 0x32b6318891110ba)) (q (w 0x18bc3e7813b12dd 0x2b4c32883890d06 0x15842eb8a3d148e 0x22f44868cad13ea) (w 0x244446983290d46 0x17c41f785d0995b 0x217464988d29963 0x1b8c3798c289927))) (q (q (w 0x6143608ae10446 0x242c015869d14f6 0x1bce19486a310fe 0x234c64982e905ce) (w 0x22f448a828d10ba 0x16646574c29995a 0x16e44898c630c52 0x93c19886b90bae)) (q (w 0x2b8410886830d0a 0x61465187cf12f6 0x239c015896f1602 0xca4351887f1216) (w 0x192c5698651121e 0x158c64d82e905ce 0x18c42da88d3117a 0x106c56e45b990ba))))))) (q (q (q (q (q (q (w 0x168c33d843f0ed6 0x328c57783789947 0x19445b94ca3921a 0x175c6538b9e995b) (w 0x2dcc328865f0d06 0x2afc3414ca78d46 0x329c48985d916d6 0x1f1432b4abf8d46)) (q (w 0x317c5a986830a2e 0x23dc65189130bb2 0x2b843d687cf157e 0x1a8c43f890b12de) (w 0xac31885b50652 0x326c1738abf830a 0x217446988bd0b72 0x1d3c24045b99852))) (q (q (w 0x18f432086e50ca6 0x1edc10881190242 0x1a8c5938a7b0a86 0x58c1b2474f8652) (w 0x25bc2a18a5b0e2e 0x317e00b82d282c7 0x84408c8281019e 0x150c3a787070426)) (q (w 0x242c015869d14f6 0xa3419486a310fe 0x324c17482e70e9f 0x1f4461485b9122a) (w 0x16e642e88d3117a 0x24244dd81210a85 0x2b4c24e47d190ba 0xd4c2dc4ad38c9e)))) (q (q (q (w 0x4bc54c45b98696 0x326e21089989853 0x1c7c651c02b0d39 0x33c3554ca786ce) (w 0x9441738bd8995f 0x1a8c5708a0104aa 0x83c1264bd98652 0xc6465cc1d1196b)) (q (w 0x1c5c4ed89750596 0x207c06282eb181a 0xcc412e49db917a 0x2f6455f86f9121e) (w 0x46408e86f30dc6 0x150c11182e905ce 0x239c5708a7b1402 0x1a8c45e887f1216))) (q (q (w 0x150431888d30652 0x61442e85b9050a 0x1bca12ec85d11a6 0x324c17482e70e9e) (w 0x22f442e825d122a 0xd4c46985b9050a 0x541e1872284bb 0x104401b84b3010e)) (q (w 0x51c0b585570d0a 0x1afc4d887cf0292 0xc6c38889750da2 0x150419781130a3e) (w 0x144438040878d42 0x51e35085410242 0x220212ec34b04b9 0x2c8a198c3410686))))) (q (q (q (q (w 0x30945fe44118b4e 0x303a259c5fd0d2e 0x245c19882070406 0xb0618182c08b73) (w 0x1a52371c2e513e1 0x11445ee46f38cb6 0x14ac2dc86f28df3 0x1c5c36a88711212)) (q (w 0xbac48b86a906d2 0xc4452d45b9849e 0x29ee01780808e9f 0x2afe01586a913b1) (w 0x1b8c4698bd98642 0x1934238878a981f 0x324c3448b469927 0x24244dd81210d52))) (q (q (w 0x303c379850b0a56 0x97448b885d11a6 0x22f42dc885c9377 0x257e354895e8b73) (w 0x324e1938c0f8056 0x276265dc5130f29 0x234c354802b0dc6 0x245c41f88d3064e)) (q (w 0x1962371c9bb04ba 0x1bb435949bb8952 0x33c01d86aa8ddb 0x4844388b4b0192) (w 0x1ff422c841c997b 0x220413282631226 0x199c34b85d7047a 0xba43598cbd1882)))) (q (q (q (w 0x1a7435f871f06d2 0x239c01586a914a2 0xa3448b887f1216 0x93c09f88bd122a) (w 0x234c19183250642 0x93c4af885d083b 0x58a440c02b11a6 0x245414688d31982)) (q (w 0x58e46986a9117a 0x150c3db81111911 0x194435487d1164e 0xa3442e88d302c6) (w 0x58e01588bd122a 0xba412681d10599 0x32f45a586b3041e 0x1c1c3f286bf0242))) (q (q (w 0xba450c47d18d3a 0xec126828103a2 0x2d2c06480cf041e 0x242428181110dbe) (w 0x18f431f84710fa2 0x2c9c34e87b70e0e 0xa3443f890b11ce 0x1a5432886a9122a)) (q (w 0x58c19083250646 0x245c45e802b1102 0x1b8c42e88d304ba 0x22060158b268fa3) (w 0x44c4afc31b0e1e 0x22f448a828d10ba 0x1aa4620c8d3064e 0x1b8c46987d1107e)))))) (q (q (q (q (q (w 0xad415b86948fa3 0x1a5410583309913 0x97448b81630cb6 0x1a541208ab882c7) (w 0x20fc620865b16ae 0x9743e8891702c6 0xed20b1c8d30d52 0x5640ae8699033e)) (q (w 0x29404d81c9056e 0xa86150829d0016 0x5740cf82430769 0x2c052809b02b2) (w 0x1a5c322829f07a2 0xc9c41f82a10d2a 0x245c3e881630642 0x245204dc8d304ba))) (q (q (w 0x22f4142828d0dc6 0x93c53c836082c7 0x207c175885d018a 0x1aa44ed42a1917a) (w 0x5da150c85d0542 0x321a198c1130fce 0x16e420e43618ca2 0x20fc40f885d018a)) (q (w 0xed646982a1064e 0xa8419086f3122d 0x9740b1809b11a6 0x16e65ed8b1a883b) (w 0x83c48781e30499 0x244418f89af0ab6 0xfdc1fa8111025e 0x242409d850309fe)))) (q (q (q (w 0x11c42dc885d10e2 0x1a54328863d0c7e 0x1c3c3db88711212 0x2fe438286ff0d7e) (w 0x20fc1da841d122a 0xbac1508321064e 0x22f404d881f018a 0x2174469825d122e)) (q (w 0x101c391409b82c6 0x33c01e813b894e 0x256427985570192 0x1afc38989b110e2) (w 0x484354831b0e22 0x14ac5fe8909077a 0x243448588e70056 0xa86285885d10fe))) (q (q (w 0x1aaa1dac1131345 0x2c1c06480cf006e 0x1afc0a4822b0d66 0xb9c18d87110da2) (w 0x239c1b3836505d2 0x234c45e887f1216 0xed435481130a16 0x234c45e82a1107e)) (q (w 0x4ea01bc02b10ba 0x155c06480cf0076 0x5ac18f895909e6 0x1b544ba89bf1362) (w 0x4ee09087170e3a 0xf418f89c312b1 0x32406786ab0076 0x13920a4c12102d6))))) (q (q (q (q (w 0x1b5c4fc84f308ee 0x1cbc4f889150292 0xb9417486b3037a 0x22f443f890b11ce) (w 0x234c09083bd01f2 0x67c2348a7a8457 0x95412b87fd1226 0x242c47381490d66)) (q (w 0x116a0a4c24f10fe 0x1d2410a825507b6 0x1b9c37a81bd16a6 0x129c20387350e5a) (w 0x256427985570086 0x1c3c4fc8777063e 0xda40a486d70daa 0x484354813b0456))) (q (q (w 0x14ac5fe8909077a 0xc941938323107e 0x243448588e7006e 0x217446988bd10fe) (w 0x2faa01bc02b0a16 0x13cc1658325094e 0x303444f8369080e 0x4ec38089f90d76)) (q (w 0x1f1c35486d70db2 0x24241de812110e2 0x242c473852b17fa 0xbac285887f121a) (w 0x20fc19383308087 0xdc40f80c50086 0x22f40b1809b0056 0x2174469825d122e)))) (q (q (q (w 0xd4c469885d030a 0x16b42c98c24806f 0x256c26c843e8087 0x4ee2898caa8137) (w 0x168201bc34b006d 0x5262c085850782 0x320201bc0371149 0x32465741638232)) (q (w 0x9762ae85808457 0xde2150c5fb0711 0x26ec32042cb8cca 0x1f140e783318c7a) (w 0xed635986b90dd2 0x1a521e0c561147d 0x2a414d441d93ce 0x1366330869488ef))) (q (q (w 0x21722d0c5ef0c55 0x1aa450045b9818a 0x175402583ba8c8b 0x1b661ed89588da3) (w 0x1b8e373876309c9 0x1ba6118823d0ba1 0x18ac31685ff1989 0x79623381e48bff)) (q (w 0x112c21a46ff8bfe 0x1ce439683e7071e 0xdc1a788a4871f 0x10d60158ae087cf) (w 0x1c1615e82b90d25 0x1cca388c55b0c81 0xbc085472f989a 0x17b620585ec8217)))))))) (q (q (q (q (q (q (q (w 0x1d262d284690c59 0x522303c6670c0d 0x16bc46447d18f2e 0xdd426547e7841a) (w 0x9541b447fd86e2 0x2c643d5481f85d2 0x194483483f81a6 0x21fe288868490bb)) (q (w 0x19da44fc2e70d65 0x22961c485b18b62 0x22f61208239173d 0x202242ec85d1019) (w 0x243658987fb089a 0x18b23efc5110fbd 0x243e23285af04ee 0x130406280c71021))) (q (q (w 0x25d60068c069223 0x199c4d1c3030ce5 0x1c4c26284f2935f 0x1a2a4ddc7e50dbe) (w 0x14744bc468b9266 0x17424bcc4dd09b6 0x14443ff49db87f6 0x2ea44364a01901a)) (q (w 0x29ee1db84d494f3 0x146628e85190e59 0xdd44748a9511dd 0x2ae635488d28a3b) (w 0xbba4ddc1211375 0xa142a14b138e12 0x2c6e2d186769633 0x242648480d3117d)))) (q (q (q (w 0x1a04342840f1789 0x2f1618185709753 0x13d25e1c2711785 0x2c9c65589f9080e) (w 0x15c0ad4bdb8a1e 0x301e1908c2e97d7 0x2f0a617c33318c5 0x1440df4bc388ca)) (q (w 0x3206017807a9883 0x2faa643c05902ad 0x2640f04beb8686 0x2dc0ab4caf8856) (w 0x2d40824cbd8a4a 0x2d41a08158997f 0x169e2d3862c9983 0x35a17cc2f90de1))) (q (q (w 0xd0c5a340d78d92 0x2d408446c98bee 0x33161e28b408de3 0x56a664c05300f5) (w 0xa342a14caf995e 0x334656888c8999b 0x1fae0c681930fd5 0x54e27a815309e5)) (q (w 0x3356181865f0ce5 0x1ad266bc3930b09 0x17644814cd98076 0x16ac3384cdb9202) (w 0x3c3ba4cdd8616 0x20f266fc00d0012 0x11e43204ce1831a 0x6345b64ce3851a))))) (q (q (q (q (w 0x15c1224b6d8d52 0x33960958780848b 0x339e4a18511123d 0x8fe1a3823f02ad) (w 0x1daa675c1250d69 0x48c6754ced85ee 0xe2c5ef8a728247 0x229658e88a497bf)) (q (w 0x141a36ec6dd05e1 0x11d4391450788e2 0x33ae0bd883888eb 0x13da677c5fb0ed5) (w 0x25d208fc11f07c2 0x33c610383e18462 0x33ce428800f15a5 0x10aa569c85115a5))) (q (q (w 0x21b2037c07700de 0x5ec5834b7796ee 0x20a40c888de99eb 0x6140bf881a99ef) (w 0x6140c8881099f3 0x3c2b88ad299f7 0x34004888495a7 0x5ec4074cfd801e)) (q (w 0x61c417480f82fe 0x337a0c3c80f1022 0x246c67e480f925e 0xab411b8c2c9237) (w 0x20b426f8916925f 0x60c0c78810922f 0x1fb40bf87e899bf 0x336c3434cdf99be)))) (q (q (q (w 0x9b41b74cfd920e 0x21444f94cff8342 0x6860d0807e9a03 0x249267fc33b19fd) (w 0x106c3154d038242 0x341e20f85309a0b 0x2f56006800917a9 0x2a121f2c33d07c9)) (q (w 0x21c44204a85805a 0x17645944841960e 0x34260db85d49653 0xe0c1f78bb118ed) (w 0x20a426f89129a17 0x343e54b89209a1b 0x1814301842118b1 0x18161218bce8c07))) (q (q (w 0x30e2121c2430851 0xb0c4884429835a 0x2cde2a28b369223 0x33d25e7c53b1975) (w 0x151c08f4c398a82 0xe061c083d6823f 0x17a21ebc56b0b3d 0x15b42f545478ada)) (q (w 0x15062a087008b3f 0x2752043c17b010d 0x72c2ff45e98362 0x17fe0e586fe8bd7) (w 0x12ca37fc6a10fbd 0x1a8443f44b38396 0x69e2a281a68e03 0x17fa3efc69f1701)))))) (q (q (q (q (q (w 0x14ec37f45ff84e2 0x12ce1a184b28a77 0x54a37fcc4d1a15 0x14fc1c741538a8a) (w 0x14fe1bf8b86871f 0x21922a2c23712e9 0x1ff4473487f97ee 0x2e061208bc893ab)) (q (w 0x2e1e42281171239 0x725fbc0651019 0x1944024cbb869e 0x342e032890299eb) (w 0x69a688c49309fd 0x45c2898ad11382 0x34560db8bc89a27 0x345e67c8cfb10ad))) (q (q (w 0x19320c7c18f0fed 0x13c21f4d198976 0x223447785e29a37 0x31d60cf8c748bc7) (w 0x206a68ecb2511f1 0x33ac42b4d1f831e 0x318610d8c6099d7 0x552690c4890c99)) (q (w 0x6144174d23833e 0x216a675cceb031a 0x140a692c8d1030a 0x6144324d278a56) (w 0x61438a4d2991b6 0x5466c4d2b939a 0xa945ee4cd9837a 0x2f6c2a18455094e)))) (q (q (q (w 0x45c09d8bcf06ca 0x25bc38b832716da 0x2b6a09dc7e50e26 0x1f3c57083290a22) (w 0x2f8c279454392de 0x27da56dc7e50e26 0x2f456d4ae180d2 0xdfc5d94adb8dbe)) (q (w 0x6cc3204bb38942 0x11e43884bcf8362 0x2ece5d984d28e23 0x11025a6c3d31699) (w 0x2b5c4684bdd86f2 0x10e61bc843895af 0x2f8e471851f1071 0x172696c3530039))) (q (q (w 0xae41a2405d8352 0x294053864e9a5f 0x64c0c887e89a63 0x34ce0c28a868fd3) (w 0x34d6098812f1a55 0x1fda69bcacb0a61 0x62e3f588390316 0x1fae431818511b1)) (q (w 0x348223ac47d08e9 0x125c32746618cc2 0x2acc27f48638532 0x34861f884fe9567) (w 0x15ce2b985750c4d 0x284269cc3cb076d 0xeb414980ef0376 0x34866908aec8527))))) (q (q (q (q (w 0x34ee57683fb09fd 0x2592048c0910abd 0x28124b2c00b013e 0x24442dc4d3d8696) (w 0x117e22f8ac68b73 0x25a22f1c5d90bc5 0x6fc68a4d3f81ce 0x8ec02f4d158376)) (q (w 0x252a02fc07b0102 0x2b143254887910e 0x110a562c6730416 0xf242674d418806) (w 0xd8e35e83629a87 0x13b646684ed1191 0x250c48381a71249 0xff620c83fc8d7b))) (q (q (w 0x247a582cb05034d 0x1943ff4d0f9a1e 0x351e0158b251a8b 0x217c42d8a9510cd) (w 0xac6a38d1c9a93 0x2d7e0158b5e9a3b 0x11c43b4c8710ed2 0xca454b4d47817a)) (q (w 0x201c22781289a97 0x341a094ca9511ba 0x2b3c2ab4d078a7e 0x66601581750332) (w 0x237256dc12115b5 0x61446a4d4d830a 0x23440c987fa9a9f 0x64c54b88089aa3)))) (q (q (q (w 0x64c46a4d538652 0x64c4034d558ffe 0x353e6a7885e9aaf 0x28126accd4d10cd) (w 0xc4c54b4d5b84d6 0x1c4c3e785c1034e 0x1d943f2896f0f3e 0x357601585d90d3e)) (q (w 0x343a4e8c9d111a9 0x21a2687c8d50652 0x288a36cc9210db2 0x45c511c02b1632) (w 0x215c03287f69633 0x34b60158d2c9abf 0x35861be837f0a61 0x2a526b1c65f16e5))) (q (q (w 0x25f44684d6588e2 0x1db4127871f0252 0x35242128b5f0c56 0x2d5456584710a62) (w 0x2b3c6b08b510ac6 0x142c69689970ae6 0x113c65541299a0e 0x142c09488f90ffe)) (q (w 0xac6968997159e 0x341e6af88d08253 0x14c26a4c1211445 0x32ea6afc41f15de) (w 0x356c3154d678056 0x2b2c298841f084a 0x34b4285896d0ac6 0x2c124b6c02b0252))))))) (q (q (q (w 0x215c46e8b058242 0x142c4b688d511a2 0x25b60158acf1a5a 0x142c31585d71689) (w 0x2d161358d5f0056 0xd540728d6509a5 0x142c4338d17168a 0x25b46928129159e)) (q (w 0x14c25a2c3291a5a 0x18ac326841f096a 0x9ac14286510bae 0x7418d86850d0e) (w 0x1db44df86c10f9e 0x142c6a68121034e 0xd523b6c02b159e 0x18ac1358b9516f2))) (q (q (w 0x2b2c298841f084a 0x4a43b68b450ac6 0xca4696896d1a4a 0x349458288568253) (w 0x2b3c28588dd1a5a 0x353c4b681290056 0x34da094cd2d12da 0x10966358561084a)) (w 0x111c225886f1681 0x32ac38f89e9095a 0xac34e8b270a76 0xd3b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,1324114368224616471),(14,1425502),(21,95),(24,9335137965575863779358),(27,14362787926),(32,10551947485560401297439),(33,1139543211708588208),(35,6494024117452704669832),(45,1094492920844198035),(46,36557907971070132391120708948521549968),(47,62871669612204502599942280),(55,71334740848004539675189385),(67,37782621509036969098993693),(68,16980443317),(69,9003105606939157643476),(72,8929264587998345420939),(76,8117414157133615882380),(77,1080985420496978064),(86,1139543208419901470),(87,1139544862318485692),(88,6715331001493094449206),(93,914317596245057682),(96,1012654900665982928595003260938),(98,963870386016215063),(107,118477903405421912725274630),(111,716156463526002742),(116,125908511481958),(119,118210788909194),(121,963870386419859607),(122,1657386792527913033),(125,8633895950355312517174),(133,7416419864085382987921),(138,13651113095330943262770),(143,12765628834200420605963),(145,14942272563556993163270),(148,41875611089516366602826473398706110589),(156,119857371906203),(157,21269940092460287576660512496265986077),(160,16376463417),(162,103916064104594),(163,4612095889976091467798),(164,108816532138533191453835302),(169,57491443542417847953778846112267059206),(177,14351864145615215878150),(179,1139539913509396685),(182,127008023109782),(187,10551960978765486727193),(195,86871888822305),(196,132505111306409),(197,105563586428961),(199,864770297587572761),(204,106394770010267478706061392),(206,6494033124652764766344),(208,7674714826158816501900),(211,12765628834750780792858),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416425255046),(221,124804368777350),(222,14905419600110310195234),(223,95117554827398),(224,99515601338502),(231,194620672491619),(235,132505044304017),(236,1324114368224616454),(237,127008761045161),(238,1040418382992457758),(240,981896329801457810),(242,1085492868750647441),(243,819750800968704134),(244,190769294295066),(245,1035927981128999046),(246,1035927981531652230),(256,9335151509361906786461),(258,7674741838960152158348),(260,13355909257),(261,1999017),(262,819754099772031030),(266,1342130966025822218),(268,423374102792110105),(270,95669055742090),(271,128654404575370),(277,117570471175457090184601610),(282,1900601),(287,5111711971772919535653629929406612),(289,138554573168781),(290,71333560125763489681875089),(301,247607352588871973286095110160),(302,108211921663782136115421222),(311,9335137998562555035821),(314,16980517057),(319,1080969475564880016),(320,29922832695026112912244742),(327,72846525446938669354721487),(329,1040449725315235974),(330,38689869460746878073749542),(333,100067639189650),(334,133053122248883),(335,16443400371),(336,9335137999114659856584),(339,129206509478033),(340,112443752373284640605765714),(342,1094503917571096746),(352,9002857884217955786900),(357,9335156015712192569551),(363,118207903088787),(364,130306088231117),(367,114363102470279),(368,11437373169657520209951),(378,869296444452053046),(379,941365585442832528),(380,6752269527285920612497),(384,1035926881885814886),(387,68915413320611903751454753),(408,112443752373284640605503538),(409,123617277192009961460531234),(410,1049465171444646094),(412,1139540463734718649),(432,1666466566462398514),(433,13614273622888107409456),(438,9003002017000365203609),(444,1085492868750647503),(445,14794739153262386675778),(448,138554707157193),(454,120960977551443),(455,555396320233986056471557229193251877568522),(458,623994928667413969166757707983),(460,1630361895557480459),(461,8412701696994047139994),(462,2068998919981883390543564107759622),(463,15570641049),(465,133051108442199),(466,132505044328583),(469,134156727894197),(472,1094503917570875561),(474,503638508409663170661393010583121042931746),(477,1026941125456904346),(480,1139544312159985846),(486,7121294492848293650486),(488,1094498968359321746),(491,31738066224962816010682402),(494,2028466291749516073564784185065478),(496,1026919682966642856),(497,12175256455500821782538),(498,1139544861915488429),(499,1753174),(501,1135039612953428137),(510,1053963823470985419),(520,9335137998015349260457),(522,936828446482432033),(526,9335151504965135564988),(530,76171292811814381706494158),(532,1819518574713471015),(535,1094503917571203273),(538,68723839205408),(540,8892357580805170086086),(541,1026942225236975816),(542,114363101438023),(548,86871888322587),(559,76171255940843683138216136),(570,19109680895795185690677187267669344262),(571,116010692018355),(576,12470404365078758055954),(577,282280555275775397087943393298),(578,12470512453668838203410),(599,14020102025498287898653),(601,1139543208688459933),(616,968389381894381715),(620,1139544311153205436),(628,15503532185),(629,1094495120404373705),(630,5111761486349040004923325881384992),(643,990912328102002771),(650,118211594494136),(652,15052993575241854238749),(654,8634058081589755764803),(666,138553297944732),(667,133605361377430),(669,68727262109756),(670,69823804979453883109982342),(671,117112015798416),(672,38689020788883260604366870),(673,38690238422645002025312288),(674,1067478468093370536),(675,277331515939561726010775109666),(676,284758551638698843234070356047),(677,12618090908207934595091),(678,31243321878943707634555287773012210295862385197087),(686,194621209395299),(687,16242262243),(689,15705358563),(690,16242229475),(691,1441220604597829680),(696,124806650757288),(697,16175112400),(713,139104127615197),(717,9335146994218279608473),(719,307042076882487431396084695084),(720,1139543212648169648),(723,1085494517749383337),(728,13490389161),(729,1080992019110232232),(732,7896026205551489114135),(745,1062978719843696715),(753,579393721486876025016562384936),(756,247607957162471252242194317318),(757,1085484072388919469),(758,13429788193594314154028),(764,86871082803233),(767,132505379643537),(769,9298240007368015610001),(770,130302598029450),(771,9335133493863080435884),(772,76171219020335037466517712),(773,1135039063399170220),(775,76171219020332837369405644),(783,576512433376804890),(791,127008761307337),(793,16980050101),(795,940873120095320660024565923891),(796,132505849684173),(802,35738154893343),(803,1139539913106628796),(811,1675403390463148084),(812,1675407238955171892),(816,1139544310817661106),(821,1135041812513841332),(837,1089970077414260850),(845,1053962173465280650),(846,21270183516037248033844987592861777952),(853,14351864145614343323654),(854,1035945575932575878),(855,14499438098204019736582),(856,14647012050793696149510),(857,14315123789751604543522),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,3449143),(862,856730678146176996341057290266),(863,3514655),(864,3547451),(865,8412710709691397300424),(867,1067478470241165512),(868,1139544312159510685),(870,3318043),(871,599232500292500700848365093064),(872,71032804635591001771688075),(873,118211392749703),(874,3383583),(876,856727050778152074438997934159),(878,247607352773352924822072737816),(879,4722789838828884672534),(880,14499591230488700059682),(881,30226318708690562383888408),(882,14794739135668052885538),(883,14499591248083033849922),(884,129206173704365),(885,990912324880752787),(886,10884029392041627942946),(888,6789217058629136621718),(889,139104530170044),(891,133605361377415),(892,18777373889420711876228171802628988962),(893,1400676665629884486),(894,16376144055),(895,76171255918323485374070989),(896,1711436585662898236),(897,4612194984016132948048),(898,139104060121269),(899,3547447),(902,127008023134415),(903,3416379),(904,111829881547431942942285874),(905,3514715),(906,711649014735487006),(909,114852675792886373519163437),(911,3547457),(912,1085495067438088337),(913,2028448957264014187361744988487686),(914,3219787),(915,14647165200672710262850),(916,3318099),(917,1139544312226996437),(918,15052993570294320398402),(919,626470506366955874569567297736),(920,13208805619304965660770),(921,9335115476168116633800),(922,14942313105852063088706),(923,12212194965348715659298),(925,73450914556265487358607560),(926,1022603456381915942991790989386),(929,8707921672962785788108),(930,3514703),(931,1581110),(932,1085494517279621265),(934,3187027),(935,38689094490304358272688150),(936,1035908187906162790),(938,76473413581748347780825288),(940,14020354228727828938812),(942,3514711),(944,1085485721589465289),(946,233104854622302),(947,70121940730183292480176150),(948,3394610782210772688918),(949,132506990731472),(952,2515266406971510306941989988876316),(954,1080944184179867760),(956,8929215044004330725581),(957,562999986569347103),(958,702641815480746012),(960,1053922586415644778),(963,1135040162575450333),(964,990912328974876819),(965,4722789871818260496410),(966,1414193508939915290),(967,2941275),(968,4665429634943430185911639445045382),(970,12765570287955625000989),(972,1094498968963571890),(973,3416427),(975,3481963),(977,761196308224721041),(978,1085494518957662409),(979,116009685147786),(981,10551929453568162258970),(984,1080977172481056822),(985,100949254004974105169363023),(987,3416435),(988,35063092006408789468790858),(995,3394610777812726177814),(996,12322934004626561294410),(997,1090000867430719627),(998,819740897712529435),(1000,123323641973908741550309414),(1001,2842959),(1002,7121262966551994310710),(1005,1612413468148555846),(1006,101717040849042),(1007,4612194984015461744688),(1008,1080959577744744497),(1009,118211795427475),(1010,28723642462),(1011,8597002492448422625334),(1012,83572547919905),(1013,125906967576609),(1016,6789217058629136621704),(1017,37783101309046965024325649),(1022,1540282755446235158),(1031,1080962878159519856),(1034,132506655146150),(1035,10671554584),(1039,96718788228417418722279441),(1045,927841588460568607),(1049,101716839293074),(1050,15089733908563597942790),(1055,26296202859679909463449626),(1056,86446239585475344420036630),(1064,1026919683100868776),(1065,815239504021627016),(1070,1135020365459718175),(1073,1094498968694874259),(1079,114859759342597481028821024),(1080,1288079523354763286),(1082,819735405792378934),(1084,1666447868322136114),(1086,927840490828922958),(1087,8486430102296889712670),(1088,3408000),(1090,981864992377716826),(1091,73450766964291902170104012),(1093,8966135553749580955794),(1095,121509995208909),(1097,11806492703664302719005),(1099,1089990971021189321),(1101,1135006073687965820),(1103,960671696029278924051612762146),(1106,76473413563733948197437609),(1107,128107534688406),(1108,139102516641949),(1109,134706416558269),(1110,1139543210634641553),(1111,1044962120431968431),(1112,6678437513345541177480),(1114,100067302621214),(1118,132506654843053),(1156,8043744286519219970071),(1158,131955220938833),(1159,132505044066449),(1160,711652309847171095),(1163,138552827641980),(1165,981883686357368922),(1171,11437373169657520111647),(1173,1053941280395296874),(1175,1094503917571096749),(1189,133605361377478),(1190,100059853537310),(1191,100059182276625),(1192,1504246261309063238),(1193,1504264403250921542),(1194,196819561537603),(1195,196819561537571),(1196,1558296054712582175),(1197,13893189833),(1198,2629919),(1199,70372771119130),(1200,1558314196654440474),(1201,113813212446865),(1202,579422437386256546727319494803),(1203,1094503917638443206),(1204,133605092409491),(1205,1035947767907999771),(1207,27717009502),(1208,262466865186225991416331452422),(1209,32039412254177977467813894),(1210,1026919682631098536),(1211,1080950781651853342),(1212,2028471243509045904173143140089885),(1213,3481959),(1214,1441220604597764128),(1215,1058466873409683663),(1216,968389932254576791),(1217,1414199006162493482),(1218,8634112159971199967296),(1219,113813212455110),(1220,1026937277300465809),(1221,8412670174545636294795),(1222,3547423),(1223,10551947485561072574495),(1224,1080949679992610877),(1225,1085496717980852429),(1226,118210788794503),(1227,105563720646689),(1228,129207314809039),(1229,118211527385238),(1230,9335151499467107565724),(1231,1085489020191482032),(1232,139104596893867),(1233,16376045721),(1234,1139543212648366288),(1235,139104530088114),(1236,4612172458869559394333),(1237,16376537289),(1238,720663362091008139),(1239,16980025497),(1240,3514721),(1241,120960977551507),(1242,8634058125577939419274),(1243,3481935),(1244,105563720523806),(1245,38689094629935190322184223),(1246,13892198475),(1248,2892123),(1249,2842939),(1250,2580767),(1251,119859653386330),(1252,3121499),(1253,1134987379708313724),(1254,864771402066083904),(1255,28186771550),(1256,981890282084319265),(1257,13023977812529401692192),(1258,1540348726613663766),(1259,7822338331537795268742),(1260,4722789856972772933664),(1261,1062978719373934731),(1262,2629943),(1263,16980418780),(1264,3449175),(1265,2810143),(1266,2547999),(1267,1139536064883155144),(1268,3416445),(1269,869282699281596552),(1270,14315123807345938333762),(1271,16980418748),(1272,16980533432),(1273,139104530219186),(1274,1094504467595583658),(1275,2028466290842674116885172300431366),(1276,3416411),(1277,1139544860908757149),(1278,118211460325577),(1279,16980533480),(1280,1135026962529230864),(1281,132502963200081),(1282,13825851550),(1283,990912328639307915),(1284,138548934615101),(1285,1089956879381569597),(1286,1058470170803421322),(1287,13651113095329869389879),(1288,1040455773166624934),(1289,1878064824006098994),(1290,8633787858466026315806),(1291,8929278060856559296542),(1292,1396179110161997862),(1293,8634058074443668545626),(1294,1049465171377447046),(1295,16309330130),(1296,8670987641972487217325),(1297,73446966471072129072201754),(1298,132505111175335),(1299,1876152),(1300,3481969),(1301,1414199006833557530),(1302,129206173802669),(1303,132506990543049),(1304,131955691233424),(1305,120410080493651),(1306,3449203),(1307,118211460325511),(1308,7084382987553988771984),(1309,1094507216374653102),(1310,134156727894198),(1311,139104530219190),(1312,7674750867052342616200),(1313,1085494518957662415),(1314,1135037413930401964),(1315,129207784546474),(1316,138554707345620),(1317,2028404384168011861222355525255174),(1318,8560329705974331457736),(1319,114363102060679),(1320,28723126303),(1321,132506990534857),(1322,927828395126538267),(1323,1058466323385409671),(1324,927847084743835709),(1325,4722789852024635015190),(1326,1080950782457413659),(1327,129206509420683),(1328,129207784136843),(1329,139102986313901),(1330,129207314800838),(1331,8892393606303452627088),(1332,1139543212648317098),(1333,1085496717980590253),(1334,174),(1335,1139544862318485724),(1336,13577366650333306880080),(1337,1657386792527921231),(1338,1666395090623021111),(1339,9335079442422691348680),(1340,1135026963468754974),(1341,69521167673662057521266822),(1342,810742502202261534),(1343,139104060407989),(1344,139104597278829),(1345,1103514963975757970),(1346,7121204408760111603852),(1347,864790096045736000),(1348,1414166020477935645),(1349,13355960682153647882282),(1350,1049465169229701254),(1351,1135037413930442924),(1352,132505110683753),(1353,132506722107441),(1354,4722848418613416312911),(1355,14020088508102268911676),(1356,1058466323049865370),(1357,1139543210836074669),(1358,127007486197895),(1359,1085496716369977517),(1360,127007553347785),(1361,118211393167510),(1362,1094495120404332698),(1363,76171219020335037667475627),(1364,3449191),(1365,127008023109834),(1366,864776898751234109),(1367,544755278406032920444406988938),(1368,1914089222441615402),(1369,8117553798962191409359),(1370,62871780391747587306209334),(1371,8523413693231168536710),(1372,117660630130774),(1373,114363102093451),(1374,1103511116020621519),(1375,35738154893344),(1376,1507433),(1377,860217),(1378,9003105606937412550808),(1379,1099010265910640840),(1380,138554707419337),(1381,133605831188693),(1382,1094503917571063974),(1383,16913006721),(1384,1585329197416046624),(1385,73450656238788712510881960),(1386,1094498968963555482),(1387,8486466157489234174016),(1388,120410617782426),(1389,64984485594158136400543775),(1390,9298244509318241714380),(1391,8523422699330979070151),(1392,2028466290842674116885172300537874),(1393,68725584314442),(1394,1094503917638443174),(1395,127007620407462),(1396,995415378779332754),(1397,157783945461786),(1398,8634067138824709456076),(1399,133606837903573),(1400,139104597278893),(1401,916185041101089603360561643547),(1402,2596457946921700691196017059119164),(1403,73752592532275843088703636),(1404,1139539913509036205),(1405,13356005721448725102666),(1406,132506654998704),(1407,16617114724944771795730637837180223498),(1408,28455207006),(1409,1099011915513651385),(1411,10551960966121103007766),(1412,564565645462391544464620978314),(1413,76473524293737987429793992),(1414,9335079442422691332250),(1415,1044962122311327951),(1416,96218676338727),(1417,14462504088657352523800),(1418,1139539913509298381),(1419,63140926257732239568896316734377099330),(1420,73446966471072129072201757),(1421,16175128760),(1422,139104328925397),(1423,138553096110173),(1424,7453250304037310570635),(1425,1139543212648366256),(1426,4722789871264544841750),(1427,27918336094),(1428,38690238436166247341867100),(1429,15200693646216236204092),(1430,133605831123154),(1431,12507189738243388162054),(1432,14430126215),(1433,98967724851368),(1434,134156593766609),(1435,12322906976431257542726),(1436,995415378108162204),(1437,8634062630277010899082),(1438,1612422813930242118),(1439,8633787863964255625246),(1440,35365286459720864111280180),(1441,17780452892580513814275791073520713762),(1443,139104530301116),(1444,8486321992267675230262),(1445,576512432705716250),(1446,113812741693515),(1447,53199082463666751790989448),(1448,76171219020334487710703824),(1449,123616834470152191827386402),(1450,1035946125889749192),(1451,139104530301148),(1452,12802616899589953421344),(1453,316941063208429076373775589407),(1454,13577380161132188786736),(1455,1558296054712647711),(1456,1040455772629491847),(1457,1896072624640639046),(1458,1139544860908855453),(1459,139103791669429),(1460,7933045807683017572498),(1461,13577366650333239771215),(1462,51681408974877),(1463,127558852821161),(1464,15503999145),(1465,16376537319),(1466,23576488605835282576654342),(1467,1134993977985957921),(1469,129206576603275),(1470,9335115476167445512380),(1471,86871888846983),(1472,76171182140359338062487722),(1473,990912328102027403),(1474,129206576603341),(1475,1035947771532460059),(1476,7674566194725924208775),(1477,1085497268139139241),(1478,132506923425997),(1479,13208386729564038815782),(1480,1058471271456170138),(1481,8892389114798990287048),(1482,8892141388778314014750),(1483,4722888963654916227154),(1484,7416311777694326096017),(1485,1139543212648267957),(1486,128106460790951),(1487,132506990731440),(1488,981899631557959818),(1489,16175112368),(1490,8486466158589753491595),(1491,579425459663930110651060027592),(1492,4237315833064222388369022851401518292576829506),(1493,16308953269),(1494,1139531666299707580),(1495,1914091969341636678),(1496,9298240006267967611082),(1497,599232500292500697545736077446),(1498,76171182131347190535807180),(1499,8486466158037581258886),(1500,14430027799),(1501,1666466560019808338),(1502,133605831139541),(1503,864776894657339417),(1504,76473450479738995181469900),(1505,8892262983769364078737),(1506,1022418831782772889),(1507,129207314800841),(1508,9298240006267967209642),(1509,13355924648408021327914),(1510,129207314800711),(1511,203417369329699),(1512,13651113095330339184727),(1513,995415928602190022),(1514,1026919682631073959),(1515,9335151511563212128460),(1516,103908211359776),(1517,4722789871267564748826),(1518,1085492868750631110),(1519,111229698818183583326920775),(1520,127008761372873),(1521,1135012669683376192),(1522,1507445),(1523,958521),(1524,11806492736650255728672),(1525,76472675437228434505547921),(1526,316946806048744554688024018976),(1527,16980287672),(1528,14027399352),(1529,1878064824006230066),(1530,1062978719844114637),(1531,1134986279256711199),(1532,1396179110161997846),(1533,118211594150041),(1534,1139536064882999453),(1535,9335147005764158841032),(1536,8892393620597372199057),(1537,1094495120404078731),(1538,277328793864097631546246447120),(1539,6973666467371308032032),(1540,13893156939),(1541,16174743721),(1542,96718788228420168440864793),(1543,35738154827808),(1544,1089990971021230278),(1545,1089998118048161993),(1546,119857236664347),(1547,1666456664482406450),(1548,127008022913159),(1549,118210789040281),(1550,127008023060630),(1551,8892371099298955641000),(1552,8966203116541158547657),(1553,132506990485703),(1554,132506990485680),(1555,118210788843673),(1556,8670956118424497135763),(1557,968361891486449817),(1558,1094504467595583690),(1559,2535548816574497813508442351271970),(1560,1139544311555875029),(1561,76473450488742895968469198),(1562,12322848430735546228806),(1563,67963555842068352477073370509482319890),(1564,157232243384342),(1565,833265447470293131),(1566,1058466873409249419),(1567,134703060787329),(1568,61057137229684885674885254),(1569,16980443349),(1570,229),(1571,1103507267192979656),(1572,916177787583101432530488442964),(1573,15570837657),(1574,1085496717980950733),(1575,8855301948225745174700),(1576,6775141880085588885621298107613254),(1577,7674768884197953249416),(1578,100067639189643),(1579,1630361895557636173),(1580,1067467472507240593),(1581,14942425704639981224002),(1582,2373324208112046637570628149190690),(1583,1396146124410241031),(1584,1058470171944280203),(1585,15053106169082238533698),(1586,8966104026352293486731),(1587,1414224299627569205),(1588,127008761258150),(1590,127008022642823),(1591,9335137998014275797193),(1592,5132051339918259620950751416254652),(1593,15200693613226860347424),(1594,56825306493165181198278795),(1595,8929215044004330766538),(1596,11585046229479498154034),(1597,1914089222441812010),(1598,1058466873409659027),(1599,130306826453197),(1600,7674750846159474008204),(1601,1089990971021205705),(1602,14429085719),(1603,66498483964537087903039633),(1604,139102986346675),(1605,120960977158219),(1606,599233709292125307270466224332),(1607,68723839221802),(1608,134156593717432),(1609,35737349390365),(1610,1026942225773822109),(1611,1139540462862180509),(1612,4612194984015730294826),(1613,1067482319001608397),(1614,15570763893),(1615,15570214969),(1616,262473513392650549699564290058),(1617,3539072),(1618,127008022716551),(1619,576496490458251296),(1620,139104396075177),(1621,576512435524599840),(1622,16175128693),(1623,39216688545572550453213172169052496012),(1624,1085496717511073962),(1625,3724368744495445259213762556098501381221564482),(1626,96768768655403),(1627,134156593209497),(1628,96768767647783),(1629,1499230),(1630,66196547657538609962229900),(1631,55617266144289887205113992),(1632,76472675473257231524511897),(1633,114859759356126423664828448),(1634,289712427452832603640900894772),(1635,1085496718383489169),(1636,7674566196924947456136),(1637,1139539913106604205),(1638,4722884448507866308634),(1639,9298249016766092837085),(1640,106394327382948462977269792),(1641,1139539913106366621),(1642,16308936857),(1643,13208332681419566997542),(1644,2028404384168011874736454016098322),(1645,8855491110951476633678),(1646,134155922120857),(1647,86871620321313),(1648,927827290380312609),(1649,13651108582384393183287),(1650,70728027219221609805037674),(1651,1135035763588415581),(1652,1035946125621264467),(1653,105563720744993),(1654,72846488535428975929393296),(1655,1139543212379734221),(1656,1049464069583937707),(1657,601707776203323071159241900200),(1658,1035907085978165279),(1659,1080969473886650401),(1660,105563317084191),(1661,86871619674145),(1662,7707939643711617773674649356976188),(1663,869295894763380881),(1664,76473524235190090077667496),(1665,1135026961186545691),(1666,1085481873164558512),(1667,927847086958968896),(1668,8670987639219748421766),(1669,1080977167783026705),(1670,131955757875312),(1671,940906974040124003450159333466),(1672,1094495670428688586),(1673,4169446095851568234525),(1674,9298240006262598221958),(1675,105563720712225),(1676,1094496219781808306),(1677,114363102224523),(1678,65894057876144375590019094),(1679,864774701003046945),(1680,8634067138824709456011),(1681,56825306493165181198278796),(1682,927847086958428193),(1683,1139531116342124698),(1684,1035933478015516705),(1685,7084261373319203307553),(1686,159),(1687,864795044720509084),(1688,133605830647955),(1689,7084360466806669058079),(1690,66195772885280314973274145),(1692,1049465170840576134),(1693,8117553796213143863435),(1694,13826007198),(1695,133605092483219),(1696,8634058125027982229642),(1697,118211594559689),(1698,981863889644412959),(1699,7785206093232805773343),(1700,73446966471072129072201759),(1701,14020088508102268911681),(1703,981890282486972449),(1704,927847086018904097),(1705,940906970719291188685635592225),(1706,981890281547448353),(1707,1053921484755968033),(1708,1053947876525031457),(1710,37783101309053563839307850),(1711,76171292838835979470717137),(1712,138553297944777),(1713,133606837903541),(1715,183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2377796 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac2d785f314f9 0x1a7442d476d8c5a 0xca4318850b10b2 0x12d45aa496d959e) (w 0x142c6a4896c937f 0x25b61948acf1a5a 0x9ac5ca8bab06a9 0x85c0e8824c960b)) (q (w 0x16642ac8a7d0b02 0x19bc1058a3d0606 0x14ec55486510ce6 0x1094432834f139e) (w 0x107c3b64b458056 0xd5425a8bab0a62 0x345c5828b4516aa 0x4a42128acf1ac2))) (q (q (w 0x34b44b689970652 0x2b3c28583291a92 0x27e421889588edb 0x27e46748b5e92db) (w 0x10946b0850b164e 0x34b43b688570056 0x1d62094c129159e 0x2c9c32289e905ca)) (q (w 0x107c4cf47598056 0x235419487588edb 0x34b4285812910be 0x7a45af4129959e) (w 0x357c5a841e98242 0x267e1a5801c8eb3 0x34b469e4b058056 0x1ba43b641298252)))) (q (q (q (w 0x28453d4b458832 0x9e40d04a7b800e 0x32aa0d0c427083e 0x21b44928b2712da) (w 0x2b3c47181850056 0x34b443689070a16 0x29ec3ee42798252 0x14c40d08bf692db)) (q (w 0x14d43ac85631596 0x19ca3acc907126e 0x12ec32686fd12da 0x68442e46fd896a) (w 0x1d6421286fd0a62 0x34b4094886d04f2 0x33f2094c5351ac2 0x23720d0c8d10652))) (q (q (w 0x27e451181a70652 0x357213cc02b164e 0x237c46e86fd87b6 0x212437e88468eb3) (w 0x288c13c8a5890bb 0x32ac6a98d5684f3 0xac59389e9121a 0x11c45fd8cf6926f)) (q (w 0x2c624b6ca950bb2 0x1bf436c4a23865e 0x24fc4b6869c8db3 0x2c9c4f486870c62) (w 0x30ac413469d8056 0x1a742ec85430322 0x1d641948687032e 0x150e0158b2713d2))))) (q (q (q (q (w 0x24dc2a186d910cd 0x6843ac851d10ba 0x44409089f913d2 0x142c13c8b271446) (w 0x10940d0c02b0252 0x2b1c3218bb084f3 0x13c429883d3070a 0x142c5aa8471096a)) (q (w 0x35840d08b2713f2 0x686015812904f2 0x2b1a13cc0a11065 0x27240d34385988a) (w 0x1a8c46f41a7952e 0x68609481a10d3e 0x147633785870c91 0x6822a1cb3f10d1))) (q (q (w 0x147426741a1960a 0x2b441a98d4e8d3b 0x343c3eb89b1003a 0x248447c850b084a) (w 0x1b6601581a10252 0xac490869f1955 0x135c5c483b68eb3 0x353c6aa89d101c2)) (q (w 0x107c213875902ea 0x142c5aa84b50a62 0x23e42268d610db2 0x2c1409481a11242) (w 0x6145ac89588343 0xbac46645318056 0x96438f835106d2 0x664416880d0efe)))) (q (q (q (w 0x21b40ba8195032e 0x11344a183db0a62 0x66649286a7120e 0x20b236cc02b0e79) (w 0x2b440c8817301c2 0x4ac0cc86d90eee 0x21b469f8ca51396 0x11344a183db0a62)) (q (w 0x241c2858535084a 0x251c47186a7124a 0x30aa0ccc1290342 0x644279882d0222) (w 0x2c9c65589f902ea 0x21b2212c02b0a16 0x1134238842516b6 0x24942858d6116aa))) (q (q (w 0x251c47186a7120e 0xac0cc81290342 0x1612094c02b133e 0x11344904199858a) (w 0x5fc43441a191f2 0x23e43b4885a884b 0x229c6a383348a63 0x1b661d489948a6b)) (q (w 0x193a39ec02b12dd 0x1d6626983d10142 0x41a3a4c26b0e91 0x309242ec0b301b6) (w 0xdf459c49378bde 0x24dc6038c7092db 0x25be01585ef18de 0x25bc4d2853510ad)))))) (q (q (q (q (q (w 0x25be0158ada8a6b 0x265642d844d10d1 0x32ac222853512de 0x1fa468f45358056) (w 0xae4070830c8fd3 0x19842c3899d09ae 0x27c41a887dd13e6 0x34fc32d820b0cde)) (q (w 0xd443ee864a8cc3 0x196c69f86610ac6 0x3064620466193e2 0x21a24cfc427061a) (w 0x1da441788671a26 0x271c60a85409393 0x20c48689c910be 0x2f408181010a62))) (q (q (w 0x1f744f9858709ae 0x8e44d0899f05fa 0x107c21382b9068a 0x125c25a8533133a) (w 0x82c2d1869d08e2 0x196c33789f107fa 0x4a433081390a16 0x125c65d87dc87fb)) (q (w 0xff42b18b550c96 0x4a44b6865b13e2 0x4a43308ceb0056 0x192c24b883287fb) (w 0x16a44538563066a 0x31144f883fd17fa 0xff6094865b0cde 0xd12213c65b1605)))) (q (q (q (w 0x267421d82b9145a 0x27c4622865b12da 0x1aa446f4345896a 0x2434655843b8d4a) (w 0x55402987e90056 0x6ec1a082bb0256 0x3ac0b78a3f061a 0x3b624b8c2701da)) (q (w 0x22fa0b7c43b0a69 0x1c7c1a783650e9e 0x2b4400e85410efe 0x2354490885f089a) (w 0xb9421d816f11f2 0x15c200ec02b017a 0xc0c17e8a3f0d92 0x229c076801d1a2e))) (q (q (w 0x14bc5fe85ad0796 0xff42138335068a 0x82c62289f10a16 0x2c14094865b0cde) (w 0x3b6224831a803b 0x237a094cce111a1 0xac4ec416f9322 0xf2e25a8d18868b)) (q (w 0x165a1fec02b1955 0x1652213c3b303c6 0x28320efc3b303be 0x3fc0aa43b38ab2) (w 0x14d60c288548a63 0x3402330c02b0f15 0x16bc313469d8ae2 0x2d544df86ce8e9f))))) (q (q (q (q (w 0x2c44168477f803a 0x1e2e38f870706d2 0x13d20b5c02b02d5 0xac27944f58056) (w 0x13c601584f089e7 0x132a2abc02b0aad 0xac27b44cb8056 0x1fa60158af489ef)) (q (w 0x296a419c02b160d 0xac4e7496d8056 0x1f9601587e49323 0x31424cfc02b1601) (w 0xac61b49c98056 0x27460158b4a939f 0x30d236fc02b0dbd 0xac4d449d98056))) (q (q (w 0x28360158cb29353 0x1c0a3cac02b0f29 0xac14a47038056 0x288e0158b96852b) (w 0x5da10cc02b0431 0xac3b241778056 0x29660158c988ecb 0x26ea3efc02b0fbd)) (q (w 0xac5ed49bb8056 0x187e015861e94b7 0x2db23fec02b0ff9 0xac6664a7b8056) (w 0x2b6e0158b28958f 0x2752420c02b1081 0xac59249d58056 0xae015813a95eb)))) (q (q (q (w 0x199409dcb350d21 0x2c0e4ef8b0a9603 0x31606285b910a9 0x33ca2dcc2d50fb9) (w 0x2c0a045c08b0cbe 0x1f6a581c65b1356 0x25443a08acb1552 0x278c26547db87a6)) (q (w 0x2c1e0058b6893c7 0x2c2e36b89f909e5 0x10fc1dc8b070805 0xf4c2784b078882) (w 0x2c6668588089623 0x187430d822f07ad 0x157c0778a10964b 0x29b2593c3ad07ea))) (q (q (w 0xfdc5934b29849a 0x274e4e98556964f 0x2dcc58d82bd0cd5 0x2cfe02981569673) (w 0x1cb25a5cc8509ed 0x23825a8c4e109c6 0x20d45a84b598696 0x155c209861a96b7)) (q (w 0x2da622887770f5a 0x19dc33985ad188d 0x19cc14f82e296db 0x111c2878556853f) (w 0x2de620b846a85c7 0x1ada2d9c8a70b65 0x19945b948a7817e 0x1dac11e8afc9713))))))) (q (q (q (q (q (q (w 0x2e5e2f98b9e972b 0x22ca5d5c1fb07ad 0x6145edc86b06a6 0x2d665ac88b297ef) (w 0x27a44404bf797ee 0x14c0958156980f 0x132c26d84849833 0x3ac07389cc984f)) (q (w 0x30ae23c866081d7 0x1cca3edc7db0ac9 0x20fa61ac46908ce 0x20fa61bc28d0226) (w 0x11e427b4c41851a 0x314615c8694988f 0x19ca635c6670ce6 0x10641ff4c6f8e0a))) (q (q (w 0x1f4024860498e3 0x1aa4543407d887e 0x32661308a6c8c0b 0x19cc2d78c3f0c0a) (w 0x30fc3024cab8cee 0x16b4659c5fd0cde 0x181265dcacf14a6 0x32ec1c485fb0e0a)) (q (w 0x32ac6228acf0406 0x2a6c4478698999b 0x17ec313866d199a 0x2b3c1018cbb0712) (w 0x19b66558c4506f2 0x18b431585ad0541 0x2b3c62283790cda 0x10dc51642a18876)))) (q (q (q (w 0x1a4c30284cf1536 0x17bc5378705096a 0x2b3c33286730416 0x2fec1aa44378876) (w 0xb745ce830d049a 0x19bc25a84d3099e 0xae430282330472 0x2b3c332820b0ce6)) (q (w 0xae430285fd0d22 0x10ec33286730416 0x1a52186cacf0542 0x19b65678665096a) (w 0x22dc2ad86fb17f1 0x1aa446d88dd11c2 0x19cc172866f0b32 0x133c1c582dd017a))) (q (q (w 0x30c4186866d09a6 0x2e2433984370ac6 0x2b3c150843b0cca 0x71c0e586048543) (w 0x310c1bc41c7839a 0x346c10f41cd8c4a 0x71c0e642318462 0x91c13f41cd959e)) (q (w 0x25d2118c231039a 0x19cc15c820b0466 0x2b3c33289a084ff 0x87c0028bb685bb) (w 0xde45c482a105ba 0x10ec56782311746 0xc3635488da85bb 0x18ac68d85fb1369))))) (q (q (q (q (w 0x2b3c11882dd0876 0x19cc15c89748463 0xc2c181897485bb 0x1a4c10582dc886f) (w 0x2e4a336c9a105bb 0x1994336469994a6 0x2b3c21d85ef0d32 0x7342b942318462)) (q (w 0x73621d82311746 0x2372118c6250cdd 0x310445b466d8d52 0x2b234cc6a911c2) (w 0x265c22486990062 0xb945368353069e 0x1a445fe8bef1596 0x271c1508ab9038e))) (q (q (w 0x2e2456786650ac6 0x11741c486650462 0x2cd40e38461159e 0x118422e83890cca) (w 0x2ca2118cacf038e 0xb542dc800703d6 0x32a4337864d0c4a 0x29bc2b284b517de)) (q (w 0x19945c4823114d2 0x2b3c230845d0712 0x2e9a118c1c7039a 0x2bf431685fb0b5a) (w 0x181216ac5a10c56 0x2b3c54d84498572 0xb5431083388b73 0xce465986268673)))) (q (q (q (w 0x62456782a10b72 0x16b42c946998462 0x188433b459394a6 0x29fc54d86048df7) (w 0x1064447cacf0d2e 0x16bc5d28a690806 0x1dac313843f0aca 0x1a644f886fb14a6)) (q (w 0xa84567823105aa 0x11220e6c43b039a 0x1a54105867315e2 0x8c656786650a46) (w 0xb56622859313cd 0x32ec224c1890ced 0x31dc1f483890b5a 0x2b3c1bc82d51606))) (q (q (w 0x8c621d8231188a 0x1422c9c6a911c1 0x8c40e640519a36 0x6242dc41cd8542) (w 0x181461f86950ce6 0x10ec487888f0bfa 0x10ea118cacf039a 0x31ba150c1cd08ca)) (q (w 0x18ac1388605187e 0x10ec48782a1159e 0x188403e45b9839a 0x110433789af0412) (w 0x16e42fe86890c0a 0x8c45678cbb17fa 0x10ec48781c70542 0x1aa4468407d839a)))))) (q (q (q (q (q (w 0xbec3ee41cd80fa 0x192415980a90c0a 0xc72054cacf13e6 0x54a104c22f044e) (w 0xa34169415380d2 0x25443e984f08463 0x2322150c39308f2 0xcd433742fb86a2)) (q (w 0xffa310cb730b73 0x99453643ff8016 0x1bee64c8c248d33 0x27c224dc6cf0935) (w 0x48a054cacf0152 0x255c4aa84f7072e 0x2aa438987c30afe 0x1ee43ce87a10cb2))) (q (q (w 0x2a42c9855b0b7a 0x158c25286650546 0x168c1c48605061a 0x19ec2cc85ad0b5e) (w 0xf6c0e3843b159e 0x1e3c27b41238cda 0x17f451743978afe 0x13dc0b484ca894b)) (q (w 0x1cfc3a089f913c2 0x19661ed83930f66 0x1fda367c5a31499 0x2a7c16e473f8d52) (w 0x1f6a16ec5ef0ba2 0x2c8c16e8bc10b32 0x164a16ecb890cca 0x158c1ed86490542)))) (q (q (q (w 0xc341c982dd0cda 0x7943328b89096a 0x1f45678445083e 0x10ec13589c7038e) (w 0x15242c942a18a16 0x158c1c484b50c92 0x16642d686890cda 0x1db431585a1061a)) (q (w 0x142c1508afd0c5a 0x9ac4e381c7159e 0x156c1cb42a18876 0x2a4090859308f2) (w 0xe4c1c483db0cca 0x17f42fd866d0ac6 0x168418685990b5a 0x2b3c57e862d0c56))) (q (q (w 0x34b44dc81c70876 0x11e432485928153 0x19b42b1865908e2 0x19945c48a6f061a) (w 0xa84054844503ca 0x194536873f04d6 0x2b3c0e389b9138e 0x792054cd2d0876)) (q (w 0x10ec0e38acf1602 0x17ec23881228543 0x168419a85d70bfa 0x2b3c57e862d0c56) (w 0x26fa091c43b00fa 0x11a40f282a11712 0x29b439f826b0246 0x26e44e38ab900ca))))) (q (q (q (q (w 0x10ec03e8acf038e 0x2cd2054c0a91a5a 0x31445b641238cca 0x30cc1c48605096e) (w 0x18ac2d685af0bfa 0x22b40e3807d0c5a 0x29b4032873f04d6 0x10ec69680a91372)) (q (w 0x48c0f2407d959e 0x1cfc0e3807d186a 0x34b405489b900ca 0x18b203ecacf0876) (w 0x279c0f282a18b5a 0x1cfc135807d0a46 0x71c4dc806514da 0x34b421d8acf0152))) (q (q (w 0x2a62f7872e80fb 0xe7a0e3c5fd192d 0x32a42af42dd8b5e 0xc362d789ff16e2) (w 0x228a03ec07d0399 0x21f42fe8b9f04c2 0x7365b98667061a 0x242fd862f13ad)) (q (w 0x1dac2b8800f001a 0x199c0e68379172a 0x2dcc5c4830d0aee 0xc3639e8c72839b) (w 0x2ccc13580110326 0x3c0068009150e 0x17f417281890cce 0x189c33b866f049e)))) (q (q (q (w 0x6262b9807d0c5a 0x1e6c2bf843d0b79 0x156c4c888811552 0x24ac18089f30d16) (w 0x17f42f7857110a2 0x16642b9807d0bae 0x1cc21cbc1890b5e 0x166403e89911552)) (q (w 0x21444f9868b0ab6 0xc0453487810ae2 0x3c006800912ea 0x6242d785730ae2) (w 0x1a5c33286c28603 0x6242d685730d26 0xc061cb83011536 0x2c1a1cbc47909e5))) (q (q (w 0x1a5416a84b51a5a 0x199c33982f30572 0x15cc2d685fb0712 0x62418089af0bde) (w 0x107419c8a370e0a 0xc0433386730572 0x6262b981890b5a 0x62216ac4790995)) (q (w 0x1f41fe4189839a 0x6242328445132e 0x2df4091837885e7 0xc0615c86728247) (w 0x4ee09d85770595 0x62417982cb8a16 0x64c12789d285e7 0x200c5d1850b0642)))))))) (q (q (q (q (q (q (q (w 0x1f446c89df13de 0x16bc5c586788673 0x2ff418383fc873f 0xce4230830100fa) (w 0x1a341cf844508ca 0x62c1fe43018d1e 0x119403e83010686 0x11840914301888a)) (q (w 0xc0422284650672 0xc062f78b7c8247 0x48e16581230275 0x62209dc0051a81) (w 0x105c3a141238246 0x8cc34b41898b96 0xb2e2fe8a69168a 0xc1e091834f1145))) (q (q (w 0xce631e8a351321 0x2f426484d511ed 0xb942bf896d0716 0x2aa433786730b32) (w 0x190432884711322 0x28d447f828d0c7a 0x73418388bb1322 0xc321cfc07d0246)) (q (w 0xff417284451526 0x279c2d681290cf2 0x234447e807d0a16 0xe7c482443b8246) (w 0x11141fe439f8246 0x10f62958a2f0252 0x192432589af08ed 0xc1e183865b158a)))) (q (q (q (w 0xc1c482855b073d 0x48c47f85b50ac6 0x14ac21d4307839a 0x172c0278a6f18e2) (w 0xc1c4808a690bde 0x10f41c4439f8246 0x1f4285841918e2 0x3544653443b91fa)) (q (w 0x1d3c59181e5049e 0xc84119887d0b5e 0x199c332843b0d2e 0x29a42e5804f073e) (w 0x17bc03e88d111fa 0xe7e09183071202 0xd942b882010251 0xb9438285ad0642))) (q (q (w 0x27c44ff865b168e 0x17bc1cf85651952 0x1cf438b83071202 0x1f40e6812311a2) (w 0x29341e4858c8247 0x736514899e8253 0x2202100c75d0995 0x6cc2e143079426)) (q (w 0x10cc265439f835e 0x1194315443389ee 0x10f601480808877 0x1052230cab1133d) (w 0x2cc0ab44158052 0x15262c3866e8993 0x2caa2bbc79f133d 0x164e2ec869f0e7a))))) (q (q (q (q (w 0x10fc22083e915bd 0x11642ab46059312 0x19b62318aa08cb3 0x522303c1c90c0d) (w 0x1d143f24679858a 0x11861ed84608d13 0x11e4347c3db09ed 0x1b0e45f88bb118e)) (q (w 0x1c8a382cc070d0d 0x256404784a7007a 0x543898a5b0f2a 0xf0c08986df0fca) (w 0x84452543c387fa 0x1b7c18e803b002a 0x1ad2391c8810e1e 0x1cbe4a980390032))) (q (q (w 0x1cc626d84dd0e59 0xff239fc6890f65 0x1c12350c6a10a3e 0x115c4f647058652) (w 0x2ec281445388a6 0x5e444940bb89fe 0x1d0603e888088af 0x215a2bbc5770b85)) (q (w 0x24823a1c07d061a 0x104c2a3474f8242 0x1e3e19485928a8f 0x2fa23cac28d13a1) (w 0x23ba3cecbf913ba 0x1e861b983770b7a 0x1c344fc847109ed 0x248c43881210dae)))) (q (q (q (w 0x5b41e98b27017a 0xd4c4358bf71556 0x1dec55989228f67 0xe144a4845f096e) (w 0x11142318989163a 0x2d2a3dccbf71266 0x25223e1c8710242 0x25041c48b1d0f1e)) (q (w 0x1f0c491899907d2 0x2fdc49983850ca2 0xe8421f83d30c1a 0x27e44c6878f8882) (w 0x1ecc3dc88811946 0xd2c470807d0c1a 0x87a3d9c35310d6 0x93468d82370b8e))) (q (q (w 0x18ac1d68a8d043f 0x28dc21f84410c5a 0x1ecc4a2846504d6 0x1e3c5ed4237869e) (w 0x27e44c68b0511c2 0xeb435288811946 0x142c6a545c78882 0x250469385031292)) (q (w 0x132c425899908e2 0x34c08881131246 0x232c43587ab0082 0xe2c5fb834f06a6) (w 0x2384536878f8882 0x22044f485c7122a 0x328c4c6899113c2 0x12c432b45c7960a)))))) (q (q (q (q (q (w 0x1f3c19487050d06 0x8cc2e646578e7a 0x11142e347b38d2e 0x25bc4dd89148b8f) (w 0x1ee6696886b17ee 0x4843e38b4d0a81 0x14ac3dc89228fa7 0x1f450583291292)) (q (w 0x2fdc653850b06ae 0x2d723dcc35700fa 0x1eb419086970bae 0x10d439e8ca71292) (w 0xd5c03e8bf7120a 0x171c30d47db8f72 0x1eb419086970bae 0x10d439e8ca71292))) (q (q (w 0x1ee41ab807d17ee 0x214c34545c78fb6 0x12dc03880570416 0xe8c281819f197a) (w 0x20cc088884b0a4a 0x34c3d589891246 0x8dc48a878f0082 0x34b44358bf71266)) (q (w 0xb8211bc34f1196 0x58c2f486b305ce 0x23cc3d5806700d2 0x21ac5fb88951262) (w 0x6f21d1c8cb1a5a 0x24c447982e70e5e 0x8ac4b6472f912a 0xd9419183110d66)))) (q (q (q (w 0x46428283d30e5e 0x24c44798111023a 0x34b44358bf7112a 0x1f943a2873d0e2e) (w 0x6f2397c35700fa 0x17a435a831b0646 0x1b7c06480cf00ce 0xd5c03e8ca30d82)) (q (w 0x1cbc2858ad08f1f 0x24143c781211246 0x1f3c4c6875d046e 0x1cf465187e50eee) (w 0x2fdc44a893111e6 0xd5c03e8d2d10d6 0x22cc405834f1196 0x171c12b825904a6))) (q (q (w 0x11045ce821e846f 0x9ac390843b087e 0x87e5368465069e 0x2c6a21dc237128a) (w 0xc8c35945c785ca 0x1cbe0b4822b0636 0x1b7c4b68163113d 0x328c36085e90e5e)) (q (w 0x329a397c35700fa 0x207c3978251064a 0xd5c03e873d0e2e 0x24c4479806100c6) (w 0x34b44358bf7112a 0x202c536834f1196 0x86c2ea443b8876 0x1f0c48a47b987f2))))) (q (q (q (q (w 0x2e242b247c38082 0x105c3b547db94d2 0x174449987db0712 0x1f6e53485650bde) (w 0x308c49b85a5115d 0x29a42b287db0bde 0x159405481888b4b 0x24dc2f78933173e)) (q (w 0x2a62d282470b42 0x1a0c342822d0a8d 0x7dc17386730ca2 0x1f3c4be8be905ca) (w 0x1f45fb88950e2e 0x252439e832906ae 0x1f41a788cb0152 0x29b42da894506ae))) (q (q (w 0x248c2438aec8153 0xe8c3c789150242 0x2fdc44a893111e6 0x26344828d2d10d6) (w 0xd5c03e8ca30e0e 0x248a1d1c3831196 0x11842e081111916 0x8a4111822d063a)) (q (w 0x22043cd8ca30d82 0x24545d684d288c3 0x249c05e89490642 0x7dc1688be906ca) (w 0x2fdc23083a303e2 0x25044828d2d10d6 0x328c383873d0e2e 0xe8e465835700fa)))) (q (q (q (w 0xba403380690e5d 0x1c5c1b38369064a 0x151e1ab807d0e7a 0x44c49185251095) (w 0x134c48a45a58242 0x16940b587ab017a 0x328c4c683a3096a 0x232c2a3835700fa)) (q (w 0x2fdc696886b120a 0xe8e4798931112a 0x202c5f488ad1291 0x1c5c3c7806503ee) (w 0x93c1ab807d0e7a 0x2fdc696886b0a8e 0x16964798931112a 0x14143c7c4171a09))) (q (q (w 0x169408881211246 0xd5c03e876d08c2 0x34b44358547049e 0x23cc498889517ee) (w 0x2fdc1ed87c288c3 0xd922d2cd2d10d6 0x7c40fb82cd061e 0x2db23b6c35700fa)) (q (w 0x1723e1c93305ca 0x1a2c234830b0172 0x16b45b686670c5a 0xc8450584b30d2a) (w 0x1f0c5f483651292 0x1c5c5768c8d092a 0xe242d289230e7a 0x251423089330746))))))) (q (q (q (q (q (q (w 0xd3c4658547049e 0x2fdc696886b1166 0x1c4c4798931112a 0x1f4651898d0fca) (w 0x8dc054894106ae 0x252202ec43b120a 0x17428587050086 0xe8c1c48c250bae)) (q (w 0x232c2a3824f08c2 0x2a44a088b3069e 0x8dc4a2843b120a 0x24c4479835700fa) (w 0x21ac5fb8933112a 0x1b42021cb591a5a 0x85c126405d87ea 0x105c62940a98b12))) (q (q (w 0x8de04f86ea8173 0x2e621d1c0c315e9 0x156c19c443b833e 0x118622687de8673) (w 0x216c4348b6b10d9 0xe4c16a45a590ce 0x1a2e08a891e85ab 0x128208ac115108d)) (q (w 0x1bae33986d1896e 0x265a3e1c3cf16f1 0x28423edc17500f2 0x2fcc3a040918122) (w 0x200e4358865142e 0x17fa405c5111375 0x261c221484b95de 0x21ae088815690a3)))) (q (q (q (w 0x2352447c8510711 0x236c46988e10e22 0xce4470489591ba 0xce603e88dd11b6) (w 0x11023bcc5270ef1 0x199420e489f9312 0x9ac316441d86fe 0xdfc2438b0c9147)) (q (w 0x22ce1358a6c915f 0x33aa2a2c5750a89 0xc141b745759a4e 0x196c32448cb84e6) (w 0x48e13a81228c93 0x232a470c0f919f1 0x1a8c5f441a38346 0x65e0cb8c189197))) (q (q (w 0x107232cc6a50cb1 0x281c690441d870e 0x23de5038d3a91e7 0x22ba352c6a516d1) (w 0x15cc3044387870e 0x182662287868ae7 0x259237fc1670dfd 0xdfc4df47878146)) (q (w 0x23f60d78ca0915f 0x2b6a3cec6a30f39 0x1a9c5f6469f8d3e 0x11d61ba84748d4f) (w 0xaa22fcc4508bd 0x1f41b3402b831a 0x311413f436786ae 0x1c16351870484ff))))) (q (q (q (q (w 0xda015c6a90055 0xbfc00446a98f56 0x212c5474905860a 0x2ff2425cb9f15fa) (w 0x28da48ac01d12b6 0x1b1c21f49239312 0x190c26746c792b6 0x1c6e196871a8c87)) (q (w 0xff2493c5d91351 0x9e4326493394f2 0x245c288882084f3 0x245e260855709be) (w 0x189a28ec65d0a39 0x17c40c4862b19e2 0x340c35e4941948e 0x1140af46bd90da))) (q (q (w 0x562022c13d0272 0x48447c4139847e 0x484347423f90b6 0x87662a821c8d1f) (w 0x25160ba815b19d5 0x2f021e1c5130785 0x19450045139282 0x1bcc1208b5692ab)) (q (w 0x255e1738b528483 0x259643482590fd9 0x964653496f90ae 0x26862888906930f) (w 0x27ea4d4c0db0155 0x1140ac46638cc6 0x26864d088f8808b 0x15162e585450ba9)))) (q (q (q (w 0xc7c194828d1291 0x1134468431f863a 0xfec632494991be 0x17dc5168b46936b) (w 0x15845b885449373 0xeae32f83aa937f 0x6e404f81bb0c9d 0x2cc41fd84d30a06)) (q (w 0x41a4e3cd110926 0x28324e8c0290336 0x274e4a8840906e6 0xc6401f822311f9) (w 0xc9c07649d78636 0xe845ee40ed905e 0x97c1318a7c93bb 0x676014819c93bf))) (q (q (w 0xa7a4f0c965194d 0xbf426b84d30b16 0xd3c464429f81ca 0x282e2ec8a70940f) (w 0xaee08682bb020d 0x82a509cb0b02d5 0x34c4154a178cb6 0x48445f4a2d8dbe)) (q (w 0x292e50b869c945f 0x215a208c2650821 0x21224f0c07d13c2 0x186a0bcc86902f2) (w 0x137428c436386c6 0x2a9400e45198aae 0x294e3188ac8949b 0x7ee0fd81f30b01)))))) (q (q (q (q (q (w 0x2bf23d9c5f70f65 0xa82538cb9f0842 0x1a72546c38906f2 0x27c450b8c450572) (w 0x15846984a8f8de6 0x2a7e24484d29527 0x250226cc52d09b1 0x2d244634941989a)) (q (w 0x2a3e1208a8e9543 0x2ac62f78bf51781 0x5ca180c3011349 0x32544bf4ab381ba) (w 0xdfc5c8848d16fe 0x2b1609084f69573 0x73430e4ac988f2 0x24c45e8890a839b))) (q (q (w 0x242e2b785691232 0x219442f871110cd 0x2b2e0c288689263 0x2fc433984bd0711) (w 0x28c04f8a98959f 0xfb402a805095b7 0x184c38240519576 0x293a02ac43507fa)) (q (w 0x2e042e643ed88ca 0x21b4381886895bf 0x230445c872295db 0xa940d7808d058e) (w 0x187c4af86df04aa 0x1a8c1948435068a 0x201c12c88dc84ab 0x188432e8886854b)))) (q (q (q (w 0x124c29b817115b2 0x1e920b8c493143e 0x2b741c483c90c86 0x2dcc4ff8389085e) (w 0x168c5d18a7115de 0x2f542b88814885f 0x134c13c86728c87 0xe24351c4890cba)) (q (w 0x11262d78448943f 0x16be1bf848916a9 0x51256ecd4316a9 0x196c324864b092e) (w 0x2c0e06188709603 0x1bca583c47116bd 0x3a44474b019602 0x270427840e9875a))) (q (q (w 0x1c3424480e8875b 0x15262a484ce911f 0x3a13cc2790ce9 0x133a33ac3370676) (w 0x1d624e0c3890a3a 0x2a423acc4cf0b0e 0x2f2c4464a91888a 0x195a585c1af0366)) (q (w 0x2d4c31a86578f8a 0x17644c185bf191e 0x328c36087650f3e 0x195a586c3290b26) (w 0x331430c465796a6 0x16fc6478b0d0c6a 0x1d943cf8a291306 0x164c2588ca30d82))))) (q (q (q (q (w 0x1764382840d0652 0x18d41e28b428c6b 0x1f7c30c82e9081a 0x1c7c3b28a290ace) (w 0xca42c984b11946 0x58a1e2c5d90e0a 0x16fa2b3c16b00c6 0xb3a31ac1af0366)) (q (w 0x1c1c06186df0622 0x113435047659946 0x11ec06584329307 0x2e542d181288867) (w 0x110c027869a9453 0x1a6e4538b50809f 0xccc2c982af0689 0x168c553433396a6))) (q (q (w 0xd14188896c914f 0xd161ab807d0dbe 0xd1a553c753184d 0xf4c5794b0d917a) (w 0x27761bf89dc964f 0x10d2344c689166d 0x1c82595c2590302 0x2b34021472184d6)) (q (w 0x15541ee8950959b 0x1d141c984cb09ba 0x13ca599c7e50eba 0x27b2262c551098a) (w 0x33ea279c50d0a1e 0x27f41c4450f902e 0x28fc02148179312 0x14a4292888693fb)))) (q (q (q (w 0x1e663cc8042947f 0x232259aca310881 0x219a063c829018e 0x1e4c0a44b43869a) (w 0x193e32780428293 0x10a2f4c5e90631 0x289c4524793934e 0x1f6582807c914b)) (q (w 0x1d0a4b4c9690085 0x329a3a1c85712ca 0x1f446f816f02f2 0x19843e7863692cb) (w 0x18de03e873d12be 0x269e5ca8d630c85 0x277a287c50f1035 0x289e12f82631a66))) (q (q (w 0x28aa0e6c07d0399 0x46c2194a2b8242 0xa3417389d68867 0x5ec4934b4583ee) (w 0x27d64fa8042924f 0x10a5a4c5610755 0xa5c02144938926 0x197e32f8042852f)) (q (w 0x10a325c64b0085 0x1584021464d8c9a 0x157e318855e8ac3 0x12821b4c07d06d1) (w 0x196c02144a18c62 0x122624480428cb7 0x10a246c48d0085 0x18c424f44918922))))))))) (q (q (q (q (q (q (q (q (w 0x128e31884a2893f 0x10a24cc4990085 0x1f430d4497892e 0x185e03e86168c37) (w 0x1a1a340c07d0d01 0x1f430c468780fa 0x1a0e03e86828c33 0x1a122abc07d0aad)) (q (w 0x18c414e468580fa 0x197632e8042853b 0xd9214cc2990085 0x1f430e436580fa) (w 0x1f2e31887ca8c3b 0x2a0a552caa50085 0x18c42b24a838c62 0x29263188a488acb))) (q (q (w 0x10a3f4c07d0fd1 0x1f44b64ad595aa 0x2d2e5ab804292db 0x10a5a6c6311821) (w 0x30840214aef95de 0x259e4b3804296af 0x10a39ec07d0e79 0x1f4651459b8b36)) (q (w 0x264603e899096b3 0x1f92440c07d1101 0x1f44cf47e580fa 0x2a5603e8a94933f) (w 0x1b7a395c72b0085 0x18c466746df80fa 0x28ee51d804296bb 0x304a5b4cc2d0085)))) (q (q (q (w 0x1f458b4b798c62 0x252e4a58042962f 0xe025bec63118ed 0x18c464143818c62) (w 0x225e318889696ff 0x10a02dc05b0085 0x18c41ca44eb89d6 0x222e4458042872b)) (q (w 0x182251eca3d0085 0x18c445546098c62 0xa5603e82949157 0x10a511c07d1445) (w 0x1cec02149f393e6 0x1bde37b80428e77 0x15021fec07d07f9 0x2d1c021454180fa))) (q (q (w 0x2e065de8042968f 0x10a1e8c3d10085 0x2ffc0214b8b9806 0x257e03e895e9727) (w 0x10a5ccc07d1819 0x1bcc02145378a6e 0x27c64f880428de7 0x10a1e0c3c10085)) (q (w 0xec402142ad855a 0x26ee03e89ba8763 0x296a5d1c07d1751 0x1f430f4a5b80fa) (w 0x207e03e881e8c3f 0x2b1a497c92f0085 0x1f42574ac780fa 0x1bfe31886fe895f))))) (q (q (q (q (w 0x2bd2431c8630085 0x18c45d94af580fa 0x7600e8042974b 0x1e2a5d3cd110085) (w 0x1b24021478b80fa 0x2ea66b180428d93 0x1982443c8870085 0x1f468e466180fa)) (q (w 0x117e318845e975b 0xb8a59cc6311671 0x1f461542e380fa 0x2c9603e8b249767) (w 0xc32569cad30085 0x18c424d430d80fa 0x22e04580428937 0x10a324c6490085))) (q (q (w 0x18c433549ff93fe 0x115e03e84568cd7 0x1c8a3cac07d0f29 0x1f41d1472380fa) (w 0x224e03e88928747 0x1f4a572cae50085 0x1f42bb47d380fa 0xf0e03e83c28aef)) (q (w 0x202a39fc07d0e7d 0x1f448b480b80fa 0x212e4258042922f 0x1baa44ac6311129) (w 0x18c419c46eb8c62 0x1de631887788673 0xc1a401c6311005 0x18c4048430780fa)))) (q (q (q (w 0x1b4631886d08123 0x10a38dc07d0e35 0x14740214915922a 0x2cb659680428a3b) (w 0x28b2120c2410085 0x26e40214a2d80fa 0x1a7634e80429373 0x10a525ca4b0085)) (q (w 0x293402149c7938e 0x26fe4df8042949b 0x10a331c6630085 0x1f44c343ab8756) (w 0xc7e318831e930f 0x146250bca170085 0x1f4499451980fa 0x26d64da80429267))) (q (q (w 0x10a1b1c07d06c5 0x13640214b019602 0x2a4e549804289b3 0x1520b8c1710085) (w 0x2704021405580fa 0xf1603e83c49383 0x10a318c6311215 0x223c021427984f2)) (q (w 0x242e5478042911f 0x10a351c6a30085 0x10bc0214a8f953e 0x195e03e8656885f) (w 0x10a2d7c5af0085 0x1d640214a9f9572 0x1d9603e87648eb3 0x10a199c07d0665)))))) (q (q (q (q (q (w 0x1f434443cb8796 0x2ae603e8cc28d13 0x10a03ec07d1665 0x28fc0214a1f943e) (w 0x269e4d38042947f 0x10a599ccd50085 0x88c1b340439692 0xb1c3598325062e)) (q (w 0x1b0438f82e905ce 0x63e0c8818e862f 0x325a4c2eb157d 0x31ea12fc26304be) (w 0x1a3a131c99f0ab6 0x115437c4bb788e2 0x22dc146833888ab 0x2ef6146896c8df3))) (q (q (w 0x237c41488c905d6 0x211c0bd88669797 0x5ec0c6894c97a3 0xfbc2938b7c97b7) (w 0xf46234bdd8706 0x1d1e3a388b697d3 0x20640bf81911299 0x10ec0598874929b)) (q (w 0x1a342984bed935a 0x1ec1e7866f17e2 0x2c45f680df00a6 0x14c64618bfd005e) (w 0x2acc06e814f0875 0x3764618bfd0a62 0x5cc03d805301bd 0x14c629a8746829f)))) (q (q (q (w 0x20dc4a787f501ba 0x3760ba894d17b6 0x9f462782070ced 0x7941a6835317d6) (w 0x432103c8c3016e 0x37c1a98a63189e 0x2dc0f282070256 0x412103c34d1186)) (q (w 0xd0c06f820d0406 0x81c0af81970682 0x52c4e8420780f2 0x14c06f81730162) (w 0x37c4e84207840e 0x53c02980b10296 0x832103c20700f6 0xb40588beb1982))) (q (q (w 0x5d429882070052 0x2f6c41b40dd81ba 0x22da06ec0dd040f 0x37440c834d0322) (w 0x9f40bf885484fb 0x215206ec0dd1032 0xd3406e87f50306 0x9f40c988b684fb)) (q (w 0x14c206ec0dd0fea 0x4160ba810501be 0x1f540a78535116d 0x14c08280b50296) (w 0x81c0ba807b0102 0x22dc5598534820b 0x52c059836f10ea 0x81c029817502a2))))) (q (q (q (q (w 0x1d603a8175021e 0xd1a0a7c175021d 0x107c567427d8472 0x81c0ba88c302b6) (w 0x4ac06f810c868f 0x22dc29a827d068e 0x1e40a780b50faa 0x3740ba810500ea)) (q (w 0x2943264075840e 0x52c5598874814b 0x5d406f81070166 0x22dc29a820700a6) (w 0x1d4103805705ea 0x22c413e8d22820b 0x14d406f812b00f2 0x81c06e817506ae))) (q (q (w 0x4ae03a80ff020a 0xbfc0a5c7d500f1 0x4ac45b414f82ea 0x4ae0828075029e) (w 0x2e841b186e901f5 0x26b40b9812d0652 0x79410688c90a6a 0x93c10184451312)) (q (w 0x2334461807900f6 0x41403a82e501ba 0x4ac08380b70576 0x22da03ac20702ea) (w 0x4ac15d80750296 0x1fa03ac175020a 0x8341c48239083e 0x230c32682bf0cba)))) (q (q (q (w 0x22ac33940fb828a 0x14c64a8ae901f6 0x38406f80d9032e 0x2c40b9810301fa) (w 0x230c1e688b70a6a 0xa4017820702ea 0x37a070c075005a 0x2c40b980fd18ea)) (q (w 0x1d4014820702ea 0x1fd203ac53101c2 0x1d64a68075129e 0x2bd2058c26b0541) (w 0x37e03a8855018a 0x1d44668329157d 0x3ee45a889c81c3 0xc32082c98d16b1))) (q (q (w 0x27a4341412b85ca 0x14441fe41458e32 0x53e33e83fc8297 0x72c4f385fd0df5) (w 0x1eac6968030832f 0x71c0c585050222 0xbdc5d38037067a 0xb0c54d837903ca)) (q (w 0x1a5c11c8c250396 0x26342fe872b032e 0x11a4600403196b2 0x81e0888ac68317) (w 0x2b1c31f81110a0d 0x194454d8417051a 0x16b43998991146a 0xc42fe86970642))))))) (q (q (q (q (q (q (w 0x18a40cb8af10396 0x17f40cb86970472 0x65e05e8bbc8063 0x33aa137c5fd04dd) (w 0x62a150c2751a5a 0x2ff40e3418b8b5a 0x62e2fe81cb0316 0x62c17acd2d132d)) (q (w 0x307a0c5c2750542 0xa860e18b9f04c2 0x71c0e584a517f9 0xbde28583fc8397) (w 0x71c0c581cb088a 0x72e4bd899e838f 0x2afa137c33d04dd 0xcf6468883d064e))) (q (q (w 0x1f043cb86790661 0xb9c17486e50d72 0xd8e2168122868f 0x2b1a165c2cb1782) (w 0x2e1c42288db064e 0x29a450d8346879b 0x45c0d7820f1232 0xc9c449878d0632)) (q (w 0x62c110867b0c1a 0x1b0438f828d0aca 0x264451a8aa916b2 0xc40e3826f079a) (w 0x1a4c32886f888d3 0x2b1c107832114d2 0x11a446a81170f2a 0xc413785fd0586)))) (q (q (q (w 0x156c42341178aca 0x1944165811488d3 0xd1a08ac5fd0d26 0x8cc55f8a6908d2) (w 0x20e442181150642 0x28d41e681171062 0x159414689911552 0x62c110867b0c1a)) (q (w 0x456018826f038e 0x1a4c3288c170541 0xb0c14688bd0bfa 0x4564c88a35022a) (w 0x2d1a08bc44507f9 0xa6a0c5c5fd1536 0x158c1e589b907fe 0x48c51e8533085a))) (q (q (w 0x90432d818b083e 0x17f40e482c3173e 0x326408a81c70062 0x1c744d885568063) (w 0x62e2f38686822b 0x6e167801b0599 0x43a0e3c27519d5 0x1df2119c9050052)) (q (w 0x60c008426f82f6 0xbc0ba80808023 0x265c45989971a2e 0x2c144cb838903ca) (w 0x9d60e3852f0a5a 0x9d43f5833f13dd 0x2c1468b41c7838e 0x143a150c16104eb))))) (q (q (q (q (w 0xf9c26f8811069a 0xecc46e42a18542 0x134c2388a950c82 0x23542858c7101d6) (w 0xd4c4c88a3511a2 0x128410284ce81d7 0xa34075800b00a6 0x205c1a88b7f01ba)) (q (w 0x143c46c8389031e 0x14ac29681751a2e 0x143c0c882a10a5e 0x6445df40dd960a) (w 0x63e06e80eb8a1e 0x63c06e834d030d 0x63e5828cea81bb 0x222c3cc80a10a6d))) (q (q (w 0x21d404f85368323 0x2e9c281804d0dee 0x150442a42058926 0x21d455a8135088a) (w 0x158c54c8adb0222 0x64424980750e1a 0x2f437b82050a16 0x269466842a18a6e)) (q (w 0x27a43bb84af119a 0x20cc2eb86d70daa 0x2e2c42a88370ba2 0x27c43a8135136a) (w 0x814285807509f6 0x22ec29b80bd0dee 0x6442b08add066a 0x2d42165c4930542)))) (q (q (q (w 0x111c03480670d6e 0xece36d89b712a2 0x155c56884e11745 0x1cf41e6c7770f9e) (w 0x20cc41b852b119a 0x22e443988c10766 0xe2c102850b00ea 0xef445d85b5017a)) (q (w 0xa844a58561076e 0x36c40c808507a6 0x6440dd80e710aa 0xfec0dc864d0ca2) (w 0x1bdc29b82cb154a 0x5c446442cb8926 0x26c44198ad110aa 0x1a143ec87d7131a))) (q (q (w 0x14dc05e850b00ea 0x20dc19782a11176 0xe9c4f388cd192a 0x230c4a581910ac6) (w 0x194413c4171840a 0x161c29b849302e2 0xb2c4a581910ac6 0x1d144ec8a0c82e3)) (q (w 0x136c26e87e507fa 0x139c03a88b91182 0x16d42268171006e 0x2c6c0ff820c840b) (w 0x15845d488151452 0x2cf20ffc42d02e2 0x2cb432e82798ab2 0xa864c88aa9091a)))))) (q (q (q (q (q (w 0x189c21684671055 0x17c42ac857f0b32 0xb9446542cb989a 0x1d46258677116e) (w 0xa8416583890b5a 0x2d644c8871f1552 0x58406288c3119a 0x81446481ff118a)) (q (w 0x196c4d541ff82e2 0x7fc150c5ef1726 0x7fe46182051192 0x7fc0b884c7006d) (w 0x8161358a7083ff 0xb2e097813110e9 0x26421d9c4dd13ed 0x27e444043ff946a))) (q (q (w 0x2dcc15e864288cf 0x11a613282611636 0x1f92252c4df1031 0x294c36742018402) (w 0x282455688e289f7 0x2ecc33f83068a0f 0x143e1468479158e 0x2a5c296c9e91101)) (q (w 0x14c62ec82628a5f 0x186a299c45507f9 0x155a29ac45904b2 0x262c21c43ad875a) (w 0x223a21ccc4513ba 0x2462bc809115ce 0x157c573848d0711 0x165c5328a4f10a2)))) (q (q (q (w 0x1340ab45e7988a 0x67c59f40498092 0x2f8c5048abe8bfb 0xb9408081390aae) (w 0x9fc33987dd0582 0x29b43378625049a 0x3dc01180f3132e 0x1f944d88123088a)) (q (w 0xc245b6427f885a 0x110c27c84fd04fe 0x11bc25c8a8301e6 0x2144527849f06fe) (w 0x359c05180f7004a 0x11941c2427f988a 0x127c541837f04fe 0x359c05180f7149e))) (q (q (w 0x24fc152843484ff 0xff2160c8dd1286 0x2024607881f185e 0x1f7c464892d11be) (w 0x297224fcb590e3e 0x40407f85d9155e 0x1b7c1078bf10b82 0x127c127896f049a)) (q (w 0x1d743cd89d5073e 0x3cc05e87e51102 0xef42228023000a 0x50c3b840ff932e) (w 0x1b7c60786a50956 0x23d4273873d07fa 0x20344a38259126a 0xb0407f886d11c6))))) (q (q (q (q (w 0xf3c625899714da 0xe244c48379077a 0x2f413f848d1216 0x11144288a6501e6) (w 0x13e427e83d3149e 0x28c07b80250886 0x8c2f38c451ace 0x359c05180f7004a)) (q (w 0x3dc2378a4e81e7 0x12741c1837f1ace 0x93207fc0a301e6 0x19bc51e86250b92) (w 0x940118a4f0886 0x127425b80ff14da 0x28c07b80f30946 0x9409d40ff9ace))) (q (q (w 0x11141e983ac8203 0x4ee0128a4f0886 0x359c07b80ff0201 0x28c079849d0706) (w 0x100c566838481ff 0x9401180050886 0x12dc1c1837f0946 0x3cc07f83ed093a)) (q (w 0x966b380a301ee 0x9424484cd113d 0x4457a40f3988a 0x110c1fc8715110a) (w 0x133405180bd01c6 0x4ea07fc0f3004a 0x159c4f641018a22 0x146c47488831232)))) (q (q (q (w 0x280435f8d030a22 0xff43f286df0956 0x2f44ff89330287 0xef422280f319be) (w 0x13344288389079e 0x3c40128a370912 0x31140518d6701fe 0x3fe60a854081e7)) (q (w 0x21b440882eb0f39 0x2c7c07f885710aa 0x4f41a581a9155e 0x3c40028cdf017a) (w 0x3fe05186d114de 0x4ee42f8a790275 0x111451880ff14d9 0x28c6b380f1146e))) (q (q (w 0x2d3425a84b90706 0x3fe01284cd01e6 0x297c4e585110fa5 0x4f452f8884827b) (w 0x4f452f8714827b 0x297c0088714827b 0x4f45378b348023 0x2f407f80e30022)) (q (w 0x2d3425a80a30da2 0x4601284cd01e6 0x1da207fca6f1639 0x3fc4e5813d8a22) (w 0x38c38a8293110a 0x28c3688471017a 0x13340798b4d096a 0x2d6c41040ff804a)))))))) (q (q (q (q (q (q (q (w 0x146c47488831232 0x1b7c1fe8d030202 0x28dc2228013017a 0x359c07f80f10276) (w 0x40623880250146 0x2c7450885c50d21 0x28dc23284430202 0x1b446b380ff01e2)) (q (w 0x3cc5a684b50146 0x1e9c0088025099a 0xdac19f8b4e81ff 0x345c00f83e50d2a) (w 0x34aa00fc17501e2 0x38c38a826f16ca 0x75c68a401f803e 0x4407f801f01c6))) (q (q (w 0x1b442668b4d096a 0x28c6b3802501e6 0x4ee0908ac68203 0xf4c09d8ae310d9) (w 0x217c0bf88208277 0x4ec19080448353 0x12e40d4818702ea 0x4400f81010886)) (q (w 0x1d405186d1096a 0x13345a680ff1ace 0x297c238802501e6 0x13345328025099a) (w 0x26040124011804a 0x2a8457986de803f 0x264451a8075118e 0x29d2079c8810f36)))) (q (q (q (w 0x2fe207fc991146a 0x2d6438380bd046a 0x2f422083cf01e6 0xe241e984cd08e2) (w 0x1e9c508848707d2 0x442af801f07ee 0x311401284931ace 0x150c5eb886c81e7)) (q (w 0xe9451185bd0ca2 0x21944408a150f36 0x284407988670e2a 0xfa41fb83890f4e) (w 0x157c00f83d309f2 0x28c2388493090e 0x7e6228011004a 0x3ce53c869f10d9))) (q (q (w 0x21a4079856313e5 0xb944f8410190ce 0x61e14282cf0277 0x219c05e80f30202) (w 0x7c42a8b590e0e 0x3ce6b388690022 0x215405e81870c95 0x29e460484f08203)) (q (w 0x11c407986510202 0x1c4c2b1885f099a 0x359c5ac87070fca 0x3ce0128011003e) (w 0x11c40798a1514e9 0x21544328991146a 0x21b2079c0111ace 0x1e6c57185bd1502))))) (q (q (q (q (w 0x285425a8c091102 0x219c2388b4d0da2 0x28dc38a410190be 0x404244843906f2) (w 0x1334051886501e6 0x311400f8011004a 0x1e9c57380e881e7 0x40626684410af2)) (q (w 0x1c1c27b831505a5 0x1f945ac85770e26 0xf4c1e78b0f0ab2 0x24455580e903a2) (w 0x12242bc885f08e2 0x7c05e84890202 0x444338d6710aa 0x9407984cd0882))) (q (q (w 0x219c3aa8aec8123 0x31141c18897088a 0x12d42c685991486 0x11040488b4d0abe) (w 0x4401284cd01e6 0x157c5214091803e 0x3a465b81ea81d3 0x3ce60a86de81d3)) (q (w 0x33aa080c53d03d9 0x17f408080f30696 0x3a45188443009a 0x3bc01180f10882) (w 0x1b440488d67017a 0x12e4008855f0146 0x942668b4d096a 0x1246754023803e)))) (q (q (q (w 0x18941c2404982ea 0x13c12684410cde 0x28c368889714da 0x8c508801f099a) (w 0x46008855f004a 0x1e043a8855b01fd 0x142c08b84408047 0xef44858142809b)) (q (w 0x262462288510712 0x11046228489088a 0x24400f80bd009a 0x7e01284cd0022) (w 0x2624026cb05132d 0x7c01280110912 0x942668441188a 0x322414d40119a5a))) (q (q (w 0x9600884ce803f 0x1d445f81471199 0x2d8c4c8404f90aa 0x28e250801c8123) (w 0x2502074c3830a52 0xe22077c993188a 0x31144f340f3988a 0x61e6228b088203)) (q (w 0x32007cc45001d 0x3114004400d988a 0x6a6622860e8013 0x1cca0ebcc4516b9) (w 0x31143aa41ed988a 0x9fe6228c9484df 0xeea149cc4517f9 0x311453b42c1988a)))))) (q (q (q (q (q (w 0xdae6228378867f 0x25d21bccc451725 0x31141cd4389988a 0xe9662288868737) (w 0x10da1d6cc451869 0x31140f243bb988a 0xf966228ad283cb 0x2db2045cc450115)) (q (w 0x31141f043ed988a 0xfe6622898887c3 0x172201cc450c09 0x3114491405d988a) (w 0x10e66228bd4886f 0x1b1a237cc451229 0x3114482449f988a 0x12de622869c8947))) (q (q (w 0x2a3227ecc451495 0x31145c84529988a 0x144e62285128a7b 0x2702180cc450601) (w 0x311432145e7988a 0x183e62286748c0b 0x287a312cc45153d 0x311451f463f988a)) (q (w 0x19d662289a68c87 0x97a33ccc45102d 0x3114119425f988a 0xa8662282a08467) (w 0x15ca234cc4508d1 0x2cbc2424573883e 0xe4c10084a70126 0x121636f803900d2)))) (q (q (q (w 0x2afc60784b118b9 0x242a253c5930a5e 0x34c4ea467d8a16 0x440b6467f91ce) (w 0x280c3d0468d8e1a 0x22043a2879b12a2 0x16d41b983710fca 0xd4c03288588d3b)) (q (w 0x29b434e826b0ff2 0xd4c42c469d91ca 0x1b3e18882e08d8f 0x6143d5831106c9) (w 0x1c1c2e388cf05c2 0x1ff43af871f131a 0x34b442c86d581a6 0x1a3447346db960a))) (q (q (w 0x7a234ec69d0db6 0xca45238511041e 0x64446780f311d2 0x15845ab834b1702) (w 0xd2c46741e986ea 0x232c5a2897c8db7 0xd2c46786fb8652 0x19043de871f0d82)) (q (w 0x23ac1bb81e9051a 0x1a7447782c306ea 0x17bc2348b9e83d3 0x1a7447781e911ea) (w 0x1b6e0c286da83d3 0x1c361ba837714e9 0x158456a81e515f9 0x44402088e90e1a))))) (q (q (q (q (w 0x1edc3fc87ab04d6 0x1d7c3ab8065131a 0x7a447380d30ffa 0x7a634e88ef0db6) (w 0x239434686d511cd 0x2b120f4c34b03d2 0x1c3236ac37506e6 0x34c10046db87fe)) (q (w 0x7a60f488a08e1b 0x7a442c83531475 0x7a636d869d11de 0xfd44bf876104fd) (w 0x18941b5469d8926 0x1c561fa89990d5a 0x27e442c86d511d2 0x216406989d50eae))) (q (q (w 0x1c6647381e906a6 0x1664395c8a30ff1 0x25442bf8065088a 0x27543ad89b712f6) (w 0xddc1b9837101a6 0x1b1c0f488ed11ce 0x1caa38cc71911ca 0x23944a88065088a)) (q (w 0x115c474883b0d3a 0x2d64389871f0daa 0xdc44cf89b70fca 0x233c1a9885906e6) (w 0x2442cc87190696 0x7a4476837706e2 0x1a7636a86c68123 0x24645086db0121)))) (q (q (q (w 0x26445548ac10afd 0x7a4476837706e2 0x246048871985ca 0x15fc4a88a910b79) (w 0x267c55489b70f3e 0xddc1b983711322 0x24447781e911da 0x1c640c983688e57)) (q (w 0x18a41278b590e3e 0x166431384650ff2 0xdc44c88aa90afe 0x267c3cf85bd0bae) (w 0x23b404888ef06ee 0x1cac472837303d2 0x64c13488ce8327 0x16f42cc85d70c52))) (q (q (w 0x267c554879f0afe 0xddc1b983711322 0x7a4476809111de 0x61442c40919142) (w 0x326c2e54193919e 0x267a0f4c3f5176a 0x9a61b98371175e 0x124c1fa8bc7067d)) (q (w 0x5ec22286a08c4f 0x4dc47a883b1576 0x2a6456d833f04fe 0xfd429b84eb138e) (w 0x1b52275c1610926 0x13ac350c8e908ce 0x158c0c886a089d7 0x228436382c309d6))))))) (q (q (q (q (q (w 0x1a861a988a089d7 0x239c350870d10b1 0x1b6c1ba837109d6 0xdd633f86c686e3) (w 0x23c41b8826911c9 0x184c1fe42698122 0xc842858193181e 0x233c5a38b4b06a6)) (q (w 0x1e7c3d0834b0bae 0x24447888a1133e 0x23a40c883748327 0x1f94389875d0d3a) (w 0x228413486db0ac2 0x64c47a42698586 0x23bc4cf879f15f6 0xddc1b986db04d2))) (q (q (w 0x642048c09111e2 0xd3c45c41938ac2 0x148c13740918122 0xdc62468b2c84d3) (w 0x61e1f781870a05 0x2cb2048c0911141 0x2fc06043738922 0x2f9c4b640bf8122)) (q (w 0x7448540c1860e 0xdde0f2862a86eb 0x12460b5895d06c9 0x60612c81810619) (w 0x19041c5847109a9 0x125426944d58afe 0x148e24380f289d7 0x4de28289b3026d)))) (q (q (q (w 0x5aa02fc1a500bd 0x13740a141a595d6 0x2441ae85328287 0x19fe0bf886c8a67) (w 0x1a765478c1d01e5 0x1a741f983ab137d 0x70c10e43f38ac2 0x2b9414b824b03ce)) (q (w 0x125c43187590c9e 0x291c63683f3036e 0xe720e1c5610d3a 0x137401c811b0032) (w 0x24423c86df0402 0x79e5588b9a8237 0x222210ec3430489 0x9160d681b319ae))) (q (q (w 0x1a2214bc53f1491 0x2442a784f3077e 0x79e0f38512873b 0x5aa1f9c09115fd) (w 0x237a167c2cf13ca 0x16ac0ef451384ce 0x21240bd886883bf 0x1a766b388c88a7f)) (q (w 0x1a8646f816f157d 0xa2411181f719b1 0x257c30f86a112ca 0x21a449688910dbe) (w 0x24446f817902de 0x244c06986de82f3 0x1a84163895e8d8f 0xd3c464816f0dbe))))) (q (q (q (w 0x21a40888b0514da 0x4ce099812f0a7e 0x1e4c39e83cd128d 0x240c59d85b5084a) (w 0x12ec07983bd00b6 0x284414864d0ca2 0x2c29b80e701b6 0x140c2858ad9125a)) (q (w 0x16e04884990266 0x159c22943cd9a1a 0x8ec40744538122 0x1ec429810f0406) (w 0x20240cf802f0102 0x297413f80b308a6 0x1b7c35f844509b6 0x24b444887e507fa))) (q (q (w 0x21a406988690a16 0x4cc28183cd1a5a 0x232402d89130932 0xca41a688de80b7) (w 0x194432d89470d0a 0x126409985030a16 0x19340dc81728477 0x1c44089e90476)) (w 0x5d409984990016 0x23b80b6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14161666199),(13,93702598165047054264844328),(14,995415378846400626),(15,1139531664219070610),(17,579425457007256649777099194423),(18,118211393142935),(21,34155844162791870432559133),(24,139104395567159),(27,14362787926),(32,10551947485560401297439),(33,129208119894130),(34,544759510679432752772762730642),(35,6494024117452704669832),(36,66498410321676530493775905),(38,10604380193),(39,76170370235879774340169750),(40,936862535705043083),(42,563012082002829344),(45,72543629670517989203378208),(46,1058470171944542347),(47,4219246335129845098607794199806088),(55,71334740848004539675189385),(58,12214255649),(62,2089335804690251615226250368565254),(67,37782621509036969098993693),(68,16980443317),(69,68312352552529565769334898),(72,67),(76,8117414157133615882380),(77,1080985420496978064),(81,66801195282514881545879698),(82,1098993768202395762),(84,71032989125554132969971885),(86,1139543208419901470),(87,1139544862318485692),(88,1085481872895893649),(92,923349534779777160),(93,8117553796209922244754),(95,15089589791725851959306),(96,517959040815742998),(98,963870386419859479),(99,8855256894083166822423),(107,118477903405421912725274630),(110,1139532211961094177),(111,7896026205551489409078),(112,1135007166018027574),(116,66801084584032741841150098),(117,105563586494497),(118,94906506713487256444092446),(119,1085496717980836020),(121,14228750536),(122,1657386792527913033),(125,12214255646),(127,63228495937591),(128,139103053766856),(130,287),(133,7416419864085382987921),(138,176477790928928),(139,14026506272),(141,2332729671694228797331117286088726),(143,12765628834200420605963),(145,16980516942),(148,8560329705974331482318),(149,101709188038688),(153,1080984317495238768),(155,8117553791811875733642),(156,623988277804270923362629533844),(157,16979476537),(158,4612095891075603095574),(160,16376463417),(161,623987671570054806217725042710),(162,1445724207648178236),(163,4612095889976091467798),(164,117279012875835595676778534),(165,68725584298016),(167,563014282167058464),(169,57491443542417847953778846112267100186),(177,14351864145615215878150),(179,1139539913509396685),(181,1288047087694594070),(182,127008023109782),(183,1080969474155085885),(184,986406528108871734),(187,1288059732078338073),(188,594269253126197786215488634898),(192,508942495779119121),(195,4766911016672049768654339180806282),(196,8707921672962785812686),(197,14020088496555383291949),(199,10604478497),(200,1017933926738870386),(201,8671010166568364982386),(203,83020845875255),(204,108202661326179745518772275),(206,53199119357155449502834823),(208,1080983771161509969),(209,869298093518168209),(210,2213798457623762386966),(211,309519165923766794971609792538),(212,9298244509316899528908),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416425255046),(221,124804368777350),(222,14905419600110310195234),(223,95117554827398),(224,99515601338502),(225,1058472920454709362),(227,1139543211708235809),(229,359),(230,62129386946608),(231,194620672491619),(235,1135039612752470131),(236,1324114368224616454),(237,127008761045161),(238,1040418382992457758),(239,127008022798471),(240,981896329801457810),(242,132505379938449),(243,9335137998015014060238),(244,9298240006267967594703),(245,1035927981128999046),(246,1139540462795325640),(253,1612345298024603689),(255,581898013867880926772034002967),(256,47834259308566),(258,1085494517548048529),(259,85219869163575),(260,172630640795674),(261,1999017),(262,819754099772031030),(266,1342130966025822218),(268,35737819283481),(270,76473265746556739791331473),(271,16174932113),(277,117570471175457090184601610),(280,1396179110094749718),(281,58337017197027276717432967),(282,1900601),(283,120960977133715),(285,72543629670524588487753840),(287,981897979068268571),(288,139102986281074),(289,138554573168781),(290,1612415116274950179),(298,450647957179637360568880545809),(301,247607352588871973286095110160),(302,108211921663782136115421222),(303,810745251450986635),(305,517973337956999210),(308,76473413581743399508738248),(311,9335133493865228107976),(314,10604445729),(316,1612422822251782214),(318,1135012671898681521),(319,121510733349021),(320,29922832695026112912244742),(327,72846525446938669354721487),(329,139103053611165),(330,517972787932479526),(331,9298203963175954677875),(332,100617327632498),(333,100067639189650),(334,100067639189619),(335,1049465721200238745),(336,1139543212648259698),(338,8633940996796946661425),(339,129206509478033),(340,112443752373284640605765714),(342,1058472919582457970),(349,815239503753166984),(352,120410416431258),(357,8080493645739030790198),(359,16926990841650492131721238),(362,103367400792108542871592982),(363,118207903088787),(364,130306088231117),(366,16174620825),(367,114363102470279),(368,11437373169657520209951),(369,1585317101915709472),(377,9335137982619569078350),(378,12886081569),(379,14831714336),(380,6752269527285920612497),(381,131952066560054),(384,9335137998015416565948),(387,63779392602162),(390,35737886392352),(395,71952335094392443473864382451326074903),(399,94909974516711234795290650),(408,112443752373284640605503538),(409,67959316865511071794822338479277752352),(410,1049465171444646094),(412,70730646814484620961644594),(414,7600923335263932317728),(415,1139531116342493384),(418,2398328961400091959318),(419,33801217365466830882112354177482867187114928603170),(432,1666466566462398514),(433,16980517071),(434,1441187618913452064),(435,1441187618913386528),(436,1441187618644951072),(437,132505379938511),(438,9003002017000365203609),(440,124259512524914),(441,124259109331058),(442,1139530566922256498),(443,1085497266796888209),(444,1139540462795292786),(445,14794739153262386675778),(448,138552492499059),(450,134156526600392),(451,1139531116678127770),(452,98967590625448),(454,120960977551443),(455,555396320233986056471557229193251877568522),(458,623994324019996184869802205299),(459,12765664863547799822362),(460,1630361895557480459),(461,986399382491603098),(462,14315155341340563955791),(463,199018785882147),(465,409857804808216601),(466,8523382168583935721586),(469,15168086130),(470,9335137998564300038289),(472,1058472917770510450),(473,2028466291749552967052929053900806),(474,503638508409663170661393010583121042931746),(477,101716369694873),(480,1139539913844637810),(481,30226503095043413757911069),(482,20771479611373917140704617859555655714),(485,121510330515570),(488,1017928976721657970),(491,31738066224962816010682402),(494,2028466291749516073564784185065478),(496,98967926169768),(497,12175256455500821782538),(498,8043744285425212391538),(499,1753174),(501,1135039612953428137),(502,132505312788664),(505,2028456387322359838346022978994186),(508,116562259992721),(510,6174670880),(511,371),(513,1040451924674601105),(520,9335137998015349252265),(522,7674534665130150518817),(526,139102919499964),(530,1080950779503976473),(531,1040455773166362759),(532,1819518574713471015),(535,1085494518219145330),(537,104584701379487241093767187),(538,68723839205408),(539,968390482009923719),(540,98967590600871),(541,7416298266895443984529),(542,7674638256168789745799),(548,16174940329),(554,2292159898610926715681485860773922),(555,1441187618644811805),(559,9298240003518852825203),(560,563012083009577008),(563,347),(564,132506654744751),(567,76472712533408804746010738),(570,2332724718724998253256490438705158),(571,116010692018355),(576,12470404365078758055954),(577,282280555275775397087943393298),(578,18943588250979731433760804757630607382),(580,118211795902578),(582,120410819158130),(584,19647258430245742634549270),(585,120410953375858),(587,118211661160562),(588,120410684416114),(589,69521278363136448215449715),(591,130306356666570),(592,981901281160478835),(593,869296444452053127),(594,100065759387702),(595,2535583484941518327436832332333088),(599,1711436585126035485),(601,1139543208688459933),(603,1139509673315336306),(610,12765556774404071047191),(612,66496823744058005826723980),(613,1540278906820018198),(616,968389381894381715),(618,7505377983404543734616880419979314),(620,1139527816330846322),(628,15503532185),(629,120410952876179),(630,5111761486349040004923325881384992),(632,1558296054712647754),(633,14315123812294747291714),(634,1558296054712582170),(635,1558295504352788506),(637,76171219006820939109875827),(638,139100301918322),(643,138551351279677),(647,4612203982418153496602),(649,8855234388731628486720),(650,118211594494136),(652,1010265461218737063579445624861),(654,1040448626005434482),(657,986406530055766216),(660,1085484072322039984),(662,381),(663,563012083009683516),(664,4612203994514123972650),(665,2292159901028889030869387816869922),(666,1657386792527601681),(667,120410952876146),(669,68727262109756),(670,129207314800794),(671,1080950782457413665),(672,3394561215127013769238),(673,8855491084563197567006),(674,1058470170803470504),(675,2028436574841048480573492880998431),(676,1099005317906882770),(677,12618090908207934595091),(678,31243321878943707634555287773012210295862385197087),(683,193520221159456),(686,194621209395299),(687,15705333875),(688,129208120270962),(689,15705358563),(690,15436898419),(691,963203791195251657568768147473),(696,124806650757288),(697,9298244509318241820877),(698,76472638710391065552306209),(699,58830449360938),(713,563013732679901244),(717,9335020892325443477618),(719,307042076882487431396084695084),(720,1139543212648169648),(722,911200040096166714917453103134),(723,1085494517749383337),(727,1035946126091075698),(728,13490389161),(729,8855486620552029077654),(732,1099004767345721550),(739,16175128633),(745,1062978719843696715),(753,579393721486876025016562384936),(755,8523364151436110266482),(756,52174227238944534280821267149520715782),(757,1085484072388919469),(758,13429788193594314154028),(764,86871082803233),(766,66496713050082214595928203),(767,132505379643537),(769,9298240007368015610001),(770,1085494515870302376),(771,1139542662825083061),(772,138554036166771),(773,1135039063399170220),(775,869298643206906003),(779,1657386792527921232),(780,1657386792527921200),(781,1657386792527724592),(782,1657386792259289136),(783,4026875930),(784,1099010814659674318),(786,71032472535644279485292658),(787,9335110967620418527346),(791,127008761307337),(792,1666451723256750181),(793,16980050101),(794,199018853261347),(795,4612203982968177786906),(796,132505849684173),(799,118211191832690),(801,8523391177982414659698),(802,35738154893343),(803,1139539913106628796),(804,139103389237362),(805,134155586650226),(806,134154512908402),(807,124258908258418),(811,2535583484941555220924979214688290),(812,1585329197415661585),(813,16980549746),(814,16443416690),(815,16443154546),(816,50583642456090),(817,1139531664151781490),(821,1135041810433212531),(822,127007486189713),(826,1085494517749317746),(828,968390482010407057),(830,16979476573),(831,1134993975837728793),(832,1711436585663037532),(833,1711436585663037500),(834,1711436585662906428),(835,1711436585126035516),(836,481935193277063238),(837,916146359274931756155043266610),(838,15503909071),(839,12765628834200420999199),(844,16174686377),(845,2028429147199668962060237315063814),(846,16107044918),(847,563013732679901276),(848,8855301932278463528992),(849,14430150770),(850,1855545174051389472),(851,34155991687204313848217632),(852,86446092128594904578514970),(853,14351864145614343323654),(854,1035945575932575878),(855,14499438098204019736582),(856,14647012050793696149510),(857,14315123789751604543522),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,3449143),(862,856730678146176996343339253852),(863,3514655),(864,3547451),(865,7018293144695921571928420030791706),(867,72543444887774695153459226),(868,1139539909952118898),(870,3318043),(871,93694961028352953788129307),(872,1103501769634365555),(873,118211392749703),(876,118210990121095),(878,247607352773352924822072737816),(879,17594266632214),(880,14499591230488700059682),(881,30226318708690562383888408),(882,14794739135668052885538),(883,14499591248083033849922),(884,129206173704365),(885,981900729592725619),(886,10884029392041627942946),(888,6789217058629136621718),(889,139102986403954),(891,120410952753266),(892,70730646814520904912887872),(893,6491148537296380846006412413165600),(894,4612194984015327617103),(895,8670987648570161209459),(896,1711436585662898236),(897,563012083009781840),(898,68726725247041),(899,3547447),(903,3416379),(904,111829881547431942942285874),(905,3514715),(906,596758131813944331851816747122),(909,1711436585663029293),(911,3547457),(912,1085495067438080145),(913,145657469730896576173971670838614411132946),(914,3219787),(915,14647165200672710262850),(916,3318099),(918,15052993570294320398402),(919,136123914217833421882641177194564117676038),(920,1837523629387644994),(922,14942313105852063088706),(923,12212194965348715659298),(925,71032952232058840738758770),(926,413),(927,3948067152569081397327),(928,3408064),(929,72542633438249964670287902),(930,3514703),(932,1085494517279613073),(934,3187027),(935,1080983764852793371),(936,1035908187906162790),(942,3514711),(946,2250755008810415546393),(947,70121940730183292480176150),(949,132506990731472),(950,792375319291987964199147216928),(952,2515266406971510306941989988876316),(954,1080944184179867760),(956,9335038907277064642675),(957,562999986569347103),(959,8486497689285240144072),(960,1053922586415644778),(963,70730278001249820706267283),(964,990912328974876819),(965,1072108970797933207916078432278),(966,1414193508939915290),(967,132504910127280),(968,4665429634943430185911639445045382),(969,139102315233394),(970,63225609928730),(973,3416427),(974,37783174906858880702349334),(977,761196308224721041),(978,1085494518957662409),(979,116009685147786),(981,10551929453568162258970),(984,1080977172481056822),(985,1139539913509404845),(987,3416435),(988,1058470171138973835),(993,1080992017700995275),(995,3394610777812726177814),(996,12322934004626561294410),(997,1062974317032202355),(998,819740897712529435),(1000,123323641973908741550309414),(1005,7084342444709699977249),(1006,101717040849042),(1007,563012083009585200),(1008,1080959577744744497),(1009,118211795427475),(1010,428),(1011,8597002492448422625334),(1012,37782916774058281973399612),(1016,6789217058629136621704),(1017,37783101309046965024325649),(1025,579425458704447166655320440862),(1029,562999987039109151),(1031,1080962878159519856),(1034,132506655146150),(1045,927841588460568607),(1049,1288047087694618646),(1050,15089733908563597942790),(1055,26296202859679909463449626),(1056,10552519480644684996630),(1061,76171219020334484220420210),(1070,7932820613957418115208),(1077,8117288054694178029595),(1079,114859759342597481028821024),(1080,1288079523354763286),(1082,819735405792378934),(1084,1666447868322136114),(1086,927840490828922958),(1087,8486430102296889712670),(1088,416),(1097,1441187618644819997),(1098,7505070978810781986962331767668786),(1099,981902930159935603),(1101,1135006073687965820),(1106,9335133491665130946729),(1107,9298244509318174343339),(1108,139102516641949),(1110,1139543210634641553),(1111,1035949424760234190),(1113,16174686353),(1125,1441220604597829664),(1136,105555331112985),(1145,1053963273782313099),(1147,990912328639283339),(1150,32040223802813787805122570),(1156,8043744286519219970071),(1157,16980344946),(1158,131955220938833),(1159,132505044066449),(1160,711652309847171095),(1163,106394770266968804477763616),(1165,981883686357368922),(1171,4612194984014521819165),(1173,1053941280395296874),(1175,1058472919582482546),(1176,7505070978810781734718419558088734),(1177,9298140884735168348190),(1179,1139543212648112304),(1186,66498004475292510776819745),(1188,1080977173152145472),(1192,1504246261309063238),(1193,1504264403250921542),(1194,9298140877039459754015),(1195,1012669107979486758199131250722),(1196,1558296054712582175),(1197,13893189833),(1199,4026941466),(1200,1558314196654440474),(1201,113813212446865),(1203,1058473471284658290),(1204,118207567519858),(1205,1035947767907999771),(1206,30790016974870),(1207,8855301933380122583070),(1208,262466865186225991416331452422),(1209,32039412254177977467813894),(1211,1080950781651853342),(1212,2028471243509045904173143140089885),(1213,3481959),(1214,1441220604597764128),(1215,1058466873409683663),(1217,563012081130143773),(1218,8634112159971199967296),(1219,508942496047562769),(1222,3547423),(1223,10551947485561072574495),(1224,420),(1226,1080977170870444062),(1227,105563720646689),(1228,129207314809039),(1229,118211527385238),(1230,9335151499467107565724),(1231,424),(1232,1135026966689980494),(1233,16376045721),(1234,1139543212648366288),(1236,64987511238522682488291475),(1239,16980025497),(1240,3514721),(1241,120960977551507),(1242,8670956121169920614514),(1243,3481935),(1245,414381199335882783),(1246,13892198475),(1249,2842939),(1250,2580767),(1251,1058466873409724530),(1252,827043686533867342118183862342),(1253,1134987379708313724),(1254,864771402066083904),(1255,8296332496021207130562548075782162),(1257,55497419007054343473973257905663180870),(1259,777458384895057659619990446120),(1260,1504253408134668358),(1261,1062978719373934731),(1263,6641625099887354978334),(1264,72542633438249964938723358),(1265,1292580927314640918),(1268,3416445),(1269,869282699281596552),(1270,14315123807345938333762),(1272,16980050034),(1273,139103388975218),(1274,1062978720179241074),(1275,2028466290842674116885172300431366),(1276,3416411),(1277,1139544860908757149),(1278,139103389007986),(1279,16980443250),(1280,1135026962529230864),(1282,13825851550),(1283,131953140301878),(1285,13577366650333239771216),(1286,454634856505781752285016908601761049657410),(1287,13651113095329869389879),(1289,27808651527870649867649046),(1290,8633787858466026315806),(1291,16979927154),(1292,1396179110161997862),(1294,1049465171377447046),(1296,8670987641972487217325),(1298,132505111175335),(1299,58035080966602087740874785),(1300,8892371099301103386797),(1301,11585118278275161276447),(1302,62266394973562410019053594),(1303,981884777949028379),(1305,120410080493651),(1306,3449203),(1308,7084382987553988771984),(1310,134155586682994),(1312,7674750867052342616200),(1314,1135037413930401964),(1315,129207784546474),(1316,138554036093043),(1318,8154429267762761384050),(1320,28723126303),(1321,138554639982707),(1322,927828395126538267),(1323,1058466323385409671),(1324,563012083009732650),(1325,50032946708506),(1326,1080950782457413659),(1328,129207784136843),(1329,139102986313901),(1330,129207314800838),(1331,8892393606303452627088),(1332,1139543212648317098),(1333,1085496717980590253),(1334,174),(1336,132506654974128),(1337,1657386792527921231),(1340,1135026963468754974),(1341,4362469405),(1342,810742502202261534),(1343,139104060407989),(1345,1103499570611110003),(1346,7121204408760111603852),(1347,864790096045736000),(1348,1414166020477935645),(1349,13355960682153647882282),(1351,118211795402866),(1353,1058472916428152946),(1354,481935743771099215),(1355,14020088508102268911676),(1356,1058466323049865370),(1358,127007486197895),(1360,8634112154473641828406),(1361,118211393167510),(1363,1010262439420710375717817466898),(1364,3449191),(1365,127008023109834),(1371,8523413693231168536710),(1372,14020966716625669070880),(1374,1103511116020621519),(1375,35738154893344),(1377,860217),(1379,63225945579546),(1380,12765664862997775466527),(1381,1080950779504238625),(1382,1058472919313989746),(1384,1585329197416046624),(1386,1017933926604423282),(1387,8486466157489234174016),(1388,120410617782426),(1389,1058466322848080019),(1391,9298240006267967348906),(1392,2028466290842674116885172300537874),(1393,68725584314442),(1395,127007620407462),(1396,995415378779332754),(1399,132506655039602),(1400,139104597278893),(1402,50029926801430),(1403,73752592532275843088703636),(1404,1139539913509036205),(1405,13356005721448725102666),(1406,132506654998704),(1408,9335070435773527801970),(1409,10551947467966671740953),(1410,193),(1411,1558361475721682975),(1413,1630431714076123171),(1414,9298244507666289762484),(1416,1558357077675171922),(1417,14462504088657352523800),(1418,1139539913509298381),(1419,7707625168855826912316078384808002),(1420,1080977169931173919),(1421,16175128760),(1422,139104328925397),(1424,7453250304037310570635),(1425,1139543212648366256),(1426,61146779970955291979548794257175543842),(1427,916185044347752594079337824283),(1428,11812552870),(1429,563012080190611473),(1432,14430126215),(1433,12147957874),(1435,12322906976431257542726),(1436,1135039612752388211),(1438,1612422813930242118),(1440,35365286459720864111280180),(1441,128655813328926),(1442,6368961373795884011952043695988785),(1443,139104060145778),(1444,292766964819165209),(1445,139104060407922),(1446,981902930495455347),(1448,1837523628649365529),(1449,123616834470152191827386402),(1450,1035946125889749192),(1452,432),(1455,1558296054712647711),(1456,1040455772629491847),(1459,139103791669429),(1460,1062978720179503218),(1461,13577366650333239771215),(1463,127558852821161),(1464,15503999145),(1465,16376537319),(1466,23576488605835282576654342),(1467,1134993977985957921),(1468,1040451375120064627),(1469,129206576603275),(1470,8117553798412569755763),(1473,990912328102027403),(1474,129206576603341),(1476,139104396042453),(1477,986406527370879090),(1478,132506923425997),(1479,13208386729564038815782),(1482,132506654998701),(1483,1085496718316142765),(1484,11806208974138932191257),(1486,128106460790951),(1487,132506990731440),(1490,569518312461471699435135221875),(1491,990912328974811250),(1493,31738066224965565326655522),(1494,8043708236827587764246),(1496,9298240006267967611082),(1497,517964540790104090),(1499,12766097217358364532767),(1500,14430027799),(1501,1666466560019808338),(1502,63225677144086),(1505,8892262983769364078737),(1506,1022418831782772889),(1507,129207314800841),(1508,9298240006267967209642),(1509,72542633546340757733769238),(1510,129207314800711),(1511,203417369329699),(1512,1053929184693141537),(1513,995415928602190022),(1515,9335151511563212128460),(1516,103908211359776),(1518,9335110967620351402099),(1519,111229698818183583326920775),(1520,127008761372873),(1522,1507445),(1523,958521),(1524,12765664862997775073291),(1525,76472675437228434505547921),(1528,14027399352),(1532,1396179110161997846),(1538,277328793864097631546246447120),(1541,16174743721),(1543,35738154827808),(1546,119857236664347),(1549,118210789040281),(1550,127008023060630),(1551,8892371099298955641000),(1555,846853145309220564801958363154),(1556,8670956118424497135763),(1563,34759827299621232085032989),(1564,157232243384342),(1565,833265447470293131),(1566,1058466873409249419),(1571,12765664862997775466522),(1572,916177787583101432530488442964),(1574,1085496717980950733),(1579,1630361895557636173),(1580,1067467472507240593),(1581,14942425704639981224002),(1583,1396146124410241031),(1584,1058470171944280203),(1585,15053106169082238533698),(1587,1414224299627569205),(1588,127008761258150),(1589,16980345013),(1590,127008022642823),(1596,11585046229479498154034),(1598,1058466873409659027),(1599,130306826453197),(1600,7674750846159474008204),(1602,14429085719),(1603,66498483964537087903039633),(1607,68723839221802),(1608,134156593717432),(1609,35737349390365),(1612,16174686381),(1614,15570763893),(1615,15570214969),(1618,127008022716551),(1622,16175128693),(1623,39216688545572550453213172169052496012),(1624,1085496717511073962),(1626,96768768655403),(1628,96768767647783),(1630,66196547657538609962229900),(1631,55617266144289887205113992),(1635,1085496718383489169),(1636,7674566196924947456136),(1637,1139539913106604205),(1641,1139539913106366621),(1645,8855491110951476633678),(1646,134155922120857),(1649,13651108582384393183287),(1650,70728027219221609805037674),(1651,1135035763588415581),(1653,105563720744993),(1654,72846488535428975929393296),(1655,1139543212379734221),(1658,1035907085978165279),(1660,105563317084191),(1663,869295894763380881),(1665,1135026961186545691),(1667,927847086958968896),(1668,8670987639219748421766),(1674,9298240006262598221958),(1675,105563720712225),(1681,56825306493165181198278796),(1682,927847086958428193),(1683,1139531116342124698),(1684,1035933478015516705),(1685,7084261373319203307553),(1686,159),(1687,864795044720509084),(1690,66195772885280314973274145),(1692,1049465170840576134),(1698,981863889644412959),(1703,981890282486972449),(1708,1053947876525031457),(1715,183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2377796 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202446f802f13d5 0x20a40598183030a 0x21a429f842504fe 0x140c02d81750476) (w 0x29b202dc4990266 0x99e1b7823b84ce 0xca4328852d0d09 0xd2414c88df0c9a)) (q (w 0x142c3c989470932 0x16c14c81330a06 0xacc339405b8932 0x29b41a7805b053a) (w 0x10a40ea86b48533 0x24406982e105a6 0xdbe27c82c08567 0x24ea0bcca5d02f1))) (q (q (w 0x156c0e883cf0b22 0xe2c32082d30882 0x264410087b70d76 0x244c23880d31102) (w 0x24fc1a98869092a 0x16c099853d0abe 0x123c1f480f3140e 0xd3c14688c886a7)) (q (w 0xdbc282805b06a6 0x22021a9ca6d0266 0x9fc281436f8e1e 0x264435d8c5e879b) (w 0xba417386b302c6 0x237c434892d1122 0x8441468bbd0122 0xc6c18c8a99127e)))) (q (q (q (w 0x16c14680bd06de 0x251c46f83291a5a 0xdbe09983531a4e 0x5f6061817d0f39) (w 0x16c14c82b70539 0x20a4175817c8533 0x237c1b780ab0166 0xa64696886900b6)) (q (w 0xd4c69389470586 0x2ae536834b0266 0x34b4055834b02f1 0x1a74536805b010a) (w 0x5f606d84d28157 0xff214ccd670531 0x764223839313b2 0x1ad435b86ef0e62))) (q (q (w 0x1d1436f811d00d2 0x237a14ec0910fca 0xa7415bc185160a 0x25b435d82d303e6) (w 0x24b444880851322 0x16c14680ab1206 0xd4e434891301a6 0xdbe61c89c51511)) (q (w 0xf321a9c3530d39 0x25b442482e50a2a 0x21a441480c302ee 0x232414687e50d7e) (w 0x2cc582817882ef 0x2146b381771352 0x125414c805b0266 0x5d40b9417786a6))))) (q (q (q (q (w 0x251c29581588533 0x232c19080b3032a 0x1cf438b8abf0d42 0x4cc0bb834d11be) (w 0x9444bc855686a7 0x24b4448890d14f6 0x66c42480911012 0xb9c1748173032a)) (q (w 0x244a0b9c34d11be 0xd4c0b9819589d6 0x1cf43bb80ab0532 0xbec099817701b2) (w 0xd440bb40d982ee 0x5ce1a681768267 0x2f2c05e80c70329 0x16c06c813302e6))) (q (q (w 0x144408a88ca80b7 0x1d3c14682ce818f 0x15c1fc8c8081b3 0xadc3634115833e) (w 0x34b44348d671192 0x19c030845a8267 0x13cc393822b0e96 0x13d20b9c0910a1a)) (q (w 0x1b5c24189f9080e 0x14440b58a130a82 0x251c0bf84e109c6 0x28406d87931052) (w 0x24b404284d3017a 0x130469688691242 0x28602d8133092e 0xa099c0910d61)))) (q (q (q (w 0x24435a40038122 0x65604886b682ef 0xdea0cdc0910ee1 0x24439a42518122) (w 0xade04889ec8533 0x1b9a17dc0910e59 0x24435543518122 0xdee04886ae86a7)) (q (w 0x2c5a1e6c091139d 0x2445a043cf8122 0x1096048854c880f 0x20d2229c0911419) (w 0x24462d445b8122 0x123e0488c628907 0xe3a043c091010d 0x244115438f8122))) (q (q (w 0x58e04881628457 0xaa270c0910b3d 0x2445a8402b8122 0x13ae048872289c7) (w 0x151a279c0910e5d 0x24437144f98122 0x14b604887308a2b 0x2dd21e1c0910785)) (q (w 0x24422a453f8122 0x1466048851888ab 0x159a1e2c0910789 0x2442f445418122) (w 0x1536048869a8a8f 0x2ba2048c0910909 0x5ec1e140a38146 0x54065819482f7)))))) (q (q (q (q (q (w 0x1216089861e8787 0x127c53f87910d2d 0x256c19f8101090e 0x359c025834b0262) (w 0x159e00283f71556 0x231c03a88c109d5 0x6c4144829110aa 0x7ac0f7895f158e)) (q (w 0x2b1c45b41ef800a 0x9341278c0f0b23 0x159402e81ef0b3f 0x33ac2b385070222) (w 0x2aac6b3804b0696 0x7be098813507ee 0x7ac30586230499 0xf2c14d81c50392))) (q (q (w 0x107c2b185390ba2 0x159c0f78ba70322 0x2c002804b0262 0x359c1fb8aab087e) (w 0x167a0e2c3f70582 0x2a0c33781c9973a 0x23cc0e4860883df 0x12c088800b03de)) (q (w 0x14720e4c1310a0e 0x7260e481ef891a 0x22dc46687f30fe9 0x1eaa1e5c8c9118e) (w 0xf2c28ec0d313c6 0x107c27f847113c2 0x256c0e480f307f2 0x10fc22284430716)))) (q (q (q (w 0x7143568d67006e 0x33ac08883f7000a 0xd2c0988507026a 0x75c59c84fe8393) (w 0x7241b581ef0797 0x714356843f0886 0xbca0e4c3f7000a 0x1de41bc41ef885a)) (q (w 0x4040f7826f0842 0xfdc21f895b0392 0x4d61a58135038a 0x231c41b89271199) (w 0x127c55e866e8393 0x4d402e85d10b0e 0x12c1fb86ad0886 0xfdc16081c5000a))) (q (q (w 0x31f4684405d94da 0x26cc02e81bb00ba 0x137426d819a826b 0x267c4db83fd13b2) (w 0xd2e0338194838b 0x9b444d84a3197d 0xa402c807904e6 0x60c0c2880d11c6)) (q (w 0x9b6436817516ee 0x272c016860f0131 0x238c0ba826d00f2 0x1640bf882d030a) (w 0x2ddc4368183101a 0x1640ba807f083e 0x2ddc4368183101a 0x26411d88e28133))))) (q (q (q (q (w 0x21b40c1880d030a 0x3cc1d489ca8133 0x272a04ec0b7013a 0x41c07980210fc6) (w 0x135c269809d0876 0x20b404c817516ee 0x60c40640218cfe 0x2e3a010c86d0042)) (q (w 0x276429640998396 0x27606684c7079a 0xc6a0e5c3df0731 0x237a11dc319007e) (w 0xa43ba426d9596 0x67c084810d0166 0x257c16386de84e7 0x97c05a8d2286f3))) (q (q (w 0x25ec51a83468733 0x2644186855b064a 0x24fc21a8c0f133e 0x3621efc891125a) (w 0xf9a1fbc2eb0186 0xec47e416d82da 0xa344af8795064a 0x13ca221c2e705d2)) (q (w 0x1c5c38382130eda 0x127e39e8b590f2a 0x2244496893b07be 0x127c27c44a3927e) (w 0x24b4251868d1206 0x2afa24fc93f1122 0x364067849f064a 0xa343a7883f07ce)))) (q (q (q (w 0x141e3a78ac6893f 0xd403082731011 0x22440b580bd0456 0xba43598105820a) (w 0x1d3c448892d05ca 0xc9419183f71052 0x9ce283835702de 0x2244359874f0209)) (q (w 0x240a082c16f125a 0xf9c149889700ce 0x127c41f822b19a6 0x1d3c448828d01b2) (w 0x28c346856281b3 0x1f74326864b093a 0x1364379865b0d92 0xc2c40780d90142))) (q (q (w 0x1d3c16181050606 0x24b444886b30642 0x237c194894702de 0x142c583864c81b3) (w 0x1bcc32d89f90fba 0xfdc36b80a113e2 0x251c06c88291606 0x1d3c16188df0652)) (q (w 0x1a1a050c3211242 0x16ca06cc32d0412 0x1aca082c9ff142e 0x9ac289420986a6) (w 0xd5e2b083d086a7 0xf46436818511c5 0x127602b834302bd 0x181226cc30b021d))))))) (q (q (q (q (q (q (w 0xb765b982dd0cd2 0x1362289c5710a89 0x265c0168ceb016e 0x20226cc1751a2e) (w 0x345c01684d903ca 0x9960ba8265132e 0xc7618e89c3072d 0x29e210dc21b13b5)) (q (w 0x7321cbc50b0d2e 0x2eaa26cc30d1586 0xda41558545878e 0x2dca2b3c71706ce) (w 0x14fa2cfcb1b057a 0x11fc4b845b38076 0x26844b08661007a 0x1f94389887b120e))) (q (q (w 0x169e13b85a688ff 0x54a2f4c12111a9 0x35a0a9c6df02e6 0x11340a940d786f6) (w 0x1f9438984470896 0x38c01482ba82a7 0xaee24a8c2882e7 0x3a1bdc6510a75)) (q (w 0x3ca24ec0b3093a 0xfc41cd460f874e 0x120e24181bc8c47 0x292325c73d0f59) (w 0x108c03c40a5892e 0xea452040818102 0x16402b80f30012 0x2c1420a8996892f)))) (q (q (q (w 0x34b45828d171a5a 0x9d66968274882b 0x43408380b7092d 0x38c4cb802902e6) (w 0x2c140ba841504ea 0x34b45828ceb1a5a 0x136696804c84eb 0x2c1402680291a2d)) (q (w 0x17446ac40299a5a 0x1434b80210fbe 0x93c21080b9088a 0x80c004823907c2) (w 0x3cc0408173021a 0x2dc0f2826d0db2 0x345c01480e3020e 0x2c144cb827519d6))) (q (q (w 0x3cc0748d2d02ea 0xfe400386d91662 0x5d40718107016e 0x265c6758d170052) (w 0x1613a8b051a5a 0x1e24a812f0a01 0x140038b831a55 0xe62004cb0519d6)) (q (w 0x83c02383190642 0x2d643608a6d1642 0x34ac0298175051a 0x345c0178ceb000a) (w 0x1ea014cb05132e 0xa403a80e51336 0x9fc017805302ea 0x17452689971a2e))))) (q (q (q (q (w 0x1469581310012 0x9fa014cb0519d6 0xa406d80b30876 0x265c6758d170012) (w 0x15d40104009960a 0x2c06d8495025e 0x865828ceb1a2e 0xbc03c825f14d9)) (q (w 0xfc405a80b701e6 0x34ac29580530092 0x140ba802107a2 0x2c144cb8ceb1a2e) (w 0x2d413e40218012 0xa602985fd02b6 0x1ec03c83c917a6 0xfc465e80f3005e))) (q (q (w 0x33ac68b817500a6 0x11e33d8b05132e 0x13613f802f10b9 0x1340ac82b50271) (w 0x34ac05984951352 0x345c0028175008e 0x19ec582899719d6 0x33ac00480211a6a)) (q (w 0x266968005160a 0x2ef2010c3f9087d 0x1282023cac706b6 0xe0c20f84230992) (w 0xd0c1a0800c809b 0x11ac2f982dc8103 0x17f205cc42101e6 0x7940eb80e3816e)))) (q (q (q (w 0xa407e87da81d3 0x3a4235841f0bfa 0x345c0ba81890f96 0xd5c4cb8ceb00a6) (w 0x2e406d84cd1a56 0x141db80091ace 0x34b45828d170792 0x13405384a081d3)) (q (w 0x70c59c846b0706 0x345c0ba80e909a6 0xf2400283b719d6 0x1366968b050012) (w 0x134074c6891ab1 0x34940048d4f088a 0x1361c58d2d160a 0x334c27485710311))) (q (q (w 0x356414989af0172 0x3494222838b0d12 0xf2400283b71a9e 0x34b45828d1719d6) (w 0x1d2026c04d0012 0x122426740b99ace 0x12d44358046820f 0x5d426b84cf017a)) (q (w 0x7940acc0b7020e 0x14c68b8c1b00ea 0x56e582899719d6 0x97c03b8c3b0fe1) (w 0x7ac4fa8d5880ef 0x12c27b824d07b6 0x11ac0ab84210222 0x1e4016802f01fa)))))) (q (q (q (q (q (w 0x349468b817500ee 0x29b44cb8ceb00a6 0x353c03bc7e50e26 0x34ac0ad8d171836) (w 0x2d3423884d7000a 0x2c1469684cf0146 0x14c0ac8009009a 0x265c67580051a56)) (q (w 0x345c0268c1b00ea 0x135a03ccb051a5a 0x345c026807901b6 0x55a026cb051a5a) (w 0x1c4079841f05ae 0x36c0ba885d0876 0x265c6758d170166 0x3a2038cd2d160a))) (q (q (w 0x7cc169407996d2 0x1a24155870711fa 0x1e545de822516b2 0x39403a8591051a) (w 0x235c25084d3017a 0x34b442b80090bd2 0x105c2108079160a 0xe2c1e483b701e6)) (q (w 0x34946a78d17088a 0x34ac01a804d0012 0x2c140028d2d00e2 0x133c238807680f3) (w 0x246a7801d09ae 0x1c4695899703ca 0x345c03c8c1b000a 0x1e45a68b051a5a)))) (q (q (q (w 0x1dfc02240718012 0x2467581750016 0x134203bcd2d160a 0xc8403b8d2b0916) (w 0x141db8c1b0b22 0xdfc42b80090bd2 0x2c146758d17016e 0x71c0eb40779a5a)) (q (w 0x134c072859080f3 0x215c68b8b5f08e2 0x9dc3ed40a3960a 0x14441e88081005a) (w 0x5d402283210146 0x242f48d4f1a2e 0x14695805310ae 0x2c14696899719d6))) (q (q (w 0x1f8c2338d2d00f2 0x33ac68b80b700ee 0xdea03bcd2d160a 0x1141e8836d0642) (w 0x742cd84890fc6 0xe0c05b846b00ee 0x353c026807106fe 0x2c140ba8d1719d6)) (q (w 0x1b72026cd2d0012 0x25b416982a303e6 0x197432682850536 0x1c3c4f4870701b2) (w 0x144403a874116b2 0x1f8c1e880bd01ca 0x33ac2cd8489151e 0x21dc1fc80f91a9e))))) (q (q (q (q (w 0x215c00485e911ae 0x13469689971a2e 0x117c0224071960a 0xf4428886370642) (w 0x353c0ba8b1d0fc6 0x17a46758d17016e 0x2c1469688570012 0xfe4231846500e2)) (q (w 0x34b402689970d1a 0x19441c24071960a 0xf44194853b00ef 0x2c143468d4f163a) (w 0x119423183f900e2 0x34b40048b05132e 0x36c4b4404d809a 0x1e607e807a80e3))) (q (q (w 0xe1413686510d3d 0x341498bc307a2 0x33246ac802d005e 0x33ac68b817516f6) (w 0x34aa051c50b132e 0x7459980a300e2 0x3665828d17000a 0x4242ff8303001d)) (q (w 0x3e06d80b30fc6 0x1440d486691345 0x3c6958b7b0146 0x225c149845f121e) (w 0x345c4cb8ceb000a 0x3e06c8b0502ea 0x3941728bbd00e9 0x34e45d28677017a)))) (q (q (q (w 0x22bc0178b4d10ba 0x1406c800f0efe 0x5d468b899719d6 0xcd433b400f960a) (w 0x1d45de82e50dd6 0x145d280bd01ca 0x134c21d849a8147 0x28c06d80b30fc6)) (q (w 0x2c1468b899719d6 0x3cc0538c868147 0x36c05987e309a6 0x1b441c58b3c81b3) (w 0x9f2074c4d309ae 0x19cc02282bf0102 0x2aa4074810301fa 0x3564016855b1322))) (q (q (w 0x14c5bd8cc900fe 0x28c44b80d91a56 0x34a44cb8ceb000a 0x2c140ba800f1a2e) (w 0x28e0048d2d009a 0x8f405b806f01e5 0xa4006815f03c2 0x1fc016802f04fa)) (q (w 0x5d469580531992 0xa64cb8ceb1a2e 0x114037c27d00fd 0x1c401440e980a6) (w 0x3c051890b1666 0x13468b8009000a 0x1ba007cb051a5a 0x42405381550572)))))))) (q (q (q (q (q (q (q (w 0x36c026817509a6 0x3cc02c8b050166 0x1d2014c7e30526 0xa406c40a3958e) (w 0x2cc06d81750876 0x33ac6968b05132e 0x28a014cd2d160a 0x353c0908609053e)) (q (w 0x2de414983d10652 0x3c004868d003a 0x28e5828d2d19d6 0x89c32a825711f9) (w 0x14ec29781cd191e 0xa7c03a828d0e0a 0xca428586090b32 0x75c136899510c2))) (q (q (w 0x34ac01a8d4f0146 0xa4c1e880050052 0x24346801d16f2 0x2c146968ceb001e) (w 0x175c2c385ce806b 0x13d430b84cf07a6 0x1c4c3d684711ab2 0x1cf433086fd041e)) (q (w 0xa7c03a87950fca 0x9b44a486090b32 0xd442b85e903ae 0x745bc829307a2) (w 0x246a78ceb0a16 0x3c3468b051a4a 0x289c53640359a5a 0x332407e84d28147)))) (q (q (q (w 0x3a2053c0b70942 0x42402282b90102 0xbe426984a1016e 0x134004817501ca) (w 0xa4695899719d6 0xd458280051a5a 0x4441908ac681cb 0x5d40538157008a)) (q (w 0x34ac029804d0012 0x265c67580050052 0x1d401a8b051a5a 0x2bdc083407581ca) (w 0x10ac4598602814f 0xae408480a701e6 0x8e4040800d057e 0x1fc156802d005e))) (q (q (w 0x124022804b00f6 0x24026817502ae 0xa46958053001e 0x34b44cb8ceb000a) (w 0x3e03a8035160a 0x14c026817500f1 0x265c00280291a56 0x34b45828ceb001e)) (q (w 0x20c101810c8093 0x204037404b805a 0x1340ba80490096 0x140148d2b00a6) (w 0x33ac00780b5132e 0x32ba024cd2d160a 0xbc00680f3047a 0x12403d807f005a))))) (q (q (q (q (w 0xd400780b5016e 0x33ac4cb8d2b00a6 0x240028b0502ea 0x345c014804d1a5a) (w 0x3ca002cb051a5a 0x12b420340098742 0x1c0431b886f0896 0x296c19485110296)) (q (w 0x1cf438b888113d2 0x3e2fa8b4a801b 0x24aa014cd2d1ab1 0xa419d8337150a) (w 0x544087403582ea 0x24ac182802d006a 0xa40ba83370676 0x24ac17f8266805b))) (q (q (w 0xb40d1817500ae 0x339407b40358052 0x33fc1a482330212 0x33fc49580b51a46) (w 0xb40d1800502ea 0xa418480350052 0x27c18481088093 0xd402480b31a46)) (q (w 0xb60148175005a 0xb4413817f1685 0x60c5a1402d8052 0xb6014802d100e) (w 0xa4016834d17a1 0x1b7c64286608053 0x5dc37a8214805b 0xcb40c58250806b)))) (q (q (q (w 0x12617886dd0e16 0x12415582af0d09 0x12e28d852c8093 0x13624a80e709a5) (w 0xa52029c06908b5 0xf3202bc0170032 0x3ca037c0cb098e 0x16a408040758b62)) (q (w 0x235203cc90b13fe 0x247203dc5e91766 0x1e0a040c8830122 0xca45a440838532) (w 0x2d61928366814f 0xada05bc4790279 0xd4c57e40e58e9a 0x5dc37740e791be))) (q (q (w 0xf6427840e983b2 0x3f61ac8b4481ef 0x9ac3f6410397f2 0x11144ca844f15fa) (w 0xc0c378410790b6 0x154407b852c8213 0x43e2d1872081ef 0xa7209ec0d30461)) (q (w 0x4f403281d31002 0x91467a882b01a6 0x264408c87071552 0x10920a8ca2d16b2) (w 0x1f24568844d0812 0x296c1e1852c82ab 0xb940c041578236 0xd740b2885682b3)))))) (q (q (q (q (q (w 0x56e14687950632 0x1c3c39e87170df5 0x104466415f9102 0x2fa40ab4165924a) (w 0x2f3c3f28713145e 0x55e23c88810f6e 0x2f3c0ab80d30235 0x11e444087b70c62)) (q (w 0x1eac361411b806e 0x5ce130862a82af 0x14ba0bfc329094d 0x215c1e88a790652) (w 0x62e015882e8313 0x21b40d1ca7900a9 0x7864bb83fc83b3 0x23220f5c26b06ed))) (q (q (w 0x230443988c702fe 0x7fc45d4203916e 0x1bb400d41ff81a6 0x89e037852c8037) (w 0x8c62ae81950f09 0x21cc41b817b117d 0x10c427a417b9182 0x8ac1ce423387fa)) (q (w 0x231c5db84d284a3 0x34c0e183e684bf 0x12e40224267817a 0x134c5bc80d90942) (w 0x1872022c321033e 0x5b213ac44d0ace 0x155a0b6c0bd01a6 0x138a13bc4470a36)))) (q (q (q (w 0x9f613b82ed0d72 0x21d214cc22b0a81 0xe9c24a827f187a 0xa6e26b8c6d09a6) (w 0x61e61e81870735 0x14b213ac7ad04e9 0x1a43bb845b04ee 0x13ca14fc73d0dbe)) (q (w 0x94c12b806700d2 0x2d413a42ad89f2 0x44429e40b58e2e 0xade05e86de84eb) (w 0x2b542468a9306ad 0x9fc09a42b98ac2 0xb5e069829e857f 0x4c428186230a45))) (q (q (w 0x104c5ef89d885db 0x15ac2b68a7285e3 0xbfe108831885f3 0xc160d88c8f1131) (w 0x44c193837908ad 0x101a184c73d0e2e 0xff43828685081e 0xcde39e87cf0652)) (q (w 0xcee203871b0d71 0x136c19b851b0096 0x1f3c17482e709ba 0xcde069873d068a) (w 0x2a1a1a0c53707cd 0x33ac0e386630966 0x14e02986de838f 0x14c06780c90329))))) (q (q (q (q (w 0xc9e19384848693 0x2c9a1a6ccb514d9 0x2464359435388e2 0x25ca1abc12102c6) (w 0x2ecc56480cb0812 0x58c359435d802a 0x8442ef85be86cf 0xe6607a848e86f7)) (q (w 0x15da1dbc3330bb2 0xcc418785bf0bda 0xc9435c87a90f8a 0xf0e4c88a350646) (w 0x8b6108822d0b7d 0xf0c0fc81f10131 0x2662ad8abf061a 0x15dc00a803d02ed))) (q (q (w 0xa44188830f0dbe 0x1ae40de87c50662 0x264451a8323064a 0x541488034861f) (w 0x2a240d782230076 0x1f9435f83271066 0xd92148cb590d82 0x17a20a2c5d7028a)) (q (w 0x13aa188c1110a0a 0x1b7c4af808d0512 0x44429e85e8811b 0x349c1a98310864f) (w 0x17a408988390a56 0x1e6c4c88a350222 0x93c1a643118e82 0xd4e0698344869b)))) (q (q (q (w 0xd0605e80d30681 0xd9622c82590d4d 0x19c12b825309e5 0x8ac18b43cd89f2) (w 0x1b7c5ac818100c2 0xe8454780f2862f 0xa9c547867887e3 0x7ae0f58a6c8813)) (q (w 0x103e568850b138d 0x1ab43fa862507f1 0x11140a544139332 0x105e288802c882b) (w 0x10862b7856d0d05 0xfc605e83f109ad 0x1eaa0b5cd0302d6 0x2a8c07944238d9e))) (q (q (w 0x32c44578538884b 0x2c5c589b50176 0x9d43d5400b8926 0x1f9438982328177) (w 0x26f43e3442b91a2 0x2732218c511028e 0x189455e86ad014a 0x29629e83f500ba)) (q (w 0x359c238851d116d 0x26c5d3897f07ce 0xe2c052836b07f2 0x14f453289990222) (w 0x185a04dc16107ea 0x2a9a052c5db081a 0x132c0338095032a 0xc0204ac75d00d2))))))) (q (q (q (q (q (q (w 0x303c172832117e2 0x2694591824f061a 0x10362d182968603 0x93c21dc2350619) (w 0x168c180840d15fa 0x19bc33281e4887f 0x22cc57e444b934a 0x4e4039815c889f)) (q (w 0x1b7c4208b0d0222 0x2dcc05e82bd097a 0x1afc59c84d31636 0x1ce0eb81e50fca) (w 0x18ec23c83291249 0x2dcc1728651157e 0x15644c88a351636 0x113c03983e70252))) (q (q (w 0x4e62d1843f0896 0x28120aecb8901e5 0x7f453f843904c2 0x29c467785fb083e) (w 0x20540b08be102ba 0x2c6c2348a3883fb 0x168c0948a2915fa 0x2894124827a8253)) (q (w 0x7f42068b9515fa 0x4e42af88150252 0x9ac5b38c1e83fb 0x2e5457e85a70c0a) (w 0x2e240f242618b46 0x113c0fe426184c2 0x7f413084fb00e6 0x27fa039c1390abe)))) (q (q (q (w 0x112433a41398b46 0x9ee2348a6c83fb 0x26c448b42bd885e 0xda41aa871d05fa) (w 0x2c6c172824f08d2 0x384069814285fb 0x29c42368ae705b6 0xb9415e83e705fa)) (q (w 0x7f422281391636 0x19c20a1c07302c2 0x93c302865f0256 0x168c5ca8afd0b4e) (w 0x79215ec14300e6 0x1cc0a182bd15de 0x50e33280f280e7 0x8f437486930832))) (q (q (w 0x16ac1418a630472 0x8e6127843b0b52 0x267425a82b709a5 0x8f61498c151a5e) (w 0xb9411e8bd90d29 0x8f40548af8847b 0x5843398a050b52 0xe22054c0730472)) (q (w 0x172c2e684190f66 0x3cc5a685f50b0e 0x16a405486670cca 0x136c27040a98b56) (w 0x1374539861d04a6 0x28b411f874f0aae 0x1cc4868161069e 0x281439e87ad0eee))))) (q (q (q (q (w 0x5842cc80a907ce 0x191a054c5b50cf6 0x243455f832105ee 0x1cc5bc80f305ca) (w 0x2a433786650cee 0x20ac0b48bbc8473 0xc343f0834f145a 0x19dc172823907ce)) (q (w 0x1fea054c0730152 0x96415287ff0d12 0x8e639e87ad0c3a 0x8f62cc8b4d0716) (w 0x8e611c84c71759 0x8f633986650479 0x1a41a784f31055 0x1fec40087ef00ce))) (q (q (w 0xd943f0825704a6 0xf9c11e82e50d4e 0x8f658c85990472 0xa943ff8b370ff5) (w 0x1f9418681810e8a 0xa0e1728b4d0716 0xb8c438806f05f5 0x13743ff87fb0fde)) (q (w 0x1ddc35f874509b6 0x1cf43f281810ad6 0x199414183e70472 0x8f433b866f05ca) (w 0x1cc48680a91632 0xff44aa89a08153 0x2a6039890d0152 0x240c448892d02a5)))) (q (q (q (w 0x1120a9c1a10e9e 0x2f441e881d0a16 0xe8c0168ac7008b 0x113411f8af50612) (w 0x6060d0816102a6 0x2a40c08d670f61 0x541e6418180e6 0x1ec422681528473)) (q (w 0x684536834f0236 0x60603981810af2 0x203c1498cd3093d 0x26bc274816f06b2) (w 0xfdc4148ac709f2 0x240c448892d1192 0xab20b7cb790e9e 0x28bc09088831232))) (q (q (w 0x29fc10b8388847b 0x1a3c12683cd118e 0x175c238858b179e 0x93c30b84d309ae) (w 0x28d42858069017a 0x2bd40e687ad0e26 0x1cf43f2899107fa 0xbe20e6c5ab0b32)) (q (w 0x7360e6824d8c96 0xa0e44182ad117d 0x7366b3824d039a 0x35c26980850da1) (w 0xf342a684c1017a 0x19c0348471179e 0x1b7c51a80bd09a6 0x101411e824d1322)))))) (q (q (q (q (q (w 0x734337866501e6 0x6046b3816f16f2 0x11436f40d780e6 0xc241d18ac707fa) (w 0x35c47c823f1176 0x2a40c08d6702c2 0x1166b3816106aa 0x21cc2198ae11591)) (q (w 0x1f94389875d117e 0x1eac11e874e8153 0x136c3f286bf0152 0x46c47c40a989ba) (w 0x264451a86310152 0x15e46b3804507ce 0x95c1b4404580e6 0x241c1468a2a8153))) (q (q (w 0x54c5ac844d0d82 0x2b1a06bc7b10342 0x1d3c4a388c90652 0x340c11c86de82a7) (w 0xa0a0b7c899119a 0x5be126816f0ef6 0x5bc47c877b120d 0x1146b380d702a6)) (q (w 0x19f44dd404580e6 0x5be1ba83e701af 0x23e445f82ad1241 0x5bc0c0c8831232) (w 0x282c4e4416f9ace 0x1c941a883bf078e 0x11340068946839b 0x268402a42398242)))) (q (q (q (w 0x68411c8903120e 0x2a617480a88343 0x69c1f381c3118d 0x2f4194880b0a22) (w 0x13c46688bb1192 0xab2027c12102c2 0x52c0d3c899126a 0x13c0a58947120e)) (q (w 0x1140c0816f0342 0x232027cd6700e6 0x1e6c04c81fb0786 0x26443a0855b1552) (w 0x23fc47d887b1202 0x5be2a78ab880e7 0x18b42f885ad0c7d 0x156c18741a18c56))) (q (q (w 0x232c2cc8c9e8473 0x8f619487030b26 0x32e20d0c1e50341 0x13e418f82cd049e) (w 0x2264536828d0886 0x105c4668907126a 0x1b044c886bb0242 0x57c492428396b2)) (q (w 0xf9a152c919117e 0x11fc00681650506 0x2bd4090801514b6 0x15942da81e7054a) (w 0x282152c7e50d7e 0x1e5419183250eda 0x2324139850709f2 0x1cf438b8891125a))))) (q (q (q (q (w 0x27da050c9910d76 0x25445e78085077a 0xe2c23884a10936 0x93458e84d709a6) (w 0x8cc28680a1089a 0x28d43f287130e8a 0xa0c09082a51322 0x2bd400a80bd0b6a)) (q (w 0xc9401d8208810b 0x1e343ca80c90646 0x240c43d88bb0152 0x48400a808511f6) (w 0x1b0439e871715ea 0x22ea042c2a516b2 0x136c0658bcf0766 0x18c423c80d3188e))) (q (q (w 0x484042801507ce 0x28d4152818115ea 0x13c3f289910e26 0x9ac0d040859ace) (w 0x194006880c8143 0xdd40508d450242 0x17bc5a541a18b5e 0x202c4dd88cd0a16)) (q (w 0x24240404273931e 0x1f9435f82730103 0x241a0d0c1a107ce 0xf9c1ba8273882e) (w 0x8fc45d8af501a6 0x5841aa81a111f2 0x6860428d67009e 0x251c49a88990799)))) (q (q (q (w 0x2bd40068015119a 0x242c006c2730242 0x59211fc121003a 0x1f9428586bf1216) (w 0x9ce1f3880b1376 0x2140d08181047e 0x15a41ce40859ace 0x1f1437a8331042a)) (q (w 0x8ac0bb8323064a 0x1e543c680c90692 0x19c5858233051a 0xf9c20b807304be) (w 0x2bd40ab80bd002a 0x1f9438986bf0242 0x2d643608991146a 0x1ce30687410f36))) (q (q (w 0xaca0bbc4710c41 0x19440bb83e708fa 0x72c116868b0c82 0x247c27c828d0ab6) (w 0x220c48c88f9117e 0x28d435d8073123a 0x1ce3a0879b1322 0x128c0bbc24d0799)) (q (w 0x97c585878d064a 0x2d6436087e50e26 0x2bd400a80bd0242 0x2a411c878c8343) (w 0x240c43d88bb1202 0x105c0d088ff11f6 0x1c5c090815707ce 0x1f9438986bf0e7a))))))))) (q (q (q (q (q (q (q (q (w 0x1cc0c08b590d82 0x359c02787410f36 0x19c1284073810a 0x241c49a88990d7a) (w 0x105c3898943119a 0x7458087e515ea 0x9cc090856302c2 0xd5c110891a82af)) (q (w 0xba41738b331816 0x232c41082e506f2 0xdd44928329014e 0x1a439e87171106) (w 0x2041f341a191f2 0x55c47c88bf0342 0x74580800c8103 0x9cc04081210ac6))) (q (q (w 0x21403980810302 0x140a006cd67009e 0x134a027c1d71672 0x4a2039cb730cd6) (w 0x142c280408584c2 0xc042af808482af 0x171c46540858b46 0x6865d885048303)) (q (w 0x34410ac45b0a59 0x24b44a3829f04ee 0x180443e42339122 0x115211cc6070d2e) (w 0xe9211fc5170caa 0x188a128c37d06fe 0x121c5aa425f8262 0x4fc22381c484c3)))) (q (q (q (w 0x58449681790a5a 0x1f943ae83930a96 0xbe428c81c482f3 0x1eb43bb8179089a) (w 0x14b20bcc3930e7a 0x5e419482770842 0x152c0348067032a 0x1cf43e787770726)) (q (w 0xaa20bcc7e50eba 0x349c3df847109b6 0x5840888a5502c6 0x19ec4c88a3510f6) (w 0x8560348214838b 0x9ce249865b0b71 0x1e941248a7102b9 0xd54180855f102a))) (q (q (w 0x5145cf415d8b46 0x11a419482e50ca2 0x5164668b1b16e6 0x167c03982e5032d) (w 0x5741aa81451636 0x40c27c407382c2 0x226448385b501a6 0x6042af88cd126a)) (q (w 0x1c5c35d86c109f6 0x1cf44c88b59010a 0x1682039c07307ce 0xcd2042c5ef075a) (w 0x3ca0aec67707da 0xc8420e81e50162 0x22b40ae82e5157e 0x59c533415d84d6))))) (q (q (q (q (w 0x8b41a341818bde 0x201c0cbc55b0132 0x1fbc27c824f0302 0x1943fa88051002) (w 0x28d455485650c1a 0x574091867b1322 0x2b0c2bf415d94da 0x231c55083930132)) (q (w 0x2aa412288c51182 0x15a419841819322 0x7cc17387c5053a 0x4f417080530232) (w 0x1afc14680d30f56 0x264451a86bb0fca 0x9ac0428181045b 0x2aa4306824502a2))) (q (q (w 0x48c536867b1322 0x1d043cd815d07ce 0x5460068d6700e6 0x17fc3f382a31809) (w 0x292421a837b03f6 0x231c07087f51542 0x23144608873119a 0x5764c88aa90c1a)) (q (w 0x7dc0c0c2e71809 0x10d4465855b06f6 0x201440087ef100e 0x92639e8717101a) (w 0xa0e494815f1285 0x156c04c8211068d 0x2aa449e893504c6 0xa7631a8991146a)))) (q (q (q (w 0x10840fb82230301 0xca421a88cb191e 0x175c1418635053a 0xa34124826b06ee) (w 0x18340798c4d02ba 0x159439e87cf0e2e 0x294c130806514da 0x232c5f3863c82bb)) (q (w 0x22ec483855b051a 0x31340ae890111fe 0x1c5c529826101e6 0x15944c88a350e7a) (w 0xca4210829e82bb 0x1cf43e780d3045a 0x152c068834a8303 0xe4c13b829f0a5a))) (q (q (w 0x60446288c1119a 0x1d7439e8777048a 0x3464c88aa90fca 0x10d464781d10699) (w 0x22ec483828d027a 0x5440ae83e701a2 0x26443a086bb0f36 0x1ce6b3800d00e6)) (q (w 0x2f40e884710ecd 0xe9c60e8595099e 0x53469741518b52 0x121c25f85f70ce6) (w 0x7b4332841d070e 0x2f840a6c10101e6 0x138c589415d82ce 0x12441448b530dc2)))))) (q (q (q (q (q (w 0x8b612b811306de 0x77e0dd81df0ae1 0xa6c61e8cd3046e 0x157c2da8291106e) (w 0x1f34046424998d6 0x180434b83210686 0x2f84463820d04de 0x31ac124815d03b6)) (q (w 0x2b4412b8a6d0a16 0x230443988c9016a 0x1cf43bb85791176 0x194423885488493) (w 0x95e2ac863d0c82 0x1cf427c80b51259 0x212412f87748523 0x12045e7429b80b6))) (q (q (w 0x1dbc156874d0002 0x93456884ab0a42 0x40413784050536 0x19ec273842717c2) (w 0xc2439e87770982 0x264451a828d04ae 0xd0c11c400194da 0x76c5f0887d04de)) (q (w 0x8e433389fa8473 0x441e852b14da 0xc24146825702ba 0x359c4c88a350492) (w 0xbc2000c00d00e6 0x1b7c10a863b0ab2 0xf4c4a984c70986 0x2bc4328866516fa)))) (q (q (q (w 0x13a44d7850b041a 0x21cc46484a515a2 0x1eb43bb88bb1182 0x28d43f287450e7a) (w 0x3a210ac3e71322 0x4640d681f3002e 0x1eac01c813d068a 0x1afc35d821501a6)) (q (w 0x41f387e51322 0x1cc6b3800d0af2 0x29cc2bd8c488003 0x2d4c27089d90ea6) (w 0x224c19183250336 0xb943288abf061a 0x3cc452820b077a 0x16d457c8167041a))) (q (q (w 0x1c5c2b2867b09ce 0x28d43f287450f5a 0x230446284c11322 0x142c6358b1d10e6) (w 0x1cf43bb88c915a2 0xe142388bba8337 0x14a10acb55041b 0xef417d8515017e)) (q (w 0x2a8462b81cb042a 0x29b4255819b118e 0x230443988c915a2 0x28d439e87771176) (w 0x2ee205fc4c11322 0x13e43ba81030752 0x264435d892d00b6 0x1a40bb8b590d82))))) (q (q (q (q (w 0x286456185808337 0x1aec0d681b31112 0x53210ac9911552 0x16d463081670336) (w 0x5de03481768337 0x24b449f819707bd 0x29b40cd81771276 0x264451a8aa90cf6)) (q (w 0x65e2b287410f36 0xc2c55f87651039 0x31ac43e88a505ca 0x20f42958cd302ce) (w 0x31fc34841678612 0x1904328847117ae 0x24042ad819b8c7a 0x23fc41e852b02ce))) (q (q (w 0xc241468215032e 0x264451a8073017e 0x359c00687410f36 0x5e205fc0010aca) (w 0x59e46288bb10e6 0x14b408185e50c31 0x240c2ad857d0502 0x6040e288ff11f6)) (q (w 0x7cc00b82e7032a 0xd1401c8119035a 0x59c06987ab027a 0x1aec36080bf07ce) (w 0x26445ac87ad0d7e 0x139c000873d0fca 0x60398d67001a 0x12ec11b88f70375)))) (q (q (q (w 0x121c2a484d31662 0x29242d480f2817f 0x32d40d240bf817e 0x8b441b839b0222) (w 0x135c1278253017a 0x16642c4858709da 0xe0c20283ef1492 0x21cc46080bf06fa)) (q (w 0x157c46683291192 0x11ac02f41678f62 0x140c56c803304fe 0x1254269809f01b6) (w 0xce0b08c611a2a 0x1e1c07880e30801 0x3cc24384d30a02 0x2f9c341405f84fe))) (q (q (w 0x1ebc38f89e91196 0x29242cc8b6b0f6a 0x21d204fc5d90652 0xe0c04f40db892a) (w 0x231c0e482cb00be 0x2f840ed84270066 0x1943fa8a6d02ce 0x22ec46688c90f62)) (q (w 0x359c0008073001a 0x5041a2403382c2 0x134c26780bd0b0e 0x18f4320865108e2) (w 0x15644c88a35051a 0x61c194820680bf 0x27e424894704fe 0x27c126815f034d))))))) (q (q (q (q (q (q (w 0x27e18485b517c2 0xb9c11181190411 0x323c563823b05d2 0x251c14883291196) (w 0x1cf438b8891125a 0xa340348b590d82 0x223452c889881c7 0x5dc078c1af0366)) (q (w 0x17c2bc809f01c6 0x3403980010066 0xb9c22a823c80bf 0x15421a88cb0a2e) (w 0x21ec483890302be 0x1cf438b805f11f6 0xce00080730066 0x1ec414f8277044d))) (q (q (w 0x22ec4608873119a 0x1f943a2873d0eee 0x4f40d6818080bf 0x14fa04fc9910d76) (w 0x4641948987002e 0x21ec4838903027a 0x17c3d58039013e 0x1f944c886bf0d76)) (q (w 0x1cc6b3803307ce 0x4440c340338002 0x139414483bd12be 0x1d8c13e88c705de) (w 0x20dc28582530e12 0x145c0e681f7047a 0x260c02a843504ee 0x38446487b10652)))) (q (q (q (w 0x22ec4608873119a 0x1eb43bb871709ce 0x13043f287450e7a 0xb9c1118366813f) (w 0x232c6478ac705d2 0x24b44a384f90652 0x1a439e87171122 0x8f40af40e3851a)) (q (w 0x69c0a0c73d0e2e 0x27c071844d049a 0x59e199839881c7 0x15421a80a9076d) (w 0x241c481815f02ef 0x38c47f88fb10f6 0x1cf43d68717013e 0xca44c3853e813f))) (q (q (w 0x240c00b80390232 0x4f43d5887b120e 0x27c1f3805f01a2 0x1f944c886bf0d76) (w 0x3403980010066 0x81467640339ace 0x15cc1aa8c7f174e 0x1e424985a30bce)) (q (w 0x1ce0c8856104a2 0xbb404fc6f70375 0x94402d88490c86 0x3c417c83cc81a3) (w 0xc243d6806901a2 0x3462b080790e7a 0x241c481817f1201 0x1cc06888fb10f6))))) (q (q (q (q (w 0x5c40c880790ac2 0xcc6b3800d02c2 0x1d2439d884a80e7 0x1e2a068c5a304d6) (w 0x2c6c23482e5114e 0x20ac2b080d316b2 0xd5409c80d10252 0xf9c0198d6702c2)) (q (w 0xb9422b40e380e6 0x4a629589f1106e 0x17e1f3807900bd 0xbe41e681af0609) (w 0x34c36f80690466 0x5e639e87ad0eee 0x10d402a89570095 0x21ec4838903068a))) (q (q (w 0x34c03c817911f6 0x1cc1f380e300be 0x17e0198d67001a 0x19244f98499003d) (w 0x5bc037401f8252 0x7c46682770a5a 0x5c41f388731182 0x1cf43e787770e2e)) (q (w 0x7fc2b187e50e8a 0x21cc0b883e70122 0x7e27388c51176 0x1be0f981ad01d1) (w 0x183a039c0670691 0x38e26984d7090e 0x2fe408c806f05a5 0x46c45f406f851a)))) (q (q (q (w 0x46e32e867281d3 0x4a600881b90c9d 0x25fa041c083039d 0x63a0b7c1d71672) (w 0x1e9c08641798a56 0xb4414282e50c9e 0x31a401781d105a6 0x15841fd83ef01e6)) (q (w 0x2a5c2388156805f 0xc5418983d30c82 0x2314550853115f6 0x1674104410d8222) (w 0x18f426a808f0562 0x28d4554831b0c82 0x2f45ac86c11322 0xff422883ce811f))) (q (q (w 0x15a41e985050a16 0x1cf43e78a590b82 0x55e2ec88810f36 0xc4c10882b30b25) (w 0x264435d8157062a 0x44426e8119023a 0x120428d80e4830f 0xc4c25482b3152e)) (q (w 0x14c4345864106f6 0x1aec3e7828d0ab6 0x22043cd8991146a 0x24644418119023a) (w 0x1eb42ec80f50242 0x105c49e40e58e7a 0x15bc047418f923a 0x156c11282130c7a)))))) (q (q (q (q (q (w 0x28d4563828d0f2a 0x23e36f80cf1322 0x123c568865900d5 0x1ae09981950d8a) (w 0x148462b857b0149 0x1d4c3b98659184e 0x1eb43bb845b0a7e 0x1e6c3f2875d0e7a)) (q (w 0x46408e81131102 0xcc2052c1210122 0x18f411582b10f7e 0x1e542ad81af0426) (w 0x264451a8ac7051a 0x89401a41338dbe 0x1e5406481af0076 0x8c200ac015158e))) (q (q (w 0x2f342c240358366 0x1f6034807c8077 0x299407986250771 0xc8430f4197978e) (w 0xe840128424834b 0xbe44e941a781e6 0x136c2268ad10726 0x265449941b389ba)) (q (w 0x5f624a817c8373 0x11d20ddc4950f11 0x16e41f384dd00ae 0x18f4320865108e2) (w 0x2b4450a81cb18ae 0x216c4328869051a 0x1f944d88861109e 0x22043cd8991146a)))) (q (q (q (w 0x72633e83fc838b 0x21943288a150c79 0x28d444b868d070a 0x147c25741cd9322) (w 0x2f9434241cf8bb2 0x1cf43e7851f065e 0x27cc23b864883b7 0x8160c883e683ff)) (q (w 0x29b2103c5d70ba5 0x78c5364213842e 0x8561258a6c83c7 0x29b210bc24714d9) (w 0x29ac53642279442 0x8b61d88a6c8457 0x29b2118cc6114d9 0x2be45364233884e))) (q (q (w 0x8e63dc8a6c846f 0x29b2123c9df14d9 0x2c4536424996c2 0x43e0878a6c8163) (w 0x29b2083c10714d9 0x39c536417382e6 0x86e10d8a6c81cf 0x29b2125c26514d9)) (q (w 0x344536424d8822 0x5160a28a6c81a3 0xf9a050c0a114d9 0x16b40794251800a) (w 0x30623c80c084cb 0x50e2d481430ce5 0x9ae2ac8ce30ac1 0x9f64cb82a7032d))))) (q (q (q (q (w 0xa0620781b3006d 0xb844698b1d034d 0xa162b2828d162a 0x10405e810511a5) (w 0xa1404d88d510e2 0x2c145ac8707131a 0x2fe40b48014820b 0x16d408289490392)) (q (w 0x4165828b590e0e 0x5a658283270f55 0x2c5431988a5150d 0x15944f84285846e) (w 0xcd2142cb05050a 0xa4633b867306c2 0xa4401b804102a9 0x23444a481c9051a))) (q (q (w 0xb0c08282e5050a 0x236c43b88570b6a 0x1ddc3a087b711be 0x1d145ac898d0e7a) (w 0x41658287e50eba 0x5563648b3309f9 0x1e5411282ab0db9 0x4f419381f30b22)) (q (w 0x21dc161815517f2 0x2d643838b0511ae 0x5e427f422581a6 0x1544238815500f6) (w 0x2b5c3e4820107a6 0x33ac06982251a4a 0x141288cf911c2 0x237c3f28745020a)))) (q (q (q (w 0x1ee582885711b6 0x2c740798bc7112d 0x1d2082c565162a 0x2ca44548a7d0776) (w 0x24444b7819f0212 0x2fe4170882f017a 0x28640e8828d1126 0x2afc1868321049e)) (q (w 0x1c1c39e8717160a 0x179429a407596b2 0x18c41ab874f0a5a 0x5c29e845b0a7e) (w 0x44401c8119035a 0xdc21687ab027a 0x1ae429642258586 0x3f43528c0f064a))) (q (q (w 0x894427886110d2 0xdc03a82e905ce 0x159411b8b15020a 0x1c3c03d85b50586) (w 0x1eb458287410f6e 0x2d64383898d0e7a 0x26742e2846e80eb 0x242c313865b168e)) (q (w 0x4ec55f42858d46 0xa164fe82850642 0x218443484db0a65 0x142c1918353109e) (w 0x2afc18683210de6 0xa14148c0370276 0x1d603d82c300ea 0x82a14dcb050001)))))))) (q (q (q (q (q (w 0x2f453e84d306c2 0x1364285810318d6 0x21a442d899515a2 0x1c3c2da829b10c2) (w 0x1ddc58287410f6e 0x8dc5ac87070e7a 0x1ec03a828d0aca 0x6cc04e82d48207)) (q (w 0x21a442d899515a2 0xa6c427886110ca 0x16d41618103006e 0x1cf43d6877700f6) (w 0x1d43f2875d0e8a 0x242c139801c813b 0xb0c03a809d0522 0xc84379401d80f6))) (q (q (w 0x107c00740758a16 0x1e8c53e400f970a 0x3046a7409d8212 0x4402381110aea) (w 0x9440ba809d017a 0x186a008c237051a 0x172c10785d702b6 0x26543e483d30baa)) (q (w 0x15940c2801110b6 0x345c4cb825100f6 0x1eb43a0870f19d6 0x9b43f287450e7a) (w 0x554582801d1a52 0x2c1400e8d1719d6 0x5a442b40119a5a 0x15a431e401d960a)))) (q (q (q (w 0x34b442b407b8ade 0x5c0d68366813b 0x3272081c13d0f56 0x11c42c183070b32) (w 0x2f426b84d30716 0x2aa45ac870705a6 0xe841c241099322 0x11c4183865109ae)) (q (w 0xb0c170803709a6 0x2d643838bf9017a 0x53c539415b851a 0x15f40ad88d11292) (w 0x134c23883070c82 0x28645fc8037017a 0x1eb414682c305c2 0x28d45ac87070e7a))) (q (q (w 0x238c46f88db1322 0x23520a7c011160a 0x56e57a86df04ea 0xdc0ad82c90211) (w 0x263414682c3003a 0x2c1442b88db16b2 0xd241c7416985ca 0x2b44033814b0a2e)) (q (w 0x6ce468894904ee 0x238c42b814f02d2 0x2c1443b88db11be 0x1cf43bb80110b6a) (w 0x28d403d87e50e8a 0x520a7c28d1322 0xc8c06786b302c6 0x191418683450452))))) (q (q (q (q (w 0xa344c88a3500f6 0x7540b186de82d3 0xc9408486b30592 0xb9c07e8225181e) (w 0xcc054816905ca 0x21b444c893d128e 0x28d403d814f02be 0x1eb44c687070d82)) (q (w 0x1cf45ac89910e2e 0xa3400885b5160a 0x53e1fa82be8213 0x81a084cd2d0211) (w 0x323c5718705041e 0x143c090885714f2 0xf441288d4f08f2 0x2ec41c64207851a))) (q (q (w 0x254c06983d30402 0x1f943a288df10ae 0x1c1428589448403 0x173456f85d70486) (w 0x323c563820f0222 0x34941c982010652 0x9440028207072a 0x2c14694828d07a2)) (q (w 0x34b408485650022 0x340c00a86de8213 0x28d403d815f10da 0xda114c28d1322) (w 0x105c01b42438176 0x26c00e88d50bd2 0x263458288570586 0x1d140d9809b96b2)))) (w 0x215c39e87e50eee 0x235c46d88df11c6 0x442da8b0510ee 0x1b38212)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,76472159013938018371502111),(1,1805962143481282566),(2,1761313),(3,8117553798961654112403),(4,968390482010407111),(5,41875570509840669828440955531495039090),(6,8043708263218081431583),(7,1139539912234213490),(8,1139542662892535863),(10,4243228548752348495895),(13,51509653890049997393332488773183012898),(14,708172734500803539796243177504),(15,4665496488843486032510601658630175),(16,116562125734033),(17,579425457007256649777099194423),(18,118211393142935),(20,15704342561),(21,4169414570653237133341),(22,7932514332890752081946),(23,3456935409583053020034272996305668249305407510),(24,139104395567159),(25,7600923312723071336479),(26,4206335084793312657414),(27,14362787926),(29,108207531811626079386091558),(32,10551947485560401297439),(33,129208119894130),(34,571994192207937997016488214559),(35,4243043901167760523286),(36,517249968935729370497337908962452891254808),(37,1837537374155546711),(38,120410952949907),(39,9298244507668101415027),(40,936862535705043083),(41,15089792455358820900886),(42,563012082002829344),(43,63229100089351),(45,131956093378672),(46,14698537099),(47,8523323609134529773599),(53,58488567395541429547041098510215757830),(55,6287831734170691150534460034859014),(56,118207768846450),(57,15089792466903827218463),(58,139095872086077),(59,131956832010357),(60,139103724855410),(61,203417369485362),(62,2089335804690251615226250368638998),(64,40047740026386157291428591268406755359),(65,32040297805993104078635080),(66,9335137998014543954065),(67,4612136405880197603357),(68,16980443317),(69,68312352552529565769334898),(70,2332742053813708449950015764553754),(71,35725335143630825470836197994076037146),(72,2312449737668424247267662166745110),(74,71282163691516434097740894920425857046),(76,492749472668207996622304618872361231597600),(77,4766935771843954723751039538225184),(78,12885426206),(79,8375808215989829582962),(80,8892389107652164198514),(81,7084360469554777956385),(82,11327908985616224223609049856392589808386365898758),(83,562985691240464409),(84,11806425149669825126432),(85,1080984320984899696),(86,1139543208419901470),(87,1139544862318485692),(88,132505111437457),(90,1020096748289049070935724015648),(91,37783175023969511900700694),(92,442401),(93,708172734943746073946409402399),(95,76170850053921218185756787),(96,4243161012351734792214),(98,963870386419859479),(99,4612095889978306265120),(104,76171219006814341502738546),(107,9334565961688171151391),(108,544758604427789899019886682257),(109,66196621674212228617781302),(110,1139532211961094177),(111,7896026205551489409078),(112,1135007166018027574),(113,1040451924875903126),(114,38884340751522155954693868774561669147),(115,8523332616339153879104),(116,4422095186943246298190784820936735),(117,105563586494497),(118,94906506713487256444092446),(119,1085496717980836020),(120,138554169499683),(121,14228750536),(122,1657386792527913033),(123,1010263648088320611511496753185),(125,12214255646),(126,777461105199692872552538366001),(127,63228495937591),(128,139103053766856),(129,421997657215537724161005951804376491491359),(130,76473413586253046584303731),(131,1040444774224109598),(132,1080993118621163575),(133,7416419864085382987921),(134,34714790017238424358510784356969220109835759435803),(135,132506654990481),(138,64080706296940505408413841),(139,14026506272),(141,14295695474),(143,12765628834200420605963),(145,16980516942),(148,8338860649461973041266),(149,101709188038688),(153,307043890308155361537936318490),(154,8670960626971927199878),(155,8117553791811875733642),(156,139104396042354),(157,16979476537),(158,11437499287489516716063),(160,309519770608073553919477211168),(161,1139538814333190328),(162,76171219006796739853598752),(163,4612095889976091467798),(164,117279012875835595676778534),(165,68725584298016),(166,76473229046746468375396544),(167,8670956116774759932038),(168,8523364146482334416951),(169,623994323392608670798622236703),(170,1139539908878344306),(171,4442229026514953949540671046369312),(172,833228057832841233),(173,71032029719132294743318550),(174,76473229100795712224551104),(175,37783175091530655351627808),(177,1751918948825391110),(178,708177872841473378325411135519),(179,33615931609011251879311252449994475152494538539040),(180,2332739567355381451166164090880031),(181,47525012556337707206358872303614558239),(182,1040445317067300887),(183,76171219024838086733979763),(184,986406528108871734),(185,132506990543021),(187,500948815763033822100907027723722781114400),(188,1139532216457740321),(189,981884784794320927),(190,120410952900755),(191,309519468376650186454691233824),(192,284752506087092409272088395807),(195,2442101759366354820400458122703509145874849819),(196,623987673341262011014360342558),(197,391236204690559708059173928990),(199,623991301078208245861194129434),(200,1017933926738870386),(201,8671010166568364982386),(202,1841990940500246534),(203,581901339779394358798319861874),(204,108202661326179745518772275),(205,7505118023555179703296150748282930),(206,53199119357155449502834823),(208,76171182131347190535766170),(209,623987672086734795211589025822),(210,12683919386),(211,118211728761036),(212,9298244509316899528908),(213,80273610948643),(217,72544220182507173980856352),(218,91819019944070),(219,94018043199622),(220,76171182054774997659156510),(221,120960977658003),(222,14905419600110310195234),(223,95117554827398),(224,99515601338502),(225,1058472920454709362),(226,39881586526909414258667595398235029534),(227,5132046374857741522658908569075745),(228,139095871979552),(229,1630361895557521419),(230,4868357726709176660996970229678110),(231,1711436585461702685),(235,1135039612752470131),(236,76170370127768643264839710),(237,12349055005),(238,1040418382992457758),(239,69823841872927186450792586),(240,8855148803292720791582),(241,15503515783),(242,132505379938449),(243,9335137998015014060238),(244,9298240006267967594703),(245,132506990575761),(246,1139540462795325640),(247,1139543210768990366),(253,1612345298024603689),(254,132506654998642),(255,1139534962753962098),(256,2810220605137759359786525861943019023171584055),(257,594281948101799435922076778528),(258,1017933924523720790),(259,5111749120251037528984593239564321),(260,247603725516224686323537100806),(261,1999017),(262,111834493787452505439756386),(265,15772000427),(266,1400999),(267,1450155),(268,35737819283481),(269,129758144454795),(270,76473265746556739791331473),(271,16174932113),(274,2268368799093798406334346442394835849871566616700534390815),(275,1058470171139219629),(276,623987672086689755367024812064),(277,132506923581613),(278,129208119795826),(280,129207784661131),(281,127008761372807),(282,1900601),(283,139103993348269),(284,129207784562827),(285,172627352502283),(286,96718677764154348498591776),(287,20771560760823302639370857688104050722),(288,139102986281074),(289,5801351044659426632687793574510623),(290,1612415116274950179),(291,810745250310135838),(292,127008761307271),(293,1085473074655248417),(294,1139543212648358057),(296,704545),(298,450647957179637360568880545809),(299,13651631070867989880882),(301,247607352588871973286095110160),(302,108211921663782136115421222),(303,986401031759044747),(304,8486488680436583743688),(305,517973337956999210),(306,132506789249228),(307,8671010108833265868823),(308,76473413581743399508738248),(309,111834309324524156749537335),(310,1080969474289303585),(311,9335133493865228107976),(314,129207314800667),(315,1585335793613381664),(316,1612422822251782214),(317,16175128753),(318,4766935775472798587269239238705185),(319,121510733349021),(320,33618463044422001229405978362296522305242107863072),(321,76170960229920369703051296),(322,626468692203337075444152803360),(327,72846525446938669354721487),(329,139103053611165),(330,517972787932479526),(331,9298203963175954677875),(332,963203790789423287947157970954),(333,9334980306046552375327),(335,309515236176924706344018370582),(336,1139543212648259698),(340,112443752373284640605765714),(342,279804674938864635717309693983),(345,421969577030705656456758333513648002187274),(348,8671010166568230764658),(349,8670956121173276205203),(352,120410416431258),(359,16926990841650492131721238),(363,309515236176924717889024688159),(364,130306088231117),(366,1085494518084894873),(367,114363102470279),(368,11437373169657520209951),(376,911224822743391341560090714189),(377,9335137982619569078350),(378,12886081569),(381,1837523629186318408),(383,1414189110893363245),(388,292764214496583709),(390,35737886392352),(392,626455692560976997293033250843),(395,2292159892867569697686832957046801),(398,34760011924705550203699226),(408,112443752373284640605503538),(411,20771499893783521567138292901400018975),(412,70730646814484620961644594),(413,4561019643068732152692040172667263617755054114),(414,7600923335263932317728),(415,1139531116342493384),(416,986350994248163351),(418,2398328961400091959318),(419,33801217365466830882112354177482867187114928603170),(420,123615579888876152573648906),(425,3210026233591257890847),(430,57491443557272826046170028673536835607),(433,16980517071),(437,132505379938511),(438,9003002017000365203609),(439,292761465650389014),(440,124259512524914),(441,124259109331058),(442,1139530566922256498),(444,2213866024262623813658),(445,1630371791766306861),(448,138552492499059),(450,134156526600392),(452,98967590625448),(459,8707845090874372104222),(460,1010270297844469834767580037213),(461,986399382491603098),(463,199018785882147),(465,409857804808216601),(469,15168086130),(474,503638508409663170661393010583121042931746),(480,1139539913844637810),(481,492749472668207996622193929400720055140386),(482,2535581007247792615205821785440290),(485,9298244507668101808243),(488,1135012669817847841),(491,31738066224962816010682402),(494,2028466291749516073564784185065478),(495,4868357695575536308215592249589792),(496,98967926169768),(497,12175256455500821782538),(498,8043744285425212391538),(499,1753174),(501,1135039612953428137),(504,968387733029273623),(505,2028456387322359838346022978994186),(508,116562259992721),(510,6174670880),(511,371),(513,1040451924674601105),(515,4317051569790144544820),(516,8670938102372894908530),(519,871580820129452313877412438048),(521,319903644652938576092812550445789736255504),(522,114907354456096),(523,7932662951678455308314),(526,139102919499964),(528,208915598712892),(529,767609265763046435616196919327),(532,1819518574713471015),(533,62266763674258904757567514),(535,1085494518219145330),(536,7637515046499102482454),(538,68723839205408),(539,968390482009923719),(542,7674638256168789745799),(545,34760528474059915888353306),(548,16174940329),(553,55497419007053436558229603100800909382),(560,563012083009577008),(576,12470404365078758055954),(577,309515236398254119927551426594),(582,120410819158130),(583,1837537374155546696),(588,120410684416114),(590,5131994377749018893908951772061841),(603,1139509673315336306),(610,12765556774404071047191),(628,15503532185),(633,16616668440122389751175401863024558086),(637,76171219006820939109875827),(649,1058456975187476648),(660,1085484072322039984),(662,224307083665484),(663,563012083009683516),(666,1657386792527601681),(669,68727262109756),(670,129207314800794),(671,2877845207782699122694),(673,8855491084563197567006),(674,3874275653980569042978),(675,6368924221690398223423438432845830),(676,1099005317906882770),(687,15705333875),(688,129208120270962),(689,15705358563),(690,15436898419),(696,124806650757288),(713,563013732679901244),(722,911200040096166714917453103134),(727,1035946126091075698),(729,2877885748975572746246),(739,16175128633),(753,579393721486876025016562384936),(756,981890276178255899),(757,1085484072388919469),(764,86871082803233),(767,132505379643537),(770,1085494515870302376),(771,1139542662825083061),(773,1135039063399170220),(791,127008761307337),(793,16980050101),(796,132505849684173),(811,2535583484941555220924979214688290),(812,1585329197415661585),(813,16980549746),(814,16443416690),(822,127007486189713),(830,16979476573),(832,1711436585663037532),(833,1711436585663037500),(836,481935193277063238),(838,15503909071),(844,16174686377),(847,563013732679901276),(849,14430150770),(852,86446092128594904578514970),(854,1035945575932575878),(857,14315123789751604543522),(863,3514655),(864,3547451),(870,3318043),(873,118211392749703),(878,247607352773352924822072737816),(879,17594266632214),(882,14794739135668052885538),(892,70730646814520904912887872),(895,8670987648570161209459),(897,563012083009781840),(898,68726725247041),(899,3547447),(904,111829881547431942942285874),(905,3514715),(906,596758131813944331851816747122),(916,3318099),(923,12212194965348715659298),(926,413),(927,3948067152569081397327),(929,72542633438249964670287902),(930,3514703),(935,1080983764852793371),(936,1035908187906162790),(946,2250755008810415546393),(949,132506990731472),(950,792375319291987964199147216928),(954,1080944184179867760),(956,9335038907277064642675),(960,1053922586415644778),(967,132504910127280),(970,63225609928730),(973,3416427),(981,10551929453568162258970),(993,1080992017700995275),(996,12322934004626561294410),(1000,123323641973908741550309414),(1007,563012083009585200),(1010,428),(1012,37782916774058281973399612),(1025,579425458704447166655320440862),(1029,562999987039109151),(1034,132506655146150),(1055,26296202859679909463449626),(1080,1288079523354763286),(1082,819735405792378934),(1084,1666447868322136114),(1087,8486430102296889712670),(1088,416),(1097,1441187618644819997),(1098,7505070978810781986962331767668786),(1099,981902930159935603),(1101,1135006073687965820),(1113,16174686353),(1125,1441220604597829664),(1150,32040223802813787805122570),(1175,1058472919582482546),(1176,7505070978810781734718419558088734),(1179,1139543212648112304),(1188,1080977173152145472),(1192,1504246261309063238),(1193,1504264403250921542),(1196,1558296054712582175),(1197,13893189833),(1199,4026941466),(1200,1558314196654440474),(1201,113813212446865),(1203,1058473471284658290),(1205,1035947767907999771),(1206,30790016974870),(1214,1441220604597764128),(1217,563012081130143773),(1218,8634112159971199967296),(1219,508942496047562769),(1222,3547423),(1224,420),(1226,1080977170870444062),(1227,105563720646689),(1228,129207314809039),(1239,16980025497),(1241,120960977551507),(1245,414381199335882783),(1252,827043686533867342118183862342),(1253,1134987379708313724),(1254,864771402066083904),(1259,777458384895057659619990446120),(1264,72542633438249964938723358),(1272,16980050034),(1273,139103388975218),(1277,1139544860908757149),(1278,139103389007986),(1279,16980443250),(1280,1135026962529230864),(1287,13651113095329869389879),(1290,8633787858466026315806),(1292,1396179110161997862),(1294,1049465171377447046),(1303,981884777949028379),(1305,120410080493651),(1306,3449203),(1310,134155586682994),(1314,1135037413930401964),(1315,129207784546474),(1316,138554036093043),(1320,28723126303),(1321,138554639982707),(1323,1058466323385409671),(1328,129207784136843),(1332,1139543212648317098),(1337,1657386792527921231),(1340,1135026963468754974),(1342,810742502202261534),(1343,139104060407989),(1347,864790096045736000),(1349,13355960682153647882282),(1351,118211795402866),(1353,1058472916428152946),(1354,481935743771099215),(1358,127007486197895),(1360,8634112154473641828406),(1364,3449191),(1371,8523413693231168536710),(1372,14020966716625669070880),(1375,35738154893344),(1379,63225945579546),(1382,1058472919313989746),(1384,1585329197416046624),(1386,1017933926604423282),(1387,8486466157489234174016),(1389,1058466322848080019),(1400,139104597278893),(1402,50029926801430),(1403,73752592532275843088703636),(1405,13356005721448725102666),(1410,193),(1413,1630431714076123171),(1416,1558357077675171922),(1422,139104328925397),(1426,61146779970955291979548794257175543842),(1429,563012080190611473),(1433,12147957874),(1449,123616834470152191827386402),(1452,432),(1455,1558296054712647711),(1461,13577366650333239771215),(1463,127558852821161),(1464,15503999145),(1465,16376537319),(1468,1040451375120064627),(1478,132506923425997),(1482,132506654998701),(1483,1085496718316142765),(1484,11806208974138932191257),(1487,132506990731440),(1496,9298240006267967611082),(1506,1022418831782772889),(1508,9298240006267967209642),(1511,203417369329699),(1515,9335151511563212128460),(1518,9335110967620351402099),(1522,1507445),(1525,76472675437228434505547921),(1528,14027399352),(1532,1396179110161997846),(1538,277328793864097631546246447120),(1543,35738154827808),(1563,34759827299621232085032989),(1566,1058466873409249419),(1571,12765664862997775466522),(1574,1085496717980950733),(1580,1067467472507240593),(1583,1396146124410241031),(1587,1414224299627569205),(1588,127008761258150),(1596,11585046229479498154034),(1599,130306826453197),(1607,68723839221802),(1608,134156593717432),(1609,35737349390365),(1612,16174686381),(1618,127008022716551),(1622,16175128693),(1635,1085496718383489169),(1637,1139539913106604205),(1641,1139539913106366621),(1645,8855491110951476633678),(1646,134155922120857),(1649,13651108582384393183287),(1651,1135035763588415581),(1653,105563720744993),(1660,105563317084191),(1665,1135026961186545691),(1667,927847086958968896),(1674,9298240006262598221958),(1675,105563720712225),(1682,927847086958428193),(1683,1139531116342124698),(1684,1035933478015516705),(1685,7084261373319203307553),(1686,159),(1703,981890282486972449),(1708,1053947876525031457),(1715,183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2377796 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17415d8a571395 0x21b4184884d0486 0x90e5ac898d0586 0x2192139c27506f1) (w 0x275c16282730076 0x232c21081f705ce 0x15641218329086a 0x1f3c38b85b503d2)) (q (w 0x2aa45ac86c10e7a 0x1024406403b9322 0x1b7c18b8037017a 0x24d44a38d0302ca) (w 0xb0c008886d1132 0x9ce5ac898d0212 0x184400cc0190b05 0x25ac4c386570a7e))) (q (q (w 0x2aa41bc80390e9e 0xca421084351322 0x1c5c46582e70f9e 0x68c43442758e7a) (w 0x6c4162828b04ea 0x10840fb82e713ae 0x9cc19484351196 0x442da842d0076)) (q (w 0x1f3c38b81b30212 0xee5ac86c10e7a 0x24f44a38281120d 0x1cf43d687770b6a) (w 0x68e27387e50e8a 0x14fc308801911fd 0x2aa45958657055a 0x1f3c21084351322)))) (q (q (q (w 0x232c1bc811d05ce 0x66194873d0e2e 0x1a402980350fa1 0x47400c893b1206) (w 0x6c44c88aa906f2 0x275c14582c7058a 0x7dc5ac86c105ce 0x108438b88cb086a)) (q (w 0x66194873d0f9e 0x154207804b006d 0x64434885b16a6 0x7dc17389d70362) (w 0xca421a88cb0842 0x1c5c2da82c30346 0x1b0439e87cf0eee 0x340dc401996b2))) (q (q (w 0x2c1401d80190097 0x34b40d981090022 0x25240a588d48033 0x2c1413e403b91c6) (w 0x1ab2029cd2d000a 0xf4c01e853f0026 0x14445af895908f6 0x944002887710ae)) (q (w 0x353c21687e50e26 0xf6582899700da 0x82c1bf811514f9 0x61429d8651070a) (w 0x353c01e83291666 0x33ac1e889971a2e 0x640298011160a 0x25b201ecd2d0212))))) (q (q (q (q (w 0x161404a81d30092 0x34c2ac855109ba 0x235c42b820109b6 0x2aa43f2873d0f9e) (w 0x345c07c83d11322 0x139c1288d250726 0x1c142f0845280a7 0x265426d855109ba)) (q (w 0x9441c9818504da 0x25613c8a3c80db 0x14c194842100d9 0x1cf43e785b509ce) (w 0x34a41e887e50e8a 0x26445548d25048a 0x34c03e405384a2 0x1b612888d710ae))) (q (q (w 0x13742e88c67080d 0x136c1e983d50bae 0x29e429d87c90e0a 0x1b04128818504da) (w 0xca43f2874516b2 0x9140298d4f00da 0x2c1469483d11a4a 0x6412881090022)) (q (w 0x34b401e89911552 0x23542f484168023 0x21c41c814f0033 0x1b4c1798a5311c6) (w 0x215c01b815b017a 0x10b400882c3003a 0x235c43b8b59131a 0xf66968b05051a)))) (q (q (q (w 0x57c21681230485 0x441b185b50452 0x264451a828d00f6 0x2ae201ecd2d007a) (w 0x1cf43e787170a22 0x1b7c1f8803680a7 0x21b41218d0302ca 0x48c5ac898d11c6)) (q (w 0x2c14008842d171a 0x46c294406d8586 0x10d4465824f05ca 0x1cf438b806d0136) (w 0xf601e8011171a 0xf2036c6a3034d 0xa3c4cc403d9a5a 0xfd42e58a5301e6))) (q (q (w 0x5ca04dc56506c6 0x2b6c26941098be6 0x295c24385d5036e 0x235208ac05d07ea) (w 0x175c3f440b7816e 0x52e2ea85cd07a6 0x2de42b80d3016d 0x1c520a5c20f0295)) (q (w 0x99433b414f9a5a 0x1114084415b8236 0xb9418580c707ca 0xbd2063cb3302b6) (w 0x44582803d043e 0xc8433380ae807b 0x24dc18c869907c2 0x17bc53481ed041e)))))) (q (q (q (q (q (w 0x98407940af989a 0xb5c471410994a6 0x5ce43b88d110ae 0x241c43688990301) (w 0xdc0c0c17302be 0x28d403d80af0212 0xb0c5ac89910d82 0xa342b28c4d0b6a)) (q (w 0x2be008803d160a 0x154426e81f30091 0x215c09e82e109b6 0x1f3c68b80f904a2) (w 0x1ec5ac87070e7a 0x1261468991146a 0xf4c382855312a1 0x83c2e685d50bae))) (q (q (w 0x2aa41228049191e 0x1f944c883d10e8a 0xe4c14688b3010a 0x94469489971a4a) (w 0xf40088b05015e 0x144421540858aca 0x215c46a85e911c6 0x16d411480af960a)) (q (w 0x442b2808503ce 0x2140f38207007a 0x159401e8011160a 0x241c0af88d0810b) (w 0xa344c88a3500f6 0x21669680848213 0x16bc03280a10fed 0x234442b8173006e)))) (q (q (q (w 0xb0c01e8b0511ae 0x19600880851a5a 0x56c1be83ef0735 0x1b7c172883d0222) (w 0x216c1a088cb0612 0x1cf438b803d120e 0x27a050c0110542 0xa840c8800b00e2)) (q (w 0xc2c465889a8017 0x8ac626815b05ca 0x242038c2a10756 0x914436893d01a6) (w 0x662048c9911552 0xb5c4eb886510fe 0x232c21082e905ce 0x15640488329086a))) (q (q (w 0x2c01b824500e2 0x1cf43e787170b6a 0x26445548b590d82 0x19401e80a109ce) (w 0x4469682c30542 0x864416400b810a 0x1d945cc4071886a 0x1c5c436882d05d6)) (q (w 0xb140a4409f8e7a 0x47408c8163006a 0xb9c1bc806913ae 0x204c411881105d2) (w 0x29c19488cb104a 0x16d40058071013e 0x1b0439e87170c1a 0x2844c88aa916b2))))) (q (q (q (q (w 0x4469682a100ca 0x17a43d5400b810a 0xc40568037001a 0xd61618b0506ea) (w 0x34436805310bd 0x2634005803500ca 0x34b401e8b0516b2 0x1a02005c011010a)) (q (w 0x254422986510816 0x154426d84dd012a 0x16d416188d70aaa 0x1cf43e782510726) (w 0x264455487e50e8a 0x49c00186ca806b 0x257c11d80cd01aa 0xe5ac86c112da))) (q (q (w 0x34b41d5822b14f9 0x56c2f98bc480cb 0x15fc2cc8cc70c52 0x61412580650ab2) (w 0xd2032c8b31a5a 0x215c47180d300fa 0x92c03281c711ae 0x22cc4c88aa9048a)) (q (w 0x265c68b8d250726 0x34b400582511a52 0xf40088b05010a 0x7c40d6801a8017) (w 0xc3450c83250646 0x1ec5ac8707157e 0x461468991146a 0x30dc41c852b13f5)))) (q (q (q (w 0x2c161815d006e 0x206a00dc667160a 0x17a416780c3135e 0x6e582828d0036) (w 0x2a1c00d82e50c65 0x2c5828b71046e 0x20e40888d268037 0x11c401b8c37107e)) (q (w 0xb0c1ff864104ae 0x1564582828d0016 0x17a400a82ce806b 0x2c1414685b5006a) (w 0xd65f2863c802b 0xb942ac828d07fe 0x2c1442b801b002a 0xa6c35f80ba802b))) (q (q (w 0xdc00a801b94a2 0x1962bc8010807b 0x2038c00b002a 0x1f60058b050d1a) (w 0x2042042c0650015 0xdc00d8a7d135e 0x2c11b8b7102ba 0x89200dc2c3160a)) (q (w 0x1afc3d68707146a 0x11439e8b591322 0x2560058b0514a2 0x1f617382e900fa) (w 0x6c03e863314f9 0x8dc03882e505d6 0x6e00a800b16e2 0x2c58281510299))))))) (q (q (q (q (q (q (w 0x1c66581de80e3 0xfbc10d8a7f026e 0x2c03885f50a4e 0x17dc0f640078ab2) (w 0xb0c01e40718b52 0x15c201ec01b000e 0x26bc274867700e2 0x19417282eb1022)) (q (w 0x2c0038bdd007a 0x112003c01b002a 0xf60058b050d1a 0x199457884b50a91) (w 0x1d3a022cb7901e6 0x25436f87170152 0xb0c01b80d30e7a 0x1c60a1867680cb))) (q (q (w 0xf404282e700c9 0x4201ec007002a 0x15e44d7881105d6 0x16ac11a801080cb) (w 0x334c0c5407d8af2 0x84c02285d10832 0x19403e85710bee 0x217c4348861109e)) (q (w 0xe5c58885d0808b 0x15c42fb82130686 0x137c40889af09d2 0x1eec360871301da) (w 0xdc13584790f7a 0xf442f828d008a 0x2c00a801b000e 0x22430240078586)))) (q (q (q (w 0x1c2d18031049a 0x29f2003cd2d0016 0x345c4d78a87030a 0x2c146968b71046e) (w 0x87200ac0070016 0x13a42b885f70426 0x345c67589af0146 0x2c5828d2d132e)) (q (w 0x3744fd4007800e 0x6e33389af01d6 0xed2003c0070029 0xc94008889905d2) (w 0x1ec18c817302be 0x15e42da8b05051a 0x2d6436080070016 0x14b200ac991146a))) (q (q (w 0x254c19e403d96a6 0x2bdc172805b04fe 0x38c3398d15012e 0x2c1400a80370466) (w 0x8c400381e90586 0x1d1400580f30716 0x10f455b40158fca 0x5d400289971a2e)) (q (w 0x1f0c0798669002a 0x163c2cb8c690546 0x85410b83d30712 0x83c2e58d2d16e2) (w 0x2c140f48bc90c16 0x6d200ac00b000e 0x75c02781bb14c2 0x5bc2c684fb004e))))) (q (q (q (q (w 0x1c00a85a3102a 0x8cc0db40158016 0x6845d889b314c2 0x31341f78a470dfe) (w 0x56003800b002a 0x1e5432081111465 0x9e4c88a35051a 0x1161fa85d1041e)) (q (w 0x1c2da8b050301 0x264451a828d00f6 0x83c2e48026809f 0x2f14339405b8ab2) (w 0x345c31e865109d2 0x114696804f051a 0xdc3058559160a 0x2c0038015017e))) (q (q (w 0x1164c88a350586 0x2e7c1c088b308d9 0x17141e5404f8ed6 0x1c022816f009e) (w 0x1742022c0150016 0x1141f7801500b6 0x31fc23880fe809f 0x11400a8559009e)) (q (w 0x16d4114801c802b 0x34b45ac898d000e 0x1166968206803b 0x1141358d2d1a9d) (w 0x1c0058b05003a 0xdc00a8991146a 0x76161800b0d1a 0xea022c0b711c5)))) (q (q (q (w 0x1c2da8b050452 0x7400a803b9a5a 0x81c1358d4e809f 0x28d4696805b84a2) (w 0x540058b051322 0x2a027c04f000e 0x2d44a340658d1a 0x1ec0af80fd1132)) (q (w 0x42400886c1146a 0xa3439e8b591322 0x264451a805a80fb 0x34b4003800b160a) (w 0x341c20a80e680b7 0x2c1411488e311aa 0x54003800b0b6a 0x5600e804f0c1a))) (q (q (w 0x762d182dd1491 0x345a00acd2d0029 0x2c1400a8d2d003a 0x56005804f000e) (w 0x14f4043812f1071 0x235c471809d051a 0x6fc0038b0510ee 0x2c00a83f5153a)) (q (w 0xdbc426401d80ba 0x21b429e80d3025e 0x142c00e828d0e0a 0x34b40df8135006e) (w 0x174454e85d70d1a 0x2c161805d07ea 0x7600a8213000e 0x19401b8d2d0089)))))) (q (q (q (q (q (w 0x7400382c3160a 0x1c2da8228808b 0x766968045003a 0x1ce417d83bf1391) (w 0x13465281be808b 0x190426e8082809b 0x140c0268471006e 0x1140398857025a)) (q (w 0x28d4285851b187a 0xff441c84ab0e8a 0x25244c187e51322 0x235c47188df11a2) (w 0x15e42da82c310ee 0x1f2026c28d09ce 0x742bc804d0b6a 0x2c140058007002a))) (q (q (w 0xa5a01dc01d0076 0x168c5ca8b9704e2 0x1c005801d0076 0x34b4024401d802a) (w 0xee58288e310ee 0x23f2026c01d000e 0xc01f82e705d2 0x21841948c8f12be)) (q (w 0x16d469683d1109e 0x6140c684e704a2 0x1c582804d051a 0x1e00e80150442) (w 0x1e003805b0039 0x56471843111a9 0xdcc045822701e5 0x8e468a81290386)))) (q (q (q (w 0x18bc0f4822d0492 0xb0c00ec3c10ac2 0xda01fc00b000e 0x51c46a8193053e) (w 0x235c47188d11292 0x2c1402f404d90ee 0x16d40ee803f009f 0xfc026800b000e)) (q (w 0xf042da81dd04ce 0x2c14161800b000e 0x78c0e0403f9a5a 0x6842898acd1526) (w 0x804017838b125e 0x15841e082b90462 0x345c4cb822d02ea 0x16d40ee82671a4a))) (q (q (w 0x1c00e8b590e0e 0x94458282c30016 0x13741ee402f807e 0x14445af806912c2) (w 0x1c4c0178d4f0bd2 0x94443b88d70fca 0x7469283c107a2 0x77458282c3007e)) (q (w 0x614003800b0b6a 0x2c00385b503ba 0x7f2017cd2d007e 0x3bc32e80f30792) (w 0x168c0218a3d12ce 0x2c0038561005e 0xdfc13440078586 0x324c30a857e8017))))) (q (q (q (q (w 0x14ac1fe882f0986 0x21a4554819b0a16 0x264451a8a150c82 0x261418887aa805f) (w 0x2634582885711ba 0x219a01fc00716b2 0x92021c007038a 0x133a012c6d3075e)) (q (w 0xcfa004c00b0012 0x26004837d07d2 0x1c23884950045 0x6ac0bb87808047) (w 0x27344e587510eea 0x13639e87ad0e2e 0x20e41e9812f0a11 0x23744c2808715f6))) (q (q (w 0x209202dc8e3013a 0x29c21a870502ce 0xa0c054809f0bb2 0x1ec39e87ad0e2e) (w 0x3c44c88a35051a 0x2ac078817d00b6 0x1ec0118009009a 0x28d45828025051a)) (q (w 0x1c440879b1322 0xb843a1402380ba 0x1c1c2318bf105ca 0x287433b406596b2) (w 0xdc17082e50882 0xbc43240698586 0x3cc03282df00d2 0x2c143bc803f0016)))) (q (q (q (w 0xdc0038b590e0e 0x2e14682c30046 0x1ec4c2887900b5 0x844545402f81e2) (w 0x1ab4279806f07a6 0x1eac09e811d002e 0x2d64383898d01a6 0xb0c01b88810f36)) (q (w 0x264451a828d00f6 0xdec07a8482807f 0x21b42a180550caa 0x16e4328a151006) (w 0xbc14180a9007e 0x1c5c02680ab01e2 0x22043cd873d0f5a 0x28d4146807b00ba))) (q (q (w 0x7cc359402f9322 0x4f417081630caa 0x261437c837b0f56 0x21dc471809d11ba) (w 0x2d64383898d0586 0xa3403d88810f36 0xcc2032c991146a 0x1efc279855b06f6)) (q (w 0x58c08e806f05ce 0x263406987ab05c2 0x22043cd8b590e0e 0x264451a828d00f6) (w 0x3c4054805b00d3 0x1e6c39e87ad0e2e 0x28d4146807b1102 0x1a202dc2831322)))))))) (q (q (q (q (q (q (q (w 0x21a41ef8c8f0eda 0x16c448893b128e 0x1cf438b80650506 0x1961468b590e0e) (w 0x2c0328013005d 0xb0c5828023006e 0xc44099400b800e 0x2c1446d88dd130a)) (q (w 0xcc011c67b000e 0x2b42017cb050086 0x23742ec80730732 0x238c46f88d110ae) (w 0x1eb43bb887711b6 0x2c1401940658e7a 0x26540a0886c80fb 0xbc032807d10d2))) (q (q (w 0x2c14005828d00f6 0x2e0038991146a 0x5a448f81210885 0x28d4146807b111a) (w 0x1dc31e402f9322 0x264451a828d0ab6 0x32406785b280ef 0x25ac4388795062e)) (q (w 0x2d644c68077123a 0x264451a828d00f6 0x1cf438b80a9005e 0x13bc3ca4077800e) (w 0x6bc5e7839f1106 0x1c5c054802f00ee 0x1e6c4c88a350e7a 0x2b1a017c0071102)))) (q (q (q (w 0xf7c3a7809906b2 0x1e6c448893b127e 0x28d4146807b1102 0xba03bc0071322) (w 0x8c03b842d112e 0x1a448f402f8cf6 0x4f40208017035a 0x1dc054802f006e)) (q (w 0x1cf438b82c30046 0x1c5ac8707131a 0x73401b402f8cf6 0x2c161802f1262) (w 0x1c4c88a35051a 0x23740478894805f 0x21dc46d88df0bd2 0x1c4c88a35160a))) (q (q (w 0x3946814041851a 0x1a600380f1011e 0x1a6034896b031d 0xdc01f801300b5) (w 0x54c07880a900d2 0xb0c58280410506 0x2c003873d0e2e 0x764434403f805e)) (q (w 0x2c14017803f10ae 0x34011402f8016 0x2ba01fcb050086 0x2c017803f0096) (w 0x474023400b960a 0x6b40f982b30dba 0x1c1c069813d05c2 0xa3403d825116b2))))) (q (q (q (q (w 0xa017c991146a 0x213c19483c506be 0x1954017885710d2 0x338c440879b06f6) (w 0x190423e807b0c7a 0xa344c88a350ab6 0x5e40cd403f84a2 0x338c6a7803f07a2)) (q (w 0x156c146813f01f2 0x35646948ceb1a2e 0x28d4582800b04a2 0x1512005c0071322) (w 0x34b4005403f84a6 0x7d40ea82088017 0x195414a857f08fa 0x2b5c1bd81cb0c82))) (q (q (w 0x234446e89850df2 0xb0c43b88db11c6 0x1ec440879b1552 0x1064c88a35051a) (w 0x1eac08e801700dd 0x27400bc13d01a6 0x15e4161868d006e 0x10e5ac8707131a)) (q (w 0x16ec2db802711a9 0x29cc4a9868907a6 0x1cf43d683c7077e 0x9e46f87e50e8a) (w 0x9c17d80730139 0x252456884ab05e2 0x235c43b804311a2 0x1d1439e87ad0eee)))) (q (q (q (w 0x2c2af88df0fca 0x9e0038b0511ba 0xb9446a877900e1 0x215c06982e10182) (w 0x9440028b590e0e 0x254a021c28d1a5a 0xe2c0cd8a730b6e 0x165c46a82930b32)) (q (w 0x7440608c690b1e 0x215c675813d01a6 0x1cf43d6828d0abe 0x1f943a28b590e0e) (w 0x237c46e8991146a 0x10c4688d2d04a2 0x2c0038b05004e 0x1de4080826e804f))) (q (q (w 0x11e3bc826e8087 0x29cc05a835918f1 0x194431e88690f5a 0x213c42d88670ce6) (w 0x1a3411a859900fa 0x28d45ac86c10e7a 0x44172828d1322 0x2c01380070af2)) (q (w 0x217c5f28a0e8097 0xdc4c88a350ef2 0xf405a405b8586 0x1c4202805b10b6) (w 0xdc00b884f10d2 0x263439e82c30096 0xa3403d8b590e0e 0xb9c1728991146a)))))) (q (q (q (q (q (w 0x2c01385790022 0x4940ca403d9a5a 0x33412880f7098a 0x11e40608bcf01aa) (w 0x18bc14980471a9e 0x157c582802919d6 0x1c4c12880050016 0xf4146807b0fca)) (q (w 0x11e0038991146a 0x2fac0ce81311a55 0x12740c28a7d048e 0x5d46a781790036) (w 0x6e68b8ceb0bf2 0x4944a982f107e5 0x2a540668c470962 0x283c0608b0b07b6))) (q (q (w 0x2dc4136801b08f2 0x157c58280291a4a 0x1eb412880270016 0x1f9438987450e7a) (w 0xa3403d88810f36 0x1c4c88a35007a 0x123a00dcd2d008e 0x2b440338349078e)) (q (w 0x1ddc34688d114e6 0x237c43b873d0f5a 0x215c2ec8017006e 0x2c1447188df11ba) (w 0x6c00585790586 0x1ec5ac8707131a 0x1c4c88a35051a 0x10d401f85a4804f)))) (q (q (q (w 0x1f4436884f10d2 0x1cf43d6800b0af2 0x1a0a01ec2e7000e 0x21a419485d917ca) (w 0x1a3401b801710da 0x1cf43e782c3007a 0xa0c5ac8707131a 0x44172801b000e)) (q (w 0x34b400580270af2 0x2c1443b80488017 0xc2738188802f 0x19541e2835f05c2) (w 0x2d6438382510b26 0x4fc4c88a3500f6 0x323c0d7832919d6 0x5c136828d07a2))) (q (q (w 0x1c58283d10052 0x2e696800b0036 0x181a00bcd2d04d9 0xb0c4f981ff056a) (w 0x27fa00dc00b000e 0x21a2013c2930b52 0x106c4b1403d9a5a 0x19b41498bd70d22)) (q (w 0x1fdc33e8658807f 0x1264a481c8808f 0x20e4089868d0d51 0x26340238049007e) (w 0xb0c39e8b590eee 0x158c0058b050cb6 0xd12023c0070036 0x1c00d856302da))))) (q (q (q (q (w 0x13c024c00b0276 0x11c003801b0ac6 0x78403a89e0808f 0xb9408d84028097) (w 0x20bc015889310be 0x2184427865b007e 0xae696873d0e2e 0x12c01581070391)) (q (w 0x2c140238d2d10ae 0x2c003801b0ac6 0x2c1402488de8057 0x2c1446f804f10d2) (w 0x158c0158d2d10d2 0x902015c0070036 0x27c418184b7004e 0xac6758d1719ba))) (q (q (w 0x2c32d8b051a5a 0x6e003801b0ac6 0x62013cd2d10d9 0x5200ccb050322) (w 0xdc06987ab030e 0xb0c0b080650032 0x237c46b88770016 0x236c2b188e311ba)) (q (w 0x1c00d8b59131a 0x2c1404e402b960a 0x5b400a402b8056 0x56015801b160a) (w 0x55c035831518bd 0x44408c803909ba 0x1a3401b80d30f56 0x21dc00582c3002a)))) (q (q (q (w 0x238c46e88df11ae 0x263439e87770056 0x1c00d8b590e0e 0xf1c17d4015960a) (w 0x2dac13b80730a2e 0x21dc00a88d115a2 0x238c46e88df11ae 0x6c39e87ad0eee)) (q (w 0x2c1404e8b05000e 0xcac196825a802b 0x1c0c3ef852f0b3a 0x21dc0c185550aa2) (w 0x238c46e88df11ae 0x236c003801b002a 0xae582809d160a 0x1974292848d06d9))) (q (q (w 0x137420340398806 0x1a7c23983d90656 0x14445af89610a5e 0x2c01c8d4f0bd2) (w 0x20e43f2871304a2 0x237439e87cf039e 0x237c00d88e3000e 0x5844cb8cf90056)) (q (w 0xf5a01fc015160a 0x1374297832b065a 0x2dac0fc82510aa2 0x21dc01f88d108c2) (w 0x1eb447188dd11be 0x1c00d80150e7a 0x2740158579160a 0x3640264015960a))))))) (q (q (q (q (q (q (w 0xfe421b819f00a2 0xdf41c18a010a16 0x24940b58317005a 0xb0c58281911a06) (w 0x2d644c685630016 0x21344a389351132 0x540b0809f0612 0x42a015c0070036)) (q (w 0x134094880d0166 0x294079801300c6 0x2b5416084db07d2 0x594172811100ba) (w 0xdc06983530f56 0x2c1618b050056 0x250c5ac898d0ac6 0x251c49a8899127a))) (q (q (w 0x58404f8309109a 0x4e003801b002a 0x139c0c88091006d 0x4c006802b920e) (w 0x6c00582c3160a 0x5840038563002a 0x7541c885828027 0x151c2f186111272)) (q (w 0x195c0bf851711fa 0x1b04078805504a6 0x10d44c88aa916b2 0xb9c3e783290842) (w 0x1cf438b88cb05d2 0x1d3c19b8204805b 0x4740168891127e 0xca4465842106f2)))) (q (q (q (w 0x5400582c30026 0x1cf43e787170ac6 0x9a009c0070036 0x97201fc0130036) (w 0x18443c28939058a 0x195c5a9817f0476 0x2d6436080f1005a 0x108421a89911552)) (q (w 0x232c17387cf0652 0xfc01e873d0e2e 0x1c005801b002a 0x136c19d40138026) (w 0xb601b852d09ba 0x96422c8b25181d 0xb9c01c84dd101a 0x213401b835302ca))) (q (q (w 0x17c184809f0d1a 0x2c1618b0502c2 0x1eb444c80130af2 0x1c5c0548b59131a) (w 0x6c4a380150e7a 0x336a013c01b004e 0x209c4038039008a 0x146c3098ce7108e)) (q (w 0x5fc28f85170a22 0x1544c3865716a6 0x1f943a2843501e2 0xca439e87cf0842) (w 0x108400583368073 0x54194873d0f9e 0xf4003893f1122 0xe4161868d006e))))) (q (q (q (q (w 0x4c1948abf05ce 0x5401380a70016 0xf201fc0070036 0xb9c01c803f009e) (w 0x6c00580a7157e 0x9c1948013000e 0x34b41e84013802a 0x195c1438002804f)) (q (w 0x154c28887df06be 0x61407885d90a5e 0x1f3c1948421031a 0x9c00b82510e7a) (w 0x2c1400580150052 0x2e00980070036 0x2b2009c093024d 0xc401180159a5a))) (q (q (w 0x2640b440178016 0x286400881ad03a6 0x22043cd8b590e0e 0x264451a828d00f6) (w 0x8e17f83468037 0x2b458281ef0001 0x600b800b0062 0x1b042ad83c30045)) (q (w 0x22043cd8aa916b2 0x264451a828d00f6 0x34b4000401785d2 0x1c161856313fa) (w 0x28641728c908003 0x163c30281d10cce 0x168c018855f16e2 0x1c1c00380010272)))) (q (q (q (w 0x2dca000c00b16b2 0x157c5b786050cce 0x2c2d18031000e 0x98c11783188047) (w 0x7ec3e086e50422 0x236c4c282af0662 0x1b0443b88dd0672 0x28d403d8aa916b2)) (q (w 0xb8400a40279322 0x9445ac8707051a 0x5600580310002 0x34b40d780171a51) (w 0x54013835b0632 0x2c145ac86c1051a 0xa433d800b0c1a 0x158c4fe8001000e))) (q (q (w 0x8c000c0070586 0x2c00085a313fe 0x2f426980368003 0xa341618bf905c2) (w 0x1b7c08c8480802b 0x6f406183a30e52 0x540fd86dd0206 0x19541bd864108e2)) (q (w 0x261447188570ca6 0x21dc46e833911b6 0x2aa45ac8707131a 0xa3403d88810f36) (w 0x21b200ac991146a 0x1cf438b88cb0036 0x226400b893c8037 0x76c0098640802f)))))) (q (q (q (q (q (w 0xa644328a1500a6 0x6f43598c050d9a 0x2b1c11d81af0446 0x5c1948435191e) (w 0x6c17282e705d2 0x263430680150506 0xa3403d8b590d82 0x2c146968991146a)) (q (w 0x4e00380010016 0x2b1c21486cd024d 0xca40178003052a 0x11f412281cb0726) (w 0x190469280410caa 0x87c07c837b0c7a 0x345c2ad8711027e 0xf446948ceb132e))) (q (q (w 0x140058b051a5a 0x2aa4009802904a2 0x22043cd8991146a 0xe14680070002) (w 0x6a2009cc990bd5 0x44400acad50c72 0x5cc40587ab11aa 0x238c42b8019006e)) (q (w 0x2c1618b0511ae 0x2d644c680030ac6 0x226a00bc0070002 0xdac009cb330026) (w 0xfac0c88a8f0102 0xd141278037017a 0x158c161830d06a6 0x40058003000e)))) (q (q (q (w 0x117422480128033 0x2c08d800102b6 0xac04040138006 0x27c00c82e50026) (w 0x1c2b180010586 0x4e00580170006 0x56c22e82d90c55 0x1e3c079401985ca)) (q (w 0x19dc28585ad0a0a 0x640068ad51572 0x2c3e78563160a 0xb9421a824f0006) (w 0x232c19483790222 0x4c003873d0e2e 0x10140164013802e 0xba442f815b0322))) (q (q (w 0x232c02982e505ce 0x21b4427886110ce 0x158c16180170026 0x1cf43e787170006) (w 0x34b400580070002 0x97c24c8d2a8027 0x2c421e8a4518fe 0xdc40f281eb0bfe)) (q (w 0x22cc68b8ceb02ea 0x1645224017932e 0x11143158c5900fe 0x349400b8d4f0e7e) (w 0x265c694821f1166 0x9440ba856319d6 0x2c5828d2d0052 0x4c00380010006))))) (q (q (q (q (w 0x7442e38a188007 0x2d64383855f102a 0x175c65686828027 0x9ec39e87cf173e) (w 0x22cc683401791c6 0x4c346842f1a5a 0x2c14003800b0006 0x215c2e384228027)) (q (w 0x5c00980371a5a 0x1c1c4c680030586 0x2c14000800b16b2 0x4c000803a8027) (w 0xbd408780d0802f 0x4c00280170033 0xc000800b160a 0x15e42e380108027))) (q (q (w 0x46001800b0026 0x34b427d810f132d 0x2c142af8011000a 0x2c0018001000e) (w 0x34b41a9886c800f 0xc34127842f006e 0xc00582c31196 0x1cf438b80070026)) (q (w 0xc00585c70002 0x4400280188023 0xc0008b05000e 0x144402a40018016) (w 0x22dc46488cd117e 0x692001c001160a 0x8429e841d0222 0x175c10785350fea)))) (q (q (q (w 0x7a41fa85cb0baa 0xd7401b40059192 0xc45f86df020a 0x1c4c3d68005145e) (w 0x21cc42a8a510e7a 0x10b40008b05116e 0x34b46b385b50aca 0x9406d8008800b)) (q (w 0x1844095400780ba 0xe2c50e857f0cee 0x1fd2004c9911552 0x2e2318bf102b2) (w 0xf4c2de80090881 0xb7c440879b12b6 0x1c3bc80f30016 0x232458288b7163a))) (q (q (w 0x44628aa1118e 0x6543e24007800a 0x32c286811f0552 0x264451a89bb08f2) (w 0x834269400995ea 0x2f40048037112e 0x1c45f805715ea 0x2a8446388730cf6)) (q (w 0x28d446287e50e26 0x442a80051322 0x4340fd808c800f 0x233400180e10652) (w 0x2c1445b8855000e 0x231c46488c110e6 0x231439e87cf1542 0x264451a8aa90002))))))))) (q (q (q (q (q (w 0x34b400288810f36 0x55406f40059ace 0x3c0cb88bf02f6 0x215458288b7050a) (w 0x400289fd0ac6 0x5c41fa8412800f 0x22dc00280031656 0x233442a88c9160a)) (q (w 0x141018001000e 0x45828007119a 0x2662001cd2d1ace 0xfd409a850b022e) (w 0x164a002c3f5153a 0x10d402a823d047e 0x1c5c02188cd0652 0x157c463862f0e7a))) (q (q (w 0x23244608873000a 0x215434680e90d1a 0x10b40008b05116e 0x34b46b380030af2) (w 0x1e406b88be800b 0x14000868d07ce 0x80c46640078006 0x1400e8b05000e)) (q (w 0x407d80010006 0x405c40039ace 0x405c8002800b 0x1e5c6809a8007) (w 0x1b4c269848b10e9 0x45445f8431017a 0x14440a5831c8013 0x1c45f8a2f08f2)))) (q (q (q (w 0x2334194800907ce 0x3cc2b28239116e 0x4216812314a6 0x21540018b05171a) (w 0x31421840078002 0x1b40a788bf018e 0x48c46688b7000e 0x2c1442a842d171a)) (q (w 0x1e69680010006 0xc21681230289 0x260008b05116e 0xa2439b4007800e) (w 0x170c18c85dd07c6 0xd2005c37b04c6 0x7dc090800b062a 0x25f4194825505ca))) (q (q (w 0x3843608a350f36 0x22040308717119a 0x1cf40918b591322 0x230443988b71542) (w 0x2c1400088c5118e 0x44400a8a2e8017 0x2c4fe88cd04aa 0xc216821f0fea)) (q (w 0x158c4638b05116e 0x407d80070002 0x405c8d670012 0x22dc01988548007) (w 0x359c0018001160a 0x3402f801e800f 0x458288b710aa 0x34b40038d670006))))) (w 0xa 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h23 h29 h44 h48 h55 h59 h61 h95 h97 h112 h124
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2377796 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3910,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u82 Z1000 82),(R Z1901 u97 97),Z2799⟩,⟨⟨(R Z404 u71 71),Z3996,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1233,Z2086,(R Z3198 u61 61)⟩,⟨⟨Z597,Z4109,Z597,Z597⟩,(R u124 Z1433 124),(R Z2324 u111 111),Z3575⟩,⟨Z785,(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u98 Z1943 98),Z2898⟩,⟨⟨(R u65 Z446 65),(R Z4020 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1287 u93 93),(R Z2115 u97 97),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u29 Z634 29),Z4129,(R u29 Z634 29),(R u29 Z634 29)⟩,Z1500,Z2354,Z3620⟩,⟨Z817,Z1777,(R Z2673 u60 60),Z3808⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3951,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z517,Z4042,Z517,Z517⟩,Z1337,Z2170,Z3339⟩,⟨⟨Z674,Z4159,Z674,Z674⟩,Z1545,(R u63 (R u48 Z2392 48) 63),Z3683⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3973,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1212,Z2043,Z2997⟩,⟨⟨Z545,Z4076,Z545,Z545⟩,(R u95 Z1379 95),(R u48 (R u44 Z2236 44) 48),Z3488⟩,⟨Z724,(R Z1627 u31 31),Z2525,Z3725⟩,⟨Z961,Z1872,Z2767,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),(R u34 Z1910 34),Z2804⟩,⟨⟨(R u1 Z415 1),Z4005,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u29 Z1242 29),Z2093,Z3220⟩,⟨⟨(R Z614 u108 108),Z4114,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u124 Z1439 124),(R (R Z2328 u111 111) u125 125),Z3582⟩,⟨Z791,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2624,Z3786⟩⟩,⟨⟨⟨Z172,Z3936,Z172,Z172⟩,(R u18 Z1087 18),(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4026 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),(R u34 Z2125 34),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z645,Z4143,Z645,Z645⟩,(R u29 Z1504 29),Z2364,Z3637⟩,⟨(R Z828 u112 112),Z1781,(R u124 Z2681 124),Z3817⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3957,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u95 Z1160 95),Z2014,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z524,Z4046,Z524,Z524⟩,Z1349,Z2185,Z3424⟩,⟨⟨Z695,Z4166,Z695,Z695⟩,(R u127 (R u95 Z1586 95) 127),(R u63 Z2399 63),Z3690⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2745,Z3861⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3977,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1217,Z2056,(R u124 Z3007 124)⟩,⟨⟨Z554,Z4083,Z554,Z554⟩,Z1399,Z2281,Z3495⟩,⟨(R u7 Z735 7),(R Z1631 u31 31),(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨Z966,Z1880,Z2776,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3919,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u29 Z1032 29),(R u34 Z1918 34),Z2872⟩,⟨⟨(R u1 Z423 1),Z4009,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u29 Z1254 29),Z2100,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z618,Z4119,Z618,Z618⟩,(R u29 Z1453 29),(R u48 Z2332 48),Z3595⟩,⟨(R u48 Z796 48),Z1756,(R Z2643 u119 119),Z3792⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3941,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),(R u7 Z1962 7),Z2912⟩,⟨⟨(R Z483 u2 2),(R Z4030 u23 23),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1306 18),(R u34 Z2134 34),Z3321⟩,⟨⟨Z653,Z4147,Z653,Z653⟩,Z1513,(R Z2376 u112 112),Z3651⟩,⟨(R u18 (R u1 Z838 1) 18),Z1791,(R u124 Z2693 124),Z3829⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3962,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1196,(R u48 Z2025 48),Z2965⟩,⟨⟨Z530,Z4067,Z530,Z530⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2218 u108 108) u111 111),Z3456⟩,⟨Z714,(R u127 (R u95 Z1598 95) 127),(R u48 (R u44 Z2448 44) 48),Z3704⟩,⟨Z917,(R Z1850 u108 108),(R (R Z2750 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨Z392,(R Z3982 u23 23),Z392,Z392⟩,Z1224,Z2064,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z559,Z4095,Z559,Z559⟩,(R Z1420 u60 60),(R Z2297 u61 61),Z3517⟩,⟨(R u95 Z762 95),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3745⟩,⟨(R u18 Z971 18),Z1887,Z2782,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3923,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1059,(R u98 Z1936 98),(R Z2881 u55 55)⟩,⟨⟨(R u65 Z437 65),Z4015,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1277,Z2109,(R Z3229 u128 128)⟩,⟨⟨(R u29 Z630 29),Z4125,(R u29 Z630 29),(R u29 Z630 29)⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u48 Z2342 48),Z3615⟩,⟨Z806,Z1766,Z2647,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3946,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1113 82),(R (R Z2005 u111 111) u119 119),Z2932⟩,⟨⟨(R Z509 u66 66),Z4036,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1325 82),(R u98 Z2152 98),Z3328⟩,⟨⟨(R Z667 u93 93),Z4153,(R Z667 u93 93),(R Z667 u93 93)⟩,Z1539,(R Z2381 u112 112),Z3670⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1796 u97 97),Z2707,Z3837⟩⟩,⟨⟨⟨Z288,Z3967,Z288,Z288⟩,Z1202,(R u48 Z2031 48),(R Z2991 u60 60)⟩,⟨⟨Z539,Z4072,Z539,Z539⟩,Z1370,(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨Z720,Z1617,Z2488,Z3719⟩,⟨(R Z940 u23 23),Z1860,Z2755,Z3879⟩⟩,⟨⟨⟨(R Z400 u71 71),Z3988,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1228,Z2076,(R (R u124 (R Z3123 u108 108) 124) u128 128)⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,Z1428,Z2307,Z3547⟩,⟨Z780,(R u34 Z1720 34),Z2594,Z3759⟩,⟨(R u18 Z983 18),Z1894,Z2789,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3911,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),(R Z1903 u97 97),Z2800⟩,⟨⟨Z405,Z3997,Z405,Z405⟩,Z1234,Z2088,(R Z3199 u61 61)⟩,⟨⟨Z599,Z4110,Z599,Z599⟩,(R u124 Z1436 124),(R (R Z2325 u111 111) u125 125),Z3577⟩,⟨(R u48 Z786 48),(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),(R u98 Z1944 98),Z2901⟩,⟨⟨(R u65 Z447 65),(R Z4022 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R Z2116 u97 97),(R u63 Z3268 63)⟩,⟨⟨(R u29 Z637 29),Z4130,(R u29 Z637 29),(R u29 Z637 29)⟩,(R u29 Z1501 29),Z2361,Z3632⟩,⟨Z820,Z1778,(R u124 Z2678 124),Z3810⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3953,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2946⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,Z1341,(R u44 Z2172 44),Z3341⟩,⟨⟨Z681,Z4161,Z681,Z681⟩,Z1546,(R u63 Z2394 63),Z3684⟩,⟨(R u82 Z906 82),(R u44 (R u34 Z1810 34) 44),(R (R Z2726 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3974,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1214,Z2044,Z2998⟩,⟨⟨Z547,Z4078,Z547,Z547⟩,(R Z1391 u123 123),(R u48 (R u44 Z2241 44) 48),Z3489⟩,⟨Z725,(R Z1628 u31 31),(R Z2537 u97 97),Z3726⟩,⟨Z962,Z1874,Z2768,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R u34 Z1911 34),Z2805⟩,⟨⟨(R u1 Z417 1),Z4006,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u29 Z1247 29),Z2094,Z3221⟩,⟨⟨(R Z615 u108 108),Z4116,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u124 Z1440 124),Z2329,Z3585⟩,⟨(R u48 Z792 48),Z1746,Z2630,Z3787⟩⟩,⟨⟨⟨Z176,Z3937,Z176,Z176⟩,(R u18 Z1088 18),Z1955,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z455,(R Z4027 u23 23),Z455,Z455⟩,(R u18 Z1299 18),(R u44 (R u34 Z2128 34) 44),Z3317⟩,⟨⟨Z646,Z4144,Z646,Z646⟩,(R u29 Z1507 29),Z2365,Z3639⟩,⟨Z830,Z1782,(R u124 Z2682 124),Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3958,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1166 95),(R u48 Z2016 48),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z525,Z4047,Z525,Z525⟩,(R Z1362 u31 31),(R Z2196 u59 59),Z3446⟩,⟨Z702,(R u127 (R u95 Z1588 95) 127),(R u63 Z2401 63),Z3691⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u23 23),Z3978,(R (R u7 Z323 7) u23 23),(R (R u7 Z323 7) u23 23)⟩,Z1218,(R Z2058 u112 112),Z3016⟩,⟨⟨Z556,Z4087,Z556,Z556⟩,Z1400,Z2283,Z3496⟩,⟨(R Z747 u31 31),(R u95 Z1634 95),(R u34 (R u18 Z2557 18) 34),Z3739⟩,⟨Z967,Z1881,Z2778,Z3896⟩⟩⟩,⟨⟨⟨⟨Z88,Z3920,Z88,Z88⟩,(R u29 Z1043 29),(R u34 Z1922 34),Z2875⟩,⟨⟨(R u1 Z424 1),Z4010,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,Z2102,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u29 Z621 29),Z4120,(R u29 Z621 29),(R u29 Z621 29)⟩,(R u29 Z1455 29),(R u48 Z2333 48),Z3596⟩,⟨(R u48 Z797 48),Z1763,(R Z2644 u123 123),Z3793⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3942,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),(R u7 Z1971 7),Z2920⟩,⟨⟨Z486,(R Z4031 u23 23),Z486,Z486⟩,(R u82 Z1316 82),(R u34 Z2137 34),Z3323⟩,⟨⟨Z657,Z4148,Z657,Z657⟩,Z1515,(R Z2377 u112 112),Z3661⟩,⟨(R u18 (R u1 Z840 1) 18),Z1792,Z2696,Z3830⟩⟩,⟨⟨⟨Z275,(R Z3963 u23 23),Z275,Z275⟩,Z1197,(R u48 Z2026 48),Z2971⟩,⟨⟨Z531,Z4068,Z531,Z531⟩,(R (R Z1367 u31 31) u59 59),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3458⟩,⟨Z716,(R u127 (R u95 Z1599 95) 127),(R u48 Z2450 48),Z3706⟩,⟨Z926,Z1852,(R Z2751 u125 125),Z3875⟩⟩,⟨⟨⟨Z394,Z3983,Z394,Z394⟩,Z1225,Z2065,(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z561,Z4097,Z561,Z561⟩,(R u124 Z1424 124),(R Z2299 u61 61),Z3521⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3749⟩,⟨(R u18 Z972 18),Z1888,Z2783,(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3925,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1065,(R u98 Z1937 98),(R Z2883 u55 55)⟩,⟨⟨(R u65 Z440 65),Z4016,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1282 u93 93),(R Z2111 u97 97),(R u63 Z3235 63)⟩,⟨⟨Z631,Z4126,Z631,Z631⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u48 Z2343 48),Z3617⟩,⟨Z808,Z1768,Z2653,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3947,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1114 82),(R (R Z2006 u71 71) u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),Z4038,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),(R u98 Z2160 98),Z3333⟩,⟨⟨(R Z668 u93 93),Z4154,(R Z668 u93 93),(R Z668 u93 93)⟩,Z1540,(R u63 (R u48 Z2385 48) 63),Z3671⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1798 u97 97),Z2710,Z3840⟩⟩,⟨⟨⟨Z293,Z3969,Z293,Z293⟩,(R Z1203 u23 23),Z2034,(R u124 Z2992 124)⟩,⟨⟨Z542,Z4073,Z542,Z542⟩,(R u95 Z1372 95),(R u48 (R u44 Z2224 44) 48),Z3464⟩,⟨Z721,Z1618,Z2499,Z3721⟩,⟨Z950,Z1866,Z2756,Z3880⟩⟩,⟨⟨⟨(R Z401 u71 71),Z3993,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1229,Z2077,Z3177⟩,⟨⟨(R u44 Z581 44),Z4106,(R u44 Z581 44),(R u44 Z581 44)⟩,(R u124 Z1429 124),Z2311,Z3561⟩,⟨(R u48 Z781 48),(R u34 (R Z1729 u2 2) 34),Z2597,Z3762⟩,⟨(R u18 Z985 18),Z1898,Z2793,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3912,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),Z1905,Z2801⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,Z1235,Z2089,(R Z3200 u61 61)⟩,⟨⟨Z612,Z4111,Z612,Z612⟩,Z1437,(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨(R u48 Z787 48),(R u98 Z1740 98),(R (R Z2620 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),(R u98 Z1948 98),Z2904⟩,⟨⟨(R u65 Z449 65),(R Z4023 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1290 18),Z2117,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u29 Z638 29),Z4132,(R u29 Z638 29),(R u29 Z638 29)⟩,(R u29 Z1502 29),Z2362,Z3633⟩,⟨(R Z826 u112 112),Z1779,Z2679,Z3813⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3955,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,Z2011,Z2947⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,Z1343,(R u44 Z2174 44),Z3385⟩,⟨⟨Z685,Z4162,Z685,Z685⟩,(R Z1547 u93 93),(R u63 Z2396 63),Z3686⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2732,Z3849⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3975,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1215,Z2047,(R u124 Z3003 124)⟩,⟨⟨Z548,Z4079,Z548,Z548⟩,Z1394,(R (R u44 Z2247 44) u60 60),Z3491⟩,⟨(R u7 Z726 7),(R Z1629 u31 31),(R Z2538 u97 97),Z3730⟩,⟨Z963,Z1875,Z2769,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3917,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),(R u34 Z1916 34),Z2859⟩,⟨⟨(R u1 Z420 1),Z4007,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u29 Z1248 29),Z2096,Z3222⟩,⟨⟨(R Z616 u108 108),Z4117,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1441,(R u48 Z2330 48),Z3589⟩,⟨(R u48 Z793 48),Z1751,(R (R Z2641 u119 119) u123 123),Z3789⟩⟩,⟨⟨⟨Z184,Z3939,Z184,Z184⟩,(R u18 Z1089 18),Z1958,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z460,(R Z4028 u23 23),Z460,Z460⟩,(R u18 Z1302 18),(R u44 (R u34 Z2131 34) 44),Z3318⟩,⟨⟨Z648,Z4145,Z648,Z648⟩,(R u29 Z1509 29),Z2374,Z3641⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,(R u124 Z2690 124),Z3826⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3960,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1178 u71 71) u119 119),(R u48 Z2019 48),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z528,Z4049,Z528,Z528⟩,(R (R Z1363 u31 31) u59 59),Z2211,Z3447⟩,⟨Z703,(R u127 (R u95 Z1589 95) 127),(R u63 Z2402 63),Z3697⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨Z353,Z3980,Z353,Z353⟩,Z1222,(R Z2059 u112 112),(R u124 Z3112 124)⟩,⟨⟨Z557,Z4091,Z557,Z557⟩,Z1406,Z2285,Z3498⟩,⟨(R u95 Z753 95),(R u95 Z1637 95),(R u34 (R u18 Z2560 18) 34),Z3741⟩,⟨Z969,Z1882,Z2779,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3921,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1046 u23 23),Z1929,Z2878⟩,⟨⟨(R u1 Z426 1),Z4011,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1265,Z2103,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z625,Z4121,Z625,Z625⟩,(R u29 Z1464 29),Z2339,Z3613⟩,⟨Z804,Z1764,(R (R Z2645 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨Z194,(R Z3943 u23 23),Z194,Z194⟩,(R u82 Z1108 82),(R Z1979 u55 55),Z2921⟩,⟨⟨Z497,(R Z4033 u23 23),Z497,Z497⟩,(R u82 Z1319 82),(R u98 Z2148 98),Z3325⟩,⟨⟨Z659,Z4151,Z659,Z659⟩,Z1516,(R Z2378 u112 112),Z3663⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1794 u97 97),Z2700,Z3832⟩⟩,⟨⟨⟨Z277,Z3964,Z277,Z277⟩,Z1199,(R u48 Z2028 48),Z2972⟩,⟨⟨Z532,Z4069,Z532,Z532⟩,(R u95 Z1368 95),(R (R Z2220 u108 108) u123 123),Z3460⟩,⟨Z718,(R u95 (R Z1600 u93 93) 95),(R u48 (R u44 Z2453 44) 48),Z3716⟩,⟨Z937,Z1854,(R (R Z2752 u119 119) u125 125),Z3877⟩⟩,⟨⟨⟨Z395,Z3984,Z395,Z395⟩,Z1226,Z2067,(R u124 (R (R Z3121 u108 108) u123 123) 124)⟩,⟨⟨Z563,Z4101,Z563,Z563⟩,Z1426,(R Z2300 u61 61),Z3524⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨(R u18 Z974 18),Z1892,Z2787,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3928,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1070 u93 93),(R u98 Z1938 98),(R Z2884 u55 55)⟩,⟨⟨(R u65 Z441 65),(R Z4017 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1283 u93 93),(R Z2112 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u29 Z632 29),Z4127,(R u29 Z632 29),(R u29 Z632 29)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u48 Z2344 48),Z3618⟩,⟨Z809,Z1769,Z2654,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3949,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1115 82),(R (R Z2007 u71 71) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z512,Z4039,Z512,Z512⟩,(R u82 Z1329 82),(R u98 Z2163 98),Z3335⟩,⟨⟨(R Z670 u93 93),Z4157,(R Z670 u93 93),(R Z670 u93 93)⟩,Z1541,(R u63 (R u48 Z2388 48) 63),Z3680⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z2721 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3970,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1205 u23 23),Z2040,(R u124 Z2994 124)⟩,⟨⟨Z543,Z4074,Z543,Z543⟩,(R u95 Z1373 95),(R u48 (R u44 Z2228 44) 48),Z3465⟩,⟨Z722,Z1620,Z2511,Z3722⟩,⟨Z952,Z1867,Z2761,Z3881⟩⟩,⟨⟨⟨(R Z402 u71 71),Z3994,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1230,Z2080,Z3194⟩,⟨⟨Z593,Z4107,Z593,Z593⟩,(R u124 Z1430 124),Z2320,Z3572⟩,⟨Z783,(R u98 Z1735 98),Z2598,Z3763⟩,⟨(R u82 Z997 82),(R Z1899 u97 97),Z2794,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),(R u34 Z1906 34),Z2802⟩,⟨⟨(R u1 Z408 1),Z4004,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1236 29),Z2091,(R Z3201 u61 61)⟩,⟨⟨(R Z613 u108 108),Z4113,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u124 Z1438 124),(R Z2327 u125 125),Z3579⟩,⟨(R u48 Z790 48),(R u98 Z1742 98),Z2623,Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),(R u98 Z1949 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4024 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1293 18),(R u44 (R u34 Z2119 34) 44),(R u63 Z3273 63)⟩,⟨⟨Z640,Z4142,Z640,Z640⟩,(R u29 Z1503 29),Z2363,Z3635⟩,⟨(R Z827 u112 112),Z1780,Z2680,Z3816⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3956,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u95 Z1157 95),(R u48 Z2013 48),Z2948⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,Z1344,(R u44 Z2179 44),Z3417⟩,⟨⟨Z694,Z4164,Z694,Z694⟩,(R Z1548 u93 93),(R u63 Z2398 63),Z3688⟩,⟨(R u82 Z909 82),(R u44 (R u34 Z1813 34) 44),Z2736,Z3854⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3976,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1216,Z2053,(R u124 Z3004 124)⟩,⟨⟨Z551,Z4081,Z551,Z551⟩,Z1395,Z2276,Z3493⟩,⟨(R u7 Z729 7),(R Z1630 u31 31),(R Z2539 u97 97),Z3733⟩,⟨Z964,Z1877,Z2773,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u34 Z1917 34),Z2871⟩,⟨⟨(R u1 Z421 1),Z4008,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1251,Z2097,Z3223⟩,⟨⟨(R Z617 u108 108),Z4118,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u29 Z1452 29),(R u48 Z2331 48),Z3591⟩,⟨(R u48 Z795 48),Z1752,(R (R Z2642 u119 119) u123 123),Z3791⟩⟩,⟨⟨⟨Z185,Z3940,Z185,Z185⟩,(R u18 Z1094 18),Z1959,(R Z2911 u128 128)⟩,⟨⟨Z472,(R Z4029 u23 23),Z472,Z472⟩,(R u18 Z1303 18),(R u44 (R u34 Z2132 34) 44),Z3319⟩,⟨⟨Z651,Z4146,Z651,Z651⟩,(R u29 Z1510 29),Z2375,Z3642⟩,⟨(R u18 (R u1 Z836 1) 18),Z1790,(R u124 Z2691 124),Z3827⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3961,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,(R u48 Z2020 48),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z529,Z4065,Z529,Z529⟩,(R (R Z1364 u31 31) u59 59),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3452⟩,⟨Z704,(R u127 (R u95 Z1597 95) 127),(R u48 (R u44 Z2446 44) 48),Z3703⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),(R Z2749 u119 119),Z3873⟩⟩,⟨⟨⟨Z391,(R Z3981 u23 23),Z391,Z391⟩,Z1223,(R Z2063 u112 112),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z558,Z4093,Z558,Z558⟩,(R Z1418 u60 60),Z2294,Z3505⟩,⟨(R u95 Z756 95),(R Z1658 u128 128),(R u34 (R u18 Z2561 18) 34),Z3742⟩,⟨Z970,Z1886,Z2781,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3922 u23 23),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1053,(R u98 Z1932 98),(R Z2880 u55 55)⟩,⟨⟨(R u65 Z434 65),Z4012,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1271,Z2106,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u29 Z628 29),Z4123,(R u29 Z628 29),(R u29 Z628 29)⟩,(R (R u29 Z1468 29) u31 31),(R u48 Z2341 48),Z3614⟩,⟨Z805,Z1765,(R (R Z2646 u119 119) u123 123),Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3944,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1109 82),Z1985,Z2922⟩,⟨⟨Z498,Z4035,Z498,Z498⟩,(R u82 Z1323 82),(R u98 Z2151 98),Z3327⟩,⟨⟨(R Z665 u93 93),Z4152,(R Z665 u93 93),(R Z665 u93 93)⟩,Z1538,(R Z2379 u112 112),Z3665⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),Z2706,Z3835⟩⟩,⟨⟨⟨Z287,Z3966,Z287,Z287⟩,Z1200,(R u48 Z2029 48),(R Z2989 u60 60)⟩,⟨⟨Z536,Z4071,Z536,Z536⟩,Z1369,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3462⟩,⟨Z719,Z1606,(R u48 Z2459 48),Z3718⟩,⟨(R Z938 u23 23),Z1855,Z2753,Z3878⟩⟩,⟨⟨⟨Z398,Z3987,Z398,Z398⟩,Z1227,Z2070,(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z564,Z4103,Z564,Z564⟩,(R u124 Z1427 124),(R Z2302 u61 61),Z3546⟩,⟨Z778,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨(R u18 Z981 18),Z1893,Z2788,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3929,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1074 u93 93),(R u98 Z1942 98),Z2897⟩,⟨⟨(R u65 Z443 65),(R Z4019 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1286 u93 93),(R Z2114 u97 97),(R u63 Z3266 63)⟩,⟨⟨Z633,Z4128,Z633,Z633⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u48 Z2345 48),Z3619⟩,⟨Z814,Z1770,(R Z2671 u60 60),Z3806⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3950,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z513,Z4040,Z513,Z513⟩,(R u82 Z1332 82),(R Z2166 u108 108),Z3337⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,Z1542,(R u63 (R u48 Z2390 48) 63),Z3682⟩,⟨(R u82 Z902 82),(R u44 (R u34 Z1801 34) 44),(R (R Z2722 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3971,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1211,Z2041,(R u124 Z2995 124)⟩,⟨⟨Z544,Z4075,Z544,Z544⟩,Z1375,(R u48 (R u44 Z2230 44) 48),Z3467⟩,⟨Z723,Z1623,Z2513,Z3724⟩,⟨Z953,Z1868,Z2762,Z3882⟩⟩,⟨⟨⟨(R Z403 u71 71),Z3995,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1232,Z2083,Z3196⟩,⟨⟨Z594,Z4108,Z594,Z594⟩,Z1432,(R (R Z2323 u111 111) u125 125),Z3574⟩,⟨(R u48 Z784 48),(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨(R u82 Z998 82),(R Z1900 u97 97),Z2795,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
