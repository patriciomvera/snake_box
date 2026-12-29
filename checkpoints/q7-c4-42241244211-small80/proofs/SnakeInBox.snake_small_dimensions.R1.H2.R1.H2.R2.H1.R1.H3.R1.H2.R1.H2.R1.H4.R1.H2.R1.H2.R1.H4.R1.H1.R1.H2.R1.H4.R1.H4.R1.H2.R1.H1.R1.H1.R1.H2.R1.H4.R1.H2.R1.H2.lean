import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2577098 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 102265185058846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 981896882577490058) (lf 132506990739664)) (node (node (lf 3422773267) (lf 131953610063926) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 133605092909203) (lf 1711436585663037532)) (node (node (lf 10268893321) (lf 15033253984) (lf 10268893321) (lf 10268893321)) (lf 101717107974297) (lf 136903762026649) (lf 3350935)) (node (lf 864778000343957648) (lf 9298023808194401632412) (lf 15101272273) (lf 3219847))) (node (node (node (lf 2617434119) (lf 12214255651) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 15906611405) (lf 16309313715)) (node (node (lf 99516071190675) (lf 138550948364346) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 16443416787) (lf 3293443)) (node (node (lf 50031738740763) (lf 16241279082) (lf 50031738740763) (lf 50031738740763)) (lf 9150449853405433594024) (lf 1558296054712582170) (lf 3211601)) (node (lf 1384611) (lf 614467) (lf 15235342503) (lf 13087408144))) (node (node (node (lf 5033385995) (lf 16107462768) (lf 5033385995) (lf 5033385995)) (lf 35737416622125) (lf 15101206733) (lf 136905641320629)) (node (node (lf 47830836371475) (lf 14631329882) (lf 47830836371475) (lf 47830836371475)) (lf 16443154581) (lf 118211661586583) (lf 3391773)) (node (lf 120409073868947) (lf 12550824091) (lf 53332555767837) (lf 3244381)) (node (lf 100617059360903) (lf 1876181) (lf 7315742819) (lf 10201096216))) (node (node (node (lf 3154370577) (lf 15369355310) (lf 3154370577) (lf 3154370577)) (lf 132503030849705) (lf 63227757764691) (lf 136905641238745)) (node (node (lf 118209782145171) (lf 14362124374) (lf 118209782145171) (lf 118209782145171)) (lf 100617260679318) (lf 53332287332377) (lf 3244331)) (node (lf 10671562897) (lf 106115557187765) (lf 139103322218701) (lf 3285391)) (node (lf 15637749927) (lf 5436416009) (lf 1135039063399366828) (lf 105563585773596)))) (node (node (node (node (lf 1597575) (lf 117658348077086) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 7315497035) (lf 132506722107568)) (node (node (lf 12013707411) (lf 105565599039546) (lf 12013707411) (lf 12013707411)) (lf 102816619602099) (lf 8929206032956583854226) (lf 16980549869)) (node (node (lf 14564139161) (lf 138553498501216) (lf 14564139161) (lf 14564139161)) (lf 136902151184567) (lf 136903761928345) (lf 3506497)) (node (lf 1008911880251703440) (lf 1441187618913452080) (lf 1089996469384528034) (lf 3441021))) (node (node (node (lf 13355901063) (lf 12885426211) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 13960298694) (lf 68727597867123)) (node (node (lf 117110136316053) (lf 119859653066816) (lf 117110136316053) (lf 117110136316053)) (lf 3825639445) (lf 14564368533) (lf 3514795)) (node (node (lf 87421711769739) (lf 136355548954736) (lf 87421711769739) (lf 87421711769739)) (lf 9150449853405299277976) (lf 14698504347) (lf 3342675)) (node (lf 1482921) (lf 1663171) (lf 15570878630) (lf 9664544784))) (node (node (node (lf 11476885643) (lf 16644333688) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 16174948553) (lf 136905641074869)) (node (node (lf 47832446984199) (lf 868419) (lf 47832446984199) (lf 47832446984199)) (lf 11437233557518980268054) (lf 118761685827734) (lf 3408159)) (node (lf 51131384569877) (lf 35738222026805) (lf 105181121531399715324264476) (lf 3440993)) (node (lf 6715398561535624495238) (lf 14430052551) (lf 59930564976683) (lf 123155503644696))) (node (node (node (lf 44533509398541) (lf 136351119769646) (lf 44533509398541) (lf 44533509398541)) (lf 132504104607917) (lf 63227757748243) (lf 136905574121656)) (node (node (lf 118209782145159) (lf 133055269191766) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558569) (lf 103972048106303450790821912) (lf 3277107)) (node (lf 15100797073) (lf 139100906021045) (lf 139103053652125) (lf 3539315)) (node (lf 1400875) (lf 15638012103) (lf 925743) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 15369224222) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 7315628109) (lf 1666395641519816754)) (node (node (lf 12013756563) (lf 119859250413626) (lf 12013756563) (lf 12013756563)) (lf 133602810945683) (lf 6241820755) (lf 139104664527069)) (node (node (lf 17044376608779) (lf 16108003440) (lf 17044376608779) (lf 17044376608779)) (lf 106115288703129) (lf 9150562459341049888920) (lf 3195205)) (node (lf 417827) (lf 1441187618913452080) (lf 958565) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 14362632278) (lf 900812294115631238) (lf 900812294115631238)) (lf 385063) (lf 1654982) (lf 68727329415221)) (node (node (lf 1237015) (lf 12885770304) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 1761367) (lf 3244303)) (node (node (lf 102814874558603) (lf 138555109113976) (lf 102814874558603) (lf 102814874558603)) (lf 32439015923739) (lf 53332555817037) (lf 3490135)) (node (lf 1876149) (lf 11953940565911115726914) (lf 16712081641) (lf 138548129792016))) (node (node (node (lf 42333143965709) (lf 102266258800686) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446953) (lf 16174948497) (lf 9150688575524852891828)) (node (node (lf 87421443301511) (lf 16241279043) (lf 87421443301511) (lf 87421443301511)) (lf 1396146124410372118) (lf 48934106603545) (lf 3178789)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 123709890977949) (lf 3162467)) (node (lf 7046766631) (lf 14430036103) (lf 1941613) (lf 133051108442136))) (node (node (node (lf 14027202705) (lf 12214362166) (lf 14027202705) (lf 14027202705)) (lf 8855234388183685070992) (lf 120410953392339) (lf 2072795)) (node (node (lf 7896026202252887867526) (lf 14630559834) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279136281) (lf 123709622509769) (lf 3424567)) (node (lf 15100780697) (lf 106115557073053) (lf 9298154428528259072156) (lf 3252619)) (node (lf 90068884478223274941366282) (lf 8560262142083443769480) (lf 7584194609) (lf 131951865233436)))) (node (node (node (node (lf 2617319431) (lf 136350046027806) (lf 2617319431) (lf 2617319431)) (lf 15906218155) (lf 15906480331) (lf 16443662547)) (node (node (lf 1220629) (lf 12483117114) (lf 1220629) (lf 1220629)) (lf 8929061901273753084066) (lf 6241820693) (lf 3187075)) (node (node (lf 32437673615379) (lf 16644874360) (lf 32437673615379) (lf 32437673615379)) (lf 136902151184553) (lf 51133398212635) (lf 3342661)) (node (lf 1466531) (lf 12953526449) (lf 2007269) (lf 95667175669776))) (node (node (node (lf 221195) (lf 1876131) (lf 221195) (lf 221195)) (lf 11812593834) (lf 53331750363153) (lf 112434676543674628493180980)) (node (node (lf 47830836387863) (lf 138551351017536) (lf 47830836387863) (lf 47830836387863)) (lf 12416622741) (lf 1540279456911376406) (lf 3490073)) (node (lf 120407194820755) (lf 1414162721943142426) (lf 68725718605901) (lf 3391835)) (node (lf 100617059377319) (lf 1679561) (lf 16712016041) (lf 95667712540696))) (node (node (node (lf 918828891648401546) (lf 117659421818926) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524526737) (lf 123709085524113) (lf 1693419988130267224)) (node (node (lf 118207768879239) (lf 16912449603) (lf 118207768879239) (lf 118207768879239)) (lf 100617327796375) (lf 66526426882121) (lf 3309861)) (node (lf 10671595673) (lf 68723839311925) (lf 121510733389981) (lf 3211625)) (node (lf 7046897705) (lf 5436416071) (lf 110016382146554406048989228) (lf 10940022812))) (node (node (node (lf 3422724115) (lf 123157516910646) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 120410819158163) (lf 1794235)) (node (node (lf 48932092846101) (lf 133055537627226) (lf 48932092846101) (lf 48932092846101)) (lf 66524816023593) (lf 119311441666201) (lf 3391803)) (node (lf 12953264273) (lf 139100905906333) (lf 193520556802136) (lf 3449251)) (node (lf 837765199746654370) (lf 12175328511995280900106) (lf 132507057856721) (lf 10603487262))))) (node (node (node (node (node (lf 1138823) (lf 105563719991326) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 1679437) (lf 132506990739632)) (node (node (lf 5570256915) (lf 133053121708086) (lf 5570256915) (lf 5570256915)) (lf 92484965266054652776169490) (lf 8929206034056162730178) (lf 1711436585663037500)) (node (node (lf 12416393367) (lf 131956428636256) (lf 12416393367) (lf 12416393367)) (lf 136901614297269) (lf 136904298930377) (lf 3375425)) (node (lf 1008893188419813520) (lf 9298010295745849426076) (lf 123709823844560) (lf 3375485))) (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 14832738445) (lf 16309182643)) (node (node (lf 99516339626131) (lf 12885450816) (lf 99516339626131) (lf 99516339626131)) (lf 3825639475) (lf 14295916693) (lf 3326211)) (node (node (lf 50031738707987) (lf 16643981418) (lf 50031738707987) (lf 50031738707987)) (lf 9150449853405433594008) (lf 1558295504352788506) (lf 3244369)) (node (lf 1417379) (lf 680003) (lf 15571108038) (lf 117657408552976))) (node (node (node (lf 5033517067) (lf 16241279011) (lf 5033517067) (lf 5033517067)) (lf 35737416622121) (lf 16174948557) (lf 134706483601589)) (node (node (lf 30238650327047) (lf 15033172035) (lf 30238650327047) (lf 30238650327047)) (lf 9002857885867424759956) (lf 118761685926086) (lf 3490077)) (node (lf 120409073868939) (lf 12550758555) (lf 68725987057741) (lf 3318163)) (node (lf 12282355879) (lf 1026937276964864194) (lf 7315742795) (lf 13087473688))) (node (node (node (lf 3154370571) (lf 11677810734) (lf 3154370571) (lf 3154370571)) (lf 106114751783057) (lf 63228026200147) (lf 136905641238713)) (node (node (lf 100615985488007) (lf 15369683030) (lf 100615985488007) (lf 100615985488007)) (lf 1515577) (lf 66526963769417) (lf 3326251)) (node (lf 12953313433) (lf 106115557187757) (lf 123709890863261) (lf 3359091)) (node (lf 12416589993) (lf 7047028745) (lf 1080994217999302828) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 119857371365406) (lf 1204363) (lf 1204363)) (lf 3288702989) (lf 6241787981) (lf 1990771)) (node (node (lf 10403111059) (lf 12482797626) (lf 10403111059) (lf 10403111059)) (lf 100617462112403) (lf 8929206034056095482002) (lf 16980549853)) (node (node (lf 7969822186296669536392) (lf 868453) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 9150593986187843240136) (lf 3522881)) (node (lf 1008911880117485712) (lf 175926223011896) (lf 827491) (lf 3506557))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (lf 401455) (lf 13960298694) (lf 66528306159701)) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 7852204085) (lf 16443482325) (lf 3547567)) (node (node (lf 120407194837147) (lf 138554572243056) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 990912328639266970) (lf 3359063)) (node (lf 1876137) (lf 1728707) (lf 15168225446) (lf 131951059927056))) (node (node (node (lf 13624369291) (lf 16912449571) (lf 13624369291) (lf 13624369291)) (lf 35737416605713) (lf 14027399313) (lf 139104664330421)) (node (node (lf 87421443301523) (lf 1597546) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501828646) (lf 118211594469526) (lf 3440927)) (node (lf 10478164998020038606868) (lf 35738222026797) (lf 123709890978005) (lf 3490145)) (node (lf 1384489) (lf 1646791) (lf 7181459531) (lf 15369175064))) (node (node (node (lf 44533509398537) (lf 138550143057966) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607913) (lf 102157552558725185994768402) (lf 136905573990584)) (node (node (lf 6715326495144419672198) (lf 136353804124246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 123709622509781) (lf 3309875)) (node (lf 15101075615) (lf 103916399599773) (lf 8265136760400524181660) (lf 3178869)) (node (lf 58827831877675) (lf 14564335817) (lf 876591) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 10604068894) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 7315496973) (lf 1666395641519685682)) (node (node (lf 14161240211) (lf 123157785346106) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 7852433491) (lf 139104664527037)) (node (node (lf 32437673631771) (lf 16241279077) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184565) (lf 9150593986187843141784) (lf 3227973)) (node (lf 811043) (lf 106115557171377) (lf 1876195) (lf 85771570872336))) (node (node (node (lf 1138699) (lf 14630469667) (lf 1138699) (lf 1138699)) (lf 97318524510375) (lf 1712209) (lf 68727597867093)) (node (node (lf 17044108140563) (lf 131954281152576) (lf 17044108140563) (lf 17044108140563)) (lf 12148170901) (lf 1540279456911474758) (lf 3178773)) (node (lf 120407060603019) (lf 1414163272303001642) (lf 68725987057755) (lf 3539287)) (node (lf 1026919682631073954) (lf 1646787) (lf 16175145161) (lf 85772107743256))) (node (node (node (lf 9887797121270329483274) (lf 105564793733166) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446929) (lf 132506252353741) (lf 9298262528114529304756)) (node (node (lf 100615985504407) (lf 16241942642) (lf 100615985504407) (lf 100615985504407)) (lf 101717107957927) (lf 53332287348809) (lf 3195173)) (node (lf 1302559) (lf 33539064438813) (lf 139103053766869) (lf 3260771)) (node (lf 3825606697) (lf 1630343) (lf 68727060930667) (lf 136349643374616))) (node (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 133605092925651) (lf 2072763)) (node (node (lf 7896026205551489900678) (lf 15369715802) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953542169) (lf 136904298930391) (lf 3506487)) (node (lf 12953297041) (lf 139101174472877) (lf 1843297) (lf 3375481)) (node (lf 102816082665643) (lf 1663051) (lf 7584161873) (lf 133051376877596)))) (node (node (node (node (lf 188423) (lf 138549069316126) (lf 188423) (lf 188423)) (lf 12685025453) (lf 13758980237) (lf 16443662515)) (node (node (lf 10182981059645284720658) (lf 131953878499386) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8929043885775664726162) (lf 7852433429) (lf 3227907)) (node (node (lf 50029859659795) (lf 16912449637) (lf 50029859659795) (lf 50029859659795)) (lf 136902151184537) (lf 1558296054712647754) (lf 3162439)) (node (lf 1859747) (lf 106115490054320) (lf 15638225095) (lf 100065222246416))) (node (node (node (lf 352267) (lf 868387) (lf 352267) (lf 352267)) (lf 11812593830) (lf 62128917192721) (lf 112434676557187076642734132)) (node (node (lf 47830433718279) (lf 14362001475) (lf 47830433718279) (lf 47830433718279)) (lf 16443187381) (lf 1540278906820018198) (lf 3522841)) (node (lf 102815008776331) (lf 12685107379) (lf 51133398229021) (lf 3440987)) (node (lf 11745435815) (lf 1745097) (lf 136905372803273) (lf 100065759117336))) (node (node (node (lf 918828892453732493) (lf 119858445107246) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030849709) (lf 8855446076609772716176) (lf 1693419988130267192)) (node (node (lf 118209782161559) (lf 16913031292) (lf 118209782161559) (lf 118209782161559)) (lf 101167352135846) (lf 48934106505241) (lf 3326245)) (node (lf 10671595665) (lf 35738221912093) (lf 139103053766813) (lf 3309929)) (node (lf 7046766601) (lf 7047028807) (lf 139104396091597) (lf 95667980976156))) (node (node (node (lf 5570207763) (lf 12214640694) (lf 5570207763) (lf 5570207763)) (lf 32439284441139) (lf 133604958691475) (lf 138554707230906)) (node (node (lf 10330573011789929414664) (lf 136354072559706) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 66524816023577) (lf 136903762043033) (lf 3440955)) (node (lf 15100747921) (lf 7084401006900703232156) (lf 193520556802128) (lf 3506553)) (node (lf 783720904639398026) (lf 14698520779) (lf 132507057856689) (lf 10940039198))))) (node (node (node (node (node (lf 1204359) (lf 10603749406) (lf 1204359) (lf 1204359)) (lf 3020251149) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 5570453523) (lf 136351656640566) (lf 5570453523) (lf 5570453523)) (lf 92487031301390908245950482) (lf 8043744303020015894674) (lf 1711436585662906428)) (node (node (lf 14563877015) (lf 133055940280416) (lf 14563877015) (lf 14563877015)) (lf 106115288719529) (lf 123709622395033) (lf 3408193)) (node (lf 1008911880251736216) (lf 1581121) (lf 1859683) (lf 3391869))) (node (node (node (lf 4765048839) (lf 12482723875) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 15906480269) (lf 1099011914909499570)) (node (node (lf 99516339658901) (lf 13087801408) (lf 99516339658901) (lf 99516339658901)) (lf 4094074931) (lf 14832836821) (lf 3350935)) (node (node (lf 85232590957988797898440714) (lf 16912449642) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 9150418326558640242840) (lf 14832853195) (lf 3162451)) (node (lf 1482915) (lf 811075) (lf 15571108006) (lf 119856431841296))) (node (node (node (lf 11476770955) (lf 16241680498) (lf 11476770955) (lf 11476770955)) (lf 35737416622097) (lf 14027432081) (lf 139104933028053)) (node (node (lf 47830836371463) (lf 15033983072) (lf 47830836371463) (lf 47830836371463)) (lf 1499191) (lf 972895731106496662) (lf 3522845)) (node (lf 1286173) (lf 846779546229620890) (lf 53332555702301) (lf 3375457)) (node (lf 11745419399) (lf 1630279) (lf 7315742763) (lf 117657945423896))) (node (node (node (lf 1215997189231296518) (lf 131953073193006) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 132504104607919) (lf 63228026216531) (lf 136904835801273)) (node (node (lf 118208171532423) (lf 14362165334) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558581) (lf 53332287234073) (lf 3211569)) (node (lf 15100797081) (lf 106115557187741) (lf 139103322218653) (lf 3391859)) (node (lf 15637815465) (lf 14027399367) (lf 1135037413527748780) (lf 13087506460)))) (node (node (node (node (lf 1335435) (lf 123155906297886) (lf 1335435) (lf 1335435)) (lf 7315267629) (lf 7315529805) (lf 64329148424243)) (node (node (lf 12013723795) (lf 13087752250) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 1744981) (lf 16980484317)) (node (node (lf 1269787) (lf 1876074) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 8265118743802991411352) (lf 3547567)) (node (lf 319523) (lf 175926223011888) (lf 860261) (lf 3539325))) (node (node (node (lf 13745036271623) (lf 1597603) (lf 13745036271623) (lf 13745036271623)) (lf 3154468903) (lf 1704138) (lf 66528306159669)) (node (node (lf 810733705035423890) (lf 12885729344) (lf 810733705035423890) (lf 810733705035423890)) (lf 4094074901) (lf 16443416725) (lf 3383707)) (node (node (lf 102814874558611) (lf 136355683172466) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487963) (lf 1810525) (lf 3408215)) (node (lf 1482925) (lf 1859779) (lf 1908841) (lf 133050571571216))) (node (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (lf 62126769446957) (lf 16175079633) (lf 9298276040563618513108)) (node (node (lf 100615582834835) (lf 16107044931) (lf 100615582834835) (lf 100615582834835)) (lf 1396146674501828630) (lf 1777753) (lf 3490079)) (node (lf 10478164998020038606860) (lf 35738222026781) (lf 123709890977997) (lf 3514795)) (node (lf 3288670247) (lf 14430052551) (lf 7181459499) (lf 10201415704))) (node (node (node (lf 114910844559501) (lf 102266795671606) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607889) (lf 102158438002440724053245970) (lf 136904768684216)) (node (node (lf 7895918115861830975622) (lf 138552827412566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023607) (lf 136903762043093) (lf 3359031)) (node (lf 10537345169) (lf 106115557138589) (lf 9298167940976811344028) (lf 3309941)) (node (lf 58827831894059) (lf 15638077641) (lf 1974385) (lf 15369207836)))) (node (node (node (node (lf 873787397950750854) (lf 131951999451166) (lf 873787397950750854) (lf 873787397950750854)) (lf 12684992683) (lf 14027432139) (lf 1666395090623021106)) (node (node (lf 14161436819) (lf 12483076154) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 5973385237) (lf 1139544861982818492)) (node (node (lf 50029859676187) (lf 16242221170) (lf 50029859676187) (lf 50029859676187)) (lf 136901614280857) (lf 9150593986187708924056) (lf 3260741)) (node (lf 1368227) (lf 12953559225) (lf 1908965) (lf 86871082516496))) (node (node (node (lf 106507) (lf 14631067738) (lf 106507) (lf 106507)) (lf 96768768688294) (lf 53331750395921) (lf 68727597867061)) (node (node (lf 17044108140551) (lf 133053792796736) (lf 17044108140551) (lf 17044108140551)) (lf 16443154611) (lf 12617969311018801217558) (lf 3277077)) (node (lf 120409073885339) (lf 1414163272303001626) (lf 53332555816989) (lf 3293529)) (node (lf 1368103) (lf 1679555) (lf 16175145129) (lf 86871619387416))) (node (node (node (lf 112709673787531) (lf 11677491246) (lf 112709673787531) (lf 112709673787531)) (lf 91882494582086001678942224) (lf 123709085556881) (lf 2039929)) (node (node (lf 118208171548823) (lf 16643981379) (lf 118208171548823) (lf 118208171548823)) (lf 101717107957911) (lf 66526963769431) (lf 3227941)) (node (lf 157232243359766) (lf 68723570860077) (lf 121510733455517) (lf 3309923)) (node (lf 3288670217) (lf 14430036103) (lf 68726792478797) (lf 138548666662936))) (node (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497287824) (lf 118211795902611) (lf 1990875)) (node (node (lf 7896026205551422750854) (lf 14630600794) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023605) (lf 123709622509721) (lf 3522871)) (node (lf 15100780689) (lf 139101174472861) (lf 53332555800657) (lf 3408249)) (node (lf 96218878664843) (lf 58829979623499) (lf 7584161841) (lf 136349911810076)))) (node (node (node (node (lf 319495) (lf 11677319203) (lf 319495) (lf 319495)) (lf 11879686285) (lf 14832771277) (lf 134706483716275)) (node (node (lf 10182981059645553156114) (lf 133053390143546) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8929061900174174208146) (lf 14564368595) (lf 3260675)) (node (node (lf 32437673615371) (lf 16913309820) (lf 32437673615371) (lf 32437673615371)) (lf 136901614182553) (lf 12765561280206010400794) (lf 3342663)) (node (lf 434217) (lf 1597507) (lf 15638225063) (lf 102264245534736))) (node (node (node (lf 614411) (lf 1335402) (lf 614411) (lf 614411)) (lf 11745444006) (lf 12396716473473078755400) (lf 139104933028083)) (node (node (lf 47832447000599) (lf 14362894422) (lf 47832447000599) (lf 47832447000599)) (lf 12685058197) (lf 119311441748119) (lf 3244315)) (node (lf 120407194820747) (lf 12685107371) (lf 68725718605853) (lf 3490139)) (node (lf 100616656707719) (lf 1876169) (lf 136905372803241) (lf 102264782405656))) (node (node (node (lf 2080514059) (lf 123156980039726) (lf 2080514059) (lf 2080514059)) (lf 106114751783081) (lf 1728595) (lf 1693419988130136120)) (node (node (lf 100615985488019) (lf 119861129461846) (lf 100615985488019) (lf 100615985488019)) (lf 101167352135830) (lf 66526426882073) (lf 3162407)) (node (lf 12953313437) (lf 68723839311917) (lf 139103322218709) (lf 3244397)) (node (lf 11879653543) (lf 5973352521) (lf 139104396091565) (lf 100066027552796))) (node (node (node (lf 1812127763) (lf 15369420854) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 133605361377491) (lf 2072701)) (node (node (lf 10330573028832560988180) (lf 138553095848026) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 66524279021593) (lf 136904298930389) (lf 3506491)) (node (lf 15101075609) (lf 9298023808194401697964) (lf 193520556769360) (lf 3539321)) (node (lf 837764100167843978) (lf 13758980235) (lf 132507057660081) (lf 95668115193886))))) (node (node (node (node (node (lf 1335431) (lf 13087522846) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 6241755211) (lf 132506990543024)) (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (lf 92487031319405306755432466) (lf 8929188018558074372242) (lf 1711436585126035516)) (node (node (lf 14563877013) (lf 136354475212896) (lf 14563877013) (lf 14563877013)) (lf 106115288719513) (lf 136904298930329) (lf 3440961)) (node (lf 1008911880251736208) (lf 35738222010417) (lf 13060772240729089523746) (lf 3416479))) (node (node (node (lf 11208417415) (lf 12483584058) (lf 11208417415) (lf 11208417415)) (lf 3288719403) (lf 14027415751) (lf 2007157)) (node (node (lf 117108525703317) (lf 117660629778496) (lf 117108525703317) (lf 117108525703317)) (lf 7852171315) (lf 16443449557) (lf 3449251)) (node (node (lf 87421711769747) (lf 133057014022256) (lf 87421711769747) (lf 87421711769747)) (lf 9150449853405433495704) (lf 14698569931) (lf 3277139)) (node (lf 1417385) (lf 1630403) (lf 127558517047462) (lf 123154966773776))) (node (node (node (lf 13624254603) (lf 16643981347) (lf 13624254603) (lf 13624254603)) (lf 62126769446959) (lf 15101206729) (lf 139104933028021)) (node (node (lf 47832447049751) (lf 1876163) (lf 47832447049751) (lf 47832447049751)) (lf 31339772796951) (lf 118761685926038) (lf 3359007)) (node (lf 51129237069845) (lf 1548349) (lf 68725987057693) (lf 3408225)) (node (lf 12282290311) (lf 1468213065706651654) (lf 59930565173323) (lf 119856968712216))) (node (node (node (lf 1187857) (lf 133052584837166) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 50033618214931) (lf 136905574121688)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136309) (lf 66526963769369) (lf 3162419)) (node (lf 12953313425) (lf 103916399665309) (lf 139103053717661) (lf 3506547)) (node (lf 15637881001) (lf 14564270279) (lf 925803) (lf 117658213859356)))) (node (node (node (node (lf 1597579) (lf 10604027934) (lf 1597579) (lf 1597579)) (lf 7315365933) (lf 5436448781) (lf 1666395641519816786)) (node (node (lf 14161207443) (lf 117660227125306) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 5973385299) (lf 16980484285)) (node (node (lf 17044376608787) (lf 16107044965) (lf 17044376608787) (lf 17044376608787)) (lf 136901614297241) (lf 9150593986187843240088) (lf 3178821)) (node (lf 352291) (lf 175926222979120) (lf 893029) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 14362001443) (lf 22541666230281) (lf 22541666230281)) (lf 385067) (lf 1704134) (lf 68727329415253)) (node (node (lf 954862087250813074) (lf 15369502784) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622771) (lf 9003002018649834406036) (lf 3244301)) (node (node (lf 120407060603027) (lf 138554706460786) (lf 120407060603027) (lf 120407060603027)) (lf 33539064422427) (lf 53332555817045) (lf 3424599)) (node (lf 1876141) (lf 630857) (lf 13282160193960214593576) (lf 136349106503696))) (node (node (node (lf 909820593553113227) (lf 100067235512366) (lf 909820593553113227) (lf 909820593553113227)) (lf 35737416572945) (lf 15101206673) (lf 9298276040563618513076)) (node (node (lf 118207768879251) (lf 16107724912) (lf 118207768879251) (lf 118207768879251)) (lf 1396146674501730326) (lf 53332287348821) (lf 3522847)) (node (lf 12684861589) (lf 68723839311931) (lf 139103322218715) (lf 3539297)) (node (lf 3825541159) (lf 1761479) (lf 7181262891) (lf 131951596797976))) (node (node (node (lf 14026940553) (lf 105565330604086) (lf 14026940553) (lf 14026940553)) (lf 7084346957107568115856) (lf 102158438020455122562727954) (lf 2072819)) (node (node (lf 7896026205551489900690) (lf 123159932829786) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 66524279136297) (lf 119311441764505) (lf 3408183)) (node (lf 12953297049) (lf 139101174472885) (lf 9298167940976811278492) (lf 3342709)) (node (lf 58827831861259) (lf 15638143177) (lf 7584194641) (lf 10469851164)))) (node (node (node (node (lf 73735) (lf 133051511095326) (lf 73735) (lf 73735)) (lf 11611234445) (lf 14832738507) (lf 16443662563)) (node (node (lf 7748434236364146507923) (lf 15369453626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945163411) (lf 7852499029) (lf 3162371)) (node (node (lf 50031738724379) (lf 16643981413) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 1794139) (lf 3293509)) (node (lf 1400995) (lf 12953559217) (lf 1941733) (lf 10939924496))) (node (node (node (lf 2885787659) (lf 15033720928) (lf 2885787659) (lf 2885787659)) (lf 96768768688294) (lf 62128917192777) (lf 112434528969722038816768052)) (node (node (lf 30238650343447) (lf 136352327729216) (lf 30238650343447) (lf 30238650343447)) (lf 12685090997) (lf 1540279456911474710) (lf 3375385)) (node (lf 102815008776339) (lf 1414163272302936090) (lf 68725718605909) (lf 3359067)) (node (lf 10846892702916925472774) (lf 1745091) (lf 16712016073) (lf 10939990040))) (node (node (node (lf 95118293049483) (lf 13087653934) (lf 95118293049483) (lf 95118293049483)) (lf 106114751783085) (lf 132506252353737) (lf 66528305946681)) (node (node (lf 100615582834823) (lf 16644595832) (lf 100615582834823) (lf 100615582834823)) (lf 101717107859607) (lf 53332287348761) (lf 3260709)) (node (lf 10671571094) (lf 68723570860061) (lf 139103053766861) (lf 3342691)) (node (lf 7046832169) (lf 1646665) (lf 68726792478765) (lf 86871887822876))) (node (node (node (lf 1812111379) (lf 119858981978166) (lf 1812111379) (lf 1812111379)) (lf 8855301943827363070096) (lf 133605361361107) (lf 1990843)) (node (node (lf 1253401) (lf 131956025983066) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 136903762043081) (lf 3359035)) (node (lf 15101075613) (lf 139100905971869) (lf 1585320401323098192) (lf 3424633)) (node (lf 102816082649227) (lf 58829979607051) (lf 7583965233) (lf 138548935098396)))) (node (node (node (node (lf 581639) (lf 11678277678) (lf 581639) (lf 581639)) (lf 15906250925) (lf 15906513101) (lf 16309313747)) (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (lf 8929061901273685835922) (lf 14832804051) (lf 3285391)) (node (node (lf 50029859659787) (lf 16107044970) (lf 50029859659787) (lf 50029859659787)) (lf 7084382990303170461848) (lf 1558296054712647706) (lf 3342667)) (node (lf 10773348927599370633250) (lf 581699) (lf 15637995687) (lf 105562780467216))) (node (node (node (lf 2885902347) (lf 16107044899) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 12396716465226405969936) (lf 136905641320661)) (node (node (lf 30238650327059) (lf 14630469699) (lf 30238650327059) (lf 30238650327059)) (lf 16443220149) (lf 119311441649815) (lf 3375389)) (node (lf 120409073901723) (lf 12550824107) (lf 68725987057749) (lf 3539291)) (node (lf 12282306727) (lf 1745101) (lf 9150666052578913616040) (lf 105563317338136))) (node (node (node (lf 2080514055) (lf 11677769774) (lf 2080514055) (lf 2080514055)) (lf 97318524493969) (lf 50033618231379) (lf 1693419987324829752)) (node (node (lf 118208171532435) (lf 123159664394326) (lf 118208171532435) (lf 118208171532435)) (lf 101167352037526) (lf 66526963769429) (lf 3309863)) (node (lf 15100797085) (lf 68723839311901) (lf 123709890928797) (lf 3342701)) (node (lf 12416524455) (lf 7047094345) (lf 132507057627309) (lf 102265050841116))) (node (node (node (lf 5570224147) (lf 12214681654) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 120410953375891) (lf 68727329235005)) (node (node (lf 10330573028832560988168) (lf 15369764960) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106115288719541) (lf 123709622493337) (lf 3522875)) (node (lf 15101075601) (lf 9298023808194401697948) (lf 15101305041) (lf 3187075)) (node (lf 1417261) (lf 14698504331) (lf 132506789224625) (lf 100066161770526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x926124825310a5 0x9243cc82470f3d 0x9261f583c2848f 0x24ce21883e50859) (w 0x1c0c49ac78f0d8d 0x1c0a49cc155126f 0x139c3e7493b8f1e 0x55249ec9291206)) (q (w 0x1114216493f8242 0x1c2e355870a9283 0x1de43bb4943871e 0x196c4a3c707128b) (w 0x4844494949871e 0x25361f585149297 0x1d2227cc4f90785 0x25463bb894f8ef2))) (q (q (w 0x255632e89538afa 0x1dca4abc9350e89 0x1e3c3a249598f1e 0x1bde3c786f692b7) (w 0x1d0c36c495d8e8a 0xec44afc19f0e2e 0x25664ac86ec92c3 0xb724b1c3c50861)) (q (w 0x7842df496585c6 0x25a620a824892cf 0x1054217496b885e 0x111422583c292db) (w 0x25be1fe83c28897 0x1b3a4b8c6a90ef5 0x10cc21746cf8d56 0x23dc29a87f092e7)))) (q (q (q (w 0x25de063893e92eb 0x10ba4bcc34d0fe1 0x25f6259897b878a 0x10c24bfc43b0af9) (w 0xffc218496b92d6 0x260e227842e9303 0x1b44373c77f0dcd 0x55a4c2c19f050a)) (q (w 0xbb4165498781ce 0x262e1a783889313 0x263631a83510d05 0x263e304841f0c05) (w 0x26461f283eb0991 0x1c0a4c9c25b0471 0x153c45c49958dee 0x1c4a4cbc8a91156))) (q (q (w 0x1d061d887410ee2 0x16c44ccc1c30b49 0x22dc459885310de 0x1ad43b087149337) (w 0x1e143c38746933b 0x22f44188014933f 0x268e35687829343 0x1c244d2c74d0e95)) (q (w 0x1bc24d4c57b134f 0x268c36346f18d4e 0x26ae4ab857a8d8f 0x26b63c287870e09) (w 0x4cc00a49af871a 0x1e3c39b49b1825e 0x1bf24dac7451367 0x1e1c37c49b78d52))))) (q (q (q (q (w 0x1cf24dcc6c90df3 0x26c444849b7936e 0x524d8c88d104e 0x4c441ac8c1106a) (w 0x4d64d88135025a 0xe324d8c9b30f05 0x236c00a49bb9352 0x20ac00a48db909a)) (q (w 0x231400a482b914a 0x209c00a4837906e 0x1d8436b4827911a 0x26f604d819f0d6a) (w 0x26e1d8899d0135 0x15842ae84470785 0x26fe1e78428933b 0x27062b0855d0785))) (q (q (w 0xe3227cc4ef09f1 0xb3c43749c3934e 0x271e22083c2938b 0x20e61e188390029) (w 0xb3a4e4c78f0dd9 0x25c432e49cb92b2 0x27364a3865c92e3 0x1c0a4e7c70b0719)) (q (w 0x274e16789d19392 0x1bca4eac2790669 0x1b3416789d78d52 0x1de63bc872e93b3) (w 0x277625c89db8d96 0x1dcc4efc78f0e55 0x278e37886ca93c3 0x279636689d705a1)))) (q (q (q (w 0x208e43988230029 0x8e24b8c9710e61 0xbb447549e783ea 0xb824f4c8a710ea) (w 0x155c1e149eb8386 0x21d426a88848aaf 0x277c3a249ed90f2 0x1e163c3878493df)) (q (w 0x19aa366c6a90d99 0x24ec39549f189f6 0xbb448349f3871a 0x15ea4fac8791156) (w 0x1ba2354c6a90e96 0x1a7e36b82870d3e 0x1b5e47188310365 0x6ca418c70f0761))) (q (q (w 0x16ba426c91d109a 0x1a9436d491d8bd2 0xaa44af46a5833e 0x7dc11e46db8762) (w 0x27de39584b892bf 0xb824fcc63d0cd5 0x55a4fdc1950332 0xeac26549fd8276)) (q (w 0x9941cd49ff874e 0x280e37c86ee9403 0x52502c2d1066a 0x70c11d4a078272) (w 0x1ce2505c2651413 0x283e3968a0d8f0e 0xf3c2174a118a3e 0x28561e4842e9427)))))) (q (q (q (q (q (w 0x199a50bc4650a3d 0x16c44734a198c7a 0x28762ed86069437 0x287e40a85e71025) (w 0x8f2510c1c30b51 0x28960268a238386 0xd343fb4a27885a 0xd3444e4a29869e)) (q (w 0x119445a4a2b8fe6 0x28b633c86771152 0x28be3ed835f10d5 0x28c63f7835f1249) (w 0x28ce1d383ad0b55 0x207e40f88570029 0x27ee4ff89fb0029 0x28d63f5811511dd))) (q (q (w 0x131a51bc1f70471 0x28ee2778a3988ea 0x28f615a861b0539 0x28fe0dc825d0475) (w 0x29062ca85990cd1 0x290e1f583ef0c11 0x10c41f5841508b5 0x17ac4324a45885e)) (q (w 0x179c4314a47923e 0x291e5238a498bd2 0x292e42c84d510d1 0x2174526c5eb1201) (w 0x242429e88ee949f 0x16cc1f84a518fd6 0xefc22d43f18892 0xf4c2174a538776)))) (q (q (q (w 0xd5c0f6833694ab 0xc9c0d4832294af 0x69c0d683248647 0x2966122838e864f) (w 0x1d8a52dc23f0475 0x107c2f24a5d8f1e 0x6ac0f386090c06 0xe9c1d584c494bf)) (q (w 0x29864d6838a898b 0x26b43424a638d0a 0x299e3c386ee94cb 0x268c3b14a698eca) (w 0x1a1435387888ec7 0x165c2f246a78eee 0x1a043c287748eef 0x7cc11c49a38cb6))) (q (q (w 0x258e1f9896294d7 0xe2c536c9950669 0x29c63bf869694df 0x29ce0cf80010da2) (w 0x197253ac5ad0cb5 0x139c32e462b8c56 0x29e6314881894ef 0x1dca3b2c7870ec9)) (q (w 0xbb44584a7b94ba 0x29e440d4a7d9246 0x1a6434b800094f3 0x1ab437682cc8d2f) (w 0x1ab6014842e8d33 0x9fc53fc6290c25 0xccc50182d09503 0x2a164ac865e9507))))) (q (q (q (q (w 0x84c0fe4a87859e 0x2a2e11e823b1513 0x2a2c0ca81970479 0xbac17687d29517) (w 0x2a3e4ca8336951b 0x2a4644f81ed10d1 0x2a4e42782ed10a5 0xf0a54ac2eb10d9)) (q (w 0x1aac37f4a978892 0x1bfe31486848d57 0x55a53bc2f114ed 0x2c40ab4a9981be) (w 0x2a7606e81569537 0x1f2254fc6f70f05 0xb144fa82f102c6 0xe3c4554aa1920e))) (q (q (w 0x2a96176838e9547 0x8f2553c9510cbd 0x2aae0da8aa983d2 0x200a501ca030595) (w 0xbb446b4aad85da 0x154c2ab4aaf914a 0x155e25386508aa7 0x2ac61c589d10599)) (q (w 0x2ace40680610f4d 0x2ad610a821b0471 0x8f255bc1dd0471 0xcd255cca8b0092) (w 0x58c3e24abb84fe 0x2af616289e905e2 0x178a55fc4a1090d 0x16cc3004ac18bfa)))) (q (q (q (w 0x2b162e886009587 0x1c92563c23f0c11 0x2b2638787258efe 0x281e47d88d7140d) (w 0x1eaa565c44d0b05 0x91e1238865048a 0x1a1a566c1b5059d 0x9e416e4acf8ba6)) (q (w 0x2b4e17888b695a3 0x55a56ac3cb085d 0x13ac1e14ad7804e 0x2b6626584c70792) (w 0x2b6e27883c90991 0xf0a56ec3cf0861 0xd5c3f04adf8a9a 0x272e4e5865a95c3))) (q (q (w 0x8e2571c4a50785 0x4e40ab4ae58092 0x2ba60d6827695cf 0x13c627584f10785) (w 0x132a575c21b06f5 0x11343034aed87a2 0x140e28183c295df 0xca2533ca670e71)) (q (w 0x127c1e14af1834e 0x19b415d865295e7 0x152c56f4af58cce 0x2bde26e865c95bf) (w 0x9ca57cc2770475 0x10b2139c275034e 0x79433642758096 0x8f40fa827703c6))))))) (q (q (q (q (q (q (w 0xf9c2174afb8476 0x271e22389c695fb 0x5257fc44d0851 0x1c3a3dbc7c30f6e) (w 0x1c3e1d8800114e2 0x29c613d827d14e5 0xcca0d0c1a10029 0x115c1e14a9f953e)) (q (w 0x199c2cc8af488af 0x237408b87e69603 0x213c17587b89607 0x270e4e18578960b) (w 0x15b62b683bf0add 0x19aa2b7c04b0861 0x67a583c66703ce 0x8444b0469f8d3e))) (q (q (w 0xbd417c849b0826 0x52c0a686850d0e 0x1c0c35f87830716 0x2c264ab85788d7f) (w 0x2e40aa4b0b82aa 0x2c3e14582dc961b 0x3fa588c7870d91 0xb32017c02f05fa)) (q (w 0x119413f851f14ce 0xd7c08a86be94cf 0xfb41f285a88d7f 0x2c564dc83369627) (w 0x131a58bc113161a 0xd7c1c54b1989e6 0x27364e6838a9637 0x19622f2c4210bc9)))) (q (q (q (w 0x9ac3014b1d8c4e 0x2c862d88608963f 0x12e4591c9ef0af9 0x1ce65888738964b) (w 0x2c460908521127e 0x2c9e28284ff0785 0x2ca611f85ad0c11 0xbec1c78b2b8cbe)) (q (w 0x140e27e8502965b 0x179222bc45308ad 0x17963048601043e 0x6ec00a81f50365) (w 0x177c1e14b2f838a 0x15f2598ca430c06 0x44c0aa4b3392ae 0x2e426b89dc966b))) (q (q (w 0xf3c2654b37961a 0x2cee29985209673 0x10b255bcab70479 0x2cfe2918b3d87e6) (w 0x2d0628f89b50af1 0x1cf4307874d0ecd 0x1a8c380871e9687 0x25f25a2c00107f2)) (q (w 0x1cc2395c78f0e56 0x2d1e16689d793ae 0x5544f1c9e30599 0x1cbc4a785789693) (w 0x253e59981548e5f 0x31c4eec9dd02a9 0x6fc2da85a49667 0x1e3e3c789f69697))))) (q (q (q (q (w 0x1bb238cc7190761 0x26b434346ed92b6 0x27de226842c92b7 0x1cc25a6c0bd1649) (w 0x1c2c58d47318e9a 0x1c3437a4b4f8e9e 0x2d46226842e8deb 0x214a5a9c30f0cd5)) (q (w 0xd5c19a4b55869e 0x1d343c5868696af 0x9ac1cd474b8e96 0xac01482de8f17) (w 0x2d6e279858296b3 0x2d763ed815f0ff9 0x5525afc9b50af5 0x1d0c3b64b61818e))) (q (q (w 0x2d8e1d886390e2e 0x12da5b2c1e305bd 0x2da63a48b678ef2 0x16e42d281df0cd9) (w 0x2db60df85a496d7 0x1c4c1d84b6f8b72 0x2dc61e985aa8e27 0x259e2d189670b55)) (q (w 0x2cf25b9c5b10ccd 0x48419c4b758866 0x2de6517885296ef 0x15da5bdc1210a41) (w 0xec25bec4b913de 0x254432c47178e2e 0x2e06221842c96ff 0x214a564cac90761)))) (q (q (q (w 0x14043354b83871a 0x1cf63a6873c970b 0xb3239bc93b0e6d 0x29c257493b818e) (w 0x15e44ae8334970f 0x15e25c4c34f0242 0x251c1c54b4f969e 0xd1c1cd4b8b8cbe)) (q (w 0x8fc2d68602971b 0x214c549838f0cbe 0x2e46219857c971f 0x18025c9c3cf0985) (w 0xc243354b958b62 0xa760cc829c972f 0x19320e4c1950391 0xeac242464d8b32))) (q (q (w 0x19462cc8650890b 0x1622329c5990ca5 0x66414d45898336 0x12261d584888537) (w 0x7f20fcc19703f1 0x65c0fd41fd832e 0x120e1d5848283f7 0x122a243c3ab090d)) (q (w 0x66414f448b8756 0x193e2cc864e853f 0x100214cc1990531 0x165c2f144018752) (w 0x25a61d489688bc7 0x17822dfc5950b7d 0x66451e45e18b2e 0x91e1c28246947b)))))) (q (q (q (q (q (w 0x155a55fc3ab157d 0x65c54445578b32 0x7c60c781f09513 0x18e22d7c58d0b5d) (w 0xe841fc46398b22 0x18ee2c8863a87f3 0xa1a31bc5910c6d 0x64414242878322)) (q (w 0xa0e0c88282850b 0x11ba2ecc58f0bb1 0xe8c235446f8746 0x11b61d1846c88d7) (w 0xf1a0dbc18d036d 0x64c2c343c7873e 0x24762c6891c8b0f 0xfc251dc0cf1475))) (q (q (w 0x165c56043f18796 0x2af655e88ea9583 0x2612503c849140d 0x65c59749858322) (w 0x2d161d08b44965f 0x2d3256cc9ff15b1 0x1a840004b4d89ae 0x1a8e35180008d43)) (q (w 0x234dc69b0001 0x1b440cf40018d3a 0x1b46369819e8d3b 0x67a369c6d5033d) (w 0x1c441d8419f8db2 0xec638a83b08dab 0x1ae2360c7870d81 0x1d3436146b98e9a)))) (q (q (q (w 0x1aee38686ba8d87 0x1d42362c70d0d89 0x1dfc38d46d98efe 0x1b763bf86dc8e1b) (w 0x1b52368c7810da1 0x1dc434d46d58f02 0x1b4e3b886d28d37 0x1d4a388c7710e25)) (q (w 0x1d8400047138ec2 0xec63b083b08003 0x1a8238ac7430e69 0x1d0c38b46a18e86) (w 0x1b8e38086e28e2f 0x52351c7010d45 0x69400a4195832a 0x66e0cd8014834b))) (q (q (w 0x520cbc1970029 0x68c00a41998332 0x1c063fd80148347 0x5238dc8450029) (w 0x1f6400a47359082 0x1d3642480148e87 0x523a8c83d0029 0x1c0d940158f2e)) (q (w 0x3600681b2800f 0x6ca008c0110365 0xe942c341b3905a 0x164c2c445878b16) (w 0x66e1d6819a8b13 0x2b020d9c8c70365 0x201c3804753883e 0x1c6e469871a8e03))))) (q (q (q (q (w 0x1d0a39ac8cf0e69 0x235c3a647438fca 0x1d4646587508e9b 0x10a200ac7a10029) (w 0x1be419a4761878a 0x1dfe08b8b568ee3 0x1e0600680070331 0x1ee43fe81211619)) (q (w 0x10b23c3c17102be 0xd341c5479787fa 0x1f6621086068f43 0x12da375c6a10dd5) (w 0x10b23fdc65d13c2 0x1dc4364482d87f6 0x1b2c4a2865e8ee3 0x210608a8b60907b))) (q (q (w 0x1dda422c7db0ffa 0x21263008609043e 0x1a92463cacb148d 0x26c42904ac186ba) (w 0xd5c29e81170d0e 0x14f405c8b1096af 0x5f43ed87fd0f72 0x2dca5ccc17702d6)) (q (w 0x170c3434b9b8c7e 0x9e419a86f70f06 0x2bfc424859b0c4a 0x218c1f98a47089a) (w 0xd5c24f84ab0a5a 0x157c3ed811710d6 0x2e6411f8b82973b 0x2194385844d0c0e)))) (q (q (q (w 0x14842e885d30e7e 0x45c42c8b9d16ae 0x127c3ed8b9306ae 0x21ac431852d0abe) (w 0x2c3436386869707 0x1ee41ab853d022e 0x5ac0be87db0ffa 0x2e0c46346c782ee)) (q (w 0x2e7617d838a9707 0x1b1e5cc85c30d8d 0x214c1a782fb1715 0x113442485ad0d8e) (w 0x21643dc8869148e 0x133427584ff0a06 0x21841e188631706 0x2144337886b10ae))) (q (q (w 0x1b1e33a885b0cee 0xe325c1c4170859 0x23c2424b8b92b6 0x2e8611f838c973f) (w 0x2e8e1c789470cbd 0x181c300823f0b5a 0x44003881e974b 0x6d42d44ba7801a)) (q (w 0x2eae1e28ba98b5a 0x1ee43ed81151619 0x2e0a5d6c17d02ee 0x1b1a5d7c6c7083a) (w 0x2ece59e8bb18882 0x181c39f823f139d 0x291c4e7c5210ba2 0x28bc090853d16ae)))))))) (q (q (q (q (q (q (q (w 0x5c442987fd0fb6 0x21642888b9902ca 0xe645684bb590d6 0x1aac4278607066a) (w 0x1cfc05880b710ca 0x148458885d10ba6 0x48429e835716ae 0x5ac0bb87fd0fb6)) (q (w 0x1ff402f800095a3 0x5d40af87270f32 0x14f404287db08da 0x148429181ef0a6e) (w 0x207442a8337066a 0x48408b8b5c976f 0x1c0c37b89b3176e 0x214c1a782fb0716))) (q (q (w 0x12c427a87b915a2 0x2ec42c18bb3176a 0x218c3058869175e 0x19bc43586c7077e) (w 0xb72568c67710a2 0x17925aec29701ba 0x9e44b24baf8b62 0x174411f8b8a92cb)) (q (w 0x2e2e2d886010c12 0x1f6c43285d316ad 0x218c4308563175e 0x174c4324bb390d6) (w 0xd3c29e8b571716 0xbcc17b898490cb 0xe2c0f5846705d6 0x1c0c19b83350a46)))) (q (q (q (w 0x24d409086f9141a 0x57c3c387fd0d92 0x214c1a788650fb6 0x141c42c87b91732) (w 0x2cf45d9858316b6 0x21ac4288ad11762 0x182c42f866f0cee 0x2d9a233c6c710c6)) (q (w 0x2e32363c6cb09ba 0x2c343dc486585c6 0x19d442d4ad18ffa 0x13f45cd446788ce) (w 0x2d9e4d8851e96b7 0x2e428f8a0f096d 0x146a5c6c46509ba 0x2f43fd4b3d967a))) (q (q (w 0xc4c18c8ba68ff7 0x1ce428f4b9990c2 0x1ee408a8b0d1763 0x2ece0b5817d0ffa) (w 0xd5c08b8b670d09 0x183c2e3868096cf 0x26cc52e87850a36 0x171e31487730eea)) (q (w 0x1afc08a89b30a3d 0x5f40b288530ffa 0x196426e84d90f72 0x113442485ad0b8e) (w 0x217c42c846510c6 0x1f6c296881d10aa 0x18a42a5885b0abe 0x21ac233886710d2))))) (q (q (q (q (w 0x215c43083c30aba 0x127c2528b93148e 0x171e42b88610786 0x1afe3c6870b0721) (w 0x12ac2e38b73148d 0x215c43083c3094a 0x2ed649b838a8b8f 0x1a125dbc27f1691)) (q (w 0x18a429e835f135e 0x1b1e05c86c6935f 0x5ac3fe8465175a 0x12da5d6c17d0f72) (w 0xbc43fd4bb9817a 0x1a9e353865c8ff7 0x2eee314853d06be 0x277c3fe80b9096d))) (q (q (w 0x2efe3ac85ae977b 0x14f45324bc18da2 0x25ec25c4a659636 0xb34306865c9787) (w 0x25143818b2c978b 0x231a5e3c6cb126a 0x14f45b345c78b8e 0x2d9e2268a46918f)) (q (w 0x2f2609e8139103d 0x1f6c3b9815f1779 0x11943148bbb0cba 0x173c2914bbb85f6) (w 0x1c0c37b89b3066e 0x1f6c1a681170716 0x21445238bc70f0e 0x2eec435867310c6)))) (q (q (q (w 0x11945d6885305f6 0x1b243c286828f0f 0x44c58b81550b8a 0x1f6c3fe83570172) (w 0x27325ddc17702d6 0x2eec42982fb069e 0x218c428886b0c52 0x1e1c42d86790ce2)) (q (w 0x13fc42c87b90b02 0xf0c2e384cd09d6 0x219c434885710c2 0x4340aa44ff88ce) (w 0xf0c27e85c68f0f 0x13fe27f885710c2 0x171e08a853d0a3d 0x18025a1cb430a35))) (q (q (w 0x21845d34bbb8b5a 0x2ef6564846c974f 0x2f1e2d681b50b49 0x214a5e5c1d90b5d) (w 0x15a41e14bcd8716 0x2e7442945678ace 0x1a543dc834706ea 0x1a022b4c4a709de)) (q (w 0x23c2444b9d8f0a 0x17625e7c4c90986 0x16cc2d1475d8eba 0x2b125e9c3cd17a3) (w 0x2b1632c86810b5a 0x2de60ac816316f1 0x18425eac0db0391 0xf342d14bd78b0e)))))) (q (q (q (q (q (w 0xfa41f2860097b3 0x181c1f6860297b7 0x2f7e11f838e97bb 0x196432f82ab0c71) (w 0x1ee405c87fc8c73 0x214c5f0c16f02ba 0x19645e5865c97c7 0x2f845aa82829797)) (q (w 0x2f2a163c2a5058e 0x11aa3acc6d50eb2 0x2d56308860f010a 0x15e25f2c0e915d9) (w 0x15e25f3c685133e 0x2d525f4c38b134e 0x1b7c0db4ac99592 0x16ac1f485a496ab))) (q (q (w 0x2fb61a689c297d7 0x5525f7c4330c01 0x33c40f49ab9356 0xf945e74bf181b2) (w 0xf345e743e58776 0x16cc42443cd8776 0x25145624bf38772 0xb8c1c54ac58f0a)) (q (w 0x15642aa83c297eb 0xb8c31386688ab3 0x1c2c3c2838b0d0a 0x10cc2bd874f0e8e) (w 0x1b840f84b8b9716 0x16c45c546e18da6 0x2fde184839a9717 0xd5c5fcc74b0af5)))) (q (q (q (w 0x56c3ed4bfb8a8e 0x168c01581c897fb 0xabc14e4bff8b4a 0x71c600c2e105be) (w 0x12744b44c0381c6 0x13dc27683c292d3 0x301e2db85a2980b 0xf0a5ecc5b717b1)) (q (w 0x194a604c5090a02 0xc3c33482dd056a 0x2e406387b9109e 0x12ac57a4c0b8162) (w 0x922255c5b116e6 0xe2a124c4a5083a 0x30364298af5869e 0xe32607c59f05bd))) (q (q (w 0xc0c3344c11869e 0x2e45924c138c8e 0x305e14982e0982b 0x30661dd83bf09fd) (w 0xdde1bb8379174d 0x270a607cc0f0995 0xddc34a4c1b869e 0x307e5b58bfe983b)) (q (w 0x2e2a610c4bd05b9 0xfac5f94c23869e 0x309e4d3857c984b 0x5522efc5df174d) (w 0x26942be4c29816e 0x30b61b1839a9857 0x25aa3b0c3f30ec1 0x2ff43fe4c2f879e))))) (q (q (q (q (w 0x25f25fec121022e 0x146a39dc73b0ef2 0x277c4d984b30ec2 0x25f62d88a468ec3) (w 0x12ca618c3cf0b45 0x30d62328c338e5e 0xefc5e48c0b0ff9 0x179442484190a56)) (q (w 0x2b4261bc8610c02 0xf0c0868bc90a02 0x92422184270a56 0x12cc25c845d186e) (w 0x1d3c3a286cf13be 0x133443088570af2 0x2b461e983c5184a 0x21245e4c4190859))) (q (q (w 0x216a61cc601186f 0xf1442c8c3515a2 0x162452385a31862 0x219c42e885712fa) (w 0x13b46174ad1899a 0x15e2617c86110ae 0x30d626687610e8a 0x12cc1e285890b45)) (q (w 0x10cc2bb874513be 0x2164232897d186a 0x219c42e8857185e 0x19c442d4c2f899a) (w 0xf1a568cad1185e 0x1a8c5a2871d075e 0x147c011804100fa 0x10625b84b30a36)))) (q (q (q (w 0x19aa03ec1cd12c1 0x1b4437243af8c92 0x25f4618425584aa 0xfcc21846d18b12) (w 0x258625083c28dcb 0xf0a368c8570da1 0x1cec28d4c2f8c8a 0x1ee426b8c328e77)) (q (w 0x168c60f83c5061e 0x11942c4897d0cda 0x217442b86d110b2 0x2ee2619cad110ce) (w 0xc3c60f4bb989ae 0x308c4284c358cda 0x307c184867910a6 0x21ac523897d0cda))) (q (q (w 0x217442b85890ce2 0x2b46619885b15a2 0x211259eca0d1679 0xf1a422c16f02c6) (w 0x8e25b84b30046 0x1d22020c4650081 0x1ee2562c747158a 0x133427384c917e2)) (q (w 0x197c2fa838e97e3 0x15a407381828beb 0x2e4c59c824909f2 0x11740e4886110ae) (w 0xfcc200851b0006 0x1964314886b0862 0x1d2438589b3128a 0x21742bb874f0e8a))))))) (q (q (q (q (q (q (w 0x7842d6886710d2 0x17e4219885b0b56 0x259c22183c308a2 0x284c1f68ad1079e) (w 0x215c43085891862 0x1ee40018bd48ad3 0x13342738bf10992 0x18a4338886a97ab)) (q (w 0x15dc3a489450cb2 0x2f542b48a130866 0x30c42d585ad03c2 0x2b44434885d079e) (w 0x15a642b858910ce 0x10b423283f30e75 0x258c28d473b90b6 0x277c4d984b317e3))) (q (q (w 0x1cec21985770e8a 0x15e239dc85b08ca 0x19c44358629158a 0x219c42c873b148e) (w 0x11a41638b7c983f 0x18443ed83c50dce 0xd442d1869d0c1e 0x7642eb85c106ae)) (q (w 0x1a04342865d0b5a 0x214443586290cb2 0x207442f86790ce2 0x1d2452e8785128a) (w 0x10cc2bb87450e8e 0x2164525873b183e 0x2b44434885d0ad2 0x219c43188570b12)))) (q (q (q (w 0xb1e4a8857883b3 0x93612682510d49 0x26122b4c60d0599 0x10cc50942a38546) (w 0x1c5c3b686368d03 0x1cee20b8ae28c6f 0x18024a8cba90cbd 0x16c44df8ad18832)) (q (w 0x41416e4ba98886 0x19a431f861b0a1a 0x217461188530612 0x2ea46024c1f8b62) (w 0x16a2619c86110ae 0x19a41e282e3159a 0x143405e863f0972 0x277c42288590f72))) (q (q (w 0x214c42786cf0dea 0x308c60f874f0e8a 0x16c442c885d0af2 0x19d442d867710a2) (w 0x307e5e48600908b 0x21ac6198c251089 0x2a5a422ca4703b2 0x16ec4244a978886)) (q (w 0xf0a619c3c30892 0x12042634b819702 0x19040f185de9877 0x19b430086091092) (w 0x30ca2efc5b116e6 0x21142ef84431736 0x291c0ec886110ae 0x21a426685de908b))))) (q (q (q (q (w 0x11245cd83c28bbf 0x211426685df0886 0x21a40ec886110ae 0x250c3a745df948e) (w 0x250e0f18608908b 0x177e0ec866f0bbd 0x213c1788951059d 0x2c449f87fd01ce)) (q (w 0x214442d83cf1672 0x1bd44a286770cea 0x1d243dc84730d9e 0x15dc27c83c30e9e) (w 0x284c21984430892 0x76442e886110ae 0x254626685df148e 0x30f61dc83bf0a15))) (q (q (w 0x1ff25e1c0b11785 0x31c3ed8c3f82b2 0x12e416f884f0efe 0x251432f82e31786) (w 0x1d143a486ab13be 0x189413c85790e9e 0x10bc1e2859b0b3e 0x214443588490b5a)) (q (w 0x310633a885b0cee 0x5bc3fe8b8910a5 0x9e43bf87db02b2 0x16b432f82e305ba) (w 0xb8c1838c0c9713 0x168c31082dd181b 0x216c33b88511712 0x58c5494b898cea)))) (q (q (q (w 0x1f6c2e18bfa9887 0x58c5e64c458a42 0x25dc3fe8c4316f2 0x21ac0828b89109e) (w 0x19d442d867710a2 0x1d3c35586cf0e16 0x10cc2bb8749128a 0x26341424b89899a)) (q (w 0x173c2e186e90672 0x31402e85210002 0x275416e42858242 0x55c0848b79021a) (w 0x215416282850ffa 0x1d3c355886b103a 0x1d1c3c287451366 0x263605884cd0aee))) (q (q (w 0x58c34385d1171d 0x213c4bb87fd16f2 0x2df4259807f131a 0x21ac3058b89078a) (w 0x19d442d867710a2 0x1c2c228879910c6 0x1d144ef874f0d9e 0x1d244a287470f0a)) (q (w 0x310426684330aee 0x142c28984a7093a 0x291c0ec885d184a 0x254461e8859099a) (w 0xcca4a8c5df0caa 0x26361a786870b8a 0x2e4c5098473152d 0x2de6430885713ab)))))) (q (q (q (q (q (w 0x2e26312859b183d 0x2f44bb8c3f0f71 0xa5c3bf884f0fb6 0x216c33b885104f2) (w 0x12e440f8b890cea 0x1e5c21783c507a6 0x26345f187da8f2f 0x189425c82790efe)) (q (w 0x2124217859b078a 0x277c3c286270f2e 0x1d1c56286cf0d56 0x218c2bc874f0e8a) (w 0x216c33b885110d6 0x195452588590cea 0x12cc59e872c8eff 0x1dfc22e842f078a))) (q (q (w 0x292c42c867510b6 0x2b44424477f8caa 0xa1403f8b408f2f 0x2b164bb8121127e) (w 0x148408b815d0fb5 0x2b143fe843107e6 0x19dc428867510b6 0x1d144d987470f0a)) (q (w 0x15dc3a786cf0d56 0x1dfc22887990866 0x216432a8a4b10c6 0x215440e860b10d6) (w 0x1ee406982dc95a3 0x9e417182fb1526 0x214c1a7898d0716 0x2b143fe8ad1131b)))) (q (q (q (w 0x1b3c4d9867510b6 0x182c42c84510f32 0x19dc4288855103a 0x1aac3a287470f0a) (w 0x10cc2bb874f0e16 0x218c32a8a4b0efe 0x4346224ad190d6 0x12e4058815702ba)) (q (w 0x1ff44c68ad1078a 0x182c40e8855158a 0x1c2c228879910b2 0x277c3a786ab0d9e) (w 0x21ac43187451366 0x10cc2bb87470f0a 0x214432a8a4b0efe 0x1dfe33a885b0cee))) (q (q (w 0x1dfa4c6c44917e5 0x76442e895116f2 0x10ba2efc5df148e 0x19bc2ef477f88a2) (w 0x105c57941d983b2 0x2546221882c8bbf 0x1d144ef89b30081 0x1ba414140418af2)) (q (w 0x2b4613c8614958b 0x15f23b6c7170ed9 0x16c46184af389aa 0x19642198952967b) (w 0x18a461885ad1426 0x21ac2c486d110d2 0x254e433885710ba 0x30c42d585b517a9))))) (q (q (q (q (w 0x254c3688869079e 0x21742c48a4710b2 0x20b442446d190ae 0x2de659289538866) (w 0x302c3dc85011869 0x168c1e28b790172 0x2e2642b858912fa 0x15f44b9c3c512e5)) (q (w 0x26945e6c4b9171f 0x2f563b9877b13be 0x19642d683db16f1 0x215442f8bd50eb2) (w 0x303416f4b798bda 0x15f4219842f0b3e 0x1df43bd870b134a 0x19e442885ad0cb2))) (q (q (w 0x764435853310b6 0x2f8a5eac86910ba 0x18442e08683069e 0x197417182dd04f2) (w 0x1d2452e8785128a 0x2c431487450e8e 0x254e4a9857c97c7 0x213c3dc8bd517c6)) (q (w 0x2de405880c70172 0x14fc5c488690c52 0x21442a387db0a86 0x216c52388630cf2) (w 0x21ac42e81d90a66 0x30d2431c8670da2 0x135c3dc8b7992fa 0x12c443184cd1496)))) (q (q (q (w 0x217442b85890da2 0x218e1e984308da3 0x15f432c83df0eb1 0x2ac25c4c7450ee6) (w 0x2c145eac34f04fe 0x2c40738853109e 0x4ac0ab815d02b2 0x12e2582c67910a2)) (q (w 0x302e1e28be39536 0x302c3bc874912a5 0x215c2c485b10b46 0x2c1442c812b148e) (w 0x151c3ed86d10ffa 0x764299886710b6 0x2f8a4a9c85d10d6 0x217c32c875907b6))) (q (q (w 0x302c217475990aa 0x1dec4d2857d0866 0x18a45c489df0eb2 0x215442f895310d2) (w 0x21640958a470bda 0x1f6c36887fd160a 0x150c433885b0a8e 0x21ac0ec85330a7e)) (q (w 0x5643dc412b90ba 0x2c1442c812b09ae 0x216c36887fd10ce 0x21ac2a387db0a66) (w 0x2dc2095c85d03b2 0xf4c2d446d1838e 0x4aa4a9c1c70eb3 0x21ac299885b0cea))))))))) (q (q (q (q (q (q (q (q (w 0x1222095c1d910ba 0x23c5c94b05893a 0x15f25f1c3cf0992 0x129c5c946818d02) (w 0x17e41e186950942 0x7841bb8a130886 0x16242d585a317a6 0x14b44308857148e)) (q (w 0x216c29a87db0256 0x21641e7885d03b2 0x24c0458b3897a7 0x303616b866a9817) (w 0x307e2d183ef12cd 0x8a5bfcb7f0af9 0x1d9a61ac8310e1a 0x304c0e44c3f8e62))) (q (q (w 0x18040ee821f174e 0x1d242be84330c12 0xf141e984b30ef2 0x31062d885a30b4a) (w 0x2cfa395c72b0e89 0x16d41bb4b3f97fa 0x3ea1bbc6010d2a 0x29c3dc80bb005a)) (q (w 0x54409186a30132 0x12c02385230066 0xf0c21683f30802 0x1c641bb85db0d1e) (w 0x189c59f87990872 0x277c35d8a0d1712 0xf2c25987330e5a 0x1cac2be842f078a)))) (q (q (q (w 0x217c430867310a2 0x1f6c296881d10aa 0x310443485ed0a6a 0x764298852f148e) (w 0x216c23288570b12 0x21740958bd310ce 0x6fc2fc8c1c805b 0x2f8454985ab0b46)) (q (w 0xf6c32f86590c4e 0x12dc2598c35078a 0x1d143a489df128a 0x215442f84330afa) (w 0x291c0168c4110d2 0x14bc298812b0a5a 0x21740ec85350fb6 0x216c4338bd308ca))) (q (q (w 0x19b2016c8570b12 0x2de2019c5b9063a 0x135c3dc88570b12 0x12c401684cd1496) (w 0x4ac338885d17a6 0x2ee1e58c06805b 0xb207dc41f0785 0x19a2016c12b0cde)) (q (w 0x12da091c5b9061a 0x1194259412b88ca 0xdde31489cc83b3 0x10bc1f383cf0a21) (w 0x21840168c19138e 0x25f4300472b90ae 0x10643958a470f33 0x10b421783e709fe))))) (q (q (q (q (w 0x21840168c19138e 0x271c2c1817110ae 0x215c430802d1832 0x146c50784ba8e57) (w 0x119433b8866903b 0x2e45888851103a 0xfcc1e283c910b2 0x30644e3842d085e)) (q (w 0xb427f885710c2 0x57c0b887fd0f72 0x14b42b1855110b6 0x15c2395c02d0e56) (w 0x271c50947b99706 0x218401688519832 0x181c523485d90ae 0xe34343823f0ba2))) (q (q (w 0x214c3818783145e 0x21642328bb30ec2 0x30644e384cd10ba 0x14f442b8861005a) (w 0x1cac3ed886b10b6 0x1f6e4db83368ec3 0x271c3b087b90b05 0xb442b88611832)) (q (w 0xfbc42447618e56 0x218460c89c709fe 0x271c523882d10ae 0x215c430802d1832) (w 0x2fcc52347b98ec2 0x1ee42c1854d09fe 0xb460c89c70ec2 0x160a3b0c85710c2)))) (q (q (q (w 0x30644e3857115fa 0xee4395885710c2 0xb43b0886708ce 0x1cae3b088670cea) (w 0x271c28185db0f31 0x1cac42b88611832 0x21844284761805a 0x194434a479990ae)) (q (w 0x5ec13781ad0436 0x1e6442c8511175a 0x176c303860103ca 0x30644e384ff1382) (w 0xb4395885710c2 0x2bf4433876110d2 0xb460c89c7148e 0x13fe42d885710c2))) (q (q (w 0x160c3b0cad51381 0x218460c89c709fe 0x13fe016872b10ae 0x271c27f8ad508cd) (w 0xb442b88611832 0x19aa016c72b0ce2 0x45c53344678c8e 0x1bd416744ff817a)) (q (w 0xf0c21086008e57 0x1ee613f8a048f33 0x2b2a416c5b10b45 0x198430048518a9e) (w 0x216e5d88b6090af 0x19a442ec4a70ca5 0x21862a38be690bf 0x652434c1170a3d)))))) (q (q (q (q (q (w 0x1322435c027011e 0x14cc60d497d87a2 0xaa403d89bc940b 0x74c10580f9092a) (w 0xe340a6814b0a3e 0x1c2c36289b30716 0x1ee1a6874f0e8a 0x82c20784950db5)) (q (w 0x3e60a6814b03a6 0x2d3a154c1271045 0x1c9c23744958a8e 0xd7c2a389c28db7) (w 0x26f617d88848e4f 0x26a629989a91821 0x1002517c35f110d 0x1a1a222c431088a))) (q (q (w 0x7a411c4a4b86ae 0xaa2549c33714cf 0x256c60842a98252 0xe4617d839092b7) (w 0x2bf627382fb17d1 0x2cfe08c811d0d45 0x2d3e17a83590715 0xd641c582ab0d09)) (q (w 0xd3c5478c108557 0x46c08f86a096f3 0x15ec4da851c9713 0x158c2af83c28a3b) (w 0x2fb22b1c5830abf 0xbcc1c54bad8a6a 0x344114bb38692 0x1f725e9c87d0022)))) (q (q (q (w 0x18a43074a2f945e 0x21f4439896a97c3 0x10ba5f3c3e70776 0x8d25fec3e707d6) (w 0x10642154c0784ca 0x306629a8b408857 0x8ea60dc00717a5 0x99c11c4c1d8b3a)) (q (w 0x11945a28522986b 0x8e402684009883 0x16242d185ff0862 0x17ac42788730cde) (w 0x179c44085170886 0x1962621c42f10fe 0x16c44428c458c52 0x220c2c485a30b5a))) (q (q (w 0x21fc2f3888110e6 0x21b43728b7a988f 0xce2372cc470cee 0x312e5bd8c498b9e) (w 0x310c44385330dc9 0x1d144d98749128a 0x113443c84330afa 0x21fc21785e71102)) (q (w 0xd1c1c846e5899a 0x1d3c0a888850e16 0x1eec0c58c0510de 0x3c411f82650afa) (w 0x11c0ab8239020a 0xc005804b009a 0x1b943ff84310802 0x92421984cd0a2e))))) (q (q (q (q (w 0x21e422885eb109e 0x110c1e184a9089a 0x10bc43f85e71102 0xe46439887d17ce) (w 0x4e4372c0cb02ad 0x168c33a85889887 0x19c44434c4d8b62 0x1d244a28675188e)) (q (w 0x113443c84cd0afa 0x22041c888770866 0xe46217887f0bce 0x9942a38bed10dd) (w 0x1f744368887047e 0x4cc0a186710472 0xf0c24e852b0092 0x1334226844310f2))) (q (q (w 0x21f4216824917ce 0x179c43f4bed90e6 0x2fb65f68c479102 0x21b2627c49d0909) (w 0x1a5433b88871352 0xe340ec83471106 0x1d3c3a2870b13be 0x9942fe886f0afa)) (q (w 0x10cc1e28239047e 0x1eec28088849353 0x1ffc03f8c15050a 0x26cc3c281570966) (w 0x1d1c05886ab13be 0x15dc5be874f0e8a 0x221c33d85330c16 0xf14266882110e2)))) (q (q (q (w 0x21b443f88770722 0x220c59181d880ff 0x12403f82858cde 0xf3c43a89a903ee) (w 0x21dc1c883c5099a 0x113443c82490866 0xf0c25384510f36 0x21cc43e8be70886)) (q (w 0x2df65f6842d188e 0x1f740ec834d13e5 0x19bc0a8886d1106 0x1804424868f0ce6) (w 0x8fc132859f10de 0xf3c43a8239047a 0x129425485e71102 0x11c43b83c310fe))) (q (q (w 0xffc1fe804b009a 0x21f44398b7d084e 0xe441e28be7099a 0x2df62f5887e93e7) (w 0x15da4f9c9f3109e 0x119450845778a66 0x17143414a1183b2 0x179c4fb888097db)) (q (w 0x167c5454c5190fe 0x31441fd8c539092 0xe4422686710cf2 0x22042f5884f13e6) (w 0x314a628c87f0bce 0x22042f5884f0ce2 0x109c4f9887f0bce 0x314e33c83fb0722))))))) (q (q (q (q (q (q (w 0x22045f3887d1701 0x21cc43f8c530bce 0x22143c286fe9703 0x1eec2bc8c090e8e) (w 0x1f7459b854706ae 0x43409c812f0ffe 0x2e041df849d0a56 0x19e4441888710da)) (q (w 0x21cc62986750ce2 0x21d41e284cd10fa 0xe441e98823079e 0x2e06628887913e6) (w 0x9242a98baf0a15 0x21cc6288b81094a 0x179c4408be710fa 0x2e061c8887f079e))) (q (q (w 0x12941248b830785 0x2f9c43e887318a3 0x189c148862498a7 0x12cc32c888308ba) (w 0x1c1c4ef894503b2 0x19cc43642918e06 0xe341af834d110e 0x8fc12d8bd30522)) (q (w 0x181c2d685b50b36 0x1f745e483c50c02 0x14440be817110de 0x2f9c26683bf187a) (w 0x179c44085eb109e 0xf4c41183cf10ea 0x21dc4f9839110fe 0x10b2148c8851702)))) (q (q (q (w 0x166e5c089f30802 0x168431242918522 0x1fc54480910476 0x76444186771352) (w 0x221c2bb874513be 0x17ac42783c5099a 0xf4c41183cf10ea 0x314c5c0887713e6)) (q (w 0x113443c83910866 0x127425384510f36 0x179c44084430786 0x21cc43e8be710fe) (w 0x10cc2268879050a 0x179c44083c5099a 0xe4443f83cf10ea 0x166a03fcb8110ee))) (q (q (w 0x1fc1488b950bb6 0x30dc43f85e71102 0x1fc14885b1172a 0x1fe43f85e71102) (w 0x1692142c2670475 0x12745cf42918376 0x105620a84008723 0x15de2bc89b50a35)) (q (w 0x166e2918a0f0965 0x144a427c04b02ad 0x18e2287c50f0776 0x21f460d45138eda) (w 0x1db60dd82348c73 0xf0a4d4c11714ad 0x6d411e49b58796 0x6d411f823693e7))))) (q (q (q (q (w 0x283e15a829a846f 0xb8c3078a69059d 0x295e333866d0c4e 0x2e06261886b0991) (w 0x16ac2d681b5150d 0x37c5734b9f8b46 0x2f4e547838c95cf 0x13224e9c9d3071d)) (q (w 0x2340cc4be7960a 0x105620a842e9837 0x25a42644c378862 0x2bb42188969885e) (w 0x70454543d187a2 0x30f60e182de95db 0x8e2629c41d0a55 0x65411e4c5584ca))) (q (q (w 0xea42184c57832e 0x3941e84c59874e 0x3176132818a98b7 0x8e462fc04d15b9) (w 0x274e17589d298c3 0x168c2d581e10391 0x318e1a6838c8393 0x16a2501ca030669)) (q (w 0xf3c2d54c6587de 0x31a62ad87e698cf 0x132a0e4c3cf0391 0x9fc3094be797ce) (w 0x31b6520891898d7 0xb2a637c41d08b5 0x16546184c7184fe 0x25a459c4c738b26)))) (q (q (q (w 0x29ca4b4c3cf15ba 0x16a263ac3a50b16 0xfa42644c77879e 0x1abc02943e987de) (w 0x145426340538d36 0x26464c88a148d5f 0x268250ac2451821 0x3c263cc0e301ba)) (q (w 0x116a63dc0030016 0x38c60d4c7d9626 0x169263fc2df05b6 0x139c3534c818b62) (w 0xd4419946a78c52 0xf2c6324c8384f6 0x1b54390843c98cb 0x321606384b6887b))) (q (q (w 0x15e25a3cb471771 0x78c3344bb98a8e 0x34003871a990f 0x95c0034c89922a) (w 0x1c4134c8b84ba 0x8d2646c897001a 0x340038197032a 0x11945a04c8f8366)) (q (w 0x32360088c8c9923 0x324e1a286770535 0x1c02647c011191d 0x444088007001a) (w 0x444154c959022 0x7cc0fb8007192f 0x3464b4c99915e 0x1dda64bc8af000e)))))) (q (q (q (q (q (w 0x326e3018609083e 0x32c64ec13702ad 0x231e31488c6993f 0xc82650c2c70cb9) (w 0xb4e0ef82af05a6 0x1212354c6a90ef5 0x77c11d4ca3893e 0x14d43fb4ca583c6)) (q (w 0x127428a4ca78a66 0x1afe35f86fe9953 0x32ae44985350fbd 0x2d02656c1c105c1) (w 0x19946184caf8a66 0x11d41e14cb197c6 0x32ce2cf866688eb 0x55a65ac1510315))) (q (q (w 0x12243574cb79836 0x23f2357c3b9077e 0x329e65387e90a8e 0x2f9a2b5c4a50ad5) (w 0x2346494be78cee 0x1cbc0954cb9868a 0x32ee1a1823c8e5f 0x294265ec1c50479)) (q (w 0x71411d4a51994e 0x19dc2c485a4994f 0x115422c83c2997f 0x1166013823a88ab) (w 0x3306130825b1929 0x2fca661c1e30c05 0x2fce1dd83b308ae 0x8e2662c5b10c05)))) (q (q (q (w 0x21142bc4cc7842a 0x133417183131006 0x14b432386670cd2 0x19b43488cc2908b) (w 0x250a583c5bd160e 0x201c40882490b7a 0x19a434886009987 0x201c58382491986)) (q (w 0x2a5a348c5bd1022 0x115c2c14b078c8a 0x33262f587fc9987 0x1624665c1df0b49) (w 0x18f42de88070cda 0x333e186866c999b 0x2dca666cccd16e5 0x33366668c950c8e))) (q (q (w 0x2034304823f1089 0x204412485db0a06 0x20441248601100e 0x1a4464a4845900e) (w 0x1a462d88ccd108a 0x18043048689190d 0x321e2f58812908b 0x334666087fd8ffa)) (q (w 0x204c3348ca51991 0x180c2ed83c30c8a 0xfac408880719a2 0x16c46668c95108a) (w 0x1a5415b8668908b 0x9fc5a34cc98c8e 0x1ffc1718465017a 0x304c33488171016))))) (q (q (q (q (w 0x191c400866f0ce2 0x140c40487b5101a 0x33242ed8c051812 0x33342d88691108a) (w 0x1a4640888070ce6 0x19940f383ef0b7d 0x21162dc85a48ccb 0x1ed43fdc4dd0ff5)) (q (w 0x3336227842c968f 0xdfe1bf81ad0701 0x1a521c0c3091859 0xb6a668c56706f2) (w 0x119440e4cd38612 0x335e12b823899ab 0x336644f84dd0f79 0x336e44284dd0f75))) (q (q (w 0x19b266ec3ed0b7d 0x13743e44cdf8612 0x135c4834ce189aa 0x1f12670cce10fa6) (w 0x652671c8df09ce 0x23aa672c139027a 0xb6a671cce119c6 0x27ec4d04ce7856a)) (q (w 0x1d8e3b1868293f7 0x33a648084d70f99 0x33ae3e884d71209 0xb7c16d808d0539) (w 0x33be212805899db 0x33c6676833b05b5 0x11940958c3f0c29 0x7940f0823a987f)))) (q (q (q (w 0x4ec09b89fa99e7 0x326a4fdc0e7130e 0x14343334cf58b7a 0xef42cc83c10b2a) (w 0x33e662c819499ef 0x9c238fc6e30e3d 0x26ea67dc45708aa 0xefc28649bb869a)) (q (w 0xeb42c443b98772 0x1d4e10f87528b13 0xe42435c3ab10d5 0x39c63c4391897a) (w 0x1cee1d4873a98f3 0x1e022efc3ab0bbd 0x3a465647818022 0xf961f583e4995b))) (q (q (w 0x2ef20c9c19318e9 0x146014bbd8746 0x18de2c886369807 0x334260ac4d71829) (w 0x69c67a4c75835e 0x2cc60d78b3099a3 0x3be077800501e5 0xf32079c1b30f01)) (q (w 0x19e45f344f789ee 0x1ee08b807a8f03 0x1922f1c2190bc5 0x3232032c69b0d62) (w 0xd7c53146b1912e 0x764314897097cf 0x14d408b8c9092e3 0x33d6193839a991b)))))))) (q (q (q (q (q (q (q (w 0x33f6026821903f9 0x323a67fc2ff0735 0x323a680c30505fe 0x20aa681c23b0372) (w 0x8e2682c00f0026 0x3745874d0783fa 0x342e0da823a9a13 0x22aa686cce502ad)) (q (w 0xbfc5d34d0f964a 0x165c3014d11860a 0x11743124d138b2a 0xa5c1704d158c4e) (w 0x7d40d14d1781ba 0x34141468297192e 0x340d981949a0b 0xf141f9859a9a33))) (q (q (w 0x2fac2df4d1b885a 0x34240084d1d8b4a 0xd5c31488609a13 0x31fc0e081949a3f) (w 0x28465288a109a43 0x348e06e80e318ad 0xb72692c2bf0cd1 0x315a693c669056a)) (q (w 0x322c694c00d0022 0x322e12b825d0366 0x1c00680110e99 0x108c02d49199232) (w 0x108e1ff804f0a56 0x244d08c7913fd 0x23bc09588de98f3 0x162468e4d2b920a)))) (q (q (q (w 0x23a431488ec9a5b 0x34c6529850c9a5f 0x1694699c5ff0859 0x180421288489a6b) (w 0x34de29988b8884b 0x197a69cc1f31325 0x128426342c7858e 0x34f604580ea9a77)) (q (w 0x1a1269fc2d70475 0x60a2e3c5c71362 0x10ba4d8c451089a 0x323a6a0c23b0b3e) (w 0xe026a1c36306c2 0x7ec1a2438184d2 0xb720fdc00b0116 0x440cd4d4581b6))) (q (q (w 0x351e2c98007001a 0x3ca6a4c1c31a39 0x440ca4d4b8512 0x353e0d9800d1a9b) (w 0x194a616c2571859 0x18a449346538942 0x14f447d4d519256 0x12841614d538fea)) (q (w 0x18a44424d558946 0xc6412e839a9aaf 0x356e66d88749ab3 0x446088810f0d45) (w 0x9c0de8d4b05b9 0x357625f80ec837b 0x132c4ff83e715c5 0x13740954ae3898e))))) (q (q (q (q (w 0x35860fb8a229abf 0x358e279850701d9 0xa4c1a2808b05b9 0x359e06d87b49acb) (w 0xb726b4c1b90475 0x70c16d4d6b81c2 0xb7c0df8d4a9adb 0x267c37f4d6f85ba)) (q (w 0x1134304499f8af2 0x217e42f8cde9ae3 0x9743b64d738b7a 0x19a442e866c9aeb) (w 0x2a1a6bbc3190b72 0x2a1e17884dd017a 0x8ec545804d1a69 0x162469ac1c31446))) (q (q (w 0x35ee13f82cc9af3 0x351a3b1c7630c21 0x1eda6bec303061a 0x1d423dbc0dd01c6) (w 0x2434008800d000e 0x4400381969aff 0x360e2f587509b03 0xa2c16d481f903e)) (q (w 0x361e08987e89b0b 0x35fa6c4c5b10cd1 0x16c45ff4d8b8bd6 0x363e6c58ba69b1b) (w 0x1e2c5008d890c8e 0x2e9a3c5c39b04d2 0x65c6bf85eb180e 0x440068007032a)))) (q (q (q (w 0xdcc0d9865518da 0x2c7a5d3c78b06de 0x1e2c2de86690d26 0x18f43344693974e) (w 0x1e2e34786028c7b 0x361a5d3c5eb1131 0x17ac5cc4d878242 0x6cc0ca8197180e)) (q (w 0x3400880071afe 0xc6418985970bba 0xe643014b998d26 0x3632603c6930b62) (w 0x7a411a4d91844a 0x2e646034d93836a 0x31c05b87c49733 0x9a415d8d8e980f))) (q (q (w 0x2c7c301869504ca 0x36562c48bfe9b1f 0xb46ca82ff1b15 0x365e2f588f49b2b) (w 0x340088007106d 0x78c1328d949b33 0x16246658d949b37 0x36560908c289997)) (q (w 0x30c41e281d910e9 0x1bd463888770b46 0x15f43a289df0e9e 0x2f4618888e9b3b) (w 0x15f43a786f5059e 0xb8c6ce87bd10da 0x2f461888e89b3b 0x220c6cfc7d1059e)))))) (q (q (q (q (q (w 0x15f43a786f51b3a 0x338a6cec2e30b12 0x16246ce8da19862 0xc6834d9d836a) (w 0xf140ec88de9a0f 0x1cc46d085a31862 0x23bc43c8c710de6 0xc446ce8893120a)) (q (w 0x329411d8c8f036a 0xb8c2c48ccb1a02 0x4843eb4ccb8b2e 0x4543ef4d01822e) (w 0x1eec05c88749b3b 0x11346654da1980e 0x17746cd86090866 0x19c43398b991b1e))) (q (q (w 0xe4c3c54ccb8cde 0x362e1348d8a9b1f 0x34426ccc8ff1b31 0x99458f82ff1b16) (w 0x332c346860304d2 0x180c1328bff1b1e 0x363c665868d163e 0xe6a58fc66f0b12)) (q (w 0x32223c5cb1f0f16 0x1844094c898022 0x332a688c7a91997 0x9b42f587a902d6) (w 0x293c3c58265005a 0x2392665c78b04ca 0x139c5a084651862 0x14d408b81630f9a)))) (q (q (q (w 0x17ac49089230fde 0xb433785891732 0x5743c582651996 0x994339802d174e) (w 0xb43388d970f16 0x3442665c78b04ca 0x332c1368d8b8bd6 0x332e3c58265005a)) (q (w 0xb3a6c7c4510c11 0x44c6144d97818e 0x368e06881569b37 0xe2a571c0b115c5) (w 0xc0c0754da585d6 0x369e0058003062a 0x24046d4c5e71205 0xcdc11682ce9b57))) (q (q (w 0x1b2436586f90de2 0x31ae2328c6a9b5b 0x36be2cc85950ccd 0x171e1af853d0b8d) (w 0x1482578c1ad15e1 0x36845db47db8fb6 0x179c4734db190ea 0x17746dac8e51b67)) (q (w 0x36e611c802c9b6f 0x20226ddcab70059 0x1c5a6dec7a300c2 0xd645604dbf8a7e) (w 0x150c29f87189583 0x36fe2a18dbe9b83 0x2dc26e1c60b19d9 0x33cc68e4b71838a))))) (q (q (q (q (w 0xb9c3524dc58b4a 0x4b44d04dc785de 0x372e0f483389b93 0x6da6e6ca271515) (w 0x8434e86dd8dba 0x373e299857a8043 0x2a2a5ffc1dd17fd 0x93c21f4dd1838a)) (q (w 0x1c4435287231ba7 0x8342ea84e30e32 0x15ec2bc86350c66 0x1c143c28a630d0e) (w 0x18ce1c58709134a 0x2b226eac3ff10d5 0x138c299854314ba 0xddc531870309be))) (q (q (w 0xffc21644df8716 0x268609b89a09593 0x19aa6ebc11d0d2d 0x6ec4224dd98a0e) (w 0x1b4e369875c908b 0x1d7666282191935 0x1b5a6edc8e71436 0x16926eec26104b6)) (q (w 0x377e50d8ddb0466 0x27da6f0c6f518e1 0x18bc2354de387f6 0x2cfc30886150e52) (w 0x2fc06185cd0242 0x29746bd8333066a 0xe2c38189c90dee 0x2b2a235c27f069e)))) (q (q (q (w 0x11b26f2c4cd0a5a 0x148429187290a6e 0x30c01d85cf0d46 0x26cc49f8337017e) (w 0x11b609089350dee 0x326c336863f1661 0x27a411f8a1b1b12 0x1c0c1c5838d05c6)) (q (w 0x22ec2f388e708da 0x19f443a88bd105e 0x239430588a7069e 0x14de404867511ba) (w 0x20bc45d846b11c9 0x229c404887511d2 0x19b44a88c0888d7 0x19ec2f388e71436))) (q (q (w 0x19f445e88e311ca 0xbac3e289e905c6 0x229c447853708d6 0x57c581446b90ea) (w 0x2c408681568a6f 0x1bdc6bd83350d47 0x2c0a598c27f1392 0x2dd42bd4de782b2)) (q (w 0x1bf439e89a51676 0x23742998de7066a 0x37ae0158c369bd3 0x37b611f8ddb0471) (w 0xcda6f7c1b505a1 0x2e2c67185c51bce 0x237c29985790d0e 0x179c47388dd069e))))))) (q (q (q (q (q (q (w 0x1c143c287030dee 0x34526f3c709134a 0x8f429186830b42 0x10bc0f485cf0b8a) (w 0x379c29b844d066e 0x1c1437b89b30f0a 0x239c46e834f0e06 0x37b44f44d158bce)) (q (w 0x179c68a838b071a 0x2394453834f0cfa 0x1a1c2e485209a2b 0x223c33a8d148b93) (w 0x2cc43814d1588d6 0x379e1a78b318716 0xd3c6f44ded91d2 0x96c67284229be3))) (q (q (w 0x2afc1e98cf902b2 0x20b42d28c430472 0x239c50d8c351b12 0x23942c485e71bbe) (w 0x59446f867d1be2 0x27a417587c5117a 0x9fc4538ded05c6 0x11ac68a887511d2)) (q (w 0x5bc6d04423911e 0x34565ad845699f3 0x8ea67cccf9127d 0x35043044ded8376) (w 0x14cc2bd84331be7 0x23942f388e704ca 0x1a1c6f2865e9beb 0x16b42d885d111d6)))) (q (q (q (w 0x237c22686090c0e 0x1d143b987831bea 0x99441788bb08da 0x379647285e711ce) (w 0x24d446f87451be9 0xd5c3f38cf902ee 0x16c417888ea99f3 0x11340be86090f8a)) (q (w 0x37943a28df511be 0x239c1328cf908da 0x21d441788bb0bce 0x1aac549446d91ca) (w 0x37962268b2099f3 0x182c33a846d11b9 0x2024211846d911e 0x103403a809a9beb))) (q (q (w 0x5541ee862f0c62 0x15e434286870296 0x1e3436186cd0af6 0xcd467c86fd0e9e) (w 0x5bc3f381130a8e 0x26e47088bb01ee 0x36d2317c5e711c9 0x6d4541463184ca)) (q (w 0x368411c823b03d2 0x9fc40488df0136 0x173454f409b90ea 0x174469787630d06) (w 0x11346f2860711d6 0x23942f388e70136 0x23a413f867d0c62 0xba04dc88f10ea))))) (q (q (q (q (w 0x376c34e88eb19c6 0x46435c82390d2e 0x1e8c379803900be 0x5dc0b98d7b1b62) (w 0x239c1328a0105c6 0x1f146d088e50bce 0xd541a887e702de 0x22ec04d834706ae)) (q (w 0x202433e882f11c2 0xbe447887511d2 0x108a04dc4231bea 0x10ec6e743518c62) (w 0x180c50d83248ec7 0x1b5c10a82191402 0xe0c5004a8391ce 0x8ec54181a703be))) (q (q (w 0x18bc473815d0472 0x134218438382c6 0x326c54fc1fd0b3e 0x8ec0dd8a83035a) (w 0x18bc0b188e70472 0xd4404d84230cfa 0xd460da89888137 0x229a211c0c30d2d)) (q (w 0x23aa541c6751be2 0x2a0c3e28afd1716 0x239c453834f0a66 0x2a0e33a88dd0c5e) (w 0x1c0c37b85370669 0x5943e282eb0716 0x9e443a8a8311be 0x223c33a88a7069e)))) (q (q (q (w 0x55a29bc46b0136 0x14dc14f808d0122 0x1c3a235c46b0136 0x126c03a801b07ba) (w 0x15ec342840f006a 0x5340a581550af2 0x1b0c36689a50f06 0x151c19a86fd0dee)) (q (w 0x26aa03ac3570226 0x11aa0a5c1210a66 0x11ac017880908da 0xac41578a00805f) (w 0x239c1328383081f 0x11ac04d867d0c5e 0x1bdc549402f805e 0xe0e33788ec8137))) (q (q (w 0x33e43a7446b805e 0x14de4e3858288db 0x2372434c53510d1 0x2a4e0908a838ce2) (w 0xe3438186f7066a 0x21d4474827f114e 0x18ea67cc809047e 0x1dac4c484938926)) (q (w 0x1a5c0da86110c2a 0x17ec2d2803b0b9a 0x239c19c80bf0186 0x23742f38121127e) (w 0x1a5433888e50b12 0x9fc476882f1176 0x24d41a4834711d2 0x18ee52e86f71392)))))) (q (q (q (q (q (w 0x26246bd81d10041 0x238447589e90cb6 0x21d4474827f105e 0x8645383490696) (w 0x16943b5c62f1435 0xce22c2c585036a 0x30c0c9811d0076 0xb441748193817e)) (q (w 0x1844010858518e2 0x29744a2863b0c4e 0x1c0c38389c90dee 0xd2c43a88e904fe) (w 0x36ca31dc8a70692 0x1a5433488e50bf6 0x16140c982d09437 0x272437b8a5d0c22))) (q (q (w 0x25fa0c9c8e904fe 0x239c33687a3099a 0x237c13081e504be 0x36ce12d8db48b0b) (w 0x1d146d985850dad 0x286c31386470326 0xe3c17189e905d2 0x23b411288750c76)) (q (w 0xd241a58347047e 0x33e44048171114e 0x2a4c04d419391da 0x1dac334409b91da) (w 0x18ee3448cc48b0b 0x16143b5c62f11ce 0xe2c2c2c2e313d2 0x223c04d87031437)))) (q (q (q (w 0x26e453802f11da 0x1b5c17180a50585 0x8ec0da81bb18e2 0x29644786951b6e) (w 0x294313876b0041 0x1c0c38389c9128a 0x23a401788ed044a 0x861a3888f10ea)) (q (w 0x1be40908a670671 0x29433886ef11ba 0x1822052c88f04fe 0x192c1e185b30892) (w 0x238c6f685db0dae 0x23b46db8db5117a 0x14c42bd476b805e 0x138c0cf89a50e2e))) (q (q (w 0x196c4aa824f0ef6 0xe3c46f87a3091a 0x11342288a970b5a 0x180c47589e90866) (w 0x179c473863b0c0e 0x1dac33888e511ba 0x22ec01080a50c4e 0x22f441788e311c2)) (q (w 0x21d4474802f11da 0x26c1a4834b068e 0x223c0c9888f114e 0x862358809005e) (w 0x23b2052cba1114d 0x1c0c052802f1436 0x23a413f83350dee 0x1f9c1a6811310ea))))) (q (q (q (w 0x2024010888f114e 0x19bc0c9402188d6 0x1bdc19a81130fce 0x23b411f838d0e06) (w 0x223c04d8809114e 0x8413c8809005e 0x1a540b68cee8137 0x2240d682b502a2)) (q (w 0xa7c14c800b0122 0xd1c1a687e70cde 0x23b444780210136 0x23a2010c8a7005e) (w 0x21d4447827f08d6 0x23a45498db08113 0x1b3449f8a828137 0x11ac4748d7b0de6))) (w 0x843e28da105d6 0xbc4768875111e 0x10c809114e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,544758301901304197518923645014),(17,12619041168280206852168),(22,1425454),(23,7896044233145682206806),(25,136903694557337),(32,2332739577028116335812482997698594),(41,1541626551262151097847801211600902),(50,19948973277228446670471174),(58,2535548817783202240660741470543901),(61,7159938205905548295122350609023005),(62,16617053857906804222948496783695994914),(63,14564114486),(68,7896044233145681887283),(77,5132048857387133390131623195246623),(93,16711958729),(119,963870386419859607),(121,1026919683100868776),(124,25942769225122153660684405521167855167062856146970),(125,8744783628215627874498),(136,123615100178952994481725446),(145,136905573720233),(149,12618090910408166268950),(154,707150362641645626),(165,37782510941179011878084630),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(207,14905419600110310195234),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(217,107214464712872),(219,1324083581899038726),(222,68915671629080378624761991),(228,1017931725500956806),(236,12618090910408166268998),(248,10994736874783114616842),(252,102266259734699),(253,56826413405907541311021203),(254,102266125508746),(283,96218676338727),(291,1080959577744744497),(292,1026942225639678146),(294,123616834470152191827386402),(298,2271877479334687806636249575604240),(313,1080969475564880016),(314,13959913611),(321,11289668611578937106450),(322,132502896558225),(323,11289920815357093109778),(328,127558516859049),(332,1089973376620331187),(333,1089971177462849682),(334,1089973376486105234),(335,1089973376620322962),(337,282280554205729115229634494482),(340,6715331001493094449206),(341,14020966716625669070901),(355,4464580493531446706232),(361,1116998273120755879),(401,1116998273120780440),(403,1116994424628682904),(424,11437733493362508881970),(443,37783396492985339442855992),(447,1135012671898730652),(448,9187564022332975931565),(449,133605025087574),(456,119861331779735),(471,1121515068766748853),(472,14794739153262386675778),(476,1008925627905581208),(483,179225227747334),(486,1089990971088363721),(488,125358755201159),(498,1089990971021205705),(500,128107534688406),(504,132505648308360),(508,1486246156249423882),(512,119860459298954),(519,1085473625216540847),(522,119860392149130),(529,963137299869344482792256454666),(530,1135039612819472525),(533,130306088214726),(542,277328795487568756363026300994),(546,981899631020613770),(549,1026937277300359313),(554,8412728724089973784721),(555,8892357587952331268290),(556,96768768532615),(563,1139547609419415733),(565,8966081492409896001622),(566,13024194045784655093786),(567,12470512453668838203410),(570,68916704768357243050016915),(577,1089990970954121427),(578,981902380739747986),(579,1089988771796639890),(580,1089990970819895442),(581,1089990970954113170),(585,13724936103172250427444),(586,4612122915974116999197),(597,76171514204273961640632536),(610,118761685803158),(623,1393961290849892344165628883266785428359315512),(632,8412728726839155589314),(635,1121529362753708233),(636,8412692696941886718105),(639,2332704912893443004169322554957849),(641,9187505493132019597506),(647,1117015867454570648),(649,511805285337479959051515661745160391819330),(654,29319845736436971480891418),(667,8412728728488490205378),(681,9335079443522806939842),(683,1117027414004408500),(684,8412710713539151020189),(687,8412728729037172129949),(689,68917073725758914401157277),(691,9335079443521531822237),(692,93696068076206599713513494),(693,8265136760400859725980),(694,1135030266232520860),(695,13288824971),(699,3579082731499056414794),(706,76472454161880038813384761),(707,23757406307),(708,1982691),(717,27506309415048039130251290),(727,1621357445551554600),(735,1117024664621220008),(739,37783211917454912755327005),(740,7708172341677700124820318760296474),(748,13429734148749316948012),(751,1026942225236975816),(752,138554573168812),(753,131957301805227),(754,9298244508218461757648),(762,113650833504979999760326712),(789,13872496542212319518776),(791,14362222678),(792,963876435009069142),(793,11419330889196470984671554088460889155017617317922),(795,297140974714950986839901093940),(796,819754099772031030),(798,1139547611231748280),(806,1135043461982863572),(807,1135043461982863540),(808,1117027414004367540),(809,1135041812513841332),(818,131957033476281),(832,193528475689048),(840,9335174030106943537182),(841,1139547611097211064),(843,14351864145614343323654),(844,1860017436120989718),(845,14647012050793696149510),(846,14315123789751604543522),(847,2312442300355490579888528234397714),(848,14942159955973048975366),(849,10670530583),(850,15089887040847405711394),(851,309521584070576447955929595929),(852,207264452149328),(853,3547451),(854,13959880839),(855,5030636812392518036413970671386770),(856,837768498281513018),(860,3514649),(861,3547417),(863,309521584070553915114385768496),(864,3416349),(865,3514653),(866,3547421),(867,10588976081698453446681),(870,3514655),(871,3547423),(872,15168102535),(873,2271899778577775211286597128749090),(874,14499591248083033849922),(875,963869287847886934),(876,3187043),(877,14757908718808822603794),(878,1751925546499235846),(880,2150183021712667094620374800023562),(881,3350827),(882,87421510426771),(883,3186995),(885,11326598117525976858630),(886,2892087),(888,3449143),(890,3547447),(891,3383611),(892,3416379),(895,14020088512500852293692),(896,711649014735487006),(901,3547457),(902,3187015),(903,2028448957264014187361744988487686),(904,14647165200672710262850),(905,3285347),(906,3318105),(907,14942313105852063088706),(908,15052993570294320398402),(909,1089951383434608754),(911,2711851),(914,3187027),(915,4612122915974116933661),(917,1950089428668301334),(919,34760196396652087829258262),(920,3514711),(922,1080944184179867760),(923,2842945),(924,2842911),(925,1026942225639629000),(926,3514715),(928,12876277769596593307714),(929,702641815480746012),(933,1589839395187032124),(934,1116972981198831736),(936,80273610948714),(937,15906513073),(940,15570616455),(942,9298280541963551113387),(944,9335079445721964478658),(945,12987070839973862924305),(946,3416435),(950,96768768688297),(952,1292566082363998234),(955,138554371571884),(956,3449175),(959,16174858385),(960,968382784086392978),(962,3416445),(963,157240564899862),(965,1139543212446720176),(967,1860035030454681622),(971,1135039612819472587),(972,596757225045801650684908077250),(976,1441187618846343197),(987,6752224486891466080280),(988,34758831188952051053969430),(1004,1085489020191482032),(1005,27808651491857247890653210),(1021,4464634531228745654297),(1022,11678236702),(1038,27808651550416138681237526),(1039,95667310641286),(1041,819735405792378934),(1043,837749804301860922),(1045,864771402066083904),(1046,136905372745926),(1048,14315123807345938333762),(1050,981864992377716826),(1051,1008886590141939808),(1052,64080595611984007657504902),(1054,1292599620488855608),(1056,10551947485560401289245),(1058,136904365695145),(1060,1135039612819472588),(1062,1135006073687965820),(1063,111611101757579),(1064,1139543211977171160),(1067,9187582063123053093072),(1069,27808651550416137405849626),(1070,1135041812513890484),(1071,623997044361371742119478616244),(1072,4612208489316382900253),(1073,1654919),(1074,106114683740217),(1076,12765583798204147130397),(1077,116009685147786),(1123,37783396492986989851140125),(1133,1134987379708313724),(1164,1116991675178483832),(1166,1621353595046060072),(1177,1654985),(1178,3383583),(1179,2629919),(1180,176473696845846),(1181,11437373169657520209951),(1182,9150666047626010296409),(1183,1288079525166702614),(1184,13758972049),(1185,1085495067505270953),(1186,3449209),(1187,3088705),(1188,4464634540573453647920),(1189,8264979067335235330075),(1190,9150593986187708997784),(1191,3579064711049407315990),(1192,16175030477),(1193,15570755719),(1194,4464634536726706651192),(1195,2892063),(1196,3088695),(1197,37782916774043986845720624),(1198,2892091),(1199,102816082608267),(1200,9039931532844889342146),(1201,614471),(1202,100615380738099),(1203,9150666049830000328902),(1204,15302582422),(1205,1026940026280788162),(1206,13758980294),(1207,8412670172346411663499),(1208,309521584070549424160954171448),(1209,663623),(1210,8855419025868775497821),(1211,10551947485560669921311),(1212,8855139778499468304443),(1213,1704007),(1214,118761685434503),(1215,1585329197751664657),(1216,14698463371),(1217,15101116561),(1218,282280554095039643588122443794),(1219,118209782210714),(1220,11437526296992653131814),(1221,11806479192865622130736),(1222,16913408201),(1223,132506722082992),(1224,14430052502),(1225,132502896615594),(1226,2629947),(1227,8154325639884241059904),(1228,127558516924591),(1229,68311392898444385069744174),(1230,9335079445721964486850),(1231,37783396492990289057349692),(1232,64684431147823790384267350),(1233,37783396497499936804012088),(1234,3514721),(1235,2892097),(1236,94905289007702009469853725),(1237,3579082725447916797974),(1238,3121473),(1239,37783396492986988710199325),(1240,1085482419765870744),(1241,3383643),(1242,1026937276964856002),(1243,2842939),(1244,2580767),(1245,29319845686888028321480733),(1246,9150404751430072582169),(1247,14430109898),(1248,9335079445721964413122),(1249,3579082729848245289008),(1250,93698835389548385819475990),(1251,1026944424327389378),(1252,3383607),(1253,36574286156372784414244886),(1254,4464634531777360658488),(1255,4888575730483018485642105547358234),(1256,2629943),(1257,2398324453952576495638),(1258,8966203112691861217474),(1259,2810167),(1260,1292563883072208918),(1261,2810143),(1262,3247018808625449877526),(1263,3383639),(1264,3088727),(1265,1292563883072307222),(1266,1292563332980850710),(1267,96768768712843),(1268,9150548936445525671993),(1269,100617260753046),(1270,9150593984536427307062),(1271,2892119),(1272,1121530462063755417),(1273,11745443879),(1274,9150593972441799458873),(1275,16175079626),(1276,1139547611231617208),(1277,7932942225441410826326),(1278,102815008735371),(1279,14430003350),(1280,1085473625686343855),(1281,18136064262251954405949466),(1282,37782510941183410327478320),(1283,74959267578856266007511130),(1284,12282364079),(1285,132504104657071),(1286,3416411),(1287,1103514961828012178),(1288,41875225666765077449196669880588877850),(1289,1761488),(1290,11806479192865622056977),(1291,12765664863547799822362),(1292,1139547611231748312),(1294,1139543210836205744),(1295,16107421726),(1296,127556637876399),(1297,12282355882),(1298,111612712575115),(1299,114361491644555),(1300,1134992872366907451),(1301,8929061886975671803965),(1302,864793938631483456),(1303,9297978754048064987190),(1304,1134992875118403645),(1305,1597606),(1306,8265123215508995563547),(1307,102816149790859),(1308,972895731307430035),(1309,118211795427475),(1310,134702658117778),(1311,106115154436265),(1312,16711983288),(1313,132505715417264),(1314,1080987070435475600),(1315,1966254),(1316,1425521),(1317,14020088505352482938909),(1318,15033172015),(1319,15033811040),(1320,1135030266030686301),(1321,1080987070167130256),(1322,1704071),(1323,5050894460773731803735194545209366),(1324,1441187618644942865),(1325,11745411121),(1326,3383667),(1327,9298244482376448442537),(1328,209461327659064),(1329,4612208486566060326968),(1330,37783211917445566571151389),(1331,11812593707),(1332,3039543),(1333,102816149790893),(1334,1445688469694595098),(1335,2398346977999235465242),(1336,16616688732438838669006218255830958086),(1337,2028404384168011861222355525255174),(1338,1693481561117065272),(1339,13872496542762679066649),(1340,9298275992726473170974),(1341,3088755),(1342,1116998267818156087),(1343,13651153631026661179442),(1344,111830250545370408382062647),(1346,1400686011545747512),(1347,4464580488031405129753),(1348,102266461053066),(1349,102266326794378),(1350,1116976274834137143),(1351,1445688469694529562),(1352,9150422825756194070571),(1354,6863008486290155315225),(1355,1085492868750647490),(1356,118208171557011),(1357,10671570967),(1358,100615985512595),(1359,1049440979302834343),(1360,9150593954294085918775),(1361,11806925119050203201584),(1362,1441218405574565936),(1363,1589837195895308344),(1364,11745411115),(1365,11744403495),(1366,7084261359569871495198),(1367,1116999922856960055),(1368,2398346976349900914710),(1369,1008893187614048303),(1370,12685009069),(1371,11745444009),(1372,102266326794395),(1373,11585073225236054728730),(1374,9150548918297141125175),(1375,1103514963975757970),(1376,123617277192009961460531234),(1377,132506990543049),(1378,14757656497436332810258),(1379,132506722107441),(1380,14698545291),(1381,132506252443864),(1382,1396207697464320022),(1383,14020088508102268911676),(1384,1666430276136091730),(1385,9150449786876590481433),(1386,1704137),(1387,91819892490375),(1388,8412728725739308417174),(1389,123709488177302),(1390,1761482),(1391,8412728729038447247554),(1392,7084252354570109820987),(1393,8412710711340798935063),(1394,96768768565387),(1395,120410952949907),(1396,8855301946026721869968),(1397,7084401006900703273116),(1398,837770147750035591),(1399,132506990682288),(1400,1116998273120706712),(1401,1585333595798167632),(1402,1441220604597854264),(1403,13872496542762007986201),(1404,72542633514826559015665808),(1405,616566683083154481839636349067),(1406,4464548965583463874585),(1407,132506252296390),(1408,9298280542513307254996),(1409,8043744272225300602907),(1410,1089990971155439762),(1411,76473745672688417816322242),(1412,157786428899416),(1413,3579082729845963309078),(1414,1288077324264357913),(1415,828762948898046099),(1416,3394610777814538117142),(1417,14027399334),(1418,1292566082363932698),(1419,26296350451642499535708185),(1420,1121520016703504534),(1421,1441220604597829661),(1422,1693488158186733656),(1423,1139543212446720185),(1424,136905372598448),(1425,188572754444368),(1426,3579064714900986707990),(1427,8412728726838417309849),(1428,132505110650929),(1429,113647919311233919278841905),(1430,931027632500442595834974445593),(1431,68915929865478613935382674),(1432,48059044373585427979239479),(1433,3247018808627060531226),(1434,1288061931101593622),(1435,3579060201952221806617),(1436,14430126230),(1437,12765709902292852490266),(1438,136905372745943),(1439,123615100291544634567647238),(1440,3579082731499056414746),(1441,35063091961364546388115530),(1442,32039338462675541940060166),(1443,391234996059960054005507743774),(1444,2066283061724846440470),(1445,132506319249577),(1446,3579060207452397428761),(1447,1441220608355999797),(1448,16175079622),(1449,1121530462130856089),(1450,1819479540909793286),(1451,4612172457219889520669),(1452,109413756493959),(1453,1121529914053107925),(1454,1094475876803010707),(1455,190771777732688),(1456,1288077325875011610),(1457,2515308503280075497729613917339700),(1458,824256049930616982),(1459,15101206702),(1460,1589819052812550166),(1461,136904366031017),(1462,127558516924585),(1463,136904365760681),(1464,15168036999),(1465,136905574195416),(1466,663627),(1467,11584965138294637936671),(1468,4611978784841981575194),(1469,12765561280205473407007),(1470,12214255663),(1471,4464634540575601393744),(1472,7969961822627082592394),(1473,14832763085),(1474,1121530461929537689),(1475,73752592536779443454320793),(1476,122407096840658888262115334),(1477,75264524164657480039145532),(1478,299616249518986732073845473305),(1479,193520556769351),(1480,193528073035864),(1481,14497276114),(1482,136905372827856),(1483,1121530462130938039),(1484,139104932995265),(1485,1121529914053034197),(1486,1878069771875745884),(1487,68311614263863674535338006),(1489,4464580488581832179760),(1490,72846488431799447537066040),(1491,12482723887),(1492,136905372655821),(1493,7047012391),(1494,29319808829428677921341469),(1495,9298280541963283046608),(1496,1292583676697788442),(1497,1441187618846318617),(1498,157784281153592),(1499,34758794281953104282992662),(1500,1585335794821431325),(1501,132506990542953),(1502,282280555275775397087943393298),(1503,1765472633627410472),(1504,277330306792363168098576302114),(1505,1540345431904157783),(1506,7626953570371634206016490371997718),(1507,15167463463),(1508,15906504909),(1509,113652309244507547402698824),(1510,12988048112296305287190),(1511,8929206035155875692742),(1512,132506319397062),(1513,2398346977998698528794),(1514,37783174906860530037088278),(1515,13652184952592550150194),(1516,136904366022857),(1517,132506990485703),(1518,132506990485680),(1519,175933739245624),(1520,13651153631026661310546),(1521,14497276051),(1522,118211594346631),(1523,4612208486566060294173),(1524,3579082729848245289016),(1525,15168250022),(1526,14020088509751536091179),(1527,132506990739537),(1528,1558296054712647751),(1529,1135039612551176393),(1530,175934276116540),(1531,1121502422705299632),(1532,4612172460519632535612),(1533,4612172460518827057181),(1534,1777865),(1535,8560307163784455504039),(1536,8929061901822569136274),(1537,1089973376687267975),(1538,9187505488733838868674),(1539,963853886832238615),(1540,9187505488733100589209),(1541,14429675667),(1542,9187577545775973195927),(1543,8597151127729606156438),(1544,1441220604597854256),(1545,1139547610493149365),(1546,3579060207452397232153),(1547,842273746773524627),(1548,3579078226249758515226),(1549,873796744135131270),(1550,128108339789999),(1551,9150666049830000468166),(1552,8006855317920656318642),(1553,75264524164657480039145531),(1554,138554640113865),(1555,176478126538832),(1556,1288059732078313497),(1557,235851754438736),(1558,869297544769167533),(1559,76473745672681269380055234),(1560,15571108055),(1561,76171514199763214113800386),(1562,132502896590993),(1563,14631354506),(1564,138554640236752),(1565,1094493471136465043),(1566,101167352111254),(1567,34760233285634986286137366),(1568,470969905621178990970151087914569603039238),(1569,120407194804371),(1570,13872514559911175979096),(1571,16107618358),(1572,11585037204685372932122),(1573,7018491181550309470959283615293466),(1574,1121528813064863938),(1575,981904030141407378),(1576,1026942225639604418),(1577,8080619775119255486618),(1578,132504104591530),(1579,873794544776331398),(1580,195),(1581,125358755274887),(1582,72846045570359781437407376),(1583,14429806731),(1584,118209312579723),(1585,1441187618846277661),(1586,14564270246),(1587,15168364710),(1588,9335047917225567240220),(1589,111829918476942290041921591),(1590,15369437304),(1591,8855446083207178027152),(1592,11437499272096421175334),(1593,1876183),(1594,76473561164692741804105885),(1595,15571017894),(1596,7195054434899507363926),(1597,963870386017198219),(1598,8855446076609772437648),(1599,7158165463547197513866),(1600,136905372745894),(1601,11585118260682304167978),(1602,12617969311018801094687),(1603,10603585566),(1604,8929251051358054056050),(1605,1026926829993599151),(1606,34760196392146838867107869),(1607,8412526042313250930856),(1608,34760196396652087829258266),(1609,56826413423925238221193362),(1610,810742502202261534),(1611,864790096045736000),(1612,58035339234529919429312576),(1613,1135039612819210412),(1614,102815008735379),(1615,102815008759955),(1616,4464634536726975152184),(1617,995415378779332754),(1618,12416573609),(1619,11812593799),(1620,9150593986187641815192),(1621,8264979100320718872634),(1622,968374537145409671),(1623,4612122917624928157722),(1624,1121520566459113619),(1625,1121530462130987175),(1626,4543804502870635753196970512089228),(1627,7158142932354115649670),(1628,56826413423925238221193367),(1629,102816082608283),(1630,11745443975),(1631,127556369473702),(1632,8892141388779454971934),(1633,72846193360509896266252482),(1634,136905372827824),(1635,103915661418669),(1636,9335174027362191507637),(1637,139104396050625),(1638,15101149329),(1639,1121523865061089449),(1640,1135044011469701289),(1641,1121502422369714342),(1642,34760011924705551143452694),(1643,106114617548970),(1644,9150422813659485626426),(1645,9150404799260976144438),(1646,1117024664621293736),(1647,1121523865061171383),(1648,1117015863091470423),(1649,1117015867252736089),(1650,8080547694432385982598),(1651,1103483076057931942),(1652,1008889886528970839),(1653,8929233021562488823895),(1654,8929061902373466046630),(1656,8929075413172348158118),(1657,15637799081),(1658,74960522106096258035064984),(1659,1121522216330772632),(1661,4624946526731039330177480918401192),(1662,130305752514731),(1663,869298094457921712),(1664,711654509138894875),(1665,8412539555311223431340),(1666,4929100957977402469016370397888576),(1667,837766299459616903),(1668,68915560944106289157628051),(1669,11812593703),(1670,8080547694432385941638),(1671,554655169286210679480819122198),(1672,86871083139119),(1673,16175112368),(1674,75264598474123358590607554),(1675,1094475325906346131),(1676,68915413320611904489668742),(1677,62871484833978003927744538),(1678,1117024664151195814),(1679,37783396492990288788676637),(1680,58639691477383589835980938),(1681,7158160955549053804682),(1682,1121523863249158325),(1683,9187523484988258820246),(1684,68915929865478614002499718),(1685,846824135148410040490903928854),(1686,1117025764602347686),(1687,9298249001915302977622),(1688,594278926709731764407953981584),(1689,132506789167281),(1690,1085491767493976239),(1691,9298023757610624966720),(1692,132503701938349),(1693,1103500670391722134),(1694,6715326496793754263686),(1695,833266548190077079),(1696,128107064721583),(1697,68915893012529460567990440),(1698,968375087236792473),(1699,124806650757288),(1700,9150666048727602815144),(1701,8412557571359201657000),(1702,564559297457987292910505246854),(1703,8412526040113757872262),(1704,9298249016208954138736),(1705,9150566931049000927325),(1706,7859263338288086687922),(1707,9150404784419448447030),(1708,1121502422705234089),(1709,9150548930945954291766),(1710,65591568229887283272237190),(1711,103367622207080622914215958),(1712,102816619552907),(1713,75263934283211826116313222),(1714,6936818046012461760659),(1715,7932924197298468274200),(1716,100617126535337),(1717,968375087236792467),(1718,101167352135855),(1719,8412557571909225906326),(1720,132506722246832),(1721,5111783787408689352836095596200105),(1722,106114617524393),(1723,9298280542510689714345),(1724,1090003613458555055),(1725,11437499272096421175318),(1726,1121521114201645228),(1727,98967590600810),(1728,68915929865476964667949194),(1729,80273610948655),(1730,828762948898177171),(1731,981870484633411611),(1732,136905574195384),(1733,10604380207),(1734,9187564040474582171816),(1735,132506721845393),(1736,9187564040474582122543),(1737,96768767647783),(1738,10551947470167238500377),(1739,11437373169657520111647),(1740,1008905284121591904),(1741,10551803352778528759833),(1742,6862891406993494630427),(1743,6288146210237068106056327206723622),(1744,963870386016215063),(1745,87421510426759),(1746,1441187618913443865),(1747,9187311814154826997899),(1748,131956428595296),(1749,16107962464),(1750,710595718614070529746301829142),(1751,16711983320),(1752,4340886311299181632979644197363738),(1754,16107880534),(1755,1139541012215341142),(1756,11812552750),(1757,11409891374),(1758,963857191340261423),(1759,122408351372412926619615298),(1760,123315045737123898500644930),(1761,6863017558368784269427),(1762,1117024664151253158),(1763,123617129618052973334986786),(1764,64684431138816591129526358),(1765,1414224295198343194),(1766,936850989356802214),(1767,1585335794821455952),(1768,102266326564999),(1769,831929559311439607448511848489),(1770,986404330495336599),(1771,963137300016918435382201303046),(1772,1121530462734844057),(1774,8892294512816187367510),(1775,623997043770994857071002648662),(1776,15975398314228970872870),(1777,132506252435661),(1778,136905372737712),(1779,48059413533649632317866039),(1780,36225803714505317511573568962538463282),(1781,119857975738503),(1782,11812593833),(1783,1396207697397170198),(1785,132505111232687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577098,get4 s2577098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29624784050e1d 0x15ec05f80c3007a 0x24fc5bd851f0af2 0x1bf4366873d134a) (w 0xf5c46f8121066a 0x156c2b3856511ba 0x20bc47188e11176 0x64e2968809117a)) (q (w 0x1a5a31dc11314d9 0x2cd405f80c3006a 0x1b340a6820b0d3a 0xb9419a86fd0d86) (w 0x22ec1c6838b05d2 0x229c43a882f11c2 0x1f9c31d81130a5a 0xd640488750326))) (q (q (w 0x2fc061803b0149 0x2dec28f85790af6 0x26cc4d281550672 0x1c0c38489350dee) (w 0x26dc5bd40a58242 0x1a5c01d803d0672 0x4840aa80bf0186 0x15e423184e88077)) (q (w 0x24d450687450a3e 0x27e4474803b0d92 0x142434e819f0e2a 0xb8c4f482ed05d2) (w 0x21d441788e11176 0x229c09083d701ee 0x93c0b687a2807b 0x238445d803b0d3a)))) (q (q (q (w 0x1c846e9403b905e 0x1c6436a819f049a 0x15ec24784050e2e 0x1d145bd851f0af2) (w 0xec3648935141a 0x484052803d071e 0x159446e83d711be 0xd243f3855b0ace)) (q (w 0x22ec01a834b069a 0x22f441788e311c2 0x14b440488a710ea 0xd2c247807c806b) (w 0x101428f82c90af2 0x1d146d28bb3071e 0x2944d58a0d0de2 0x2c4436486cb126a))) (q (q (w 0xf5c46f8121127e 0x156c2b3856511ba 0x20bc47188e11176 0xee175852d117a) (w 0xd3408987711b35 0x1f146d0803b0fce 0x223c0448021006a 0x229c01788ed10ea)) (q (w 0x19bc47440219012 0x23b42c28b30806b 0xf60ac80208077 0x55c11e810d1b95) (w 0x35ec63880b1036a 0x1bdc1c188e904fe 0x8fc1c787031392 0x2cb203ec7c505d6))))) (q (q (q (q (w 0x25fc2be88e70866 0x27244d287030ee6 0x8ec0da8c710de6 0x1f1417588eb19c6) (w 0x36dc0fe408991be 0x55c4738c7b198a 0xce41c7810d04a6 0x1bbc4e486f90e06)) (q (w 0x8ec0f481b518e2 0x1e8c044827f0472 0x11ac474815f02b6 0xf403e87c505d6) (w 0xbc47688a70042 0x2c0a01ec88f10ea 0x23a413f83350ce2 0x1bdc1a688750cde))) (q (q (w 0x229c11f8c630e06 0x223c01788ed0fce 0x14d44dd407d807a 0x84017803a8113) (w 0x229c01e87e7069a 0x223c474887500fa 0x134545402188d6 0x1c0c37b8aba8077)) (q (w 0x24cc637842c807b 0xbc40be87c480fb 0xd66d88034814b 0x26a061c6310041) (w 0x5bc1cd82e30cde 0xbc476888f06ea 0xc4401a409b8042 0x64e1b7839b05c6)))) (q (q (q (w 0x82e1b98ded0dad 0x26c3f381130326 0xbc47680210186 0x1aa432d42c9911e) (w 0x181c31384330707 0x1e2c2ee85ad0d2a 0x1b5c29a85e711ce 0x19c44728ca511ba)) (q (w 0x64c164839b05c6 0x223c04d87e70226 0x30c010802f11da 0x31c204dc8eb11be) (w 0xb260da85ad150a 0x19bc11d878b11d2 0x2af43178ce311ce 0xf5e475888f02c6))) (q (q (w 0x2022231cca50649 0x23b443a809b07ae 0x26e0618021005e 0x1b2c3788d0b059d) (w 0x368444781131852 0x1f1417883750fce 0x30c01788ed02fa 0x21d447580210136)) (q (w 0x64c23143759012 0x5f41cd802f11da 0xdd40bb87e70226 0x202404d80210186) (w 0x8404d816b111e 0x64e1b7820a8137 0x84061802f11da 0x366c63488dc8417)))))) (q (q (q (q (q (w 0x15e43a786cf127e 0x21d43e28da119c6 0x312a1bac8df0a5a 0x239435589b304fe) (w 0x19bc3a7874511d2 0x154c21988dd0af6 0x238c2ee8bdd0c0e 0x44c6da852d117a)) (q (w 0xc4418b87e70dae 0x82c1cd837502de 0xbc4768875111e 0x237c04d80c30042) (w 0x16b458f8db48417 0x15e43a489450cbe 0xe6c0b18abd19c6 0x237c10588090326))) (q (q (w 0x8401788ed10ea 0x26c29680c311d6 0x5f401a88088187 0x153c58180a502d6) (w 0x223c04d80c30aca 0x8401788ed10ea 0x2e646da403591d6 0xbc4768021006a)) (q (w 0xbe2f588e48043 0x86010803590b2 0x181c52184210785 0x29603087a28137) (w 0x375a061c26d1b1d 0x2fc21141938232 0x82e1ab8860817f 0x18521bac6d90b0d)))) (q (q (q (w 0x1dbc2c386110926 0xf5e34e86a50db2 0x26a210cda11011 0x13342c1409b894a) (w 0x18cc2e48b788847 0x23742f385330242 0x238445d867511ca 0x1e1438189b3105e)) (q (w 0x223c1a7838b0e0a 0x7a45bc446391be 0x118c475446b847e 0x1a1c2e288e488c7) (w 0x1c1437b8785066e 0x1f9c5818b1b0e06 0x14cc57e87c502b2 0x223c1a788df11ba))) (q (q (w 0x118c40488eb0cea 0x17042c3446391da 0x1e146df86830eaa 0xddc26f870509c6) (w 0xd3c474838b14c6 0x22ec470888f11be 0x23ac47684631a5e 0x288c235823a88c7)) (q (w 0x2374235c1210386 0x2024010888f0cea 0x37a2249c8ed006a 0x22f46908157027a) (w 0x9e4447834f11be 0xd401080d305ba 0x23b4010849316ba 0x118c17d87c505c6))))) (q (q (q (q (w 0x17fc513449391d6 0x162411d89991a3a 0xb6c06b81a91836 0x22f40e18c3d19da) (w 0x1f1424980350042 0x23ac23182e305f6 0x14cc61188de88c7 0x19d431788dd11ce)) (q (w 0x118c47688df111e 0x137e2e483368927 0xcdc19980810545 0x118c6ef8a228547) (w 0x124c2c485ed0042 0x229c0178db510b2 0x843378d7888c7 0x216431788e708c6))) (q (q (w 0x124e0f38b6c88c7 0xb6a231c02f08c5 0x3732274c2b1056e 0x179c4738509889a) (w 0x239401081c308c6 0x33b2231c02f10b2 0x84402945538372 0x2cc05a8413006e)) (q (w 0x2cd40a683370d0e 0x1b3c36286ab0f0a 0x44c1ab874f0e8e 0x2d6176838a80a7) (w 0x29fa108c2ed0fb9 0x1bac143441388ca 0x24c429988fa8ab7 0xe2c33f865c8b0b)))) (q (q (q (w 0x7cc64d45c18ee6 0x184e23286128b93 0x15e2318c0610059 0x96453546338cfe) (w 0x1fbc2f387f08c77 0x1a6c35e81248d53 0x1a6e2f58922824b 0x12ea35ec5eb1249)) (q (w 0xb236cc39f0746 0x6d411486eb8476 0x644040855a8453 0x1c562de86088ab7) (w 0xe3a390c5e711ed 0x1dae1748755849e 0x2d823b7c5eb0059 0x1a623b8c0c713c6))) (q (q (w 0x270a34cc703018e 0x14cc342478b899a 0x88410d8cc490b3 0x237e2f388b290c3) (w 0x1eaa4f1c5e71201 0x28040164a1b80c2 0x2a0e26a857894db 0x2c2a542c5b11101)) (q (w 0x41c1614a93822a 0x2af603087ae820f 0x1cba581c5eb1161 0x26f43dd4b0b8a66) (w 0x2b4c3df49bd951a 0x14cc1634ad3951a 0x368405e87b4858f 0x288c0164b1f8962))))))) (q (q (q (q (q (q (w 0x2db612f8d689663 0x2dee0d9800d1b01 0x191c5d0c3150cd5 0x210429a8b089897) (w 0x20ec29a804098d3 0x31be49087ef1192 0x2a4a677c3c503b1 0x24546444a938a6a)) (q (w 0x1ebc176879a9913 0x342e0ca82da99f3 0x34863d885330f49 0x36063f8835f1255) (w 0x36c63f8811511ed 0x15062a285410e31 0x8b6168822d0671 0x2fa22a2c0610f39))) (q (q (w 0x33b25f4c4d505da 0x8bc19b4db3837e 0xe3438186f71b6b 0x8ac1178b789b6f) (w 0x8ac6db422f8242 0x16442c686589b6f 0x374e2d8866c9b97 0x375e46e80c710ed)) (q (w 0x376e1d683a70b45 0xe3c6efc9d11b2d 0x37c629a87f29bd3 0x31ba6e4c1311b91) (w 0x31be49188f509aa 0x21b26facac11b81 0x19143354df78242 0x342e0cc8d0a9bf3)))) (q (q (q (w 0x14c43888723087d 0x12e42bc849107b2 0x1d146e586d9096e 0x1b2c49a89450ef2) (w 0x48426a893f129e 0x1c465488922887f 0x3512391c5ad17dd 0x2f7a548c301051a)) (q (w 0x3343804bdf8e06 0xbb426a865e97df 0x37ee1b386d69a8b 0x2462108c2110fe9) (w 0x1cd231cc63905da 0x37f600680070022 0x37fe13f84650c29 0x380630182211935))) (q (q (w 0x380e492853311e9 0x3622702c4510c0d 0x19043344e078c82 0x1186230870e9c13) (w 0x2dda30ec61d0cd1 0x14d43f04b7783da 0x33be2668cee9c17 0x180a706c5db1729)) (q (w 0xfdc2914e0f8442 0x84c5bd43f7823e 0x247c5cc89229c23 0x1843d44e13924a) (w 0x385e1348d469c2b 0x24c43fa89a911f5 0x1cd270cc89f1246 0x6b41384e1b8bce))))) (q (q (q (q (w 0x179c48842718352 0x1be4378822c9c3b 0x2052116c6c90d96 0x31bc4724a1b9436) (w 0x387e134839a98df 0x4400680071069 0x23ec54987f4906b 0xe6c13681829c43)) (q (w 0x37f64888dfc9c47 0x389647d8121113d 0x119a41ac8f31069 0x151c3fa4e278606) (w 0x24ac2a387f09c53 0x1f5426b88ec9c57 0x38a671489309c5b 0x181a637c5eb18dd))) (q (q (w 0x13a467649b19362 0x38c663680f29c5f 0x5cc70ac5eb1c29 0x38cc2f587ee9c67) (w 0x1ea2719c547190e 0xf14523842f08a2 0x277c11285eb0972 0x2e403085790e8a)) (q (w 0x38ce35e8c871c66 0x38d61b8836d1069 0x291a719c4d71c65 0x8941848e330d26) (w 0x2264030843e8d27 0x24fa21fc8f51246 0x10fa71bc12b13b6 0x19c405c85ed0bd6)))) (q (q (q (w 0x8943498e33148e 0x10fa349c677087f 0x380c3974e338cf2 0x38cc2f588f51242) (w 0x19cc05c84d70d26 0x894523443f887e 0xe6c1b887e68d27 0x2384447826900ea)) (q (w 0x1b5c476882f1176 0x38e61f98b109c67 0x14cc09084e71681 0x20d442686b11232) (w 0x188c6108b96906b 0x167431246198c32 0x19842d1459d8cd2 0x167c66f4c218986))) (q (q (w 0x167430b8c21097e 0x167630c82dd19a6 0x308616c84bf0b55 0x303a71dc59f0995) (w 0x186c5cb86691842 0x167630c859d0c42 0x18661348e0f0735 0x21427084e51779)) (q (w 0x1d145bb851f0af2 0x24d420286f9141a 0x24fc588814b0d92 0x1e8a270c1210a66) (w 0x239c0b989a50ec6 0x2ddc71987e70dfa 0xb7413c828d00ea 0x223c47284e10162)))))) (q (q (q (q (q (w 0x23b441788bb11c2 0xb0a272c60b11ba 0xeb430b8a970156 0xdb41cd85ff1862) (w 0x17fc6a38c30875b 0x52c358461784d2 0xe6c1b88e35109a 0xeb621983ad0c2e)) (q (w 0x10c43d28e390f39 0x185e2b98a5100c2 0x30c44a6861f1725 0x185c1d68cdd14a6) (w 0x15cc1e7842f18e6 0x10fc33a84e501ee 0xb643108c66875b 0x10fc272859d075a))) (q (q (w 0x284a1d6c0b10cea 0xdb468c461b88a2 0x89430d8a468d63 0x10fc33a84e5075a) (w 0xb743118b38875b 0x253660f84c88ec7 0x10fc27283ad0ec5 0x138447243ad8cea)) (q (w 0x237447688e1111e 0x253c086815089c3 0x1294219837100ae 0x145421786170952) (w 0x13343328c650c36 0x187c0cd8d471726 0x15cc1e78c670b52 0xb5c18482ff01ee)))) (q (q (q (w 0x138407080e9075a 0x10fc30586750162 0x20d40d78a9689c3 0x13961d5845d08e6) (w 0x1f9a02bc05702a1 0x15e43d1805302e6 0x223c671853300c2 0x2374476882f1176)) (q (w 0x10ba029c0f70ae6 0x138459c83cf09ca 0xeb417f830900a6 0x14e349843f0cea) (w 0x9ac1d6c5b51935 0x4843ce44e1834e 0x13960aa80610f4a 0x19dc02984e10d25))) (q (q (w 0x16d61ff8adc80a7 0x1ac230bc5ff085d 0x17e41cd89b106e2 0x30c4639842f0bfe) (w 0x3dc05280e1079e 0x9c0298589087e 0x1ddc1fd84288d63 0x181c1cd859f0442)) (q (w 0x1ac4228826d0186 0xb6c52380530cf6 0x319c0524221844a 0x319c01740a58b12) (w 0x14c2c4843f0ec7 0x248a110c22105ae 0x4cc295482f8bce 0x10fc13680a4906b))))) (q (q (q (q (w 0xa7416c84e919fe 0x8843498053011a 0xc24693885e814b 0x132424e8a968443) (w 0x2ce41e78c73085e 0x167c304426d93fe 0xbe136802e90bf 0x2532052c43f014a)) (q (w 0x291a470c3cf18e6 0x26fa052c225014a 0x33745c983cd1baa 0x31cc6188c1f12ce) (w 0x36ca4a6cd1d079e 0xc140298b778352 0xb5c35840a5814a 0x2394633861b04da))) (q (q (w 0x14c21f85890bd6 0x1ac62ca85a28c37 0x33c230dc61b0d25 0x9ac1cd81a9037e) (w 0x6a46b94b97860a 0x7846784bbd860a 0xe6c1b281831b1e 0xc140d4857304d6)) (q (w 0x14c052861b0d26 0xf3c264405381ee 0xc161b98e1e814b 0xd9671081731579) (w 0x15e42968b1d0d29 0x1b2c49a89450e8a 0xe6c0b985fb09ca 0x16b433885731c46)))) (q (q (q (w 0x1c6a6461b9996 0x33c455ec00d0366 0xc141b2861b06de 0x16543388b971732) (w 0xb5c3b143659996 0x19bc2c480b106ca 0x17ec665402f805e 0xdbc67f82b50d2a)) (q (w 0x10fc017805286cb 0xbe029867301ee 0xbc2738b990d35 0xf9c28a402f80a6) (w 0x25aa029c4c70996 0xf3c56e80f78752 0x8940178a46887f 0x14566558890805f))) (q (q (w 0x186e2ab8d3b0ca1 0x321a2cec3090b39 0x5e43d4402f805e 0xbc2f587cd00c2) (w 0x3de07b8430805f 0x1fba3b1c5eb0f99 0x226449089231a3e 0x2c3a4b5c5eb0d7a)) (q (w 0x16c466f4b0f819a 0x303e2f48928963b 0x1fa2017c02f190d 0x1692610cb35127e) (w 0x6fe0df8c6583ca 0x1674612863f0a19 0x14a2cecb1d1b12 0xa3431180f30782)))))))) (q (q (q (q (q (q (q (w 0x38ea029c0e705ba 0xb7416f86190c46 0xba029c0e700a6 0x45c6da43c182ba) (w 0x1fbc47a86ab06ae 0x17ac3a78899124a 0x19d41e08a510af2 0xbc270805319c6)) (q (w 0x1432029c5730b3a 0x8842cec4a7097e 0x16c46c4882d184a 0x25aa110c589163a) (w 0xbc0ae861999c6 0x25ae2b980530442 0x39c16f89ff1a19 0xbc33d8c0312d6))) (q (q (w 0x135c473405380a6 0x33a4472496b8f9e 0x1ef426b888e9957 0x8940298a4699bf) (w 0x1fc46a8820a80a7 0x303c2f4892b1136 0x342c0e38c7e8417 0xbc0b18052981f)) (q (w 0x31fe06e8d8280a7 0x187c58984af0785 0x189c2d2898f0c12 0x386432f865d0b5a) (w 0x1d3c3a486ab128a 0x344c528856d0af2 0xe641e082e30cea 0xc242b9850f19c6)))) (q (q (q (w 0x3c287c053060e 0xb5c0568c7f0d26 0xbfc01780e701ba 0x263e02983070782) (w 0x22644928bfb0fdd 0x180c21985d10bd6 0x386432f85ad0c12 0x1d3c3a486ab128a)) (q (w 0xb8c33a8a510af2 0x15cc67183c10732 0x31fe02983070612 0x14c1cc8d1312d1) (w 0x263e3498c7f131e 0x24287862317c9 0xc1c1e08005015a 0x71c170805305fe))) (q (q (w 0x1a4c017898f01c6 0x5742b98618815b 0xc1c18480ad005e 0x39c4b443c180a6) (w 0x14c1cc8d130782 0x338c10543c1805e 0x1334052450f8ae6 0xf0428780e70416)) (q (w 0xc24056802f02ba 0x882029c053060e 0x2c464e40ad8612 0xb841a081568417) (w 0x2b46374221838e 0x14c33c867702c6 0x2b6017815d0ae6 0x12c4073822113f5))))) (q (q (q (q (w 0x14e029802f015a 0x1eda056c66f1319 0xb1458f422181a6 0xd061de8bf2860f) (w 0x7ea1dec00f18f1 0x6a46bb41fb811a 0x143e5cc8bbc8783 0x29c22c7c58f0da5)) (q (w 0x372c28941918322 0xef600983bc8a27 0x65a04dcd130135 0x291a30cc0e301ba) (w 0x22ea029c22500a6 0x188e1cf88d103b2 0x2dea369c00d181d 0x45c60c47b78432))) (q (q (w 0x14c3388c6e931f 0x291a4fdc02f02ba 0x34243694a719732 0x29c44fd46d38366) (w 0x33fa4fdc22500a6 0x27ea138c36f04e2 0x32da4fdc0530cde 0x29c614e800b0122)) (q (w 0x1cfe39f86ab0669 0x167c357856b0991 0xb7c68486d306ca 0x57407382dd060a) (w 0x19bc5cb867102c6 0x132a1b2cccb0b2a 0xb842cf84c91952 0xfa41b282ff14e2)))) (q (q (q (w 0x19cc3378ccb1806 0x39c02985730d26 0x58c4fd84b1077a 0x2444c342ff805e) (w 0xc2416e8673053a 0x59c5cc827101ce 0x14c11282ff0cde 0xbe526802f13f6)) (q (w 0xf145a8405382d6 0xbc0bf8d8a84e3 0x13743c8402f80a6 0x2e459a40538f5e) (w 0xd9666c888e85ff 0x24621dec49d0a55 0x32221f4c36306c2 0x22ea264c36306c2))) (q (q (w 0x13743e6456b8db2 0x97401646af91ca 0xbc51f802c8da7 0x28fe417892893f7) (w 0xb44fd85891a91 0x135444949fb805e 0x4562488f911e 0x2b166a4802c94e3)) (q (w 0x1f3c40a82ff0fe1 0x2c7e504802c85ff 0x282e0178a0b0059 0x188416d49fb93f6) (w 0xe6412e8d490386 0x27ee01789fb005a 0xbfe47382ff1135 0x2e5e48484d511d9)))))) (q (q (q (q (q (w 0xbc01689fb1411 0x6a42a9402f9416 0xdc412b839a8aa7 0x23840f0894c86e3) (w 0xcd2470cc3118ce 0x27ee1ab894d8226 0xf0a505c44d1425 0x152e2a5854d0682)) (q (w 0x1b5c48c84d51b31 0x239c26a89028a9b 0x223c44f4bbd9252 0x2fce29a88fa97cb) (w 0x202a607c1b51515 0x35aa60ccd011b0e 0xf1460a4c6f8526 0x31fe0f98b7a98f3))) (q (q (w 0x10b264ec04d0471 0x2546004cb7809a 0x14d43974cd985c2 0x33fe62c8c5699e3) (w 0x118a5f7c0d317dd 0x342626684d5098e 0x1d2438589450be9 0x17cc5d145f58e9e)) (q (w 0x17d62fa857d0bee 0x11b25d1ce0b1151 0x4ec3a6446d847e 0x110c02d4d19826e) (w 0x349e0ac87cc80b7 0x35a23aac2f90ea9 0xac434a4d3b84c2 0x10ba14ec29d056a)))) (q (q (q (w 0xd3419b4d4d952e 0x35ce11f8c109ad7 0x14aa6bbca970851 0x11a42304d8b87f6) (w 0x11a62288ac888c3 0x1bf41c589650669 0xfec28149658e12 0x2a3e5478c629b67)) (q (w 0x8ec11e81e318fd 0x36d609e815698ff 0x372e64589e70019 0x2b6c009847515b1) (w 0xe9c1d4842888eb 0xeac1d384c295b3 0x8fc11c824695b7 0x16542cb8600848f))) (q (q (w 0x382e35583369bab 0x36ca358c6b1183d 0x66c6334c1f8752 0x2f8e1e78be31702) (w 0x2e4a6d9c471138d 0x124c5bb4e0f88e6 0x2986530868296ef 0x38661d483fb09e1)) (q (w 0x2ce2210c3070841 0x25646bd4e1f8162 0x30ee06f8c3a9c43 0x6860ca81a11a39) (w 0x388e1af862914c5 0x2902719c4dd1749 0x38d60d881ab063e 0x169471cc1dd19a1))))) (q (q (q (q (w 0x1cd271dcd8d0b62 0x10c271ec1370276 0x233c1e14e3f8802 0x1c8447a4e419222) (w 0x390e2f38dfc8e43 0x21ba722c3570fe9 0x237c4584ad395a6 0x39262f387ce9c8f)) (q (w 0x39361758e4b8f9a 0x147a727ca8b0059 0x24fc39c8e518242 0x39562f3890c9ca7) (w 0x2e7a72bcc350059 0x2dc49c4e5985e2 0x19045b949399b4a 0x39761338a089cb7))) (q (q (w 0x1f6272fc6ab0545 0xd3c459441d883a 0x382e705878c8fb3 0x1a724ecc9d902a9) (w 0x2ed459a4e6185ea 0x25e44594e63869a 0x39964de838e92f3 0x399e44c85e71135)) (q (w 0xeb2614c1151851 0x1c69443ad834e 0xf540e285aa9a53 0x39a60b7832487ab) (w 0x274a735c1f7032d 0x8dc1674e6d847e 0x8de38586f5071e 0xb8465680e1032d)))) (q (q (q (w 0xb8c13c8a6e9cdf 0x29be0e18c3d05c2 0x12e21d7c313075d 0x10843ff4e718e62) (w 0x57c3f044219b42 0x39ce1468e309b43 0x1f6a73ac2650059 0x276c25d47db822e)) (q (w 0xc641898c8e93b7 0x55449f8d9c8633 0x36761fd89be991f 0x194a1d7c3af1b95) (w 0x194e5b98dd30576 0x32fa6e5c2bb063d 0x383271cc5b11c72 0x1c0c608445388a6))) (q (q (w 0xc0c673866a9c1b 0x39e62c485aa9cef 0x28e20e3c1c707a6 0xffc38d4a3981c2) (w 0x25f273dc42d14aa 0x16ec4b0497d81d2 0x9da2ddc66d0cd6 0x88c0a8406d80da)) (q (w 0x154e0f185528447 0x25861818ce71b11 0x339e001800b01d9 0x20e24880830e1d) (w 0x124624c80770e1d 0x2dca24cc47f1671 0x87c590470f8c8a 0x309c52c4e7d972a))))))) (q (q (q (q (q (q (w 0x3f403b8154984f 0x32c38d40778166 0xc446444e7f81a2 0x179c4904317862e) (w 0x197a741c9271d03 0x2eee38389451776 0x3222742c2ed1105 0x7345604e878602)) (q (w 0x3a26299851a839b 0x13a745c12b1151 0x2bda02dc42d00b6 0x357e6af862913c2) (w 0x14cc455853d1b41 0x3a364f784b89b43 0x55a747c1c30b55 0x113473e4cbb9976))) (q (q (w 0x2bde3148af69d23 0x20aa749c07108b5 0x1dc274ac0e501be 0x1dc274bc27f0226) (w 0x275c25c4e9984fe 0x3a7639881d89d37 0x206274fc4650a45 0x1ce429146918d22)) (q (w 0x1d8656c87608e73 0xc7618e831516f5 0x152626d87410a91 0x1d0608a87391081) (w 0x9d456cccb7009d 0x8f40164ea187fe 0x3a962d88dda9d47 0x3a9e3df80bd10dd)))) (q (q (q (w 0x81e1078207066d 0x280a107c9bd15a5 0x9fc1684a0384fe 0x3aa64cc802c95a7) (w 0x199a755cadb1179 0x166422b4ead8c8a 0x11411c4eaf972a 0x28642c48b6a9d63)) (q (w 0x1c3c7574a198b7a 0x32940164b6b96e6 0x176c05d88389d5f 0x351c008800d000e) (w 0x191c54b8e7d172a 0x16c46ed8a190b32 0x1faa003cb730e1e 0x1c3e45588930f42))) (q (q (w 0x20e66108c8f1121 0x24e22ccc599160d 0x22ac43c87c9146a 0x308629a880a960f) (w 0x274a6edc0031c7d 0x2aac19c4eb3816e 0xfe438f81f09557 0x80c021840707f3)) (q (w 0xce419a8e510a46 0x1da43b386ab0e7a 0x15e2021c1210c2a 0xdac6fd42038a66) (w 0x349615b8d248e3f 0x19b26fdc3131c11 0xe6a6e5c6671b96 0x31943b64e098626))))) (q (q (q (q (w 0xfec4da4c658376 0x26d6225842d085e 0x1482728c6730041 0x37746f64eb58a6a) (w 0x17ec11d4eb78dae 0x27042d98d709d73 0x2f060eb8bc09d77 0xd14404813b1341)) (q (w 0x229c11f82331d66 0x349418982af1936 0x3ada4d0c1b5035a 0x1f12535cddd14d6) (w 0x19a453583151342 0x16c42d285a30056 0xaec53547c591d6 0x29ae54b8c389343))) (q (q (w 0x1f144d08dd3094e 0x238c43a88bd0042 0x239c47585b11ca2 0x9e41a847c58c5e) (w 0x37242d68345197e 0x27244a28cbd0cb6 0x1f9c38187070e3e 0x229c4f489af071e)) (q (w 0x8e411f826104ca 0x21d445e867911ba 0x1954010862f11ce 0x16b465f435191da) (w 0xe3c38389450cb6 0x99411988a713d2 0x239c45e8021047e 0x8ea38fc6550c5e)))) (q (q (q (w 0x19e43f3cc370b3e 0x239c64d81f710eb 0x1c7c01081f30c5e 0x23a43e28d2f06a2) (w 0x25221a8c5891ca2 0x181c300823f0b5a 0x362442e8dd28c5f 0xd61a880348e3f)) (q (w 0xd21a8c56d095d 0x1ba2010c0210cee 0x170c29040358e26 0x172411c46e98d0e) (w 0xc461888a008b93 0x1c4e26784d30e31 0x1c6638187731659 0x4aa3e2c4f11595))) (q (q (w 0x217626b857d13de 0x3ad245ec34d151d 0xab453948dd822e 0x3f40ea80170412) (w 0x75607f838f00ee 0xe2c125824f1cc1 0x10e44184209871a 0x76447b424f886a)) (q (w 0xab63378671124e 0x30f414481c318fd 0xe2a471c9eb1222 0x244463f41d583aa) (w 0x34b2476c8e305ae 0x6a447182d70cee 0xc346fe42d791da 0x23b216bc2d70606)))))) (q (q (q (q (q (w 0x352a16bc2d7035a 0x244411d82db037e 0xb5c33b858903e6 0x1cd216bc1c31446) (w 0x1b1a074c0e101d2 0x14f43f746c788ca 0x375c40548e3924a 0x2222476c1d90972)) (q (w 0x22a24a4c89f05da 0x48444d49a199aa 0x17fc64e49e991ee 0x2a3e5098c3115ba) (w 0x1be43c28bed0665 0x2fb611c8a4e965b 0x31fe171839b13e9 0x366c696c9b913f5))) (q (q (w 0x9843b64d2f84fe 0x37264eb8d7a8edb 0x394605e8ddd8972 0x2f442e4e6189ba) (w 0x224444987bd113a 0x1c0c2be8aa29d6b 0x2a8e37989c9134a 0x12e425d848f08dd)) (q (w 0x3ade4b488e8891f 0x374a75ec349033d 0xbb43e8892d1812 0x234c48a82e305d6) (w 0x2c40638eb69d7f 0xf145924ec1922a 0x26e124809a9d87 0x28ca762c25b01e5)))) (q (q (q (w 0x666149819905b2 0x2162763c9570405 0x1e4242cc38d135a 0xb6473c479189ae) (w 0x6660cc82950052 0x3b24d6ce8b114d 0x1c7a745cc051812 0xb5414a82890ce6)) (q (w 0x10bc2c08a44852b 0x1c7e4b5890285ab 0xb644af8295148d 0x128424441998332) (w 0x22cc6c0838c852b 0x2c1414a866a85b3 0x37e627e8df88913 0x35ba764c58918cd))) (q (q (w 0x66414480f3061a 0x35be1328d128513 0x20e2765c72f11ed 0x14cc7294ecd8162) (w 0x13545dc4ecf88ca 0x6bc68a8e7c9da3 0x381e1818e069a2b 0x1432769cea5119d)) (q (w 0x2c842538a4308ae 0x115e6898d891ba6 0x135c521c0bd0971 0x7cc18c839a9dab) (w 0x172276bc2391a86 0x30da76ccd4319e6 0x2440cb4edb8cf2 0x316451181c713d6))))) (q (q (q (q (w 0x2ad41a24edd82ae 0x3b860248a229dbf 0x35760828d5d05a9 0x3b8e01783091879) (w 0x357465b816b1a61 0xb5401483cf032e 0xfbc5198105047a 0x23473b82b50cd2)) (q (w 0xc240e18cd319da 0x334a676c263005e 0x95c6768e730386 0x19547718a0904ba) (w 0x10c212ec02f0612 0x167c16a496d92da 0x2cd40b5881485ab 0x33b63f889031136))) (q (q (w 0x291a696cd2d1669 0x5ac6b1425d84ba 0x35764b683c29a63 0xb7c0468a3d1b11) (w 0x974017830919a6 0x36243248a6a947b 0x29042f685b11da6 0x21846a74a6b8612)) (q (w 0x38c26b1c2dd004e 0x19545fb8d6310c2 0x2af25fbc3091482 0xc245208bf704d2) (w 0x97451e802f14d6 0x1840298dbc947b 0x9ac668802e80a7 0xba135c25d147a)))) (q (q (q (w 0x97612e826b1732 0x290461682891ad9 0x291c12e802f0612 0x6660cc82de84d7) (w 0x97251ec30919a6 0x4142ce4a6b8cee 0x36244168c251a62 0x28042c481fb163a)) (q (w 0x29ac2878d4f06c2 0xe0414481bd05ba 0xc245208b99147a 0x37520dec26b04ba) (w 0x6f401741fb889a 0x120407084ca805f 0x9846f641bd879e 0x6660cc82da84bb))) (q (q (w 0x2fba135c5970f6d 0x111c56a428981ae 0xe061808b0e8613 0x3452265c1f51325) (w 0x2b6c5c0450f9d4a 0x13f627e8eac8b3b 0x2daa3dbc6731c71 0x344c04d4a3d9d4a)) (q (w 0x17966ea85e48137 0x34a22a5c54f0a95 0x63c3704a6b8366 0x16ee1d585ba831f) (w 0x3982370c58d1781 0x54c0294ad585e2 0x20e1d1808280a7 0x1182476c4b111d9))))))))) (q (q (q (q (q (q (q (q (w 0x3a9462644618746 0x1ede75287b695b7 0x824eac00f13a9 0x16c464d4b0f96c2) (w 0x2dae26a8ca0963b 0x156a556caad0ffd 0x10b25c0c039003a 0x1faa07dc93301f6)) (q (w 0x104c40c4bc1822e 0x174c5fd4bef9016 0x2c764308b1c8ba7 0x16ea5fbcab51401) (w 0x30b6005800f1d16 0x135c71685330f8d 0x3136258857d0af6 0xb2669ce0b0d0d))) (q (q (w 0x9ac11c4d158c76 0x2d960ee8b6484d7 0x21b2694caad1031 0xbb449449499292) (w 0x2bd2698c8811166 0xd3c49c4d4f85da 0xb6c0f2861c9ac7 0x6e40d38d7d1ad2)) (q (w 0x18763c381508373 0x28a43ef835f1141 0x35a61308ec48f0f 0x32da4adc34f12b5) (w 0x4e44154d7d889a 0x83c3954dbd827a 0x27542bd8c050e9e 0x22a42c481b50a66)))) (q (q (q (w 0x1341ff8a8f047a 0x37c56e886f1056 0x229406a80e5130e 0xb40ab80b1115e) (w 0x56408283508e57 0x29ac63d86430152 0x119455b8a23116a 0x146c265804d08ba)) (q (w 0xb445783f30802 0x22da1a8c517114e 0x133426a88b51736 0xf1425d84b908ca) (w 0x277c4d983510862 0x15cc299857b0e8a 0xd4645380b10cfa 0x1efc45b81031ba5))) (q (q (w 0x190e26684d709aa 0x83c33c8c0f059d 0x368c621882a93ab 0x368c56d89d49b47) (w 0x10c41ff8d2310de 0x2c943a783c50dea 0xd4445486430afa 0x2a5c221872b114e)) (q (w 0x55c05885e71166 0xb421988af114a 0x190e33a848686a3 0x2b5c395c6791515) (w 0x275409f8dd093ab 0x10b460f8aca93ab 0x18a4226854b116e 0x1bbc2f38b2d1166))))) (q (q (q (q (w 0x22e413f835705a2 0x1f8433a8671116a 0x2c445788a502be 0x21bc6de88b102ae) (w 0xf147384ad79112 0xd44168842f0de6 0x19c445a88b904fe 0x55c05882250cea)) (q (w 0x222456b88ab09ae 0x229c39581b50cf2 0x2b9c3df88b110de 0x36f44158da3153a) (w 0x113446f49d593aa 0x2b6e09e89d495af 0x22e41a88ad71155 0x275456486711162))) (q (q (w 0x12ea4eac22515b6 0x2d7a56bc2d113ae 0x1f8445588691746 0x2b5c753815902ca) (w 0x168461888a708ca 0xf1421981b50b3e 0x22a4218842d047a 0x2b6e45a886f04fe)) (q (w 0x1e62573c10502ad 0x823ccc4a50492 0x1c52231c463005e 0x8040c7471584c2) (w 0x63e19a8333007e 0x8063da82fb1031 0x3e25afc0e71acd 0xf246a640f987ba)))) (q (q (q (w 0x96412f8c948793 0x97e1ab84de84b3 0x158c29687d71a02 0x200440388110b06) (w 0x180434685e487bb 0x2e8e58d87d689bf 0x333c64a4c1f9006 0x381c2d8850f0f32)) (q (w 0x333e4038811143e 0x12ae2d887990955 0x201c4e08ccf143e 0xbec60f4ccf9022) (w 0x26ba6a6c8030f6a 0x30f43ca802d048a 0xbc40180db02f6 0x161c01a82829acf))) (q (q (w 0x146c30780810b96 0x11945f788c70a3e 0x202201ac8191016 0xb8c17a80351ace) (w 0x29744d982c51016 0xd7c40c86ff0f06 0x35341c5802f1006 0x29e437f878d0e16)) (q (w 0x1f5c017880306be 0x330201ac8191036 0x1dbc5048d6d051a 0x205c4098a1f05c6) (w 0x27042af8ccf006a 0x14b4408880715be 0x19dc3ed88008103 0x1e1434385c30b8a)))))) (q (q (q (q (q (w 0x204c0408c1f0e0a 0xd7c6678035102e 0x202c296802f1006 0x1f5c4e0881b15be) (w 0xd640888070abe 0x1bdc4d9878507b9 0x287c2268b828103 0x1c0c04087048507)) (q (w 0xf0c2528b1b0cee 0x11345d78d290506 0x206c2af87d71016 0x204c1c28a1f1382) (w 0x20444038adf006a 0xb41328d408103 0x270422685e50bd6 0x200c4098811100e))) (q (q (w 0x120a040ca1f0102 0x127c2ef89c7137e 0x26dc55d428395be 0x5f42328b4685eb) (w 0x200c1418b931012 0x29e432e838b099a 0x2b7c40580350ffe 0x1e244a2878d0e16)) (q (w 0x206429688170dfe 0x206c50f80810956 0xa0e40888071382 0x34a4178817d0f69) (w 0x1ff21eec8190ffe 0x17444d1458784ca 0x177e30486070b5a 0x177a2f2c4650ff5)))) (q (q (q (w 0xd7c401857f0b0e 0x206453c83dd0506 0x20440b8a1f0956 0x270440d852d006a) (w 0x2044403855f0fae 0x2061878dd8806b 0x13fa141c447085d 0x22343e18eab05c6)) (q (w 0x19cc625846710e6 0x1f94337871b1c4e 0x3c00988c10366 0x15942a789c10012) (w 0x5d41bd40098a5a 0xe4c15b867304ee 0xdee0f286630d2a 0x115467d8c8b04ed))) (q (q (w 0x160c0f285950366 0x241bd84671bf2 0x16dc2d881e50b2a 0x6ce22085828013) (w 0x69c1f68c2f19b9 0x10844e2437b835e 0x22221c9c20f1cca 0xf760b28e6515b6)) (q (w 0x11060c084210c39 0x11040b88ecd0215 0x21fc55289228883 0x1e8445944ff9162) (w 0x13fc2f387f11a62 0x1bc4381839302e2 0x287c22086cb126a 0x137415643939cce))))) (q (q (q (q (w 0x1f32156c7cf1252 0x3a0443f892315aa 0x1c0c4ef82ad0bce 0x399c1c9816507ba) (w 0x6d401083210062 0x95c65e83c5084e 0x291c4b385a51726 0xeec25084fd095a)) (q (w 0x6bc0d381ad047e 0x19c43398213043a 0xdec038866f0b12 0x87c34a85830366) (w 0x160c0d789c70436 0xbc4cc8272855b 0x1a540d9837b055a 0x160c038866f0b12))) (q (q (w 0x160c226821b043e 0x179c46541b398b2 0x28f42db8e410786 0x6cc2b0855d035e) (w 0x1a2c333421f843e 0x18ba0d9c1b3043e 0x34043ef421f85da 0x9ce6c38891022a)) (q (w 0x374a156cbb102a9 0x137438c437b8a0e 0x35ec4328aba8727 0x1b2c37886c90df2) (w 0x11066fb887687bb 0x1ed22a7ccf30059 0xb22aec81909ba 0xf3c510455f93e6)))) (q (q (q (w 0x161e07780968aff 0x277c4e48569096d 0x331420f8b208ad3 0x18762708e168bbf) (w 0x198e43c87711019 0xb3a333c3e10921 0x364415468b8462 0x9d40ab40d9819e)) (q (w 0x1f961808c968f87 0x320466281dd1b19 0x2196090852283bb 0xb2460c02f1605) (w 0xbc41588c115da 0x231e1808e109183 0x23040e3c677038d 0x12ca460c02f1056))) (q (q (w 0x104c3d849a389aa 0x352a209c7a50f5e 0x165416f82e103ce 0x26de33b858885c3) (w 0xc0e081c71515 0x27a458687ce8383 0x16c44a949c5902a 0x27cc0e08a4693e7)) (q (w 0x2bd449b893e93e7 0x3a7c4b184ba926f 0x27da56dc465147b 0xc5764b4787e6) (w 0xff402a8ad895db 0x179c3f7405584ea 0x2ebe37b833295b3 0x3472574c1a915d1))))))) (q (q (q (q (q (q (w 0x17020f3c5a503ce 0x170639989df0e16 0x1d0e06e80e30e85 0x17c62f885f717f1) (w 0x33724d3c9a715e9 0x7245098cf3151e 0x22c25d8c0e51862 0x32025fcc7a904a6)) (q (w 0x30c260fcabd1a8e 0xf4230bc3cf0c2e 0xf4663381c9004e 0x284c54b82491c1d) (w 0x16f44a1866c985f 0x250e09481568b7b 0x3572625c3cf12d9 0x1fba660c3cf18e6))) (q (q (w 0x26f435f4ccf90d2 0x358469146bf910a 0x15da67dc1c31466 0x5941b24d0189ae) (w 0x351e1cb8d429a47 0xb1a6a6c2650b91 0x6d463342c789ce 0x35861e78c369abb)) (q (w 0x145c2e48a370fcd 0x2a7c11c4d678cfa 0x359c7008bf70476 0x30da54fc67d1402) (w 0x8e40fa85170b3e 0x2a2c54f8d130632 0x344c18c823903ea 0x54254fca9f1ace)))) (q (q (q (w 0x1c426c3cae51d62 0x179c4944a6794ce 0x248c53382651b47 0x27441684a678e22) (w 0x55c0da80b1071a 0x288c4424dd5847a 0x8e440c823f1baa 0x1c440f48a67116e)) (q (w 0x227c1978331021a 0x55402f8192865f 0xcc676088828327 0x2482388c1370e35) (w 0xf4c38d4a678bd6 0x3766178892c9bab 0x219a6fbc673125d 0x1ac07f486794ce))) (q (q (w 0xbec2738c2680d7 0x309e05288e894cf 0x3a32705c4e70be9 0x23e461b8203078a) (w 0x33ac05886791bee 0x15cc0728e0f91d2 0xa1462e4e179cfe 0x37c70742858476)) (q (w 0x385c38d85731cfe 0x383e6e9892c98bb 0x22d417182ed020a 0x2a3c13282cf18f6) (w 0x33ec49386f51106 0x23e410185e70e9e 0x19e42c48921125e 0x8e44af81b50ce6))))) (q (q (q (q (w 0x385e43381f70162 0x31ec26a81031c1d 0x33ec4938a8f11d2 0x24842c484cd0bce) (w 0x317662e8e1710ce 0x288c493861701e9 0x24842c488670bce 0x2c001823919f7)) (q (w 0x317662e886703ee 0x1d3a707c38d1169 0x220c54182ed046e 0x1f4406780cd11d2) (w 0x14cc5c5892d15fa 0x132449788f9116a 0xd143398679068e 0x1c6c60d876d0116))) (q (q (w 0x234c2f38cbd124e 0x8de49080b110ce 0x30da264c2651acd 0x1d144ef84b9078a) (w 0x326a57ec4d51506 0x16c46408d678466 0x14cc4748afd125a 0x24bc33c88f91ac2)) (q (w 0x2c42f389270ce6 0x8dc0f989210b12 0x249a11bcc5d10ce 0x179c35685a70bfe) (w 0x9c01489210b12 0x31ea22cc86708b2 0x288c493861702ca 0x24142f3823919f6)))) (q (q (q (w 0x2c4908589046e 0x1e5a62ec86703ee 0x144267dc42d0b3e 0x105c2d88537020a) (w 0x10b42008797077e 0x3584493844d0682 0x241446989150bce 0x19cc62e8921046e)) (q (w 0x2e040aa42378cf2 0x116411b4b8191a2 0x317617882ce846f 0x32242f3825d124d) (w 0x385e43381f31242 0x249c12e825b1911 0x389e43389210bce 0x1bf43668ec11669))) (q (q (w 0x7a40e183371106 0xd5c43382390476 0x24bc3f988170226 0xcc459a4e31913a) (w 0x1c0c0f489351446 0xd5c433838d16f2 0x3a0a198c23f0226 0xcc445a8e3984ca)) (q (w 0x205c49788671c62 0x1d7a198c89d0fe6 0x17140f885d90dc6 0x1a1c102803700a2) (w 0x33ec21741f1829a 0x151c482844d0bb3 0x7c2371c7f3125e 0xe3438286c10f0a)))))) (q (q (q (q (q (w 0x8940f48239047e 0x15ec577890483e3 0x53434380690ba2 0x8fc36189a50f06) (w 0xcdc45e86fd0dee 0x249c433835703e2 0x10b467e8e0480d3 0x219c61a826708a2)) (q (w 0xbb426a849483e3 0x308c06a892d11d2 0xe143f989050316 0x11346a08d708d87) (w 0x5943e88e6d0ebf 0x2c40e188830d86 0x1eb4034810d02ae 0x1fcc0da86e303e2))) (q (q (w 0x219c198892f113a 0x151c4dd4069924e 0x35f465b89050866 0x8ec11e823f1516) (w 0x1fcc497889d00d2 0xb3a034c92710ce 0x174437a8cc51bb2 0x24bc2bd8bfb0e9e)) (q (w 0x1b0e42f842e83e3 0x7c405880bd1d6d 0x220c48a86c30866 0x99411d81b5005e) (w 0x24143e886e310ce 0x9940b581630476 0x1fcc44e8069116a 0x1a6493833110ce)))) (q (q (q (w 0x7c611f82651c1d 0x81401b805107f1 0x28340a683370a42 0x1a201bc6c10df2) (w 0x137452140519d02 0x53618a82c280d3 0x241453b84e70c65 0xc5c49687d102ee)) (q (w 0xbc50088830632 0xd3c1ab88b50fe6 0x25143a28337068e 0x1b2436589350df2) (w 0x142102c867122a 0xc5e33e832b02ee 0x6c02e80b314e5 0x1eb40aa8bb30496))) (q (q (w 0x5c40ba88170fa2 0x2344421805102be 0x24b2059c32b1226 0x220c75f82ed0bbe) (w 0x74c05943319412 0x1bdc36687030716 0x2de41a783370dfa 0x2ce33e8317116a)) (q (w 0x219a18bcec102a9 0x331419243f99c72 0x6b41b8816f0432 0x57440b4633805e) (w 0x6ec3198205062e 0x220c433823b0472 0x3a0449383f9005e 0x81633e832b00a2))))) (q (q (q (q (w 0x33140e18e851259 0x3afa319c8670432 0x11475088830886 0x1b0643381fd0386) (w 0x101410685c30b1d 0x14cc155857b0d0e 0x10161c581d31676 0x18cc20286c111f1)) (q (w 0x8ec11c8e830bda 0x269438187830716 0xcdc37e86f70e7a 0x22d45bc834f047e) (w 0x210c0598905040a 0xe2a059c32b10ce 0x25a2102c8670662 0x139c47487d101aa))) (q (q (w 0x1b0c219857d09aa 0x245418b823b102e 0x220c4d286cd10ce 0x2e644968331805e) (w 0x219a102c205116a 0x33f421641f183e2 0x241422682390c0e 0x1bdc38181f1040a)) (q (w 0x24bc19583370dfa 0x219a102c8670166 0x37cc43344058ebe 0x23a462f8be28c67) (w 0x8e449684d5194e 0x133443388d3000e 0x18cc219857d0d83 0x10164d28405120a)))) (q (q (q (w 0x1f4442fc0bd11d1 0xb3c058815912d2 0x220c18b8ebf102e 0x110c11d81b50386) (w 0x22f643389150c66 0x23a40538d8717c5 0x24b427384d50fa2 0x159c2be84cd000e)) (q (w 0x112454b8ca7120a 0x234c48a8433089a 0x290e6f980a790ce 0x1bcc45e89350e8a) (w 0xd1c4338a2b080a 0x29c6f8857a880b 0x29e22689050866 0x58c0da85ad1b3d))) (q (q (w 0x1b0440b823b0cbe 0xb8c0178883062e 0x1bcc3bd85891402 0x24b422689050662) (w 0x23e2198c8671732 0x1d1405386c18ce2 0x22d43198331126a 0x1a52053c347080a)) (q (w 0x112454b85670c96 0x322446989150bfa 0xcc6433826104b6 0x35b4496821f1105) (w 0x189c15d8647056a 0x159a10fc8670d2a 0x234c48a821f1586 0x96c6448265116a)))))))) (q (q (q (q (q (q (q (w 0x1f4210fc86704c2 0x56448283c51daa 0xc5c40b815f085e 0xe3c381893513be) (w 0x30c444188e91d7e 0x17ec2ed85891332 0x22d45158331043e 0xd1c053823f04ca)) (q (w 0x24bc1958867040a 0x2ce74180a78166 0xb32102c30f05b9 0x8e4433421f9702) (w 0x30f41858e8685bb 0x2e406387d11106 0x37a2185c8670162 0xc546e9433185da))) (q (q (w 0x133467584d5125a 0xabc4f544058ae6 0x192e0698c3c8bfb 0x22f6218804d186d) (w 0x1b823aec5b10eb9 0x70c60b4a7387be 0x329c24c871a9587 0x1b043714aef90ce)) (q (w 0x28ac20289c3175a 0x99430b88b511d2 0x179c7138927047a 0x219c0a285891242) (w 0x274a360c32b047e 0x220c30b88b510be 0x8f45118265036a 0x162449085e7124e)))) (q (q (q (w 0x2cea371c23f10ce 0x1f4239bcc110e6e 0x1fcc0ac86e38dc6 0x2ce05981e90d82) (w 0x4fc09b8dd5186d 0x1b0611b89fd02ae 0x1fcc0ac8d7918f5 0x4340ab8a8f022e)) (q (w 0x219c360889d0166 0x24842f389270b12 0x10cc761843090bf 0x217c47c8e7b07fe) (w 0x1c6c54788e9080a 0x179c4938e270b12 0x55c22c80b11242 0x1b0444e80b3021a))) (q (q (w 0x2a24371445990ce 0x55c22c800b0196 0x1b0444e80b3021a 0x23e433880508167) (w 0xcac0538459822e 0x1fcc433823903d2 0x1b8e38881568d83 0x1c464338237146e)) (q (w 0x2bd41a38a43125d 0x27244d287030716 0x22d417582cf0de6 0x1b040868a9b02ba) (w 0x220c388889d014e 0x179c65381c3124e 0x7a411d81b51242 0x1f4405988670472))))) (q (q (q (q (w 0x1c4611b81568d83 0x4dc38d8deb0475 0x219c51b8711027e 0x7a405347118166) (w 0x24842f38239124e 0x1c4444e80b310ce 0x1fcc388889d08b2 0x3d2059c6c102b2)) (q (w 0x8ec02681c315ba 0xfc222ccca70016 0x5442ac81050202 0x7f404f8215042e) (w 0x1fcc47c84590e36 0x227405381130242 0x205c4698915046e 0x249c4338ca70166))) (q (q (w 0x4060f489210bce 0x54447c8bdd0ab1 0x85410c82170242 0x245444e81fd014e) (w 0x2bf210bc1e911a6 0x24b429988e9018e 0x1d7444188f91ac2 0x19cc4f58679125e)) (q (w 0x27c10b8e17051e 0x179c49380b3102e 0x329c38d81011242 0x216c474421790ce) (w 0x205c47c8d61022a 0x2da476843f18166 0x2bbc47480c7080a 0x11742a3892d07e2)))) (q (q (q (w 0x25c497875d1106 0xa3c050867313d6 0x249c05988171c2e 0x1c6c08089210bce) (w 0x85c3f98867194e 0x227408980a68143 0x205c10b87f30142 0x24842f389270166)) (q (w 0x101459240a183d2 0x220c47483c51d82 0x70c4b484330862 0x8ec65b804d165e) (w 0x245408080a10016 0x2cc40b886711a6 0x28649085e7124e 0x10cc2188c7911d1))) (q (q (w 0x32dc026845912d2 0x2cc40b8867122a 0x428b86da8203 0x321400f805d117a) (w 0x1d1474789df1106 0x15f424687ad078a 0x10cc54b8451182a 0x234c48a88d11086)) (q (w 0x179c493858910ce 0x605988171242 0x24842f38633124d 0x1cc2b98ceb0002) (w 0x329c3e881010e36 0x2c472c400190ce 0x13344968aef1106 0x2f8c59e8d611d1e)))))) (q (q (q (q (q (w 0x40400088e9079e 0x162446980a10fa2 0x179c4938867194e 0x80a000c2dd1242) (w 0x385c47c892f080a 0x29c44e81410ce6 0x302c47482dd03d2 0x220c18b89350e8a)) (q (w 0x1c6c045809113d6 0x4344338ae5194e 0x249c05988170002 0x2e22000c9210bce) (w 0x220c3b5819f00be 0x1c2c1c782e3187a 0x80c4e1874f06ba 0x205c48988d11086))) (q (q (w 0x389c150823f0166 0x99c3d68265116a 0x219c49085e7124e 0x309a050c5330002) (w 0x471384cd080a 0x29e49085e7124e 0x24d43bc87451799 0x28449741018d96)) (q (w 0x55433c867311f2 0x25a4474830b0202 0x205c48a8237014e 0x471381ad0166) (w 0x14fc127857c8143 0xd3c38489c3134a 0x19c449740a79822 0x24fc0c988f9014e)))) (q (q (q (w 0x244c46888430202 0x1eb413288b5047e 0x28444e886704ce 0x24842f38927080a) (w 0x471381ad0616 0x23a2050c0b3102e 0x249c05080a78c2e 0x42c489210bce)) (q (w 0x3a0c2c480a68003 0x6cc3a980088143 0x30c447084f3085e 0x2b2a004c589079e) (w 0x448280a11d76 0x29e741891511a6 0x29c27885811439 0x241446989151d06))) (q (q (w 0x29e05088e90002 0x16043038419137d 0x284469891509e2 0x2b2c4748001120a) (w 0x19ea059c001120a 0xf0c24f84c7046e 0x152c20e809b079a 0x241446989150166)) (q (w 0x29c05088e90002 0x1d7c49340a19d06 0x219c00089050bce 0x5c43f940a79242) (w 0x44828935166a 0x8dc4fe86e28167 0x85e1fc80a68367 0x2f43e18edd1105))))) (q (q (q (q (w 0x277c26684b90162 0x318c4e087031596 0xf2c0d9889d00a2 0x11342178a55078a) (w 0x234c48a85e7124e 0x8fc49080a110ce 0x1fcc10b88b5014e 0x24140b287d102be)) (q (w 0xd7c6fb40518002 0x6ce3f98217116a 0x43c0888729091d 0x10bc0aa8841078a) (w 0x1c0c02f893513be 0x210c3f981b3071a 0x85c45a823f11a2 0xc2c0008905089a))) (q (q (w 0x205c0508e27035a 0x249c13387ad00a2 0x29c43389210bce 0x24d44e4821e821f) (w 0x3acc175838f0e06 0xcac08781710fa2 0x22d411f8001120a 0x6b418582a1042e)) (q (w 0x205c05080a71c4e 0x35f4545410f80a2 0x44675981b5047a 0x5c43818a2b03e1) (w 0x227408887d10166 0x219c0008905021e 0x249c10b88b5047e 0x6b418589210bce)))) (q (q (q (w 0x205c05080a71c4e 0x38cc3e8405180a2 0x1c6c6c2838105c6 0x25842fd892d144e) (w 0x220c0e189990da2 0x389c493844d00a2 0x219c00089050bce 0x29c49085890142)) (q (w 0x37ca000c217116a 0x25c4454405184ca 0x19542f3899a8143 0xbc2c488b1058a) (w 0x29c6998d1c814f 0x2ddc11d8a8b009a 0x214c2c489990386 0x22e2053c33f005e))) (q (q (w 0x19cc33c84dd0142 0xc0445388b70f7e 0x7dc64c8e6f0606 0x286171802f114a) (w 0x7f40d180cd15e1 0x13469940b3805e 0x22940f380b30476 0xa424980a11332)) (q (w 0xf1405389eb1ada 0x70c00085891d1e 0x8ea050c02f10a6 0x70c45783031c22) (w 0x16240538d6d0926 0x288c050802f10a6 0x35a2050c02f10a6 0x29e6b68a09051a))))))) (q (q (q (q (w 0x35f421983c51a1d 0x229c26e842d0862 0x13405887bf15ba 0x43e33b8a8a8167) (w 0x44601781e30fc9 0x4440d9c0a711bd 0x84c45888af01da 0x43c00580030476)) (q (w 0x214c51181c30142 0x22bc0d94111805e 0xbc42980a11162 0x78c05982768367) (w 0x84c08880d30366 0x70c050810f0476 0x44601788531446 0x2844f58b651a09))) (q (q (w 0x214c0e1823b1446 0x381c13b41b3805e 0x6fa0f3c02f192e 0x44445b81e70372) (w 0x28408780030366 0x70c11d8a230426 0x15fa087c02f10a6 0x4460e1823b03ca)) (q (w 0x22dc4f580b31cdd 0x9dc0f3828d1522 0x84c0878111192e 0x70c4528a230476) (w 0x2ce050802f10a6 0x22c4429826711bd 0x214c50480b3005e 0x21841be40b3805e)))) (q (q (w 0x1f2c275843e821f 0x2d5c08b89ce8223 0xf220d9c34f0a7a 0x33d464d41b98776) (w 0x79e01782651c02 0x1f320f8c70b1cc9 0x282c72542138bce 0x13346e58ce0842f)) (w 0x43f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(3,139104932995288),(4,9335142504363353366705),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,14362787926),(17,12619041168280206852168),(22,1425454),(23,1581239),(25,136903694557337),(26,1013431425616298014),(27,69288159443515199456957111334787563537),(29,914332990683046054),(30,11843327642267988451354),(32,2332739577028116335812482997698594),(33,2332739577330310856679650824142879),(40,132505111371951),(41,74961296707196870690463775),(42,114362967793803),(43,66497856833785376934101131),(45,596748156035889490339682189451),(50,19948973277228446670471174),(52,12618117929805699014681),(53,693273021356469244245145993233),(54,72543260780689007853240461),(58,2535548817783202240660741470543901),(59,86448526675474818955157523),(61,7159938205905548295122350609023005),(62,1080987070703943824),(63,14564114486),(64,1121530462734835865),(65,2028471242300489109506482273075206),(68,29319808793399880902377501),(77,1085489020795371696),(80,133053188407342),(82,14497276054),(83,8966203112689713471663),(86,16309428425),(89,12281446446),(90,1441218405574606903),(93,16711958729),(95,117570471175457090184601610),(97,132506721984657),(108,7932964726946336424000),(116,8855405529915917942896),(119,963870386419859607),(121,1026919683100868776),(123,125358889926854),(124,3166841946426044148030950735741819418986127386),(125,1067478470241108162),(128,1292586425275572246),(131,73752481730198266766049433),(135,76171514199743421360849076),(136,1013429227599626264),(145,136905573720233),(146,1825580289944514897476308764278790),(149,12618090910408166268950),(154,707150362641645626),(165,37782510941179011878084630),(166,75264635128894884081246356),(199,52174349017582079009859655311515041832),(200,2028404386284037923462673126735878),(201,963203791195364248658964037649),(202,873790146729820294),(203,873792345753075846),(204,1121499123901980838),(205,124804368777350),(207,14905419600110310195234),(208,74962256271182567629209734),(209,873793445264703622),(210,873797843311214726),(217,596749967690269139898234003485),(219,1324083581899038726),(220,1085492868951908546),(222,133605092679827),(223,124257096310953),(224,12282355847),(227,12550856839),(228,1017931725500956806),(230,1012672734756945604285275889698),(234,29233222134314316329596799643072931737703702249482),(236,12618090910408166268998),(238,9187564045975093166254),(243,76171477306277264442646680),(248,15975997360605818789936),(252,102266259734699),(253,16175112417),(254,102266125508746),(256,9150296712868308394014),(257,1585335794821455960),(258,1121496924475826326),(259,1414190210337841178),(260,960738189015586725194300145681),(261,102815008710679),(263,1116998272919207993),(264,9150404801458388541468),(265,10201473048),(267,123709487775768),(271,574471885158684338592804446295),(272,824246153117777944),(273,71636972226331059042861204),(276,11811561511),(278,86742604520875811462660118),(279,4612095881731566329887),(291,1080957378721488945),(292,1026942225639678146),(294,123616834470152191827386402),(295,117269494288329120636485649),(298,2271877479334687806636249575604240),(300,6641625099887354978334),(302,16174669993),(303,63145348290970494991996903881921765402),(309,1067452079545901224),(310,16174997654),(312,16175079495),(313,8043618172539943247899),(314,13959913611),(321,15101141190),(322,8892339546062943649944),(323,11289920815357093109778),(324,824242854582894622),(328,127558516859049),(330,1103514964244193426),(332,1089973376620331187),(333,1089971177462849682),(334,76473487377727441545355410),(335,1089973376620322962),(337,52174511276858908223245567086349860904),(340,6715331001493094449206),(341,14020966716625669070901),(342,3394610782210705539094),(355,37783396443450693088903193),(356,576930535424586147048366473271),(361,1116998273120755879),(362,1080992018237546640),(363,1080966727188471920),(364,96723363809152957745594416),(368,8597025012095827361942),(378,12802558334100885135386),(383,708174245916458614943049252976),(386,1139543209829400749),(387,711652309847171095),(388,1843401),(392,8892199941622327533721),(396,75264044855604722401665196),(398,9187505471138766872729),(401,1116998273120780440),(403,1116994424628682904),(407,9150422796064212107291),(408,36573216069575573567225887),(416,138554640179401),(424,4239499024198768194495532822429742),(434,9150548933144977547322),(440,869295894897729693),(442,26106216547),(443,37783396492985339442855992),(445,1121528813467402393),(447,1135012671898730652),(449,36574286156395326885986360),(456,119861331779735),(457,124528251687765581784162329),(470,138554639777961),(471,616563056305790223440495837323),(472,14794739153262386675778),(476,1008925627905581208),(478,8117553800061904306330),(480,1135044011536949417),(483,179225227747334),(488,1026944974284308654),(490,124259243778183),(491,503638508511097502809284319162434658304034),(494,710635919714376543991970873366),(498,1089990971021205705),(500,9150454359204419666040),(507,12765628834200420605963),(512,119860459298954),(519,1085473625216540847),(521,7505115550092362133623752429551632),(522,119860392149130),(526,132505983885488),(528,963870386419859479),(529,123709823778905),(530,1135039612819472525),(533,130306088214726),(542,277328795487568756363026300994),(544,8043618185727237677083),(546,981899631020613770),(549,1026937277300359313),(553,1139547611097473229),(554,8412728724089973784721),(555,75264524565531179363991704),(556,6494042137899400618123),(560,2332724718724998253256490438705158),(561,14362820694),(563,1139547609419415733),(564,132505849176203),(565,55314813170795068648808479),(566,13024189478963041935386),(567,12470512453668838203410),(570,8412728725738905321619),(577,1089990970954121427),(578,981902380739747986),(579,1089988771796639890),(580,9187568539678109270162),(581,1089990970954113170),(583,846853145309220564801958363154),(584,16617236399593237087901235419493253126),(586,4612122915974116999197),(588,120410952876179),(597,623997044361412293760061604034),(610,118761685803158),(612,8892199941072168656987),(613,132502896615563),(623,132506722214096),(624,138554639917225),(626,86446239720610822038478870),(628,103916131229862),(632,8412728726839155589314),(635,1121529362753708233),(636,8412692696941886718105),(638,1139547610493493461),(639,11807033205447031865392),(641,9187505493132019597506),(644,8892344055711025979558),(647,1121529914053107885),(649,62476231120297846563851675032787419202),(650,8265123232005697019962),(654,29319845736436971480891418),(667,8412728728488490205378),(672,123314123386407213708361757),(674,837748699420811295),(676,168796671290074395025922142542957067337753),(677,8892357587952935329986),(678,74961665921321318558793817),(679,15637749806),(681,8929061901823307538601),(683,1117027414004408500),(684,8412710713539151020189),(685,282270278373146871828672757766),(686,9150296712869919252510),(687,11408883751),(689,68917073725758914401157277),(691,9335079443521531822237),(692,1022573837773095336522956595222),(693,188030850195478),(694,1135030266232520860),(695,13288824971),(699,3579082731499056414794),(706,9298276025712023183453),(707,4340955645010649875449451178524819),(708,1982691),(711,277331515939561726010775109666),(716,9335174032310597722306),(717,27506309415048039130251290),(718,972895730300936330),(727,1621357445551554600),(730,14698602635),(733,75264524628593670587252920),(734,1121528812863619241),(735,1117024664621220008),(736,103670001262959567227592760),(739,37783211917454912755327005),(740,9298244508215709925551),(745,37783101309056311880015901),(748,138554640040103),(751,136905372573872),(752,138554573168812),(753,131957301805227),(754,36574286205931623916429337),(760,4612194978517769224241),(762,4464621025927824416824),(766,833266548525621398),(777,13651113095329869389874),(779,132506319511729),(780,7158160953350030549130),(781,9150688575523980214422),(782,9298244505467333542065),(785,12618662935181008764995),(789,13872496542212319518776),(791,72846488431799449416114232),(792,11677196305),(795,297140974714950986839901093940),(796,74960116241692341310070841),(797,102816082665617),(798,1139547611231748280),(801,986405980367118482),(805,828762948495466649),(806,1135043461982863572),(807,1135043461982863540),(808,1117027414004367540),(809,9298280542513911234771),(817,554652149554246349471216975898),(818,131957033476281),(819,136128400686889749762659555718424179056646),(832,193528475689048),(837,1396146674501804054),(840,9335137963375833579550),(841,1966127),(843,14351864145614343323654),(844,11843201539279130345503),(845,16643981359),(846,14315123789751604543522),(847,2312442300355490579888528234397714),(848,14942159955973048975366),(849,10670530583),(850,15089887040847405711394),(851,309521584070576447955929595929),(852,16107405340),(853,3547451),(854,13959880839),(855,963853891262038105),(856,1117024664151597254),(860,3514649),(861,3547417),(862,16912449583),(863,41209759644251811781819241856537903152),(865,132505111232679),(866,3547421),(867,86744892187379471762055193),(870,3514655),(871,3547423),(872,15168102535),(873,106114751733806),(874,14499591248083033849922),(875,963869287847886934),(876,188022327369750),(878,1751925546499235846),(880,33853797089752859659304994),(882,87421510426771),(883,3186995),(884,940939006552453628518105317402),(885,11812519982),(886,2892087),(888,3449143),(890,3547447),(891,3383611),(892,3416379),(895,14020088512500852293692),(896,711649014735487006),(901,3547457),(902,3187015),(903,96722330575308749361905720),(905,123314123386405015691821122),(906,1121528812326477993),(907,14942313105852063088706),(908,124528251687765581851271193),(911,8855446079355061403737),(912,16107913306),(913,132506989699153),(914,3187027),(915,4612122915974116933661),(917,120408268652682),(919,34760196396652087829258262),(920,3514711),(922,1080944184179867760),(923,309514329630111447007919210522),(924,1292583126337929242),(925,1026942225639629000),(926,3514715),(927,1562782060006227994),(928,27506272499037494252396573),(929,6752224489090489335836),(933,1589839395187032124),(934,1116972981198831736),(936,80273610948714),(937,15906513073),(938,1441218405574451217),(940,15570616455),(942,1135044011469701291),(943,132506252083375),(944,1139536065151606992),(945,10200932376),(946,3416435),(949,1441187618577784849),(950,132502896591017),(951,1425515),(952,3209985700644520189978),(955,138554371571884),(956,3449175),(959,16174858385),(960,968382784086392978),(962,3416445),(963,1135009371148263485),(965,8006323827735697784880),(967,1860035030454681622),(968,5608458770086332391440),(971,1135039612819472587),(972,72846340947973834647601346),(976,1441187618846343197),(987,136905372426409),(988,34758831188952051053969430),(993,114359880827019),(994,72846193360509896199078082),(1004,8855301915236033339451),(1005,27808651491857247890653213),(1011,1049458571757346954),(1021,4464634531228745654297),(1022,11678236702),(1038,27808651550416138681237526),(1039,95667310641286),(1041,819735405792378934),(1043,837749804301860922),(1045,864771402066083904),(1046,136905372745926),(1047,16643981425),(1048,14315123807345938333762),(1050,8117553796212875042955),(1051,1008886590141939808),(1052,10552519497145680912406),(1054,1292599620488855608),(1056,10551947485560401289245),(1058,136904365695145),(1060,1135039612819472588),(1062,1135006073687965820),(1063,111611101757579),(1064,1139543211977171160),(1067,9187582063123053093072),(1068,37783211944481458322112560),(1070,34760196392146288641253398),(1072,136905372442797),(1073,1654919),(1074,12765556771658043711519),(1076,12765583798204147130397),(1077,116009685147786),(1082,1049441529327116426),(1095,8265105217604838694970),(1118,14631354539),(1120,100615112966208),(1123,68915597837597185557201049),(1133,1134987379708313724),(1134,12765583798203610259485),(1135,131954281111616),(1136,1117025764602822871),(1137,1134992875118633051),(1142,846816880043695580120248672326),(1164,1116991675178483832),(1166,1621353595046060072),(1177,1654985),(1178,3383583),(1179,37782289463144991978414102),(1180,2398346975798534291481),(1181,11437373169657520209951),(1182,9150666047626010296409),(1183,1288079525166702614),(1184,13758972049),(1185,87421711728779),(1186,3449209),(1187,3088705),(1188,9150449853955188408377),(1189,8264979067335235330075),(1190,11584825526706189361181),(1191,3579064711049407315990),(1192,16175030477),(1193,15570755719),(1194,4464634536726706651192),(1195,2892063),(1196,3088695),(1197,4612172457769041354800),(1198,2892091),(1199,102816082608267),(1200,1121528810648805542),(1201,614471),(1202,129361814882671981649944602),(1203,9150666049830000328902),(1204,15302582422),(1205,8855401009271242760281),(1206,1679558),(1207,8412670172346411663499),(1208,309521584070549424160954171448),(1209,663623),(1210,8855419025868775497821),(1211,10551947485560669921311),(1212,8855301932278463569979),(1213,1704007),(1214,118761685704839),(1215,1585329197751664657),(1216,14698463371),(1217,15101116561),(1218,282280554095039643588122443794),(1219,118209782210714),(1220,11437526296992653131814),(1221,11806479192865622130736),(1222,16913408201),(1223,3579078226249758760989),(1224,14430052502),(1225,132502896615594),(1226,2629947),(1227,8154325639884241059904),(1228,127558516924591),(1230,9335079445721964486850),(1231,37783396492990289057349692),(1232,4422040697331161645130067583959062),(1233,12618117935304398225478),(1234,3514721),(1235,1589839392301080632),(1236,94905289007702009469853725),(1237,3579082725447916797974),(1238,846816881224440323224990384150),(1239,37783396492986988710199325),(1240,8892393589807691038872),(1241,3383643),(1242,1026941125792383121),(1243,1859771),(1244,2580767),(1245,29319845686888028321480733),(1246,1116992773347090489),(1247,14430109898),(1248,9335079445721964413122),(1249,3579082729848245289008),(1250,708174246064032567532456902743),(1251,1026944424327389378),(1252,3383607),(1253,36574286156372784414244886),(1254,4464634531777360658488),(1256,2629943),(1257,2398324453952576495638),(1258,986393883255758912),(1259,2810167),(1260,2066283055127776673814),(1261,1292580927314640918),(1262,3247018808625449877526),(1263,3383639),(1264,3088727),(1265,15033311328),(1266,1292563332980850710),(1267,96768768712843),(1268,8855419042361449373723),(1269,100617260753046),(1270,9150593984536427307062),(1271,2892119),(1272,1121530462063755417),(1273,16711606407),(1274,9150593972441799458873),(1275,16175079626),(1276,1139547611231617208),(1277,11585118260681968443421),(1278,102815008735371),(1279,14430003350),(1280,1085473625686343855),(1281,34758831188952601950732314),(1282,37782510941183410327478320),(1283,74959267578856266007511130),(1284,12282364079),(1285,16175079639),(1286,3416411),(1287,1103514961828012178),(1288,41875225666765077449196669880588877850),(1289,1761488),(1290,11806479192865622056977),(1291,12765664863547799822362),(1292,1139547611097399465),(1293,1080950781652107311),(1295,16107421726),(1296,127556637876399),(1297,12282355882),(1298,111612712575115),(1299,114361491644555),(1300,1134992872366907451),(1302,864793938631483456),(1303,9297978754048064987190),(1304,1134992875118403645),(1305,1597606),(1306,8265123215508995563547),(1307,102816149790859),(1308,972895731307700371),(1309,118211795427475),(1310,856757874586221213378177875990),(1311,16644964472),(1312,16711983288),(1314,1080987070435475600),(1315,1966254),(1316,1425521),(1317,14020088505352482938909),(1318,15033172015),(1319,15033811040),(1320,1135030266030686301),(1321,1080987070167130256),(1322,1704071),(1323,5050894460773731803735194545209366),(1324,1441187618644942865),(1325,11745411121),(1326,3383667),(1327,9298244482376448442537),(1328,4612208495362153349176),(1329,4612208486566060326968),(1330,37783211917445566571151389),(1331,36573585072016539659739153),(1332,3039543),(1333,1026919682832433320),(1334,1085473625686343726),(1335,55314813283370765346365466),(1336,1338782651207984607975840436797446),(1337,33853797130285256305639458),(1338,1693481561117065272),(1339,13872496542762679066649),(1340,9298275992726473170974),(1341,3088755),(1342,1116998267818156087),(1343,13651153631026661179442),(1344,111830250545370408382062647),(1345,1585333595798208599),(1346,1121524412534620214),(1347,4464580488031405129753),(1349,102266326794378),(1350,1116976274834137143),(1351,1085491769440067723),(1353,3579078226246335963158),(1354,6863008486290155315225),(1355,1085492868750647490),(1356,118208171557011),(1357,10671570967),(1358,100615985512595),(1359,616566985941803188153041789019),(1360,9150593954294085918775),(1361,94002247481121952548454448),(1362,1441218405574565936),(1363,1589837195895308344),(1364,11745411115),(1365,11585343440663337033754),(1366,7084369466306188484638),(1367,1116999922856960055),(1368,2398346976349900914710),(1369,1008893187614048303),(1370,12685009069),(1371,11745444009),(1372,102266326794395),(1373,11585073225236054728730),(1374,1026919682631073959),(1375,1103514963975757970),(1376,123617277192009961460531234),(1377,842273747377504403),(1378,9150666048727602757678),(1379,132506722107441),(1380,14698545291),(1381,132506252443864),(1382,1396207697464320022),(1383,14020088508102268911676),(1384,1666430276136091730),(1385,11437499272096353927190),(1386,36574249186331140179812377),(1387,26297162157928486757777430),(1388,10469908508),(1389,104584701487575831710744598),(1390,1761482),(1391,8412728729038447247554),(1392,7084252354570109820987),(1393,8412710711340798935063),(1394,96768768565387),(1395,119307683184793),(1396,1080969475833340048),(1397,7084401006900703273116),(1398,102266863739015),(1401,1585333595798167632),(1402,1441220604597854264),(1403,113643639274792352479641625),(1404,72542633514826559015665808),(1405,616566683083154481839636349067),(1407,132506252296390),(1408,9298280542513307254996),(1409,12885426223),(1410,1089990971155439762),(1411,4543799551110257259754182165364767),(1412,157786428899416),(1413,37783175050993312446734358),(1414,1288077324264357913),(1415,10552501480541370179610),(1416,3394610777814538117142),(1417,14027399334),(1418,1292566082363932698),(1419,26296350451642499535708185),(1420,1121520016703504534),(1421,1441220604597829661),(1422,1135044011469807792),(1423,12282363950),(1424,136905372598448),(1425,188572754444368),(1426,3579064714900986707990),(1427,8412728726838417309849),(1428,132505110650929),(1429,113647919311233919278841905),(1430,126035128903319903525101618),(1431,68915929865478613935382674),(1432,12282314798),(1433,3247018808627060531226),(1434,1288061931101593622),(1435,3579060201952221806617),(1436,14430126230),(1438,136905372745943),(1439,123615100291544634567647238),(1440,3579082731499056414746),(1441,35063091961364546388115530),(1442,32039338462675541940060166),(1443,16175079499),(1444,2066283061724846440470),(1445,132506319249577),(1446,3579060207452397428761),(1447,1441220608355999797),(1448,16175079622),(1449,1121530462130856089),(1450,1819479540909793286),(1452,109413756493959),(1453,1121529914053107925),(1454,1094475876803010707),(1455,968374535332282392),(1456,1288077325875011610),(1457,2515308503280075497729613917339700),(1459,15101206702),(1461,4464634536726975143992),(1462,100617059377297),(1463,136904365760681),(1464,15168036999),(1465,136905574195416),(1466,663627),(1467,1089995367121346729),(1469,1026919682631098536),(1470,12214255663),(1471,4464634540575601393744),(1473,14832763085),(1474,1121530461929537689),(1475,73752592536779443454320793),(1477,75264524164657480039145532),(1478,299616249518986732073845473305),(1479,193520556769351),(1480,193528073035864),(1481,14497276114),(1482,136905372827856),(1483,9298167937122211668057),(1484,139104932995265),(1485,1121529914053034197),(1486,1878069771875745884),(1487,68311614263863674535338006),(1488,1121530462130839705),(1489,96719895442927891903873054),(1490,72846488431799447537066040),(1491,12482723887),(1492,136905372655821),(1493,7047012391),(1495,1860019635412680746),(1496,74961739712802311663444107),(1497,1441187618846318617),(1498,157784281153592),(1499,34758794281953104282992662),(1500,1585335794821431325),(1501,97025189417681388663668792),(1502,9150666047630171045977),(1503,1765472633627410472),(1504,8264843959346414444571),(1505,1540345431904157783),(1506,7626953570371634206016490371997718),(1507,15167463463),(1508,15906504909),(1509,113652309244507547402698824),(1511,8929206035155875692742),(1512,132506319397062),(1513,2398346977998698528794),(1514,37783174906860530037088278),(1515,13652184952592550150194),(1516,136904366022857),(1517,132506990485703),(1518,132506990485680),(1519,226511274123320),(1520,13651153631026661310546),(1521,972895730032263302),(1522,9150593984536695742522),(1523,4612208486566060294173),(1524,36573585126071831024336951),(1525,15168250022),(1526,123157114863712),(1527,7505105637502890508614596360028190),(1528,1558296054712647751),(1529,9150566911255912357917),(1530,175934276116540),(1531,1085473625417834669),(1532,864770300876505137),(1533,4612172460518827057181),(1534,1777865),(1535,8560307163784455504039),(1536,8929061901822569136274),(1537,1089973376687267975),(1538,9187505488733838868674),(1539,963853886832238615),(1540,9187505488733100589209),(1541,14429675667),(1542,9187577545775973195927),(1543,102266326564903),(1544,1441220604597854256),(1545,1139547610493149365),(1546,3579060207452397232153),(1548,981871590654828571),(1549,873796744135131270),(1550,128108339789999),(1551,9187564041573959565480),(1552,8043492038211044360221),(1553,75264524164657480039145531),(1554,138554640113865),(1556,10551947467966604615705),(1557,235851754438736),(1558,41377109994084422874921574358238453894),(1559,8966203112692196761794),(1560,15571108055),(1561,76171514199763214113800386),(1563,14631354506),(1564,138554640236752),(1565,1094493471136538771),(1566,101167352111254),(1567,34760233285634986286137366),(1568,470969905621178990970151087914569603039238),(1569,120407194804371),(1570,13872514559911175979096),(1571,16107618358),(1572,11585037204685372932122),(1573,1761485),(1574,106394770266968805148909648),(1575,981904030141407378),(1576,1026942225639604418),(1577,8080619775119255486618),(1578,132504104591530),(1579,873794544776331398),(1580,195),(1581,125358755274887),(1582,11437526291493953937430),(1584,118209312579723),(1586,124256559382697),(1587,15168364710),(1588,29319808829440772280672285),(1589,111829918476942290041921591),(1590,15369437304),(1591,968376736571383955),(1592,11437499272096421175334),(1593,1876183),(1594,76473561164692741804105885),(1595,15571017894),(1597,963870386017198219),(1598,8855446076609772437648),(1599,74961665804228828026634297),(1600,136905372745894),(1601,11585118260682304167978),(1602,12617969311018801094687),(1603,10603585566),(1605,1026926829993599151),(1606,34760196392146838867107869),(1607,10552375365460568563734),(1608,34760196396652087829258266),(1609,56826413423925238221193362),(1610,810742502202261534),(1611,864790096045736000),(1613,1135039612819210412),(1614,111612242813067),(1615,102815008759955),(1616,4464634536726975152184),(1617,995415378779332754),(1618,12416573609),(1619,11812593799),(1620,9150593986187641815192),(1621,1008923974476578905),(1622,968374537145409671),(1623,4612122917624928157722),(1624,1121520566459113619),(1625,1121530462130987175),(1626,4543804502870635753196970512089228),(1627,13960044683),(1628,56826413423925238221193367),(1629,842269348727087254),(1630,11745443975),(1631,127556369473702),(1632,118211728703682),(1633,72846193360509896266252482),(1634,136905372827824),(1635,103915661418669),(1636,9335174027362191507637),(1637,139104396050625),(1638,15101149329),(1639,104577839258251313914986555),(1640,1135044011469701289),(1641,37782916774041237999403034),(1642,34760011924705551143452694),(1643,106114617548970),(1644,8929174493463661822102),(1645,9150404799260976144438),(1646,1117024664621293736),(1647,7896044216647773003834),(1648,1117015863091470423),(1649,1117015867252736089),(1650,8080547694432385982598),(1651,963857191877664907),(1652,1008889886528970839),(1654,708174245141695362744783208470),(1655,12618550336945597931607),(1656,34760196392146838866862102),(1657,15637799081),(1659,1121522216330772632),(1660,9150404794861318774800),(1662,130305752514731),(1663,96217066455174),(1664,29319845736439720394178585),(1665,8412539555311223431340),(1667,837766299459616903),(1668,63475689917244338323857497),(1669,7158165463545855164550),(1670,8080547694432385941638),(1672,86871083139119),(1673,16175112368),(1674,102815948218414),(1675,1094475325906346131),(1676,9150427321111833264248),(1677,62871484833978003927744538),(1678,1117024664151195814),(1679,37783396492990288788676637),(1680,9298140877039728304144),(1681,74961702814812763639717946),(1682,136904768463029),(1683,87421711368216),(1684,9150449851754554531870),(1685,846824135148410040490903928854),(1686,4611951758295274070038),(1687,37783174879836731571675161),(1688,9150666030035837517881),(1689,132506789167281),(1690,1085491767493976239),(1691,9298023757610624966720),(1692,132503701938349),(1693,132503433502889),(1694,6715326496793754263686),(1695,833266548190077079),(1696,128107064721583),(1697,68915893012529460567990440),(1698,113643491624268673533354039),(1699,8412584596256037658792),(1700,9150666048727602815144),(1701,8412557571359201657000),(1702,9298244508216112668847),(1703,11806479223652350386231),(1704,9298249016208954138736),(1705,9150566931049000927325),(1706,7859263338288086687922),(1707,9150404784419448447030),(1708,1121502422705234089),(1709,9150548930945954291766),(1710,15168364583),(1711,309521584070549423609117614102),(1713,37781330205429360616488985),(1714,6936818046012461760659),(1715,76171219011296498371879079),(1717,11584848044703789326362),(1718,101167352135855),(1719,132506520658095),(1720,132506722246832),(1721,1441249195926757435),(1722,106114617524393),(1723,8892357580804834508994),(1725,11437499272096421175318),(1726,132506252042379),(1727,98967590600810),(1728,9298239962829606625341),(1729,80273610948655),(1730,828762948898177171),(1732,136905574195384),(1733,990912328639291546),(1734,9187564040474582171816),(1735,132506721845393),(1736,9187564040474582122543),(1737,96768767647783),(1738,10551947470167238500377),(1739,11437373169657520111647),(1740,1008905284121591904),(1741,10551803352778528759833),(1742,120410953351373),(1744,7084265865370938335296),(1745,136355548954731),(1746,1441187618913443865),(1747,9187311814154826997899),(1748,131956428595296),(1749,16107962464),(1750,710595718614070529746301829142),(1751,16711983320),(1752,8855419025868774957083),(1753,68917073739273562312286402),(1754,120407194779787),(1755,292766965087723546),(1756,11812552750),(1757,11409891374),(1758,8080538682834816122944),(1759,122408351372412926619615298),(1760,123315045737123898500644930),(1761,6863017558368784269427),(1762,1117024664151253158),(1763,123617129618052973334986786),(1764,12654984380961251581974),(1765,75264192533143952200892568),(1766,936850989356802214),(1767,1585335794821455952),(1768,102266326564999),(1769,136905372663992),(1771,8043744286519219970071),(1773,119860459257991),(1774,284752808613717738307371589654),(1775,11843201539279130247199),(1776,15975398314228970872870),(1777,132506252435661),(1778,136905372737712),(1779,48059413533649632317866039),(1781,119857975738503),(1782,11812593833),(1783,1396207697397170198),(1785,132505111232687),(1786,20771215915288153484462613428554760226),(1788,1139547610023633080),(1789,1121529913448865973),(1790,1080962878159519856),(1791,111829881506892948957519927),(1792,1135039612819316912),(1793,1135026959979126877),(1794,132506990280849),(1795,1121529914052763829),(1796,1121502422705283248),(1797,4464621025926280839193),(1798,1855551770315939888),(1800,1026919682966642856),(1801,869262905857409130),(1802,9664061471),(1804,8412728727938801524939),(1805,1080944184179867755),(1806,16108003435),(1807,14430126103),(1808,13909362977973501091862),(1809,37783396492987538466078749),(1810,9150566947541339070491),(1812,9298275991627162722397),(1813,9298239962829606887517),(1814,9298122867041077305433),(1815,8929075414271926919334),(1818,1121522214183026840),(1819,34759975017706603835285526),(1821,9298280541963148509358),(1822,8855279415932480438384),(1823,119860459257994),(1825,1080962878159519851),(1826,9150287690829337698363),(1827,16107700288),(1828,131951596757016),(1830,1080947477815173175),(1831,102265722585134),(1832,284752808613717738307371589657),(1833,3394610782212584628246),(1834,1876081),(1835,132502560841774),(1836,68311614263863674467983382),(1837,1121529914053034165),(1838,132503433502865),(1839,71946777714159531832689697108019986472),(1841,2398342472748662759446),(1842,11807033199947460124720),(1843,16107651130),(1844,74960522092585459421347997),(1845,7158178969948368552070),(1846,6530440166308080459798),(1847,532372856547274895651708911754),(1850,132504104607790),(1851,1121515066753458342),(1852,16241967270),(1854,136905372598445),(1860,12765709902292852555850),(1861,5050884557558932928429125058838662),(1863,124258102993071),(1864,136905372737709),(1865,8855446076609772716209),(1866,7932964730244871307328),(1867,34759827313132582266462237),(1868,34759827313132582266462234),(1869,1400667868462891030),(1870,15827824379233628250182),(1871,12765664862997775466522),(1873,11409866798),(1874,16712081603),(1875,7084369463005371957271),(1876,127558516924462),(1879,12416524334),(1881,2398324453952576544793),(1882,4908897787114624135346077078863927),(1884,1085497817961980070),(1886,1000285777286429109445917474850),(1891,1292601819042373720),(1892,16242106534),(1893,4868318081494279149040043335278614),(1895,309519770017737215012013072406),(1897,16711704688),(1898,12618009843414642122777),(1899,75264044855605821913292968),(1900,623994625993048036212972322991),(1901,13289087114),(1903,6899884020519922909338),(1904,100617059262603)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8de29785311061 0x216ec66f0001 0x256449d430b8cea 0x2f444043178cba) (w 0x137447d433f8f9e 0x12e425d84650f8e 0x1f2405e8d2a8703 0xcfc4ba8eca8793)) (q (w 0x19dc00043cd9206 0xfe605b821687e3 0x16c471d8dfb0b11 0x2dc3de4405805e) (w 0xe9c1d48afe887f 0x69c73483048753 0x12365cc802f035a 0x16921eec3dd02a9))) (q (q (w 0x119456b449397fe 0xfe61fc8c068aff 0x28fa2c0c4650e81 0xb3c0da823504ca) (w 0xbc44286cb0de2 0x1db41f48a00846b 0xb8c4918da30bf7 0x15bc3a64235846a)) (q (w 0x8d22b7cc0b079e 0x27dc48342358686 0x3a7c15683f30a6a 0x179c49483f108ca) (w 0x2d843648a0d1246 0x27ac4758885018e 0x20643fa88fb1816 0x24409b812d0282)))) (q (q (q (w 0x1a7a319c10d0116 0xb94232808506b6 0xb4425d838d05d2 0x1bc43bc8703116e) (w 0x27643658935046a 0x6d41e280c716c2 0x1fd411e8431110a 0x12c77088eb11f6)) (q (w 0x15bc40c81430262 0x245c65e8d190e9a 0x8fc195810d108e 0x170c28d40858472) (w 0x1e1434286870c1a 0x1c0c3828d531366 0x8fc31c838d06ce 0x22dc1a38239156a))) (q (q (w 0x19dc00088fb07d2 0xb4416789230cf2 0xda438189311392 0x8fc0da8919071a) (w 0xd1c11c823d156a 0x288c44283e9116e 0xf142bf88ea846b 0x8f461b81b51672)) (q (w 0x22140058095011a 0x9e433b80011446 0x8d433c88fb068a 0x19fc2e5851a86d3) (w 0xe3423286130c2a 0x17ec30b88b711d6 0x1d9438185e71252 0x1bcc37789c90e7a))))) (q (q (q (q (w 0xabc0da823f05a2 0xda4649823d0472 0x16244918a23110a 0xd1413c86770002) (w 0x19e447d86731262 0x37ac11e4235846a 0x8d4319808486d3 0x8d647580c7010b)) (q (w 0x19e455b8c37079e 0x2c19d8d6d110a 0x25459c82348677 0x35941a288851836) (w 0x1455b88d70676 0xc8211ac6330016 0xa4c147891919ae 0xadc55a89188527))) (q (q (w 0x2adc11a8293068a 0x2c404242358c66 0x2adc11a881902ae 0xda43a642358c66) (w 0x10bc2ff8cdc8527 0x27f440c43218b46 0x221404280b1018e 0xc841e788eb0386)) (q (w 0x8f455b85890472 0x19e433b82350526 0x39f472d8c1e810b 0x28343c286e8846b) (w 0xcee38a802c8527 0x9621b4ce431afd 0x9666b68a09051a 0x200c40d898b1001)))) (q (q (q (w 0x15be23285c687d3 0x17ee090834f0669 0x74c13f82e5031d 0xffc2ac8834831f) (w 0x11f623e80008c27 0x2146c28d0001 0x189400046338c82 0x1906305864c8c4b)) (q (w 0x1622326c60b0ca1 0x187c00045898c16 0x188631080008c3f 0x214dc60b0535) (w 0x11dc000447388e6 0x11ee23d800088ef 0x121a241c60b0905 0x182c24544878c16))) (q (q (w 0x120624080008917 0xa7a328c60b0cf5 0x182c327429f8c16 0xa6630582988c9f) (w 0x231fc63f0001 0x182c55f4297852e 0x155e30585568cdf 0x2f3a33ac60b1601)) (q (w 0x2e6c00046778c16 0x1b065ad80008cf7 0x300a36dcb5d0001 0x182c1f246e38c16) (w 0x13de30584f687cb 0x3002056c0ad0001 0x182c6a846e98c16 0xf0630583c08e23)))))) (q (q (q (q (q (w 0x231ec63d0001 0x182c470471593f2 0x186e305861a8e37 0x188a3d6c60b1c5d) (w 0x182c66c46238c16 0xa76305829c8fa3 0x23f2c60b16ed 0x182c32947f39876)) (q (w 0x154e30585528ca7 0x3ad240bc60b141d 0x37ec00048358c16 0x214e70380009087) (w 0x2244c60b0911 0x182c582450f8a1e 0x217e3058ec890b7 0x214ac60b0529))) (q (q (w 0x30bc00041bd837a 0x12ae30584aa90cf 0x22441cd170001 0x182c05040098c16) (w 0x29e05380008143 0xf2244ec60b1cf1 0x8d400043c98c16 0x612c8000846b)) (q (w 0x226a12cccf90f3d 0x2c74500460b92f2 0x229e5cc8265114b 0x1465d802b0f01) (w 0x2fcc483402b81ca 0x9946898ed88f03 0x23460d38a5e916b 0x58c6898ed703cd)))) (q (q (q (w 0x99445a8a0111a2 0x19cc1328a3710ea 0x22d62c4871a90eb 0xeba469c87507e2) (w 0x315c6398cc1148a 0x59c5ec83c1079e 0xfc40b580df0b12 0x19cc4698c5902ae)) (q (w 0x33fa1d7c02b10ea 0xf0609b802b0276 0xac67f43af875e 0x21d61768e228057) (w 0xae1e08a990055 0x1f3c3148b3d0109 0x1f1c3ea85e710b2 0x16244e987cd0f92))) (q (q (w 0x22dc10786a690b3 0x2cf445946a78f7e 0x22c43778785159e 0xafc6c488de91a7) (w 0xb8c1a28ab5157a 0x234c16882cf04f2 0x22e44558da10d4e 0x216445788b11152)) (q (w 0x2adc4fe80d50162 0xebc33983f10b12 0x8fc33c83c1130e 0x7dc11e81b5146e) (w 0x2b3c44046a78056 0x1c1435f87851716 0x221c43c838d0a66 0x1a9c437887f10ee))))) (q (q (q (q (w 0x19cc1f889fd01aa 0x19e41e08987075e 0x1a9e0158a37047e 0x13cc5678a851b95) (w 0x14f438288850f0a 0x221c3ee838d135e 0x1afe437887f10ee 0xb8c2cf84890985)) (q (w 0x234c27982cf1b96 0x36845d881b50b12 0x1afc4e988a91172 0x2c353815f042e) (w 0x2adc4fe80d50162 0xebc33983f10b12 0x261c51b823f0cf2 0x7dc11e81b50782))) (q (q (w 0x2a3c57444898056 0xebc2c481690987 0x261c64983f1146e 0x7dc24483470016) (w 0x130a353c3c10056 0x221c1af87dd02b6 0x28dc33983af10de 0xd1c64983f10b12)) (q (w 0x2c1e089870912 0x3922261c02b03ee 0x274c73287cd1b12 0x22ac1a88a128d7f) (w 0x1c0c35f88b11172 0x1a9c26182d11392 0x324c13c8817055e 0x6d42448347068a)))) (q (q (q (w 0x19cc51b823d047e 0x261c05880d507e2 0xac00581f713fa 0xae11283af0782) (w 0x97e08b853d04bd 0x113402583511155 0x8947238a1315ba 0x25a21a8c8b11172)) (q (w 0xd4645783511d2a 0xebe4e1846d0af1 0xf0656e8c9d19fd 0x8fc22d89d3042d) (w 0xffc1f28071036a 0x319c4b683c1151e 0x3541e78add085e 0x2c00181570162))) (q (q (w 0x11b40258adc88db 0x1c4004845a8097 0xf0454783ff07ca 0xf3c56e842f12da) (w 0x35ea004c00b0006 0x116e38183e59392 0x37c1ea804b19fd 0x122c03f84ae8097)) (q (w 0x23ea236c00b15ba 0x542244c8ef09aa 0x3ae42d244c38146 0x3204119875c8d4f) (w 0x22be6b385a490b3 0x2f22469c0ab02a1 0x238610c87770886 0x1bc40a6898911f5))))))) (q (q (q (q (q (q (w 0xccc3e386fb0152 0x21dc1a6827f169a 0x22443f488ef1152 0x263c03d857a829b) (w 0x241c45b87f50a6a 0x1bee44f8917108e 0x135454189ef03b1 0xd3450148e98a6a)) (q (w 0x31fc4558879022e 0x76247cc8e91126 0x9fc26a898913ae 0x1f7c3ee87eb0fc2) (w 0x23e623286fb11f2 0x11b43998de11069 0x12a460482e303b2 0x23e40038d89099a))) (q (q (w 0x118c14f88d3029a 0x7a456e81c3165e 0x1a34347867105ba 0x12400585db0d12) (w 0x165c07d8d7d008a 0x10c41e28433001e 0x6d42fc8ccb19fa 0x7f465b87530476)) (q (w 0x864470867303f2 0x19cc65b81fc829b 0x5342f185e1083e 0x21a43fa414d8432) (w 0x19c439041f9920e 0x1d4c1248694883f 0x306c523823b144e 0xb7c16d87ad16b2)))) (q (q (q (w 0xb742c485ab1466 0x2aa419942df8ce6 0x399c16e827f148e 0x53411e446d8ce6) (w 0x314423683470d2a 0x1aac16f8a4700fe 0x19841e281d90e66 0x28cc2d285ab17d6)) (q (w 0x19cc23184cd0b12 0x195463682dd083e 0xb7c33285a485bf 0x162463382dd0b12) (w 0x1b1c58642df85ba 0x5ac0be842088db 0x5ac0b2820e8bc3 0x17e642b86948bc7))) (q (q (w 0x10821bec21b06f9 0x158a330c0b1014a 0x1fc439887d0612 0x1dda2b1cc47089a) (w 0x363c702859f0856 0x2962215c23b08a2 0x137c34a466585c6 0x31d41bc83ef07d6)) (q (w 0xfae0d685570bba 0x17e226fcab50059 0x3a9432281af152e 0x36322fcc5dd0d2a) (w 0x1a260d38cc504b6 0x17e61bc85f9000d 0x1c73e8ed30491 0x17e60d785ed0bf2))))) (q (q (q (q (w 0x15942858ae3173d 0xed446b8aaf0d2a 0xecc1d583a7076e 0x6b426683eb0aae) (w 0x12342c485dd035e 0x2f421d3c5f906f2 0x31642b343b397b6 0x17742c483b3035e)) (q (w 0x224c5f28954876b 0x1ef431781710866 0x19621dbc8891292 0x269426a857d0e46) (w 0xfae52e87730ece 0x2b2c40681590f91 0x1da4367897707d6 0xb142f283b718d6))) (q (q (w 0x189c1d3848d0ce6 0xde41da86950bf2 0x25521dbc4b10bba 0x10cc56588ef09aa) (w 0xedc45482ed0c5e 0x189c1d3848d0ce2 0x17741bc83b50d2a 0xedc5c98020876f)) (q (w 0x193425083a7058a 0xed434a85f9035a 0x1f9a1bcc5dd06f2 0x1dbc12d86030996) (w 0x19c41bc8923074f 0xb21bcc5f90bba 0xde416e43b584b6 0xf0c20e869486f3)))) (q (q (q (w 0x2f740d781ad0c9a 0x3a5c3fa43b78bba 0x202a1f5c819113e 0x198c3b884d51922) (w 0x1076162827f1832 0x224c4478c691001 0xb1401087df1122 0x1dc461087d6891b)) (q (w 0x9fc60c841d0cc6 0xb1401083eb091a 0x1a5424f83b687d7 0xfac30d84c5098e) (w 0x5f408481630206 0xb7418282e3064a 0x2e641b982690ce6 0x17740d381ad058a))) (q (q (w 0x23ea0d3c3790ce2 0x31c440041f983f2 0xd3401e42699b2e 0x22c444c81170f42) (w 0xe9a182c8f50fde 0xc12192c6710bba 0xde4338832514fa 0x1a2416e8673034e)) (q (w 0xb142ee82dd0b12 0xc965e088ee860b 0xdce3fa811711f5 0x24321bcc97b1bb9) (w 0x1ea21d3c02d0bd6 0x279c01643b78ede 0x355c3ad8bca87d7 0x2214438887b1b7e)))))) (q (q (q (q (q (w 0x33cc535441d928a 0x155e24e8482898b 0xf32158c2b10531 0x18a43fd456592d6) (w 0x31c45348dfe8bf3 0x18be24f84828c37 0x22c443f88751245 0x1fc2326c9250fde)) (q (w 0x21a2344c89b131e 0x1fc4440860b05ea 0x177c1e1468d9136 0x1e9a285c50b1d4a) (w 0xaec60f45df8f22 0x98412d8dd316e6 0x26942bc83c884b7 0x28646e542bb8e62))) (q (q (w 0x16162c289068793 0x4fc68c83d3186d 0x327c0f887328d1f 0xf4c2328e6b0976) (w 0x316461b88fb078a 0x7c634781570162 0x1efc45c84650bf1 0x1ccc38580b51152)) (q (w 0x1a3e61b83c50702 0x1b1e65585e70e3d 0xe3438189df0972 0x28c42f38d808e47) (w 0x29444d047538e46 0x10b41f9875313aa 0x9dc0b4815b00e2 0x19e40f84753847e)))) (q (q (q (w 0x2c43a985b1116e 0xf1409b8c9f02ae 0x16ac62b823f03ca 0x257c11e823b0b4a) (w 0x7962c48b7118b2 0x1bcc39886790701 0x327c058820f059e 0x21468c8e6b02ae)) (q (w 0xb3a0f8cc59110a 0x12e439986f51c9a 0x1d746e584cd00fe 0x1d4e0dd81b50466) (w 0xd146928e351579 0x1d4c3ae8e468eef 0x2c460d87770466 0x2c09b8c9f02ae))) (q (q (w 0x6ec2c48b7118b2 0x19b23a9c59f078a 0x4ec63d8ae70206 0x7c43a98cff13fa) (w 0x16245b883c50b3e 0x2ba20f2c1e5036a 0x10bc51b85ff00e2 0x24942f8890083e3)) (q (w 0x7c476d47538bce 0x7942d18595098a 0x2b0c73541e58b12 0x71c511895f0c32) (w 0x19020e3cc590386 0xcf420082c3077e 0x1654262842d0cf2 0x8ec6e285a50bfe))))) (q (q (q (q (w 0xb3c62341f18b12 0xe04262c7330dea 0x30dc3f38603078a 0x8cc30cc679029a) (w 0x83c19181f1036a 0x306c0588655193e 0x21c62c800b000a 0x25c20f8c13702ae)) (q (w 0x1a3c43b88871ab6 0x19e41908347078a 0x7c455b8239068a 0x83c0588c1b0b12) (w 0x2c09b8c9f02ae 0x79432a8c59000a 0x2dc20f8c1c70042 0x167c42443238b12))) (q (q (w 0x16c19083fd084e 0x5840ac858904ee 0x27f409d8ab718f6 0x33fc735895f146e) (w 0x79432a81f10646 0x7960e3802118b2 0x7c64fe816318f5 0xb8c30c8cf70631)) (q (w 0x8411d839b036a 0x131425c43fd83e2 0x179c3978900898b 0x99436383cd0e42) (w 0x327c010833d07fa 0x294409b81570162 0x33fc0b5815d0cf2 0x7940e381f10646)))) (q (q (q (w 0x8e41cb834487fb 0x4dc0ab8c1b07fa 0x7940f8832319fe 0x19cc0e3cc59038e) (w 0x7c63148a7483cb 0x22e20f2c1e50059 0x285a191c78715c2 0x99459043fd8a7a)) (q (w 0x1a3e6b789108c33 0x7ee48681fb1c39 0x1b1e1718a410c71 0x24423bbc4cd0cb1) (w 0x6d46cb47919caa 0x27242d286d7192a 0xe3c3818c31038e 0x6ac64b8595047e))) (q (q (w 0x344c2c981af0362 0x6ac64b82c50d8e 0x21f20e3c1af0362 0x16542c981c71332) (w 0x15320e3c3f1074e 0x15f42668daf18e6 0x8fc6088709134a 0x16543008d130866)) (q (w 0x7ec47f8c970b2e 0x6c40d781ab109a 0xe9a0e3c1c7112e 0xe9e2ca85931332) (w 0x20440ac80890fd9 0x23cc2328ad7018e 0xf145a686710f96 0x16942d186d7036a)))))))) (q (q (q (q (q (q (q (w 0x164c44b827f18e6 0x6bc0d881ab192e 0x180421981fb11fe 0x344c11f85970b2a) (w 0x2261d3887d038e 0xb720d5c673038d 0x2260e381ab0112 0x6ae17684d50be9)) (q (w 0x1dba044c0890f21 0x22448685e70d1e 0xa244f9855c8113 0x19e424541af8e02) (w 0x30b452941b187e2 0xc3c0008089077e 0x2c92000c28901ae 0x440c80d789aa))) (q (q (w 0x288c21988bd078a 0xa2440480b1144e 0x23c2458485101a 0x17fc40a40018ffa) (w 0xc2c2c485a50bce 0xa240008cb71026 0x60e1823b1446 0x23c00081c101d9)) (q (w 0x7064f0865e8003 0x8042d681c7896e 0x6bc4f989531032 0x11740588ce701da) (w 0x20240178803011e 0x288c6be8a1e835f 0x6bc14487fd03f7 0x6bc00087fc835f)))) (q (q (q (w 0x6e401a8cc28003 0x425e8a1f0112 0x7ec01641af8756 0x127c56588150bd2) (w 0x12f44be8701035e 0x217a0d7c08f0002 0x80470541fb981a 0x200c40a81fb1032)) (q (w 0x36c017880d16be 0x12f40d784730942 0x6bc0c442018002 0x1dfc00080db005e) (w 0x36e10080010982 0x2240dc896f1aed 0x1c0406d8a1f035f 0x130404784bd12fa))) (q (q (w 0x1ce2000c3ab0002 0x1e7427280db8242 0x1841db41b98f4a 0xe9e70a80008403) (w 0x315a06dc0db127d 0xeac1d3802d144a 0x23c25e897d0862 0x12f40fd871a874f)) (q (w 0x114423985890942 0xe9c1d5842f0896 0xefc71f41fb8112 0x11dc1e143a7890a) (w 0x1ab44b685891626 0x153604485ab0756 0x23c2d5819b074e 0x224a1d3c86b03f6))))) (q (q (q (q (w 0xe9a2c9c8ef01b6 0x7b46b54595944a 0x22a447a88910fd2 0x1b2437c8a0d0a46) (w 0x6e20f6c83904e6 0xb40f6816d00c2 0x117405883f30b2a 0x6c40008ce7005e)) (q (w 0x10c404781fb074e 0xb20dcc3a71302 0x17fc22c41ed8402 0x7b451189991a92) (w 0x10b42c48b530fca 0x1f946a441fb87fe 0x16245238b530403 0x19bc24e81fb08d2))) (q (q (w 0x40d8830b090e 0x1304047802901da 0xfc441c41fb8372 0xfc423143a782da) (w 0x1ccc36783a688b3 0x116422e83c50976 0x5c441c43a78916 0x11740d8846313b6)) (q (w 0x16565138a4888b3 0x16542cbca1b0059 0x13922caca53144e 0x1396231802d13b6) (w 0x8ec69d88c7014d 0x16542728a230386 0xfc404483c508ba 0x121424583a708b2)))) (q (q (q (w 0xf1400080b103f6 0x1304047802901da 0x40c68540018372 0xeac00084c101da) (w 0x604781b90052 0x2222076cb971261 0x10c20dcc3230f0e 0x23c07a80290a4e)) (q (w 0x2c8c25b41fb8002 0x3d40148dda8647 0x7ec24283bf0002 0x13542bb41fb811e) (w 0x1e9c690857a874f 0x164c13989aa88b3 0x164e1758bd489cb 0x10c22cac86b18cd))) (q (q (w 0x1b1e0fd868f8982 0x162436383ff0b29 0x8f223ec1fb08fa 0x2c4c6604595917a) (w 0xeac260842f10d6 0x11cc54b8a1e8d8f 0x7ec1d584c1085e 0x185c11c46d78112)) (q (w 0x9c0e488bd143e 0x436b858918ce 0x1b5e23e81fb0982 0x1ce643b80db10d9) (w 0x72430b88bd0471 0x36c39047878b12 0x27c2272c4e50a2a 0x18ec38d800d1b4e)))))) (q (q (q (q (q (w 0x22401381c90376 0x10c41f9816d09ca 0x10bc219878714a6 0x2c42ce802701d6) (w 0xa5436b800108ba 0x130433b8589011e 0x319c23e81fb097a 0xfc414ac58903f6)) (q (w 0x1c8406d8e6689cb 0x6bc22e843107e6 0x2c427284730756 0x130414a86d708fa) (w 0x130461b41af83f6 0x6be0fd81af08fa 0x10ba14ac4c1085d 0x13041d58c371b66))) (q (q (w 0x11f604481af03f6 0x162408189f10e35 0x271c22684730942 0x11f400180eb085e) (w 0x40fd84c1035e 0x6044808f0756 0x315c2c480090ca1 0x23c072802b08e2)) (q (w 0x22400083ab138e 0x31ec013872a8013 0x122c000816501e2 0x30da004c08f0012) (w 0x5940788c7b0052 0x23c004847308ee 0x2241d589c70002 0x594078400996ce)))) (q (q (q (w 0x2414a41af811e 0x7ec35681ae83f7 0x328a004c0090002 0x23c2c1849f0c86) (w 0x6be000800901ce 0x6bc627849d0c85 0x400480e7011e 0x23c0d88462835f)) (q (w 0x187a0fdc00101ce 0x2bec13b8dc50aa6 0x288c0e181f50476 0x12745b38c570362) (w 0x6bc22789c7089a 0x2401780e301ce 0x224000808f0756 0x6be32184848013))) (q (q (w 0xeec1df8e93144d 0xeac62b8a09035e 0x39c0718009011e 0x174c45c42958002) (w 0x22ac45888b31112 0xa54523447d8fc2 0x15f44f784b4852b 0xb6e17182da893f)) (q (w 0x540a4815b0e85 0x15e41c58a5901fa 0x277c38586bb0e8a 0x2c41e284b50e66) (w 0x135c67f802d08ba 0xeac60d82db03f6 0x38c43582211182 0x526217808f0002))))) (q (q (q (q (w 0x543a7870b14b1 0x52421984510afa 0x306c01684d705b6 0x33fc43582211182) (w 0x4071808f0756 0x338a00ac29503f6 0x1274250814996e6 0xeac2198a970afa)) (q (w 0x15d461142218112 0x31347168ce319be 0x122c1e282dd096a 0x26941108ac9085e) (w 0x1174381870913be 0x128c65a42db8362 0x10b42428ca3008e 0x12da13acac904ea))) (q (q (w 0xb8c22e85bb19c2 0x12743a289df0112 0x9d454b84430442 0xb6c1c7838d068e) (w 0xbc1d58067048a 0x177c19140678112 0x88622e843308a2 0x15e4528815b1a41)) (q (w 0x338425a89df0e8a 0xf1416e84a116e6 0x10bc1c8848b090a 0x117405882211592) (w 0x39c0698009011e 0x400a829503f6 0xf140a4849e8443 0x289c21985ff1442)))) (q (q (q (w 0x28240d7849d0942 0x11740588067005a 0xa540fd80d30012 0x23c00080e7002a) (w 0x34dc68040678442 0xffc24588a905ba 0x526017845d07e6 0x10c421983c5093d)) (q (w 0x1efc26b8149085a 0x1174058801500ce 0x39c069802f011e 0x282200ac1fb0002) (w 0x29641c7802d047e 0x12d417d87330e16 0x12845b98ce1120e 0x114454b87a7093a))) (q (q (w 0x11741d580b1085a 0xbc455829503f6 0x2400a80d30f92 0x293a033c0890002) (w 0x5441b8427144e 0x2400080e3011e 0x2bd2033c3c500ce 0x12dc17d87330e16)) (q (w 0x24245b98ce1120e 0x1274250848b05ba 0x10bc2188a9707fe 0x20dc0d8889300ce) (w 0xa5400a88ab0f92 0x34c07180e703f6 0x11741d580b1005e 0x2240048001011e))))))) (q (q (q (q (q (q (w 0xfb474983c0802b 0x1002033cc310392 0xa4013896d0a9a 0x23c00a80f118f6) (w 0xefc1fd8484804f 0x11c41ff86c681c7 0x6c60fc889e8293 0x25b42178a9700cd)) (q (w 0x54004808f0756 0x224260800101ca 0x12f426086770c3e 0x19a0fcc0270292) (w 0x284c6188bb10b62 0x39400a8009011e 0x11cc20085890002 0x9c0a481f9077e))) (q (q (w 0x20744248720804f 0xc841e284270b3e 0xb743358a510c3e 0x2adc11e83f308ba) (w 0x1284200804d0472 0x248c29a83a680cf 0x1dbc33d88f50fde 0x40c0338a47149e)) (q (w 0x2422e80b102b2 0xe4400a802107e6 0x35407184850916 0x19e0478001004e) (w 0x19c1ff8cff103d 0x4013808f01a2 0x22645408924804f 0x1d94329887f1246)))) (q (q (q (w 0x12ec3968a470ede 0x11740588431078a 0x121c24e80150042 0x97431c4067811e) (w 0x1c2c1c58d550996 0xdfc4ea8a530cd6 0x58408187330372 0x315c25d815902c6)) (q (w 0x2dc421683c501e2 0x19bc24e80670862 0xeac0588021090e 0x9c004800108ba) (w 0xc2c14f85890ce2 0x1a3c04780150cf2 0x12ec0104067804e 0x117405883c50982))) (q (q (w 0x38e16e8e0281a3 0x240a0a4c9010af6 0x2dcc49587211b9e 0xb7452841f985ba) (w 0x23bc44983250a3e 0x5641f881b101ae 0x10cc0a485e703f2 0x422e80b1085a)) (q (w 0xf141c880270012 0x128424580f10042 0x13040478067090a 0x1d143968a0d0052) (w 0x10c400a80d113be 0x13bc07b4001804e 0x3b2004c089097e 0x5632d865f0c52))))) (q (q (q (q (w 0x232441d8e030081 0x2241e1402791ea 0x34604489c080cf 0x271a06bc08909f1) (w 0x22427841498112 0x7e60448b2e8363 0x3da0fdc08912cd 0x22428140f78112)) (q (w 0x9160448b268443 0x32008c0890021 0x224619400d8112 0xa560448c0484eb) (w 0x1562124c0890491 0x224604429f8112 0xc860448c5a85b7 0x25a21bfc0890acd))) (q (q (w 0x22407943918112 0xe9e044845481e7 0x2a5a1d5c0891985 0x22439d43c38112) (w 0x12160448c8a88ab 0x350a243c0891a95 0x2245bd449f8112 0x128e044854a8943)) (q (w 0x11d225ac0891aed 0x22470c44758112 0x12fe0448ade897b 0x29aa18ec0890639) (w 0x22418c44c18112 0x13960448e108633 0x340a225c0890895 0x22455e44f18112)))) (q (q (q (w 0x140e0448e8a89f3 0x1e6207dc08901f5 0x2244da451f8112 0x153604488668a97) (w 0xf42255c0890955 0x22460f43d18112 0x14de04485368ab3 0x29a2b3c0891a8d)) (q (w 0x22411a40a78112 0x16760448612846b 0x26722ddc0890ec1 0x2243e245d38112) (w 0x142e044850a8bbf 0x293a044c08904b5 0x2f462e425b84ca 0xc9c3ae82388c27))) (q (q (w 0x293c0178879034e 0x55c63080f0834f 0x7f4683800b15ca 0x58c0d3861f8472) (w 0x69e12d8a4f005e 0x1d7231cc25b17d9 0xc2c192463b9732 0x1be4199833704fe)) (q (w 0x18ec55082cf0dde 0x2b9411d8a9b036a 0x21e431c81e903fa 0x224c527815d005e) (w 0x96c0d3839b068e 0x293c0d3839b198e 0x24046d481a784b6 0x19e4477425b8ce6)))))) (q (q (q (q (q (w 0x36ac0d384c98992 0x264a12dc25b1212 0x18e613283190eba 0x9945cc88a51732) (w 0x2b743668b0e8c87 0x7f419b804d0dfa 0x1fac089823903d2 0x159c6cc889306da)) (q (w 0x96c406887909c2 0x28041a3802f04ca 0x37b46cc433797ee 0x28045fb833706de) (w 0x19c4477433784ca 0x8ec0da89d90242 0x366418887c9016e 0x96c4068893194a))) (q (q (w 0xcdc1ca82e304ca 0x19cc0178879060a 0xdb4264890886db 0x19be18588ee8993) (w 0x27644e581210c52 0xc440da87c9016e 0x326c6cc823b0b5a 0xbc12d880d10f2)) (q (w 0xe541718643120e 0x9941b688d11212 0xe562648893066e 0x2940108e970615) (w 0x1b244bb467790f2 0x294405282930042 0xd5c089867711de 0x5bc08181090fd6)))) (q (q (q (w 0x13244498395064e 0x21e4480836d1212 0xbc321825b101a 0x24046d4833705c6) (w 0xc9e0638e6284b7 0x102c07e866701fd 0x30641ab8036866f 0x18721b6c53d04be)) (q (w 0xe5671d8cc5080a 0x13261d183a517c1 0x1722321c2250edd 0x1dcc171865b0b5a) (w 0x2974132849f1402 0x190c31484c910aa 0xfc433988d909c2 0x16c46a6876e8b93))) (q (q (w 0x17262e488d51732 0x230c26a8b230965 0x18ec219844d11aa 0xe8c1cf82391be6) (w 0x4052464384ca 0x396446a46679726 0xc2c1fd8589052a 0x1f0469e88bf0a56)) (q (w 0x2c4000810501b6 0xb141d1839d0742 0x201433384cd079e 0x37c1e046778722) (w 0x26c33b43c18722 0x22ec1e0839d0cce 0x994653888b0c86 0x199a04dc5c90ede))))) (q (q (q (q (w 0x190e5d485c9852a 0x5c433f8da50f81 0x1d943f188c30c1e 0x1cb429e85330e16) (w 0x31c36c881d0e66 0xe8c1d283a1073e 0x201469c81e48cef 0x26c45184b10cee)) (q (w 0x19cc46c822507e2 0x197a33bc679117e 0x235417684c914f6 0x30c459e84cd0b5a) (w 0x236433b88bb0cce 0x162404d88a30ce6 0x1f8a33bc76f07e2 0x4340ac8abb069a))) (q (q (w 0x2f440287c102ae 0x1cc436c80b1018e 0x18543b487670d56 0x19fe1d183a504fe) (w 0x133446a84330469 0x263c29a84d50a3a 0x33943f188c3117e 0x5640b281c50376)) (q (w 0x55c3e0810d1572 0xe741d080b1017a 0x228c445867f0746 0x147633b876f0136) (w 0x148c0e28ce5117d 0xe741d0810d1572 0x1e843f1468f8746 0x374c46a815905da)))) (q (q (q (w 0x26c4518ae70206 0x2b32356c1571116 0x31ec3e08a8b05d6 0x283434781570d5a) (w 0x1ccc396870b0dea 0x228c162851d0db2 0x12c433b876f0136 0x2c34196893a8a3b)) (q (w 0xe2a347c2eb1b4a 0x228c49d8b61065a 0x23646b9850a865b 0x374c31e84a7184a) (w 0x23542d8837b1b12 0x1f0419682e305da 0x1c2c36786f50d1e 0x201406386d90e66))) (q (q (w 0x228c258867f0a3a 0xcb633b888b0136 0xf3c1ce896d01ad 0x11440c4437b8cce) (w 0xdec0a983cf085e 0x129e04d832d1176 0x22fc25384bd15fd 0xdec3e080b701b6)) (q (w 0x19dc44583a30742 0xcb445d8667079e 0x129e0da89d286f7 0x2c406a8c770f82) (w 0xe44217823f0bfe 0xdec40283210782 0x1dbc19688bb079e 0x219204dc09b1146))))))))) (q (q (q (q (q (q (q (q (w 0x188a06ac3a30742 0x26c464432d899a 0xe8c1d08e888137 0x9941c788a286f7) (w 0x10cc2d68609047e 0x1d143b9857d0cbe 0x12cc39989df0e16 0x12f61d1839f09aa)) (q (w 0x1a4285c9df0725 0x188e31f866a8a3b 0x268a31ec4f30ccd 0x215233bc3a3073e) (w 0x232233fc8cd0bd2 0x1f8a347c8cd0bce 0x148c402811702be 0x148e1d183a101aa))) (q (q (w 0x233204dc09b0d1d 0x1dbc46446ad8bce 0x1b5e2dd85828d8f 0x230c3f1815f1009) (w 0x1e141bd825f01aa 0x1c0c38286f71366 0x8ec171823f0712 0xd3c36381c3014e)) (q (w 0xbc45183f11116 0x22fc46c809b10e2 0x1a3c16e88c90616 0x30f46e9867e81ab) (w 0x135c46a87c1061e 0x12cc33b80b1099a 0xe8c1cf88bb0ad6 0x25321bdc09b10e2)))) (q (q (q (w 0x9244df4389869a 0x894363439f8cce 0x1d945688d6c8ad7 0xdec25e872d05c6) (w 0x16c463388d51176 0x16244cc85e7119a 0x230c06a83a3074a 0x21c42b588550386)) (q (w 0x296c1c7437b8136 0xdec46444bd8e16 0x199c27580f686f7 0x12fc56544eb879e) (w 0xf3c1968aca8ad7 0x1d9c466852d0e62 0x18a426485e71686 0x162445f88d91d1e))) (q (q (w 0xe8433c86731192 0x23541bd83a3074a 0x1b1c04d887101aa 0x16b43bb8aca865b) (w 0x16242f38999119a 0x1e0c342852d1192 0x13241a78a5d0ee6 0xdec01788a30c52)) (q (w 0x26c43886c701aa 0x1d9c39e85228743 0x13261bd8671117e 0x34fc194817115d5) (w 0x1a544f58d6d09d2 0x183c30a862704f2 0x3446a486a70992 0x23642c48beb0fca))))) (q (q (q (q (w 0x70c196888b0742 0xe8c1d2839d11aa 0x1b1c1bd80d5005e 0x1ab2196c09b10e2) (w 0x35446485891902 0x26c43886c70386 0xf2c033409b865a 0xcb65da815481ab)) (q (w 0x197c32e862d0dc1 0x39406f88da86f7 0xe761d3858281cb 0x14321d0cb1502a9) (w 0x2a543de43a38c7e 0x1d3c3858a05071e 0x14bc5b143a58406 0x30c21d3c09b0a62))) (q (q (w 0x12621e5c66707de 0x32bc45440e181c2 0xb7449543ef9156 0x13a626b857c8993) (w 0x2b72291cd851b85 0xf3c3584415882a 0x199c27d871a8b07 0x18b64f5802c8c1f)) (q (w 0x19de459860b1271 0x34bc33fc6711255 0x1a1644d87f1102a 0x1b345b0849911cd) (w 0x19c449589fb0dfa 0x9fc3f888150116 0x4e40a0812f1136 0x36da347c881021a)))) (q (q (q (w 0x504305889b021a 0x1ab6016812f1166 0x24404589eb0d1d 0x31c1168b608d1f) (w 0x126444088e704fe 0x1a3c01686ad005e 0x4e440a808b021a 0x8b618581411136)) (q (w 0xe341c581d30545 0x93a0e9c70b0d56 0x2a0a151c09b0326 0x34b43f8468f92ae) (w 0x205413c816d0d5b 0x4c60d84988d63 0x2052363c0050016 0x70c54546ad8d5a))) (q (q (w 0xb4395c00b0db3 0x1f3a39dc91f0bd6 0x8fc13b8eb30d62 0x7f45458239036a) (w 0xa6406381a9035a 0x55c40a873b1102 0xc2c45985eb005a 0x1400580131836)) (q (w 0x239c116891f1136 0x145c20f892b0d8e 0x13a41ec83c68353 0x1cc44d2871d1daa) (w 0xb4402f86f3167e 0x8f408081b5161a 0x240c38f809b018e 0x1ab40b781770f9e)))))) (q (q (q (q (q (w 0x98c40a87ab018e 0x239c116883f02ae 0x220428b841f1256 0x7f43b7839b005e) (w 0xac414c81ad055e 0x247c36381a9005e 0x306c13c830b1136 0x6a6002800b0026)) (q (w 0xf1454581b515ad 0x9fc06384310cf2 0x19e44f5889b1102 0x1174185800b0a4e) (w 0x205423f88e7012a 0x291c047822d02ae 0x12141cc82c2811f 0x189c1c688b3072e))) (q (q (w 0x173411c8611047e 0x13a214cc33303d2 0x182c6768ed512e6 0x24aa158c8e70162) (w 0xac4338815d0fb2 0x1be43b287030532 0x27243668731134a 0x6d416886f30dde)) (q (w 0x32c0468a8b0f9e 0x55c05880df010e 0x291c116891f0016 0x21e185889b04fe) (w 0x2c3778c0f05a1 0xc2c44d827f148e 0xb6c33542998162 0x189c14f852b07f6)))) (q (q (q (w 0xb8c6988b2d0176 0x22cc1a782c5123e 0x2f5444d86711256 0x24ac459827f0b12) (w 0x1f3a158c89b0ce2 0x2c414c82b10b26 0x24ac459830b0026 0x226c116808f0ce2)) (q (w 0xbac05b8bd48533 0x25c04f87cf0563 0x226c18588b30532 0x24ac0d48087102a) (w 0xa66116808f0ce2 0x1ae40bb871f01f9 0xc2c6bd86f30932 0x2dc04c82991136))) (q (q (w 0x6a404b809f0f9e 0x21c40a822d011e 0x37f40a78d588133 0xb8c178892906e2) (w 0x28c04f87cf0132 0x6a4047822d012e 0xa5204cca470532 0x2f8c38d829f1b16)) (q (w 0x2640b780ef0796 0x2c00980050532 0xc2c116808f0b12 0x19fa047c087058a) (w 0x183c47380c71a5a 0x1fc444d827f0b12 0x205404786850f9e 0x2202043c30b010e))))) (q (q (q (q (w 0x19e452380870e56 0x2cd44dc8388810f 0x26622d87a0811f 0x34242bc89a512c9) (w 0x182c459889b12ea 0x240a0a7c929005e 0x8140a781a982ca 0x24c048810d0196)) (q (w 0x49c04380051c7a 0x25d40d440938dca 0x32e3728127010e 0x53e4738c0b0dc9) (w 0x91a0d4c4650d19 0xfcc3ed873703d2 0x1ec2bd8433085a 0x24ac5238161075e))) (q (q (w 0x22cc30581a905ba 0x43447b890f107e 0x21c0028e3d1136 0x240c093814f0fe2) (w 0x1b9404980cb02ca 0x70c441409382c6 0x239c4b58b248197 0x13442ea8636829f)) (q (w 0x1a434382a709b6 0x277c3c282cd0972 0x2f9c38187051392 0x14f46c082eb1636) (w 0x5ac3f8892b1166 0x53c481815f05ba 0xf141e788e7067e 0x23dc005891f186e)))) (q (q (q (w 0x220404987cf010e 0x13220d4c09b0196 0x3b544ef87450406 0xf141e788e712d6) (w 0x1f3c04388f7085e 0x10cc06588810126 0x136c25c42058352 0x117c381843d13be)) (q (w 0x14f4175881d1636 0x1fc44598403067e 0x5ac1f9840111ce 0x10b41e283cf02be) (w 0x240c16e892b186e 0x22040d48433040a 0x23dc487800b0196 0x26c04987cf010e))) (q (q (w 0x25d42bc41a9948e 0x1aec035838e840b 0x22cc39982eb0e16 0x22040ae812b10ba) (w 0x23dc0ab8a9d0162 0x49c04987cf010e 0x6a4473896b0f56 0x2962035c15b0126)) (q (w 0x57c481422d85d6 0x82c344406b80d6 0x240c38f89750e5e 0x239c232809302d2) (w 0x1ac04388f70352 0xf34017818a8417 0x24c04388e70e3e 0xdc617580988533))))))) (q (q (q (q (q (q (w 0x22041b8816b1165 0x7940f98ede872f 0x291c1128157011a 0x2a7419f83971136) (w 0x1fc447380930f9e 0x6a4035820b0532 0xb1405e8396811b 0x22044f58a46872f)) (q (w 0x24471e889b072e 0x82c14c808d0116 0x14473806b0fe2 0x1ae0d480930f9e) (w 0x1ae03580df0721 0x1e82045c25f123d 0x22c495408d85d6 0x1c7c102408b85ba))) (q (q (w 0x13d426340919206 0x24e47380cf0902 0xcb405c81bd11cd 0x13240358815069e) (w 0x21c1f8889b13d2 0x5c43e7806b102a 0x37e17181771166 0x6a644d89e91ac5)) (q (w 0x220416e892b07e2 0x205404380df040b 0x22cc0b887cf00d6 0xb5c31840df82ee) (w 0xa661a784c88417 0x1841cbcd6d0059 0x5d43d5806b102a 0x22cc102829701be)))) (q (q (q (w 0x21c0b881770f9e 0x194406fc06b102a 0x291a102c67d010e 0xca2102c20505ae) (w 0x2541458ca51632 0x1ac017859713d6 0x165a04ac00b01d2 0x3a40358095187a)) (q (w 0x13442a440958016 0x36c3bc8407096e 0x271405c86cb1ca6 0x205447b890f08ca) (w 0xa2e04d87cf1136 0xa2c47381750129 0x5142b9806b010e 0x814495867301be))) (q (q (w 0x1d94635409582e2 0x226c4f48bb6840b 0x26dc279871a8517 0x22cc175828b0cce) (w 0x5c41fc87cf02ee 0x205406f80951102 0x75216bc08700d6 0x17438586cf0d76)) (q (w 0xca604d812b0e66 0x20c429c83f519a9 0x17c61b8697078a 0x2c586811f123e) (w 0x23dc487883f00e6 0x26c0358815010e 0x6d41e2889c8733 0x1de46cb84bb078f))))) (q (q (q (q (w 0x11941cc86cb0de2 0xbac19484db09a2 0x5dc45981750f56 0x37c04a888107f2) (w 0x21c47b806b102a 0x5c43e7883f121e 0x24aa16bc2d711ce 0xbac14582d70ce6)) (q (w 0x1f3c1fc81771166 0x37c04a888102e2 0x2560358815010e 0x1b245068adb11ed) (w 0x36c40aa86cb0ef2 0x1ac40a8087012a 0x37c27588e681bf 0xfe427a8be281bf))) (q (q (w 0x31c47380130016 0x14035881501be 0x1624658871a800b 0x21c32840df98de) (w 0x37e002888101be 0x1c443e780811251 0xab42e380b90c4e 0x14f406f88e708ca)) (q (w 0x36c43f888f71256 0xbc4598087102a 0x1ac04a80051102 0x184537802c81bf) (w 0xbc459889b0c16 0x2546d880051102 0x5ec3d580b1010e 0x1ac40a80b90f9e)))) (q (q (q (w 0x1f3c0bd87ab0416 0x1444088150172 0x1de451e420b80d6 0x55436486cb141a) (w 0x36c447b84650416 0x1ac04a8087102a 0x13cc2c485828417 0x11d216bc20b11ce)) (q (w 0x239c00580e90ac2 0x37c00288810416 0xb5c51c839d01bf 0x239c00288810026) (w 0x1ac0c040e98416 0x14440802f012a 0x37c29b40e981d2 0x239c07484f51476))) (q (q (w 0xb7406fc0130416 0x1c0c3b5869e81d3 0xcb449a82a506b6 0x31c42083271692) (w 0x14da0c0c8811a62 0xcb41718d310c46 0x82e4598881018e 0x82c14b80cd13d5)) (q (w 0x3a46c08061005a 0x5ec3d5817d1166 0x2546d880130126 0x37c043806b102a) (w 0x243c41f81808417 0x8bc31641819166 0xfc4074889b1256 0x22cc0c08297019a)))))) (q (q (q (q (q (w 0x239c0bd87ab02fa 0x1cc10584f50a0e 0x2546d887f111ee 0x37c043806b102a) (w 0x60614986c881d3 0x141412484550859 0x8fc5048d308417 0xa4c38282d91636)) (q (w 0x360449587f1123e 0x20546d888f71166 0xa942e985ba854b 0x21c009852d148e) (w 0xa9604a806b01d2 0xb8c16bc0c70659 0x206040866b1102 0x18fc2b881491705))) (q (q (w 0x82c6d88d810102 0x24c45982a505ba 0x205404a80df01d2 0x206009808700d6) (w 0x28343c2808b1135 0x22e36483f10df2 0x30a2040c17d0101 0x23dc01788810116)) (q (w 0xfc433b408b8f9e 0xe22049cdb11102 0x1be417b82f3130a 0x2c5c364832d03d6) (w 0x182c47382ff0172 0xb141f881bd1136 0x22c459891f0126 0x243c03980810f9e)))) (q (q (q (w 0x205404a8db10fe2 0x20606f808700d6 0x22cc4408d3105ad 0x80c15383a68117) (w 0x25143a2865d0af2 0x1dc4365893507b2 0x31c5b08b33129e 0x22044878d310127)) (q (w 0xf7c1d340959252 0x197c2bc8203054e 0x24d44a287450cba 0x5544a78b490d96) (w 0x3a604d86a081bf 0x1c5a0dec09b0761 0x26c418420b8136 0xb5e04d86d4854b))) (q (q (w 0x18da16cc09b0d2d 0x26c02042f38136 0xbde04d8b3e8083 0x36fa194c09b0a25) (w 0x26c6e0435b8136 0x1d604d80748713 0x64205fc09b017d 0x26c2a041918136)) (q (w 0x49604d81248733 0x12421cec09b0ab5 0x26c0ea43b18136 0xf2e04d871283ab) (w 0x192127c09b049d 0x26c07c40658136 0xfd604d8a7081f3 0x37d20c9c09b0325))))) (q (q (q (q (w 0x26c11b44038136 0x26e04d8336846f 0x199c1e784ed01ed 0x101e1958462866f) (w 0x1782139c15304e5 0x2e64202443d805e 0xaee25882ba880b 0x2ce222dc2c50d7d)) (q (w 0x8ea23ac66710b6 0x12060e189991a66 0x1624240876f1131 0x1dba242c3ff0616) (w 0x374a248c3ff0902 0x32ac258c923061e 0x26942be84cd09aa 0x10cc2318a150e12))) (q (q (w 0x27dc2168add1202 0x1244492802f1162 0xc2c2c48481005a 0x11a41db848507fe) (w 0xffc18585890902 0x120652383b78cf2 0x7d457c44859dc2 0x288c0e18dc516de)) (q (w 0x154c13b4491805e 0x162424844c7805e 0x12461db8a470616 0x8fc2818ae70e45) (w 0x1ba411d8e770162 0x35240fa84a108c6 0x288c56e80a10386 0x25045b68ccd078a)))) (q (q (q (w 0x124424082250862 0xc0dc84850b12 0xbc1ff800b001e 0x1f42240c3b70616) (w 0x24cc2ce80010386 0x120418583ff001e 0x19c433c83b7148e 0x120610784c4876f)) (q (w 0x121606389db16c1 0x298a248c9dd1019 0x1f5c53c880d0a8e 0x131669488031036) (w 0x1ee2248cb250921 0x13267338c47018e 0x13142648469030d 0x6e4024823d036a))) (q (q (w 0x4342da80210ce2 0x50c099813d0616 0x132450f44c5876e 0xb6c21084908993) (w 0xf142628089099a 0x132422184330862 0x4cc0dc800f15ca 0x12411e81b50ce2)) (q (w 0x4340a1813d0616 0x10b41db85b50042 0x6e426489f707fe 0x50c099810d07fe) (w 0x841858671027a 0x8f40da83b70b6a 0x27940aa41338092 0x399c50f8c4704fe)))))))) (q (q (q (q (q (q (w 0x287c0638c468923 0x9940108491098b 0x2b9411e81b50266 0x1240a1813d0616) (w 0x1262da83b7021a 0x294c03e81af0a55 0x16d41ff842d0016 0x179c65541338092)) (q (w 0x5e42108b25029e 0xf1412d813302ce 0xffc21684330862 0x50e1db85b50042) (w 0x1b3c17f8b3515b1 0x12ec7338a1f0e66 0x14ac210817708ba 0x50c25f817d02d6))) (q (q (w 0x19e421883c51266 0x8400783ff0092 0x326a0a1c3b70b6a 0x8ec4f3814f8b3e) (w 0x19c4218814304ca 0x53c11d414387fe 0xfa46cb886e829f 0x59e38586f5071e)) (q (w 0x31c13f8a7f1031 0x12ec4f68be501da 0x8439987690966 0xb8c085820e82f3) (w 0x55c329817902ce 0x2ac22e8001093a 0x169402d81b50b3a 0x53c11f85ff115e)))) (q (q (q (w 0x8421883c5001a 0x162433c8671076e 0xc421683c30616 0xc49985b504ba) (w 0x124234814313ee 0x16e265800f07fe 0x2ae0fa821d009d 0x2ac0278ab700d9)) (q (w 0x1b612483bc809f 0x37142dc807104ed 0x2ac02782330b4a 0xffc1858589085a) (w 0x13e02d81430092 0x108410f8dcb0901 0x2ae010816d02b6 0x311c381827f175d))) (q (q (w 0x42a0a7c38b1cce 0x3d40c280a900de 0x1bc0b089bc80df 0x11f40a782e30cda) (w 0x112c03680ab0372 0x10b421983c5199a 0x50c18586790ce2 0xedc2cf81b500b6)) (q (w 0x8ec0fc81bb0862 0x7a400185b50016 0xffc024804f0472 0x9fc733406f801e) (w 0x55c50f80c715ae 0x14ac22e8001188e 0x6d40378133097e 0xc2c02d804f0476))))) (q (q (q (q (w 0x16d401080490cf2 0x3c2188933078a 0x291a024c3b707fe 0x13e02483ff13ee) (w 0x193202dc049148d 0x62c0818dd30ede 0x13c02483b71b6a 0x10b41e1806d0616)) (q (w 0x19c4499829f0a5a 0x61c00783ff00b6 0xffc499804f053e 0x353c491406f801e) (w 0x249443f88b11132 0x5e4385876f0153 0x42388db50ca6 0x1b4037852b08ba))) (q (q (w 0xf0c33886790616 0x16c218842d078a 0x3c02483b707fe 0x7b44094001809e) (w 0x16e024804f8ede 0x36d40b18add01e1 0x2c001800100b6 0x291a000c3b707fe)) (q (w 0x6024800108d2 0x1245238469009d 0x6000805b827a 0x26a037c1c30979) (w 0xb6415240ab85e2 0x3c6166862b0502 0x2f1207ac1c312c1 0xfc19a410385da)))) (q (q (q (w 0xf41c6403f8666 0x36c37c8c48807b 0x2d8423281338d92 0x16243078021018e) (w 0x4f613f82c5123e 0x50e058839108c5 0x226c13f828b0ee2 0x17405f414f93d2)) (q (w 0xd541038686817f 0x1dc00b812482cf 0xec203bc03901fe 0x15f41f080170a62) (w 0x269407f80fd0af2 0x2d2401c86f30d72 0x26a092c0b7059a 0x15e42be8017023e))) (q (q (w 0x1b344d280ff02aa 0x2d0200bc0b70d72 0xa1c08f85310c1a 0x1ad437382d9037a) (w 0x1e424d809d0d66 0x3fc07e83e30032 0x3c41ce4079854e 0x47c00e853107be)) (q (w 0x1d3c0aa85790afa 0x1e435b86bb126a 0x29dc32f82cf054e 0x49400b877b0de6) (w 0x25a03cc4e7016e 0x31640cb409b8aae 0x3c61d488ce813b 0x3c2092ce1b0ea1)))))) (q (w 0x2c416840f18bce 0x61610681d282f3 0x1dcc3098bc70cbd 0x12e439989df0dea) (w 0x2f42c48e59078a 0x19785e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1794187),(2,8855450546118566215735),(3,139104932995288),(4,119311441272983),(6,98967590600843),(8,98967590600851),(10,7626810007714493832351594782195768),(11,71281879755114352782148243267682295833),(16,14362787926),(17,12619041168280206852168),(19,76170369934110013145153623),(21,118210050777247),(22,1425454),(23,1581239),(25,136903694557337),(26,1013431425616298014),(27,69288159443515199456957111334787563537),(29,914332990683046054),(30,34759015660898587941142554),(31,1414163272303001611),(32,284758249148939982398984740898),(33,2332739577330310856679650824142879),(36,14698274955),(37,559613883976872751732485529655),(39,11678236816),(40,132505111371951),(41,74961296707196870690463775),(42,114362967793803),(43,66497856833785376934101131),(45,14698111115),(50,1697253587065287819270),(51,116561924391106),(52,12618117929805699014681),(53,131952066846832),(54,66196695470210570413162650),(55,1950159255709950008),(58,309515236545769524621889232925),(59,3189387694596430508562082382811116754436300822),(60,164713282907300581937537245383196120678425),(61,7159938205905548295122350609023005),(62,1080987070703943824),(63,14564114486),(64,131956496031856),(65,2028471242300489109506482273075206),(66,1116995523670524024),(67,131956093378672),(68,1121528812863365295),(69,5030631850959625708466891609333786),(70,11806208973589176360985),(71,2398342469450127876118),(72,871582331471207838678326116464),(73,164715609117155299606560010449384571658266),(74,2765619107595204950145381918234197714673066010),(76,34759015656393339046174742),(77,4422102624257213091369524367876211),(78,94018043199622),(80,100613031985198),(82,14497276054),(83,1085468677548400754),(84,96723363845181756778397802),(85,25577627984503713000143540547558546620623458746374),(86,16174882930),(89,12281446446),(90,1441218405574606903),(93,16711958729),(95,14351814606019314769937),(97,132506721984657),(101,824254949747744882),(104,1139534415615557826),(106,116561924382914),(107,977399330331181209),(108,7932964726946336424000),(109,3357676757270472679446),(111,164715609117155299606559870837244756705302),(112,120410953146515),(113,981847398043885661),(114,9298127374490807648380),(116,1823976541990764550),(118,9298276029016866521177),(119,963870386419859607),(120,15101091947),(121,98968060395688),(122,1121528810648805551),(123,14564360390),(124,386577386038335467288713041540026365878298),(125,130306356625602),(128,1292586425275572246),(129,7626953570371634206016490975977494),(131,73752481730198266766049433),(135,76171514199743421360849076),(136,1013429227599626264),(145,136905573720233),(146,131951194357894),(149,12618090910408166268950),(153,5821316502922524411052459508842518),(154,707150362641645626),(158,4868157149289172022564564527996954),(161,12482953239),(164,123709286916290),(165,37782510941179011878084630),(166,1941675),(167,594277112176858300195111624735),(179,114859537981668596111482906),(188,1396198901304148006),(192,86745039725303814443991066),(194,71946777736454542019397130780798230570),(199,427413762655321143917864083924467887513646),(200,247605841542286926641138581510),(201,117578587760863920896786449),(202,873790146729820294),(203,4464630028179209642009),(204,1121499123901980838),(205,124804368777350),(207,14905419600110310195234),(208,74962256271182567629209734),(209,873793445264703622),(210,873797843311214726),(211,8892339555959890501728),(212,4868318102953192130084776423186457),(213,4464621025927757307959),(216,1013429227600052418),(217,596749967690269139898234003485),(219,1324083581899038726),(220,1135012671697158205),(223,124257096310953),(224,1544801199621603384),(227,36573843362474465589395478),(228,1017931725500956806),(230,1012672734756945604285275889698),(234,3568508561317665567577431767834423411974782986),(236,12618090910408166268998),(238,9187564045975093166254),(242,7896048731246677614638),(243,76171477306277264442646680),(246,11678122015),(248,13873000950870357991480),(253,1117024664151457990),(254,102266125508746),(256,74962256271178172066029683),(257,1585335794821455960),(258,126034796857414182844719159),(260,960738189015586725194300145681),(261,1824012830304206920),(263,1116998272919207993),(264,9150404801458388541468),(265,10201473048),(267,123709487775768),(272,1121520016837673154),(273,71636972226331059042861204),(276,11811561511),(278,11806208971389616201745),(279,4612095881731566329887),(282,9187564034978768814194),(283,14315123814493904920648),(290,1013429226861772953),(291,1080957378721488945),(294,123616834470152191827386402),(295,14315123814493300858897),(298,2271877479334687806636249575604240),(300,9150449851753615007760),(301,123158255755360),(302,16174669993),(303,940939013525403961419945697309),(308,767579045237236939775961128998),(309,1067452079545901224),(310,16174997654),(312,16175079495),(313,981886983817388059),(314,9298280541962209165506),(321,15101141190),(322,8892339546062943649944),(324,824242854582894622),(325,4868318102952823195198354429829142),(326,100617462112370),(328,127558516859049),(329,126035128862779262621941786),(330,1121515618656944322),(331,100617327632498),(332,8854950627315118743611),(333,819754100241612915),(334,76473265944722270825103475),(337,47521929330456865675567448685990297617),(338,1747451636638908488),(340,6715331001493094449206),(341,14020966716625669070901),(342,3394610782210705539094),(344,37783174906860529969782809),(349,8701708382996231959396763923308599),(355,37783396443450693088903193),(356,576930535424586147048366473271),(361,1116998273120755879),(362,1080992018237546640),(363,1769969634775760968),(364,1751918947952836614),(365,1121515617918664857),(366,2072690),(367,1139547611030298790),(368,8597025012095827361942),(377,36272091640008665385730100),(378,12802558334100885135386),(379,15089702383366206349318),(386,139104395567159),(387,711652309847171095),(388,1843401),(389,1794162),(392,8892199941622327533721),(395,299616551602849651702133833759),(396,9187347845152077373612),(398,1121498023584948377),(400,14429708423),(401,3579064714901121007638),(402,8265123215508995792923),(403,26296534919090934823247901),(404,7626493056676983223126425174900808),(406,2398346976348290105366),(407,9150422796064212107291),(408,36573216069575573567225887),(411,2040023),(413,1121528812326428718),(415,8855256894083166822423),(416,138554640179401),(424,9298127392634360291392),(429,14942425704640249831496),(434,9150548933144977547322),(436,131953476337832),(438,38094624035527350563450348921659253937490962391057),(440,34759015656392787545497622),(441,9150566931048664883227),(442,26106216547),(443,37783396492985339442855992),(444,515017816207050917526622363670),(445,62476170258213150084138149229938180130),(446,9298023808194401697969),(447,1139532215182966941),(448,846825948315481241548315213846),(449,36574286156395326885986360),(452,15053106169082507141192),(456,1761430),(457,124528251687765581784162329),(458,76171514199767610885062830),(459,101167352135726),(460,15052993577442286829597),(463,121510464929986),(464,2213875024314985824278),(465,616568194535689516738900328562),(466,3772978842397303845547785587269680),(467,2515308503280075556285756197109812),(468,16175079619),(469,8892344074404938547394),(470,138554639777961),(471,433308333595606013040101122074),(473,132506990690505),(474,132503030833198),(476,1008925627905581208),(480,968370688653254790),(481,132505379938498),(483,7718101031),(484,626472924403049027166778343576),(485,15052993577442018517068),(486,39881383673095563170576202846341627991),(488,124259243835566),(490,124259243778183),(491,503638508511097502809284319162434658304034),(494,477898052143236709364611104790),(498,15237528551280588808214),(501,96768634216494),(503,554663031141132083086733344794),(504,1532018),(506,143617366974359995321851920390),(507,12765628834200420605963),(508,1013393482733314071),(510,104576695600647841765367834),(512,119860459298954),(513,2535548817784198423395765091368994),(514,1121528811319894190),(515,14362001467),(519,1085473625216540847),(521,7505115550092362133623752429551632),(522,119861197455498),(526,573076715654437772499558040654487638048822),(527,16980508762),(528,963870386419859479),(529,123709823778905),(530,1135039612819472525),(533,9298244477428579008657),(542,123709421002775),(543,6862873374452841963543),(544,8043618185727237677083),(546,981899631020613770),(549,116562259886225),(553,1139547611097473229),(554,121510599155912),(555,75264524565531179363991704),(556,106394770294026689950908432),(557,6490975243523901606472836494704662),(560,2332724718724998253256490438705158),(561,14362820694),(563,1139547609419415733),(565,55314813170795068648808479),(566,36574249204354882658844697),(567,12470512453668838203410),(569,118211795902578),(570,981902926334279795),(571,120410819158130),(573,117112149532786),(577,981902380739747955),(578,3210102802481504575514),(579,842273747646120104),(580,9150593986729276547159),(581,981902380672106611),(582,4543799557759496850596632258363447),(583,846853145309220564801958363154),(585,1044959370579157166),(586,4612122915974116999197),(588,120410952876179),(591,7121294495597609738408),(592,98967590625448),(593,1085491220087267522),(595,6161505284834560516118),(597,76171514199759365017714803),(600,8892303521663098486890),(602,1085484071986446530),(606,1950154857059459128),(607,1013431426891710658),(608,98967791960232),(609,66497856869814173953056908),(610,1080963976730959895),(611,594267440659900176538755268723),(623,12684992558),(624,138554639917225),(626,98967926169768),(628,1585320400987488281),(629,1843415),(632,824257699667894444),(635,1121516168412733555),(636,98967590600871),(638,1139547610493493461),(639,11807033205447031865392),(644,8892344055711025979558),(645,103674281299413228520480793),(647,1121528813467312242),(650,8265123232005697019962),(654,596749967542677170711024820249),(655,8892375600152152965314),(657,6863017558367844589683),(667,1013430876934668482),(674,837748699420811295),(677,120410751910033),(678,1085489020661153906),(679,15637749806),(683,981904030141407347),(684,1121528810447405224),(686,9150296712869919252510),(687,11408883751),(689,123707273224246),(690,326708295050078089514040086137340563300439),(691,869298644482121896),(692,1022573837773095336522956595222),(693,8892344073855182635202),(694,1135030266232520860),(695,309520072913274905323253260317),(699,3579082731499056414794),(703,284753715308082447079826571286),(704,34759975013195857113899037),(705,1117024664151597271),(706,9298276029017134923869),(707,4340955645010649875449451178524819),(708,1859699),(711,277331515939561726010775109666),(714,119860056416422),(716,9335174032310597722306),(717,27506309415048039130251290),(727,1621357445551554600),(733,139103322218704),(734,1121528812863619241),(735,1117024664621220008),(736,103670001262959567227592760),(739,37783211917454912755327005),(740,136903627735234),(748,138554640040103),(751,8892344074404871372994),(753,1117016414861123641),(754,36574286205931623916429337),(760,4612194978517769224241),(762,4464621025927824416824),(764,37783396492984790827851801),(765,94905288935630121780789279),(766,833266548525621398),(773,8855301948774091194429),(775,1080988169812516979),(777,11437526309087280939033),(779,132506319511729),(780,1121528812326625455),(781,284755831075917288663650066470),(782,9298244505467333542065),(783,56221766019652840129290392),(784,15235178610),(786,1099002567986659442),(789,13872496542212319518776),(790,100617260548142),(791,995415378779332723),(793,136905640812658),(796,9298280541960933941423),(797,1121528811319853227),(798,16711950551),(799,136905641074802),(800,1135043461982617715),(801,136905372655810),(805,828762948495466649),(807,1135043461982355571),(808,138553096355955),(816,972877585674600471),(817,554652149554246349471216975898),(818,1441253589946589201),(819,1769687),(823,123152953507930),(826,9298280537014675341427),(829,1121528812863660146),(832,193528475689048),(836,594267439663483219696270639186),(837,1396146674501804054),(839,1292599620019126359),(840,9335137963375833579550),(841,1966127),(844,11843201539279130345503),(845,16643981359),(846,14315123789751604543522),(847,2312442300355490579888528234397714),(849,10670530583),(850,15089887040847405711394),(851,1085497817492218022),(852,16107405340),(853,3547451),(855,963853891262038105),(860,3514649),(861,3547417),(862,16912449583),(864,1121528813467639922),(865,132505111232679),(866,3547421),(870,3514655),(871,3547423),(872,15168102535),(873,106114751733806),(875,139103322177744),(876,102266863739018),(877,828762947421626482),(878,1751925546499235846),(880,33853797089752859659304994),(881,837770146676269171),(885,11812519982),(886,2892087),(888,3449143),(890,3547447),(891,3383611),(892,3416379),(893,5030592236878516348427212140724304),(895,14020088512500852293692),(896,711649014735487006),(901,3547457),(902,3187015),(903,96722330575308749361905720),(906,1139547609419415666),(908,124528251687765581851271193),(909,1117024664151580787),(911,8855446079355061403737),(912,16107913306),(914,3187027),(915,4612122915974116933661),(919,34760196396652087829258262),(920,3514711),(922,1080944184179867760),(924,539798078894022058797917528086),(927,1562782060006227994),(928,27506272499037494252396573),(933,1589839395187032124),(934,1116972981198831736),(936,80273610948714),(937,9298167881594726481969),(938,1441218405574451217),(940,15570616455),(942,1135044011469701291),(943,132506252083375),(945,10200932376),(946,3416435),(949,1441187618577784849),(950,132502896591017),(951,1425515),(952,3209985700644520189978),(956,3449175),(959,16174858385),(960,9150593986731289845789),(962,3416445),(965,8006323827735697784880),(967,1860035030454681622),(971,1135039612819472587),(987,136905372426409),(993,114359880827019),(1017,972895727683526770),(1035,1103481976277581939),(1038,27808651550416138681237526),(1041,819735405792378934),(1043,837749804301860922),(1045,864771402066083904),(1046,136905372745926),(1047,16643981425),(1052,10552519497145680912406),(1054,1292599620488855608),(1056,10551947485560401289245),(1057,1121523863517569138),(1058,136904365695145),(1060,1135039612819472588),(1063,111611101757579),(1064,1139543211977171160),(1065,1121528810648805490),(1068,9298280541963148452011),(1070,34760196392146288641253398),(1072,136905372442797),(1073,1654919),(1076,12765583798204147130397),(1089,824250001945419890),(1102,13288915059),(1107,1121528811319918767),(1114,136355549732979),(1118,14631354539),(1129,66498779238556251163148428),(1134,12765583798203610259485),(1135,131954281111616),(1137,1134992875118633051),(1140,36574249231378683204780061),(1142,846816880043695580120248672326),(1166,1621353595046060072),(1178,3383583),(1179,37782289463144991978414102),(1181,11437373169657520209951),(1182,9150666047626010296409),(1183,1288079525166702614),(1184,13758972049),(1185,87421711728779),(1186,3449209),(1187,3088705),(1188,9150449853955188408377),(1189,8264979067335235330075),(1191,3579064711049407315990),(1192,16175030477),(1194,4464634536726706651192),(1197,4612172457769041354800),(1198,2892091),(1201,614471),(1206,1679558),(1210,8855419025868775497821),(1211,10551947485560669921311),(1213,1704007),(1215,1585329197751664657),(1217,15101116561),(1219,118209782210714),(1220,11437526296992653131814),(1222,16913408201),(1223,3579078226249758760989),(1224,14430052502),(1225,132502896615594),(1226,2629947),(1227,8154325639884241059904),(1228,127558516924591),(1231,37783396492990289057349692),(1234,3514721),(1235,1589839392301080632),(1236,94905289007702009469853725),(1237,3579082725447916797974),(1238,846816881224440323224990384150),(1239,37783396492986988710199325),(1240,8892393589807691038872),(1241,3383643),(1243,1859771),(1244,2580767),(1245,29319845686888028321480733),(1246,1116992773347090489),(1249,3579082729848245289008),(1252,3383607),(1254,4464634531777360658488),(1256,2629943),(1257,2398324453952576495638),(1258,986393883255758912),(1259,2810167),(1262,3247018808625449877526),(1263,3383639),(1265,15033311328),(1268,8855419042361449373723),(1270,9150593984536427307062),(1273,16711606407),(1274,9150593972441799458873),(1275,16175079626),(1279,14430003350),(1280,1085473625686343855),(1282,37782510941183410327478320),(1283,74959267578856266007511130),(1285,16175079639),(1286,3416411),(1288,41875225666765077449196669880588877850),(1289,1761488),(1291,12765664863547799822362),(1292,1139547611097399465),(1295,16107421726),(1297,12282355882),(1299,114361491644555),(1300,1134992872366907451),(1302,864793938631483456),(1303,9297978754048064987190),(1306,8265123215508995563547),(1307,102816149790859),(1311,16644964472),(1314,1080987070435475600),(1315,1966254),(1317,14020088505352482938909),(1318,15033172015),(1319,15033811040),(1320,1135030266030686301),(1321,1080987070167130256),(1322,1704071),(1323,5050894460773731803735194545209366),(1324,1441187618644942865),(1326,3383667),(1328,4612208495362153349176),(1329,4612208486566060326968),(1330,37783211917445566571151389),(1331,36573585072016539659739153),(1334,1085473625686343726),(1337,33853797130285256305639458),(1339,13872496542762679066649),(1340,9298275992726473170974),(1342,1116998267818156087),(1343,13651153631026661179442),(1345,1585333595798208599),(1347,4464580488031405129753),(1349,102266326794378),(1350,1116976274834137143),(1353,3579078226246335963158),(1358,100615985512595),(1359,616566985941803188153041789019),(1361,94002247481121952548454448),(1362,1441218405574565936),(1363,1589837195895308344),(1365,11585343440663337033754),(1366,7084369466306188484638),(1368,2398346976349900914710),(1369,1008893187614048303),(1372,102266326794395),(1373,11585073225236054728730),(1376,123617277192009961460531234),(1378,9150666048727602757678),(1379,132506722107441),(1381,132506252443864),(1385,11437499272096353927190),(1386,36574249186331140179812377),(1387,26297162157928486757777430),(1390,1761482),(1396,1080969475833340048),(1398,102266863739015),(1401,1585333595798167632),(1402,1441220604597854264),(1403,113643639274792352479641625),(1407,132506252296390),(1409,12885426223),(1411,4543799551110257259754182165364767),(1412,157786428899416),(1413,37783175050993312446734358),(1414,1288077324264357913),(1416,3394610777814538117142),(1423,12282363950),(1424,136905372598448),(1426,3579064714900986707990),(1428,132505110650929),(1429,113647919311233919278841905),(1430,126035128903319903525101618),(1432,12282314798),(1433,3247018808627060531226),(1434,1288061931101593622),(1435,3579060201952221806617),(1436,14430126230),(1440,3579082731499056414746),(1442,32039338462675541940060166),(1443,16175079499),(1444,2066283061724846440470),(1445,132506319249577),(1447,1441220608355999797),(1448,16175079622),(1450,1819479540909793286),(1456,1288077325875011610),(1461,4464634536726975143992),(1463,136904365760681),(1464,15168036999),(1465,136905574195416),(1466,663627),(1470,12214255663),(1471,4464634540575601393744),(1474,1121530461929537689),(1475,73752592536779443454320793),(1477,75264524164657480039145532),(1478,299616249518986732073845473305),(1479,193520556769351),(1480,193528073035864),(1482,136905372827856),(1484,139104932995265),(1486,1878069771875745884),(1487,68311614263863674535338006),(1488,1121530462130839705),(1489,96719895442927891903873054),(1490,72846488431799447537066040),(1491,12482723887),(1493,7047012391),(1497,1441187618846318617),(1499,34758794281953104282992662),(1500,1585335794821431325),(1501,97025189417681388663668792),(1502,9150666047630171045977),(1503,1765472633627410472),(1505,1540345431904157783),(1513,2398346977998698528794),(1514,37783174906860530037088278),(1515,13652184952592550150194),(1519,226511274123320),(1522,9150593984536695742522),(1524,36573585126071831024336951),(1525,15168250022),(1527,7505105637502890508614596360028190),(1528,1558296054712647751),(1530,175934276116540),(1532,864770300876505137),(1533,4612172460518827057181),(1534,1777865),(1541,14429675667),(1544,1441220604597854256),(1545,1139547610493149365),(1546,3579060207452397232153),(1548,981871590654828571),(1549,873796744135131270),(1550,128108339789999),(1553,75264524164657480039145531),(1556,10551947467966604615705),(1557,235851754438736),(1560,15571108055),(1563,14631354506),(1564,138554640236752),(1566,101167352111254),(1567,34760233285634986286137366),(1568,470969905621178990970151087914569603039238),(1569,120407194804371),(1570,13872514559911175979096),(1571,16107618358),(1573,1761485),(1574,106394770266968805148909648),(1577,8080619775119255486618),(1578,132504104591530),(1579,873794544776331398),(1580,195),(1586,124256559382697),(1587,15168364710),(1588,29319808829440772280672285),(1592,11437499272096421175334),(1595,15571017894),(1597,963870386017198219),(1598,8855446076609772437648),(1600,136905372745894),(1601,11585118260682304167978),(1602,12617969311018801094687),(1603,10603585566),(1606,34760196392146838867107869),(1607,10552375365460568563734),(1609,56826413423925238221193362),(1610,810742502202261534),(1613,1135039612819210412),(1616,4464634536726975152184),(1619,11812593799),(1620,9150593986187641815192),(1621,1008923974476578905),(1622,968374537145409671),(1625,1121530462130987175),(1627,13960044683),(1628,56826413423925238221193367),(1630,11745443975),(1631,127556369473702),(1632,118211728703682),(1634,136905372827824),(1636,9335174027362191507637),(1637,139104396050625),(1638,15101149329),(1639,104577839258251313914986555),(1640,1135044011469701289),(1641,37782916774041237999403034),(1642,34760011924705551143452694),(1645,9150404799260976144438),(1647,7896044216647773003834),(1648,1117015863091470423),(1649,1117015867252736089),(1650,8080547694432385982598),(1651,963857191877664907),(1652,1008889886528970839),(1655,12618550336945597931607),(1656,34760196392146838866862102),(1660,9150404794861318774800),(1663,96217066455174),(1669,7158165463545855164550),(1670,8080547694432385941638),(1672,86871083139119),(1674,102815948218414),(1677,62871484833978003927744538),(1678,1117024664151195814),(1679,37783396492990288788676637),(1681,74961702814812763639717946),(1682,136904768463029),(1683,87421711368216),(1684,9150449851754554531870),(1686,4611951758295274070038),(1688,9150666030035837517881),(1690,1085491767493976239),(1693,132503433502889),(1696,128107064721583),(1698,113643491624268673533354039),(1703,11806479223652350386231),(1705,9150566931049000927325),(1707,9150404784419448447030),(1710,15168364583),(1711,309521584070549423609117614102),(1718,101167352135855),(1720,132506722246832),(1722,106114617524393),(1725,11437499272096421175318),(1726,132506252042379),(1727,98967590600810),(1729,80273610948655),(1730,828762948898177171),(1732,136905574195384),(1736,9187564040474582122543),(1737,96768767647783),(1738,10551947470167238500377),(1739,11437373169657520111647),(1741,10551803352778528759833),(1742,120410953351373),(1749,16107962464),(1750,710595718614070529746301829142),(1756,11812552750),(1757,11409891374),(1758,8080538682834816122944),(1761,6863017558368784269427),(1763,123617129618052973334986786),(1764,12654984380961251581974),(1765,75264192533143952200892568),(1766,936850989356802214),(1768,102266326564999),(1769,136905372663992),(1771,8043744286519219970071),(1774,284752808613717738307371589654),(1775,11843201539279130247199),(1777,132506252435661),(1778,136905372737712),(1779,48059413533649632317866039),(1783,1396207697397170198),(1785,132505111232687),(1788,1139547610023633080),(1790,1080962878159519856),(1792,1135039612819316912),(1793,1135026959979126877),(1796,1121502422705283248),(1798,1855551770315939888),(1801,869262905857409130),(1802,9664061471),(1807,14430126103),(1808,13909362977973501091862),(1810,9150566947541339070491),(1812,9298275991627162722397),(1813,9298239962829606887517),(1819,34759975017706603835285526),(1821,9298280541963148509358),(1823,119860459257994),(1826,9150287690829337698363),(1827,16107700288),(1831,102265722585134),(1832,284752808613717738307371589657),(1833,3394610782212584628246),(1835,132502560841774),(1836,68311614263863674467983382),(1838,132503433502865),(1839,71946777714159531832689697108019986472),(1842,11807033199947460124720),(1843,16107651130),(1845,7158178969948368552070),(1846,6530440166308080459798),(1847,532372856547274895651708911754),(1850,132504104607790),(1854,136905372598445),(1863,124258102993071),(1864,136905372737709),(1867,34759827313132582266462237),(1868,34759827313132582266462234),(1869,1400667868462891030),(1870,15827824379233628250182),(1871,12765664862997775466522),(1873,11409866798),(1874,16712081603),(1875,7084369463005371957271),(1876,127558516924462),(1879,12416524334),(1886,1000285777286429109445917474850),(1891,1292601819042373720),(1895,309519770017737215012013072406),(1897,16711704688),(1898,12618009843414642122777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c01083cf1cb1 0x6520d7c589005e 0x27fc0248c670932 0x16241ea81af0162) (w 0x12601781970042 0x39bc65680130139 0xbc405b8b488027 0x6be2fe8c3c832f)) (q (w 0x65a0decaab1311 0x265405a41d384fe 0x364c19c41f99576 0x81e37986fd1312) (w 0x83645481211111 0x87616781b518ed 0x199a10bc2170f91 0x1392004c3910012))) (q (q (w 0x78e11d823d03c6 0xb2a10fc4cd0ccd 0x1439a423d85c6 0x99e133802c8493) (w 0xc52a83d30889 0xa1e27d86668503 0x24d43a280e30af1 0x23941f8889912ee)) (q (w 0x204c017887f0012 0x2e7214fc8f502c6 0x25dc0a586c90bde 0xfc444c42a7818e) (w 0x247c49282a70597 0x38c6e987150c4e 0x1354491831b0cd6 0xbc43f829f099a)))) (q (q (q (w 0x2447281631026 0x5bc3f740e391ea 0x380c1568115053f 0xbc43f80c70ce6) (w 0x38c23281631026 0xa9e00488e511ea 0x22647298535053d 0x23d40718465054e)) (q (w 0x21fc00488e5018e 0x38e0b18813005e 0x15d41bc42a78ce2 0x7c04142ff8866) (w 0x3774642857d07b2 0x1cc43b88039018e 0x9fc49d86f3134a 0x204c03a829e8073))) (q (q (w 0x9fc485883b02c6 0x2494017887f1132 0xf642be429f854e 0x150c1c483cb0972) (w 0x272400e82d0854f 0x19e414f4335818e 0x38e071830b01c6 0x38c14fc6671955)) (q (w 0x8e219cc4cd0ae6 0x35021bcc26510b2 0x26942d184e90866 0xb346ee86f3078a) (w 0x7f410a839b05c6 0x2f400083390472 0x162407187cd11ca 0x21fc33c889904fe))))) (q (q (q (q (w 0x37bc44e4389805e 0x2c943a783c50dea 0x98c3d4843b12fe 0x9fc1bc891f0712) (w 0xce433886791132 0x38c3e688e5017a 0xc2c2c4802f10fe 0x11fc6058c528713)) (q (w 0x17243a88d9d07f6 0x162400088cb16e2 0xc2a1c4c3890616 0x248c19c80498092) (w 0x21fc07187cd0712 0x9ac3014339805e 0x380c54f872f1086 0x9945cc8cd11c26))) (q (q (w 0x2f419c88f50bda 0xbc43f80e30f9a 0x31ec427426b9246 0xb2a1c4cc370862) (w 0xf141c488131b2a 0x1d1436789df1daa 0x19f410180270e9e 0x38c3e6802f10fe)) (q (w 0x9e472833911ea 0x10dc61f8375046d 0xb7442e827f0e5e 0x9c49286731132) (w 0x23d4485826b123e 0x1f3447280bd0672 0x9e017887f01c6 0x640ed86dd046d)))) (q (q (q (w 0x184c541865f07c2 0x1bd43a2877301fe 0x2c9439989df0d76 0x9ae17880bd00d2) (w 0x1bcc6bd81210125 0x204c634801700f2 0xbc413583c50712 0x894485883b004e)) (q (w 0x239405e833911ea 0xbc43f80e30f9a 0x9e1e788bc802f 0x2912135c2650472) (w 0x9ac33383cf02e6 0x5ce00b83390ae6 0x226446e83f315b9 0x26cc61488130056))) (q (q (w 0x15e43a787450d9e 0x21fc0b987ef0a6a 0x23d407187cd005e 0xa7a00bc0170672) (w 0x38c2b98017099a 0x1fbc0ae8d10802f 0x2c8444c843317f6 0x187406185d107e2)) (q (w 0x16c41ca8e130b12 0x17a45cc8e3b080a 0x195400b802d148e 0x1d6c48e40c3805e) (w 0x125c0ed820b02e7 0x29dc32f83e10816 0x1dcc07f857d0af2 0x139c17886b70e8a)))))) (q (q (q (q (q (w 0x76c4e4868a83b7 0xbc400b802d1216 0x38c3e680c31246 0x204a00bc02f10fe) (w 0x1fbc00b80b702ba 0x38c3e6802f10fe 0x2ce44c88ca8802f 0x2c40618573014a)) (q (w 0x38c3e680bd11ca 0x23d2052c02f10fe 0x5c29a81db8616 0x23941e28068853f) (w 0x6d42d68c770b52 0x277c4a282cf0cbe 0x1d3c3a287490dea 0x139c178829f0af2))) (q (q (w 0x1f340618923014a 0xa7e017887f01c6 0x15a41678d5d11c9 0x32843a787450dea) (w 0x29427382f10af2 0x38c3e680c31246 0xa7c2c4802f10fe 0x38e3388924814b)) (q (w 0x29429a854711ea 0x10cc5944017802e 0x1dcc2be84ff0cbe 0x1bcc4e489a50e06) (w 0x247c32a82c51af6 0x29600b88b10bea 0x1c0c3b98b2b09fd 0x16ba14fc655002e)))) (q (q (q (w 0x19cc44c8c7103a2 0x102c492820b0eb6 0x18ac2be862907be 0x25144d2865d0cbe) (w 0x1c0c38387091392 0x5c45885f51216 0x26945c8829e83a3 0x31c214fc6f31392)) (q (w 0x247c14f823f0452 0xb1400b88b10bea 0x8a433988988453 0x380c33c80a88453) (w 0xb140e884ff0452 0x23ba0e8c0170caa 0x1fa445488fd0e4e 0x7ce0f9802c8453))) (q (q (w 0x23ea12ec25d0059 0xd3c1bb429f8256 0x22a4106846c8597 0x1ce44128078841b) (w 0x71c28c81210b1a 0x11943978cf108da 0x13a420580388673 0x35ec37989a50576)) (q (w 0x20cc47888771122 0x372409540398672 0xce603b8b608577 0x1e21c4c9a70405) (w 0x22542468801028a 0x16ba0a2c86d104a 0x82c194875b0be6 0x15e4101845f0a62))))) (q (q (q (q (w 0x1de43a283d9096e 0x24d459b894f128a 0x1ffc49f81210d96 0xbf443d887710da) (w 0x64055420b85e2 0x1d1407f82cf0af2 0x277c08e86bb0dea 0x3b545998c150e66)) (q (w 0x277c21987188033 0x51c2bc40ab964a 0x1aec3a280fd00ee 0x6439989df0d9e) (w 0x661788ed51666 0x11b203bc20d1005 0x21dc3ff886d1832 0x1de03b802f0ac6))) (q (q (w 0x10207ec5ad1079 0x40c25b41478a66 0x40e4a286f10ef2 0x8364488b0b1141) (w 0xbac586811f03a9 0x225438586cf0d76 0x1ccc4368889104a 0x47e05c812b1c6e)) (q (w 0x1ae4366870303a9 0x2d2437989c9023a 0x2244175827f1af6 0x20cc47888a910ee) (w 0x21b205cc0b9023e 0x240208fc7ff1c6e 0x264c01640c38186 0x30f40d781e283ab)))) (q (q (q (w 0x3a436f41af8386 0x252c47741b7836e 0x63e1c3818e85fb 0xcd417b43299af6) (w 0x934608803d0e06 0xab2126c34f04fe 0x40c14f4387822a 0xa7e3bc89ad0ef2)) (q (w 0xe565de84d5105d 0x48448b82370559 0x135426980c708ca 0x8de20389ed0912) (w 0x3042156c1ab11ed 0x1c2c37a86ab0652 0xe760638ad28653 0x38da1d8c0870e69))) (q (q (w 0x25dc44c43b7818e 0x22821dec8f510fe 0xf8e47e888712ee 0x1fa447d82ed064d) (w 0x123444f43e990ee 0xbb406f440590da 0x1a3c4bb40df818e 0x9404144078a66)) (q (w 0x3214167857d07b2 0x4744e489a50972 0x1c0c38485c10a86 0xd3c6a78be9065a) (w 0x179c492402585da 0xc3c325440b9256 0x11163a58a82886f 0x2e7a012c4d50049))))))) (q (q (q (q (q (q (w 0xd340fc445f878a 0x24c41a78aba88d3 0xa72238c8b7110a 0x70c6b68dc31b0a) (w 0x11f610f8462853b 0x1dcc14e82e30cbd 0x7643ef89df06fe 0x16b42318be511d2)) (q (w 0x319c5f583c50d4e 0x1dbc0e18e8f1332 0x223444f88991126 0x1dfc0f6429d8b12) (w 0x11fe1e78e8f06ff 0x166a240c5891a69 0x18c1bf8b45078a 0x2d0406080c50a62))) (q (q (w 0x248c41d84d51c6e 0x12040168a4f0ede 0x48423f846308ca 0x3442031c589053a) (w 0x48423687cd02f6 0x13ac44c892308c6 0x18c240802d0ede 0x5c4647406382a6)) (q (w 0x110c06b87bc853b 0x13345cf8a13016e 0x227c4468667079e 0x2b1c1c7447f90da) (w 0x71c38384330b5a 0x224c5f281030646 0x71e23180c7113e 0x2e4365829d0f79)))) (q (q (q (w 0x113436b84cd0206 0x118c23280c7038e 0x227c436894908fe 0x2e62c480631112) (w 0x253c06b80b70fa5 0x71e266890711ae 0x1f243df8c2b040d 0x253a103c4cd01ae)) (q (w 0x81c4ff88c50162 0x110c1e881c703a6 0x284c13f8433089a 0x199c30b84cd00fe) (w 0x31c09941c78b12 0x2214491897704fe 0x198a099c4650242 0x27b426a827f05da))) (q (q (w 0x81e68d842e83a7 0x8243aa834b1d79 0x17438582d901d2 0x1144579879b0e9e) (w 0x30406282070866 0x38dc43c887b1042 0x4840a981d3076e 0x13541db420988ca)) (q (w 0x82443788ab053b 0xedc03f41338266 0x4cc22686d7099a 0x2e409081c708c6) (w 0xb2031c65100c6 0x249405cc22f08d6 0x25dc0a141339162 0x11c437e86cd127e))))) (q (q (q (q (w 0x319a0e3c121110a 0x13545994209832a 0x8be491887f1202 0x288a16cc06305b9) (w 0x1dfc2a24323917a 0x11c61e78323005a 0x11fe4498be50405 0xb8c037874f0a12)) (q (w 0x1dbc45081c3014e 0xb64444889908e2 0x253c559447180c6 0xf0c2398b390162) (w 0x54c509843308a2 0x13ac33384cd0242 0x18c1e78323005a 0x6745df448d88e2))) (q (q (w 0x14c421c83a705ae 0x197c2bc8af30a5e 0x24c407689090cba 0x1d3c3be85091236) (w 0xb8c235806f0f62 0x39740e180a70166 0x67623185ed044a 0x12340ce876f0265)) (q (w 0x316403182d908e2 0x12d420c8604833b 0x35c11f85ad0786 0x1ef41c7865f09de) (w 0x1d2403c870b128a 0x133410184950e9e 0x2e9216bc825112a 0x11342ef8aff0832)))) (q (q (q (w 0x21b44a482d71126 0x1334444889f1142 0x253c49b890885af 0x11cc1078b390162) (w 0x10cc22183c301ae 0x48433384cd1426 0x387c4d543a789d6 0x284c299845d0866)) (q (w 0x199c26688ab07de 0x36521f7c8b90242 0x85c107879701fa 0x15cc22684f515fe) (w 0xe9c43788b707de 0xf3c2a684cd05ae 0x67416c80630cce 0x35140eb869e81fb))) (q (q (w 0x25141ae838f1276 0x46c31a870b0dea 0x2dac3a7874917d2 0x2f9423f85330126) (w 0x209444a84631126 0x6e41964093913e 0x277c034411b84e6 0x5c428e87bc83af)) (q (w 0x11345a883c50236 0x21b44a480c70126 0x18c444889f1142 0x24e0ce846305b2) (w 0x3b448480df110d 0x25da06fc9311236 0x48444285850302 0x80c1498746842f)))))) (q (q (q (q (q (w 0x4844f688790a66 0xbb4063893685af 0x37c1a7821705ae 0x48421783c5045e) (w 0x22dc20388aa845f 0x8be117886f1172 0xe4c08d81710fa9 0x221c49a82ed018e)) (q (w 0x334a08dc93107c6 0x14f40d985c30b9e 0xd3c43f85630fba 0xa4c0b88d52874f) (w 0x24dc53e82ed137a 0xe9c4bb80c70d92 0x46e090811b069e 0x1efc1d3c97b00d1))) (q (q (w 0x1de412f87e102e2 0x1b2c37c8a0d0f0a 0x22dc45889770d92 0x8bc08d886f1172) (w 0x24c0ce846305b2 0x21fa08dc06301fa 0x52c4fa422f85ae 0xd3c11780c7126e)) (q (w 0x253a06fc12101be 0x22dc45580c709aa 0x10cc22680df10de 0x118c04981210236) (w 0x67416c806301fa 0x1dbc47a406398b2 0x24e16e80630902 0x16b460889470cb1)))) (q (q (q (w 0x18a43038601047e 0x3044594865881bf 0x1e343c4870b128a 0xd3c06f85d10d06) (w 0xf3c19140df8c52 0x304237802281fb 0xa94151870d0e4a 0x2a0c21a84390a7e)) (q (w 0x20cc477848915e6 0x118c28488fb11e2 0x1d3c381893501fa 0xb8c037838b0e66) (w 0x39740e180a70f4a 0x194444888fd069e 0x22a404988f50ede 0x1334164406f80c6))) (q (q (w 0x24e3338c671862 0x351457983df06f5 0xbb441988ef0912 0xe4c3e3411b91f6) (w 0xd2c08d844d02e2 0x1c0c3b980b5071e 0x24ec37989c9134a 0x1624049846307d2)) (q (w 0x22a447d82ed0bda 0x2244037887704fe 0x67616e811b80c6 0x13345a8868111dd) (w 0x123a117c667079e 0xbdc5a88729078a 0x9408c801d11de 0x118c6eb8b611b2e))))) (q (q (q (q (w 0x27244ef89a5045e 0x353c3818709126a 0xbb408d819d11fa 0x22a447d806f10ee) (w 0x18c41988f11122 0x13343338be4804b 0x1be2c4820080c7 0x291a08dc0251ccd)) (q (w 0x199c231406f80de 0x17d40cec4cd09aa 0xa8e012806e845f 0x944408d31029d) (w 0x17d444942a58546 0xb26031889f1292 0x1da436780bf127d 0x2fe13f869d07ae))) (q (q (w 0xba43b881431691 0xf41a58349017e 0x2fe13f812104a6 0xedc0218375046d) (w 0x9fc483846308ca 0x20bc1524043910a 0x14c44d98c408287 0x1d1402f805d0182)) (q (w 0x27b45798e370082 0x1fc21d866708c6 0xbb44fa82591042 0x17d211bc2c90242) (w 0x1e9c0d5825988fa 0x25fc43c42d98f36 0xe4423181d3018e 0x24d44d2893f0162)))) (q (q (q (w 0x94c1c787030e12 0x4840a9823705b2 0x5b43ee42378592 0x118c4f68465131e) (w 0xbb44de89f50012 0x1fc0588bb685b3 0x21e217bc6670722 0x118c0e983b70bea)) (q (w 0x50c11b82d905ee 0xa942f382c90242 0x9620a1c2a302a6 0x23bc43b81ab05da) (w 0x940a188fb11ee 0x179c05f41438546 0x221444f8847122e 0x8de1fc8b4883a7))) (q (q (w 0x74c3d7817b041e 0x71c090827f0cfa 0x311a0e3c89f110a 0x71e0e381d385da) (w 0x1fc27a827f046d 0x14ec5a242378cce 0x3044d980371d3e 0x17c02e87030e0a)) (q (w 0x94c1a6838f065a 0x20842b1879b0fba 0x8dc2318e990242 0x4842f485e7038e) (w 0x12140bd8cda80bb 0x118c1e28465040e 0x17422784eb1306 0x94152811b0242)))))))) (q (q (q (q (q (q (q (w 0x9439081430546 0x1b2432b820480bb 0x118c1db89770ee2 0x9402e8e468287) (w 0x6be0d7802c80bb 0x102a0e3c5830ccd 0x9408d80b905ba 0x2e6012872100ba)) (q (w 0x2420a800b01d5 0xf2a102c2810722 0x27b42fa42078d4a 0x814522423790f2) (w 0x54c102c667079e 0x118c5de809484b3 0x174012890304b2 0x25608d81210172))) (q (q (w 0x278a12cc0091379 0x199c26682590bea 0xa060d589e284b3 0x96423181d3046e) (w 0x2e40128095105e 0x118c14c808a812b 0x2e402e802509d6 0x17604a811b0242)) (q (w 0x1c0c0ba8bf9071d 0xc9c2f389350d52 0x118c0e98c4712ee 0x25402e882f09d6) (w 0x1c8405c80250236 0x960128e47004a 0xd6420186e10705 0xb202ec95509c6)))) (q (q (q (w 0x2fa4443408b8402 0x2f5204ac4d5133e 0x46e48480b9818e 0x1fda0e9c0c70205) (w 0x2e63ee82110172 0x15444cb8d2d0fc1 0xb211bc5730a2e 0xec51142599d1e)) (q (w 0x319c07081948077 0x1b62070c6d10002 0xbb404942998002 0x100a151c66700fe) (w 0x1df421c870b0eaa 0x19645bf837716d6 0x2284291862905c6 0x70c338879d0b5a))) (q (q (w 0x209c3b78e5d1332 0x227c449889900c6 0x1b440008895104a 0x1b643b742a58b12) (w 0x342a164c0011246 0x5ca16cc1c30a46 0x2bcc32c83df06b6 0x5ce26a874f0efa)) (q (w 0x5cc385822b1821 0x24941a78629133e 0xb64016876f0ce2 0x1b4400082e305f2) (w 0x3164070846309aa 0x1dbc07141738b12 0xa940b982cb0532 0x3164070846309aa))))) (q (q (q (q (w 0xb2a071c2c90b12 0x19c416c891b05c6 0x1354071890b0ede 0x118c15286d10002) (w 0xb242c48c5901c2 0x38436c8a4e81c3 0x80452340e18002 0x24c2070c58901c2)) (q (w 0x33c338820f17aa 0xf540ca84990162 0x221446b800118ce 0x3a45aa839c819f) (w 0x1c0c08e89c9066a 0x38e13f838d007a 0x1a1c20685d7040d 0x5ce3c6874f0af6))) (q (q (w 0x7fc125842b0f5d 0x5cc2bc4201847e 0x1b3c3bc8745054e 0x9540c986cb126a) (w 0x17b410086a50d3a 0x31c4918847122e 0xb941748931069e 0x4640714201910a)) (q (w 0x211c1748201007a 0x2f54498834f110a 0x118c06386711262 0x22142f5876f019e) (w 0x162444f89071246 0x2e7a067c02501c2 0x199c1e780d7087e 0xa9a100cd9d111a)))) (q (q (q (w 0x118c0638d97039a 0x1bd44d2838f0402 0x1dec21985c10e16 0x19744aa8ca10efa) (w 0x19c4450862906ee 0x224c031886d1292 0x3842c48895104a 0x2cd20e6c0cf004a)) (q (w 0x24d40cf80e90036 0x2f4c38181eb03de 0x29200dc113071a 0x240443f84d5018e) (w 0x2a0c17f8af2814b 0x3a606381d30e92 0x10720cfc6710049 0x2c945bf874907b6))) (q (q (w 0x17b406f843315e6 0xeb2103c4d50c52 0x37c224803104c2 0x81c058810b02da) (w 0x1fc0008823013e 0x347c3ee834f012a 0x1dbc6e884d5110e 0x26f44fa82ed10fe)) (q (w 0xa8c231800105c6 0x33c01280e1039a 0x221a018c19f0b12 0x25626a82cb01d2) (w 0xc404a811b10f1 0x7341518463033e 0x940708589019e 0x2562f383b08063)))))) (q (q (q (q (q (w 0x374451f82ed014a 0x1c6c7338a4708c6 0x16240708031188e 0x282018c0250002) (w 0x83a04fc8b10bd6 0x4049849901b2 0xe62050c86f116e 0x2aec54183531b8e)) (q (w 0x24d41ec86f90e8a 0x2cd4599894f0d92 0x31c26a81131d2e 0x1e7c0808192814b) (w 0x13541aa869d02da 0x1f8417382ef018e 0x29641488ad014a 0x47400f83df08c1))) (q (q (w 0x2d845798c850972 0x1d1c39685430cb2 0x2cb44cf87750d92 0x18a406384d504fe) (w 0x22dc052820e819f 0x18a4067831710de 0x118c26a86711172 0x1dbc6e8882b0142)) (q (w 0x162404f886f04fe 0x22b441480250002 0x22ac45888b71112 0xc2c01240318062) (w 0x17c0c840318062 0x7ac0f7801b04aa 0x17ac13e827b05d2 0xd3404783270742)))) (q (q (q (w 0x61200dc0c70226 0x11144e1874f0b8a 0x2d8202fc34f1506 0xb3a04fc0c70202) (w 0x17ac05940a58dda 0x5d43f740cf9162 0x11340e18dcc81b3 0xbec16540e18062)) (q (w 0x1d8c44c8923124a 0xb46f182450bd6 0x12fc56584cd01c2 0x3164012819f0682) (w 0xc2c03780cf0062 0x1aec19c406f804a 0x5c43be86cb0f7a 0xd7c32e81d3018e))) (q (q (w 0xddc31484630372 0x227c4a488a10402 0x11342c48517104a 0x12fc565807f099a) (w 0xea4012819f0682 0x2ac2067c06f0062 0x2cca070c20f07f2 0x10a405c83c50226)) (q (w 0x91427a83fb08c6 0x133422681b901c2 0x2b2c03f80cf04fe 0x940cf8341097e) (w 0x2e603780310752 0x272449887190fa9 0x83c1fc82cd17aa 0x33c13f80b902e2))))) (q (q (q (q (w 0x12fc56584cd00fe 0x9422683a90682 0x2e6037819f0062 0x33e05c806f188d) (w 0x20ba070c0b91ccd 0x102a074cd3105da 0x31c07080e917aa 0x2e438d8463019e)) (q (w 0xc2c0cf806f0b12 0x44c35440b9804a 0x33e0dc832d1cce 0x1334107845f1bb9) (w 0x31c2c48acb02e2 0x8dc69687e111be 0x20ac0508463018e 0x22e42f5802d1ba2))) (q (q (w 0xc42c4827f033e 0x22dc44480250002 0x1bc05c886f1162 0x2402012c0250616) (w 0x6f2018c8f5199e 0xb2037c9c90dee 0x174453040a18b2a 0x37e21180de8173)) (q (w 0x2bb401640e1889a 0x46e1f98ccc8217 0x2c420c2cb470365 0x52e299814b16ea) (w 0x19a20c8c5bd0469 0x19a0c9c633062a 0x9441c7419f8c8a 0x2e466241bd85d2)))) (q (q (q (w 0x2241a782e30c4e 0x1fc4438dd316e6 0x7362f3883a8173 0x6de0e7818d036d) (w 0xb420e7c25b0059 0x9fc6bd8119036e 0x74e20d8150836f 0x14a0f5c19b0411)) (q (w 0x3302029c17f02fa 0x7be62c866709da 0x2a9a100c63f1709 0x280457985ad05c6) (w 0x86410a84330c06 0x99411c8df303fa 0xbc43f8c470ede 0xbc44289ed040f))) (q (q (w 0x8262b984630002 0x3384296864f170d 0x19c43fa81ad099a 0x2bcc2be857b08f2) (w 0xf0c4d2811303fa 0x1bcc1ee82390866 0x21c1ce82651be6 0x37445458c57036a)) (q (w 0x400b876f0bce 0x82462c80c70ae6 0xd042b5411388c6 0x21cc03f8c4710a2) (w 0x293a104c02f10f2 0x3640f6421584b6 0x11340fd40d98ede 0x12e41e2842f088e))))))) (q (q (q (q (q (q (w 0x6d41ce86f30e62 0x459a80d91516 0x8542c48209018e 0xe741e384b881b3) (w 0x36436586f10ef2 0x44c2318209018e 0x1fd426e87b281b3 0xe7437986cd166a)) (q (w 0xb40bb8a8b036a 0x85406c805302fa 0x44c10480c70002 0x2dfa029c30b08c6) (w 0x180c45085ad0c52 0x7f410c84330ce2 0x135454582390d86 0x1dbc73382650002))) (q (q (w 0x2a1c3de40d99132 0x8ec0be85ad036a 0x99406c88931ae2 0x21b444c8e670ede) (w 0x227c1858463005e 0x27fc0f5405380a6 0x96a06cc0010932 0x269427586c31722)) (q (w 0x2282089c667099a 0xb4413f889f188a 0x2c4089877b0de6 0xf441ea867101b2) (w 0x30c430b81b50b5a 0x13342c4858318ce 0xbc029866700fe 0x26944bf40538616)))) (q (q (q (w 0x4740db80650de6 0x3a6c16840658232 0x311a00ec01d003e 0xa74494401f805e) (w 0x1945b040d991ee 0xedc00e88330202 0x10a00ec27f018e 0x17a400e848909aa)) (q (w 0x118c00f80d90bce 0x14c45a8573005e 0x3b1c4bb401d9cce 0x15cc390840b072a) (w 0x20e45288b088087 0xf1472c40658ae6 0x20cc47887c70032 0x660638e250242))) (q (q (w 0x118c00f82dd0085 0xbc102801d00a6 0x399c2b9805302a6 0x263c0b787dc803b) (w 0x21dc08f84650842 0x54c017886d13da 0xe200fc4630ae6 0x13540b787c705e2)) (q (w 0xf7471282730242 0x31c2b9802f04ca 0x10e3b780168073 0x14c00e801f0072) (w 0x1443b7403988c6 0x1d142be84331132 0x2244031812b13be 0x118c00f80c70072))))) (q (q (q (q (w 0x7e00e857300a6 0xdbc37a823d0735 0xc142be84f90e9e 0x284c0da84330ca2) (w 0x30c430b8c6703c2 0x199c03f84cd0b12 0x199c03f827f005e 0x7c00e8053005e)) (q (w 0x1ef417880788073 0x2c454987df02de 0x209444f889104da 0x133403f8039112a) (w 0x14c017801f0cce 0x19840aa401f803a 0x1d3c3ee86cf02de 0x221c16b820306ae))) (q (q (w 0x21dc22082dd002e 0x54c017807f13da 0xe600f857300a6 0x79c04f8c1d0031) (w 0x31c029806502de 0x7c02182dd04ca 0x5bc7224019803a 0x135467080ed042e)) (q (w 0xb7400b80190912 0x15cc029802f0072 0x51200cc463003e 0x31c0b787bd0416) (w 0x22444368063080a 0xbc2318019113e 0x7c2b9805302a6 0x6413580428033)))) (q (q (q (w 0xc4200cc053003a 0x2e343dd401d86de 0x2b2c231852d02fa 0x21e443b84410cce) (w 0x7e017807f110a 0x65c3b1817b009d 0x248c47a827f0242 0x1dbc0168a4f1132)) (q (w 0x14c523801f02a6 0xbbc2c7401f8032 0x59c13d8dad0812 0x34b41ab8a4b1622) (w 0x48441d892511c6 0x1fbc36487850df2 0x118c0bb80c712ee 0xe647a89231132))) (q (q (w 0xb7401c83cf06fd 0x291c01685e9149e 0x643b7801f10fe 0x1eea00fc02f00a6) (w 0x199c231807702fa 0xe1403f888510f2 0x9fc0a14039805e 0x399c51f81210e36)) (q (w 0x6401c87210b12 0xbf2021c15300a6 0x31c1ee827302ee 0x19650588ee809f) (w 0x4841ee80b104d9 0xe4027846300ca 0x9940a980530032 0x118a01cc01f0086)))))) (q (q (q (q (q (w 0x1ef4139846d1426 0x224c226817d02ee 0x10c01c889f1122 0x85201cc01900a6) (w 0x46c3d440438032 0x14f412f8b11009f 0x8940a986a906da 0x1e1450686f90e42)) (q (w 0x5dc03bc6c900cb 0x31c390840b12ee 0x7c16e84630086 0xe40178053188e) (w 0x44403b8d9a8087 0x5dc27a86a907f2 0x10c333825b0816 0x64623801f05ba))) (q (q (w 0x399c01c802f00a6 0x9943af825a8073 0x6600c801f0072 0x291c0618dd10129) (w 0x34b200fc0010032 0x5dc354817d07f2 0x399c623840b04fe 0x7e017801f0ce2)) (q (w 0xb7a01cc4f703dd 0x37f41688467036a 0x1b2c17182570de2 0x2dc6ca828b07ba) (w 0x179c13f813d0f9e 0x311c3288121108a 0x1c842c480c31cce 0x64017801f148e)))) (q (q (q (w 0x14e6fc85368087 0xf1423384f90b55 0x121426682e304ae 0x11941db877107ba) (w 0x9fc4228121018e 0x1c842c48c470ca2 0x118c523801f005e 0x399c00c80430c7a)) (q (w 0x16241bc8e3a803f 0x190a021cb99005e 0x10c00f40779d4a 0x52c12d401f8032) (w 0x1e40bb806480f3 0x54c26289770d92 0x311c733830b0e42 0x291c16e840b005e))) (q (q (w 0xcdc2314079803e 0x35fa03cc01900f2 0x1dbc06184e10a1e 0x2562d888431732) (w 0x7c04a8639114d 0x6600c80791732 0x37ca00bc0171201 0x704034401f88a2)) (q (w 0x227c3de836505e2 0xbc432f407988c6 0x27e0da8612812b 0x51a05bcc4b0b91) (w 0x99465340c389aa 0x640d3880c81b3 0x40600c8a1e81db 0x118a088cdd10e69))))) (q (q (q (q (w 0x44e49e871b079a 0x44c01c856508c5 0x179c03581110002 0x5c0178589148e) (w 0x854080815d02c6 0x2ee410f80908073 0x102c1ab82930e8e 0x25d416e86a9022e)) (q (w 0xc2c0b1815d0e42 0x642f38a1f1cce 0xe610a80170072 0x2463de8095113d) (w 0xb204ac2850059 0x16b4665411398aa 0x16240498463150e 0x99411d82dd036a))) (q (q (w 0x5bc3da82f10ede 0x643488801002e 0x60a08cc039060a 0x7c0dd84f9003a) (w 0x4643b782650476 0x7601c8305002e 0x58c3b782650c3d 0xc1400b802f003a)) (q (w 0xdb4405401d8072 0xc2c35589b30f0a 0x347c3a787450e8e 0x20642f587d71772) (w 0xb1c024880a8233 0x1ed40f382f10b5a 0x20640ce811902de 0x1e54400801d1036)))) (q (q (q (w 0x1dbc01c8265003e 0x292024c019002e 0x8ec1838c4d036a 0x118c21982e30636) (w 0x1dc30c88a70616 0x1dbc13280490086 0x12601c801d002e 0x2440ab827f02f1)) (q (w 0x1bd44a285290616 0x1d3c3a48431117a 0x79c2be85ad0b3e 0x1d7421981b519c6) (w 0x315402882850782 0x9940ae8163003a 0x12400b876f01b2 0x7601c80ed0072))) (q (q (w 0xe649180690f99 0x682024c2630059 0x71401640518336 0x296112826e8123) (w 0xb206cc1f70059 0x6ec01640ed8386 0x46e119802c8233 0xb208ec1f50059)) (q (w 0x289c016411f946e 0x4ae62b802c8243 0xb20a1c2250391 0x103c0164145893e) (w 0x54e69d802c828f 0xb20aac2251c75 0xf540164167908a 0x60e653802c82f3))))))))) (q (q (q (q (q (q (q (q (w 0xb2009c0130059 0xc6401641978982 0x686188802c8337 0xb20d3c76d0059) (w 0xa4401641b7997a 0x706278802c8377 0xb20e1c9d50059 0x8940ee41c598ca)) (q (w 0x77611283d08393 0x124a0f0c5670059 0x21401641e7844a 0x29e053802c810b) (w 0xb20f5cdf30059 0xebc01641ed9cd6 0x226044802c83eb 0xb20fbcb710059))) (q (q (w 0x2164016404b8096 0x8261a8802c840b 0xb2105ccff0059 0x2ae4016402b8056) (w 0x85e1e0802c842b 0xb210cc4bd0059 0x131c01640cb8196 0x3d607a802c843f)) (q (w 0xb2119c4370059 0x35d401641e383c6 0x7e00f802c846b 0xdfa01dc03b0059) (w 0x4440164225844a 0x8de6e8802c8223 0xb207ec0fd0059 0x1bc01640b98172)))) (q (q (q (w 0xb6032802c80df 0x19aa032c77d0cb9 0x21fa0cfc5b7033e 0x8211cc01d005e) (w 0x8ee26684d70cce 0x10c445e83ff040d 0x180c31d859f110a 0x44c73a8021029a)) (q (w 0x17ac333823b012a 0x57443c807f188e 0x643ff81630f76 0x7611c802f003a) (w 0x1a404acbab0c25 0x143c421855882bb 0x5ac08041638b62 0x6c44044101803a))) (q (q (w 0x2bfc5658a870832 0x6d42cf80350f6a 0x1bac2d685b302fa 0x113473a86070c12) (w 0x7400c88130bd6 0x6c600c88190202 0x6c60d8816b0039 0x2e64270804302c5)) (q (w 0x10e00e81010362 0x10c078c0f11195 0x5ac3ff4043803a 0xbc021801d0032) (w 0x35ec351806e8033 0x26435181f8803b 0x10e17687f71452 0x28a452884cd03e9))))) (q (q (q (q (w 0x43409381390fe6 0x39419081570416 0x16442c5861080df 0x1f3c175838881cb) (w 0x2fc425d41018e3e 0x4e63a289df1366 0x58e4558ecf1151 0x6c64bb89b90bf5)) (q (w 0x58e40180c702c5 0x1efc75384d70e5d 0x7a0fcc7e102b2 0x2f45ea401f84ce) (w 0x1a641c5420785d6 0x8ee0638d2c8473 0x200a11ec1710f69 0xab447d41c38386))) (q (q (w 0x95663d894284a3 0xf2128c25111dd 0xdcc37d834d0bee 0x640ce8bbd0fea) (w 0xb14010825108ca 0x263c0d587f484af 0x94423282570d12 0x11a20d5c2c50042)) (q (w 0x6ac48387eb064a 0x15ec4ae818e8357 0x388457b418f9376 0x59410787bf1d4e) (w 0xb1445c82090042 0x95e4eb82ce84a3 0x19b20dec1bd07ad 0x2e820cfc2db033e)))) (q (q (q (w 0x14cc611425b85b6 0xcc18a855884c3 0xce75282db1ba6 0x98e3e6808d0fdd) (w 0x2502132c0191c8d 0x33bc36b426787e6 0x524033802112da 0x162405d863d18b2)) (q (w 0x9ae0ac82548293 0x1ac08880010356 0x287c51f8e670502 0x1c6c0108019004a) (w 0x1aa20d5c2c50b12 0x1f3405e837102be 0x1aa2137c2c50042 0xcfc088837104aa))) (q (q (w 0x9bc2f380050f9e 0x287c01081ab02ca 0xb1400c80250e36 0x1673382650b12) (w 0x6ae2c480bb03dd 0xd2c3b287030379 0x8e437789c90692 0x1ea20dec27f1276)) (q (w 0x119405f80db04ce 0x195433e86710e42 0x6ac01084c5143e 0xb141328e67000a) (w 0x2fe2f3883b1216 0x2fc175819f0f99 0x20ec46581bd05c6 0x195433e85e71216)))))) (q (q (q (q (q (w 0x399c00281ab0042 0x2fe50f82c504ca 0x27a41db813d0e3d 0x287c05f86710e42) (w 0x399c00281ab0042 0x45c17a40db858a 0x1aa4018834d027b 0xbac05e82ba8063)) (q (w 0xc40ac87cd1956 0xc6162802108ca 0x1aa4305813d10d1 0x9ac09ece670032) (w 0x179c481806b0222 0x107c33884650062 0x140d5802101b6 0xc616282651cce))) (q (q (w 0xedc17184cd00a5 0x3440008721029e 0x287c05f8ed30492 0x842c481f70176) (w 0xb1473380050356 0x167c27e40538062 0x1cc437588bd0292 0xf437e823f048e)) (q (w 0x1aa41a681171576 0x57c20f867102d2 0x399c002803100a6 0x1d4a002c265058a) (w 0x1ccc3a780e3054e 0x1d44194824d00e6 0x7342f3890b1202 0xd3c11c82e905ca)))) (q (q (q (w 0x21c088403184fe 0x5c43e6403d8002 0xf42f3803100a7 0x6c435487210002) (w 0xac401084c50476 0x287c01281f70356 0x142058589058a 0x647238e6704fe)) (q (w 0x63c2f7895a8063 0x56435485470be2 0x179c48589010f9a 0x1ae6f382eb069e) (w 0x56439084650279 0x1ac48187cf007a 0x3a40d5802105d6 0x1420580311bce))) (q (q (w 0xb1473380191c8e 0x594109803c80d7 0x379c175806b0ca2 0x102c7338e470062) (w 0x1634980050032 0xb72018c3a51121 0x106407d406b800a 0x20bc11789e280e7)) (q (w 0xc2c1c48720817f 0x24ac4818929033a 0xb1413280e9017e 0x640358e67000a) (w 0x140423b8b86817f 0x3462a5863f0aaa 0x383206dc06b0815 0xef470189350be2))))) (q (q (q (q (w 0xc2c2f3834f058a 0x36c19b802100d6 0x1473380bf04ca 0x17bc4dd40e3858a) (w 0xd3c2a385f112b6 0x56c5fc89d281f7 0x1f3472780bd036a 0x3ec354815904d6)) (q (w 0xcdc01080e31026 0x399c16280190bce 0x38e06d8265017e 0x295406883fb18f9) (w 0x1cd435488630122 0x20fc04380010036 0x8448f88cf121e 0x60200dc2c5050e))) (q (q (w 0x1c844f489770a66 0xb1414380210036 0x36c1a780bf000a 0x38c48f82651cce) (w 0x1f3c01e81a88037 0x38c06d82650036 0x3e436281728037 0x2bd460882e505d2)) (q (w 0xa4c03d87050af6 0x1fc4715811703ea 0x1ee487883f069e 0x1c8403d81590201) (w 0x205419b8021007a 0x36c071891f0036 0x2fc0358e67058a 0x6e3498dab04ca)))) (q (q (q (w 0x1f3401c80950cbd 0xe616280210d5e 0x179c12f803d0e41 0x57c35481650072) (w 0x277c4d98785128a 0x1c1438389c90dee 0x28fc6a784eb0e06 0x940748a1f0816)) (q (w 0x6c73382c50032 0x14da01ec06b04ca 0x1b24100802d097e 0x1aa40678b3505c6) (w 0x102c00c850702e2 0x1c82016c0f10612 0x1f3417589370616 0x6a203dc40b0bce))) (q (q (w 0x102c03d87cf0616 0x18f401084c5005a 0x1ac01e8a1f058a 0x14733801b04ca) (w 0xdc0278520805b 0x98c38187051366 0x1c140464037822e 0xdc2f382930f9e)) (q (w 0x1aa408b853d02ca 0xc2c0af834f0e42 0x994733802d0816 0x1a4c00d800500d6) (w 0x6e10a8156800b 0x243f08c8d0041 0x3a9c15d402d82b2 0xb410780930042))))))) (q (q (q (q (q (q (w 0xb140ce81c31152 0x9440188b71112 0x6445585890032 0xf1456a402d85ba) (w 0x24c226842f0042 0x16240b2820f0f7e 0x22dc4448005058a 0xb400c80251006)) (q (w 0x6445885eb05ba 0x310c11b820a805b 0x258c2bb40378002 0x224428a846511d2) (w 0x243ef8021006e 0xf644982c502b2 0x36e2025c04b0721 0x393c0fe81b51cda))) (q (q (w 0x9ac0008514809f 0x40c3a4804f0af2 0x1ef40258021017a 0xb144498063007a) (w 0x16240168005060a 0x640128801113e 0xf140eb871880d7 0x10bc3de83650042)) (q (w 0x1ac22681650096 0x94162889f1002 0x1624002802d0032 0x1ee1a586e080d7) (w 0xccc1c7865f07b2 0x1c0c3b988ed0afa 0x173439889a50df2 0xa8437986ef1392)))) (q (q (q (w 0x6d464a82690c36 0xc142f686eb04ba 0x1fe4694827f000a 0xa8c010819d1026) (w 0x1ac40c802d0b12 0x94338880b058a 0x2e3c476408d8032 0x1c0c38489df134a)) (q (w 0x19c4046823f071e 0x2064151819d0042 0x94162880d1a52 0x1ac2c4802d0032) (w 0x9fc4e4801c811b 0x2bcc387401d85da 0x7ac0fe843304d6 0x1d141c7823f1b72))) (q (q (w 0xa8c00e80210e06 0x1418282c50032 0x1ac01682ed0b12 0x1cfc50b4093811a) (w 0x1e0447d8373069a 0x2560ac80370fea 0x264027826b0fe9 0x25410787d3017a)) (q (w 0x64049804b0042 0xb40028305058a 0x234035827f0b12 0x10841f28718811b) (w 0x2e942ed82450f6a 0x113415186d7099a 0x1ac2c48005005a 0x20641628d29011a))))) (q (q (q (q (w 0x24e00c8025100e 0x113400e8bdf03d5 0x234049800505da 0x394204cc02d00d6) (w 0x1f4c01083c5099a 0x12c2f1842f0dae 0xb1404c844d02ca 0x1ac2c4802d000a)) (q (w 0x1ae16e8093011a 0x1ac00c8025190d 0x10433888f4811b 0x16240e882a30042) (w 0x29f416e883b058a 0x2264491819d1246 0xb400c85eb149a 0x177c01c409380d6))) (q (q (w 0x27244ef89450bb6 0x133438187071776 0x57c2dd86d704c6 0x3c444c844d02ca) (w 0x1ac01682ed0bd6 0x1a6c0028093011a 0xa5422b402d80d6 0x176c50c81df033e)) (q (w 0x16940e48d9103ce 0xb8c6c4406b8b62 0x15640da864718e2 0xc142c481670b4a) (w 0x95c76a408d8b62 0x24e44987bd017a 0x39443798e9d0f8d 0xa540108093011a)))) (q (q (q (w 0x19c428f8cc90bb6 0x13341f382e3062a 0x15643238b731b12 0x168c0dd81b5078a) (w 0xb142c485a500d6 0x16c42f68ed3060a 0x23616e8005005a 0x114c11080330791)) (q (w 0x640468ed30b62 0x1418285ed058a 0x14cc0fc402d805a 0x82468f88a90042) (w 0x22ac2f5819d0386 0x22c445c88b71006 0x9401682c51112 0x10cc1d340338032))) (q (q (w 0x255401087bd0b82 0x12c01e86291942 0x224c40085eb00c6 0x2264450889f1292) (w 0x64012802d058a 0xbfa01ec0330b12 0x2bcc54187d5017a 0x7401081590e8a)) (q (w 0x206c025804305da 0x162416289091262 0xcbc0f885a4803b 0x31c455d8333036a) (w 0x1c1c4e486f7128a 0x640128af50e06 0x2361a7827f0b12 0xb14046804b1a51)))))) (q (q (q (q (q (w 0x2362c48019004a 0x298420884d90105 0x18a437f82cb14fe 0xfc072818d065e) (w 0x1e146388abb0666 0x3244e486f714ba 0x2bd45ea87030e0a 0xd3c13f8019004a)) (q (w 0xbb404a8a8c807f 0x234010803f1a52 0x9401682c5003a 0xf413f80330032) (w 0x29f40ce82ca803b 0x17ac52689251246 0x64019803d003a 0x27c727401d805a))) (q (q (w 0x1f840ac826b0f7e 0x1aac4d9878504be 0x1d3c3a287470dea 0x82445480210406) (w 0x200c455819d0386 0x222445888b9116e 0x64012802d058a 0x8fc18580308067)) (q (w 0x22841628321042e 0x1b82018c159005a 0x27241ed8703169e 0x184c0498a8713a6) (w 0x393c02781b503fe 0xc4010826b017a 0x12543ef81590f7a 0x2524449880100c6)))) (q (q (q (w 0xb1441288a1113e 0x94002802d0bda 0xc6019801d0032 0x8fc3ea84a71d45) (w 0x2b74004804d0162 0x1bc1c88321042e 0xc2c528403d9212 0x640ac81b917d2)) (q (w 0x1ea026c02d1212 0x2bcc05a8bb307c2 0x1ae44d2870301fe 0x2a1c4e986f31392) (w 0x13e05e82ed0c26 0x18e00d8c7b1c9d 0x1343ea804f036a 0x206c0ce803d0042))) (q (q (w 0xb1442589091262 0x94002802d0bda 0xc4019801d0032 0xe24185880a807b) (w 0x34a440c880d033a 0x7400c8025058a 0x1360198031007a 0x10cc2ff8aa30439)) (q (w 0x10bc266823f041e 0xc8410b80090162 0xb141c883cf0cce 0xbcc2e28c82809f) (w 0x15ec5318687086a 0x134c49187af1c52 0x1bdc1a784d5099e 0x269438287850e06))))) (q (q (q (q (w 0x1fa2037caf50e12 0x1bc1c484950616 0x175421a8bfa80df 0x1a941258c1080f7) (w 0xd3c0b983cb0e16 0x4621809c8107 0x8fc1b98db90306 0x1ec041872703ea)) (q (w 0x33e448b88471c52 0xb941748a7d0422 0x5640b0806f05da 0x6a037c34f058a) (w 0x3b5405887c71a1a 0x10bc52a83c50972 0x277c4d2857d0866 0x2bd41c487030e12))) (q (q (w 0x84037820f19c6 0xcc018803d009e 0x64002802d003a 0x1be0268c59058a) (w 0x5643f5825f0cdd 0x57432f407b9202 0x251403d8ce30f92 0x1bdc4ef89b30f0a)) (q (w 0x1c0c38287071392 0x1bc4fa890715ea 0xf4026804f0042 0x1400e80330062) (w 0x76a018c2c50032 0x248c53e819d0712 0x29344588899124a 0x6401680310bd6)))) (q (q (q (w 0x348c4e6401d803a 0x12c0af86290372 0x228444f89491002 0x9401682c51112) (w 0xc62c4801d0032 0x24c440d815f0085 0x64012802d1172 0x382019c031003a)) (q (w 0xd640c8803006a 0xcc01a8251116d 0x7401683410062 0xf600c8005004a) (w 0x23401085e3007d 0xc40198035007a 0xd0400c8025058a 0xc6002802d003a))) (q (q (w 0x5943cb85ad00f1 0x10bc27589f7078a 0x940168801089a 0xce002801d0032) (w 0x843eb80690479 0x1e141e283cf04be 0x2d4437b89df1366 0xc2c38187051016)) (q (w 0x200c409881b15ea 0xb41628d291032 0x7400c8025000a 0x18a018c0330062) (w 0x10bc0b287970b3e 0xb1422684eb13ee 0xc4002801d005a 0x282c0b280388063)))))))) (q (q (q (q (w 0x1c1c4e489df128a 0x204c4918a7d0e06 0xb1401885eb0152 0xb400e8019004a) (w 0x109c295401d800a 0x254422e88490063 0x12ac3f0812f15ae 0x40da8195078a)) (q (w 0x7dc2d180bb00ea 0x162413f81631902 0x20a42d885ed1da6 0x31c45588b9115a) (w 0xb1403b80211006 0xd604887588067 0xcc0a5830b1151 0x22e440188ab018e))) (q (q (w 0x8401680191112 0x1400e82c500ee 0xc623c80308067 0x209c4a882751092) (w 0x168c28b8001026a 0x162405d84ab0b62 0x17b400e8ed3005a 0x172c52b4039800a)) (q (w 0x1334299846519aa 0x31c01c820d1122 0x226445088931002 0xb1403b8021005a) (w 0x168c1e28c81036a 0x1400e85b10b12 0x326c70082228073 0x22433a84ad198a)))) (q (q (q (w 0x12e408684cd16e6 0x1bcc366873116c2 0x32040da80c7073a 0x16c42c485a3078a) (w 0xc601883c2807b 0xc201fc5b11871 0x202c0008701025e 0xf4406881b04c2)) (q (w 0xd403b80210072 0x12ac2d885a30066 0xfc2f68ed30176 0x14016801d0b12) (w 0x151c5c54039858a 0x1445088930fbe 0x6401681b9003a 0x1fdc063808e807b))) (q (q (w 0xb6c6e940439036 0x8ec11c87b305c6 0x308a025c5ed1da6 0x12c40687d70a8e) (w 0xf413f8043040e 0xfc22180390372 0x1dc010802d0032 0xcc1628005003a)) (q (w 0x3134280867a8067 0x17b476984330786 0x15640c983b88073 0x39f40c8833b1092) (w 0x3d8b62 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1794187),(2,16107651127),(3,139104932995288),(4,1761433),(6,98967590600843),(8,98967590600851),(9,64986515114352048893673518),(10,7626810007714493832351594782195768),(11,15033966698),(12,1581242),(13,837760800827555886),(14,16644522039),(15,16174424110),(16,14362787926),(17,12619041168280206852168),(18,136352328269855),(19,14631493803),(21,118210050646062),(22,16980066359),(23,1581239),(24,596753597936247363127318102163),(25,8264979101421706600494),(26,15570362414),(27,986390583647084590),(28,7140032177529712404441801123700823),(29,914332991219875886),(30,623997044324442236721522688046),(31,138555177181392),(32,284758249148939982398984740898),(36,106114751537198),(40,9150666031132933439622),(41,123705595084824),(42,114362967793803),(43,66497856833785376934101131),(45,14698111115),(46,93547158688905786350829006434148986099348587759861794),(47,1393961290517423085942268285764116435016572982),(50,1945621567262883896),(51,116561924391106),(53,76473745654665770687709231),(54,66196695470210570413162650),(57,130306356650178),(59,16712081623),(62,1080987070703943824),(63,14564114486),(64,131956496031856),(66,1116995523334570030),(67,131956093378672),(68,1121528812863365166),(69,74962256271178172065538094),(72,11208286254),(77,4422102624257213091369524367876211),(80,119860056342574),(82,7084346956007787855919),(83,1085468677547900974),(85,56995538679603557308529388907885961238),(86,16174882930),(89,12281446446),(90,1441218405574606903),(91,16711868610),(92,623997044324253003613557145646),(93,16711958729),(97,309521584070616983103435628578),(101,824246152849145902),(106,116561924382914),(107,977399330331181209),(108,102815813951534),(111,4888617853996325480650741540986939),(118,12282290222),(119,963870386419859607),(121,98968060395688),(122,1121528810648805422),(123,14564360390),(126,119861197332526),(129,1042382087327481035551121268758),(131,73752481730198266766049433),(133,102266863411246),(135,76171514199743421360849076),(137,132504104550446),(140,11342766126),(141,97318256042030),(142,95119232557102),(143,102816149495854),(144,114361491349550),(145,136905573720233),(146,131951194357894),(149,873778601320824878),(153,76169411009662954506772511),(156,13023815697238279733270),(161,1017931725500629039),(162,7121294495597609680942),(163,1085473625216540718),(166,1941675),(169,132503433453614),(170,9298280541963148509231),(179,136904365645870),(188,124259243450414),(193,11812266030),(194,596755108687315150041191505949),(200,1121528812863619186),(202,873790146729820294),(203,98967590600750),(204,1121499123901980838),(205,9187347845152077348910),(206,102262702350425),(208,8892199941622327353390),(209,873793445264703622),(210,873797843311214726),(211,132502561038382),(215,12282150958),(217,596749967690269139898234003485),(219,11409612846),(220,1135012671697158205),(223,124257096310953),(224,824257699667869742),(226,124256223830062),(227,136355549823191),(231,123158255108142),(232,299616250035522591037837475895),(233,66498484158208914511577236),(234,132502762373166),(236,12618090910408166268998),(237,7651278938),(238,124259243835439),(240,869298644482064430),(241,101716906524718),(242,7896048731246677614638),(246,7158178967747667476526),(249,102815948431406),(251,15167709230),(253,1117024664151457990),(257,1585335794821455960),(258,9298280541963148419118),(263,1116998272919207993),(266,102265722724398),(268,1950149902479065134),(271,594267440659900174887608541230),(272,1121520016837673154),(274,132504439087135),(276,623989487689375270816709279792),(278,11806208971389616201745),(281,1121496923200757806),(282,106114281971758),(284,26296534923594534450774047),(295,14315123814493300858897),(298,7896026206101581267083),(300,124258102992942),(301,9187577539179641741465),(302,16174620718),(304,75264524164657479972036667),(309,963870386487009419),(310,16174997654),(312,16175079495),(320,8264686342705036927031),(321,15101141190),(324,824242854582894622),(326,100617462112370),(331,100617327632498),(333,819754100241612915),(335,69955653855569445169670854628402978838),(340,6715331001493094449206),(341,14020966716625669070901),(357,37783396492985339442847800),(361,1116998273120755879),(362,1080992018237546640),(366,2072690),(368,8597025012095827361942),(388,1843401),(389,1794162),(398,1121498023584948377),(408,36573216069575573567225887),(436,131953476337832),(446,9298023808194401697969),(448,846825948315481241548315213846),(451,3394610782210705563670),(452,37782510941183410327478328),(457,124528251687765581784162329),(458,74962256262186360202010711),(459,101167352135726),(463,121510464929986),(465,616568194535689516738900328562),(468,16175079619),(469,8892344074404938547394),(473,132506990690505),(474,132503030833198),(481,132505379938498),(501,96768634216494),(504,1532018),(506,143617366974359995321851920390),(507,12765628834200420605963),(510,104576695600647841765367834),(512,119860459298954),(517,16913399932),(521,7505115550092362133623752429551632),(528,963870386419859479),(530,1135039612819472525),(542,123709421002775),(549,116562259886225),(553,1139547611097473229),(554,121510599155912),(556,106394770294026689950908432),(557,6490975243523901606472836494704662),(561,14362820694),(570,981902926334279795),(573,117112149532786),(577,981902380739747955),(579,842273747646120104),(580,9150593986729276547159),(581,981902380672106611),(592,98967590625448),(593,1085491220087267522),(597,76171514199759365017714803),(600,8892303521663098486890),(609,66497856869814173953056908),(610,1080963976730959895),(623,12684992558),(624,138554639917225),(636,98967590600871),(645,103674281299413228520480793),(655,8892375600152152965314),(679,15637749806),(683,981904030141407347),(684,1121528810447405224),(686,9150296712869919252510),(687,11408883751),(689,123707273224246),(694,1135030266232520860),(695,309520072913274905323253260317),(703,284753715308082447079826571286),(704,34759975013195857113899037),(706,9298276029017134923869),(707,4340955645010649875449451178524819),(708,1859699),(716,9335174032310597722306),(735,1117024664621220008),(739,37783211917454912755327005),(748,138554640040103),(754,36574286205931623916429337),(764,37783396492984790827851801),(775,1080988169812516979),(779,132506319511729),(784,15235178610),(786,1099002567986659442),(790,100617260548142),(791,995415378779332723),(799,136905641074802),(800,1135043461982617715),(807,1135043461982355571),(808,138553096355955),(818,1441253589946589201),(819,1769687),(829,1121528812863660146),(841,1966127),(845,16643981359),(852,16107405340),(853,3547451),(855,963853891262038105),(862,16912449583),(864,1121528813467639922),(870,3514655),(873,106114751733806),(875,139103322177744),(877,828762947421626482),(881,837770146676269171),(885,11812519982),(890,3547447),(891,3383611),(896,711649014735487006),(901,3547457),(902,3187015),(908,124528251687765581851271193),(909,1117024664151580787),(912,16107913306),(919,34760196396652087829258262),(928,27506272499037494252396573),(934,1116972981198831736),(936,80273610948714),(946,3416435),(949,1441187618577784849),(962,3416445),(965,8006323827735697784880),(967,1860035030454681622),(971,1135039612819472587),(987,136905372426409),(993,114359880827019),(1035,1103481976277581939),(1038,27808651550416138681237526),(1045,864771402066083904),(1046,136905372745926),(1056,10551947485560401289245),(1065,1121528810648805490),(1072,136905372442797),(1089,824250001945419890),(1118,14631354539),(1129,66498779238556251163148428),(1142,846816880043695580120248672326),(1186,3449209),(1217,15101116561),(1219,118209782210714),(1222,16913408201),(1223,3579078226249758760989),(1234,3514721),(1236,94905289007702009469853725),(1239,37783396492986988710199325),(1240,8892393589807691038872),(1241,3383643),(1243,1859771),(1252,3383607),(1256,2629943),(1262,3247018808625449877526),(1263,3383639),(1270,9150593984536427307062),(1273,16711606407),(1275,16175079626),(1282,37782510941183410327478320),(1283,74959267578856266007511130),(1285,16175079639),(1286,3416411),(1288,41875225666765077449196669880588877850),(1289,1761488),(1291,12765664863547799822362),(1295,16107421726),(1302,864793938631483456),(1303,9297978754048064987190),(1306,8265123215508995563547),(1311,16644964472),(1318,15033172015),(1320,1135030266030686301),(1321,1080987070167130256),(1322,1704071),(1324,1441187618644942865),(1326,3383667),(1330,37783211917445566571151389),(1331,36573585072016539659739153),(1334,1085473625686343726),(1337,33853797130285256305639458),(1340,9298275992726473170974),(1342,1116998267818156087),(1343,13651153631026661179442),(1350,1116976274834137143),(1358,100615985512595),(1362,1441218405574565936),(1366,7084369466306188484638),(1376,123617277192009961460531234),(1378,9150666048727602757678),(1381,132506252443864),(1396,1080969475833340048),(1402,1441220604597854264),(1409,12885426223),(1411,4543799551110257259754182165364767),(1413,37783175050993312446734358),(1423,12282363950),(1432,12282314798),(1445,132506319249577),(1447,1441220608355999797),(1456,1288077325875011610),(1461,4464634536726975143992),(1463,136904365760681),(1470,12214255663),(1477,75264524164657480039145532),(1482,136905372827856),(1484,139104932995265),(1487,68311614263863674535338006),(1489,96719895442927891903873054),(1491,12482723887),(1502,9150666047630171045977),(1505,1540345431904157783),(1515,13652184952592550150194),(1519,226511274123320),(1525,15168250022),(1527,7505105637502890508614596360028190),(1530,175934276116540),(1534,1777865),(1541,14429675667),(1545,1139547610493149365),(1549,873796744135131270),(1553,75264524164657480039145531),(1563,14631354506),(1564,138554640236752),(1571,16107618358),(1580,195),(1587,15168364710),(1600,136905372745894),(1603,10603585566),(1609,56826413423925238221193362),(1613,1135039612819210412),(1625,1121530462130987175),(1627,13960044683),(1628,56826413423925238221193367),(1631,127556369473702),(1638,15101149329),(1640,1135044011469701289),(1647,7896044216647773003834),(1649,1117015867252736089),(1650,8080547694432385982598),(1651,963857191877664907),(1652,1008889886528970839),(1674,102815948218414),(1678,1117024664151195814),(1679,37783396492990288788676637),(1682,136904768463029),(1683,87421711368216),(1684,9150449851754554531870),(1707,9150404784419448447030),(1711,309521584070549423609117614102),(1726,132506252042379),(1729,80273610948655),(1732,136905574195384),(1739,11437373169657520111647),(1756,11812552750),(1757,11409891374),(1758,8080538682834816122944),(1765,75264192533143952200892568),(1769,136905372663992),(1775,11843201539279130247199),(1778,136905372737712),(1793,1135026959979126877),(1796,1121502422705283248),(1802,9664061471),(1823,119860459257994),(1827,16107700288),(1831,102265722585134),(1835,132502560841774),(1839,71946777714159531832689697108019986472),(1842,11807033199947460124720),(1850,132504104607790),(1854,136905372598445),(1864,136905372737709),(1873,11409866798),(1874,16712081603),(1876,127558516924462),(1879,12416524334),(1897,16711704688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577098 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19ec28080190311 0x7c019803d0786 0x74769802d00ee 0x1b2019c0050bda) (w 0xfc6e5850d084e 0x32042d1803719ca 0xb1400c85890ca2 0xd403b85ed1da6)) (q (w 0x744c6825d0b62 0x393a01ac02d000a 0x62a021cc370b42 0xabc312804304aa) (w 0x140424e8d89063e 0xf41e1867b0c7e 0x7c12e80350616 0xb4162801900ee))) (q (q (w 0x7400285ed1da6 0x16240ed40338066 0x22c444c892504c2 0xcc2f58a4d02aa) (w 0x7401682c50032 0x1e5c4fb4033800a 0x16c4016844d006b 0x160198005003a)) (q (w 0x142c4808b188d 0x640128a1e803b 0xce0028c46805b 0x2694199857d1125) (w 0xe3438187090dee 0xe5c0a88279068e 0x2ba452981e3015e 0x10cc038818b00fa)))) (q (q (q (w 0x11465b823f19c6 0x1bac07380d303d2 0x2cc472782150076 0x3b405980cb035e) (w 0x6400e802d0066 0xb61f581c0803b 0x47465b8071043d 0x3b45988e4f0dd6)) (q (w 0x18840b3403d8066 0xc3c1cb828d01e6 0x2cc4727811d19ce 0x3b418580fd035e) (w 0x10e00e803d0066 0x62c057837d02a1 0x1c45298ae900fa 0x393c01d8cb7008a))) (q (q (w 0x32c10a8ea30dd6 0x3b416e80430466 0x6400e803d0066 0x393c00080a0803b) (w 0x3abc3108396807b 0x333410f8277037e 0x393c375803b023a 0x6401980ed1d46)) (q (w 0x1c05c401d803a 0x2ac25d403380fe 0x30dc0ab83c50162 0x56413582a90f76) (w 0x21dc232898f0fba 0x221c10782ca8077 0x27b401d8671006e 0x1fc333846310f2))))) (q (q (q (q (w 0x943ff81f7110a 0x74437886d0066 0xce2c480050032 0x2b2c36b85250ca1) (w 0x1fc019844d13ee 0x21da019c005003a 0x8201bc2610616 0xe24107805f0012)) (q (w 0x21bc43c819d0a66 0x221c43d886d0032 0x6ca004c005110a 0x158c4fb87dd07e6) (w 0x984004403b889a 0x21dc443803b10f2 0x21fc019830b05ba 0x1400c886f10da))) (q (q (w 0xed40164009803a 0xb600e8153001a 0x393c37585ff0241 0x3b400e85891d52) (w 0x9c440640338012 0xa242ae82030972 0x1c0414b862d0162 0xee16e881b1016)) (q (w 0xb40d7830119cd 0x1c244ef89a50076 0x200440d8af50e06 0x42c05382e30166) (w 0xb7418580fd08c6 0x740198019004a 0x1e3c381402d8012 0x8fc1e28ce3071e)))) (q (q (q (w 0x393c6be80b101a6 0x3a8c00d86eb007a 0xc2c07e8463005a 0x29c17180ed0166) (w 0x6e004801d0066 0x29c00d80f503c5 0x7400480ed0066 0x281c54e874c8013)) (q (w 0x9464380088037 0x277c011401d8032 0x17ac00440238e1a 0x20aa012c00510fe) (w 0x1b8c00c8dbd153a 0xb600e80250002 0x347c17d8d270fdd 0x17ac44c89250596))) (q (q (w 0x240ce8671005a 0x145c000801b003a 0x6e012801d0dc6 0x2c0a016c6930011) (w 0x9b2019c0090032 0x8c38c403b81ce 0x299c219824f0872 0x56c0ac87a90f9a)) (q (w 0x119429a852f0fde 0x2401d84630082 0xcc016819d003a 0x23d441d890b004a) (w 0x1a6c00485eb0036 0x6e0048a4d0012 0x89c72f40238616 0xe243a782410486)))))) (q (q (q (q (q (w 0x24942bc834f140a 0x242c44c88f51c06 0x240ce8b03000a 0x2f0c3e1403b8032) (w 0xb742f5803a807b 0x1a6c011801b0012 0x7ea00dc009149a 0x2e9c00440238506)) (q (w 0x128c06f86bc8077 0xea422680090ce2 0x6c016803b0066 0x1f3428581d88077) (w 0x10bc1e285eb11ea 0x1b5c2668a0b08c6 0xcc01d865102ca 0x74004802d089a))) (q (q (w 0x61449240338036 0x2c0c2f588f50fde 0x1134185815f174e 0x6401982dd005a) (w 0x1a6c00d801d0012 0x1c0aa401b8012 0x35200ec07f0b12 0x3c225842f00aa)) (q (w 0x21842cc8694801f 0xce27c85dd1cfa 0x147c2c48c8116de 0x16c40038c1317fa) (w 0x10e2288c388077 0x11600480610f3a 0x10942ac8d250985 0x1fbc09780311cfa)))) (q (q (q (w 0x22c44928c230a8e 0x12ac02285eb149a 0x2dbc05d85a3032a 0x27cc00085891902) (w 0x2462c803b0b62 0x6400d8025005a 0x17ac09988f48063 0xec0188045808a)) (q (w 0x9400d80190b62 0xc6016800918b2 0xc2c00c82dd0089 0x16c40048031004a) (w 0x24643802d0036 0x16c401d80348063 0x6c012cc59004a 0xd60168031089a))) (q (q (w 0x2e5436080730441 0x6c62c80350322 0xc60168031089a 0x1400d807f000d) (w 0x221c00e8036806b 0x21bc4368879006a 0xb400480050032 0x147c01940058036)) (q (w 0x3a946408b6f1826 0xb745fe85890b62 0x6c002802d000e 0x339454e8194800f) (w 0x19440008ea51902 0xb400289f30b12 0x6003801b0062 0x26a43f0812900ad))))) (q (q (q (q (w 0x48c25286ab001a 0x18fc33d84a90e9e 0x22e475283c30072 0x20ac61c830b1152) (w 0x27cc00488891162 0x1c00c810f0b62 0x14000803110a6 0x6c016807708c6)) (q (w 0x374c1d18d88801b 0x1d3c3858a5905c6 0x5643ce8cdf0af2 0x14cc5c581b902b6) (w 0x2400c88a11122 0x4056830b000e 0x6c01680770062 0x1c2c332401d801a))) (q (q (w 0x1ec431f874f1b12 0x3a9422883c30072 0x36243858bf48067 0xcc31f874f069e) (w 0x7461c83c30072 0xc2c0038009001a 0x118c75285b10002 0x3600d802d00ee)) (q (w 0x22e445489a90fc1 0x6e41c588891162 0x25c38586ab024e 0x11ec33d84a90e9e) (w 0x13e473e83c30072 0x220c14b82e3061a 0x118c00680dd0db6 0xc2c4298ea500ee)))) (q (q (q (w 0x2400c80070002 0x6c0028031005a 0x92000c009149a 0xb400d8001089a) (w 0x19c2298c38800b 0x11342d880050d82 0x4184802d0752 0xc0c0f140018036)) (q (w 0x1e1958000800b 0x2004c6790001 0xa3c000400d8ce6 0x6e1b080008033) (w 0x200ec3670001 0x4fc00040258282 0xc609d8000805b 0x2019c1310001))) (q (q (w 0x4dc00040358686 0xe60968000806f 0x201dc3450001 0xcf4000404587e2) (w 0x1360f980008097 0x2027c0d90001 0xdac000405586c6 0x17e08f800080af)) (q (w 0x2031ca2d0001 0x324c00040679972 0x1b665f800080d3 0x2037c4870001) (w 0x26dc0004073828a 0x1e668a800080eb 0x203dc7b70001 0x784000407d8332))))))) (q (q (q (q (q (q (w 0x22e17080008107 0x2003c00707e9 0x7b40004085810a 0xae0158000811b) (w 0x65a000c1e50001 0x1cc536408f9b76 0x1ce73a8cd10336 0x24e01980390349)) (q (w 0x146c00385cb0c29 0x30406282ab07ee 0x1c2c4d98a5d0f0a 0x1d3c3a287470272) (w 0x10841c0400788ca 0x2e8c40d40958042 0x26640c8aad1006 0x1e8a039cb9900e5))) (q (q (w 0x1b4c375409d8826 0x391a04fc4a10232 0x28fc14085e7002e 0x162438d8021188e) (w 0xe545854087810e 0x73c26287210816 0x162438d8021001a 0x14cc006840a8143)) (q (w 0xa044818bbd0e5e 0x28fc26287211c8e 0x1c6c01080a1188e 0x1f32043c0870b12) (w 0x102c23285f902fa 0x311c51f87210bce 0x1c6c010800d0012 0x28604380810b12)))) (q (q (q (w 0x391c42080b511f5 0x210445440a7988e 0x210447e40a990de 0x29c054835f110e) (w 0x1aa204cc6a90132 0x18a42e38d5f00a6 0xbb4232800d0816 0x13143908e470bce)) (q (w 0x246238a3f143e 0x162438d80210142 0x16fa029c0870102 0x10bc2d383ed0a9e) (w 0x14c046809107a6 0x13e2029c0450b12 0x287a02ac01b00aa 0x8438189c91b2e))) (q (q (w 0x2140e380b505da 0x21e0e28d1d036a 0x15e02b801d09f1 0x347402a80871c8d) (w 0x1d41a381c5188e 0x232029c0530076 0x27a043c58903ee 0x13402980870032)) (q (w 0x864032409f808a 0xa041768629177a 0x311c51f8e470816 0x1962c4871b0042) (w 0x2b043b4875717ad 0x20ec48582390432 0x102c2f382ed0c52 0x311c51f8a1f1c8e))))) (q (q (q (q (w 0x46400680650102 0x8400c84a10396 0x13413c871b010e 0x1142c4809f00a6) (w 0x102c585872080cb 0x311a043c4d5098a 0x25439986f505a2 0x5f4011843d078a)) (q (w 0x2413c8087039e 0x21468e81b500a6 0x8d42c4871b0042 0x26ba011c065001a) (w 0x221c43b879b04a6 0x15fc390409590de 0x27e1e28c47098a 0x2ba400783bb03f6))) (q (q (w 0x9e4028829b00be 0x1462c4871b0042 0x22ac481828110f1 0x5c4129845a8143) (w 0x1c0c04c809d1c8e 0x1bbc4e486cd0eca 0x28406382d10de6 0x1c6c0108a1f010e)) (q (w 0x2543ee40998b12 0x28404080990ac6 0x193c0088079010e 0x6d416980510032) (w 0x3400481c51a3a 0x6dc042871b0042 0x8c032805304f2 0x161a011c0450b12)))) (q (q (q (w 0x164469839f0c5e 0x26c422183c30802 0x24027804d003e 0x181c0c1808d029a) (w 0x6840a382b9029a 0x39d425080830736 0x134011800d09c2 0x14e6ef838a80a3)) (q (w 0x166375859f1179 0x41a032c04d1936 0x61c1d585110212 0xefc20b86410986) (w 0x17fc21684010836 0x9c032811b00da 0x240a6804b0766 0x7c028804f001a))) (q (q (w 0x234026825d0942 0x64011858903ee 0x97425081f7011a 0x7e2c4804d0046) (w 0x35c058820f173d 0x1fc02a844304da 0x199c6338a13099a 0x16240d38085079e)) (q (w 0x15602b8ea280a3 0x22a4031853d070d 0x15e00488b90fc2 0x15c176855f00a5) (w 0x355c2b74053818e 0x21bc44388770fba 0x1f5a029c00900a6 0x202c40d8a7914ca)))))) (q (q (q (q (q (w 0x21203cc8031a52 0x8402a807900a6 0x241a3808300a2 0x8c0d3800d0076) (w 0x44c0114051803e 0x306c1364081803e 0x20e0bc861700be 0x21e0d381d501e5)) (q (w 0x8c02885890105 0x80c29980068107 0x29fa003c9ed10f2 0x1c0c55288b900c6) (w 0xb4437789c90eca 0x1c0104063818e 0x21dc2b180079042 0x18c437887f110e))) (q (q (w 0x3a8c02f81b5047e 0x9e40438019034a 0x18e04281b70042 0x20341ae8a7300b9) (w 0x2d41c7876b0cb6 0x1c2c3b98171169e 0x17943b48a5d0f6a 0x206c53c879517de)) (q (w 0x1ffc4018d291016 0x17b403187f9101e 0x395c042802104f2 0x21bc063805680bb) (w 0x27245ef8db880af 0x28bc06382ed059a 0x1e2029c05300ae 0x200c40d87d706be)))) (q (q (q (w 0x9e4042805d00a6 0x20400480830042 0x7c011800d00a2 0x28341fe401f808a) (w 0x2d84364840b0e42 0x1aa450f8c470047 0x1222029c00d00a3 0x1b2c14f8a0d142e)) (q (w 0x1765b080c70d92 0x221c43b800710dd 0x84528805d10fe 0x17601a801e800f) (w 0x16c031c1b70249 0x1e602e801f004a 0x14c01c803300c5 0x7c086871b0042))) (q (q (w 0x14e03c858900ba 0x9402d81b70255 0x16e02e8db8804b 0x203453c8d2916d5) (w 0x1e010800714a2 0x1c22685d91d45 0xed404786170126 0x94006805b1cea)) (q (w 0x7c08681b7010a 0x1142c4805d00a6 0x2b140df8b1e800f 0x23aa00fc00700ea) (w 0xe0428883ab002a 0x277c4a283bf082e 0x10b438187070802 0x19411f85ff071e))))) (q (q (q (q (w 0x2c406682e30012 0xa40d283970026 0x1bc2d6808b078a 0x169412c8beb0942) (w 0x13402785891696 0x7c00680ed0166 0x1140038b31000e 0x25c08280ee800f)) (q (w 0x19a433682c10aae 0x26c6e540138032 0x4c18e82b901de 0x12c704801900b2) (w 0x9c02681670942 0x4e2c480070012 0xb0c04b86490905 0x4c04640158032))) (q (q (w 0x287c51a89dc8027 0x277c05887450af2 0x13342ab88ed012e 0x5b4574401f8042) (w 0x28c00a80ef02de 0x18bc0e98400802b 0x3bc0388097085a 0x54189831d15d2)) (q (w 0x12c00480190146 0x1aa408a8022802b 0x8462387210047 0x13c00a8a1f0012) (w 0x59c250808d001a 0x1c05b8589009a 0x16240fb40138026 0x3aa009c0350026)))) (q (q (q (w 0xda200ac4750c1e 0x1d40e2806909be 0x115446940258026 0x167c21880f7008e) (w 0x205c15786690cd6 0x2ec0e280550076 0x19aa013cea300ea 0xec40b866905aa)) (q (w 0x3a8c00d83130092 0x2c1c3c584ae8037 0x8a201ac347057a 0x12bc266807f0046) (w 0x15c01a803b0566 0x842b68a51143e 0x88465940238c92 0x192412d80231306))) (q (q (w 0x6c13b800f077e 0x17c11f8ea3004e 0x122c01281ad034a 0x3403a81c5002a) (w 0x3e0048013000e 0x27a00dc0b7000d 0x9e47518c37036a 0x846dc821b0076)) (q (w 0x16240e280110036 0x3c00580090026 0x7c1e280f68017 0x3bc283850114a2) (w 0x19ac00d8557012e 0x7415e82b7057e 0x3c00580190076 0x240098007001a)))))))) (q (q (q (q (q (w 0xe4019812a8017 0x302c00a400f8016 0x4402880208023 0x342c48009001e) (w 0x4c0db800b021a 0x7542ac400b808a 0x1142c4820500f6 0xabc6c4400f801a)) (q (w 0x28441144011856a 0x1dc01f844d0042 0x4401d810d0126 0x1cc11f8089099a) (w 0x3c0d68d251936 0x1b410283c50122 0x16c42c48009105a 0x1c006800b008a))) (q (q (w 0x3b4002807c8017 0x19a002c0070016 0x68a003c15709be 0xdc018804d036e) (w 0x6b40268007000a 0x114002802b0002 0x40268b30800f 0x11400380050056)) (q (w 0x113422884588003 0x274473240058866 0x2a34118822b059e 0x2e3498000800f) (w 0x3e45c83311261 0x22a445580c3116d 0xcc447d40119052 0xfcc1e2881c8027)))) (q (q (q (w 0x4e4002842d085e 0xcc42c2400580c2 0x440098465000a 0x1f82002c0c7001e) (w 0x1e7c232874102ea 0x8ac002400f9152 0x1601085eb0462 0x3c003817b1c29)) (q (w 0x2400289f707e6 0x34005815500c2 0x16240ee8021018e 0x17ac00b40058002) (w 0xfcc2c087a4800f 0x1844fb817f0f26 0x14004800702ee 0x2c2c481dd0042))) (q (q (w 0x2df40008c870002 0x10c70a40058002 0x34000800b0b62 0x41e78224801f) (w 0x5d470a40118016 0x30c2e38a4d0fde 0x18a400488f508ca 0x22c4472800d124a)) (q (w 0x17ac00889231076 0x140178001001e 0x261c002c001190e 0x460048c36801f) (w 0x4e000806b02a9 0x38fa008c0290021 0x5652a83d30886 0x5e00085890285))))) (q (q (q (q (w 0x744020800911e9 0x4c53e892309aa 0x1624526887f1076 0x17ac00580170042) (w 0x12c467440138002 0x249402080c3099a 0x239447a800d1c06 0x261c52680091076)) (q (w 0x17ac00580050026 0x440ab40098002 0x1400480038006 0xdc01887508013) (w 0xc40168015000a 0x1400085eb0012 0x1c00040098016 0x77400040078012))) (q (q (w 0x1abc08140098b12 0x2f411689230e0e 0x1f343d4887f02aa 0x342f586931162) (w 0x162400080090042 0x26002800702d2 0x37947488b4b0149 0x5a42c480010d26)) (q (w 0xf2006c005000e 0x1134357839313be 0x1f3447289230ea2 0x2a742f586931162) (w 0x4004800f001a 0x140018007000a 0x140b280068007 0x5ac00240038006)))) (q (w 0x2952001c003000e 0x40058d83089a 0xc01b8031000e 0x62c8045000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h55 h59 h61 h80 h95 h103 h115 h117 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577098 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3965,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R Z1903 u117 117),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4046,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,Z2106,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u80 Z596 80),(R Z4136 u117 117),(R u80 Z596 80),(R u80 Z596 80)⟩,Z1423,Z2265,Z3613⟩,⟨(R u80 Z824 80),Z1550,(R u80 Z2479 80),Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R u98 Z1948 98),(R u125 Z2956 125)⟩,⟨⟨Z488,Z4064,Z488,Z488⟩,Z1288,(R u98 Z2151 98),Z3325⟩,⟨⟨Z634,(R Z4159 u117 117),Z634,Z634⟩,Z1442,(R (R Z2300 u47 47) u61 61),Z3690⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1666 1) 34),(R u115 Z2636 115),Z3905⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4010,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1184,(R u103 Z2039 103),Z2995⟩,⟨⟨Z525,Z4084,Z525,Z525⟩,(R u82 Z1334 82),Z2211,Z3452⟩,⟨Z663,(R u125 Z1492 125),Z2342,Z3745⟩,⟨Z960,(R u98 Z1742 98),(R u55 Z2701 55),Z3926⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4027,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1215,Z2067,Z3111⟩,⟨⟨Z554,Z4116,Z554,Z554⟩,(R (R Z1393 u95 95) u123 123),Z2236,Z3521⟩,⟨(R u80 Z808 80),Z1527,Z2369,Z3823⟩,⟨(R u82 Z1000 82),(R u34 Z1812 34),(R Z2801 u117 117),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3970,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1087 18),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4050,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1262,Z2115,(R u125 Z3208 125)⟩,⟨⟨(R u80 Z610 80),Z4140,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1427,Z2269,Z3618⟩,⟨(R u80 Z828 80),(R (R Z1628 u31 31) u64 64),(R Z2539 u117 117),Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3987,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u7 Z1135 7),(R (R (R u103 Z2005 103) u111 111) u119 119),Z2966⟩,⟨⟨Z501,Z4069,Z501,Z501⟩,(R u18 Z1302 18),(R u98 Z2158 98),Z3337⟩,⟨⟨Z646,Z4163,Z646,Z646⟩,Z1446,(R u125 Z2322 125),Z3706⟩,⟨(R u82 Z907 82),(R u98 (R u65 Z1692 65) 98),(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4014,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,(R u103 Z2043 103),Z3007⟩,⟨⟨Z532,(R Z4093 u117 117),Z532,Z532⟩,(R Z1362 u31 31),(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨Z690,Z1501,Z2355,Z3760⟩,⟨Z964,(R u103 Z1777 103),Z2710,Z3931⟩⟩,⟨⟨⟨Z369,Z4032,Z369,Z369⟩,Z1223,Z2080,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z558,Z4121,Z558,Z558⟩,Z1399,Z2247,Z3559⟩,⟨(R u80 Z812 80),Z1533,Z2375,Z3841⟩,⟨Z1023,(R u98 Z1828 98),(R u63 (R u55 Z2815 55) 63),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1095 18),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4055,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1271,(R u34 Z2122 34),Z3220⟩,⟨⟨Z620,Z4146,Z620,Z620⟩,Z1432,Z2273,Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1632 u16 16) u64 64),(R u34 (R u18 Z2561 18) 34),Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3996,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u55 (R u7 Z1148 7) 55),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z2972⟩,⟨⟨Z512,(R Z4074 u117 117),Z512,Z512⟩,(R u82 Z1319 82),Z2170,Z3385⟩,⟨⟨Z652,Z4167,Z652,Z652⟩,Z1464,Z2331,Z3722⟩,⟨(R u82 Z914 82),(R u34 (R Z1729 u2 2) 34),(R u115 Z2678 115),Z3917⟩⟩,⟨⟨⟨Z262,Z4018,Z262,Z262⟩,Z1200,(R u103 Z2047 103),Z3015⟩,⟨⟨Z543,Z4097,Z543,Z543⟩,(R (R Z1367 u31 31) u59 59),Z2227,Z3488⟩,⟨Z722,Z1507,Z2359,Z3765⟩,⟨(R u18 Z974 18),(R u103 Z1790 103),Z2753,Z3937⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4036,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1231,Z2091,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z562,Z4125,Z562,Z562⟩,Z1404,Z2254,Z3575⟩,⟨(R u80 Z816 80),Z1540,Z2380,Z3854⟩,⟨Z1046,Z1850,(R u55 Z2863 55),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3979,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1109 82),(R u98 Z1937 98),(R u125 Z2944 125)⟩,⟨⟨Z459,(R Z4060 u117 117),Z459,Z459⟩,Z1283,(R u34 Z2135 34),Z3318⟩,⟨⟨Z630,Z4150,Z630,Z630⟩,Z1438,Z2285,Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),(R u80 Z1649 80),(R u98 (R u82 Z2587 82) 98),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4004,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2029,Z2990⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,(R u82 Z1328 82),(R (R Z2195 u47 47) u59 59),Z3437⟩,⟨Z657,(R (R Z1473 u31 31) u61 61),Z2337,Z3735⟩,⟨Z948,(R u98 Z1735 98),(R u115 Z2682 115),Z3922⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4023,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1211,Z2055,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z547,Z4101,Z547,Z547⟩,Z1381,Z2231,Z3495⟩,⟨(R u80 Z804 80),Z1513,Z2364,Z3794⟩,⟨(R u18 Z985 18),(R u34 Z1800 34),Z2776,Z3942⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4041,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,Z2097,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z581,Z4130,Z581,Z581⟩,Z1412,Z2258,Z3591⟩,⟨(R u80 Z820 80),Z1546,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3861⟩,⟨(R Z1071 u117 117),(R Z1875 u39 39),Z2897,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3966,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),Z1905,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4047,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1256,Z2111,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u80 Z597 80),Z4137,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1424,Z2266,Z3614⟩,⟨(R u80 Z825 80),Z1551,(R (R Z2482 u111 111) u128 128),Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),(R u98 Z1949 98),(R u125 Z2957 125)⟩,⟨⟨Z491,Z4065,Z491,Z491⟩,(R u18 Z1290 18),(R u98 Z2152 98),Z3327⟩,⟨⟨Z637,(R Z4160 u117 117),Z637,Z637⟩,Z1443,(R (R Z2302 u47 47) u61 61),Z3691⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1668 1) 34),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4011,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1187,(R u103 Z2040 103),Z3001⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,Z1337,(R (R Z2217 u111 111) u123 123),Z3456⟩,⟨Z664,(R u125 Z1493 125),Z2343,Z3756⟩,⟨(R u115 Z961 115),(R u98 (R Z1745 u66 66) 98),(R u55 Z2703 55),Z3927⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4029 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1216,Z2070,Z3112⟩,⟨⟨Z555,Z4117,Z555,Z555⟩,Z1394,Z2240,Z3525⟩,⟨(R u80 Z809 80),Z1528,Z2370,Z3833⟩,⟨(R u82 Z1007 82),(R u34 Z1815 34),(R Z2802 u117 117),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3971,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1088 18),(R u34 Z1916 34),Z2912⟩,⟨⟨(R u65 Z443 65),Z4051,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1264,Z2116,(R u125 Z3209 125)⟩,⟨⟨Z615,(R Z4143 u117 117),Z615,Z615⟩,Z1428,Z2270,Z3619⟩,⟨(R u80 Z829 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3988,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u55 (R u7 Z1139 7) 55),(R (R u103 (R Z2007 u71 71) 103) u119 119),Z2968⟩,⟨⟨Z504,Z4070,Z504,Z504⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3339⟩,⟨⟨Z648,Z4164,Z648,Z648⟩,Z1447,(R Z2324 u111 111),Z3716⟩,⟨(R u82 Z909 82),(R u98 (R u65 Z1694 65) 98),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3914⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4015,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1196,(R u103 Z2044 103),Z3010⟩,⟨⟨Z539,(R Z4094 u117 117),Z539,Z539⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨(R Z694 u16 16),Z1502,Z2356,Z3762⟩,⟨Z970,(R u115 (R u103 Z1778 103) 115),(R u55 Z2712 55),Z3933⟩⟩,⟨⟨⟨Z372,Z4033,Z372,Z372⟩,Z1226,Z2086,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z559,Z4122,Z559,Z559⟩,Z1400,Z2250,Z3560⟩,⟨(R u80 Z813 80),Z1534,Z2377,Z3842⟩,⟨Z1032,(R u98 Z1836 98),(R u63 (R u55 Z2821 55) 63),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3976 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1103 82),(R u34 Z1924 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4056,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,(R u34 Z2125 34),Z3221⟩,⟨⟨Z621,Z4147,Z621,Z621⟩,Z1433,Z2274,Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),Z1643,(R u98 (R u82 Z2577 82) 98),Z3896⟩⟩,⟨⟨⟨Z194,Z3997,Z194,Z194⟩,Z1156,Z2011,Z2977⟩,⟨⟨Z513,Z4075,Z513,Z513⟩,(R u82 Z1322 82),(R (R Z2191 u47 47) u59 59),Z3412⟩,⟨Z653,(R (R Z1469 u31 31) u61 61),Z2332,Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1730 98),(R u115 Z2679 115),Z3918⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4019,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1202,Z2051,Z3016⟩,⟨⟨Z544,Z4098,Z544,Z544⟩,Z1369,Z2228,Z3489⟩,⟨Z724,Z1508,Z2361,Z3771⟩,⟨(R u18 Z981 18),(R u115 (R u103 Z1791 103) 115),Z2755,Z3938⟩⟩,⟨⟨⟨Z406,Z4037,Z406,Z406⟩,Z1232,Z2093,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z563,Z4126,Z563,Z563⟩,Z1406,Z2255,Z3578⟩,⟨(R u80 Z817 80),Z1541,Z2435,Z3858⟩,⟨Z1051,Z1852,(R u55 Z2865 55),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3980,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1113 82),(R u98 Z1938 98),(R u125 Z2945 125)⟩,⟨⟨(R Z483 u2 2),Z4061,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1285,(R u34 Z2137 34),Z3321⟩,⟨⟨Z631,Z4151,Z631,Z631⟩,Z1439,(R (R Z2297 u47 47) u61 61),Z3642⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1654 u95 95) u128 128),(R u115 Z2623 115),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4007 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2031,Z2991⟩,⟨⟨Z521,Z4081,Z521,Z521⟩,(R u82 Z1329 82),(R (R Z2196 u47 47) u59 59),Z3439⟩,⟨Z658,(R u125 Z1480 125),Z2338,Z3737⟩,⟨(R u115 Z950 115),(R u98 Z1736 98),Z2690,Z3923⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4024,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1212,Z2063,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z548,Z4102,Z548,Z548⟩,(R (R Z1389 u95 95) u123 123),Z2232,Z3496⟩,⟨(R u80 Z805 80),Z1514,Z2365,Z3799⟩,⟨(R u18 Z986 18),(R u34 Z1802 34),Z2793,Z3943⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4042,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1236,Z2100,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨(R Z587 u16 16),Z4131,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1413,Z2259,Z3593⟩,⟨(R u80 Z821 80),Z1547,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3863⟩,⟨(R Z1072 u117 117),(R u103 Z1880 103),Z2898,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1082 18),(R u34 Z1906 34),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z426 1),Z4048,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1259,Z2112,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u80 Z598 80),Z4138,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1425,Z2267,Z3615⟩,⟨(R u80 Z826 80),Z1606,Z2488,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3985,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u98 Z1950 98),(R Z2962 u123 123)⟩,⟨⟨Z497,Z4066,Z497,Z497⟩,(R u18 Z1293 18),(R u98 Z2154 98),Z3328⟩,⟨⟨Z643,(R Z4161 u117 117),Z643,Z643⟩,Z1444,(R u125 Z2310 125),Z3697⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1669 1) 34),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4012,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1190,(R u103 Z2041 103),Z3003⟩,⟨⟨Z530,Z4086,Z530,Z530⟩,Z1341,(R Z2218 u111 111),Z3458⟩,⟨Z671,(R Z1494 u95 95),Z2344,Z3758⟩,⟨(R u115 Z962 115),Z1746,(R u55 Z2704 55),Z3929⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u39 39),Z4030,(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,Z1217,Z2076,Z3117⟩,⟨⟨Z556,(R Z4119 u117 117),Z556,Z556⟩,Z1395,Z2241,Z3546⟩,⟨(R u80 Z810 80),Z1529,Z2371,Z3835⟩,⟨(R u82 Z1009 82),(R u98 Z1826 98),(R Z2804 u117 117),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3972,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1089 18),(R u34 Z1917 34),Z2922⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,Z2117,(R u125 Z3211 125)⟩,⟨⟨Z618,(R Z4144 u117 117),Z618,Z618⟩,Z1429,Z2271,Z3620⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3879⟩⟩,⟨⟨⟨Z146,Z3992,Z146,Z146⟩,(R u55 Z1142 55),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z2969⟩,⟨⟨(R Z506 u66 66),Z4071,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u18 Z1305 18),(R u98 Z2163 98),Z3341⟩,⟨⟨Z650,Z4165,Z650,Z650⟩,Z1453,Z2329,Z3718⟩,⟨(R u82 Z910 82),(R u98 (R u65 Z1695 65) 98),Z2647,Z3915⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4016,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1197,(R u103 Z2045 103),Z3012⟩,⟨⟨Z541,Z4095,Z541,Z541⟩,(R (R Z1364 u31 31) u59 59),Z2223,Z3465⟩,⟨(R Z695 u16 16),Z1503,Z2357,Z3763⟩,⟨(R u18 Z971 18),(R u115 Z1780 115),(R u55 Z2713 55),(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z395,Z4034,Z395,Z395⟩,Z1228,Z2088,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z560,Z4123,Z560,Z560⟩,Z1401,Z2252,Z3572⟩,⟨(R u80 Z814 80),Z1538,Z2378,Z3848⟩,⟨Z1038,(R u98 Z1837 98),Z2859,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3977,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1107 82),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4057,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,(R u34 Z2132 34),(R Z3229 u128 128)⟩,⟨⟨Z622,Z4148,Z622,Z622⟩,Z1436,Z2275,Z3637⟩,⟨(R u82 (R u65 Z859 65) 82),(R u80 Z1644 80),(R u98 (R u82 Z2583 82) 98),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3998,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1177 u95 95) u119 119),Z2026,Z2978⟩,⟨⟨Z517,Z4076,Z517,Z517⟩,(R u82 Z1323 82),(R Z2192 u47 47),Z3417⟩,⟨Z654,(R (R Z1470 u31 31) u61 61),Z2333,Z3730⟩,⟨Z917,(R u98 Z1731 98),(R u115 Z2680 115),Z3919⟩⟩,⟨⟨⟨Z277,Z4020,Z277,Z277⟩,Z1205,Z2052,Z3071⟩,⟨⟨Z545,Z4099,Z545,Z545⟩,Z1370,Z2229,Z3491⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1509,Z2362,Z3773⟩,⟨(R u18 Z982 18),(R u115 Z1792 115),Z2761,Z3939⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4039,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1233,Z2094,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z564,(R Z4128 u117 117),Z564,Z564⟩,Z1407,Z2256,Z3579⟩,⟨(R u80 Z818 80),Z1542,Z2446,Z3859⟩,⟨Z1052,Z1860,(R u55 Z2866 55),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3981,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1114 82),(R u98 Z1942 98),Z2947⟩,⟨⟨(R Z484 u2 2),Z4062,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1286,(R u98 Z2145 98),Z3323⟩,⟨⟨Z632,Z4152,Z632,Z632⟩,Z1440,(R Z2298 u47 47),Z3651⟩,⟨(R u18 Z891 18),Z1659,(R u115 Z2624 115),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4008 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2032 u39 39),Z2992⟩,⟨⟨Z522,Z4082,Z522,Z522⟩,(R u82 Z1331 82),Z2200,Z3445⟩,⟨Z659,(R u125 Z1482 125),Z2339,Z3739⟩,⟨Z951,(R u98 Z1737 98),Z2691,Z3924⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4025,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1213,Z2064,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z550,Z4114,Z550,Z550⟩,(R (R Z1390 u95 95) u123 123),Z2233,Z3498⟩,⟨(R u80 Z806 80),Z1515,Z2367,Z3813⟩,⟨(R u82 Z997 82),(R u34 Z1810 34),Z2794,Z3944⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4043,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,Z2102,Z3177⟩,⟨⟨(R Z588 u16 16),Z4132,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1414,Z2261,Z3595⟩,⟨(R u80 Z822 80),Z1548,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3864⟩,⟨(R Z1074 u117 117),(R u103 Z1882 103),Z2901,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4049,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1260,Z2114,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u80 Z604 80),Z4139,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1426,Z2268,Z3616⟩,⟨(R u80 Z827 80),Z1617,(R Z2511 u51 51),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u55 Z1133 55),(R u103 Z1985 103),Z2965⟩,⟨⟨Z498,Z4068,Z498,Z498⟩,(R u18 Z1297 18),(R u98 Z2157 98),Z3333⟩,⟨⟨Z645,Z4162,Z645,Z645⟩,Z1445,(R u125 Z2319 125),Z3703⟩,⟨(R u82 Z906 82),(R u98 (R u65 Z1689 65) 98),(R (R u115 Z2643 115) u119 119),Z3909⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4013,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1191,(R u103 Z2042 103),Z3004⟩,⟨⟨Z531,Z4090,Z531,Z531⟩,Z1344,(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨Z678,Z1500,Z2345,Z3759⟩,⟨(R u115 Z963 115),(R (R Z1769 u39 39) u51 51),Z2706,Z3930⟩⟩,⟨⟨⟨Z353,Z4031,Z353,Z353⟩,Z1218,Z2077,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z557,Z4120,Z557,Z557⟩,Z1398,Z2242,Z3553⟩,⟨(R u80 Z811 80),Z1532,Z2374,Z3840⟩,⟨(R u82 Z1011 82),(R u98 Z1827 98),(R u63 (R u55 Z2808 55) 63),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3973,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1094 18),(R u34 Z1918 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4054,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,(R u34 Z2119 34),(R u125 Z3212 125)⟩,⟨⟨Z619,Z4145,Z619,Z619⟩,Z1430,Z2272,Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3881⟩⟩,⟨⟨⟨Z158,Z3995,Z158,Z158⟩,(R u55 (R u7 Z1145 7) 55),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),Z2971⟩,⟨⟨(R Z509 u66 66),Z4072,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1316 82),Z2166,Z3375⟩,⟨⟨Z651,Z4166,Z651,Z651⟩,Z1455,Z2330,Z3719⟩,⟨(R u82 Z912 82),(R u34 Z1719 34),(R Z2670 u51 51),Z3916⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4017,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1199,(R u103 Z2046 103),Z3013⟩,⟨⟨Z542,Z4096,Z542,Z542⟩,(R (R Z1366 u31 31) u59 59),Z2224,Z3467⟩,⟨(R u80 Z709 80),Z1504,Z2358,Z3764⟩,⟨(R u18 Z972 18),(R u115 (R u103 Z1789 103) 115),(R u55 Z2716 55),Z3936⟩⟩,⟨⟨⟨(R u80 Z397 80),Z4035,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1229,Z2089,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z561,Z4124,Z561,Z561⟩,Z1403,Z2253,Z3574⟩,⟨(R u80 Z815 80),Z1539,Z2379,Z3849⟩,⟨Z1043,(R u98 Z1839 98),(R u55 Z2862 55),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3978,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1108 82),(R u98 Z1936 98),(R u125 Z2943 125)⟩,⟨⟨Z455,Z4058,Z455,Z455⟩,Z1277,(R u34 Z2134 34),Z3317⟩,⟨⟨Z628,Z4149,Z628,Z628⟩,Z1437,Z2276,Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),(R u80 Z1646 80),(R u98 (R u82 Z2586 82) 98),Z3899⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4000,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1178 u71 71) u119 119),Z2028,Z2989⟩,⟨⟨Z518,Z4077,Z518,Z518⟩,(R u82 Z1325 82),(R (R Z2193 u47 47) u59 59),Z3432⟩,⟨Z656,(R (R Z1471 u31 31) u61 61),Z2335,Z3733⟩,⟨(R Z940 u51 51),(R u98 Z1732 98),(R u115 Z2681 115),Z3921⟩⟩,⟨⟨⟨Z281,Z4021,Z281,Z281⟩,Z1210,Z2054,Z3087⟩,⟨⟨Z546,Z4100,Z546,Z546⟩,Z1375,Z2230,Z3493⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1510,Z2363,Z3774⟩,⟨(R u18 Z983 18),Z1799,Z2762,Z3940⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4040,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1234,Z2096,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,Z1411,Z2257,Z3589⟩,⟨(R u80 Z819 80),Z1545,(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨Z1063,Z1872,(R u55 Z2869 55),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3982,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1115 82),(R u98 Z1943 98),(R u125 Z2955 125)⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,Z1287,(R u98 Z2148 98),Z3324⟩,⟨⟨Z633,(R Z4158 u117 117),Z633,Z633⟩,Z1441,(R (R Z2299 u47 47) u61 61),Z3670⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1663 1) 34),(R u115 Z2630 115),Z3903⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4009,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,(R Z2034 u39 39),Z2994⟩,⟨⟨Z524,Z4083,Z524,Z524⟩,(R u82 Z1332 82),Z2205,Z3451⟩,⟨Z660,(R u125 Z1491 125),Z2341,Z3741⟩,⟨(R u115 Z952 115),(R u98 Z1739 98),Z2699,Z3925⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4026,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1214,Z2065,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z551,Z4115,Z551,Z551⟩,(R (R Z1392 u95 95) u123 123),Z2235,Z3505⟩,⟨(R u80 Z807 80),Z1516,Z2368,Z3817⟩,⟨(R u82 Z998 82),(R u34 Z1811 34),Z2795,Z3945⟩⟩,⟨⟨⟨(R u1 Z421 1),(R Z4045 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,Z2103,Z3196⟩,⟨⟨(R Z590 u16 16),Z4134,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1421,Z2262,Z3596⟩,⟨(R u80 Z823 80),Z1549,(R u80 Z2476 80),Z3866⟩,⟨Z1076,(R u103 Z1893 103),Z2904,Z3964⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
