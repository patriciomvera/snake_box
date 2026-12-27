import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2571397 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 127007486173319) (lf 1675407238955417684) (lf 141838208024582)) (node (lf 118209782145159) (lf 8855446076609906966728) (lf 3522881) (lf 118209782145159)) (node (lf 11745452171) (lf 9150593986187708924056) (lf 138548666662936) (lf 11745452171)) (node (lf 66524816023607) (lf 8781695141208057757862) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 614411) (lf 181424519471114) (lf 136905574121656) (lf 614411)) (node (lf 12550627475) (lf 7852433491) (lf 3539287) (lf 12550627475)) (node (lf 35737416622121) (lf 1810525) (lf 1982578) (lf 35737416622121)) (node (lf 102816351084699) (lf 15906463915) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 792721505079361672) (lf 14832738445) (lf 139104597409980) (lf 792721505079361672)) (node (lf 53330676293661) (lf 122610110881943) (lf 3342701) (lf 53330676293661)) (node (lf 12282388627) (lf 123709890928797) (lf 136351925076026) (lf 12282388627)) (node (lf 139100906021021) (lf 138554573168844) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 86321931657363) (lf 62128917192721) (lf 3359023) (lf 86321931657363)) (node (lf 1008894837687255184) (lf 66526963769369) (lf 1179664) (lf 1008894837687255184)) (node (lf 1548437) (lf 1013431976714764496) (lf 136353804124246) (lf 1548437)) (node (lf 106115490054304) (lf 1085498367650955440) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 188423) (lf 1035945575462789254) (lf 16980549875) (lf 188423)) (node (lf 88520954929301) (lf 47834460741651) (lf 3293509) (lf 88520954929301)) (node (lf 7315234859) (lf 14832787659) (lf 126454307012636) (lf 7315234859)) (node (lf 12953526455) (lf 66528037642281) (lf 12953526455) (lf 12953526455))) (node (node (lf 13624369291) (lf 13893197963) (lf 1024115) (lf 13624369291)) (node (lf 121506840682645) (lf 16443416787) (lf 3473761) (lf 121506840682645)) (node (lf 62126769446953) (lf 53332555702301) (lf 105565330604086) (lf 62126769446953)) (node (lf 846779546229620890) (lf 15235375275) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 3422724115) (lf 1071978771065200842) (lf 1949918) (lf 3422724115)) (node (lf 53330676293649) (lf 999917328870719638) (lf 3506545) (lf 53330676293649)) (node (lf 16308920467) (lf 139103053717661) (lf 126456722931776) (lf 16308920467)) (node (lf 16980091037) (lf 1958095) (lf 16980091037) (lf 16980091037))) (node (node (lf 1237015) (lf 123709085573321) (lf 3309875) (lf 1237015)) (node (lf 1368103) (lf 123709622509769) (lf 138548129792016) (lf 1368103)) (node (lf 1396146674501828646) (lf 1013430876934635680) (lf 133055940280416) (lf 1396146674501828646)) (node (lf 178126521466952) (lf 64329148424243) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 11208417415) (lf 15638012103) (lf 16712114389) (lf 11208417415)) (node (lf 7969822186296669536392) (lf 16309199059) (lf 3359055) (lf 7969822186296669536392)) (node (lf 1360113478899417126) (lf 14967005339) (lf 1490998) (lf 1360113478899417126)) (node (lf 136901614297241) (lf 136905372803273) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 112710479126669) (lf 7315628109) (lf 2072701) (lf 112710479126669)) (node (lf 8117414155484147122316) (lf 16443482325) (lf 3228003) (lf 8117414155484147122316)) (node (lf 132503030849681) (lf 16980386013) (lf 136351656640566) (lf 132503030849681)) (node (lf 68723839311931) (lf 129757540335786) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10403094675) (lf 53331750412365) (lf 3482023) (lf 10403094675)) (node (lf 106113677893777) (lf 66526963769431) (lf 3252619) (lf 106113677893777)) (node (lf 133603213598867) (lf 15101321423) (lf 126457662455886) (lf 133603213598867)) (node (lf 1441187618913452064) (lf 1657386792527921232) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 47832446984211) (lf 132505178595473) (lf 3473719) (lf 47832446984211)) (node (lf 127005338427527) (lf 136904298930389) (lf 105563317338136) (lf 127005338427527)) (node (lf 101167352135846) (lf 16242229475) (lf 133056342933606) (lf 101167352135846)) (node (lf 14228750536) (lf 134156727894226) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 110510650499207) (lf 15638143177) (lf 1693419987324829752) (lf 110510650499207)) (node (lf 10537361555) (lf 16309182611) (lf 3342675) (lf 10537361555)) (node (lf 130853629149350) (lf 122060556353690) (lf 1753174) (lf 130853629149350)) (node (lf 136902151184537) (lf 136355549880520) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 5301985291) (lf 13758980237) (lf 8389369917) (lf 5301985291)) (node (lf 35736342732825) (lf 1540279456911474710) (lf 3457383) (lf 35736342732825)) (node (lf 131953275027600) (lf 16980353229) (lf 123157785346106) (lf 131953275027600)) (node (lf 106115557187741) (lf 16980517101) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 12013756563) (lf 53331750412305) (lf 3178789) (lf 12013756563)) (node (lf 123705863905425) (lf 53332287332377) (lf 3506553) (lf 123705863905425)) (node (lf 2007219) (lf 1585320401323098192) (lf 138552290541646) (lf 2007219)) (node (lf 106115557105825) (lf 132507057856689) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 100615582834823) (lf 132506252353737) (lf 3375425) (lf 100615582834823)) (node (lf 1400875) (lf 123709622395033) (lf 126454038577176) (lf 1400875)) (node (lf 100617260679318) (lf 1612345298024710182) (lf 136355683172466) (lf 100617260679318)) (node (lf 127007486189767) (lf 133605831098546) (lf 127007486189767) (lf 127007486189767))))) (node (node (node (node (lf 1138823) (lf 127008023044231) (lf 139104933028083) (lf 1138823)) (node (lf 819738705199775878) (lf 8265082710607389065360) (lf 3547567) (lf 819738705199775878)) (node (lf 12550758539) (lf 14967087315) (lf 1277980) (lf 12550758539)) (node (lf 66524279136297) (lf 1071983720075411622) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 10403029131) (lf 13893214411) (lf 136905573990584) (lf 10403029131)) (node (lf 12550627467) (lf 7852433429) (lf 3318163) (lf 12550627467)) (node (lf 62125695688745) (lf 68725987057749) (lf 2031736) (lf 62125695688745)) (node (lf 103366643826858) (lf 16040878283) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 936836693155217544) (lf 15906480269) (lf 139104597278908) (lf 936836693155217544)) (node (lf 35736342700049) (lf 999917878962176198) (lf 3375473) (lf 35736342700049)) (node (lf 16308953267) (lf 139103322218701) (lf 138550948364346) (lf 16308953267)) (node (lf 12953559197) (lf 1974511) (lf 12953559197) (lf 12953559197))) (node (node (lf 117108257235091) (lf 123709085573325) (lf 3440943) (lf 117108257235091)) (node (lf 1008911880453062808) (lf 123709622509781) (lf 102264245534736) (lf 1008911880453062808)) (node (lf 2007229) (lf 1013431976714764448) (lf 138552827412566) (lf 2007229)) (node (lf 106115489988768) (lf 1990771) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 10134560903) (lf 1035945575865442438) (lf 16443662549) (lf 10134560903)) (node (lf 119307817394327) (lf 1522279351851835410) (lf 3342661) (lf 119307817394327)) (node (lf 7315267629) (lf 14832787611) (lf 131951865233436) (lf 7315267629)) (node (lf 12416639129) (lf 136905372803303) (lf 12416639129) (lf 12416639129))) (node (node (lf 13624500363) (lf 1663115) (lf 1024059) (lf 13624500363)) (node (lf 121506572181645) (lf 14295916693) (lf 3490145) (lf 121506572181645)) (node (lf 62126769446929) (lf 68725987057693) (lf 113261912113206) (lf 62126769446929)) (node (lf 102816283967642) (lf 130857723248842) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 3422740499) (lf 1071978771065200838) (lf 3293443) (lf 3422740499)) (node (lf 88521223381137) (lf 1777753) (lf 3539313) (lf 88521223381137)) (node (lf 102816619585683) (lf 139103053652125) (lf 131954281152576) (lf 102816619585683)) (node (lf 1581121) (lf 1958063) (lf 1581121) (lf 1581121))) (node (node (lf 30238247673875) (lf 132505178595529) (lf 3326259) (lf 30238247673875)) (node (lf 56628540203047) (lf 123709622509721) (lf 1245208) (lf 56628540203047)) (node (lf 1396146674501828630) (lf 1859683) (lf 136354475212896) (lf 1396146674501828630)) (node (lf 1679561) (lf 7718330419) (lf 1679561) (lf 1679561)))) (node (node (node (lf 13355901063) (lf 14564335817) (lf 1693419988130267224) (lf 13355901063)) (node (lf 7969822190145161576584) (lf 16309215443) (lf 3440975) (lf 7969822190145161576584)) (node (lf 97318524510375) (lf 14966939803) (lf 1523770) (lf 97318524510375)) (node (lf 12953526425) (lf 136355549880550) (lf 12953526425) (lf 12953526425))) (node (node (lf 112159850864778) (lf 14027432139) (lf 8389566573) (lf 112159850864778)) (node (lf 8117414157133615890572) (lf 14832803989) (lf 3309923) (lf 8117414157133615890572)) (node (lf 132504104607889) (lf 15101304989) (lf 105565599039546) (lf 132504104607889)) (node (lf 35738221912093) (lf 130857051963562) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 10403111059) (lf 62127843434573) (lf 3514795) (lf 10403111059)) (node (lf 123705863938193) (lf 53332287348761) (lf 3375481) (lf 123705863938193)) (node (lf 1515699) (lf 1827031) (lf 131955220676686) (lf 1515699)) (node (lf 1441187618913386528) (lf 1657386792527921200) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 47832446984199) (lf 132506252353741) (lf 3506487) (lf 47832446984199)) (node (lf 100067236438150) (lf 123709622493337) (lf 113259898847256) (lf 100067236438150)) (node (lf 101167352135830) (lf 1612345848116297798) (lf 138553901154406) (lf 101167352135830)) (node (lf 1630279) (lf 134156727894194) (lf 1630279) (lf 1630279)))) (node (node (node (lf 110511187370119) (lf 15638012041) (lf 136905641238745) (lf 110511187370119)) (node (lf 102814874558603) (lf 1089988771796639890) (lf 3359063) (lf 102814874558603)) (node (lf 1450033) (lf 122060556288154) (lf 1835104) (lf 1450033)) (node (lf 1531963) (lf 16040960203) (lf 1531963) (lf 1531963))) (node (node (lf 97316510998665) (lf 14832771277) (lf 139104664527069) (lf 97316510998665)) (node (lf 53328528777241) (lf 1540279456911376406) (lf 3506535) (lf 53328528777241)) (node (lf 1466419) (lf 14832738461) (lf 126456320278586) (lf 1466419)) (node (lf 139101174472891) (lf 16175177933) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 14161240211) (lf 62127843434513) (lf 3309861) (lf 14161240211)) (node (lf 123708011454617) (lf 66526426865689) (lf 3187075) (lf 123708011454617)) (node (lf 1548473) (lf 1585320401323098144) (lf 123159664394326) (lf 1548473)) (node (lf 106115288670369) (lf 1085498367919587536) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 118207768879239) (lf 123709085524113) (lf 3440961) (lf 118207768879239)) (node (lf 1342104577746755594) (lf 136903761928345) (lf 131951596797976) (lf 1342104577746755594)) (node (lf 1515577) (lf 131407143526567) (lf 138554706460786) (lf 1515577)) (node (lf 118210990497927) (lf 2007157) (lf 118210990497927) (lf 118210990497927))))) (node (node (node (node (lf 1204359) (lf 963883583378350214) (lf 16712114419) (lf 1204359)) (node (lf 963853893275631750) (lf 8855378520966094717072) (lf 3178821) (lf 963853893275631750)) (node (lf 102266259726474) (lf 14967087307) (lf 113260167282716) (lf 102266259726474)) (node (lf 66524279136281) (lf 1908841) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13624254603) (lf 1679563) (lf 136904768684216) (lf 13624254603)) (node (lf 837755303000948874) (lf 14564368595) (lf 3375457) (lf 837755303000948874)) (node (lf 35737416622097) (lf 53332555767837) (lf 2064508) (lf 35737416622097)) (node (lf 103366643826842) (lf 16040878251) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 936845489248239752) (lf 1504246261309063238) (lf 139104060407996) (lf 936845489248239752)) (node (lf 53328528744465) (lf 999917878962176150) (lf 3441009) (lf 53328528744465)) (node (lf 12550824083) (lf 123709890863261) (lf 113262583201856) (lf 12550824083)) (node (lf 16980123837) (lf 16175194319) (lf 16980123837) (lf 16980123837))) (node (node (lf 10537345173) (lf 132505178595533) (lf 3506479) (lf 10537345173)) (node (lf 1008911880453062800) (lf 136903762043093) (lf 113259361976336) (lf 1008911880453062800)) (node (lf 1098981675520901268) (lf 1013431976714698912) (lf 126458870415456) (lf 1098981675520901268)) (node (lf 106115221553312) (lf 7852679251) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 11208302727) (lf 14027399367) (lf 139104933028053) (lf 11208302727)) (node (lf 6789122479188201341064) (lf 14430150867) (lf 3162443) (lf 6789122479188201341064)) (node (lf 1433647) (lf 14832722075) (lf 138548935098396) (lf 1433647)) (node (lf 16711622839) (lf 132506789404873) (lf 16711622839) (lf 16711622839))) (node (node (lf 909820593553113227) (lf 6241755211) (lf 942139) (lf 909820593553113227)) (node (lf 6936696433977169445004) (lf 14832836821) (lf 3514795) (lf 6936696433977169445004)) (node (lf 106114751783057) (lf 15101305045) (lf 123157516910646) (lf 106114751783057)) (node (lf 1548349) (lf 130857723248810) (lf 1548349) (lf 1548349))) (node (node (lf 5570224147) (lf 1071978770998051014) (lf 3326211) (lf 5570224147)) (node (lf 106113677893785) (lf 53332287348821) (lf 3309941) (lf 106113677893785)) (node (lf 133603213631667) (lf 1843423) (lf 136352327729216) (lf 133603213631667)) (node (lf 35737953509409) (lf 16040911055) (lf 35737953509409) (lf 35737953509409))) (node (node (lf 30238247673863) (lf 132506252353743) (lf 3359031) (lf 30238247673863)) (node (lf 100617059360903) (lf 136903762043081) (lf 100065759117336) (lf 100617059360903)) (node (lf 1396146674501730326) (lf 23757471843) (lf 138553498501216) (lf 1396146674501730326)) (node (lf 1745097) (lf 134706483716307) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13356032135) (lf 15638077641) (lf 1693419988130267192) (lf 13356032135)) (node (lf 7969822190145161560200) (lf 14430134419) (lf 3490127) (lf 7969822190145161560200)) (node (lf 130853696299178) (lf 14161633435) (lf 1572928) (lf 130853696299178)) (node (lf 16711688377) (lf 131957033582792) (lf 16711688377) (lf 16711688377))) (node (node (lf 112160656171146) (lf 14832738507) (lf 8389566557) (lf 112160656171146)) (node (lf 1318945) (lf 1761367) (lf 3342691) (lf 1318945)) (node (lf 105564995960976) (lf 16980353237) (lf 113262180548666) (lf 105564995960976)) (node (lf 68723839311901) (lf 1941613) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 12013723795) (lf 53331750412361) (lf 3547567) (lf 12013723795)) (node (lf 123708011454621) (lf 66526426882073) (lf 3424633) (lf 123708011454621)) (node (lf 1548467) (lf 1827023) (lf 133054732320846) (lf 1548467)) (node (lf 1441187618644951072) (lf 1657386792527724592) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 100615582834835) (lf 123709085556881) (lf 3522871) (lf 100615582834835)) (node (lf 126455515504774) (lf 136903762026649) (lf 117657945423896) (lf 126455515504774)) (node (lf 828762948696850582) (lf 1612345848116297766) (lf 133057014022256) (lf 828762948696850582)) (node (lf 47834058006599) (lf 134156727763122) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 110511187435657) (lf 8560262142083443769480) (lf 136904835801273) (lf 110511187435657)) (node (lf 10537361547) (lf 1744981) (lf 3424599) (lf 10537361547)) (node (lf 35737416622125) (lf 120960373571738) (lf 1884262) (lf 35737416622125)) (node (lf 103916399648923) (lf 16040960171) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 114910844559501) (lf 15906513101) (lf 139104127525053) (lf 114910844559501)) (node (lf 35736342732817) (lf 1540278906820018198) (lf 3539303) (lf 35736342732817)) (node (lf 1378164162030886930) (lf 16980353181) (lf 131953878499386) (lf 1378164162030886930)) (node (lf 12685107357) (lf 16980484301) (lf 12685107357) (lf 12685107357))) (node (node (lf 14161436819) (lf 62128917192781) (lf 3326245) (lf 14161436819)) (node (lf 123708011454609) (lf 66526963769417) (lf 3244411) (lf 123708011454609)) (node (lf 1515669) (lf 1585320401323032608) (lf 131955757547606) (lf 1515669)) (node (lf 869298094524989600) (lf 1085498367919587504) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 118209782161559) (lf 132505178546321) (lf 3473729) (lf 118209782161559)) (node (lf 102816082649227) (lf 8265118743802991411352) (lf 133051108442136) (lf 102816082649227)) (node (lf 35737953558569) (lf 1071984270166999238) (lf 138555109113976) (lf 35737953558569)) (node (lf 127007083520135) (lf 68727597867123) (lf 127007083520135) (lf 127007083520135))))) (node (node (node (node (lf 9799024774) (lf 1035941177416278150) (lf 139104664576213) (lf 9799024774)) (node (lf 84628054252200188107210772) (lf 1728595) (lf 3227973) (lf 84628054252200188107210772)) (node (lf 4094009387) (lf 14967087259) (lf 123155772080156) (lf 4094009387)) (node (lf 66524816023577) (lf 66528037642343) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 11476885643) (lf 1695947) (lf 1121530463204868280) (lf 11476885643)) (node (lf 121506840682651) (lf 14832804051) (lf 3440993) (lf 121506840682651)) (node (lf 62126769446959) (lf 68725987057741) (lf 113261375242286) (lf 62126769446959)) (node (lf 103366643761306) (lf 16040681643) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 936845490254913676) (lf 8781650092566125297862) (lf 1958111) (lf 936845490254913676)) (node (lf 53330676293657) (lf 999917878962077846) (lf 3457393) (lf 53330676293657)) (node (lf 16308986035) (lf 139103322218653) (lf 123158187999296) (lf 16308986035)) (node (lf 139101174472861) (lf 1958119) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 954848893111279762) (lf 114912858316945) (lf 3522863) (lf 954848893111279762)) (node (lf 19596148776) (lf 119311441764505) (lf 131951059927056) (lf 19596148776)) (node (lf 1499191) (lf 1013431976446263456) (lf 131956428636256) (lf 1499191)) (node (lf 696397) (lf 7852679219) (lf 696397) (lf 696397)))) (node (node (node (lf 13355786375) (lf 14564270279) (lf 16980582645) (lf 13355786375)) (node (lf 7969714099905612644488) (lf 118211795902611) (lf 3342667) (lf 7969714099905612644488)) (node (lf 3288719399) (lf 14967005387) (lf 1425454) (lf 3288719399)) (node (lf 106115288719513) (lf 136904835915977) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 86321394720907) (lf 7315497035) (lf 207816020082746) (lf 86321394720907)) (node (lf 8117414157133615939732) (lf 16443449557) (lf 3539297) (lf 8117414157133615939732)) (node (lf 132504104607919) (lf 15101305037) (lf 126456051843126) (lf 132504104607919)) (node (lf 35738222026781) (lf 130857723052202) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10134659219) (lf 1712209) (lf 3350935) (lf 10134659219)) (node (lf 123705863938201) (lf 53332287348809) (lf 3342709) (lf 123705863938201)) (node (lf 133602945163411) (lf 15101321431) (lf 123159127523406) (lf 133602945163411)) (node (lf 1441187618913452080) (lf 16040911023) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 47832447000599) (lf 123709085573265) (lf 3424567) (lf 47832447000599)) (node (lf 127005875364007) (lf 119311441666201) (lf 102264782405656) (lf 127005875364007)) (node (lf 1396146124410372118) (lf 16309346531) (lf 131956831289446) (lf 1396146124410372118)) (node (lf 1745101) (lf 134706483716275) (lf 1745101) (lf 1745101)))) (node (node (node (lf 84122371432583) (lf 14027399305) (lf 1693419988130136120) (lf 84122371432583)) (node (lf 102814874558611) (lf 133605092909203) (lf 3293523) (lf 102814874558611)) (node (lf 130853696299174) (lf 122060556353738) (lf 1687630) (lf 130853696299174)) (node (lf 16711622809) (lf 136355080093896) (lf 16711622809) (lf 16711622809))) (node (node (lf 5301985297) (lf 15906480331) (lf 8389566525) (lf 5301985297)) (node (lf 18143888220177) (lf 1540279456911474758) (lf 3359079) (lf 18143888220177)) (node (lf 131954281685166) (lf 14832803997) (lf 117660227125306) (lf 131954281685166)) (node (lf 12953559227) (lf 1639378441399271468) (lf 12953559227) (lf 12953559227))) (node (node (lf 14161207443) (lf 62128917192783) (lf 3522841) (lf 14161207443)) (node (lf 106113677861009) (lf 66526963769429) (lf 3449251) (lf 106113677861009)) (node (lf 1466517) (lf 1843297) (lf 136353267253326) (lf 1466517)) (node (lf 106115557171377) (lf 1657386792259289136) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 118207768879251) (lf 132505178579089) (lf 3350935) (lf 118207768879251)) (node (lf 126456052375686) (lf 136904298930377) (lf 123155503644696) (lf 126456052375686)) (node (lf 101167352037526) (lf 1612345848116068390) (lf 138554572243056) (lf 101167352037526)) (node (lf 56630687948871) (lf 1099011914909499570) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 352267) (lf 1663051) (lf 136905574121688) (lf 352267)) (node (lf 12550643867) (lf 6241820755) (lf 3490135) (lf 12550643867)) (node (lf 62125695688749) (lf 122059885199514) (lf 1966192) (lf 62125695688749)) (node (lf 103916399583387) (lf 15906660523) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 114910844690577) (lf 15906611405) (lf 139104597410012) (lf 114910844690577)) (node (lf 53328528777233) (lf 122610110882003) (lf 3244397) (lf 53328528777233)) (node (lf 12550856883) (lf 139103322218709) (lf 133053390143546) (lf 12550856883)) (node (lf 16980091067) (lf 139104396091597) (lf 16980091067) (lf 16980091067))) (node (node (lf 7748434236364146507923) (lf 62128917192777) (lf 3162411) (lf 7748434236364146507923)) (node (lf 864779649611399312) (lf 53332287234073) (lf 3383707) (lf 864779649611399312)) (node (lf 2007225) (lf 1585320401054597152) (lf 133055269191766) (lf 2007225)) (node (lf 106115490054320) (lf 1085498367919390896) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 118209782145171) (lf 132506252353681) (lf 3506497) (lf 118209782145171)) (node (lf 12550791339) (lf 9150562459341049888920) (lf 136349643374616) (lf 12550791339)) (node (lf 35737953558553) (lf 1071984270166999206) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211393151111) (lf 68727597867093) (lf 118211393151111) (lf 118211393151111))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9122bfc2930585 0x84c0f8458184ae 0x93410682488b07 0x12de26f84b68b0b) (w 0x11e2231c4d708c5 0x99c124458789be 0x120622a848084cf 0x11ec2c4c4d709a9)) (q (w 0x135426b84c48b17 0x163e1b7837c8b1b 0x11822c8c2ef03e1 0x135c253459389be) (w 0xd7c26ac4d50b2b 0x104a2ccc4170b2f 0x137c269459b870e 0x167e25b84d28b3b))) (q (q (w 0x16861c3859b06e6 0x168e28f826109c1 0x39c24484a308b5 0x114425c445b83d2) (w 0x11862c384608973 0xc5a2c3c59d08d9 0x7fc126459d844e 0x1696119858283ff)) (q (w 0x5ca2d3c4df0985 0x134425f45a9829e 0x121e0f483b7090e 0x44225fc0ff0231) (w 0x3b40bb45ab81d6 0x164c26145ad80f2 0x16c609381d48b5f 0x144a285c1af0a15)))) (q (q (q (w 0xb1a2d9c50f01fe 0x6040b445b580f6 0x48c1c483d28b6f 0x83410982c68247) (w 0x16e61dc83da8713 0xd8c1b282a50b49 0x16ee1a6831b0632 0xeaa2dec40307e9)) (q (w 0xe4420f45bf8772 0x14540e385248b83 0x171625684aa8b87 0x17261ae85c788fe) (w 0x12522e5c27906cd 0x9a40f84495895a 0xd8c1b38343067e 0xd0c13183648b9b))) (q (q (w 0x173417c82f303e2 0xcfc0f845cd86a2 0xb9c2c843438686 0x98e13181f08b23) (w 0x105a236c4df08d9 0x11b423c45cf8b16 0x114c23945d182da 0x135e26b849c88a7)) (q (w 0x119a24dc4df0935 0xce40f8445588aa 0x174e24d84a488cf 0x1172242c48503d1) (w 0x108a227c0e7089e 0xd3c224445d8806 0x175e05181a68bab 0x6922ecc4050845))))) (q (q (q (q (w 0x9c0d145db8376 0x171c0e945dd834a 0x178614a82c48bbf 0x77a2f1c0ff075d) (w 0xd4422445e5825e 0x17a607781168bcf 0x107a26fc4df0921 0xefc1ef45eb8806)) (q (w 0x118e231846e8bdb 0x11be077815502e1 0x10ac290814d0a25 0x14322f7c5250852) (w 0x14220d8c1b1035e 0xe5a286c53b035e 0x17c61ef83dd042a 0x17ce03a814b02e5))) (q (q (w 0x17d6109821907c1 0x6922fbc451098d 0x148a2fcc15302b6 0x8221fec52507fa) (w 0x161c20c45fb841a 0x17ec124458782da 0x60427f45fb849a 0x9ac0f845fd82fe)) (q (w 0x18060c284168bff 0x9321bcc0eb06f1 0xee41d64603844e 0x12462d384908c0b) (w 0x452228c45108f9 0x114426345a781fe 0xfec0d6844288a3 0x181e1dc843e898f)))) (q (q (q (w 0x119a304c1810a29 0x182e18b8467866a 0x18360508295063d 0x183e19083fb0885) (w 0x18462228163087d 0x184e0d683b50889 0x110a246c4db0919 0x6142a646158376)) (q (w 0x1866149831e8c2f 0x7c230dc32f03e1 0xe5c1ed461d855a 0xb8c17481f0872f) (w 0x188623181108c3f 0x186a17bc2f703e1 0x40408c461b865a 0x1896115831e8c47))) (q (q (w 0x5e2131c26904c5 0x56c0f1462781ea 0x9e40f8462983ca 0x18ae0a6817884f3) (w 0xd8a316c14d0355 0x10fa317c3650426 0x83c1024631855e 0x177e2ef835a8c67)) (q (w 0x132231ac26106bd 0xa4c1624637895a 0xce4112831a8c73 0x16d62c885b48c77) (w 0x91a31ec2b107e1 0xd6a123c3c9044e 0xcc4221463f85a6 0xb2410782c48c83)))))) (q (q (q (q (q (w 0xc7c11a83188c87 0x19160a683f8846b 0xd92323c14102e5 0x108a324c0dd04ea) (w 0x6d40e8464b82b6 0x173e2e781d08c9b 0xd841b180d30509 0xd7a327c1ef03da)) (q (w 0x7c2328c2bb0ba6 0xbda329c2f905e6 0x9cc13c42f185e2 0x5640b181a284f3) (w 0xb842cb841885ef 0xef41d54597870e 0x18de31b84aa8cab 0xfc232bc22b0765))) (q (q (w 0x114c24f46598816 0x196e0a9842288a7 0x127624e859506b5 0x18b22cac25707a1) (w 0x9541af465d8206 0x1986170835a8cbf 0xfd2245c48b03d1 0xf2422446638286)) (q (w 0x127e256849e8ccb 0x1932333c0d906cd 0x11d2334c4af0902 0x4c16244758906) (w 0x18dc1ac466b8586 0xf24124466d87a2 0x19ac10382c28cdf 0x19ce12b83d48ce3)))) (q (q (q (w 0x5c40b9801101e9 0xfc40ac83f88ceb 0x112233cc36f0cef 0x135c15c467b8786) (w 0xf1c22444a7894e 0x192e325844289af 0xdf41bf80150409 0x19f61cc837c840b)) (q (w 0x92233fc38b083d 0x100c21f46818452 0x89419783168d07 0x1a162338682865f) (w 0xd62331c4050cc5 0x7a2343c2bb0ba6 0x89418b41e98912 0x121e08584868913))) (q (q (w 0xf7a344c4d50825 0x554220468b84ee 0xe5e1e183968d1b 0xd6a347c335087d) (w 0x162c0e846698cd2 0xcfc21f46918832 0xab41b3433f880e 0xcb42ce469386ca)) (q (w 0x1364219859a8d2b 0x19b41ac84ab095a 0x12ae1a1843e8867 0x7c2256c23b062d) (w 0x154003466d844a 0x1a660c385ce8d2f 0x1a6e0b9801102e1 0x167230cc3530c31))))) (q (q (q (q (w 0x75c237459d86aa 0x11be1a0864e83af 0x2225c44b0001 0x11640734001889a) (w 0x10be26e842e81cf 0x117a226c48308ad 0x1344258445789b6 0x117e251849688b3)) (q (w 0x7a2225c4a30895 0x11dc23541e98946 0x623b800088d7 0xeaa23bc3cb0c45) (w 0x6bc0e84483844a 0x1402b8626892f 0x12c624081d28947 0x18f2268c45107a9))) (q (q (w 0xaa41fc44db854e 0x34c1b244dd87e6 0x18f61a282750c47 0x7542c5c58b0831) (w 0xf6c08d83850c9f 0x6ec222469d87be 0xf4424882448d3f 0x1a861da83aa8923)) (q (w 0x105a351c3b507a1 0x120426981d1098e 0x1a263c4a10936 0xb1433586a580a6) (w 0xa618b83190052 0x110a353c34d06c5 0x103421f46a982b6 0x75422883d6881b)))) (q (q (q (w 0x128e02e84a28d57 0x18c2356c0c10bbd 0x31c0e84631855a 0x1ac61c6837c8d5f) (w 0xf6a359c1590349 0xf7235ac211041a 0x12ca35bc3df042a 0xf1c2c7445f88be)) (q (w 0x1ae61b783aa8b1f 0x100420946bb878e 0x8400480008827 0xa2c24c86bd848a) (w 0x13615b82bb009a 0x1a24cc3b90c21 0x78235fc29903fa 0xeec24146c1838a))) (q (q (w 0x1b0e1a984488907 0x1b1612280210441 0x121a2dcc3c30b71 0xe1c1e883d70462) (w 0xd4c14980288463 0x121e2e3835a8053 0x27430c46c783a2 0x189605186248d93)) (q (w 0x28c365c22b0635 0x1b3e0df84428d9b 0x1af636286bd091d 0xae2368c1bf0881) (w 0x8441bf46d387ca 0x129c1ad46d58706 0x1b5e1dc8444894f 0xfca356c1af0d59))))))) (q (q (q (q (q (q (w 0x5540d346d982c6 0x1ad416146db8356 0x84c10c85b88dbb 0x1b861a9867a8dbf) (w 0xf0c1dc86df0db9 0x10240a383f28dbb 0x1b9604d81a68dc7 0xada373c27906c9)) (q (w 0x6dc0f046e983ee 0x1bb61de86108dd7 0x7c2377c14d02e1 0x181a19bc33b066e) (w 0x123424246f1881e 0xf7a116c22d0d8a 0x5407944858266 0x5da246c37f06fa))) (q (q (w 0x108a362c17902a6 0x10f40d346f38596 0xbb417281f08deb 0x1bde013810485cb) (w 0x1be61be820f0409 0x1bee17d82f503e1 0x160e156823b0b05 0xc6237ec35309ad)) (q (w 0x71c22246ff8132 0x103c0c684208e03 0x195611286548e07 0x107a367c40f0d9d) (w 0x119c1c7842502be 0x67c1d847058d9e 0x89431d83bd088a 0x1c1e207841e8c77)))) (q (q (q (w 0x18ee32a84470c75 0x1124384c3c706e1 0x4247470b8c76 0x1c360a58178891f) (w 0x692387c18d0845 0xe142dc4711827e 0x1c5613c85b88e27 0x1c3a38bc0b50085)) (q (w 0x171c1af470f880a 0x8fc11b83168e33 0x1c7619c86828e37 0xa4c1a9871b05c9) (w 0x8ee11d81f08e37 0xfd238fc14d0349 0x1c72390c405028e 0x108a38dc2e50e36))) (q (q (w 0x123c110471d832e 0x8400481e70512 0x126c2c0804d056e 0xd6434384a509be) (w 0x56c220400984ae 0x886113866e8043 0x3d2247c3bb03e1 0x127415b438b8716)) (q (w 0xac4154859c893b 0x119c20681f08553 0xd7431b83d48563 0x160637681f0881b) (w 0x17a337c3c90d01 0x13541ad405f80c6 0x13560dd81a280c7 0x7821f4c3e902d5))))) (q (q (q (q (w 0x1a1e0dd86818326 0xb12391c0a30cb9 0x99a392c29700fe 0x9942ff42678446) (w 0x1b7c31881f08bff 0x5440d547278772 0xfdc0ce831882a3 0x67620382910886)) (q (w 0xd7a1fbc1e90999 0x1cae1e887298c6e 0x1bfa396c2d106bd 0x86433e46ff8532) (w 0x1a241af467d86fa 0x180e1aa86028d13 0xf5a397c3550891 0x18d613086350c6e))) (q (q (w 0x108a2c0c3430b01 0x10242214731881e 0x1cd620484408e67 0x1a11cc2390065) (w 0xeba39bc01100ae 0xa6418f47398202 0xcac334473b844e 0x6d419585de8cd3)) (q (w 0x14c60c385308e7b 0x1cfe17081870d8d 0x1d061a2834103e1 0x69a2f6c2770bd9) (w 0xe7c08a4743813e 0xabc15283f08e8b 0x1d2607f81a68e8f 0x110a3a5c36f0e8d)))) (q (q (q (w 0xc841ad474d82aa 0x1d460a381a28e9f 0x1a021fbc3f70825 0x70c0f044138386) (w 0x49c1c3864e8387 0x10642cf83768c9f 0x166e2c4859a8b3f 0x882219c3870865)) (q (w 0xf0435c422186aa 0x1d5610c81f08ea7 0x1d5e0a3840507e5 0x1d660d380590345) (w 0x133409e842b0801 0x8bc1e844cd88d2 0x12ec24a8253048a 0x140a117c4b70986))) (q (q (w 0x8cc14140bf817e 0x94e2e881d48467 0xc7c18d82a70475 0xb1410782068477) (w 0xa4c1fc42078592 0xf461498676854f 0xe0a129c17f04a5 0x4141d940f381e6)) (q (w 0x924106823a8ba3 0x89c1d9423b849a 0x93607a86c48493 0x442073c45701cd) (w 0x844163445788c2 0x11b40b444618432 0x8fc1d8475b88f2 0x159211fc2250636)))))) (q (q (q (q (q (w 0x17d4247475d81d6 0xf6e1c883da891f 0x17d60a987550841 0x1082346c3bd0d19) (w 0x1a342fa475582a6 0x196c3a3840307e6 0xeca346c40307e6 0x138211bc3ad046e)) (q (w 0x1caa3afc517006e 0x1d74296472b84ae 0x1d8610c83948ebb 0x3ca3aac3f30eaa) (w 0x18ce08280030c66 0x1d8e25485f707a5 0x1d9629c842b0ad9 0x1d8c3b3c32b06b5))) (q (q (w 0x147c39585590a0a 0x23405a83850eca 0xe0c08d8013001e 0x40400380f1022e) (w 0x51c0ab80b10c66 0x7ac20e82fd02aa 0xecc37c83b50486 0xd341aa86bb0ea6)) (q (w 0xafc18783110606 0x17434684d7078e 0x1d1c16583f307e2 0x120c2fa400f8eaa) (w 0xfcc3a3800f0786 0x462007c3f30cb6 0x57c1f942bf81da 0x18e0318416883b)))) (q (q (q (w 0x68a2acc36f0705 0x12dc1ba45f582b6 0x18ce00d808e86eb 0x154a2fac1530be9) (w 0xf72130c25904c2 0xa5c103465b8772 0x1cae20184408df3 0x12fa3a3c0f10231)) (q (w 0x3fc1d944bf8796 0x1d8e00884be8eab 0x1da6162866b0105 0x7c23b5c0f1022d) (w 0x111213ac27504f6 0x1d84211476d88ce 0x6923b7c4210ec3 0x5640b182f7004e))) (q (q (w 0x1dce12b835c8ee3 0x23a3bac38707a5 0x7043a14777803a 0x1de60dd81de8e87) (w 0x17dc0e9861307a9 0xd7c25784a90902 0x51c26e81f08c27 0x10ac29085130906)) (q (w 0x1264292477b8852 0x103c368477b8ef6 0x1df61c884668da3 0xd823bfc5830b71) (w 0x10b4290427984f2 0x56c23384428f03 0x1e161c8840f0f07 0x108a3c3c3b90881))))) (q (q (q (q (w 0x1c1e20787070f0a 0xe44233841b0c0d 0x1dfc383441b8e0e 0x7c220dc6f10836) (w 0x83c2c746f184fa 0xd5433747078432 0x8f433b8299000e 0x88e1b782230d76)) (q (w 0x7c426d82910b39 0xdbc10081f90446 0x806148865883f3 0x7f4112822383e2) (w 0xac1b78149000e 0x80c14b80068cb3 0x137435f866c8eff 0xdbc015865907f2))) (q (q (w 0xa6411580068cb3 0xdbc0fe86770cdb 0xf1c32c82370446 0x1dfc33b422386de) (w 0x120c1cc465986de 0x7e4102820103e2 0x19620fcc36f078e 0xecc0fc8619004e)) (q (w 0x7e61b783c70446 0x1024100c42b0a49 0x144c246814307e6 0x88c1d981010206) (w 0xdbc1e381f90422 0x1c14c86768447 0xdbc0fc81fd0446 0x3a0fec40503f3)))) (q (q (q (w 0x7f41b783f30286 0xdbc346400f83f2 0xeec1c681f083f3 0xe640f5875283fb) (w 0x1014111c40903fa 0x3cc0a183f309ba 0xc01581010d76 0x3c2c7836f078e)) (q (w 0x13760788006891b 0xfc41f9810500ba 0x41232cc4050eae 0x1740a3800701e2) (w 0x88a02ec3f107e6 0xe8432c805d0816 0x163c1b783c70706 0x692111c48d001e))) (q (q (w 0x88c35c8105062a 0x1740ac867702c6 0xf1c0078383091a 0x10ac2d9422386de) (w 0x10242928223021a 0x3c1b7838300ba 0x111202ec3c7091a 0x133c20042238642)) (q (w 0x105408f844f05b6 0x134c1e981230832 0x5a4238846d0bee 0x4404884eb030a) (w 0xe0c074810d01e6 0x3c433640f38a22 0x54c0ab80f30a1e 0xfc41f9813b0286)))))))) (q (q (q (q (q (q (q (w 0xe6433e821b0812 0x7e41dc85230a3e 0xe0c1c283e30862 0xed41d9800f0b1e) (w 0xf1c1b7805d075a 0x3cc11b83c081e7 0xf1c1b7805d075a 0x7f426d877a81e7)) (q (w 0x3c2c780f3071a 0xf1c1b7805d075a 0x1761008512801f 0xe62079c1b7038a) (w 0xb5427b411f842a 0xb4c2b5412385a2 0x13d20fec12309fe 0x158411bc55b05c2))) (q (q (w 0x84433841fd83fa 0xf2c22442db8586 0xe360808114862b 0x8c1f9c2430065) (w 0x8e05780b3088a 0x2ce0f586530b95 0x123a205c00f0a41 0x12362128421055e)) (q (w 0x123e27080c90a35 0x7c226dc0ff05ed 0xccc2dd44118822 0xd94171826289eb) (w 0x156e30f836689ff 0xd7a04ac0650129 0x65c04a456184ae 0x7bc17e40958df6)))) (q (q (q (w 0x9411c458f83d6 0x8e61a9857e804b 0x178a241c3c30905 0x123c28a457f8796) (w 0x104e0668412891f 0x1a3a091c123046d 0xf9c2664237880e 0x13361aa866487cf)) (q (w 0xe322ddc3c30cb5 0x30439e438d8796 0x67619a819c8bc7 0xcba11dc3550475) (w 0xd54123432f869a 0xcd61a88694848f 0x1cfa1a8c3390c75 0xce4385463b818e))) (q (q (w 0xc00280a48cb3 0x8ee113823a8cb7 0x624336c1c503bd 0x1a3e0fb83768cfb) (w 0xdfe1bf86d50731 0x96c28d80dd09c1 0xac082469584ae 0x1082015c3ad0756)) (q (w 0x89c2c2410582c6 0xc11485fa8b0b 0x1ae602980828bf7 0x9b6138826d01c1) (w 0x109a138c0530349 0xe1c20a4427870a 0x1afe0ec81148d77 0xc6a335c2930cd5))))) (q (q (q (q (w 0x16b400346d5813e 0x1c241d8470b8be6 0x5340d14709875e 0x1bbc00881728e7b) (w 0x4fc0b946ef829a 0x18723a9c0110e7f 0x187616282c9041e 0x1d7a3abc3cb0765)) (q (w 0x3bc0b8477b8792 0x1e1621485208eff 0x1323c4c1f70a2d 0x8e428c404d83ee) (w 0xe141bb81f303ee 0x10a4205478b884a 0xb5403785868f1b 0xf342f34587830a))) (q (q (w 0x179e0df81a4879b 0x14aa3b5c4470ed5 0x10823c7c55101d6 0x5c21ecc44107b2) (w 0xf640ef47918282 0x10821ecc1c5081e 0x9dc0f847938806 0x18161e186048f2b)) (q (w 0xc621ecc19507b1 0xd4c14982350c3a 0x84410c82388f2f 0x83410982388f33) (w 0x1e6e22b81ce8473 0x5da3cec12703a5 0x9c400347538ea6 0x5cc00881630ee2)))) (q (q (q (w 0x1dc60ac815f02e2 0x11a235c46b099d 0x4b40f14047826e 0xd441e586f683c7) (w 0x12121a8c3ab0762 0x7a21d8c3c30772 0x61c35741e98646 0x133e1278220890b)) (q (w 0x3ea357c0ff0e85 0x122a37bc111003e 0x197a191c3270646 0xc9c0f4465f85ba) (w 0x60e0c1844e83d3 0x175a3a1c0ef097d 0x46c08a45d78206 0xd8c1a082748f3f))) (q (q (w 0x654211434186ce 0x54c2f247a1880a 0xed411147a382aa 0x17dc2e283d506ba) (w 0x1262111c47d08fe 0xc8424c47a58662 0x12ae1de84aa8933 0x194a3d3c30307e9)) (q (w 0x10b42af47a9847a 0x1eae0e487328abf 0xc623d6c3bd0df5 0xce437d47af869a) (w 0xd9417982748f63 0x100c22147b386c6 0x1ede0af86408f6b 0x1a8a3dcc2570b2d)))))) (q (q (q (q (q (w 0xfec1b0843f049e 0x1adc3b646a38596 0x1ef60ca81e08f77 0xd941b3834505e1) (w 0x1bec1de86848f7f 0x18842db47c185f6 0x1adc11b87948c43 0x1e561dc83c307be)) (q (w 0xf7a3e1c4070885 0x18421efc3b90786 0xcc41b283630f52 0x1f161a183628f53) (w 0x19d213bc2770de1 0x57c01046f18286 0x1e9a3e3c3b90043 0xac23d3c1430812))) (q (q (w 0x1d400347c98906 0x1c0c20787608f97 0xb2c1c284248ec3 0x1f3e19086068f9b) (w 0x1f460aa815b02e1 0xd8a311c3330c45 0x3643d947d385e2 0xf7624683dc81b3)) (q (w 0x173a246c18103a1 0xfcc05847b3886a 0x1f561aa875e87e7 0x169e2d387d78a1e) (w 0x69c25781ad0961 0x14ac12c80ff06be 0x14a404f811b06aa 0xd7c12c85168963)))) (q (q (q (w 0x6040ea847f0b8a 0x46c25883550a2a 0x148a258c5230fae 0x2d42d384b105a2) (w 0x3f400344b181ca 0x143c08b811501da 0x45e2f983550ebe 0x6f438580fd0dc9)) (q (w 0x3942588117026a 0x12c427040fd89c2 0x144207ec0fd0316 0x19a428141178302) (w 0x14941688117026b 0x32c05a85150a46 0x40c003411781fa 0x4fc0b981ab00f2))) (q (q (w 0x1bbc00344b18be6 0x10a425885210146 0x1a258c5250be6 0x12c408b45a78cba) (w 0x5ec1688134822f 0x45c29185250a2a 0x146c05a80fd0196 0x1f5407f850e81fb)) (q (w 0xa6c18e41178356 0x2c4211802505ea 0x1940a38159028a 0x32c08b82b5037a) (w 0x3f40cb809f01fa 0x45e0fb8378804b 0x147a09ac1270a1d 0xb2c37d80090776))))) (q (q (q (q (w 0xecc1d783ef0846 0x1b6a0d0c3e30342 0xb2c24e42b581fe 0x10143908423050e) (w 0x14741aa851703ee 0x2d4214878d0a42 0x3f607e819701fa 0x3f417ac32b0a05)) (q (w 0x9543284025804a 0x149207ec1f5059e 0x1e40034025804a 0x28c09f817303eb) (w 0x9428d431d8be6 0xece35f81a6804b 0x984272825709cd 0x68c0d083b284c3))) (q (q (w 0x91428785b3043e 0xd7425284df006e 0xd5428b825903ee 0x1e34214851d0a42) (w 0x14940db82f509c2 0x33405a819b0332 0x1e8c0d1419981ae 0x10cc28785b30a3e)) (q (w 0xd5428b8259006e 0x13843c682d10a3a 0x14940db852305ea 0x35c066819b0332) (w 0x1482012c51b004a 0x14942148037828e 0x6662148524819b 0x58c1fa81a18a42)))) (q (q (q (w 0x3341818307034a 0xc1c2fc4025804a 0x68e10c82fc819b 0xab62118421055a) (w 0xbd62fe853109d9 0xece2fe861709e1 0x14021f7c06f09d5 0x103c38e44338852)) (q (w 0x139e1ba84a4893b 0x171420b860f06b5 0x13b623d847f0b12 0x14c60df87710881) (w 0x18a2d9c18b02e5 0x110422283fb0642 0x39419e86ce8bfb 0x111418381a48c1f))) (q (q (w 0x19763d6849c8c2f 0x184e09382570c25 0xb3c166832908b5 0xd7c3b9817d0366) (w 0x12042e285b103a6 0x95c1ea84cb0992 0xed420d851f024e 0x144428b85030da2)) (q (w 0x183c065851b0a2a 0x111c0128355016a 0x1ec424e41b38a1e 0x1acc221445b8d9e) (w 0x127619e81c1013e 0x49c12b82230b61 0x88e28881810a3e 0x183e16886130a3d))))))) (q (q (q (q (q (q (w 0xee42918223087a 0x121a111c50f0a2e 0x60430781d10642 0x6fc2fe448785a2) (w 0x148c28882d10302 0x146c28a80b50446 0x111c01283550366 0x88e09386728367)) (q (w 0xd7a1d7c22b075d 0x17dc2e283d70f9a 0x95c0e9847d08fe 0x1e43a945fd824e) (w 0xc74388460f8322 0x6cc2238025037e 0x1dca012c1b30316 0x16520d9c2230c6e))) (q (q (w 0x145218ec7730c6e 0x171c2d84637824e 0xd4c28c46738ee6 0x1ace0de86b28d7f) (w 0x1eea012c0250d7d 0xc841ae46e5888e 0x1c7620d851e8e17 0xdac08b4753824e)) (q (w 0x12dc0fc868d0a3a 0x74c21684790a42 0x140c28b81af0ea6 0x2d402e85130a22) (w 0xd543eb80cb0a1e 0xd6a3d1c0250a32 0xfec24385c50f9e 0x7442e7852508fe)))) (q (q (q (w 0x6bc16881810cd2 0x146c28885170a26 0x32c1aa85030a46 0x143c05a87a30fae) (w 0x121e28a80250a32 0x18d23d1c0250a25 0x11743c982cb070a 0x1eb4303851e8f5b)) (q (w 0x1d4c290833d0806 0x10b405a80e509c2 0x121c3d181910402 0x17f438e40e58a1e) (w 0x32c2818517035e 0x1e8c1aa820101ca 0x121c0c8850f016a 0x93c38940e58a36))) (q (q (w 0x197c1af851f07ee 0xc942c485c50c26 0x11ec23f83210652 0x74c2ef8525085a) (w 0x148c0d782d10856 0x2d43eb80cb0a06 0x3941aa85130a2e 0x396012850f0a32)) (q (w 0x1482194c23703e1 0x10ac292842d0f2a 0x49c09284e10a3e 0x143c28980e50236) (w 0x1172012c51b004a 0x9428a40e58f82 0x90437d402586a6 0x1acc05780ad0846))))) (q (q (q (q (w 0x9060328197037a 0x1eca243c0310085 0x27c12044398872 0xefc11e80468483) (w 0xbec37d86850486 0x4fc33a404788ba 0xefe0ab808c8487 0x1a309c13f0bcd)) (q (w 0x10232fc0a30142 0x341df4041826e 0x3603c869b02ee 0x1bec00e84110845) (w 0xd2c2214095812a 0x65c20781c9012a 0x236032808c812b 0x25403281c90045))) (q (q (w 0x13b40ea4023867a 0x4de22385ec812b 0xd2e2ee869b000d 0xca21dfc02f0085) (w 0x4de09b83b90d6e 0x1e2a194c3550a2d 0x74c23c84b7032e 0x3042f181b50596)) (q (w 0x147407582410a06 0x1494214878d0a42 0x90619485130a22 0x1e3428e80eb0c41) (w 0x6940d3813b01f2 0xb442f18503013e 0x144c28885250a46 0x9428782410a32)))) (q (q (q (w 0x140c06080948483 0x148c24e82d10302 0x256288851908b6 0x144a208c65d0e55) (w 0xd2a04ac241012a 0x9060c885f30bde 0x178c281809f0e21 0x1464292852305a2)) (q (w 0x175c00342418482 0x360c885f3001a 0x16cc1a5c0790f95 0x116e39e814d0206) (w 0x140c2e280c106bd 0x95c111849d0992 0xed41dc851f0652 0x3429182d10a62))) (q (q (w 0x9428782410a32 0x361a980950a26 0x1a2a04ac1970bb1 0x1482120c4470776) (w 0x1bec21483bb812a 0x132264c5250482 0x105a276c4df0936 0x12942698359086a)) (q (w 0x9f40f8829d09da 0x167c1c283e1049e 0xca428e81f701d6 0x60416884290f1a) (w 0x1494264829d8a46 0x9042888519088e 0x49c28f812509c2 0x1db21f0c11b0a1e)))))) (q (q (q (q (q (w 0xf841ef83b904fa 0x49c08d851f09c2 0x9f6287800d024a 0x10621efc0eb0d1d) (w 0x6921f0c18105a2 0x43c1bb45d7828e 0x149422d8784821f 0x14c21bbc27d0a26)) (q (w 0x49c289851f0772 0x34287827d06ee 0x6f4281400d86a6 0x148404a82cb0bc6) (w 0x112a04ac5250852 0x12c1f38073003e 0x3ac2db816d0f36 0xffc290800f0a3a))) (q (q (w 0x11b42c4841707fa 0xb440e7847908f6 0x143c04a85230302 0x14642888525035a) (w 0x49426484e0803f 0x46c28781270a3e 0x1384120829d003e 0x46c09381250a3e)) (q (w 0x144c2888525003e 0x3428784470a32 0x25616886c6803f 0x144a120c17b0ce5) (w 0xd4c00f800d037e 0x9f60de800c803f 0x140c2f187710de5 0x7c0c8852504fa)))) (q (q (q (w 0x4fc1c5817084fb 0x46c093851f07ba 0x143c223860f04fa 0x12c213ec01f0322) (w 0x140c060866902f6 0x6f429182d10a4a 0x7c006827d0a32 0xd4c289800d037e)) (q (w 0x10b42088520801b 0x105c2c68222803f 0x110c22283fb076a 0xb440c08329067a) (w 0xee419e844484fb 0x9f6288827d0a3e 0x146214ec3b90dc9 0x110a13ec52304fa))) (q (q (w 0x11fc1fd85c50e9e 0x3040d781d10b9e 0x604168827d0a06 0x1444100801f0a46) (w 0x7e00685190a1e 0x3213ec0c10a09 0xee428f43778402 0xca429085fd0e56)) (q (w 0x140c06081af085a 0xada011c1910046 0x130c24d84ed053e 0x95c1c3800907ae) (w 0x140a004c1f705a2 0x1114190833d0d5a 0xb44004851f0772 0x1484007851d0652))))) (q (q (q (q (w 0x49c14e851e8717 0x148c216838b0236 0x1464012850f0046 0x7e1bb801f001a) (w 0x12040e7817b008d 0xdac3af8117097a 0x1484007868d0a3a 0x144421683550652)) (q (w 0x3428c801f035a 0x9428783770ea6 0x10b407285208047 0x341bb80230322) (w 0x140c24c86ac8047 0xb44004851f0392 0x1484007851d0652 0x147c09b84e0804b))) (q (q (w 0x9408d8127024a 0x8c291842d0a42 0x3428c850f088e 0x146c1a98377003e) (w 0x601c8000801b 0x145200fc36d096a 0x1014210400d801a 0x9621585328047)) (q (w 0x1b62023c0d70ebd 0x10ac2be40e582aa 0x10243d38442826f 0x73e38584448393) (w 0x78205fc0bf09c1 0x143c023800d01e6 0x10ac2bd4047801a 0x10a429f429d885a)))) (q (q (q (w 0x11a14ec29d0a86 0x692006c00d0326 0x148a023c69b0cbe 0x147c28c851d0012) (w 0xd5400640098a2e 0xdde1568442801b 0x31c2a5438b881e 0x31c27543dd89f6)) (q (w 0x13ac05d8502818f 0x77c09980e087cf 0x12943a743ff83c2 0x11e09f80468823) (w 0x4fe27982e10aad 0x102422dc7810a25 0xf541da84410a62 0xb841af84a90bee))) (q (q (w 0x12c61ab800d09d6 0x12c429183530715 0x77c28f811b0d2a 0xd5c00683ff03c2) (w 0x7dc1c3810e8717 0x1484007851d0012 0xd7c252842d096e 0x144c28b851f04ae)) (q (w 0xe2a004c5190a46 0x43428b8189038a 0xd5c086800d07ce 0x784068875e801f) (w 0x3e00781c70312 0x1452087c18d0e61 0x144a007c355001e 0x11c02e438b8856))))))))) (q (q (q (q (q (q (q (q (w 0x1404169856287ff 0xffe0c483fe8963 0xffe1ff81b700b9 0x31627080c509d5) (w 0x3e00783ff0a29 0x5441ffc3a50c89 0x54604284a300a6 0x128e0e5800f09ad)) (q (w 0xae1e183b90055 0x72c00784d70de1 0x54126400f821a 0x83c18040158d8a) (w 0x3a126c2c50592 0x90c28987810312 0x3e0c484a3021a 0x1572121c0750c8d))) (q (q (w 0x19aa180c4fb05a6 0xf2413344a386a6 0x9c602a827084cf 0x17a225ac3c90bf5) (w 0xc340d344bd879e 0x13ee1a687a88993 0xd42280c3c90c05 0xe1c31a4351877a)) (q (w 0x14ce0c486c08a63 0x91a29fc42d0a71 0x1e2428e454383e6 0xf361e6875e8abb) (w 0x13ba2bdc42d0a25 0xbfa277c4fd085a 0x1b9a27ec3670d26 0x15a22bec36305e6)))) (q (q (q (w 0xcc41b2453f8a7e 0x14dc16885388ad3 0x1636168859a8a6f 0x18a22cdc0bf0a35) (w 0x14ea2e7c50f025e 0x158a2b9c5730856 0x1d7a2b1c56d05a2 0x3c332851b01ba)) (q (w 0x143c0c486eb0bb3 0x187c33845dd862a 0xe2a2f1c293065e 0xc5a1c5c5250bba) (w 0x6240e145dd8526 0x17662ec850e8387 0x13ac28180b709c1 0xe2c2ec8532816f))) (q (q (w 0x15e421685408717 0xb442af85368af3 0x15022afc53f0af2 0x16241fb45378a6e) (w 0xe2e18a838a87ef 0x9322bcc477000d 0x53c03f83f5055e 0x1782126c2970e4a)) (q (w 0x61c327429780fe 0x31e0638514855f 0x18aa2ecc6370221 0xf2c0a885e181ea) (w 0x54602e81a10892 0xf020bac0f502e9 0x8ac0818709047e 0x189a0d0c3710146))))) (q (q (q (q (w 0x1a03fc14b00fe 0x54403f81a18342 0x1c8c003407f862a 0xd5c03f824d047f) (w 0x6c431d407f82a2 0xc8428984eb0a2a 0x8ac30c8317013a 0xd5c149824d000e)) (q (w 0x1fc0a8829d0716 0x1d407a870c80ff 0xc5403f81a100eb 0xf2c03a823e82a3) (w 0x17403f81510892 0x1d432f861280eb 0x193c0c384ea80ff 0x13aa0d0c51d02a3))) (q (q (w 0x115c0e941b185c2 0x14540d881a0847f 0x220d0c50f0716 0xc842534009896a) (w 0x6c618f831b050e 0x1f428c82d10456 0xf5a0d0c0690342 0x1ab4282424d8e52)) (q (w 0x8ac18d8321067a 0x93c12b866f0a6a 0xc7e1c38127049a 0x146400ac015058d) (w 0x143c18f82cb05a2 0xcf428685de858f 0xb1c28e431f8642 0x1d41c581a10a2a)))) (q (q (q (w 0xcf436541a180fe 0x68428a80c10a06 0x14520d0c0750716 0x1cec27742c78716) (w 0x17421abc00709e6 0xf061b882270792 0x53c0ba44578b52 0x115c29a842d0aaa)) (q (w 0x95c1ab87cb000e 0x193c126817b030e 0x53e2878387024e 0xb4428c8297000d) (w 0x14620a7c14f0596 0xc7c16582d10e4a 0x10b42b882990632 0x1d40a7853b000e))) (q (q (w 0xb1c09381a100fe 0xcf437f414f8a1e 0x304003850308b6 0x1d40d082c7029e) (w 0xb1428c414f80fe 0x220bac2cb05a2 0x5da004c15100fa 0x193c0bd800901ea)) (q (w 0xe2c287807f0a2a 0x1f427540098a3a 0xb441708519002a 0x1682004c0090596) (w 0xfd41b583fb0a86 0x11ea00ac3c107f2 0x1ab40e9832507ee 0x14d4282842d035e)))))) (q (q (q (q (q (w 0x29402c805b002a 0x2640034015870e 0x95c12e825f002a 0x10c41c3824d049e) (w 0x56287851d024e 0x1a940ba805b000d 0x53c28a8009002a 0x261c5807500fe)) (q (w 0x140a00ac09d0a05 0x30400a80070132 0xe2c0a785150012 0x40432b40098a3e) (w 0x2203ac3cb002b 0x3042814009862a 0xc6204ec51500ff 0x2429140a5867a))) (q (q (w 0x3d60ac874c8013 0x16602c805b07f1 0x109a02dc1eb0955 0xfbc28c414f82f6) (w 0x5d6171858082a3 0xb0a0d0c0350085 0xecc294425d841a 0x1f603e80de84bf)) (q (w 0x1392062c0c50a35 0x3262a785450192 0x199a06fc27b06cd 0x7ec2da429784f6) (w 0x27604e851a858b 0xb1e1dc83c30d6d 0xb8e28b82570a3d 0x151206fc0dd01bd)))) (q (q (q (w 0x142c2a5427d84fa 0xc9612b83dc863f 0x145427580b90a05 0x96e12d86aa86af) (w 0x2f628180bd09c1 0x153a1d9c79f03a9 0xdac273427d84fa 0x1c7c013873c8783)) (q (w 0x5460a8851087bb 0xb6616c82df0915 0x4f216fc2570e31 0x1e721f7c40108d6) (w 0xf242c241b5836a 0x84c107824687ef 0x561b88014841f 0x6aa109c49b0571))) (q (q (w 0x2120a5c14b00a6 0x103c32542bf857e 0x100620d852287f3 0x14a220dc2190841) (w 0x97a210c4f100de 0x56c320425f85ea 0x172c3e24427881e 0x11ae1dc87c888af)) (q (w 0x19fa0e7c5c5039d 0x1e0c211448b881e 0x129e2dc8391081e 0x129c132826b0561) (w 0x125c28342658772 0x1db2158c5470a72 0x1df421f44978772 0x6b40e744a7883e))))) (q (q (q (q (w 0x1e3c088823f08ca 0x153c06480ff0a4e 0x46c12782770a6a 0xb1c1ed842d0e2a) (w 0x155407c81ed0722 0x1514346860508d6 0x129a064c3c30772 0xee406483710806)) (q (w 0x3262458265021e 0x155421686d10a69 0x17d421141cf8d1a 0x14d4367843b047f) (w 0x73c3468555085a 0x10b4367853484cb 0x53c1e943db8aaa 0x53e23c84c303aa))) (q (q (w 0x164c088810f0f1d 0xcf4198827d029e 0x149c09383db0876 0xed413280f901fe) (w 0x15542168535039e 0x3242a985450d1a 0x130c3c78374829f 0x15441da83d3031a)) (q (w 0x1514093802106d6 0x9f40ea41cf870a 0x12043da8427067a 0xed41e984cb02b6) (w 0xe140bd85450042 0x841e5874484cb 0x73c29382650236 0x53c1b8845d0bd6)))) (q (q (q (w 0x8fa064c0c90aa6 0x1c1429a414f881e 0x3240fc8555085a 0x814106837c8193) (w 0x58c0aa83f4839f 0x81600b871682ab 0x2ce05987410af9 0x8a082c15b0209)) (q (w 0x36c0064023832a 0x8fe17c8296841b 0xeca132c0d90686 0x15fa14bc0ff0796) (w 0x53a17cc3bd044a 0x53e07f82f90df6 0xbe60df82f70881 0x181a059c0cf0165))) (q (q (w 0xc2c1fa42a98552 0x51c20485e70c2a 0xd0e11286d4828f 0xd7a1bac61b06c5) (w 0xa2435e437d85a6 0x126c27682b703ce 0x7dc1af84a509be 0x5d6174817483cf)) (q (w 0x382088c1270221 0x10f421d833d0c82 0x88e22882228513 0x8a611481010ead) (w 0x9ac2ff84670551 0xaa60af81e084d7 0x1b52111c2230f39 0x6c04843b3867a))))))) (q (q (q (q (q (q (w 0x24606587768037 0xb12065c46f0501 0x33c1b241eb83d6 0xb1c24b40cf868e) (w 0xb160bf816c8503 0x1d52021c0190085 0x31c28d42c78796 0x18f406987d2818f)) (q (w 0x18dc28f43db8e82 0xc061808566884f 0x1a228c49d01c1 0x6dc023427184e2) (w 0xdc41d640478312 0x5640b8877f0226 0x111c20480210cfa 0xc0c1f841138882))) (q (q (w 0x44e0e28112875b 0x19f409680790511 0x3d4089853302ee 0x1e442bc818902e2) (w 0x10ec1f941718312 0x384029804f02ca 0x1c0a0824302e6 0x110c2048014809f)) (q (w 0x2240704015888e 0x5421d81650152 0x984206401582e6 0x3d41b883210452) (w 0x46c05a80150286 0x3b42f2804f01de 0x62433e812d02e2 0x44c0e283b50a66)))) (q (q (q (w 0x50c216857480a7 0x13c029853d002a 0x4b40b880ed01de 0x14cc0c4867d0bca) (w 0x560238113038a 0x13e0238541026e 0x63c0f2812d017d 0x16ca029c3e7016a)) (q (w 0x72429f40898286 0x11c29c842b0ada 0x14e4215856d038a 0x1ce439b40a9808e) (w 0x3862238155061e 0xa72076c0ef08ed 0x11c0b98143002a 0x13a2089c1890152))) (q (q (w 0x4de2b185770a62 0x14f427185370a61 0xd4c2b981370856 0x2a40238015009e) (w 0x56096812f0236 0xd4c148808b0345 0xa74331870f0046 0x2d40898015008e)) (q (w 0xb040458376809f 0x54027810f081e 0x2d4089818903b2 0x3943a280e0809f) (w 0x1f440238447053a 0x44c027867d03be 0x3b4003404f8312 0x3bc3c885ad0117))))) (q (q (q (q (w 0xa72070c189009e 0x4c1c1839f0882 0x75c0238085057e 0x1dfc0a181590f22) (w 0x111c25e811301c2 0x11e0c4804f01de 0x1e4402380810115 0x624089804f01de)) (q (w 0x75c3b78014808f 0x7940f0805302c6 0x62402381c30b9e 0x2a200ac0a9021a) (w 0x3e00a850f001e 0xb4c00ac06f0575 0x135426480f4808f 0x9b4125404f8376))) (q (q (w 0xe2c1a6800e80a7 0x52c02b83fe801f 0x5cc0ad871e80af 0xdec2f04085829a) (w 0x5e404280590796 0x15e0a6800500ae 0x5cc22483a50be9 0x10740b94085829a)) (q (w 0x1a042c085029a 0x169c22480a300ae 0x1bba045c44900ae 0x1072045c08b02b6) (w 0x1cf413886ef074a 0x1124042808b07ba 0x1d6c2d84085829a 0x2a624d86d28117)))) (q (q (q (w 0xfd2070c34d04c9 0x272076c4070522 0x2f428a40ef814a 0x43e1a985dc817b) (w 0x15a2089c18b0485 0x8941a8412f869a 0x5061a7855a826f 0x178a065c1ed0195)) (q (w 0x6343b0414b869e 0x32e0f780ca82e3 0x5ac151804907dd 0x1bc0c28601010e) (w 0x128423a844d05aa 0x84a024c49b09a6 0xae2043c4790596 0xe1c2c3416b898e))) (q (q (w 0xb44031417781d6 0x626304851082f3 0x25628a80950a35 0xd8a0c7c5610a35) (w 0x9cc39341a381aa 0x71439941c3825e 0x146c33085228393 0x6260c4852283af)) (q (w 0x152a0ecc1870b2d 0x15242a684f10f72 0x13820f2c5470a8a 0xaba095c51f0256) (w 0x154c2798557027e 0x6143dc413f8aa2 0x84e0f3865083df 0x89608281f90729)))))) (q (q (q (q (q (w 0x4d2114c1530b79 0xc0421083d3062a 0x127c26182b7057a 0x7dc1b984bb096e) (w 0x1424060831c826b 0x4d42b785490aca 0x65c064868d06d6 0x91c14387a1031a)) (q (w 0x85410882290a32 0x11741c28799071e 0x6c2060c45b0bd6 0x153c29584f300de) (w 0xc941ac40c984fa 0x2e4158413586b6 0x4d4283854709ee 0x128424d8481094a))) (q (q (w 0x14bc03784f88173 0x32405c86e90572 0x8a414383090616 0xc8422d80230e06) (w 0xab40bd83310cf6 0xbb410c820f0a32 0x304165870705f6 0x116c201867b0642)) (q (w 0x1cac19883b508ce 0x82011c33d08b6 0x1172011c023087a 0x8c3c980b98432) (w 0x8e02e845b08ce 0x1172060c22b0d91 0x8a415640c98452 0x100c1a980c90df6)))) (q (q (q (w 0x8c18183390662 0x45a011c05d08b6 0x8b4122401f803e 0x41405c82248193) (w 0x1a0c3da83b902b6 0x8e22d802300ba 0x155a05cc55d056d 0xf5412b85510eea)) (q (w 0x15842e986e8820b 0xd7c12a8322826b 0x61c291418d86b6 0x128c28c419789d6) (w 0xd5a0d8c2cb05a2 0x13d2107c1bb0382 0x9ec1ed4211813e 0x186c1b242198f7e))) (q (q (w 0x32a112c34d047e 0x187c137827504fe 0x1baa065c63d0282 0x6240c284eb01b6) (w 0x36e291851102f6 0x23e049815d011d 0x24e29182d509d5 0x1be20aec15f0d51)) (q (w 0x1baa114c00506a6 0xfa415c422d832a 0x8ea121c49b08da 0x56c22e423b8792) (w 0xd243e1415b8f6a 0x92e1e38558848f 0x1d4212ac23f0c35 0x1c1c0f841b7836e))))) (q (q (q (q (w 0x8cc25642618e96 0x8ce11c82930506 0xa4432d83370b39 0x2320f6c1ed0476) (w 0xf14397408d8316 0x9b61aa83f684cb 0x61c16a858b0b61 0x48e091869884df)) (q (w 0xdd2124c3c90491 0xdfa11fc34d047e 0x86c1cc427181e2 0x9ce16f85b08437) (w 0x15aa12ec25d0ce1 0x9ee29684f70b0e 0x1d1a065c0d30195 0x1d9a13ec0ff0796))) (q (q (w 0xaa4221428385a2 0x71e19e81c701a2 0x13e07f804f058d 0x52144c18502d9) (w 0xc34222401585aa 0x5ce0c88172853b 0xf5a0c8c2390c35 0xdd20e6c415039a)) (q (w 0x18c417f40df81be 0x1482151c3b90dbe 0x1a34290424b8496 0xa9e15385208553) (w 0x1d22157c0ff036d 0x1a158c1bb0146 0x13c1b882b104fa 0xabc0dd80ff0eb2)))) (q (q (q (w 0x4e406e82ac809f 0x13c0a9877903c2 0x4e61ec81bb081e 0x146159805100cd) (w 0x29c028819502c9 0x103c09c81a50f7a 0xbda028c6cf0376 0x19e30a869f073a)) (q (w 0x147c29181770a39 0x146428784eb0a22 0x29e0078051009e 0x7cc2ae83c500a5) (w 0x5b4239849f0576 0x147406d82d501d6 0x54427585110802 0x13c28c80d50a1e))) (q (q (w 0x29c1a6800f00a2 0x14c3e381e080a7 0x9ea029c1bb014e 0x1d742b28567070e) (w 0x3c0a840db8ad6 0x59613280a68273 0x5de09987c703bd 0x10020b2c1650a2d)) (q (w 0x128423a816d030a 0x147407581f70576 0x7f4053850f02ca 0x13c28c805300a2) (w 0x3c28884eb0272 0x7dc12c865080a7 0x4e60078510814f 0x126c27584a503ad)))))))) (q (q (q (q (q (q (q (w 0x17140eb41658576 0x75e0b6847309d6 0xe0408f821b0089 0x5940f981d701d2) (w 0xe7c1de80350642 0x17d401080270c2a 0x5ec0ed85f902be 0xf1c06e80d1016a)) (q (w 0xd7c12184a48043 0x61411082e30b32 0xfc27585230a36 0x51c29080210ef2) (w 0x2d406e81fd02a2 0x146402880530272 0x860dd8177001e 0xfec12184110c29))) (q (q (w 0x841e68052804f 0x84228804f0a1e 0x2ec01380628043 0x13ac291851b0a06) (w 0x4e428c849d02a2 0xc840a3852102f6 0x3c0fe815f0c2a 0x6ec01081e100a2)) (q (w 0x843db81e0804f 0x1122010c0270376 0x6ec0c981e1041a 0x143a013c021009e) (w 0x35c02780270ef6 0x840dd819303c2 0xd340e184568043 0xfe19887ae804f)))) (q (q (q (w 0x1482027c2e50e61 0x2d411f40518452 0x14e04e8357017a 0x2f405a82750449) (w 0xd5c04e805305e6 0x138406184ea80a7 0x30e116802280c7 0x1b4401083bd009d)) (q (w 0x10b42898199032a 0x1bf4010404f8a42 0x166428e845b07fa 0xb8c0f782e1030a) (w 0x145c28f852309d6 0x146c00785110a42 0x13c05a80dd01ae 0x1482027c75f0266))) (q (q (w 0x50c29040d18526 0x47e0a4852081d3 0x14820a1c4050a41 0xfd429041478812) (w 0x5961b785208293 0x14820bbc3ed0a41 0x101c29041858806 0x6ee1488520832b)) (q (w 0x14820e1c3e30535 0x53429041d78532 0x76e30c8520829b 0x14820efc3e306e1) (w 0x1a0c290420d8cee 0x89619f85208437 0x1482114c2370a41 0xf8c32c422d8e36))))) (q (q (q (q (w 0x6760ce8520846f 0x148211fc3d10a41 0x1cac29042438946 0x9ee390852084cb) (w 0x148213ec6850a41 0x1e5c29042398472 0xa4e37185208523 0x148214cc3e30e11)) (q (w 0x7e4290429b8f6a 0x396072852083f3 0x157a0a5c14b0a41 0x16429042af87c6) (w 0x43e087852080b3 0x1482158c5d70a41 0x55429042b38c5a 0x216042852082ab))) (q (q (w 0x148215cc3ad0a41 0x3b4290405780ae 0xa6014852081db 0x14820e4c1c90a41) (w 0x6c429042bd8f56 0x30606085208363 0x1482123c2470a41 0x98429041b7836e)) (q (w 0x56e0ad852084c3 0x148215fc7230a41 0x8cc29042c18c72 0x7b60f685208467) (w 0x14820c8c1910a41 0x22429042d58e6a 0xb7e33c85208113 0x362027c3e3009d)))) (q (q (q (w 0xc7c29e40d984aa 0xb86069834084ab 0x68e06a84ff0345 0x1d041a282690281) (w 0x111206ac0d50346 0xd340e080cf047a 0x5060dc82b0819f 0x1ac20d1c3530585)) (q (w 0x7140ee41b98d6a 0x4cc28d83e70326 0xcf404e80b50b36 0x7761f3851a8267) (w 0x78a11ec33d0662 0x1a1c2bd41c5838a 0x8f405a8331013a 0xfe01f80ee83c7))) (q (q (w 0x95c27682a10dd1 0x15414840ef8936 0x7c202cc2a700b2 0x120c1dc82290372) (w 0xa7c37441b982ca 0x61436f85c084d3 0x2ba14fc3b904fa 0x3ea0d2c1a502ae)) (q (w 0xc843b940fb8212 0xb0e1a686228563 0xa22172c367018d 0x4ec2ed406f80de) (w 0x149424c85a28513 0xb44141835f06b6 0x58e0b181488507 0x123408d81ad0501)))))) (q (q (q (q (q (w 0x8820c0c18103aa 0xfdc305426b84d6 0x1b0a176c0d1044e 0xf9434442f38796) (w 0x4d612b8387026a 0x33c1b280b30509 0xd3431780e10b9a 0xd3c06540b3868e)) (q (w 0xbde1998368819f 0x13020ffc3c903fd 0xbe20c1c3b70306 0xd4c22483a70736) (w 0x38a17cc57b0332 0x1d7c0d08045009e 0x3c40ef4045806a 0x13e25f8007058e))) (q (q (w 0x3c60f8828d0c15 0x6410e861f0089 0xe2423081eb03f6 0x7fc11b80f10ebe) (w 0xecc306804f0a1e 0xd4c0cc857b05f2 0x15ec17c860d000e 0xe9c0d5401986a6)) (q (w 0x1c050860d00aa 0x641a9857b0d86 0x5bc14485d8809f 0x11d428f851d01d6) (w 0x93c1ae84af08aa 0xcc40f1851b008a 0xe9c1d9831b0642 0x2c03486db01f2)))) (q (q (q (w 0x1d8c287851100f6 0x13c04080130a02 0x8dc1e383c30032 0x1da202ac19906a6) (w 0xcc418580450b06 0x38c0204045813e 0x9d201ac0350ebe 0x5d40d18361051a)) (q (w 0x27c0228067006a 0xd4c1e1823700aa 0x2c04080050332 0x1d8c287875f00f6) (w 0x6402780130a02 0x1621685130d86 0x28c36686f50531 0x14115857b0206))) (q (q (w 0x18a002c19906a6 0x2e06383570196 0x1452009c28f00bd 0xcbc30f401980c6) (w 0xb2201ac0d10052 0x1061a9820301a2 0x17c2022c34d0a35 0x13e22383b90372)) (q (w 0x1d400381d70419 0x156223816504e2 0x102c28e81e7014d 0x166c168857b09c2) (w 0x14642918045069a 0x964270405f86a6 0x8c194804500be 0x44101824a808b))))) (q (q (q (q (w 0xd3406c40418082 0x18e03b861c80bf 0x1122033c0eb00dd 0x27c159405780ae) (w 0x2061a6862e80df 0x352065c3530581 0xf3c13840d5869e 0x38e1a9823281b3)) (q (w 0x148a027c29f009d 0x140a04ac189012a 0x3c628a8525036a 0x16ea0b7c0d10631) (w 0xcc40e441a18262 0x6ae08083ae8347 0x6d603d8017011d 0x8f42bd809f0349))) (q (q (w 0x2d421485250b86 0xaf20d2c3e70396 0x6941f381c9867a 0x50604f81408397) (w 0xf9c0e581e780ba 0x54c0a441a5834a 0x118c0b6415382be 0x33c28d415f8b56)) (q (w 0x186c32441a5834a 0x37c1a982e90c3e 0x6940ee80b506a6 0x2dc06a875e81bf) (w 0xbcc28780df018a 0x2d4360805c816f 0x64c37580b70326 0x18ca05bc0b7016a)))) (q (q (q (w 0x123a06ac2ef00f6 0x2d41a9820506ce 0x10c3a040df816e 0x37c063801906d2) (w 0xb92021c0b7016a 0x37e05b80b506a6 0xda43a080ab01a9 0x2ac0da848e8157)) (q (w 0x2dc05a804301be 0x10c1b3809c8087 0x10e05b80b506a6 0x2742478017090d) (w 0x2dc05a82eb0b22 0x33c00c40438086 0x35606380ab86ae 0xd8a021c0b70086))) (q (q (w 0x123c05e82eb0e82 0x2dc05a83530032 0xd5a06fc043042e 0x37c00b80c7019e) (w 0x2dc05540df816e 0x1ec175808e8157 0x23e06f80b50156 0x2dc24781b5018d)) (q (w 0x1b52055c08f016a 0x160c17383530b4a 0x31c055809d0086 0x43a06fc0b7011e) (w 0xb9c2d280df0af6 0x23c06380ab0b06 0x1492021c0b70086 0xd4c14a8099007e))))))) (q (q (q (q (q (q (w 0x35201fc0b7013a 0x1dc028408f816e 0x14c199802880a3 0x23e04782eb016e) (w 0x10ac01f80c1000d 0x15ec029808f0a26 0xefa01fc043016e 0xcdc003801d0472)) (q (w 0x3440b7823500c6 0x10c05a8353013e 0x2dc247809d018e 0x6f4056401d807e) (w 0x69c01f406380ca 0x23c0e08198811f 0x2dc04e809b003a 0x7601f8103007e))) (q (q (w 0x74003809700c5 0x31c01f8043016a 0x4a00ec0b7013a 0x18404881f1028a) (w 0x1c2c8809700ee 0x123c00e802f0062 0x10c05b80c7013a 0x2dc28a4013807e)) (q (w 0x2cc07080bc803b 0x2dc05a83530016 0xbe00e8013007e 0xd9c1b181990321) (w 0x2dc00e800b05d6 0xbc00980b506a6 0x4e11887728017 0x7612785c506f9)))) (q (q (q (w 0x7f2017c4350c01 0x13dc1a984b1081e 0x77c350831c8063 0x13cc1c8838f0602) (w 0x8f41aa830508ce 0xc8420f8385088e 0x13dc258803107f2 0xfe165835303fa)) (q (w 0x10e1a9802303f9 0x10c2fc830b04f5 0xb2c21183f9007e 0x7f427b84b10062) (w 0x10c4219403186a6 0x17e421140318062 0xfe13d81430622 0x10e0fe82cb0086))) (q (q (w 0x1afa018c03106a6 0x1cc2018c03105a6 0xb2c2b683f9019a 0xc40fe80230852) (w 0xd341a9804306a6 0x1cfc066815c8063 0x5e405484a48087 0x1b5c17140638c7e)) (q (w 0xf940918599035a 0xd4c031832102d6 0x10a429283550062 0x148c031c51b030e) (w 0x144a03bc00f0a2a 0x149403b80690086 0x10e35f8429085a 0x15ec01080630a29))))) (q (q (q (q (w 0x54421485250a46 0x10e1a980430a32 0x10b429280210a25 0x10c06380638852) (w 0x93c34e404386a6 0x1a7400e847e80ef 0x7622383b90302 0x6b425784810909)) (q (w 0x4c4027408f86fa 0x24619e8606809f 0x9dc2cc804507f6 0xee4114869d049e) (w 0x76428e4097888e 0x61c04b851f05c6 0xd54291840b0062 0x25e00785150086))) (q (q (w 0x18ec04cc43702f1 0x9404dc1870872 0x3c01880970a4a 0x23a012c6bf0a46) (w 0xee434e8617049e 0x102c28e87b90a3e 0x61c04d85250a2e 0x14540a68355088e)) (q (w 0x3c0218031004a 0x31c28d86bf0a46 0x23e2888025801e 0x102c2ae82e30ca1) (w 0x148c04d8525003a 0x1464021803105ea 0x941a9815106aa 0xec4270401d811e)))) (q (q (q (w 0x1944053824f05c6 0x102c2ae85150a3a 0x7402e83550652 0xd4c0a885190062) (w 0xd6a00ec0250086 0x12425284d3005e 0x102c2ae80470936 0x146402180310a46)) (q (w 0x740cd835306aa 0x79a00ec51b011e 0x140c06380c5038e 0x9600e80bb0086) (w 0x7740e481410ec9 0x740128043018e 0x8c00ec4eb069a 0xc1c2fc82ac804b))) (q (q (w 0x741a986cf081e 0x960cc8025069a 0xc4417e85f90835 0x50c01f827b054a) (w 0x941a6801d06a6 0xb1a00ec01d0046 0x1492012c2b50626 0x1372017c4290042)) (q (w 0xad425f80a10146 0x740068353055e 0xfe3a1857a8063 0xa0c1c281a10a3d) (w 0x16242e283e10ac2 0x144414b847b08fe 0x1abc281803f0312 0x145428d85170af6)))))) (q (q (q (q (q (w 0xd5429286bf0a46 0x7400680310852 0x10a40a785248063 0x7400680310046) (w 0x149435785128063 0xc404e8429085a 0x602018c01d001a 0x942bd403f88f2)) (q (w 0xc40ef801d001a 0x35c3144025869a 0x74018c045025a 0x104c00e4043804a) (w 0x942098042811f 0x94017801d001a 0x110a012c34d06a6 0x9407281470572))) (q (q (w 0x10e0a38090805f 0x1c06c81310ed5 0x59416f807503ae 0x24600e800d004a) (w 0xca04bc023008a 0xc0c02a80b10906 0x24407280750622 0x34012816505be)) (q (w 0x8c04b801d00ca 0xee409885f08067 0x74a032c44700ab 0xec0d6821d010e) (w 0xb422181f1007a 0xc4418183bd0236 0x6ac1c68101050e 0x3b40a4820b0456)))) (q (q (q (w 0x51c2d6800700d2 0x62c089808901d2 0x340128353088e 0x1941c98355003a) (w 0x3402280530a2a 0xcc1a98519003a 0xb602e80250392 0xee01281c90089)) (q (w 0x740068025009d 0x75c08f8148807b 0x940a38477000e 0x11607b801d001a) (w 0x12a412a85f70209 0x6c165835b0bbe 0x45408c811b0022 0xb540ab83b5073e))) (q (q (w 0x119c0aa81530292 0x51c22383210606 0x740068045005e 0xec01e851500a6) (w 0xd540198025005a 0x11e424d80b88023 0x46c00d81d30596 0x4640f882870e6e)) (q (w 0x5240d68161022a 0x3d4221839f01da 0x111c30886ed02ba 0x51c1aa801d001a) (w 0xe001802f004a 0x145400180110a35 0x1141a9851900a6 0x940e48033005a))))) (q (q (q (q (w 0xef413e400380ba 0xa008c2fb0df6 0xc440a440038046 0x9401b84db0db6) (w 0x6e00e800d01fe 0xc400640038006 0xa006c003003a 0xd3400d800d011e)) (q (w 0x135a006c3150007 0xc33d401b8006 0x944193835c803b 0xb616c818c804b) (w 0x143a017c025089e 0x8540e7400d801a 0x195413081f106c2 0xc0b283c70662))) (q (q (w 0xce02f875e8063 0x17dc35d86a30831 0x74423d847d0b12 0x13f201dc003070e) (w 0x33c06982750102 0xf6001834701c2 0xb742fb85c50025 0x1a4423e847f05ae)) (q (w 0x4e12b8387091a 0xe5a022c3cb00a9 0x13e00183b90dba 0x13a01ac3310069) (w 0xc84014404f81c6 0x1562b087730596 0x1cb202fc00305d9 0x89413c4065899e)))) (q (q (q (w 0x13e068804e80eb 0xc06886430295 0x10fc1fd81cc810f 0x137c1da85890986) (w 0x23e12284910926 0x24602d8177026d 0x7dc18b821f011d 0x148c28b81bb070e)) (q (w 0x4bc01e851f049e 0xccc0058519016a 0x1632047c00300a6 0xb4426184c501de) (w 0x246048832e812f 0x26e0be812903a9 0x61411682db083d 0x1222050c00301a2))) (q (q (w 0xcf40f140a38006 0x2a619e8700814f 0x14040f881ed0411 0x4cc30840ab84da) (w 0xa8c03a40ad8772 0x1d600183310772 0x95c3b981f70191 0x8fa058c2cf059a)) (q (w 0x84a02ac0550782 0x2ce28c855d05a2 0x114c00a405580aa 0xe1c02a401580ce) (w 0x147c205851d0a2e 0x1b0c059405585c6 0x154075850f0796 0x145c17185230a3a)))))))))) (q (q (q (w 0x6c011857b099a 0x156001867b0a36 0xd82033c0030591 0xc1c440b38006) (w 0x2e6001831a816f 0x67205dc0030469 0xc3b440bd8006 0x31600182068183)) (q (w 0x99a064c0030c49 0xc00440cd8006 0x29600180a48013 0x212067c0030da9) (w 0xc10c40858006 0x356001825c81a7 0xd0a06cc00305c1 0xc02b40df8006))) (q (q (w 0x15e2bd81a28007 0x143a015c10d0055 0x11428740e3838a 0x3960058518808b) (w 0xf7c2cf822f0305 0x2a405f80e301d6 0x16541eb83b50216 0x145c2ae82e3012e)) (w 0xb4405a8431099a 0x148c28f838701ca 0x15428d857b0a3a 0x9780ba))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842015681458094086),(1,102816619323506),(2,1761395),(4,9150666050926625734753),(5,1761313),(6,46),(7,1581239),(8,1139547609486270578),(9,168800160858389054910509025595980870246432),(10,36573806464473370882072601),(12,105563317993505),(13,231),(14,241),(15,7261384919569305022835929957679110),(16,139102583791803),(17,2039994),(18,12987070831176561827872),(19,139104395993248),(20,120960776331378),(21,1139543212044009519),(22,1010265462141119302712112185369),(23,871547570167794829552848732185),(24,76473081499814927244312690),(25,123708883804207),(26,139103322169458),(27,12550824050),(29,42041399453588977567467017059187490848),(30,9335169517713907490961),(31,124528694558242137040150560),(32,127008022519922),(33,139104395436146),(34,9335169526511208374318),(35,12618009843414642122777),(36,6957173539756478022558477596229657),(38,6937411062853300203674309803769935),(39,5132063720829625308854846567350386),(40,8486470661086244921458),(41,12886179873),(42,123157785010208),(43,139103321989306),(44,124259243548786),(45,139104597319885),(46,2064570),(47,139102651015282),(49,14362878067),(50,12987440139541353783328),(51,118211594469526),(55,842273747042017394),(58,76473708761177074854723698),(59,4888650045269840278872400354279456),(62,64986847178257875573334160),(63,85768417058849),(64,123709823721632),(66,12550856818),(67,8486515702033877745778),(68,100615582826610),(69,279794095989347741577211330592),(70,6752228993240006836360),(71,344406966260194497577838356573195044659233),(72,1139534414541447282),(73,136349643120727),(74,614085966415816465603772252192),(75,74962256289213461967618103),(76,309521583406471140555536924704),(77,11806425149669825126432),(78,123158188490785),(80,9335174024062515658866),(81,14765670605),(82,139102315061402),(83,139103052914721),(85,8486466158039796236402),(86,139104395984929),(88,7140235158587585493543621382234144),(89,123709823844560),(91,118211527385238),(92,14765605018),(93,14094540954),(94,1139534964834394226),(96,7969961829223346929810),(97,16711688352),(98,8486470663288824971398),(99,123158188458017),(100,14094393483),(101,118761685434482),(102,13893214353),(103,120959836577949),(104,14430134386),(105,1121520013012082833),(106,8486475169637500330190),(108,123709554925713),(109,5030631862445970836595770831593519),(111,120960037904541),(112,139103321661585),(114,704545),(115,20065910824),(116,12282388594),(120,96723363592960381536296992),(121,1581245),(122,16980345011),(125,1342132616232787978),(126,3579060206902842753046),(136,11142342363015744405542),(139,108202661326189092844003375),(149,131951059542065),(151,139103322112160),(154,2454456322406842629050850762940448),(156,1581110),(159,41210936217151951820151936521968410656),(165,8486515702033878155378),(168,117659959230487),(173,1139547609688113266),(175,255032575083620988169172074518),(177,115461405950066),(178,15504007282),(184,1139547611030405303),(185,1121496924475826326),(186,139103322185943),(192,96723400707105666021908512),(194,139104933027954),(196,136352328237113),(199,12987516696336368525344),(202,139104664330354),(203,136349642924089),(204,2064499),(216,608052477799702617),(217,279807093454708262015361998880),(219,106115422830706),(220,1139543212849684594),(221,14295916658),(225,963886882650996851),(235,14161174642),(237,118211057238130),(239,15436898419),(242,41210936217157393979016444960349552672),(244,1824026575072108616),(247,299615645461932311582196629529),(250,824242854582960266),(252,139104932913266),(254,1117015867252736089),(256,2064443),(263,1139514622124163105),(264,123707608793245),(269,1139547610761887858),(272,1704143),(273,279807093454649707523289243680),(285,1695898),(287,15168364658),(288,458071970269077539887304269856),(289,118761685311602),(291,1139527816330846322),(292,15168299178),(294,34155991763778153507848224),(297,19647073926779507122053142),(301,279805883864684250897179738129),(303,1116998272919207993),(305,123709286916303),(306,1139547610761625714),(308,103366958025213128301256783),(309,16980517071),(311,299615645498780756036223762457),(313,279803768576604373966018437152),(314,123709286916241),(317,136903292051570),(320,139104395690160),(321,106390785333369482789519389),(328,118207835979890),(329,139103389048946),(333,1139547609687883890),(334,1139540461721452699),(339,124259243802738),(340,139104932872306),(344,12987503185538090393632),(351,102816619257970),(353,123709018054801),(354,11437274089914821189654),(369,131955220553809),(376,136904298930380),(379,1013428677374115997),(410,123709354033359),(421,100615582834826),(427,105563586494497),(444,13208332681418425950255),(477,136903694426226),(495,108202698242195238399959087),(496,113643491624268673533354039),(512,16980516984),(517,1892466),(531,131954280636463),(535,217711624732730),(540,37783396393906147640672288),(549,222652312666118),(556,3252579),(559,2908499),(566,3383607),(583,123158188392481),(586,3514703),(589,3383639),(590,16980074653),(591,3514711),(603,3383655),(604,3481959),(614,207),(616,1445717610041311280),(623,3383631),(634,123705796829338),(637,139103321718937),(686,126457662332999),(688,12987016787981637378080),(701,1523827),(704,139103322144968),(711,1008925627905581208),(712,119311441690777),(713,3383599),(725,11142297321521979711530),(727,3023151),(728,11806425149669892284448),(731,11437526296992653131814),(735,1139543212849643722),(738,3514721),(739,2892097),(740,1445708812874547232),(746,15973753047),(749,1139516821147631770),(764,12550873242),(770,139104396001450),(776,16980476124),(783,123709622509772),(788,12953452704),(800,139104597319868),(806,11806479192865420607517),(807,299615645461891771489036132384),(808,29319698144468883111936022),(809,123709622419609),(822,139101174431920),(832,106115489857689),(843,98416425255046),(851,123709823844512),(860,819740354534367366),(865,1949911),(871,139104932823227),(872,139104932954299),(880,1974487),(891,91284893901607603404111910),(893,136903761952921),(894,1892567),(915,139104395927756),(918,12987052816778589241376),(943,13825605679),(963,139104597450940),(967,8486430115490425069607),(974,11806425149670160719904),(978,16980517089),(983,123709823795354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2571397,get4 s2571397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2571397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x25c02e80ad00a9 0x15c09c801b0046 0x3843af405580ba 0x123c06680aa80af) (w 0xf8426c85c500ca 0x145428d805f0a32 0x15ec28e838700aa 0x13202fc5230a3e)) (q (w 0x15841ac80e504d2 0x136426f849b0b8a 0x1361c3841909a6 0xa40d7833d0a05) (w 0xb4407285190026 0x145c171804d0596 0x144c28f857b00be 0x145428e85230a36))) (q (q (w 0x10c40b380550312 0x146c021807e8027 0xa0c28c40298a2a 0x171428d8045009e) (w 0x10c281818108fe 0x4c2bd826b0052 0x10e02a85230a2a 0x1b0c1b581170a31)) (q (w 0x11e425b80430056 0xf0c28a80290302 0x4c2bd826b0a2e 0x17402a85230a3a) (w 0xb4403b872c8027 0x7cc03480668053 0x11b425b816d06f2 0x117c145402b81d6)))) (q (q (q (w 0x105c1b680710542 0x134c08b82bb056e 0x11cc23684b9093e 0x4ac12d404388e2) (w 0x140c0ca803d09c2 0xec0d681af0c82 0xee198851f070e 0x15ec26685170f4a)) (q (w 0x1474289801300ba 0x59c02a81890a2a 0x23c0488284808b 0x4bc26684f50102) (w 0x1740298331004e 0x4c02280b50af6 0x148c02a85150a3a 0x15428a40138046))) (q (q (w 0x4e00d8012804f 0xa60c085c70051 0x2bc15580610385 0x86a022c33d014a) (w 0x11fc1da85c50562 0x6ca027c79d0446 0xa6c1328321076a 0x147c28b804f035a)) (q (w 0x1442027c5150a36 0x6c4126405f8026 0x95c2918009070e 0x147428f84cd0a2e) (w 0x184027820080c3 0x147c28d840b024e 0x15ec02f80270a26 0x9e2668055001a))))) (q (q (q (q (w 0x80401d8057032d 0x147428985150a2e 0x133401380550a46 0x6c011857b001a) (w 0x1e400b808c804f 0x2405a80130a22 0x146c063809d091e 0x15401380130a22)) (q (w 0x133404780268013 0x2402a851d0a2a 0x343af805d0af6 0x15ec2054009899a) (w 0xb2004c0230012 0x740044013804a 0x2200bc19b0013 0xdc0044023893a))) (q (q (w 0x9e0df8008804b 0x22016c1030011 0x6a40044037813e 0x1560e080088077) (w 0x2202bc0170279 0x5c217405d833e 0x186367800880bf 0x22032c0bd0011)) (q (w 0x17e400440778da2 0x1fe064800880f3 0x22040c0170ded 0xa4c004408d84f6) (w 0x2460678008811f 0x122042c0850011 0x8440044049802e 0x27e1078008812f)))) (q (q (q (w 0x22052c1b70011 0xafc00440a98bb6 0x8601080088157 0x2200bc01701f5) (w 0x1bc00440ad81be 0xe001800880df 0xb8c0c482d10099 0x147c28b851d0a46)) (q (w 0x13605885608013 0x2be19681bb0f5d 0x202058c1d702c5 0xde2040c10701ce) (w 0x22c23c83eb096e 0x5a045c0eb0b62 0x11200bc10901ce 0x1e4336404580aa))) (q (q (w 0x164c01f851480ab 0x3e40ac85ab0152 0x100401386050f0e 0xfe214800d0a4a) (w 0xc8419881b30a35 0x62403b8061076a 0x145c2ae85150116 0x1411d85190042)) (q (w 0x3401f851f0a4a 0xfe0ef84290a3a 0x9c02a8281084d 0x3401f811b0a4a) (w 0xea01fc5110852 0x9c07a86110742 0xfc0cc80a70172 0x1560028020807f)))))) (q (q (q (q (q (w 0xee42df805d0539 0x66202ec3c30c0a 0x2043ce405580aa 0x186093809b0222) (w 0xed42d585af07a9 0x8841d580f9049e 0x1de1e482270492 0x444030801709a1)) (q (w 0x17140264017824e 0x5c232804d892a 0x13ac070851b05c6 0x1574045817d02fe) (w 0x143af80390a32 0x147c09380770a2e 0x3ac02a851500ba 0xfc0ef800d0a3a))) (q (q (w 0x5e00d85110332 0xfe165861f031d 0x160413a807d016d 0x2cc35380d5051a) (w 0x3c01181750662 0x148c16881348047 0x5c002851902e2 0x147c28b801b0a3a)) (q (w 0xcc27540058332 0x8c1c3851904de 0x6c28e81710a46 0x5c00785150a3e) (w 0x664002851b001a 0x474090802e800b 0x740024017894a 0x8e16580d8800b)))) (q (q (q (w 0x112002c4cd0009 0x25c1ab402f806e 0x2c05a802109f6 0xbc0634021800a) (w 0x2c05a8021013a 0xea401d4021800a 0x10a40108524805f 0x16002800b00c6)) (q (w 0x13ca010c2d30ca1 0x13a022c78f058a 0x13e002800d018e 0x2341cf830b0075) (w 0x56c0138441004a 0x1c9a012c2a9030a 0x284012804f0b1e 0xbc2013c00503f2))) (q (q (w 0x614012802700b6 0x2c40174025800a 0x1fc041869700b2 0x1406881db0522) (w 0x1a401f8044804f 0xa4428880bb0486 0x11b4006800501a2 0x16c423c847f0b8a)) (q (w 0x34013804103ca 0x147c063802504be 0x3440624027800a 0x9c00286fd0d72) (w 0xdb4015851c804f 0x344288805f08b2 0x16c423c8005001a 0x147c013804103ca))))) (q (q (q (q (w 0x9412f8431000a 0x147a013c00d018e 0x79406d813f04e6 0x23a017c0c704be) (w 0x14640fe802f02ca 0x94002800d004e 0xf0c00281b8804f 0x148c0248046805f)) (q (w 0x13ac28d85110aba 0x1b8428c802f0862 0x9400280c7004e 0x19401a8030804f) (w 0xd2017c00502ca 0x148a018c027000a 0x24c28f851d0c9e 0xf201ac25f0a2a))) (q (q (w 0x14c00c809f048e 0x1d401a403b800a 0xbc01885190076 0x94002800d004e) (w 0x9e0028084804b 0x5fc2884025804a 0x11b400b402f89d6 0xa9a018c25302da)) (q (w 0x34409d802b06d6 0x1400b846d02d2 0x5e00680eb0a4a 0x11fc2e280010025) (w 0x1ac036801703aa 0x147429280eb0062 0x13ac28b851b0a22 0x1454063802f001a)))) (q (q (q (w 0xc2000c0250036 0x144428e852501d6 0x3427585170a36 0x14540008151005e) (w 0x600d8025018e 0x9fc32682c30a05 0x11b428f84e108f2 0x94c0b68127024a)) (q (w 0x542009c525001a 0x3ac0098069010e 0x1427585110a3a 0x428a800d004a) (w 0x4e28a802f0036 0x11cc24f80230575 0x147407581f702da 0x145c0a880d304be))) (q (q (w 0x39402985110032 0x400980b50016 0x1334013800d0036 0x146c01485228003) (w 0x162009c3b90a22 0x30435c81db0746 0x400780cb0486 0x146a00bc00501a2)) (q (w 0x344046401986b6 0x7bc28d4023800a 0x13ac28b851d0a46 0x8c00e851f0036) (w 0x96000800f0a22 0x157428d82e30041 0x54428c801d09d6 0x6c000800f004a))))))) (q (q (q (q (q (w 0x52c17480168043 0x8400d80050baa 0x1d7c06e80c2802f 0x860008021001a) (w 0x157428e80150a45 0x146400d800d09d6 0x3c2888021002e 0x57a00ac4cd0002)) (q (w 0x78408d80f902f6 0x140798629014a 0x3ac0058151016a 0x400780150a22) (w 0x600d851d001a 0x4400080050775 0x1722005c001000a 0x140c07882e30656))) (q (q (w 0x3428d851f0a4a 0x13425d400f8016 0x10940f482408023 0xf7c1b683850966) (w 0x145c07e8011022e 0x146c28a85250a3a 0x8c28c800d000a 0x7a005c01b0016)) (q (w 0x1cc28d85170022 0x14005851d00e2 0x8c28c801b001a 0x4619d80ac8017) (w 0x4437d800b0a3d 0x13342888001001e 0x2ac00181f48017 0x1400080e902e6)))) (q (q (q (w 0xc00e800a8007 0x1fc12180068007 0x62005c00501a2 0x7cc1bc84bb0b8a) (w 0x1c1b5807b00ce 0x16440518321047e 0x1fc28e800b0596 0x400280d100a2)) (q (w 0x146a003c01b001a 0x1400385190012 0x133428880030036 0x10e404c8094800f) (w 0x148c00982d10a4a 0xf0c28a81890a36 0xc00386e10a32 0x8ea001c005010a))) (q (q (w 0x6ec19a4007806e 0x2004c22104c6 0x14004800d0066 0x1c02940038006) (w 0x1bec1dd40078006 0x1402980010022 0x11a402b40098006 0x1cc01c80050896)) (q (w 0x10c2db816d0096 0x145400385170aba 0x14205851d01d6 0xb440c4800d0a22) (w 0xc07280090a46 0xd2c00040078a36 0x14037802d0112 0x9d43af40098002))))) (q (q (w 0x2bc329822705ee 0xccc01b80110122 0x2400380b5001a 0x1400180530002) (w 0x35c07986808007 0x343af80010006 0x99a 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h59 h61 h79 h90 h95 h109 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2571397 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1791,(R (R Z2990 u26 26) u50 50),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z558,Z2058,Z3619,Z558⟩,⟨(R u117 Z1065 117),Z2275,Z3939,(R u117 Z1065 117)⟩,⟨Z1401,Z2643,Z1401,Z1401⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z1877 u33 33) u45 45) u53 53),(R (R Z3119 u123 123) u128 128),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u109 Z663 109),(R u34 Z2125 34),Z3724,(R u109 Z663 109)⟩,⟨Z1187,Z2329,(R (R Z3978 u15 15) u79 79),Z1187⟩,⟨Z1490,(R u117 Z2736 117),Z1490,Z1490⟩⟩,⟨⟨(R Z400 u71 71),(R u98 Z1949 98),(R (R Z3225 u125 125) u128 128),(R Z400 u71 71)⟩,⟨Z793,Z2203,Z3817,Z793⟩,⟨(R u90 Z1264 90),Z2368,Z4063,(R u90 Z1264 90)⟩,⟨Z1536,(R (R Z2805 u86 86) u114 114),Z1536,Z1536⟩⟩,⟨⟨Z486,Z2031,Z3536,Z486⟩,⟨(R Z825 u79 79),Z2242,(R (R Z3897 u15 15) u79 79),(R Z825 u79 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z2482 u128 128),Z4122,(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z2910 u128 128),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1796 u97 97),(R u90 Z2998 90),(R u7 (R u1 Z99 1) 7)⟩,⟨Z592,Z2068,Z3639,Z592⟩,⟨(R u18 Z1083 18),(R u109 Z2307 109),Z3955,(R u18 Z1083 18)⟩,⟨(R u90 Z1421 90),Z2665,(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u117 Z1894 117),(R u63 (R u61 Z3125 61) 63),(R u65 Z238 65)⟩,⟨Z710,(R u98 Z2151 98),Z3761,Z710⟩,⟨Z1200,Z2344,Z4035,Z1200⟩,⟨(R Z1498 u125 125),(R u117 Z2745 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u1 Z414 1),(R Z2008 u71 71),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u1 Z414 1)⟩,⟨Z797,(R Z2222 u123 123),Z3831,Z797⟩,⟨(R u90 Z1271 90),Z2374,Z4073,(R u90 Z1271 90)⟩,⟨(R u90 Z1545 90),(R u127 (R u117 Z2846 117) 127),(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨Z512,Z2042,Z3560,Z512⟩,⟨Z917,Z2254,Z3917,Z917⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2487 u128 128),Z4138,(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2922,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1828 98),(R u90 Z3007 90),(R u65 Z128 65)⟩,⟨Z615,(R u109 Z2096 109),Z3680,Z615⟩,⟨(R (R Z1151 u31 31) u55 55),(R u109 Z2315 109),(R (R Z3964 u15 15) u79 79),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1430,Z2690,Z1430,Z1430⟩⟩,⟨⟨Z288,(R u34 Z1922 34),Z3177,Z288⟩,⟨Z722,(R u98 Z2160 98),Z3769,Z722⟩,⟨Z1218,(R u109 Z2358 109),Z4048,Z1218⟩,⟨Z1504,(R (R u117 Z2751 117) u125 125),Z1504,Z1504⟩⟩,⟨⟨(R u65 Z437 65),Z2013,Z3335,(R u65 Z437 65)⟩,⟨Z817,Z2229,Z3854,Z817⟩,⟨Z1280,(R u127 Z2416 127),Z4108,Z1280⟩,⟨(R (R Z1629 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨Z528,Z2047,Z3577,Z528⟩,⟨Z962,Z2261,Z3925,Z962⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4155,(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2959 u123 123) u125 125),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨Z174,(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z174⟩,⟨(R u109 Z651 109),(R u109 Z2109 109),Z3706,(R u109 Z651 109)⟩,⟨(R (R Z1181 u71 71) u95 95),(R (R u109 Z2325 109) u125 125),(R (R Z3970 u15 15) u79 79),(R (R Z1181 u71 71) u95 95)⟩,⟨Z1439,(R (R Z2699 u84 84) u114 114),Z1439,Z1439⟩⟩,⟨⟨(R u7 Z316 7),(R u98 Z1938 98),(R u61 Z3187 61),(R u7 Z316 7)⟩,⟨Z789,(R (R Z2193 u47 47) u59 59),Z3789,Z789⟩,⟨(R (R Z1231 u84 84) u86 86),(R u109 Z2363 109),Z4056,(R (R Z1231 u84 84) u86 86)⟩,⟨Z1529,(R u117 Z2781 117),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z449 65),Z2020,Z3488,(R u65 Z449 65)⟩,⟨Z821,Z2236,Z3863,Z821⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2456 u47 47) u64 64),Z4113,(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1646,Z2898,Z1646,Z1646⟩⟩,⟨⟨Z546,Z2054,Z3614,Z546⟩,⟨Z1023,Z2267,Z3934,Z1023⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z4165,(R (R Z1393 u95 95) u123 123)⟩,⟨Z1778,(R (R Z2964 u123 123) u125 125),Z1778,Z1778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1792,Z2992,(R u65 Z24 65)⟩,⟨(R Z559 u79 79),Z2059,Z3620,(R Z559 u79 79)⟩,⟨(R u117 Z1069 117),(R u109 Z2303 109),(R (R Z3940 u15 15) u79 79),(R u117 Z1069 117)⟩,⟨Z1403,(R Z2646 u123 123),Z1403,Z1403⟩⟩,⟨⟨(R u65 Z225 65),(R u117 Z1881 117),(R (R Z3120 u123 123) u128 128),(R u65 Z225 65)⟩,⟨(R u109 Z664 109),(R u34 Z2137 34),Z3756,(R u109 Z664 109)⟩,⟨Z1189,Z2341,(R (R Z3979 u15 15) u79 79),Z1189⟩,⟨(R (R Z1495 u95 95) u125 125),(R u117 Z2738 117),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z401 u71 71),(R u98 Z1950 98),(R (R Z3226 u125 125) u128 128),(R Z401 u71 71)⟩,⟨Z794,(R Z2217 u123 123),Z3826,Z794⟩,⟨(R u90 Z1265 90),Z2369,Z4064,(R u90 Z1265 90)⟩,⟨(R u90 Z1538 90),(R u127 (R u117 Z2834 117) 127),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨Z489,Z2039,Z3539,Z489⟩,⟨(R Z826 u79 79),Z2250,Z3902,(R Z826 u79 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z2484 u128 128),Z4123,(R u90 (R u82 Z1332 82) 90)⟩,⟨(R (R Z1656 u95 95) u128 128),Z2912,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1798 u97 97),(R u90 Z3001 90),(R u65 Z116 65)⟩,⟨Z598,(R (R Z2089 u33 33) u45 45),Z3641,Z598⟩,⟨(R u18 Z1089 18),(R u109 Z2309 109),Z3957,(R u18 Z1089 18)⟩,⟨(R u90 Z1423 90),Z2678,(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u117 (R u109 Z1898 109) 117),(R u63 (R u61 Z3128 61) 63),(R u65 Z239 65)⟩,⟨Z715,(R u98 Z2152 98),Z3762,Z715⟩,⟨Z1202,Z2345,Z4038,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R u117 Z2747 117) u125 125),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z420 1),(R Z2009 u71 71),Z3325,(R u1 Z420 1)⟩,⟨Z814,Z2223,Z3832,Z814⟩,⟨Z1273,Z2375,Z4075,Z1273⟩,⟨Z1606,(R u127 (R u117 Z2847 117) 127),Z1606,Z1606⟩⟩,⟨⟨Z515,Z2043,Z3561,Z515⟩,⟨Z935,Z2256,(R (R Z3919 u15 15) u79 79),Z935⟩,⟨(R (R Z1364 u31 31) u59 59),Z2488,Z4139,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1735 98),(R u61 Z2930 61),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),(R u65 Z129 65)⟩,⟨Z616,(R u109 Z2102 109),Z3683,Z616⟩,⟨Z1156,(R u109 Z2317 109),(R (R Z3965 u15 15) u79 79),Z1156⟩,⟨(R u90 Z1432 90),(R (R Z2695 u84 84) u114 114),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1932 98),(R u61 Z3182 61),(R (R Z296 u66 66) u86 86)⟩,⟨Z723,(R u98 Z2161 98),Z3773,Z723⟩,⟨Z1228,(R u109 Z2359 109),Z4050,Z1228⟩,⟨Z1514,(R (R u117 Z2752 117) u125 125),Z1514,Z1514⟩⟩,⟨⟨(R u65 Z443 65),Z2014,Z3337,(R u65 Z443 65)⟩,⟨Z818,Z2230,Z3858,Z818⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u127 (R u109 Z2420 109) 127),Z4110,(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z532,Z2051,Z3578,Z532⟩,⟨(R (R Z964 u81 81) u84 84),Z2262,Z3928,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z4157,(R (R Z1390 u95 95) u123 123)⟩,⟨Z1746,(R (R Z2960 u123 123) u125 125),Z1746,Z1746⟩⟩⟩,⟨⟨⟨Z176,(R u98 Z1841 98),Z3111,Z176⟩,⟨Z652,(R Z2114 u97 97),Z3716,Z652⟩,⟨Z1182,(R (R u109 Z2326 109) u125 125),(R (R Z3972 u15 15) u79 79),Z1182⟩,⟨Z1447,(R u117 Z2729 117),Z1447,Z1447⟩⟩,⟨⟨Z391,(R u98 Z1942 98),Z3220,Z391⟩,⟨Z790,(R (R Z2195 u47 47) u59 59),Z3791,Z790⟩,⟨Z1235,(R u109 Z2364 109),Z4059,Z1235⟩,⟨Z1530,(R u117 Z2782 117),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z450 65),Z2021,Z3495,(R u65 Z450 65)⟩,⟨Z822,Z2239,Z3866,Z822⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2458 u47 47) u64 64),Z4115,(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1649,(R Z2906 u128 128),Z1649,Z1649⟩⟩,⟨⟨Z547,Z2055,Z3616,Z547⟩,⟨(R (R Z1048 u17 17) u53 53),Z2269,Z3936,(R (R Z1048 u17 17) u53 53)⟩,⟨Z1394,Z2633,Z4166,Z1394⟩,⟨Z1781,Z2965,Z1781,Z1781⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1794 u97 97),(R u90 Z2995 90),(R u65 Z25 65)⟩,⟨(R Z560 u79 79),Z2060,Z3632,(R Z560 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u109 Z2304 109),Z3949,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1404,Z2647,Z1404,Z1404⟩⟩,⟨⟨(R u65 Z227 65),(R u117 (R u109 Z1886 109) 117),(R (R Z3122 u123 123) u128 128),(R u65 Z227 65)⟩,⟨(R Z665 u79 79),(R u98 Z2145 98),Z3758,(R Z665 u79 79)⟩,⟨Z1190,Z2342,(R (R Z3980 u15 15) u79 79),Z1190⟩,⟨(R (R Z1496 u95 95) u125 125),(R u117 Z2739 117),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1979 u47 47) u55 55),(R (R Z3227 u125 125) u128 128),(R Z402 u71 71)⟩,⟨Z795,(R Z2219 u123 123),Z3828,Z795⟩,⟨(R u90 Z1267 90),Z2370,Z4067,(R u90 Z1267 90)⟩,⟨(R u90 Z1539 90),(R u127 Z2840 127),(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R u90 Z497 90),Z2040,Z3542,(R u90 Z497 90)⟩,⟨(R Z827 u79 79),Z2252,Z3906,(R Z827 u79 79)⟩,⟨(R u90 Z1337 90),(R Z2485 u128 128),Z4135,(R u90 Z1337 90)⟩,⟨(R (R Z1657 u95 95) u128 128),(R u61 Z2918 61),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1826 98),Z3003,(R u65 Z117 65)⟩,⟨Z612,(R u109 Z2091 109),Z3661,Z612⟩,⟨Z1129,(R u109 Z2311 109),Z3960,Z1129⟩,⟨(R u90 Z1424 90),Z2679,(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨(R Z244 u71 71),(R u34 Z1910 34),(R u63 (R u61 Z3137 61) 63),(R Z244 u71 71)⟩,⟨Z718,(R u98 Z2154 98),Z3763,Z718⟩,⟨Z1216,(R u109 Z2356 109),Z4041,Z1216⟩,⟨Z1500,(R (R u117 Z2748 117) u125 125),Z1500,Z1500⟩⟩,⟨⟨(R u1 Z421 1),(R Z2010 u71 71),Z3327,(R u1 Z421 1)⟩,⟨Z815,Z2224,Z3848,Z815⟩,⟨Z1274,(R u127 (R u109 Z2411 109) 127),Z4077,Z1274⟩,⟨Z1623,(R u127 Z2849 127),Z1623,Z1623⟩⟩,⟨⟨Z520,Z2045,Z3572,Z520⟩,⟨Z960,Z2257,Z3923,Z960⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4140,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1736 98),Z2946,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),(R u65 Z130 65)⟩,⟨Z617,(R u109 Z2103 109),Z3686,Z617⟩,⟨(R (R Z1179 u71 71) u95 95),(R u109 Z2320 109),(R (R Z3966 u15 15) u79 79),(R (R Z1179 u71 71) u95 95)⟩,⟨(R u90 Z1433 90),(R (R Z2696 u84 84) u114 114),(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1936 98),(R u61 Z3183 61),(R (R Z298 u66 66) u86 86)⟩,⟨Z777,Z2170,Z3774,Z777⟩,⟨(R (R Z1229 u84 84) u86 86),(R u109 Z2361 109),Z4053,(R (R Z1229 u84 84) u86 86)⟩,⟨Z1516,Z2753,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z446 65),Z2016,Z3339,(R u65 Z446 65)⟩,⟨Z819,Z2233,Z3860,Z819⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u127 (R u109 Z2422 109) 127),Z4111,(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R Z1631 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨Z541,Z2052,Z3579,Z541⟩,⟨(R (R Z966 u81 81) u84 84),Z2265,Z3929,(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1391 u123 123),(R (R Z2616 u55 55) u59 59),Z4162,(R Z1391 u123 123)⟩,⟨Z1751,(R (R Z2961 u123 123) u125 125),Z1751,Z1751⟩⟩⟩,⟨⟨⟨Z185,Z1850,Z3117,Z185⟩,⟨(R u109 Z653 109),Z2117,Z3719,(R u109 Z653 109)⟩,⟨Z1184,(R (R u109 Z2327 109) u125 125),(R (R Z3975 u15 15) u79 79),Z1184⟩,⟨Z1479,(R u117 Z2730 117),Z1479,Z1479⟩⟩,⟨⟨Z395,(R u98 Z1943 98),Z3223,Z395⟩,⟨Z791,(R (R Z2196 u47 47) u59 59),Z3792,Z791⟩,⟨(R (R Z1260 u17 17) u26 26),(R u109 Z2365 109),Z4061,(R (R Z1260 u17 17) u26 26)⟩,⟨(R u90 Z1532 90),(R u117 Z2787 117),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R u65 Z452 65),Z2025,Z3496,(R u65 Z452 65)⟩,⟨Z823,Z2240,Z3869,Z823⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z2459 u47 47) u64 64),Z4120,(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z1653 u95 95),(R Z2907 u128 128),(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩,⟨⟨Z548,Z2056,Z3617,Z548⟩,⟨Z1063,Z2271,Z3937,Z1063⟩,⟨Z1399,(R Z2641 u123 123),Z4167,Z1399⟩,⟨Z1782,Z2966,Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1795 u97 97),Z2997,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z588,Z2064,Z3635,Z588⟩,⟨(R u18 Z1081 18),(R u109 Z2306 109),Z3952,(R u18 Z1081 18)⟩,⟨Z1413,Z2652,Z1413,Z1413⟩⟩,⟨⟨(R u65 Z237 65),(R u117 (R u109 Z1892 109) 117),(R Z3123 u128 128),(R u65 Z237 65)⟩,⟨Z701,(R u98 Z2148 98),Z3760,Z701⟩,⟨Z1191,Z2343,Z4022,Z1191⟩,⟨(R (R Z1497 u95 95) u125 125),(R u117 Z2742 117),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z403 u71 71),Z2005,(R u127 Z3260 127),(R Z403 u71 71)⟩,⟨Z796,(R Z2221 u123 123),Z3829,Z796⟩,⟨(R u90 Z1268 90),Z2371,Z4070,(R u90 Z1268 90)⟩,⟨Z1542,(R u127 (R u117 Z2843 117) 127),Z1542,Z1542⟩⟩,⟨⟨(R Z507 u66 66),Z2041,Z3543,(R Z507 u66 66)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2253,Z3914,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨Z1341,(R Z2486 u128 128),Z4137,Z1341⟩,⟨(R u34 Z1723 34),(R u61 Z2919 61),(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1827 98),(R u90 Z3004 90),(R u65 Z118 65)⟩,⟨Z613,Z2094,Z3670,Z613⟩,⟨(R u7 Z1135 7),(R u109 Z2313 109),(R (R Z3963 u15 15) u79 79),(R u7 Z1135 7)⟩,⟨Z1426,Z2681,Z1426,Z1426⟩⟩,⟨⟨Z275,(R u34 Z1911 34),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z275⟩,⟨Z720,(R u98 Z2157 98),Z3764,Z720⟩,⟨Z1217,(R u109 Z2357 109),Z4044,Z1217⟩,⟨Z1503,(R (R u117 Z2750 117) u125 125),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z434 65),Z2011,Z3328,(R u65 Z434 65)⟩,⟨Z816,Z2228,Z3849,Z816⟩,⟨Z1277,(R u127 Z2414 127),Z4105,Z1277⟩,⟨(R (R Z1628 u31 31) u64 64),(R u127 Z2850 127),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨Z522,Z2046,Z3575,Z522⟩,⟨Z961,Z2258,Z3924,Z961⟩,⟨(R (R Z1367 u31 31) u59 59),(R u117 Z2525 117),Z4154,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1739 98),Z2947,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1838 98),(R (R Z3094 u59 59) u64 64),Z172⟩,⟨Z650,Z2106,Z3704,Z650⟩,⟨(R (R Z1180 u71 71) u95 95),(R (R u109 Z2323 109) u125 125),(R (R Z3969 u15 15) u79 79),(R (R Z1180 u71 71) u95 95)⟩,⟨(R u90 Z1436 90),(R (R Z2697 u84 84) u114 114),(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨(R u7 Z310 7),(R u98 Z1937 98),(R u61 Z3184 61),(R u7 Z310 7)⟩,⟨Z788,(R (R Z2191 u47 47) u59 59),Z3784,Z788⟩,⟨(R (R Z1230 u84 84) u86 86),(R u109 Z2362 109),Z4054,(R (R Z1230 u84 84) u86 86)⟩,⟨(R u90 Z1527 90),(R (R Z2778 u50 50) u53 53),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u65 Z447 65),Z2019,Z3439,(R u65 Z447 65)⟩,⟨Z820,Z2235,Z3861,Z820⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2435,Z4112,(R u90 (R u82 Z1322 82) 90)⟩,⟨Z1643,(R (R Z2884 u55 55) u64 64),Z1643,Z1643⟩⟩,⟨⟨Z542,Z2053,Z3613,Z542⟩,⟨(R (R Z967 u81 81) u84 84),Z2266,Z3931,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z4164,(R (R Z1392 u95 95) u123 123)⟩,⟨Z1763,(R Z2963 u125 125),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z1852,(R (R Z3118 u123 123) u128 128),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u109 Z654 109),(R u34 Z2122 34),Z3722,(R u109 Z654 109)⟩,⟨Z1186,(R (R u109 Z2328 109) u125 125),(R (R Z3977 u15 15) u79 79),Z1186⟩,⟨Z1481,(R u117 Z2733 117),Z1481,Z1481⟩⟩,⟨⟨Z399,(R u98 Z1948 98),(R (R Z3224 u125 125) u128 128),Z399⟩,⟨Z792,Z2197,Z3813,Z792⟩,⟨(R u90 Z1262 90),Z2367,Z4062,(R u90 Z1262 90)⟩,⟨(R u90 Z1533 90),Z2793,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨Z455,Z2028,Z3517,Z455⟩,⟨(R Z824 u79 79),Z2241,Z3881,(R Z824 u79 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2460 u47 47) u64 64),Z4121,(R u90 (R u82 Z1329 82) 90)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z2909 u128 128),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z554,Z2057,Z3618,Z554⟩,⟨(R u117 Z1064 117),Z2273,Z3938,(R u117 Z1064 117)⟩,⟨Z1400,(R Z2642 u123 123),Z1400,Z1400⟩,⟨Z1790,Z2977,Z1790,Z1790⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
