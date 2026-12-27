import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2202412 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 15435874405) (lf 141841429446674) (lf 141841429446674)) (lf 32439284424723) (lf 136903762026649) (lf 3260709)) (node (lf 14161191059) (lf 16980091061) (lf 1876195) (lf 3162467)) (node (lf 119857237680274) (lf 1663051) (lf 139104127639757) (lf 1876112)) (node (lf 127004935774343) (lf 120410953392339) (lf 13872528070710125199448) (lf 16912449571))) (node (node (node (lf 110511187370119) (lf 131957099724906) (lf 110511187370119) (lf 110511187370119)) (lf 7852236853) (lf 120960977617050) (lf 3211577)) (node (lf 954862087519248530) (lf 614467) (lf 66528037642343) (lf 3178861)) (node (lf 121508719730829) (lf 1053962173263995018) (lf 132507057856721) (lf 10201374744)) (node (lf 15637749897) (lf 7852433491) (lf 14020102025498824900700) (lf 1687610))) (node (node (lf 112709673787531) (lf 1396146674501828630) (lf 139103053766861) (lf 3227973)) (node (lf 117657878806662) (lf 1468220762355195970) (lf 136905372803241) (lf 3309941)) (node (lf 2214830105) (lf 15906611405) (lf 134156727894226) (lf 10469810204)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 8658034801) (lf 15704342595))) (node (node (lf 936845490254913676) (lf 1116994424494424216) (lf 1585337443484827680) (lf 3424599)) (node (lf 7969822190145161576596) (lf 5973286983) (lf 1062978719843958954) (lf 3408255)) (node (lf 827433) (lf 114912858284177) (lf 136905641320629) (lf 14362632278)) (node (lf 7583703085) (lf 1777753) (lf 3178773) (lf 14362124374)))) (node (node (node (node (lf 1204363) (lf 16108003440) (lf 1204363) (lf 1204363)) (lf 92487031301390908245950482) (lf 1117012018828214424) (lf 3440943)) (node (lf 12013756563) (lf 139100905971869) (lf 1892455) (lf 3408231)) (node (lf 51129237069845) (lf 120410416455883) (lf 132507057627309) (lf 16241524850)) (node (lf 3825541159) (lf 120410819158163) (lf 136905641238745) (lf 1687606))) (node (node (node (lf 110512261243017) (lf 133057014022256) (lf 110512261243017) (lf 110512261243017)) (lf 16443154611) (lf 6241869909) (lf 3391803)) (node (lf 3691192343) (lf 696393) (lf 66527500754985) (lf 3285391)) (node (lf 8117414157133615939724) (lf 7315497035) (lf 132506990739664) (lf 131951596797976)) (node (lf 7181017131) (lf 6241820693) (lf 139104664527069) (lf 1876026))) (node (node (lf 112710479126669) (lf 66524279136309) (lf 139103053652125) (lf 3162439)) (node (lf 84628054252200188107210760) (lf 113812943986823) (lf 8855486620552901755048) (lf 3408249)) (node (lf 10805780625) (lf 114912858300615) (lf 133605831098546) (lf 131951865233436)) (node (lf 11879686285) (lf 1540279456911474710) (lf 3187075) (lf 16912449603))) (node (node (lf 1543675923) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 1269787) (lf 5436416009) (lf 68727060930667) (lf 3539327)) (node (lf 1482915) (lf 941365585509941392) (lf 139104933028053) (lf 1335397)) (node (lf 16174686381) (lf 5973401625) (lf 3490073) (lf 131955757547606)))) (node (node (node (node (lf 10134560903) (lf 16644874360) (lf 10134560903) (lf 10134560903)) (lf 133052988022946) (lf 1558296054712647706) (lf 3211569)) (node (lf 10182981059645553156114) (lf 1548465) (lf 1612345848116068390) (lf 3539303)) (node (lf 86322065875085) (lf 120410282221707) (lf 9298240007367613317292) (lf 10200834072)) (node (lf 7046766601) (lf 1089990970954121427) (lf 136905574121656) (lf 1876022))) (node (node (node (lf 11476770955) (lf 138554706460786) (lf 11476770955) (lf 11476770955)) (lf 12685058197) (lf 8389369941) (lf 3522875)) (node (lf 5838659603) (lf 1745097) (lf 108807751456828358694338600) (lf 3482023)) (node (lf 270363) (lf 7315628109) (lf 1085497268139327664) (lf 10469269532)) (node (lf 128654337392778) (lf 16443416787) (lf 139104597410012) (lf 16241279034))) (node (node (lf 918828892453707914) (lf 11511308765289616048152) (lf 1135028616763637916) (lf 3244363)) (node (lf 101715094462601) (lf 118211393151111) (lf 58830516477995) (lf 3187075)) (node (lf 417827) (lf 13960339654) (lf 66528306159669) (lf 442403)) (node (lf 15906218125) (lf 119311441748119) (lf 3293443) (lf 1876174))) (node (node (lf 3422740499) (lf 1548349) (lf 1053968771944571042) (lf 3318163)) (node (lf 50031738724379) (lf 15638012103) (lf 68727060930637) (lf 1335440)) (node (lf 1482925) (lf 63227757764691) (lf 9298276040563618513108) (lf 15704342563)) (node (lf 132503030800529) (lf 5973286937) (lf 3490077) (lf 14630559834)))) (node (node (node (node (lf 13355901063) (lf 131956831289446) (lf 13355901063) (lf 13355901063)) (lf 4094074931) (lf 121510733439131) (lf 3473719)) (node (lf 99516339658901) (lf 1450145) (lf 127558852821158) (lf 3441003)) (node (lf 103914654638221) (lf 129206509461643) (lf 13577380161132188991568) (lf 10201096216)) (node (lf 11879653513) (lf 1089990970954113170) (lf 2072701) (lf 16241279030))) (node (node (lf 13624500363) (lf 31339772796967) (lf 8389369885) (lf 3350935)) (node (lf 118207768879239) (lf 1876181) (lf 132506789404841) (lf 3424627)) (node (lf 1318945) (lf 13758980237) (lf 1666395641519816754) (lf 10469531676)) (node (lf 4094042157) (lf 14564368533) (lf 3129472) (lf 14362001475))) (node (node (lf 114910844690577) (lf 12416524441) (lf 5973352481) (lf 3293523)) (node (lf 119309428007061) (lf 1035941177416278150) (lf 1630361895557480490) (lf 3416479)) (node (lf 1466531) (lf 7583965257) (lf 112434676543674628493180980) (lf 1335363)) (node (lf 401447) (lf 972895731106496662) (lf 3482023) (lf 16242032754))) (node (node (lf 5570453523) (lf 68723570860077) (lf 827491) (lf 3473761)) (node (lf 50031738707987) (lf 14027399305) (lf 110016824881924623227781164) (lf 1687696)) (node (lf 1368103) (lf 63227757748243) (lf 9298276040562678857908) (lf 16241279011)) (node (lf 32439284441139) (lf 119311441764505) (lf 3490079) (lf 131956025983066))))) (node (node (node (node (node (lf 1138823) (lf 15436914790) (lf 1138823) (lf 1138823)) (lf 63225878470707) (lf 136903761928345) (lf 3309861)) (node (lf 10403111059) (lf 12684992669) (lf 1908965) (lf 3260771)) (node (lf 119857237680266) (lf 58829979623499) (lf 139104127639725) (lf 15436218470)) (node (lf 92370185240710) (lf 133605092925651) (lf 13872528070710125199416) (lf 16912769148))) (node (node (node (lf 92919001391241) (lf 133056611369066) (lf 92919001391241) (lf 92919001391241)) (lf 12416622771) (lf 120960977551514) (lf 3277113)) (node (lf 1237015) (lf 680003) (lf 62129454243913) (lf 3244397)) (node (lf 6936696433977169445004) (lf 1679437) (lf 132507057856689) (lf 15369175064)) (node (lf 8560118009301034123400) (lf 6241853525) (lf 14020102025498824900668) (lf 14362001466))) (node (node (lf 95118293049483) (lf 1396146674501730326) (lf 121510733389981) (lf 3260741)) (node (lf 1253401) (lf 1468229558448218178) (lf 132506789159081) (lf 3342709)) (node (lf 88521223381137) (lf 14832738445) (lf 134156727894194) (lf 15369207836)) (node (lf 11611234445) (lf 1761367) (lf 1056889) (lf 16107044931))) (node (node (lf 936845490254913672) (lf 33539064487979) (lf 12987084339227268874272) (lf 3490135)) (node (lf 7969822186296669536392) (lf 7047028807) (lf 129758144315562) (lf 3441023)) (node (lf 10773348927599370633250) (lf 132505178595473) (lf 139104664576213) (lf 14630469667)) (node (lf 7583703081) (lf 5973401685) (lf 3277077) (lf 15369683030)))) (node (node (node (node (lf 1335435) (lf 16241279077) (lf 1335435) (lf 1335435)) (lf 92487031319405306755432466) (lf 1794139) (lf 3457327)) (node (lf 14161240211) (lf 139100905906333) (lf 57731273482279) (lf 3424615)) (node (lf 51131384569877) (lf 129206509478091) (lf 139104127393965) (lf 16644178040)) (node (lf 3825606697) (lf 133605361377491) (lf 136905641238713) (lf 14362001462))) (node (node (node (lf 900812294115631238) (lf 136355548954736) (lf 900812294115631238) (lf 900812294115631238)) (lf 12685090997) (lf 6241869901) (lf 3440955)) (node (lf 5838675991) (lf 696397) (lf 57731273269289) (lf 3375473)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 132506990739632) (lf 133051108442136)) (node (lf 7181131819) (lf 7852433429) (lf 139104664527037) (lf 15435874362))) (node (node (lf 112711552868493) (lf 66524279136297) (lf 1135028616763703500) (lf 3211591)) (node (lf 84122774184073) (lf 127008023060679) (lf 9150634525732254580904) (lf 3424633)) (node (lf 1335331) (lf 114363102478534) (lf 2007157) (lf 133051376877596)) (node (lf 15906250925) (lf 1540279456911376406) (lf 3195139) (lf 14362984534))) (node (node (lf 1812111379) (lf 1414163272303001626) (lf 106994141352965631956762658) (lf 3490139)) (node (lf 3959660571) (lf 7047028745) (lf 62129722712141) (lf 10201727000)) (node (lf 1417385) (lf 1080978823225868432) (lf 139104933028021) (lf 1876131)) (node (lf 132503030833297) (lf 8120901717) (lf 3522841) (lf 133055269191766)))) (node (node (node (node (lf 11208302727) (lf 16912449637) (lf 11208302727) (lf 11208302727)) (lf 133052920774802) (lf 1558296054712582170) (lf 3309875)) (node (lf 86321931657363) (lf 1548449) (lf 1612345298024710182) (lf 3309929)) (node (lf 103914386186389) (lf 129206375243915) (lf 1974385) (lf 10939990040)) (node (lf 11879653543) (lf 981902380739747986) (lf 136905573990584) (lf 15435874358))) (node (node (node (lf 13624254603) (lf 138555109113976) (lf 13624254603) (lf 13624254603)) (lf 16443220149) (lf 6241820701) (lf 3178813)) (node (lf 47832446984211) (lf 1876169) (lf 108807751488355205353373736) (lf 3506545)) (node (lf 270359) (lf 14027432139) (lf 1990771) (lf 10940022812)) (node (lf 1417261) (lf 14295916693) (lf 139104597409980) (lf 16643981370))) (node (node (lf 97316510998665) (lf 12416622745) (lf 6241853521) (lf 3342667)) (node (lf 119307280507017) (lf 127007486173319) (lf 1630362445917470794) (lf 3219847)) (node (lf 811043) (lf 13893189830) (lf 68727329415253) (lf 1335350)) (node (lf 8707709976289488486540) (lf 119311441649815) (lf 3326211) (lf 15436726374))) (node (node (lf 5570224147) (lf 33539064504349) (lf 1089997568963535010) (lf 3375457)) (node (lf 3959644179) (lf 13490512009) (lf 68727060930605) (lf 1179702)) (node (lf 1876141) (lf 63227623530515) (lf 9298276040563618513076) (lf 15704809578)) (node (lf 16174686353) (lf 8120901657) (lf 3359007) (lf 15369715802)))) (node (node (node (node (lf 13356032135) (lf 133056342933606) (lf 13356032135) (lf 13356032135)) (lf 7852171315) (lf 121510733373595) (lf 3506487)) (node (lf 117108525703317) (lf 12685090993) (lf 127558852591782) (lf 3457387)) (node (lf 103914386137229) (lf 129207314768011) (lf 13577380161132188991536) (lf 13825671192)) (node (lf 15637815465) (lf 1744981) (lf 68727329366109) (lf 16643981366))) (node (node (lf 909820593553113227) (lf 31339772796951) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 83573018345606) (lf 125358554317000) (lf 136904835915977) (lf 3506547)) (node (lf 2214830105) (lf 14832771277) (lf 1666395641519685682) (lf 13825703964)) (node (lf 7315267629) (lf 16443482325) (lf 8658067577) (lf 14630469699))) (node (node (lf 792721505079361672) (lf 16711622825) (lf 1585337443753328720) (lf 3342675)) (node (lf 119309428007049) (lf 1035945575462789254) (lf 130307900334283) (lf 3441021)) (node (lf 1859747) (lf 132505178595533) (lf 112434676557187076642734132) (lf 1687587)) (node (lf 352295) (lf 118761685926038) (lf 3514795) (lf 16644685944))) (node (node (lf 10134659219) (lf 68723570860061) (lf 860261) (lf 3490145)) (node (lf 120407060603027) (lf 15638143177) (lf 139104396091627) (lf 14362476630)) (node (lf 3691323431) (lf 102157552558725185994768402) (lf 2039929) (lf 16241680498)) (node (lf 63225610018867) (lf 136903762043081) (lf 3522847) (lf 133055537627226))))) (node (node (node (node (node (lf 1204359) (lf 15704342629) (lf 1204359) (lf 1204359)) (lf 63225610002451) (lf 1117012018962530504) (lf 3326245)) (node (lf 12013723795) (lf 16980091053) (lf 1941733) (lf 3309923)) (node (lf 119857170497674) (lf 1486237360156401730) (lf 139104396091597) (lf 15704653930)) (node (lf 126455045701766) (lf 118211795902611) (lf 13872528070710125068344) (lf 475190))) (node (node (node (lf 110511187435657) (lf 136355146301546) (lf 110511187435657) (lf 110511187435657)) (lf 12685058227) (lf 120410617757850) (lf 3309881)) (node (lf 1677910035) (lf 811075) (lf 62129454243881) (lf 3309933)) (node (lf 8117288054694580748428) (lf 5436448843) (lf 132507057660081) (lf 126454038577176)) (node (lf 1400875) (lf 7852466261) (lf 14020102025498824769596) (lf 14630469690))) (node (node (lf 112710479093899) (lf 1396146124410372118) (lf 139103053766813) (lf 3293509)) (node (lf 48932092911641) (lf 118211393167559) (lf 136904835670185) (lf 3252619)) (node (lf 10805813401) (lf 15906480269) (lf 134156727763122) (lf 126454307012636)) (node (lf 15906218155) (lf 48934106587159) (lf 1056881) (lf 16241279043))) (node (node (lf 7674638256168252833928) (lf 33539064487963) (lf 1859683) (lf 3211609)) (node (lf 7969822190145161576584) (lf 5973352521) (lf 129207784521898) (lf 3473791)) (node (lf 1384611) (lf 132505178579089) (lf 139104664576181) (lf 14631067738)) (node (lf 1369155862660481064) (lf 5973401673) (lf 3375385) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 16242221170) (lf 1335443) (lf 1335443)) (lf 133602810945683) (lf 51133398278171) (lf 3522863)) (node (lf 14161436819) (lf 1135011022027194524) (lf 1612345848116297798) (lf 3457383)) (node (lf 85837127663781805736280084) (lf 113813212455051) (lf 8855504637150434525356) (lf 16912613500)) (node (lf 7046832169) (lf 133605092909203) (lf 136905641107641) (lf 14630469686))) (node (node (node (lf 900812294652502150) (lf 138554572243056) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416622741) (lf 8389369947) (lf 3473723)) (node (lf 47832447000599) (lf 11953940565911115726914) (lf 66528037642313) (lf 3441009)) (node (lf 8117414157133615890572) (lf 7315529805) (lf 132506990543024) (lf 136349643374616)) (node (lf 129204227498123) (lf 14564368595) (lf 139104664395965) (lf 15704342586))) (node (node (lf 112711552966797) (lf 66524279136281) (lf 995415378645057692) (lf 3342663)) (node (lf 101715094462613) (lf 118210990497927) (lf 9150666052578913616040) (lf 3449251)) (node (lf 319523) (lf 114363102478534) (lf 68727597867123) (lf 136349911810076)) (node (lf 12684992653) (lf 1540278906820018198) (lf 3227907) (lf 14631419994))) (node (node (lf 3422724115) (lf 1414163272302936090) (lf 106994141370980030466244642) (lf 3539291)) (node (lf 6107144219) (lf 14027399367) (lf 62129722712109) (lf 10470162460)) (node (lf 1482921) (lf 1728595) (lf 136905641074869) (lf 15435874339)) (node (lf 11879653521) (lf 5973385241) (lf 3375389) (lf 136353804124246)))) (node (node (node (node (lf 13355786375) (lf 16913309820) (lf 13355786375) (lf 13355786375)) (lf 1482805) (lf 1558295504352788506) (lf 3408183)) (node (lf 117108257235091) (lf 1515697) (lf 128108608643271) (lf 3342697)) (node (lf 103914386186381) (lf 129207314800843) (lf 62129722695761) (lf 10200989720)) (node (lf 12416524455) (lf 1089988771796639890) (lf 1121530463204868280) (lf 15704342582))) (node (node (lf 11476885643) (lf 16443154581) (lf 8389369933) (lf 3277117)) (node (lf 5838921751) (lf 1745101) (lf 136905372803303) (lf 3359091)) (node (lf 221207) (lf 14832738507) (lf 64329148424243) (lf 10469425180)) (node (lf 4094009387) (lf 14832836821) (lf 139104597278908) (lf 16912449594))) (node (node (lf 114910844559501) (lf 16711622837) (lf 6241853473) (lf 3162451)) (node (lf 119309428007063) (lf 127008023044231) (lf 1630362445917470762) (lf 3375485)) (node (lf 1368227) (lf 1712209) (lf 68727597867093) (lf 475171)) (node (lf 3288686631) (lf 118211661586583) (lf 3350935) (lf 15705161834))) (node (node (lf 3422773267) (lf 68723570860085) (lf 1089999767986790562) (lf 3408225)) (node (lf 6107127827) (lf 14564335817) (lf 68726792233005) (lf 1179706)) (node (lf 1876149) (lf 63228026216531) (lf 9150688575524852891828) (lf 16107044899)) (node (lf 1080961228892078224) (lf 103972048106303450790821912) (lf 3408159) (lf 126458467762266)))) (node (node (node (node (lf 84122371432583) (lf 136354877866086) (lf 84122371432583) (lf 84122371432583)) (lf 4094107701) (lf 120960977617098) (lf 3522871)) (node (lf 117110136348821) (lf 103366442483872) (lf 127008761233574) (lf 3506539)) (node (lf 121506572181645) (lf 981897982156300426) (lf 13577380161132188794928) (lf 117657945423896)) (node (lf 12416524425) (lf 5973385299) (lf 68727329366077) (lf 16912449590))) (node (node (lf 86321394720907) (lf 30239992635415) (lf 139103053766869) (lf 3178821)) (node (lf 117657945956498) (lf 1630279) (lf 136904835915945) (lf 3539315)) (node (lf 270365) (lf 15906513101) (lf 1666395090623021106) (lf 117658213859356)) (node (lf 7315365933) (lf 14832803989) (lf 8658067569) (lf 1876035))) (node (node (lf 936836693155217544) (lf 16711622809) (lf 1585337443753328672) (lf 3359063)) (node (lf 6789122479188201341064) (lf 1646665) (lf 129758144512202) (lf 3359103)) (node (lf 368681) (lf 114912858316945) (lf 139104933028083) (lf 1687715)) (node (lf 166029477363750) (lf 118761685827734) (lf 3547567) (lf 16913121404))) (node (node (lf 10403094675) (lf 11658900734476825231388) (lf 893029) (lf 3514795)) (node (lf 120407060603019) (lf 14564270217) (lf 132507057873101) (lf 14630912090)) (node (lf 56628540153895) (lf 102158438002440724053245970) (lf 66528306077785) (lf 16643981347)) (node (lf 63225878454323) (lf 119311441666201) (lf 3178789) (lf 136354072559706))))) (node (node (node (node (node (lf 1335431) (lf 15705350250) (lf 1335431) (lf 1335431)) (lf 63225878437907) (lf 977398781112287384) (lf 3408175)) (node (lf 14161207443) (lf 16980091037) (lf 2007269) (lf 3342691)) (node (lf 1286173) (lf 1486246156249423938) (lf 139104396091565) (lf 16107307120)) (node (lf 1384489) (lf 133605361361107) (lf 13872528070709319761976) (lf 548918))) (node (node (node (lf 110512261177481) (lf 138554169589866) (lf 110512261177481) (lf 110512261177481)) (lf 12148170901) (lf 1810525) (lf 3359035)) (node (lf 30238247673875) (lf 630857) (lf 66527500755017) (lf 3342701)) (node (lf 8117414157133615939732) (lf 6241755211) (lf 132506789224625) (lf 128653061865496)) (node (lf 3959791659) (lf 7852499029) (lf 14020102025498287898684) (lf 827450))) (node (node (lf 95118293082253) (lf 1515577) (lf 139103053717661) (lf 3342661)) (node (lf 84628054252200188107210772) (lf 127007486189767) (lf 9150666052579048063176) (lf 3375481)) (node (lf 10805813393) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 128653330300956)) (node (lf 12685025453) (lf 1540279456911474758) (lf 3162371) (lf 16643981379))) (node (node (lf 1204243) (lf 32439015923739) (lf 63229100089443) (lf 3359067)) (node (lf 7969822190145161560200) (lf 7047094345) (lf 1941613) (lf 3506559)) (node (lf 1417379) (lf 132505178546321) (lf 134706483601589) (lf 1876003)) (node (lf 11879686289) (lf 8120901719) (lf 3424537) (lf 128657222615126)))) (node (node (node (node (lf 89070240874630) (lf 16643981413) (lf 89070240874630) (lf 89070240874630)) (lf 98968060313746) (lf 1558296054712647754) (lf 3178801)) (node (lf 1220629) (lf 1548473) (lf 1612345848116297766) (lf 3506535)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 9298226494919463764140) (lf 85772107743256)) (node (lf 7046897705) (lf 133605361344659) (lf 136905574121688) (lf 827446))) (node (node (node (lf 10403029131) (lf 136355683172466) (lf 10403029131) (lf 10403029131)) (lf 16443187381) (lf 6241869853) (lf 3506491)) (node (lf 3691175955) (lf 1679561) (lf 66528037642281) (lf 3457393)) (node (lf 2214813719) (lf 5436448781) (lf 132506722107568) (lf 138548666662936)) (node (lf 94569476931722) (lf 14832804051) (lf 139104127525053) (lf 16107044922))) (node (node (lf 918828891648401546) (lf 11511025036863824265240) (lf 1135028616763703452) (lf 3162443)) (node (lf 119307280507029) (lf 127008023109831) (lf 1925227) (lf 3506553)) (node (lf 352291) (lf 13960339658) (lf 66528306159701) (lf 138548935098396)) (node (lf 15906349229) (lf 119311441748167) (lf 3260675) (lf 1687653))) (node (node (lf 1812127763) (lf 1414162721943142426) (lf 133606435250403) (lf 3244381)) (node (lf 32437539397651) (lf 14564270279) (lf 68726792478765) (lf 1179683)) (node (lf 1876137) (lf 50033618231379) (lf 139104664330421) (lf 15436374118)) (node (lf 16174686377) (lf 8120901705) (lf 3391773) (lf 138552827412566)))) (node (node (node (node (lf 11208417415) (lf 128658296356966) (lf 11208417415) (lf 11208417415)) (lf 3825639475) (lf 121510733439179) (lf 3424567)) (node (lf 99516339626131) (lf 1515681) (lf 127558852821190) (lf 3391851)) (node (lf 121506572230797) (lf 120410416439435) (lf 62129722695729) (lf 10201022488)) (node (lf 15637749927) (lf 1089990970819895442) (lf 136904768684216) (lf 16107044918))) (node (node (lf 13624369291) (lf 9002857885867424759956) (lf 6241755165) (lf 3309885)) (node (lf 118207768879251) (lf 1876173) (lf 132506789404873) (lf 3391859)) (node (lf 157232310468630) (lf 15906480331) (lf 1666395641519816786) (lf 10469457948)) (node (lf 7315234859) (lf 16443449557) (lf 139104060407996) (lf 1687619))) (node (node (lf 114910844559497) (lf 136901614280857) (lf 6241787937) (lf 3277139)) (node (lf 101715094446217) (lf 963883583378350214) (lf 1630362445917274154) (lf 3391869)) (node (lf 1400995) (lf 7583965261) (lf 68727597867061) (lf 1335354)) (node (lf 401451) (lf 118761685926086) (lf 3449251) (lf 16107815024))) (node (node (lf 5570256915) (lf 33539064438813) (lf 1876069) (lf 3440993)) (node (lf 6107389979) (lf 15638077641) (lf 110016824868412175078228012) (lf 1179715)) (node (lf 1026919682631073954) (lf 50033618214931) (lf 9298262528114529304756) (lf 16107462768)) (node (lf 1466419) (lf 136903762043093) (lf 3440927) (lf 128657491050586)))) (node (node (node (node (lf 92919001325703) (lf 138553901154406) (lf 92919001325703) (lf 92919001325703)) (lf 7852204085) (lf 990912328639266970) (lf 3178809)) (node (lf 954862087250813074) (lf 581699) (lf 1908841) (lf 3539307)) (node (lf 121508719730837) (lf 1053955576194228362) (lf 13577380161131920359472) (lf 119856968712216)) (node (lf 15637881001) (lf 6241820755) (lf 68727329235005) (lf 548922))) (node (node (lf 95117487743115) (lf 1396146674501828646) (lf 121510733455517) (lf 3195205)) (node (lf 117657945956486) (lf 56630687899719) (lf 136905372803273) (lf 3277173)) (node (lf 270361) (lf 14027432077) (lf 134706483716307) (lf 119857237147676)) (node (lf 11879686315) (lf 16443416725) (lf 1056893) (lf 15435874371))) (node (node (lf 936845489248239752) (lf 136901614182553) (lf 1585337443753263136) (lf 3408215)) (node (lf 7969714099905612644488) (lf 5436416071) (lf 129758144512170) (lf 3383707)) (node (lf 434217) (lf 132505178595529) (lf 136905641320661) (lf 14362001443)) (node (lf 1450033) (lf 118211594469526) (lf 3383707) (lf 119861129461846))) (node (node (lf 12013707411) (lf 12685058205) (lf 958565) (lf 3539297)) (node (lf 85772310036618) (lf 15638012041) (lf 132507057873069) (lf 1179749)) (node (lf 6912663591) (lf 102158438020455122562727954) (lf 66528306077753) (lf 16644333688)) (node (lf 63225475784723) (lf 136903762043033) (lf 3195173) (lf 138553095848026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13da41ac38b07ad 0xa94246483788fa 0x54c2474839853e 0xbd415d483b829a) (w 0xd4c176834e907b 0x17ce36f85f2907f 0xd3a420c0f7026d 0x1b34365484386ba)) (q (w 0x1b2c36686ac908b 0x211e17a84088d5b 0xaea424c46f092d 0x1b3433b484b87fa) (w 0x12842c046cb8d96 0x1fd407b87aa909b 0x21462f98672909f 0x214e2ef86dd0b71))) (q (q (w 0x19cc36ec6df0db9 0x118442bc5b910ab 0x189e36f862690b3 0x58c32286710c05) (w 0x1764346485b855a 0x1b1a42ec4930d1b 0x217e2dc86dd8dba 0xc5420e4861909a)) (q (w 0x21961ea835290c7 0xd4a433c1970999 0xccc41e486985a2 0xccc1a8486b86a2) (w 0xd741b082ba90db 0x21c618682ba90df 0x1a8a439c5dd0bf5 0xab427b86410d8a)))) (q (q (q (w 0x21d60bf81dc89ef 0x16e243bc35506a1 0x177437448798dce 0xd422fdc5fb0b72) (w 0xd841a8487b857a 0x21fe437834a90fb 0xd4a440c0b907b9 0xb3c381486b90d6)) (q (w 0x8bc2bc48838df6 0x155c13a85a2910b 0xbd41ee48878b76 0xd6c15d488985da) (w 0x83a445c2ed05b2 0x13ec294488d8446 0x22461438128911f 0x1512449c3ff0b2d))) (q (q (w 0xa1c3da48958aba 0x226625f858e912f 0x39a44dc761001d 0x177c36a489d848e) (w 0x227e33e867a8bbf 0x117a30bc5d70c2d 0x3f400748a190a2 0x1b7c33348a381f6)) (q (w 0x18a2452c6730ccf 0x229e2fa86298db2 0x228e3ab88a30f49 0x3a3b2c765001d) (w 0x1d5c00748a98f06 0x22ae167834a8eaf 0x108a371c6e30b71 0x212a456c4410612))))) (q (q (q (q (w 0x1764305484b87f2 0x22be12382428c17 0x40608180090201 0x40e15d876b001d) (w 0x186a3b5c1f704d5 0x22c62fc82430bb6 0x22ce24284870b61 0x17dc330c6cd0cc1)) (q (w 0x197245bc3cb116b 0x1b7e363865d8dbe 0x30245cc6170bed 0x1d4c00748bb8106) (w 0x18362ee860c8ea7 0x1e6a45ec4410575 0x19ca45fc78b07ce 0x1b6436b465d8cba))) (q (q (w 0x176e2ed85f89183 0x17fa2fcc3ff0b25 0x230e0b186210da6 0x1d863f1876102ed) (w 0x16ca462c63d0559 0x5da463c485090e 0x18123c1c8150f06 0x164a2eac1630baa)) (q (w 0x121c2a146058aba 0x18a430a48c98902 0x150a465c24504d6 0x11bc26f48cd8aba) (w 0x234636c8668919f 0xb3c1a8465f8cbe 0x2356162835091a7 0x163a46bc68b0921)))) (q (q (q (w 0x175c46b48d98aba 0x235e282852c8baf 0x107246dc5c30f35 0x128424848dd862e) (w 0x1d763ae800e91bf 0x2072470c2270141 0x121c2a048e38b86 0x222c29748e58902)) (q (w 0xfe41c283da9117 0x64c0cb852e870b 0x14ac17b84ca91cf 0x3ac3a248e98a5a) (w 0x19f437348eb8f56 0x17142e1882a8dcf 0x120c243859091db 0xbd417d852e91df))) (q (q (w 0x17662ec86ae91e3 0x23ce01b84e308e9 0x23d60e081cf09c5 0x23de242833d0a21) (w 0x23e615882b506d5 0x9b247dc2d306a1 0x98247ec27b0356 0x1ae247fc16b02e2)) (q (w 0x240e31589018d9a 0x14aa482c03100b5 0xb441a8490789ce 0x242e1c083d89213) (w 0x24363c6817f0fe9 0x1adc487c6d90c29 0x177e2ef86b49223 0x1b2235ac4850a1d)))))) (q (q (q (q (q (w 0x1b262c185a11182 0x17f4489c6d10b8d 0x6a448ac1630002 0x245e24f85828353) (w 0x161248cc54f0b09 0x1b6435b491b87e6 0x14e44888240923b 0x247e17e802a9223)) (q (w 0x171e2e485c70001 0x118a2e4c2ed05b5 0x18a4344446387e6 0x248e00c83509243) (w 0x14ea492c54b0b45 0x17241a749278a9a 0x1b6430345c986a6 0x24a60d587b28c0f))) (q (q (w 0x18c2495c35f0575 0x93448d45dd8bba 0x246e0bf84928c63 0x11ce0ad848108e5) (w 0xd4a496c31906a5 0x13ec26f492f862a 0x24ce13885b49263 0x14f249ac4fb0b61)) (q (w 0x10f445e49378406 0x15d249cc41d117b 0x2dc1ec493b876e 0x181c35b43d99096) (w 0x1ade2a585b48c0f 0x16c234dc6b10d35 0x9aa49ec5b70466 0x1b6434b493f8406)))) (q (q (q (w 0xe524a0c6150d2f 0x7b402d49438762 0x251e292850c928b 0x1ae635c86cd0d31) (w 0x14a24a4c5dd04d1 0x1b4432a494b896e 0x193a4a6c63d0cab 0x15343ee464f8da2)) (q (w 0x254618a8424929f 0x169a4a9c5690b69 0x127c2c7495589d2 0x2566163835092af) (w 0x1a2a4adc38b0849 0xb3c1a9468b8d9a 0x257e1da82ba92bb 0x14a4296819b0995))) (q (q (w 0x258e1db82ba92c3 0x10824b2c2d107bd 0xaea4b3c2bb076a 0x243c334496985de) (w 0x25ae1d782ba921f 0x163c2cb822f0aed 0xd261a483d692db 0x13224b7c037069d)) (q (w 0x25c62c78593033e 0x18f2389c713001d 0x18f615680011226 0x244e0fc82011229) (w 0x25ce2d682330af1 0x25d602182830245 0x25b20b2c165001d 0x16da4bbc58f090e))))) (q (q (q (q (w 0xedc2d8497984e2 0x25f61d6841c92f7 0xaea238c48108e1 0xb5a013c16f004e) (w 0xad4228497f85de 0xdc1a9444f889e 0x1ace33e86b288a3 0x22024c0c38b07b5)) (q (w 0xeec2a048819096 0x26161c384211307 0x164a4c3c3150695 0xf6a4c4c58f033e) (w 0x11724c5c3df05de 0x10824c6c13710a2 0x4da4c7c425066a 0x1b642fa49918156))) (q (q (w 0x16e436e85849327 0x11724cac54d0dbb 0x2344370499790ae 0x10b42dc840f1333) (w 0x243c120499b8b7e 0x243e1ba82030822 0x267617b82ed0935 0x9b24cfc46f0a81)) (q (w 0xdc18f49a1914e 0x143a4d1c421083a 0x7bc295450f8682 0x269e27484d2934b) (w 0x26a600a82f30059 0x12d429749ab833a 0x19a64c98668935b 0x264e07b84131082)))) (q (q (q (w 0x26be1bb836f0c79 0x1ac4372c6e50b71 0x19ac33e88788d63 0x214642884609363) (w 0x22da4d9c0eb026d 0x22de4c880ab07d2 0x104a4dac2cf07bd 0xc041a749b7885a)) (q (w 0x174c31c86529373 0x13724ddc001060e 0x26fe18589bd8a02 0x146233dc6b30cf5) (w 0x902359c4a306b2 0x214409b49c19172 0x270e217899690a3 0xf2c2dc86e70cc5))) (q (q (w 0x27162fd88408dcf 0x265a4e3c6e10b71 0x10b44cb49c98872 0x1b5c36c86e09397) (w 0x1b862d086d78b72 0x372323c6470559 0x1b542d149cd803a 0x27462fd8136939f)) (q (w 0x198a4e9c5210b1d 0x2d437346638cfa 0x275e2ee86e893ab 0x18724ecc5b904de) (w 0x904374861d8c76 0x641ed49db8b72 0xd541a549dd87ae 0x278630e824493bf))))))) (q (q (q (q (q (q (w 0xb664ee82d907ad 0x1aba4f1c68b0919 0x1ac628c86af8d62 0x1b024f2c0b5026d) (w 0xab42ac86450ce2 0x27a6250848c93cf 0x12f424c81950b2d 0x190632082ac93d7)) (q (w 0x27b624c801b05ad 0x219c24e49ef892e 0x12d42c74867892e 0x27ce18c834e93e3) (w 0x138a4fac55d0b61 0xd3a4fbc1a50602 0x3dc13749f98616 0x27f607b841293f7))) (q (q (w 0x1072322c6450559 0x8a42bc49ff861e 0x161a500c5410a92 0x6ec27b485f90be) (w 0xc2c1ad834e89ef 0xab2502c2bb1407 0x10042c9494d929a 0x19ae33e866a940f)) (q (w 0x9024ebc9d70b71 0x26c1e04a09816a 0x275e4eb826a9417 0x137c26e80390639) (w 0x16e442a845e863b 0x1042506c42d10ab 0x14aa4ccc5b91332 0xb3c1eb4a0f893e)))) (q (q (q (w 0x238603f88e09423 0x60a238c15b08e1 0x5540c2418382aa 0x15c62438570830b) (w 0x15da2bac4870ae9 0x56c23a4577890e 0x6be0ab81ae88eb 0x15ca109c1590425)) (q (w 0x5641084573890e 0x83e0ac820e8423 0x15e2442c4871109 0x55c0d84579890e) (w 0x1436242850c8363 0x1322263c483098d 0x120c26644c98906 0x14462428510899b))) (q (q (w 0x2232265c4830995 0x121c49d488d82b2 0x25ce1dd89729277 0x1562426c5c11099) (w 0xa84183455988fe 0xc161508304860f 0x12ca258c47b0961 0x11fc2ad44b388f6)) (q (w 0x82e0a8820a8ab7 0x13e2104c1510411 0xa8c1bf44f988fa 0xdee151837a86ff) (w 0xb0a1bec2a306f9 0xa7c16042c3853e 0x11ae0a9846a8583 0x11b2234c15308d1))))) (q (q (q (q (w 0x2dc1c2446d82a6 0x18c62e18630870b 0x26ea4a3c485128d 0x56c47949bb8542) (w 0x6a60a781a891e7 0x24d7c2a3135d 0x174c00045d18ba2 0x172e2e580008ba7)) (q (w 0x22e6c5cd0001 0x17f40b140018b9e 0x17f62ff81628b9f 0x58a2ffc60102c5) (w 0x18fc15641638c06 0xab632182ac8c03 0x17ba2dcc6e90b71 0x1b342f345ef8db2))) (q (q (w 0x17a633e85e88bcf 0x17aa2f8c67d0be1 0x1b4434045eb8c76 0x18ee36886488c07) (w 0x17f22e5c6d30b95 0x1b4c30045fd8da6 0x173636285cc8c03 0x1a0a31fc6c50c81)) (q (w 0x1aa400046418d52 0x17fe35485fe8003 0x1962156c6a90559 0x19c42e846438ce2) (w 0x191633886448ba3 0x3a2e9c6390ba5 0x5a4007415582aa 0x56e0ad800e82d3)))) (q (q (q (w 0x3a0a5c14b001d 0x564007415782ae 0x59e0b3800e82b3 0x3a31cc759001d) (w 0x1dbc00746498ed2 0x19c63bd800e8cb3 0x3a33ec777001d 0x1dfc00746818e66)) (q (w 0x1aa63b9800e8d07 0x5da007c6f1001d 0x2c0bb4007800e 0x3600681768017) (w 0x11a20bbc2a508d5 0xa942364469854a 0x5de23c817688d7 0x11aa234c47908d1))) (q (q (w 0x120423a446b88f2 0x11d6243897288db 0x23ca362c33d128d 0x16fc4e546cd806a) (w 0x1b4e09f88b68da3 0x14ba36cc5bf1419 0x1ad40e5816b0996 0x2c00381588dd3)) (q (w 0x1cce19a834e8de3 0x1d661c9808d0a85 0x25823b4c3410a59 0x12a442d476f8a0a) (w 0x1abc28e4773894e 0x1dee2e886128eef 0x9aa3bfc3110845 0xc241a748b781d6)))))) (q (q (q (q (q (w 0x251e30e824091e7 0x15224b9c3af1305 0x1ad24c1c5430762 0x272e294852f0396) (w 0x28362da81cf0a19 0x2842509c55f13e1 0x174c3434a158706 0xdb42a24a1782ee)) (q (w 0x1dda50dc1f71433 0x14d42d2477789d2 0x28761d885b48a6b 0x139450fc1c50a21) (w 0x1a4e32286929443 0x2742511c3150845 0x216a512c0ab0276 0xb0a42dc4f309e2))) (q (q (w 0x16c2513c5d30c9a 0x28a62b48a0d941a 0x15d2515c36d07b5 0x1f404f4a2d8466) (w 0x16da517c12d0252 0xdf2516c5b1145a 0x112415d494d929a 0xe0c5054a31888e)) (q (w 0x6840724a0b8ac6 0x1a9e2ea86a69467 0x28b44bdc3b512f5 0x147c0c58582946b) (w 0x13a42d04a37895e 0xf5c04383969473 0x28f61658a3b87ba 0x28fe16584b7092d)))) (q (q (q (w 0x125a51ec2b11479 0xb2c1ee4a418596 0xbc417685289487 0x14b417b852a948b) (w 0x29260f9852e948f 0x1372500c46f1401 0x87c2ac4a4b88de 0xe0c2a04a4d8b0e)) (q (w 0x29342c04a4f8ac6 0x29462b28542949b 0x294e07e831b0845 0x10ee31f866f0875) (w 0x14e429b807906f5 0x13f418784dc8cdf 0x295e13f800a94ab 0x146428f833109ed))) (q (q (w 0xaf41ee44f78942 0x296e0f9829c94b3 0x6ba52ec2cb07ad 0x153451c4a5f8382) (w 0x29862a585429473 0x298e24e82f10931 0x11bc52583350639 0x299e16a83dc94cb)) (q (w 0x4da522ca4507ad 0xbec44748a19142 0x13ec5228a6985ea 0xc7429f85b2948b) (w 0x108c045839494d7 0x1514074876a94db 0x196c1bf4a6f8842 0x29c627885188cb7))))) (q (q (q (q (w 0x29ce15784b71395 0x14ea53ac0a31455 0x29e62108a7786da 0x282516c5051459) (w 0x1ee07280e700f6 0xaea53dca750821 0x287a53ec443087e 0x287e26e84e50682)) (q (w 0x60a53fc54b0b21 0x6e24c84970036 0x2a0616583fb07b9 0x1372541c9eb0035) (w 0x12fc15d4a8589fa 0xaea544c96d150f 0x6ba545c3fb07ee 0x12ec24b4a8d806a))) (q (q (w 0x290625d8a40951f 0x2a4624b82ef13dd 0x2a4e20184010575 0x20f61da833b1079) (w 0xaea536ca6d0839 0x165a54ac5b70a02 0x3ec2104a9784ba 0x2a6e14385b69533)) (q (w 0x14da4dec30f1379 0x125a54ec6e31202 0x29ec09b4a9f893e 0x2a8624f849094f7) (w 0x16da551c2330aed 0x5b42bb4aa58516 0x11bc5414aa78992 0x2aae0e785b49553)))) (q (q (q (w 0x2ab61118089041d 0x1072557c0a9026d 0x27d2558c341066e 0x2ac45454ab38882) (w 0xcec15d4ab58716 0x2a2c55a8ab2956f 0x2ad61b682d89567 0x16ca55cc04700b5)) (q (w 0x1d642a04abb8a0e 0x29062378a408eb3 0xd3a55ec2cf10d5 0x13f415d4abf862a) (w 0x2b0e16784969583 0x21aa562c3ad10c5 0xc245364ac7879e 0xa9e15382c29593))) (q (q (w 0x164a565c1c5035d 0x15a44b84acd8ada 0xec415d4acf8562 0x2314327830695a3) (w 0x14f410d855a95a7 0x15a415d4ad58a6e 0x2b6628185b295af 0x2b6e1dd83b110c5)) (q (w 0x2b22514ca290575 0x19ec28e4ac9856a 0x29f4211467b88be 0xb0e16183c695bb) (w 0x13ec534897b0809 0x2b161da8ac495bf 0x1692542c30b1509 0x18043254ae18a9a)))))))) (q (q (q (q (q (q (q (w 0x2b96158844c95c7 0x5f6254817d091d 0xd42573c2870b69 0x77c28d4ae985e2) (w 0xcd44af4aeb893e 0x2bbe2af854095db 0x14a2578c30b1085 0xd6c4954af3866e)) (q (w 0xd7c25f89ca9257 0x12d45544af58576 0x29a44bd82ba9553 0xad4202497b89f6) (w 0x2d44204a69855e 0x1ba619b86e895ef 0x272a57cc225041d 0x1ba44b04af395e6))) (q (q (w 0x2bee25c89a48dd3 0x2bf61a882f11395 0x25aa57fc36306a1 0x1914360496b866a) (w 0x123424f89ca9603 0xd441a782bd0612 0x2c161c78a989607 0xb3c1ee80871421)) (q (w 0x2c263638580960f 0x28b235dc6630d75 0x97c2cb4a2d856a 0xb1c5474b0b897a) (w 0x2c3619e82ba951f 0xf22587c2c906a1 0xdd41e34b1186ea 0x2c5616283d69627)))) (q (q (q (w 0x164258bc56b0b25 0x15ac2d94b19876e 0x2c7614b85969637 0x16d258fc5890b61) (w 0x15942d94b218aca 0x2c962ee826c9647 0x2c9e15d83410a51 0x2c7e2828b1f0a51)) (q (w 0x16ca594c25b0b2d 0xedc2bb4b2b8396 0x66c2664b2d8b22 0x155442d4b2f85f6) (w 0xce40274b318aae 0x2cd607884109667 0x55259bc46f10cd 0x1e5259cc017010e))) (q (q (w 0x139259dc78d062a 0xeb44354b3d88de 0x25941688b3f87ba 0x12b4257885a9683) (w 0x2d0e1a7878890b7 0x174a5a2c363069d 0x111c4a94b4781e6 0x235e1b288d692a7)) (q (w 0x26a44d581a10b2d 0x3400587529357 0x21ac3c44b498f22 0x2d260038b489697) (w 0x2d361db83ad0a81 0xeb41c94b4f88de 0x2d4e19e84e296a3 0x2d56211808b0839))))) (q (q (q (q (w 0x29325abc3330641 0x1e445a44b019602 0x1840cc89a89693 0x9fc5a44b5980ba) (w 0x1f40964b5b8506 0x11bc510407d8252 0xbec15d4a219496 0x11bc5a78a9116bb)) (q (w 0x15f62be85a09523 0x49409381cd009d 0x20c4b78752839b 0x94c12c8b488b43) (w 0x2d8616382ba96bf 0x12725b1c8bd0841 0x80c29c4b6582f2 0x25b4553897096cf))) (q (q (w 0x2a9e2a5859492db 0x2da61eb8b3907b9 0x2ada5b5c08502b1 0x2db62128423075e) (w 0x15045b7c229041d 0x2d5c1a84b718a92 0x13bc2d14b5786a6 0x2dd61c5854896e7)) (q (w 0xe2c2a082290a91 0x2de60da891496ef 0xe2c5bb820f0a91 0x259e4c7896696ef) (w 0x125c24e81970305 0x26d659f89b4832f 0x2b2e2728acb09b9 0x259e1ed898b12cd)))) (q (q (q (w 0x124a59fc2cf0939 0xbb45b64b7b857a 0xaea5b6c353069e 0xb3c0cb4b7d8596) (w 0x16cc1a0844c96ff 0x80c29d4b818b6a 0x2e1647788109707 0x2b8e14f8ae30581)) (q (w 0x14ea5c3c33b06d5 0x18340ee4b89923a 0x2e36101823e9717 0x12042418ac31005) (w 0x26d616789b4971f 0x2452563c3ad158d 0x126a5c8c2a508f2 0xbc41ee4b93859e))) (q (q (w 0x1a5c3444b9585f6 0x29661f08a588d13 0x23525cbc49f0a35 0xe1c5b14b999112) (w 0xd7c57e4b9b8576 0x10f450e8b6295fb 0x12d424c4a1d8562 0x2a0c0ca8b18973b)) (q (w 0x9a258cc4990036 0x2b025cfc1f904ea 0xbbc16d4ac191e2 0x2e8e25f85289743) (w 0x16425d2c88d0b25 0x83c446817516ba 0x15040468ba516bb 0x16ca5d3c55d0a86)))))) (q (q (q (q (q (w 0x2e9a5d4c50115f2 0x2345d48ba5169a 0x2e9e2ae85430a82 0x150c2a0808d16b9) (w 0xcdc2724b5d969a 0xf3c16b4ba989be 0x6bc00189f3032e 0xabc19e84fd0992)) (q (w 0x2ea4107817102da 0xc4c0d742d7811a 0x5c42c882d709ba 0x2d745d4820f111a) (w 0xb5e2a18541011a 0x1925aec0b50791 0x3ac39d4bab8092 0x3ac3a44bad8f42))) (q (q (w 0x10e422e4baf8f5e 0x2ece27f84de9763 0x150404682d71749 0x25242dc42d78a86) (w 0x2c00386709293 0x1c3ab4ba5901a 0x2ed600687a90016 0x2ede20c83af072d)) (q (w 0x2ee62a189831109 0x14ac297833d0d69 0x2ef6237849c9777 0xe4a5dfc46f0931) (w 0x8406f4bc1875e 0x2aae55585b09787 0x2f16216842f0e9d 0x1c7a025c04b00c9)))) (q (q (q (w 0x1cda5e3c7fd07e6 0x13ec2954bc9885e 0x10944c7831e9797 0x95412d8006863f) (w 0x1cfc21c87fe979b 0x253c3ec4bcf978a 0x2f462ae85b2929f 0x1425e9c4670f25)) (q (w 0x2f5602d8063067e 0x28625ebc3410a19 0x2f5c2da4a198a96 0x22f42264bd78b66) (w 0x2f661dd8a310676 0x239a5edc4a10a35 0x130c24c849705da 0x2f7601280de91cf))) (q (q (w 0x64c14e4bdf8292 0x24ac37c4195832a 0x2f8e4c182ba97c3 0x2f662d98bd90b6d) (w 0x1be25f2c4b50a55 0x2ca25f3c36706be 0x9542c94be98982 0x2fb612d859097d7)) (q (w 0x1ac25f7c3670575 0x1332358c5bd09d2 0x6ac26a4bf185f6 0xbec177884897e7) (w 0x5ac266801a97eb 0x2fe601c81ae97ef 0x83a5fdc1930035 0x11bc5d34bfd811a))))) (q (q (q (q (w 0x13f425b82ba97ff 0x300e25d82ba9803 0x30162df85c31065 0x2176233885d0dc9) (w 0x301e1f383e90e59 0x301c3f683f30e39 0x1c6c1f487ca980f 0xf5c17882d89813)) (q (w 0x30361f487269817 0x1472607c3e90e55 0x1764608c51f10b6 0x7e44ed4c138dca) (w 0x2e40724c158492 0x2145b74c17803e 0x2d341c183db0a82 0xedc5604b6f9306))) (q (q (w 0x2b062cb8bbb0b22 0xdd458886bb0a79 0x2bf61578afc9833 0x2aba60dc4c11775) (w 0x343544aaf8276 0x9544038bcd0016 0x22fc22e4bcd84b6 0x120c203858e983b)) (q (w 0x307e15984870572 0x39a610c2f30055 0x308e02480531096 0x6457688bb024d) (w 0x1e241a8834f05de 0x14c61180e701ba 0x172611c79100aa 0x212a612c40505fa)))) (q (q (q (w 0x30943c8883d0e66 0x4b43c8883d076a 0x1682612c29d1846 0x384073801100ae) (w 0x30943998a92984f 0x4b43c88c27107a 0x309614e8c230246 0x30a604c8c278f12)) (q (w 0xa640f381ed1692 0x2d22615c291052a 0x1bca616c1ef03d2 0x4f44e14c2b9856) (w 0x1e2419c834e9387 0x16da617c6f300ba 0x23cc3c44c318a02 0xf844e1878d11e7))) (q (q (w 0x141458d8c2c9387 0x16fc2e2879d0f2e 0x2a4c61587351386 0xd424e1c2910f22) (w 0x30bc3c481ed1352 0x270c615c2990de6 0x22447d8158985f 0x164409382370992)) (q (w 0xcc15d83b70772 0xd3c5a482ef16b2 0x7cc0f381ed06a2 0xa643c886f30f12) (w 0x30bc4e18291052a 0xbbc3c88b4a9867 0x2d2e3c883b50576 0x2d6461ac03300a1))))))) (q (q (q (q (q (q (w 0x1e240f38351069e 0x30bc5a58c330de6 0x1cd24e1c9c30532 0x4b44288b4b81d6) (w 0x1c541dc80ab027e 0x1e5c54982bb0b8a 0x1e240f9805506ba 0xa4414c878b0de6)) (q (w 0x20f41aa83e10f0a 0x30be4e182f50f22 0x30ce379835d0f11 0x1e444e18c2f1516) (w 0x2d240f3836a9387 0x149c61982bb0ada 0x66c2c9879105ee 0x30be14a89c30b2e))) (q (q (w 0x2d2461bc1e70de5 0x6ba61dc56d1873 0x1e243ca84df13e6 0x214c355851b09d2) (w 0x15843ce851108e6 0x1e5c2e28b490ad6 0x30ec15d84bb186e 0x127c2c981df0f22)) (q (w 0x30bc14a85970336 0x15b415d4c379386 0x1e4461b8c2d097e 0xa544e185970b26) (w 0x30b60f986f28adb 0x309405189b30e69 0xa44615878901c2 0x5c40fa82350ada)))) (q (q (q (w 0xa646178c2d0336 0xa544e185930b2e 0x17142fd456d8f0a 0x1cd46138714984b) (w 0x30942b6813d027e 0xa440b8823503ea 0xa6461687970336 0xa544e185930b2e)) (q (w 0x270c2cb819b1872 0x7b45a4456d852a 0xccc5a949c383ce 0x30964e186f296a7) (w 0x28963c58a250e29 0x15c613c0110055 0x1e5a616c0e701c2 0x176437981f31822))) (q (q (w 0x1e1c09f84630cf2 0x118e0ef878f0ea2 0xef42318c2d0e29 0xd5421382b10736) (w 0x39a231c791107a 0x22243c545d98132 0x1e2233cc0a30156 0x118c15d86f306c2)) (q (w 0x5b43cd82950f3a 0x236c14c8c25042a 0x118e19d87910ada 0x3ac3c684450e69) (w 0x39438a4c1181ee 0x19e617c80a30cf2 0x4f438a85d90e69 0xbe433c88a1027e))))) (q (q (q (q (w 0x4f433d467986aa 0x139c29287350f2e 0x304433c8bd91462 0x1e441aa883d08c6) (w 0x1e14148829503be 0x236c2138299184a 0xc045a144638ada 0x19e633986670826)) (q (w 0xf6c3c4896b069d 0x19ee3c881370146 0x19e422e88bf0bf6 0x118c2b688db084e) (w 0x7dc2a582368cf3 0x43413585a5011e 0x9ec2f786291182 0x19d433d8c1c8bdf))) (q (q (w 0x1cd43ce85ef0bea 0x19e43c68a7d117a 0x1e1414882950f22 0x15b446d8427184a) (w 0x2bb45a1467988c6 0x19e623187910cf2 0x117445f88d50f11 0x118c2b688db084e)) (q (w 0x39405587148cf7 0xb1417782f30f16 0x4dc051878906a2 0x19e433d867f10e6) (w 0x118e2318299052a 0x1cd453e88570cf5 0x118c07b80eb0f1a 0x15b446d87850f22)))) (q (q (q (w 0x1c54614873488c7 0x118c09f813d0de6 0xa646128291052a 0x3846118c2688c7) (w 0x5b404c85d9025a 0x27461582ba8cf3 0x18f233dcc250f22 0x27441958359014a)) (q (w 0xe6c09f899710b2 0x4b402482bb014b 0x1bcc0f987970cf6 0x1d443c3879101d2) (w 0x1c541f988db0f1e 0xa541488c250cf2 0x15b43cd829908c6 0xaec02486f28cf3))) (q (q (w 0x19e40938129013a 0x118c61282910f22 0x26420446798532 0x2943cb43b98772) (w 0x308c0f987150812 0x49c09680e90de6 0x1e1c33c83e10772 0xa4414a878f0ea2)) (q (w 0xa6423188db184a 0xf6c51240a58ada 0x29ec59d43b981c2 0x1e241f088bf11fa) (w 0x117431386671686 0x4342fa86750bda 0x1e7421c827b0bde 0xa5404782350b6a)))))) (q (q (q (q (q (w 0x15b446d8c250522 0x118c09e878501d6 0xfcc0708714811f 0x4dc22e80a307c2) (w 0x10e42f785f50cea 0x2d0a2f6c13d01d6 0x16d42b782bb066e 0x23c2f6879d0b6e)) (q (w 0xa543c880a50e6a 0x30943cd87850522 0x15b414c846311b6 0xc541c883b8814b) (w 0xd4428682c505de 0x1bcc5a1878903e6 0xabc0b881370146 0x4f407580a50562))) (q (q (w 0x1e742da85650b6e 0x1e6c61288db0bda 0x118c14c82950ada 0x236c2fd87850522) (w 0x1b4c3c543918ada 0x1e241a882bd058a 0x13c61187150773 0x49c09680e9005e)) (q (w 0xa4414a83910e6a 0xa642318c2502e2 0x2921c8c0a5055e 0x1cd404c87150772) (w 0xee61c88c25011e 0xcc0b48b0f0f11 0x3dc094878d0846 0x1cd404b83b901d2)))) (q (q (q (w 0xa440528391011e 0x118c14c8c250f0a 0x16d42b782ba811f 0x25e0b888f7067a) (w 0x16dc1cd8c130f39 0x1e5c04b82bb11b6 0x1bcc61981f306c2 0x118c04783550f12)) (q (w 0x15b43cd8c25042a 0x1d443c387910522 0x258a047c1df0f1e 0x20f45ec85b5067a) (w 0x95c2ec40a585ea 0xbfc07342579526 0x1b1214cc4cb05f6 0x22c5db43918396))) (q (q (w 0x118e0198b328773 0x1bc2287c4850a1d 0xd7c5d1456d801a 0x17be2dd8ae08bdb) (w 0x1b322fdc5bd12a9 0xfe450546798902 0x1b160a98b908cf7 0x2532366c4851801)) (q (w 0xae456746d38546 0x25361508ad28de3 0x306a4aac2b91439 0x1704430496382d6) (w 0x95e0ba825690c3 0x28da4cac5bb1329 0x11ec42d4a0b8b82 0x287623e8b3090b7))))) (q (q (q (q (w 0x25a3b9c47b0ee5 0x1405f4097890a 0x171435940bd817a 0x19ee223867a817f) (w 0x13da359c5c11471 0x52405e44f78b82 0xdc20d8320944b 0x28e609e874e946f)) (q (w 0x150a53dc7a91769 0x3fa567c9830af2 0x1082569c003000a 0x11bc4f64ae1884e) (w 0x119c24749ed9092 0x2cc618a8b6c961f 0x11aa35ac2af0d69 0x121418e4b338d0e))) (q (q (w 0x2d0e24082b71677 0x2e4624184850a55 0x133235ac6b50995 0x93a5d1c49914c6) (w 0x20ca127c5fd0c42 0x1dfa2fec81f0942 0x182310cb9b117a 0x2fe426e477f808e)) (q (w 0x6fc0d74b9b89be 0x2ed64678a4b0072 0x26ba5dbc29b0b65 0xc5441f49af857e) (w 0x137c5d4851097f3 0x206c250882e9803 0x205c25088249823 0x2c00686829827)))) (q (q (q (w 0x172260dc811000e 0x1fba60ec0030632 0xf6a611c7eb0a9a 0xbfc0164c258762) (w 0x30a61a28050805b 0x1082615c3750a6d 0x153440a4c2d907a 0x2e9240ac811101a)) (q (w 0x3434188a90a9a 0x30be40a80070016 0x1c005800d02b5 0x340aa4c338902) (w 0x15de1d8857682ab 0x2c4261bc54d0f35 0xeec4b64c398156 0x30ee250858292db))) (q (q (w 0x257a61ec38b13b9 0x30fe1ed83df05de 0x31062b483b50b25 0x310e17b82f50b2d) (w 0x14ea164c2c90699 0x142429646bb8d76 0x1ad635a8bba988b 0x17ba570c36d15c1)) (q (w 0x1b5c2f745df8bbe 0x28642d246d78b76 0x19ac36a8a198822 0x902623c87910a6) (w 0x9546194c498406 0x25a25f6c59117da 0x2a0e25a8a831632 0x1c8c005800d0e25))))))))) (q (q (q (q (q (q (q (q (w 0x1aa258cc723000e 0x201c006800b000e 0x3400381569897 0x2c003875c989b) (w 0x1e22627c7d1001a 0x14aa628c7d302fe 0x14ba629c5910b56 0x130462ac597014a)) (q (w 0x315262bc16f03de 0x14b262ac57b170a 0x15a415d850517b2 0x141462082ba98b3) (w 0x12fc62c85b30b6a 0x31062bd8b8518aa 0x31562d985230b21 0x310262cc0eb0e7d))) (q (q (w 0x1ae429c4c5598aa 0x1ae6101846717e6 0x77262dc4b50035 0x119c0bf85390c0e) (w 0x23c1018c5b0cb2 0x7a40d58c3303be 0x55c4988c4b0eae 0x340058007174a)) (q (w 0x121c2ae856b1866 0x7a462b8c550a96 0x127c53f46079882 0x24042478a7f8a72) (w 0x18ac233817f0d1a 0x316c13486590c5a 0x24c462582030356 0x2e940ab8a7b04e2)))) (q (q (q (w 0x1c619856d119a 0x15ec5c2800d0016 0x2d243038281050a 0x2e163038281050a) (w 0x310629c89010bed 0x316262ac55d0b21 0x13046294c5781ee 0x181e3038b8503de)) (q (w 0x14aa5c2c58b0b65 0x250411f4c53852a 0x181a4a0c17f17e6 0x162c2da4c59851e) (w 0x313a62ccc590c0e 0xc8412a825b069e 0x12fc2908c59117a 0x121400584fb0a0a))) (q (q (w 0x181c12a825b0a0e 0x80c233894098b3 0x6c32c8a7b1283 0x312c466867118b2) (w 0x2c2b6800d000e 0x13ec2838b491866 0x954123848509ce 0x1a4a62cc60704b6)) (q (w 0x63425983290742 0x136429e853905c6 0x25040ee848f0926 0x1a3430584670356) (w 0x185448e86190d36 0x12ce0bf8203047e 0x182e25989311799 0x19644668ba514f6))))) (q (q (q (q (w 0x5640ab86490c72 0x2d24123857b0a26 0x181c12a825b1866 0x23343058ba48c73) (w 0x15ec289888d035e 0x96c6198b49048e 0x200c3d4860704aa 0x18e400384770f7a)) (q (w 0x182e303825b04aa 0x12cc5e68bb71795 0x29ec44688cd174a 0x11dc24187bd1006) (w 0x144c305800b090e 0x2d2462c82470af6 0x181c12a825b1866 0x120c14d852a8967))) (q (q (w 0x96c62c84b3001a 0x121c2d9860704aa 0x95462c84b3001a 0x30cc62d860704b6) (w 0xa6e303825504b6 0x181c295858b1575 0x316414d828503d2 0x2d4054871c8537)) (q (w 0x1e140d587948967 0x181e05183da8b17 0x13a305c5c310a9 0x13e0968127005e) (w 0x1cda31cc5c310b1 0x2ac3c5469381da 0x3a259c4b30e2a 0x1c32c49418016)))) (q (q (q (w 0x1966401800b001a 0x135a401c00d1749 0x2ede2738ba58602 0x14ba5c5cb8b0b71) (w 0xe2c4b34bcd86c6 0xbc417d883492cf 0xbb417a883498b3 0x56418b8c0a98bb)) (q (w 0x20d42a28495010a 0x2bb41dd8973187a 0x259c4ad8c590576 0x5661c58421131e) (w 0x90a605c5bd0dc9 0x2de40ee4c5f816a 0x3186123829c96f3 0xf6a631c0eb155d))) (q (q (w 0x8041224c6596d6 0x1442037c06f18cf 0x2e40ab4c69868a 0x12f45944c6b816e) (w 0x31b61db85709653 0x2e325c1c3751705 0x1b1c30e85830916 0x163a637c8530b72)) (q (w 0x2fca638c4870906 0x241074c7389d2 0x179e2f3867698eb 0x31de0e881cb00c1) (w 0x4e41aa80610df5 0x31ee218864498f3 0x160a63ec355157d 0xd5c538459d8b3a)))))) (q (q (q (q (q (w 0x31fe43d849094e3 0x191a640c4350ee5 0x31ea641c4350862 0x1a140bb4c7b886a) (w 0xd5c0db8836990b 0x116a41bc51f0a36 0x9242ea457d8afa 0xc6c44d4c878496)) (q (w 0x12840bf848e9137 0x1fac6118b669913 0x322e34d84d496cf 0x1642646c317069d) (w 0x2db43ef4c8f896a 0x13a46458c0a9923 0x2c9659285b89927 0xc543ef80f7136d))) (q (q (w 0x127c4834c958602 0x325e18584e2920f 0x326627e830f09c5 0x275a64dc3e11425) (w 0xe4a64ec7df01ee 0x286264fc5491306 0x2faa50cc8c111a2 0xb9431e4beb8ac2)) (q (w 0x169419783ab00d2 0x43409b845d08be 0x176c44f86d5021e 0x9ac31786270be2) (w 0x16fc13d80eb0872 0x3dc21688a080d3 0x152c48b410d8b7e 0xcbe04980c0821f)))) (q (q (q (w 0x276a2f8ca471179 0x108c3ef491784ca 0x2cd2650c0e901ee 0xe842ad4ca3885e) (w 0x24740748a78994b 0x29e664e89c713ae 0x327611282290b69 0x16d253bc54b14ed)) (q (w 0x2e1c1a74ca78aba 0xa143b04b87907e 0x32ae2328bf29953 0x233c16b84e71249) (w 0x21245428a82924b 0x1bc4eb4a8388de 0x1be2dc861d0402 0xaea656c49f1799))) (q (q (w 0x32be29688f10682 0x32b2492c46f1249 0x148c00d4cad83e6 0x32ce0f98bcc9963) (w 0x9b407480f71921 0x15546404c918fc6 0x168c2d38887091e 0x1f94273846502fe)) (q (w 0x69c59e84e309ca 0x1ee464a8c91034a 0x1e2c3e585bf0ebe 0x177443c866b0fda) (w 0x1a2c42986d50b72 0x221e3f785bf0dc6 0xaf423289e90fd1 0xd3c1a98acb06c6))))) (q (q (q (q (w 0x32063f286fb183a 0xe4c1d989730255 0xd40188b7116da 0x11bc59e8acb0012) (w 0x32546408cb58fc6 0x1fbc13d873d04e2 0x5ec11f4c818f46 0x32043e54cb78496)) (q (w 0x21e433587ed110e 0x1fbc2df86e30d16 0x9fc56748878f46 0x90c0a38247053a) (w 0x7740ef81350df6 0x32063f2847102fe 0x260c15d892b14e5 0x136427484650fd2))) (q (q (w 0x3244180830909ae 0x1fbc13481f70fc6 0x6ac13680f70fbe 0x3204539c7cb0fce) (w 0x9a407581f70e7a 0x32063f381ab04da 0x173c5f9818d0b39 0x8045dc85c708ca)) (q (w 0xa74123823f03ee 0x9c40d581dd03be 0x8044ec459d84f2 0x5ec2ce4bb981e6) (w 0x171c37d85cf028e 0x9ec13c873d1772 0x1f9c0d58b9f1902 0x1d7c3f087b9110e)))) (q (q (q (w 0x187430687ed0f16 0x214c36385b90bba 0x1fbc2df89c70d2e 0x4d4122459d8f46) (w 0x221c0bd86c4910f 0x2ee44ec826904f2 0x16e42ee861d173e 0x1b5c2138a789903)) (q (w 0x92c05786c494f3 0x18740bf8c6f048a 0x2e32637c2030b72 0x1a1c64385d502f6) (w 0x29e413a8c6f08d2 0x18743af87e1099e 0x80c64081a70b72 0x29e40d587e694f3))) (q (q (w 0x308c5b382031902 0x1b8c480859d0fd6 0x16fc3d1878b0fda 0x32545b6459d8fde) (w 0x1f7c07487e30f96 0x2d9e3f78a7981ee 0x173c235818d091d 0x7742e985c70d0e)) (q (w 0x325465a4c2382fe 0x1f943e58c6f8f46 0x9ec13c873d1846 0x133c5b3826d04e2) (w 0x14cc3af87e10f72 0x183443c866b1772 0x17745cf86e30d16 0x1fbc3c585bf0b72))))))) (q (q (q (q (q (q (w 0x13bc0f24b678f46 0x168c308818b09d2 0x4d42a585cb0486 0x5fc23881dd0a86) (w 0x29cc3f244ef8912 0x9b413481f709de 0x1fbc2df875f0f72 0x97425944ef8fce)) (q (w 0x51c0c5829d0486 0x77c2e386fb0b9e 0x1d7c3f087b903ba 0x5ec48a46118f16) (w 0x9ec13c873d0c22 0x2e7c5b384ef04e2 0x18742ee86d50d2e 0x214c4e38bb90c1a))) (q (q (w 0x1d7c3f087b90b72 0x1fbc2df87a30f16 0x184607985c689df 0x123c24984ab0581) (w 0x1a14325891308d6 0x29e42e885cb04d6 0x24943f2817f00de 0x1e2c3af87e10f72)) (q (w 0x1f9c0d381a50a66 0x177443c866b0356 0x1a2c42986d50b72 0x123a255c5bf0dc6) (w 0x13945bc8465031e 0x31bc64a80af0fca 0x76c3e58245047e 0x9d4131873d03ae)))) (q (q (q (w 0x1a2c255827104f6 0x1b8c335860d0c3a 0x1f843dc88790b72 0x1fbc2df878b0ebe) (w 0x13bc0d587e7034a 0x18442e744ab8f46 0x2e7c443827902f6 0x177430e89d904d2)) (q (w 0x29e449f44ef8b72 0x16e42ee88790cd6 0x80c27781ab0fce 0x1ee43f0875f0b7e) (w 0x2bc428884e2924b 0x91c14e81f303ce 0x1bec5c68c95028e 0x9ec39e81db0f96))) (q (q (w 0x6ac3f3892504e2 0x19ac30e84ef034a 0x1fac10188790b72 0x1ee42df859d0956) (w 0x1fbc3c5875f0fc2 0x2bc2e344ab8f46 0x1bee235848e8b3b 0x24960d3817b1225)) (q (w 0x5f24a4c1ab1291 0x80448985d31666 0x173c301846882fb 0x1f9c0fb894894e7) (w 0x123c2328ba7119a 0x5fc2ae8591093e 0x29e63c586e30d16 0x2cce29c8ca50a79))))) (q (q (q (q (w 0x180c5b3c6c308d2 0x12625dcc5cf0baa 0x43e2378543021e 0xa1c611c0eb0e79) (w 0xa740a28c2298df 0x93438e8c6f1903 0x77c09a8243048e 0x5fc648c26d03ba)) (q (w 0x32540d3817c992b 0x5f63af87e10f72 0x2452648c1ab1921 0x32dc11f81a70492) (w 0x1d7c3f087b904d2 0x80c0be4c9582fe 0x18743458c91192a 0x1b8c03786290c1a))) (q (q (w 0x1be0bf89c70b72 0x32020bec2811951 0x77c1218c6f048e 0x31be13681dd026a) (w 0x1f7c0c0838f1135 0xaec3b0841514c6 0x2cf45d485030602 0x31bc0d28267119e)) (q (w 0xdb42a586310e3a 0x29442a485431306 0x21e433587e303ee 0x1f9c23786e3108a) (w 0x271c314860d1922 0x1bc3f285b90c3a 0x221c4eb41818b86 0x16e430e81810e3b)))) (q (q (q (w 0x26744a541818b86 0x13b42db87e91462 0x1a140bb8bf309ce 0x308c14385d11226) (w 0x2494087826d0fce 0x1ee40fb82010472 0x14cc3af87e30fc2 0x226e0bd81790fca)) (q (w 0x139c24f851b0fd1 0x11bc46784991262 0x1f9c0d281d51297 0x5e444d894904d2) (w 0x18a403787e50302 0x1b8c42289c70d2e 0x6062e188530d56 0x58c23485510a71))) (q (q (w 0x3cc2e8489b8d0a 0x9a465b81a71136 0x1fac101893f1292 0x18a448e861d0302) (w 0x1ee403789c70b72 0x1e2c3d1875f0fc2 0x1be3f685c30956 0x12843f481ef1795)) (q (w 0x13ec5914181893e 0x6043f4817d0ec2 0x1afc2ac41818942 0x161c23583eb0c82) (w 0x19062e1848f0b06 0x6043f481e91795 0x19020c0c49f0942 0x11c2320c8450d16)))))) (q (q (q (q (q (w 0x7dc5e888cd0a06 0x96c11f817d0ec2 0x122453c824704aa 0x1e2c2dc861d02fe) (w 0x80c443893e8d7f 0x18a430e86bf0fd6 0x1e2c0bf89c70b72 0x1afe14d87e90b8a)) (q (w 0x5f453cc4bd17d9 0x31e422d417d850a 0x163c44f83e108ba 0x72c0e884bb0d3a) (w 0x139c28682bb17e6 0x2f442138341075e 0x1514232817d0b6a 0x1fa42e287e3119a))) (q (q (w 0x1f9c2ae87e50536 0x2fcc2738bd08d3b 0x2f2e2ae846502fa 0xac415a89731451) (w 0x12ec45e85b49847 0x22341078c550502 0x1504611808d0eb2 0x9a4316869b1796)) (q (w 0x157414d87e303ee 0x12ac5ff87e70356 0x1f945ff869d0f46 0x1bc3d184ab0d7e) (w 0x16e430e871c8d3b 0x2fb238ec2030b8a 0x1a942818837093e 0x1dc0be85d10b66)))) (q (q (q (w 0x119429c853d0a96 0x17142cc875f0f72 0x5f63f3829b0fd2 0x137c24c84e7172d) (w 0x1c740bc81d502fa 0x1aac3f38269034a 0x25244eb8629123a 0x1fac10189c710a6)) (q (w 0x1e8c35f87e50d3a 0xa6c3f485c50f16 0x321a037c4ab00de 0x98c32081dd0372) (w 0x123c235868703f2 0x7720bec68b02fe 0x5f2320c1b9034e 0x1d7c3f084cf0302))) (q (q (w 0x160a0bec5330b32 0x1a763f685c314c2 0x1ee434e84a91225 0x7dc3f6875f0fc2) (w 0x1ee412589148953 0x12a434ec75f0fc2 0x7e4100817d08e2 0x190442287ed0912)) (q (w 0x60437d417d82fe 0x27620c0c533099e 0x1f9c0d584a9826a 0x91464386870302) (w 0x1a2c320817d047e 0x16e4371860d0c3a 0x1d7c3f087ed0b86 0x96c3b0417d82fe))))) (q (q (q (q (w 0x123c24f8c5504aa 0x6065d3850308ca 0x23342a0817117f9 0x60423886a58a1a) (w 0xd042e286e30d16 0x15745e88ca70fd2 0x12ac3d1817d0536 0x5fc244806f04e2)) (q (w 0x16742e7417d8f16 0x6061228cb70492 0x183430e8641171a 0x1ee43f685c30b72) (w 0x1afe101875f0fc2 0xd64350863b0581 0x1714248851f106e 0x188c05382508df7))) (q (q (w 0x1bec25285ff16f2 0x6ac0eb821d02fe 0x19045c682450952 0x183430e868b0d56) (w 0x17142dc86e310a6 0x1afc2bd829b0fd2 0x5fc0be87eb0406 0x1e8c3af87e10f72)) (q (w 0x1bc25585990f16 0x160c0c68912814f 0x11bc2a1817d8a96 0x21143af87e10f72) (w 0x1e2c0ee81f70dc6 0x1bee3d185b90c1a 0x2fcc273817d0b65 0x1a7437d87e7142e)))) (q (q (q (w 0x7e4100826303ba 0x9c43af87e10f72 0x1b8c42289c70d2e 0x170c2dc860d0c82) (w 0x1f9435f87eb0fda 0x1e8c3c5806f014e 0x60411f417d8956 0x1f843dc864102fa)) (q (w 0x1834037878b0ebe 0x1fb42e185b90c3a 0x285c5f9417d8f46 0x1f9c4898181837a) (w 0x7dc1008239021e 0x1f943af87e10f72 0x43e299817b02f2 0xaec11cc5630b69))) (q (q (w 0x3dc3ef89bd117a 0x98e3f1846f14c6 0x60234ec1350481 0x6063af87b901e6) (w 0x1afe31a80ef04f9 0x1bee2e785ff0b8e 0x1f9c34e82490302 0x1f843dc89d904c6)) (q (w 0x1f9413885990ebe 0x16e430e89c70d2e 0x252c3f341818a66 0x6040d281ab03aa) (w 0x271c34b87e5021e 0x214c35586e3108a 0x12a2087c17b02f2 0x288a0c0c5c30406)))))))) (q (q (q (q (q (q (q (w 0x3dc3ef87cb088a 0x98e07482770e7a 0x3c4077854f06f5 0x11a413e85390a7a) (w 0x17fc32186870c6a 0x3054131889b190e 0x1f842678181122e 0x271c48e85990ebe)) (q (w 0x3be2e1820313b2 0x16e430e81351891 0x28c465041818b86 0x135c39e830114c6) (w 0x1bec3f181bd04ee 0x1f9c23681810492 0x1f843dc89d901de 0x1a5c3f285990ebe))) (q (q (w 0x1fac10185c3138e 0x5e40bd810f03b6 0x1e8c3f685c302fa 0x29c03784ab0f16) (w 0x23345e587e681df 0x7dc10187eb17fe 0x2f2c352410f8f16 0x2f4465387e70682)) (q (w 0x9c43d18bff0aba 0x3bc255829b00de 0x2d9a0bec0a70fca 0x167435041818d0e) (w 0x17540c5818f106e 0x87425481ab0302 0x1ee4320823f048a 0x271c48e875f0fc2)))) (q (q (q (w 0x1aac2dc861d0c1a 0x2d1a0c0c5c510a6 0x12c211fc75f0f72 0x6f428e851b05ce) (w 0x1afc36242638372 0x1b0c59982630bfe 0x245c10e823f0d2a 0x1d7c3f089d9026a)) (q (w 0x1fa42bd85990f16 0x214c355891d0536 0x1f944e38697021e 0x8740398c48847f) (w 0x14ec23486870ba6 0x69c5dc82210a72 0x6040bd823f0356 0x1874087817d0fd6))) (q (q (w 0x271c2dc8697123a 0x1e8c3af87e10f72 0x1f9403785990f16 0x1fa42e280a70af6) (w 0x1be25580ef0536 0x32ba053c4fb0a59 0x3dc50c40ef876a 0xd45b6410f885a)) (q (w 0xc54565817d89ca 0x3dc3b5810e8303 0x180433283f4821f 0x6fc0e584e2847f) (w 0x14bc2848a868397 0xd945f743f58a5a 0x28c2255c3f50953 0x181462a8ca705f6))))) (q (q (q (q (w 0x161c1d285588963 0x1a9c27c43a58b06 0x12dc1b3852e8a9f 0x17fe177849a86cf) (w 0x1362300c56b17ad 0x135a31ac9c70d2e 0x2a3c51446419372 0x1996069805c8c87)) (q (w 0x14aa34ec0470259 0x15343a746a59582 0x82e3bd820a8d4f 0x1afe419842d0ff9) (w 0xf32361c4b91799 0x82a37dc29f0546 0x2792105c15100ea 0x4aa38ec0b51382))) (q (q (w 0x10b42d2412b8062 0x1d7e43989e48e7b 0x1dae3c984b50f2d 0x26323bdc2ff0055) (w 0xbec203478b81da 0x1f2e2c98591076a 0xd8c26081f10a5d 0x20de25a8a828fc7)) (q (w 0x1bca48bc00b1899 0x140464b494b816a 0x19ac1e28410931b 0x1abe357851e9373) (w 0x265c43c89b913a1 0x1e2e217878a9373 0x2744331840d0791 0x2032206c879132e)))) (q (q (q (w 0x20344014a1991ca 0xaec2628c4e9007 0x1c3421686fc898b 0x23861df88e09447) (w 0x191a514c33b06d1 0x26e2530c4370866 0x7dc4eb49b981ee 0x1f34078873a9507)) (q (w 0x2b0625a8596950f 0x1f7e3ef80b50f19 0x104a3bfc1eb0efd 0x271c42a88d1064a) (w 0x11c0944b338856 0x1c006894096cf 0x2e5e114856c9283 0x2ee600180050209))) (q (q (w 0x1e125e5c3630efd 0x9402e4bed81ee 0x3056024812497df 0x4925b3c28b16cd) (w 0x49a611c43f0136 0x1d72626c0990512 0x2092637c0fd01f6 0x12e429749299252)) (q (w 0x1b0e0f886c298f3 0x275a640c01701c9 0x8c06e4c918406 0x1f5427487d6992b) (w 0x1c0068680992f 0x26c0704ca18016 0x3433e44018802 0x14f2652c00b000e)))))) (q (q (q (q (q (w 0x2eea654c20306ea 0x1fda657c52b039e 0x9f265ac827085a 0x230c1284cb9936e) (w 0x32ee2b085909187 0x32f60fb8c8713b5 0xf2a65fc3710c79 0x9ba4d7c3c9135e)) (q (w 0x27ea481c53d1206 0x4bc20849fb8356 0x245a097c3751622 0x330e0cd8cc1837e) (w 0x2c3a662c13d0e6d 0xa6c4124cc782fe 0x1be2664c8271042 0x7a46194ccb83e6))) (q (q (w 0xa141408c32999b 0x334609e86ec999f 0x334e0b8828117ad 0x327a66ac1831745) (w 0x16fc4164c9f8ada 0x6ac4104cd78b8a 0x4f44d94cd98f5e 0x33762428b9a99b7)) (q (w 0x103266fc5c50e0d 0x327a206c3e90156 0x1d9264fc00d1866 0x3386006800b000e) (w 0x1c3e09f813d0e1d 0x3292671c4fb15f5 0x2eb44e84ca59012 0x1c6c1f987da99cb)))) (q (q (q (w 0x1ff407b87b299cf 0x1fce3f98ce099d3 0x2502670c3f30f65 0x338438b49418e02) (w 0x1cec21c87dc99c3 0x79c0f98ca499d7 0x339e673845c99db 0x1cea677c13f0dd5)) (q (w 0xa72678c71b0282 0x200a679c14703ce 0x14542c04cf584fe 0x33de37188450dc2) (w 0x33e6141827f0fe5 0x2c0267dc56d1199 0x13ec5cd4b01874e 0x33fe47b84e299fb))) (q (q (w 0x34063d088410f99 0x1b4a679c28319e5 0x117403c83ed07e2 0x234433989fb0822) (w 0x17d42f983250c52 0x4fc4208993021a 0x1ffa03cc0f7085a 0x1bd24c9c7b501ee)) (q (w 0x340e09b86fd01ee 0x1be2682c2b50811 0xa0c52b4d0786a2 0x107e07e841e9a13) (w 0x203c41980690e99 0x1a63d987c70efa 0x1f1e3da81ab104d 0x552685c2cf07b9))))) (q (q (q (q (w 0x2f5a0aac00b000e 0xa1456c4b2b9656 0x2f5e250885e95b3 0x15d25e4cbc90f49) (w 0x49a49dc93b184a 0x12e45dd4c25828e 0x116a686c16b03de 0x33de43c889f19ee)) (q (w 0x1b1c1ab83591601 0x214c31c899710c2 0xf4c4bf46398942 0x342414e497f8032) (w 0x8c4a24b01828a 0x1abe25086ae9a1f 0x34464d988410e7d 0x3282689c4e90dc1))) (q (q (w 0x287c5364ca18e86 0x1fa250fc2b5061e 0x1f9a68ac72907d2 0xfa43d14c0d981a) (w 0xdc2e44d178e2e 0x28de19a8a369a33 0x30a2016c1a10059 0x7446344c2983a2)) (q (w 0x566241815898d3 0x29c2676c1ed19d9 0x17045ed4a718b7a 0x23a65c888e897b7) (w 0x153a492c1511249 0x2e44445454f88fa 0x5760ae82629117 0xfd2131c1511225)))) (q (q (q (w 0x5cc25543f582e6 0x244e2df89968957 0x15f2352cb910d49 0x2afc581457d8b86) (w 0x1cf62df873c9607 0x3ba3bbc5bd0eed 0x7ac25540ef9722 0x12ae09e878a83d7)) (q (w 0x43a3c5ca55143d 0x71448b410f8b7e 0x287e1dc8c3e838b 0x26ca68dc0eb0de9) (w 0x9fc14e413b8276 0x1bee37d87b89a3b 0x1ab65ed86ad1099 0x23a23d1c3e70f45))) (q (q (w 0xf9c3f746b58d6a 0x347e32682c08fdf 0x199c1358a1b1669 0xe2c20e46278c4e) (w 0x22de13d88b69437 0x28aa52eca5d0575 0x6ac4ec4a2b87c2 0x12142b685429a43)) (q (w 0x348e56c85b31866 0x1d863b083e71835 0x1fa641583e70fd1 0xa723d1c7a30f65) (w 0x55c6004d2583da 0x18c08c805e9803 0x349e1dd85448233 0x2872694c039069d))))))) (q (q (q (q (q (q (w 0x21845ed851f06b2 0x1aac25088391076 0x147e371868b10a6 0x18a41cc3610699) (w 0x22b415d419d833a 0x50c06e483b858a 0xe0c2a24d2b8126 0x34be0a181229a5b)) (q (w 0x372698c4450841 0x104248fc0e1123e 0x21e433589971456 0x181a515c9d10146) (w 0x54c29e460787c2 0x1dbc15d4d3382a2 0x277e18089de8edf 0x34d615a835b0edd))) (q (q (w 0x33f269bc2df0921 0x17c267ec9310382 0x24ac1a845f18b5e 0x34ee495834a9a73) (w 0x34f6044808b0a91 0x1dca69fc9730895 0x155422d89b7064a 0x217c33988d10aae)) (q (w 0x10b442989c70dba 0x32fe1bc8cbe8ee7 0x11ca646c3631919 0xc544978acb05a6) (w 0x5cc66e4d418006 0x158c6964cdd8902 0xd261a4841c9a5b 0x2bca6a1c3110839)))) (q (q (q (w 0x14a2374c6e90906 0x2cfa579c483090a 0xb3c5838b6902b6 0x268e6a189a2960f) (w 0x350e39d88b70f41 0x2c1a4a3c9470d3d 0x351648488ab0632 0x25c26a3c1e9122d)) (q (w 0x59c600496d92da 0xd3c00183209803 0x352e543826c9a93 0x142600c15b1801) (w 0x72602e80630392 0x1e125becb7d1069 0x23f63ca873511fa 0x258a57acaf315e9))) (q (q (w 0x316c25a84990326 0x316e19083528327 0x27a6a6c2ed07ad 0x31a42714d4f8102) (w 0x16ec2de882a98d3 0x354e07b84109aa3 0x28aa6aac8410cd2 0x2a0c6234a2b81ee)) (q (w 0x2cee2408b3a9507 0x311e15782b10895 0x34fa4d8c9b11aa5 0x34fe532846f0682) (w 0x271c4688ab51aa5 0x1da619d8768956b 0xeec2a281f71a41 0x7cc3b4844b075e))))) (q (q (q (q (w 0x355e07b87d50df2 0x356619d834112c1 0x355a6adcccb0ed1 0x72c3b44d5d8b7e) (w 0x109c55a4d5f866a 0x35746b0cd3f188e 0x35763ee87cd0b7e 0x1502472c8e514b9)) (q (w 0x152c6a9836d1956 0x234464b87d50dc2 0x109c6a889c70d2e 0x83a52ec7cd1aba) (w 0x358452e4cab871a 0x339a52ecd5d1aa2 0x1f32673c71b027e 0x2144464a5d94ba))) (q (q (w 0x25c663889709aa3 0x1502087c629021d 0x1e26aec58f092a 0x1f5438d87890152) (w 0x164c12e80798f9e 0x33cc37c4d618a66 0x313c03c825d1ac7 0x14cc1e18d610ac2)) (q (w 0x297469f844f1652 0x150c12a8caa80f3 0x2ad252ec5930a82 0x16fc2138079188e) (w 0x32f203cc7dd0f9a 0x231432385450b3a 0x152c2aa836d06b2 0x9e467b8d5308b6)))) (q (q (q (w 0x2a0c3eb88d1113e 0x3dc6ab89c710f2 0x1edc3ad87db0f12 0xed422583230f9e) (w 0x109c03c83e10b7e 0x2a43c44ab58f9a 0x117433f8873026e 0x109c38d813f01ee)) (q (w 0x1f341ff85bf07c2 0x1f5a55ac079156a 0xa740ef81f30a3e 0x1be43b982470496) (w 0x1edc541827104f2 0x1f4c3c480f70eb6 0x30140a287cd0fb6 0x265a28fc3e10812))) (q (q (w 0xffc2df871b027e 0x34fc28f842707c2 0x1e41da844f188e 0x1e63ee8ab5084e) (w 0x6a166c2cd1101 0x113e240816f0906 0x147e3e68ca30e75 0xf6c5b880850a91)) (q (w 0x220647284710ee7 0x1cec36980731365 0x2ccc172839d0f9e 0x227c6a9845f08ba) (w 0x271c43c88d10bb6 0x22c409b46d381ee 0x24c05b80de9163 0x2ad627d8a469507)))))) (q (q (q (q (q (w 0x11bc1a08a4f0899 0xabc5724c4794ca 0x35641d7844c95cb 0x19ac28f4cab85b2) (w 0x14cc369451f90f2 0x170c3ed46d38f9a 0x83c140829c997b 0x11346968385111a)) (q (w 0x334438781f30ed2 0xf0c65e86d30272 0x9ba369c079084e 0x2dc1074cf7914e) (w 0x1f5a69fc3db0a8a 0x2ea6abc7db0b82 0x27742a28d3f010a 0x26c43e64d3f87b6))) (q (q (w 0x355e1b68d571363 0x11c269fccd31a7e 0xac4157854111ca 0x109c3698d3e91cb) (w 0x32f44d84d3f80f2 0x23941b684271363 0xa1c2d984851462 0x306a472cd3f00f2)) (q (w 0x7bc0f48d3f8b86 0x121c6ad82ba9ac3 0x2b9403c88e50ac6 0x1cec09e8ce49ab7) (w 0x35961ed80a311da 0x23b46b2836d0a3d 0x170c4944d5b9ab6 0x35962e187fc9253)))) (q (q (q (w 0x109c440836d1361 0x1e46ad84490ac6 0x2d0c655488191ca 0x239627d8a6515ca) (w 0x298c1ee8017032d 0x147a4d8c46f0596 0x311c16c836d11da 0x1e444088e515ca)) (q (w 0x29ac52282ba8a3f 0x348a472c4fb1676 0x29160ba816f090e 0x1f6c3eb89e90fa5) (w 0xaf423286e30d16 0x239447683d70ee6 0xa1c52282bb1362 0x1e428f8449088e))) (q (q (w 0x22342ec49b19102 0x355c4d849e9841e 0x1124223828711ca 0x1e444084270a3e) (w 0xaec1d783d68a3f 0x11c41a084bb092a 0x30cc6678ad917a2 0x163c4c48a5d04aa)) (q (w 0x147c2ae860518e2 0x7a4296451f80f2 0x265c09e873a9103 0xf8421386d311da) (w 0x292467746d38a3e 0x211c1f08427132e 0x32f41da840905f6 0x231c224884b0a3e))))) (q (q (q (q (w 0x147c3698079050e 0x21e444f8ce68813 0x231c425840911da 0x109c3698449050e) (w 0x352a204c0790a3e 0x11740d5867f0bba 0x1f5a369c7d519e2 0x1b4e36988478b8a)) (q (w 0x1b4a472ca7908e1 0xffc1f084270536 0x15741da8b8104e2 0x1b4e28f840900f2) (w 0x26c65188287118d 0x10241fd80790da6 0x189c39d46d38a3e 0x211c22e4627950e))) (q (q (w 0xa6c31386730e1e 0x9c41ff855d07c2 0xed42138b810f9a 0x147c20480790aba) (w 0x112459d8a308c4f 0x10241fd86d30c4e 0x1bca03cc0790a3e 0x147e381840982fe)) (q (w 0x1f72313c3af1a4d 0x325c26a46d38b7e 0x1e82522c7dd0faa 0x5fc3cb407980f2) (w 0x21cc34f4a499032 0x29960f78d4694bb 0x1be2535cc3319f5 0x253c3ed4a8780b6)))) (q (q (q (w 0x20a414d8830929f 0x2b32572c5c50b7e 0x2cb45f44acd84aa 0xa6c0b684c104b6) (w 0x2cee4f08690965b 0xc4c1a3803109c5 0xfd60f483f49687 0x11c245ac8b50799)) (q (w 0xd3c37c4c4789fe 0x4dc4208692992f 0x32ae18488aa8d27 0x492673c0d700b5) (w 0x29d420a4cf1807a 0xfb41f8864699f7 0xcc428e43ed968e 0xd5c33986ab08be))) (q (q (w 0x164c25f8ad08663 0x2e5426443f18b2e 0xe7c03b863c95a3 0x7760c481dc80ef) (w 0x1ae1d4806b0c79 0x116a1d4c03f03a5 0x215e2e183e710ae 0x9fc08a89451005)) (q (w 0x6345c54b958506 0x21340d5849104a2 0xe741d089bb0582 0x195c1be82ab0552) (w 0x172c00086250c96 0x90c10081f90ba2 0x257440d817f048a 0x1b1c34684130fb2)))))))))) (q (q (q (q (w 0x1b941e1866b0c3a 0x266443c85b910a6 0x1de43e287991176 0xaa62e280e90146) (w 0x16c67981ed1005 0xaae06580cd0132 0xaa413f84270259 0x7cc0f688291006)) (q (w 0xaa639582ab03ce 0x16c01180d11601 0xdc3d887fb0552 0x2034001803d01fa) (w 0x200a154c7090e56 0x7b4073837d84a6 0x16c096883d03ce 0x348e40682ab00ba))) (q (q (w 0x139c24d86ad1035 0x152c1db8571146a 0xf845978213046e 0x94c12b80e7105e) (w 0x7cc0f688291006 0x1240238b9503be 0x45e3a58111022e 0xa7412bc25906f9)) (q (w 0x2e546918047022e 0x19c400b80110032 0x1c2439580830552 0x6dc13141178e96) (w 0x2304135826d0b4e 0x116c33f86750bba 0x10843fd80f7085a 0xbd420283ad0553)))) (q (q (q (w 0xd5407383e11526 0x4405c879900c6 0x16fc3e2880b101a 0xf84154879886fb) (w 0x18c073808706aa 0x16fc1be80230ce2 0x4844018831030e 0x9c413f811b050e)) (q (w 0x1f14405829d0f62 0x11c12b8049007a 0xdf61a887d88553 0xdf233ac0850425) (w 0x30941da82bb05de 0x200c04c827f0bb2 0xaa40f6805500a6 0x2034023804904ae))) (q (q (w 0x343c40142a98e96 0xaac091828304fe 0x39a154c74b0552 0xaa2155c125107a) (w 0x4f43958709022e 0x1faa08bc139027e 0xcec15d888910ae 0x35c417806506aa)) (q (w 0x48c12e8427077a 0x11c1418cf30252 0x1f621bec80d03ce 0x19417a82bb06ba) (w 0x200c0f6802301ca 0x95c406809b0132 0x6ad86fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(13,127558852821160),(19,954875282531164297),(22,128103306305670),(37,62871706577759590912499848),(39,544755279439118145865691332752),(52,9298275991627162337312),(53,247616118186611489771324923925),(55,1753174),(59,247616118444883924502450552859),(60,1094496220117393614),(61,534854176828936409132123234440),(62,8117414157133615882380),(71,1450038),(75,72544293924475519219761333),(82,1139536064614637756),(83,1139543212648169648),(94,14362542231),(95,1657386792527913033),(119,1085489020795486384),(128,14631010459),(129,7822338331537795268742),(134,4612095889977903415318),(135,15385679000908801212475),(139,133051041333281),(140,7674696811760307019912),(149,66497856824778177679360139),(151,856757874586225719177231654945),(157,1288061930967343126),(165,80273610948643),(170,1026919682631073959),(171,94018043199622),(172,1094502817254269082),(173,124804368777350),(174,911232676960712175905661231149),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(187,194621209362531),(190,71032804635591001771688075),(192,1058471271926030543),(193,11275657350),(194,15436406918),(201,9298280541963685781730),(202,103365435777184),(203,127008761233542),(206,7674678797362602967185),(212,32342455320772237928497170),(215,11544125578),(216,15704875146),(226,1067478468093370536),(228,62871669612204502599942280),(229,129206173704365),(230,544755278406032920444406988938),(238,1360118426768850985),(245,1121528812594897041),(260,11289920813158069854226),(261,4206154918270511505435),(263,12081062034),(264,16241819827),(265,16241811602),(284,1139544311153205436),(287,2434136767347830231678982132613144),(295,247605237042488134778759692312),(299,1089972826193207410),(305,30225580726326077036003368),(332,614088687900872197106937569428),(333,16980582641),(339,179227241062471),(340,599211341729194946686553571356),(341,37887237359087562859652910133361606792),(342,14794739153262386675778),(352,179226167279687),(353,103375185313602399407587400),(356,936862535504175239),(358,8412683683695116361863),(363,1121530463943221474),(364,8486475169637500305608),(386,181425459003467),(387,181426532745291),(398,8707921672962785788108),(399,8634062630277010899082),(407,7895913612811959443590),(408,15200693639616548700192),(420,66499000725604620499034319),(435,1085494517279621265),(445,12470404365078758055954),(446,4908771499700122740033127017750642),(447,12470512453668838203410),(450,118211795427475),(456,130307833077937),(466,7627107077052457967525339045756980),(468,71333560125763489681776779),(476,133055739748507),(492,68916704763853643288092819),(502,247614909260764849696095297561),(504,75264524628593670587252920),(506,1121528812595183789),(512,75263491412736369298186390),(516,9664520231),(518,576510785921220633),(527,8117553796212875042955),(541,2515266406971510306941989988876316),(551,1892581),(552,113812742299787),(561,111611974123661),(564,194620672491619),(565,194621209395299),(566,16242262243),(568,15705358563),(569,16242229475),(570,136355885326525),(596,1085492868750647441),(597,576510785988304918),(600,76473745663674069051441309),(601,14362542103),(610,616564567905782103045137924268),(611,1117024664621465800),(612,1080992019110232232),(613,1117020816129196200),(614,1117024664621220008),(631,2596457944502815885660049914544162),(635,4103505916690493054526937070523963172245274690),(636,13429788193594314162220),(646,1080994218401956012),(647,1135037413930541228),(648,1135039063399170220),(655,15436218407),(666,940873120095320660024565923891),(679,307042983687456028022492430370),(684,13724936101522781667380),(685,13724936103172250435636),(694,1026919683100868776),(696,1135043461982863572),(697,1135043461982863540),(698,1117027414004367540),(699,1135041812513841332),(700,1135043461982617780),(702,940940819941246109653683372112),(709,15703916587),(718,1751936542622105623),(720,7674777865008324853814),(732,3539072),(739,213859441066002),(740,1035945575932575878),(741,216058464321554),(742,218257487577106),(743,14315123789751604543522),(744,222655534088210),(745,224854557343762),(746,15089887040847405711394),(747,1896072624640409638),(748,65288783476248604570755208),(749,3514655),(750,3547451),(751,13688047119174080364604),(755,2892057),(756,3514649),(757,3547417),(758,1121528814205788361),(759,14020088512500852293692),(760,76473450448211049077776560),(761,3383583),(764,1121530462063755417),(765,14020088508102268911676),(766,9298276032309361516649),(767,1044962121707233446),(768,76473745650166568704188588),(769,3187043),(770,1139547611231617208),(771,118211593576471),(773,66526628151328),(774,3547439),(776,1751936542890541083),(779,3449143),(782,3547447),(784,76473524235186243129000075),(787,133605495578802),(788,3416379),(792,1693419988129865753),(794,576519582752784426),(796,21270163250965454835942612282177503264),(797,3187015),(798,30226244885683271100547090),(799,14647165200672710262850),(800,13356379571894910541866),(801,42041886280971223287371155933668958412),(802,14942313105852063088706),(803,15052993570294320398402),(804,80273610948709),(807,3187019),(810,3187027),(812,1035926881885814886),(813,15053056623988175429650),(814,2892119),(815,2842967),(816,3449175),(817,3514711),(818,65591900280288359054712972),(819,3383643),(820,2842911),(821,3514715),(823,916177787583101432530488442964),(824,1089951383434608754),(826,16241811607),(828,1090000867430719627),(829,9335146994218279608473),(830,1080944184179867760),(832,702641815480746012),(833,1116972981198831736),(836,2974055),(837,3449191),(838,3481959),(841,1288115261442097174),(843,3416427),(845,3481963),(846,66497856833787026402869393),(850,76171514199765411257778348),(851,9297861641219789971484),(852,1053922586415644778),(854,40212392446790011047651873097813950578),(855,4722911480553876881456),(856,563012083009781840),(857,114852565094406983399596124),(858,623996742093032377854448730280),(859,139102986403957),(860,35063092006408789804146743),(861,1544798451580682290),(863,1135043460169924701),(865,1085494517682217105),(866,445884953365118994),(868,316950433453554850310979813432),(869,3088737),(870,8892398125847945208020),(872,68725584363552),(873,16913121409),(875,563016481593065532),(876,68725584298016),(878,576527280542253112),(879,3088727),(880,576529479565672540),(881,3440768),(882,3473536),(883,576509136654090262),(884,623996742093032377856596467912),(888,9335174029561080512725),(893,188030850195478),(903,10470228001),(905,684627416971264024),(910,3209985700644520198170),(921,121509995208909),(926,1711436585662898236),(937,80273610948662),(939,80273610948666),(940,9003105606939157643476),(942,113259496685702),(943,1950106471098482714),(944,9150548929847785488473),(946,981864992377716826),(948,132505983885488),(949,1121524407836917814),(951,626472622171585122908642083016),(953,1094498968762245330),(955,563012083009585200),(957,1049431081818857606),(959,8892267487368991449233),(961,1135006073687965820),(965,76171255918323485374070989),(977,136353803870266),(995,138554169589803),(997,9187577548526832779416),(1007,119861129461783),(1009,1121528812259319953),(1012,1117024663345430617),(1015,1135024762164027481),(1017,981883686357368922),(1025,1089970077414260850),(1034,1135043461781430389),(1050,1094495120471548102),(1051,75264598474127207284113615),(1052,932356187030601873),(1053,626466576730762747728709083290),(1054,125359158403281),(1055,13893189833),(1056,1288079525166710806),(1057,113813212446865),(1058,3449209),(1059,16107815041),(1060,1094503917638443206),(1061,1026940026482163865),(1062,13872496542763753201752),(1063,126458467762203),(1064,4722762843619466625046),(1065,3383424),(1066,70374918848544),(1067,66526628208720),(1068,70374650413088),(1069,2535600816102142132265419658395682),(1070,4722884455657577693222),(1071,576527279736946744),(1072,544999334170386520),(1073,1058466873409683663),(1074,968389932254576791),(1075,74962256293719262832951494),(1076,118211393175687),(1077,1026940026280861894),(1078,113813212455110),(1079,1026937277300465809),(1080,8412670174545636294795),(1081,3547423),(1082,1360143716006101034),(1083,13893156945),(1084,3506304),(1085,13960339527),(1086,113812943978641),(1087,8412670174545569169553),(1088,132506990543021),(1089,932354533937168470),(1090,1135043461982617785),(1091,1396146124410372123),(1092,118211527385238),(1093,72846340956976084891861126),(1094,12416606354),(1095,1139543212648366288),(1096,9335043381186522202252),(1097,1121523864993988761),(1098,1139547611231568050),(1099,103914385932346),(1100,1121530463808848073),(1101,549957784193497929607120731413282958934050),(1102,7969714099905478328377),(1103,3514721),(1104,4722780858017976107030),(1105,707150362641645626),(1106,2892123),(1107,2580767),(1108,1134987379708313724),(1109,1040449725382910154),(1110,1139531116141191322),(1111,1396217593001721878),(1112,2066283055127843782678),(1113,16980418780),(1114,1292580927314640918),(1115,1414199006430904349),(1116,2547999),(1117,117658147283078),(1118,1139536064883155144),(1119,136353803870262),(1120,3416445),(1121,297135834677144667480610062360),(1122,14315123807345938333762),(1123,16980418748),(1124,16309330098),(1125,18136064257745605194104854),(1126,1139547611231699122),(1127,1094504467595583658),(1128,3416411),(1129,127008023118031),(1130,118211460325577),(1131,1139543210634641553),(1132,1139547611231748312),(1133,16644055094),(1134,990912328639307915),(1135,13208413754460270542886),(1136,134702188167317),(1137,136354877939814),(1138,9187577555674530676905),(1139,1085494518957547689),(1140,9150670557827942449320),(1141,126454307012635),(1142,16644964481),(1143,16711983288),(1144,132505715417264),(1145,120410483564598),(1146,129206173802669),(1147,1135039063399211180),(1148,131955691233424),(1149,127007553347719),(1150,11585609206372699127834),(1151,136351858401432),(1152,3449203),(1153,34760233245086644238106650),(1154,6494024117452704669832),(1155,132502963200105),(1156,118211460325511),(1157,8080646800016091431062),(1158,126458467663911),(1159,2332704912893443004169322554933270),(1160,35063091961344752762634262),(1161,68725651472416),(1162,30225580694794831592177682),(1163,1026919682631098536),(1164,113643749955256794804297784),(1165,1612345298024710199),(1166,3416435),(1167,455612715245090992391564951686),(1168,2941243),(1169,114363102060679),(1170,30225580726326077035995175),(1171,13651153631026661179442),(1172,136355146375211),(1173,1085492868750647503),(1174,129206509420683),(1175,129207314800838),(1176,1139543212648317098),(1177,139104597278781),(1178,1139544862318485724),(1179,13651108582383788974135),(1180,9335079442422691348680),(1181,9150688575523980214422),(1182,139104060407989),(1183,11585073225236054728730),(1184,98967590600848),(1185,1103514963975757970),(1186,761196307687768200),(1187,1634837454752464918),(1188,576519580202524722),(1189,9664389143),(1190,3911160149773751246920),(1191,1135043461781241973),(1192,1058466323049865370),(1193,1139547609218121885),(1194,1139531116543705242),(1195,136905573990505),(1196,127007553347785),(1197,1094495120404332698),(1198,127008023109834),(1199,1026942225639637192),(1200,74962293209726508034818248),(1201,9298280541963685331113),(1202,968389382498336903),(1203,8966144560948835467414),(1204,1026940026280837319),(1205,1026942225236975816),(1206,5111783787408652626005326196048072),(1207,114363102093451),(1208,9187577558973267247304),(1209,133605831188693),(1210,6383294111765882896523),(1211,9298280542513307254996),(1212,139104060407869),(1213,9335137998015148269772),(1214,990912329109119178),(1215,119310837670039),(1216,1094495120471548054),(1217,133605831123122),(1218,1094498968963555482),(1219,1058466322915647686),(1220,136905573990569),(1221,118211594494102),(1222,1139539912234213546),(1223,120410617782426),(1224,1288077324331466777),(1225,138553095847963),(1226,563016481593032760),(1227,70374918914080),(1228,576511335945879578),(1229,68725584314442),(1230,127007620407462),(1231,1099011915513651410),(1232,1292566082363932698),(1233,8634067138824709456011),(1234,132506990739625),(1235,13356005721448725102666),(1236,109412682498185),(1237,1121515067826962569),(1238,1121528813870252208),(1239,6936839130323467267478334730420246),(1240,139103053611165),(1241,1288061931168702486),(1242,1040456872678252694),(1243,1558314196654440474),(1244,4722780864068981317664),(1245,477423346976571410),(1246,1139539913509396685),(1247,1139539913509298381),(1248,1292563883072307222),(1249,98967925956662),(1250,576510784042172438),(1251,3408000),(1252,576529477686001693),(1253,9298244509318241714380),(1254,55616491349509745386070151),(1255,15200693646216236204092),(1256,70370891874326),(1257,9187577559523492823249),(1258,576509136654090295),(1259,576493741612089370),(1260,576493191252230170),(1261,576491542320398358),(1262,118761685926023),(1263,113812741693515),(1264,1950088878576943126),(1265,1896072624640639046),(1266,1288077325875019802),(1267,2515308503280075497729613917339700),(1268,65288598914230625764524168),(1269,1121523315976634537),(1270,73450914556265487358607560),(1271,8560329705974331457736),(1272,1121530463808970968),(1273,129206576603275),(1274,1139547611231781084),(1275,129758143275051),(1276,129206576603341),(1277,1414189112973811762),(1278,1558296054712582203),(1279,1058466873409683661),(1280,623996742166823858302160109778),(1281,132506923425997),(1282,8892389114798990287048),(1283,1121530461929537689),(1284,1396163716999209010),(1285,113652604392412726822567977),(1286,9335151511563212128460),(1287,132506990280809),(1288,1040450275608510671),(1289,9187573055923462799573),(1290,8966158070098450620623),(1291,4206317070398024597522),(1292,15369650290),(1293,1094495670428688586),(1294,2535600817311215543840439949131810),(1295,73148424797396405465604246),(1296,76171292834334579537576138),(1297,138553096011869),(1298,117658549936273),(1299,3763460089247011454994),(1300,995410430440046736),(1301,7932676463031052886048),(1302,9335169527061703000269),(1303,544757697290793403921059741836),(1304,1139536064882999453),(1305,70427898814747242860322966),(1306,9335169527061367455961),(1307,128657693171867),(1308,138548935098401),(1309,8929206035155875692742),(1310,8929264583050610270409),(1311,1085494518957662409),(1312,9187573052624927908041),(1313,1040450275608436886),(1314,109417084915129657179521066),(1315,132506990485680),(1316,131956831289383),(1317,1094504467595583690),(1318,7627107077052457967525339046019156),(1319,1139544311555875029),(1320,1139544311555596466),(1321,1058466873409249419),(1322,1085496717980950733),(1323,8412566572510404124811),(1324,118207567044679),(1325,1085470876638642321),(1326,2973983),(1327,12684976266),(1328,15052993575241854238749),(1329,127008761258150),(1330,1085492866602901675),(1331,1040450275608019079),(1332,136354006221005),(1333,76473745663674068514472104),(1334,8929215044004330766538),(1335,777500098112323837167787278395),(1336,1657393389933232205),(1337,262474119626695491017844785186),(1338,118761684885527),(1339,1666466566462398514),(1340,9187577554025263235241),(1341,98967590600762),(1342,1026942225773822109),(1343,111834825621627466419028018),(1344,1121523315238314134),(1345,65289927079803932852248712),(1346,1085496717980852429),(1347,927838291000131720),(1348,623997044361412293759726158028),(1349,1121521666105204940),(1350,11544125595),(1351,1121523315976560841),(1352,601709892008019875145216278732),(1353,1121521666105114777),(1354,76473229087281614337671356),(1355,136904768684185),(1356,990912328638898323),(1357,139104060407965),(1358,576524531696156754),(1359,127008761233513),(1360,1612416766616059942),(1361,1135041812513849533),(1362,1139540462862180509),(1363,1121523865061097589),(1364,9187573055923731357912),(1365,139104597278893),(1366,12416606363),(1367,1288059731944095769),(1368,130306826453197),(1369,76473745663674071132086487),(1370,1139543212648112304),(1371,1026942225304133832),(1372,6494033124652764766344),(1373,1139544862318100653),(1374,8523422702080295076047),(1375,129207314809039),(1376,1121528813870317752),(1377,1044962122311327951),(1378,1058466323519676623),(1379,1026940026482221263),(1380,8929215044004330725581),(1381,129207784521866),(1382,136903694917813),(1383,9298276039463032750258),(1384,8855486620552029077654),(1385,10470252679),(1386,921139219441970303187357958226),(1387,9335174032309725266120),(1388,139104597401773),(1389,1103511116020621519),(1390,8412701696994047139994),(1391,9335169526511544508630),(1392,120406858768467),(1393,3689736170494453416007),(1394,136905439060082),(1395,139104597278877),(1396,128107064975561),(1397,13577853074278777233516),(1398,1026942225639629000),(1399,1121529913046376658),(1400,129206509478033),(1401,16175112400),(1402,623997044324487271618285527244),(1403,10551947485560669921312),(1404,12685041810),(1405,132506990731433),(1406,1135039612953682121),(1407,132505044304017),(1408,68915560912578892004532363),(1409,886441239347285044675279118434),(1410,1094495670428213395),(1411,8523368657784717525126),(1412,15200693644017212915800),(1413,1121523315305160857),(1414,1067478470241165512),(1415,13208386729564038815782),(1416,12618090910408166268950),(1417,12618090910408166268998),(1418,972895731106570441),(1419,1139547609419415733),(1420,810742502202212376),(1421,1139547610761625781),(1422,136904768684193),(1423,76473745654662473696542925),(1424,1139544311153000629),(1425,1139544312226742453),(1426,576493741612023834),(1427,72846340947973834312122568),(1428,136904701575337),(1429,9335151511563211866289),(1430,136905439977641),(1432,1058471271456170138),(1433,576510785250131994),(1434,12765561280206010277917),(1435,614091710584585833374241325254),(1436,116009685147786),(1437,1616822506151526422),(1438,1094503917571096746),(1439,1040455773166624934),(1440,1026938926433222791),(1441,8707921669663579807883),(1442,132505044336785),(1443,1842008535437951003),(1444,98967590600758),(1445,85765866831899),(1446,133605831155925),(1447,1094503917571219669),(1448,981904030141407378),(1449,129206643695786),(1450,120960977551507),(1451,1053962173465280650),(1452,7674741838960152158348),(1453,103915124400182),(1454,1540279456911474743),(1455,101716369547318),(1456,8523422699330979070151),(1457,9335079442422691332250),(1458,127008761233447),(1459,76472675437228434505547921),(1460,972895730300936330),(1461,98416425255046),(1462,1026941125456904346),(1463,133605831139541),(1464,133605831098514),(1465,114852675792886373519163437),(1466,1094498968963571890),(1467,1094498968963571858),(1468,50180385245267462592258009073000398866),(1469,1612398074918617126),(1470,601708682971479263127449272524),(1471,1040455773166624902),(1472,9335151499467107565724),(1473,111829918476942290041921591),(1474,9335174027362258354361),(1475,1080985420496978064),(1476,1878064824006098994),(1477,70371965747238),(1478,11437499272096421175334),(1479,125908511481958),(1480,16175112368),(1481,1044962121573064870),(1483,1103507265045233832),(1484,118211393167510),(1485,129758144512172),(1486,1121528813870399654),(1487,11585118260682304167978),(1488,1035947225669755014),(1489,9150666051479267508390),(1490,1630414672786972714),(1491,1139547611231772898),(1492,129207784546474),(1493,62871706577752443885592712),(1494,13825703963),(1495,131951865233435),(1496,12987084357369210339357),(1497,1085496717980573866),(1498,1094504467595583665),(1499,1630433370859986986),(1500,14631002247),(1501,9298244509318241452204),(1502,1094503917571063974),(1503,1094503917638443174),(1504,995415378779332754),(1505,65289410570967669760229511),(1506,138548934844507),(1507,1117012564556595289),(1508,119857237172282),(1509,8892262983769364078737),(1510,1085495067438088337),(1511,138553096110173),(1512,1139547611231781052),(1513,1035891143395270710),(1514,53199082463666751790989448),(1515,4722911480553876947000),(1516,9335115476167445512380),(1517,13577348635934797389872),(1518,65289410570967669760229521),(1519,7969898747490334834833),(1520,1085492868750647440),(1521,8966144564796388343986),(1522,1121528814205984944),(1523,16174948553),(1524,136905372663977),(1525,136905506881717),(1526,6107349019),(1527,7674750846159474008204),(1528,1117024664621359272),(1529,1630362445917470779),(1530,1094503917571219657),(1531,9150666051479267770541),(1532,129207314800841),(1533,1044962122311016615),(1534,14161445043),(1535,1139547611231772903),(1536,9298240006262598221958),(1537,9187528014429429596364),(1538,16913465473),(1539,136353804386393),(1540,117661569843289),(1541,28455182449),(1542,1053959970750283865),(1543,1089954680358510679),(1544,9150675058121249792105),(1545,9150639029324163661929),(1546,66498483964537087903039633),(1547,65289927187896921448718471),(1548,34760233285634986286137366),(1549,1116991675178483832),(1550,1058472370632253579),(1551,136904567341208),(1552,896308694488260742),(1553,66196547657538609962229900),(1554,8117414155484147122321),(1555,900812294585450633),(1556,130302598029450),(1557,13651113095330339184727),(1558,8412701705241055862938),(1559,76171477310752275358351477),(1560,1139539913106628796),(1561,124806650757288),(1562,918845935957803149),(1563,1116961434917298230),(1564,12618090910408166268953),(1565,113643749955257346237980728),(1566,1094495120471548039),(1567,8412710711340798935190),(1568,1292596872448065586),(1569,136903225057464),(1570,1085481873164337325),(1571,1085497817761079469),(1572,11437499272096421175318),(1573,1053941280395296874),(1574,76472675473257231524511897),(1575,113261778665640),(1576,15436726311),(1577,132506990739641),(1578,1139547611231748280),(1579,119857236893723),(1580,1094502817254269129),(1581,8634058125027982229642),(1582,1094495120404390089),(1583,1396163716999208998),(1584,103365905481785),(1585,1288061932712206361),(1586,7969961829223145488518),(1587,11437247068317056942099),(1588,9298240006266356580493),(1589,968367938397724810),(1590,1135043461982863577),(1591,986401578629161094),(1592,16711983320),(1593,13356005721448725102651),(1594,12081062027),(1595,1067467472507240593),(1596,1085494517749383337),(1597,14942425704639981224002),(1598,129207314800721),(1599,13208805619304965660710),(1600,65288783413198209518993543),(1601,15053106169082238533698),(1602,222109000056931),(1603,123617129618052973334986786),(1604,13208413754460270772279),(1605,1914089222441812010),(1606,1085487920612253835),(1607,1121530463808970936),(1608,4722884429816101527578),(1609,563012083009732650),(1610,55616823422429918951276689),(1611,13960298640),(1612,1085496717511073962),(1613,9187573055923462774873),(1614,139102986346675),(1615,73450656238788712510881960),(1616,810742502202245148),(1617,1558295504352665629),(1618,1080962878159519856),(1619,1139547611231649980),(1620,111829881506892948957519927),(1621,8523382168583667310797),(1622,132505043869801),(1623,9298244509318241558704),(1624,8892398123648451748008),(1625,132506722099345),(1626,1135035763588415581),(1627,1396182408629731369),(1628,7018496128474099116123375454617626),(1629,1121529913448792245),(1630,16644685953),(1631,284756435391235138336974192674),(1632,1026919682966642856),(1633,1049464069583937707),(1634,10469457953),(1635,13208386729564038815799),(1636,1053910490579599466),(1637,16174923953),(1638,1085492316847087784),(1639,139103456174248),(1640,10470162465),(1641,1139544862251368629),(1642,9150666051479267508358),(1643,16913399937),(1644,131957099724843),(1645,157234122432534),(1646,1925349),(1647,16107307137),(1648,136349643120698),(1649,1139543212648358057),(1650,927827293735485462),(1651,55919313131750608111542412),(1652,136354072559643),(1653,138552290803805),(1654,98967925956720),(1655,10201727009),(1656,66496823744058005491163275),(1657,101166680875153),(1658,8929075406574271570034),(1659,1292565532004139034),(1660,981888633891168346),(1661,104580053358429218768371735),(1662,1139543212648317117),(1663,76171182131337843545833642),(1664,1288149354020077590),(1665,1288149349859328022),(1666,1117012018358452376),(1667,13960265872),(1668,1026924630164873355),(1669,1040450275608486038),(1670,1135039612953878697),(1671,761196308224680076),(1672,10552519480646496944150),(1673,4722929496602325114972),(1674,1080981568514555993),(1675,117657945448506),(1676,8486466158036507517062),(1677,9663914011),(1678,828761849050955933),(1679,224306144018503),(1680,576519580135342106),(1682,846777896358117521),(1684,114363102224523),(1685,55616380669045303061651592),(1686,1139544310817661106),(1687,56825306493165181198278796),(1688,1139531116342124698),(1689,203417369329699),(1690,626472622171585122908306514120),(1691,13208337187767570735142),(1692,1085492868750631110),(1693,8892357580805170086086),(1694,133605830647955),(1695,1116991675178483841),(1696,1090000317138460807),(1697,1414243543162003506),(1698,8671010164919097753807),(1700,8634058125577939419271),(1702,972895731106586825),(1703,954879131560116373),(1704,12416606359),(1705,1558296054712647739),(1706,3394610782212584636438),(1708,74962293182703810289180872),(1710,75264635376620353927921863),(1711,1085496717645291693),(1712,1117025210820075649),(1713,113262047109277),(1714,136354072633434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2202412,get4 s2202412 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2202412 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x374091802319e9 0x1ab61be82570d5a 0x46c597cd251005 0x200a5cac2570132) (w 0x37401180531a3a 0xdf412b86ad172a 0x4f4384874b06fb 0x372356c1170272)) (q (w 0x454088829d00a6 0x37c41e80648223 0x1841aa8856972b 0x2e5406d83db0fd6) (w 0x203409684270772 0x33cc12e882f19ce 0x339e0f380470506 0x9fc0898c951005))) (q (q (w 0xd3c3ec4c9584ae 0x4b4012805715da 0x200c04c80dd01c2 0x44464a829d03da) (w 0x1c243a58ce704ae 0x45c09c880d027a 0x4fc39541118d5a 0x15409641118222)) (q (w 0x95e0b684cc822f 0x264405580770791 0xf341f1837e8157 0x26cc3d8437f8796) (w 0x1ab405a87988d5b 0x4441a882c50fd6 0x1c241b084450e96 0x261a356c80d117a)))) (q (q (q (w 0x10324c8c2f505de 0x2b94417440d8b8a 0x6e42ea4ae58b86 0x339e1ba8998992b) (w 0x33d610180eb0e39 0x105268ec22b0b69 0xcc61446698cd2 0x2812691c34f00be)) (q (w 0x34a401d45ed8bda 0x2a2c6a48ba0940b 0x6dc1364d2586a2 0x80c12241b7837a) (w 0x2a962838aa4837b 0x39c0728017065d 0x97c01188930346 0x1e920f8c4c103e2))) (q (q (w 0x2f62197cd110d26 0xc62d469389f6 0x1374199831c9a4f 0x357c0e085b69a8f) (w 0x39a498c5071262 0xafc2464d49812a 0x355e33183cc9a97 0x13625c4cb89138d)) (q (w 0x14b26adc14f02a6 0x10b422e4d6786c6 0x1241b280649ad3 0x32ee12a8cba9ad7) (w 0x13a42de8853139d 0x35b65498604939f 0x2d826b7c3b10841 0x21bc1a783510612))))) (q (q (q (q (w 0x35c61b0895896c3 0xe4a300c1710c01 0x10661d784190116 0x212423782ed17c5) (w 0x1cc1ce863c97c7 0x21e43358b33166a 0x265c17280eb13a2 0xc94182463d90aa)) (q (w 0xf8c1f28646864b 0x35d62a686e09ae7 0xd3c1a882ef15d9 0x2c4c3ef83ca9aef) (w 0x1fe407b87ae9af3 0x73c2d7850e9af7 0x16be4f085b88a1f 0x22da4ecc20313b1))) (q (q (w 0xd243fd48a7914e 0x20c44b683b10db2 0x21bc54586f112e2 0x20341aa835d06c2) (w 0x3dc67d43498222 0x52401648b79082 0x25b65e6805f00c2 0xb441a7803303e6)) (q (w 0xb403149e186a2 0x14415d8147070a 0x359c4b6833703a2 0x203433881f30a5e) (w 0xd4416282d1069e 0x10bc515402d93c2 0x4440a3874b0b8a 0x77c2e28b8a80a3)))) (q (q (q (w 0x1e640bf805100c2 0xcc41187fb0356 0x1ec41a789f3062e 0x20a41a882cf1036) (w 0xa54031496d805a 0xe142cb8b1d1356 0x2d624d5c2bb1516 0x1fec02888b707fe)) (q (w 0x127c4d583090672 0x21cc46f8491105e 0x1b8c2dc88d10d16 0xaf4180880d138e) (w 0xb444b686710f62 0xb4414879902fe 0x206c088834f058a 0x20a42e28351059e))) (q (q (w 0x146384802d805a 0xf342e9839d0cb5 0x275457b80b501e6 0x1984439879913ca) (w 0x1de43e286e30b72 0xd4415e87b10222 0x1b8a028c0510fd6 0x127c40d817f0bae)) (q (w 0x303c12e8a971582 0x20ba2ebc79907c2 0x175e57285d707ce 0x17a2f6c4fd0bd9) (w 0x9e15d802705ea 0x196e2db81c109bd 0x1faa338c1d10b6d 0x22de0888a2b1372)))))) (q (q (q (q (q (w 0x1fea4b6c9b50fd5 0x203407480f71662 0x28c05a896c9357 0xcf456b496d901a) (w 0x16dc2da8c4313c3 0x16d214bc293052e 0x1caa4f0c5b713c2 0x318c0d080a301ca)) (q (w 0x165c3a5880319b6 0xa3c14382850502 0xd843844a2b8f32 0xf8414b8a2b13c2) (w 0xd5442a8461084e 0x19cc3ec8111101a 0x2b942dc887310a6 0x96c63b8802852f))) (q (q (w 0xa7457585969007 0x139c57287091006 0x1cac1ab80aa9007 0x100c42c89970fd6) (w 0x202c3e283e11516 0x21cc088880d0ef2 0xabc43c86630b72 0x318c3a540ab85ba)) (q (w 0x1c240a481470e56 0x16dc2da856b1006 0xa4c51548038f32 0x2bc2e942939006) (w 0x2cba401ccdb14c2 0xaec2b5858d0a16 0x51c4a985b70b6a 0xd64401874b050e)))) (q (q (q (w 0x2ac42c89970e12 0x202c3e2829307c2 0x1e64088880d0ef2 0x16e443988530d56) (w 0x1fea055c29715ca 0xa4e21388b70d5a 0x124431c82e10581 0x206c608864d02fe)) (q (w 0x2d43f589b50ba6 0x1f1466d80a3015e 0x44440687791016 0x1a2c2dc88730fb2) (w 0x25a14bc82f0dc6 0x1fac028893b1112 0x4444e889e50146 0x1d2c14385b50b6e))) (q (q (w 0xa4c3cc80ab052e 0x2b9441485b910e6 0x25e41887b10fb2 0x25c07482a906f9) (w 0x18c439581450e12 0x1b1c14385b50a96 0xa5c3a5882f10a6 0x16e443982930156)) (q (w 0x2b9441488310fb2 0x2e9204bc7b10f32 0x208c5b681ab09d2 0x3a407b89ab0ff6) (w 0x1ac423540ab901a 0x1a140bf848f06aa 0x206c02883491822 0x2bc4b687eb0ba2))))) (q (q (q (q (w 0x1c2405589d113ca 0x21cc34b868b012e 0x20a42dc89c70dc6 0x1e6408887790f8a) (w 0x14657287b10fb2 0x1fac15e85d713a9 0x1c241b1802d06a2 0x14457287d90f32)) (q (w 0x14618a817c805b 0x2f7204bc0a91389 0x66c44740ab8286 0xabc1664111814e) (w 0x29c55a869282fb 0x38417e895e814f 0x16408b429381ba 0x15a44b4859680b3))) (q (q (w 0x52403241178b22 0x3be41e80ee852f 0x1c92154c6bb0791 0x2b841e442c1827e) (w 0xb363718661132e 0xe5a170c3391869 0x68403d43498762 0x175e0c786c486fb)) (q (w 0x193665e829b0da5 0x316a349c42d1371 0x12a45f046ad856a 0xedc47884068d63) (w 0xf2a35dcc8f1582 0x3462384c3e9015a 0x21b41a9472b8006 0x1de62ae8b2a8e97)))) (q (q (q (w 0xaea3ccc8a71365 0x16fc38647b18e96 0x1f662e1870a8f8b 0x21323f5c4411591) (w 0x21bc1a847fb87ce 0x20361f3845c9007 0x2d8a40dc3e708c1 0x287a411c2b10702)) (q (w 0x12140e248298882 0x158c1c38544838b 0x7b412c829c890b 0x21b62ae85409063) (w 0x2ec2418c1491061 0x1104516488f8b7e 0x22de2df8d68914f 0xcc246ec8dd1345))) (q (q (w 0x2e4407743318b8a 0xae615c882281df 0x2f62411caf312c1 0x26f43c548f1918e) (w 0x24ee1578d588f17 0x27222dec5bd1a25 0x170435749538b7e 0x7c60a181f08d5f)) (q (w 0x1da4b4c5050b6d 0x5bc01340778546 0x25b61e18d78804f 0x5f24d1c2a3197d) (w 0x17045eb417d8566 0xade15b893a8567 0x10322ddc5bb1ae9 0x94c003440d827e))))))) (q (q (q (q (q (q (w 0xd045e8493b84b2 0x23ec3a949ab8b6a 0x278643789089393 0xb3c0018abd16d1) (w 0xd3a50fcb7f167e 0xf5a515c83f161a 0x9e45b94a2d8a7e 0x2ad61408b2094c3)) (q (w 0x357256bcd510a89 0x330c2944ae18abe 0x2ea427e8d470a5a 0x1c7c054878c95cb) (w 0x404017812c95d7 0x5240154101820a 0x1b72071c0e301c2 0x3dc3d04af3849a))) (q (q (w 0x31d40d74af78f9a 0x2c7610b820a961b 0x15e231ec42f0c79 0x73c4fa4b21876e) (w 0x2dc6954b2f994e 0x2a0e4258a8296b3 0x49a5b9c42d0fb9 0x2dcc3e641018202)) (q (w 0x2e9619d873296e7 0x71626e81c509c9 0x18402f81431351 0x138c2808a8a89cb) (w 0x108c1d6803514da 0x138a4d4c31b083a 0xc3c28085b714be 0x2a5a4d4c4411352)))) (q (q (q (w 0x2bb40e54a5f9526 0xed441e8b268397 0x2c9e41e8d76876b 0x2ec623789eb0389) (w 0x15225e6c56105ad 0x10845b5808302b6 0xe2c4ee831b07b6 0x157c15d4b6b9436)) (q (w 0x2f661628d3897af 0x1b225eec01d1571 0x14bc296849f09ce 0x2f86129829c8d93) (w 0xdd459a865f0799 0x3b407b8736879b 0x2622076cc570f4a 0x6ac5924b358aba))) (q (q (w 0x30460f78c78981f 0x32a25f6cbed0f19 0x2474137841509a2 0xdd42fa862911a2) (w 0x1d1c39f80ed065e 0x1232268c7370406 0x8bc68e448d95c6 0x2ce0598c6691a3)) (q (w 0x30d60c78189091d 0x26b232dc5030cb5 0x17b219ecbe5067a 0x8ac53545ed856a) (w 0x329c3028b3518e2 0x315e2378d3c9887 0x316e1c183f907b5 0xb2c5fa8b6914c5))))) (q (q (q (q (w 0x2d346324b6988de 0x8e2632c3831306 0x234c03c4239888e 0x2b9652a8ae4888f) (w 0x1b82633cd0d1999 0x2f4c3ca46e18b7e 0x31c61f3885897a7 0xaea63ac1ab10e9)) (q (w 0x1aa4c8cac51322 0x2cbc6214c7785d2 0x15746b687ca965f 0x1dee0d0877a9887) (w 0xaea5c1c54d1705 0x215a5facb4f17ea 0x29f44314ca9885a 0xac4598838715a6))) (q (q (w 0x32fe07b8414997b 0x30ac3f04cc386ea 0x11fc23c87f11016 0x1f9440d881c8fc3) (w 0x1ff461c872c8fcb 0x26aa3f6c7ed105e 0xc2c565480b8aba 0xc6469484e29037)) (q (w 0x170c2df8cc8905f 0xcec1a085309357 0xc340208a049857 0x684266404192de) (w 0xd8c4914a0585fe 0x3326322889a9873 0x19cc22d85150b75 0x9e439b4ccd90a6)))) (q (q (q (w 0x14542d1821d0baa 0x14560c787310e82 0x168c28e821d1929 0x216c10b889a992b) (w 0x145464a84e909e6 0x63c2568c8318f6 0x1cc43a088610b02 0x1aac218854d0e72)) (q (w 0x240442986d50d8e 0x1cd228ac5c10dc6 0x32542798cfb990e 0xfbc2298c831416) (w 0x1aac36386d50a2a 0x1ce4398874110a6 0x33ea28ac54d0b82 0x1cc43a0873704f2))) (q (q (w 0x32564ca874c9417 0x249c120807306f5 0x6e42ea82190e6a 0x19bc23489cf0eee) (w 0x16e4371861d1202 0x1b1c2c18c3b095e 0x2314342865510a6 0xfbc2298c8318f6)) (q (w 0x10d428a8c9507ce 0x1cc43a08bc50862 0x15342cc85c10e72 0x86444d437b8e9a) (w 0x160c61d84af10b6 0x282c279854d0b82 0x240427886470c8a 0x1d0437186d70b76)))))) (q (q (q (q (q (w 0x16f42e087390e62 0xfbc42986c70a9a 0xdec3a685c107d6 0x214c6668b08895f) (w 0x15342e0837b095e 0x21d450b437b8e9a 0x78c48a44af8356 0x12be63984af03c2)) (q (w 0x11d657c84750a89 0xaec1768a2d147d 0x236415d8a411396 0xcf45458a1313e2) (w 0x2e72278c4b51722 0x126228ac1551866 0x5c5a045bb97f6 0x28522e0cb3f16fe))) (q (q (w 0x1e4223892b107a 0xf6c56b8592888f 0xaec2eac3830abe 0x19be6a682d88cab) (w 0x21b42a1838d15f1 0x2a442047398aba 0x1ce639c8ca6922b 0x1ec24f8cb8f143d)) (q (w 0x103a3d8c2cf171e 0xa0c00648a5914a 0x2b841eb4a0b84fe 0x1dca509ca8b0576) (w 0xf7a50ac3d7092a 0x15042a28495010a 0x285c2c48a14942f 0x285e1f3888e942b)))) (q (q (q (w 0x2a4557824d1381 0x1b9434d86409383 0x274403984148c83 0x1ce43c866b01ea) (w 0x14f2516c301136d 0x171c31f81ff06e6 0x13e42a786a10d46 0xb8c0dd818d0a2e)) (q (w 0x1b943468b0f1716 0x18d419489c7123a 0xe2c53741bb88ce 0x1b5a0ffc02d0a96) (w 0x15344e742e384f6 0x13e61588bd886e7 0xb228bc6c115a9 0x10ac462454f977a))) (q (q (w 0x2a2c32a463f8852 0x21bc46a82ba8cab 0x1a8e22288908d43 0x13ba448c1ab09dd) (w 0x1c9c18d803b034a 0x1c4438c87211122 0x80c351872f0b7e 0x3f405d8967005a)) (q (w 0x1c8c0018009007a 0x1c6a277c7170e2a 0x1c6a46ac7231662 0x235407d87131a82) (w 0x24bc38d48d589de 0x1c940bf8493057a 0x145bb846508de 0x28fe372868d0e2a))))) (q (q (q (q (w 0x1c4c07d89510e35 0xe2c39785bf147e 0x286a389c4ef11aa 0x13641b3830114fa) (w 0xb45ba846508e2 0x224434d81f70406 0x23560d581f30dca 0x80c0fc8201095d)) (q (w 0x1b94448860d0d36 0x2a6c38944af8b72 0x2c145bb847109b6 0x29062578728947f) (w 0x1c4c4e585bf0e4e 0x111462e8c590e5e 0x1c4451f8a7d0886 0x1c5439187210e32))) (q (q (w 0x22443934a3f8e2e 0x1c4439787130b7e 0x1c5c38a87210e32 0x1c9c18a871a94df) (w 0x16d4273854b0d72 0x29bc22282870b6e 0x1c5451f802d0406 0x240a51fc7250e2e)) (q (w 0x2b2c39381ab08ce 0x3a401684730406 0x10742118a1b06da 0xb2481c7250e2e) (w 0x7dc1018aaf96ea 0x11143898a6f08e2 0x1c5c38a8a3f1206 0x235452044ef89de)))) (q (q (q (w 0x1cbc38985bf0e4e 0x1c8c39087190e22 0xb2389c7170e2a 0x108c50d80e913b2) (w 0x1b9434d84d70602 0x1cb414d87288e33 0x1c6246ac5c30b8a 0x2fd45b547198356)) (q (w 0x11940c0871a9207 0x1c8c37189010a72 0x30c4481802d0406 0x152c46a87190e4e) (w 0xa1c2db85b509ce 0x33bc2778713088a 0x1c5439187170e1e 0x235439744ef8272))) (q (q (w 0x43c01647138b7e 0x1c662e28796821f 0x1182391c5c50ff1 0x346c4e848d58b86) (w 0x171466c46ed8dda 0x26aa481c9290536 0x16fc3e349298b8a 0x16fc3c147c79206)) (q (w 0x26ae2df881e9207 0x2d451fc5bf0f39 0x17e405487129483 0x185c1228a4100de) (w 0x28fc43a817f0c12 0x9541148c8f1356 0x77c0fb8c051206 0x236a304c1e903de)))))))) (q (q (q (q (q (q (q (w 0xa6c3854a41816a 0x1f1c3048a6f8b86 0x121c5cb460983e6 0x2b563048cd6890f) (w 0x8a4108877911d9 0x18263048ad51656 0x97426a84b3128d 0x15046218465048e)) (q (w 0x21404684e7187e 0x1574653880b17a2 0x1c643008211041e 0x24a446381f711da) (w 0x2d8c518832e8ef3 0x5e414e899d0272 0x18741208245048e 0x135405a869f10e6))) (q (q (w 0x1194238806f1822 0x15042738c3f0ada 0x7dc2d985b51576 0x2340448085118e) (w 0x1ac42974947841e 0x291c28384870986 0x18244a385630576 0xa6c46d8929118e)) (q (w 0x14b2243c7c70ef2 0x1ac6157850511e2 0x111c34f875f00dd 0x3b4232847109aa) (w 0xaec45e8a3112e6 0x20d41a88078888f 0x105c1a5864c8ebf 0x11c42a0875f0eb2)))) (q (q (q (w 0x2f9c29784b705e2 0x4e427384470562 0x327414e85b301de 0x1ac424382230452) (w 0x236c49488c70c12 0x111e3e387790536 0x127c0bf8b3b198d 0x2f9c531852f11c6)) (q (w 0x19843f6448791b6 0x1c4c60385f71382 0x38c19784d101da 0x2d424388bd1462) (w 0x60c61f813900de 0x23414e876901de 0x88c1138c9d000a 0x844109867502da))) (q (q (w 0x236c223802d08da 0x231c49487790536 0x3be30481f70f8e 0x5fc248868909ad) (w 0x127c4d582bd0602 0x26b41a8834f09ce 0x1f141b18d671966 0x24a46028a3f0da6)) (q (w 0x3bc30487c719ae 0x7cc380800c81df 0x2e84683422783de 0x1dbc02f83c1149e) (w 0x68428785ab1852 0x11c4297852d0986 0x1fc113816f18f2 0x34fc0028009011a))))) (q (q (q (q (w 0xa1414d8af90422 0x160778225050e 0x1f8c6b381cf1205 0x301436987c503e6) (w 0x19341b187d880ff 0x89403f829b000a 0x170c3d9400581de 0x89e2df87b480ff)) (q (w 0x21b42388a791865 0x2be4108808d0aba 0x8944768cd7050a 0x11b2002c0ef000a) (w 0x23625a81931976 0xaf415d8c9b0795 0x3be0bc849b133a 0x18742ee888704dd))) (q (q (w 0x2c3c48384d48423 0x80c10886910d3e 0x1f1c0168467044e 0x111e51f817f1252) (w 0x7ae48181eb0f89 0x150c4c189630ac2 0x12242388c05000a 0x7cc3e24447888e)) (q (w 0x3bc62f4447888e 0x1a64123861d0cc2 0x1bc25986bb0d3e 0x139c2788a5f09aa) (w 0x14bc232846d067a 0x234633844f0a56 0x26aa077c4b50326 0x301451f80ef088e)))) (q (q (q (w 0xb2077c7c71252 0xbbc683433d8a92 0xa042b785b4888f 0x141c2828d3f0576) (w 0x34fa227c8b30536 0x16dc296893d038e 0x256422741c78536 0x3ba0e3cc11038e)) (q (w 0x71c471444f94de 0x16d4016854b0d72 0xd8c46d8929156a 0x7cc6b3807f09ce) (w 0x3bc140829b0c9a 0x51c69141c7889e 0x71c69f81a100c6 0x32cc6b383630a0e))) (q (q (w 0x3bc14d844f03e6 0x248413441c78c9a 0x34fa227c203161e 0x331a243c2850502) (w 0x1a44278c7d9195a 0x236c101817f0422 0xdd43358d528423 0x25622a4c9fb0c5e)) (q (w 0x10f445e856f9256 0x15242e0806e8c13 0x109c46386091aca 0xa6c46d8203090e) (w 0x152410888e28a93 0x11b403f864d0536 0x71c49487c70a66 0x34fa108c0ef0536)))))) (q (q (q (q (q (w 0x24ac2d485499102 0x231c4c1854314a2 0xaea2e0c29b090e 0x151428283af0ade) (w 0x15222b7c8c70b66 0x16a41dd85651256 0x231c2e084710ade 0x142438211005a)) (q (w 0x71c077829b0c9a 0x143c2d4856e8423 0x16a4296454995f6 0x11c431385431256) (w 0x15260f7816f0a92 0x5fc138844f00fd 0x291c24f88e311e2 0x236c4d28afb0a5a))) (q (q (w 0x1342227c1ef0536 0x290409c8d65079a 0xaf451888bd00fe 0x125c1af806f032a) (w 0x12e463c8ac30932 0x5bc213829b11b6 0x1a2c278435f83de 0x238c23384d50d32)) (q (w 0x24a4273850f06be 0x11b4016829b11b6 0x19340e382110a92 0x113c3e3800501de) (w 0x71c1088549005a 0x143e389290c9a 0x291c47840ef81de 0x17143d741c78a5a)))) (q (q (q (w 0xd7e2e287488423 0x18021e6c5c51949 0x7b41e6444f8502 0x171440c44d183ce) (w 0x3bc0a38cde89e3 0x318c0758cf68a93 0x80c3e3854906be 0x15260778211005a)) (q (w 0x1c4c2b7c14919bd 0x337a2a4c0ef0a92 0x1346077844f09a2 0x1c8c22286710d45) (w 0x9bc4fd835f01d2 0x18542ed862918c6 0x1c4c0548c490c36 0x91c12d825d079a))) (q (q (w 0x80c2a484d1053a 0x84422787c7005a 0x2d74037426f81de 0x163c33083e107f6) (w 0xaec26a84bb0d32 0x11c4273836d075e 0x2254653880b08ca 0x9bc4668bd10aba)) (q (w 0x24a446380050f8e 0x113e077871884df 0x2394535426f84de 0x25b2268c8cd0aba) (w 0x27bc03782bd0fd6 0x100c1ff8a93092e 0x5bc4f584bd07c2 0x29fc66344d5805a))))) (q (q (q (q (w 0x1c4c26a84f108ce 0x176c331890118c6 0x18b4317862b0d1a 0xb4236820304d2) (w 0xd7c0b7825b09a2 0x1f1c4948211079a 0xa1413880ef000a 0x113c13782870502)) (q (w 0x9be2b28cd2800b 0x335c077800511d9 0x7f4135400581de 0x11bc5cd40ef84e6) (w 0xcd4601847284e7 0x66c66084e309be 0x18142d485ad053a 0x1466e8cd70ad6))) (q (q (w 0x11ca227c5930776 0x357c26e890317d6 0x12fc15d84fd066a 0x113c14d8be91582) (w 0x164c0028cdd0776 0x2fac2398b9a889f 0x2f5c23944d182e2 0x70447a8bb30666)) (q (w 0x240c0f4852d053a 0xa6c2c98cdd09a2 0x13565608be9000a 0x13f44818acd0575) (w 0x2fa425f84d509fe 0x12fe0028cdd0536 0x16ac1e6819b0539 0x135666b80050a06)))) (q (q (q (w 0xa14143837d0799 0x15ac2b484d50b6e 0x164c22784bf19ae 0x1be21bec25d152e) (w 0x20f41a189f9052e 0x16240cd81a10b62 0x1466e8a930a02 0x306439144bf99ae)) (q (w 0x315401689a90406 0xf345cd8465097e 0x2d410883e104ba 0x14041ff806f0e32) (w 0x335c0028cdd1526 0x16dc0e5829c897f 0xa0458d41cb850a 0x2a4c28081cb097e))) (q (q (w 0x9740028cdd19ae 0x1b4a0e5c37d0806 0x72c14d8a930bda 0x72e0028cdd06fa) (w 0xa6c3e2437d8ade 0x72e0e5814906fa 0xa6c5f58acd1511 0x1f141b1864c86fb)) (q (w 0x13fc25fc52d0807 0x33741be890303d2 0x135614d8be9000a 0x2fa424484d103d5) (w 0x135427e82b50536 0x12d44bb41eb800a 0x7ac4d585499552 0x1414d84d5056a))))))) (q (q (q (q (q (q (w 0x91c232891083d7 0x163c2cb801b0a96 0xa3c5c244d59652 0x34442328c408adf) (w 0x22f419a813909ba 0xa14618844f1462 0x164c58b854b079a 0x337415785010ade)) (q (w 0x84410184d51652 0x335c0028bff005a 0x1c640e587130152 0x2b641e6444f83d6) (w 0x12ec15d8569159a 0xb410184d5089e 0x1466e8bff1652 0x1c64054821119ae))) (q (q (w 0x113e0e5871303d6 0x164c4c482550799 0x135666b800515b2 0x1e2c431865b0989) (w 0x1bc1ba8723088a 0xb429d836d07ae 0x119415e835f174e 0x2474247849118c6)) (q (w 0x186c30a868d0bb6 0x1466e82450c32 0x72c38980a90422 0x113c278817f0de2) (w 0x13542b5854b0e32 0x131624f81eb19ae 0x109c22289fd0e45 0xf341af83010cb6)))) (q (q (q (w 0x19ac12d8c63038a 0x131430d85970bb6 0xb42398203048a 0x5fc26a856b0aba) (w 0x844054844f09e2 0x140f5871919ae 0x337a0f5c1cb0e26 0x33040e182fd00be)) (q (w 0x11cc0e284df15da 0x1428185b70912 0x17e66b83cd050a 0x33cc222813f1a05) (w 0x1af44398c6306be 0x13c400d84650a72 0x16dc016820300be 0x152c2c685890aba))) (q (q (w 0xa1456c8503014a 0x7ac0028cdd079a 0x1c64054821119ae 0x257a02fc1cb0e26) (w 0x16cc2da82fb0a02 0x954140856b0b22 0x6bc41780788387 0x140426e84e308e6)) (q (w 0x12f45458aed117a 0x5ac2c887cb05f6 0x28c20e2ccdd107a 0x9141af81790bfe) (w 0x1af4439861d18c6 0x80c23284730a72 0x15742d4802d1736 0x8440e2854b0b12))))) (q (q (q (q (w 0x72c38987190152 0x70c02f825b02d6 0x1466e81eb19ae 0x1af4439813a838b) (w 0x1194143853906be 0x335c0028b9b0b6e 0x1c6410882030152 0x306453687228277)) (q (w 0xb4002846509b6 0x218c42342fd80de 0x2c445ae872306da 0x5fc122861b0cc6) (w 0x1bc17e849709e2 0x4ec2808a8b022e 0x16242ae802d0406 0x8441f0854b076e))) (q (q (w 0x72c38987190152 0x70c02f825b02d6 0x1466e81eb19ae 0x2254016413b838a) (w 0xeb446581f70406 0xd7c15d817f01d6 0x9c4143850109e2 0x16d42d882fb097a)) (q (w 0x96c0e2813b0b22 0x84405481c300be 0x1466e871919ae 0x17e0f581cb0e26) (w 0x193455f85bf0ffd 0x91430d86631622 0x16444d5852102fe 0x80c4818255191e)))) (q (q (q (w 0x89c1f0802d165a 0x1c4c14d8a3f0152 0x2a2c03784ff0396 0x337402f81eb09fa) (w 0x96c481413b800a 0x1b4a0e1ccbb0b22 0x136c0e18521069e 0x1427f813b05ae)) (q (w 0x33ba09dc05f0536 0x359a0e1c13914b6 0x340c68081c583e6 0xeb4203838b027e) (w 0x187412281f70a8a 0xbec247869110e6 0x1c4c05481eb093e 0x5fc232813b0396))) (q (q (w 0x1416b846f1356 0x72e02f829b147e 0x12fa108cc530b21 0x11cc26f8b9b037e) (w 0x4ec10884b50396 0x4ee02f829b000a 0x111a0dfc4030a51 0x1a9415d81f30a4a)) (q (w 0x16240df84ff09fa 0xa6c09d858d076e 0x1466e81eb00be 0x4ee03c89f480bf) (w 0x231c05381f30fb1 0x30144768ce3090e 0x2e6a0dfc00500be 0x13ec46380a703d2)))))) (q (q (q (q (q (w 0x17c60288ed0397 0x23b40028cfd000a 0x1d320f5c05f180a 0x104a108c05f0b86) (w 0x3594078826d13ee 0x1fc24084270be2 0x1a442ee81ef04e2 0x127c247868f0cd6)) (q (w 0x1427d8ccf134a 0x119446d817f11da 0x8440df88e303d6 0x1fe02f8c05050e) (w 0x24d42b184a90fb1 0x3014667811100fe 0x120402f88ed000a 0x1fe0df81eb08e6))) (q (q (w 0x1fc0538b231ac1 0x6fc0f5848108e6 0x17c4768c0509f6 0x1b5429a4005800a) (w 0x1442989d71332 0x13340cf80e680bf 0x6b4082407f940a 0x29e03e81d30252)) (q (w 0x8ac096833f009d 0x309c07040f1845a 0x5b42ec809905f2 0x6fe60988208223) (w 0x7ae5008567133d 0x84618b8a7d083d 0x276410181db0b5d 0x233c0164227800a)))) (q (q (q (w 0xbe62378bcc8457 0x1c6c04c83ff01c1 0x28c05a80a900de 0x173c0ae826885fb) (w 0x6240bf81db0d2a 0x31241228b470c22 0x1d6c3eb82fd044e 0x15ec10a87b70f9e)) (q (w 0x1aac3c4820304aa 0x1b8c30b87a110a6 0x57600285b90bba 0x2d42b585f900dd) (w 0x318c11387dd0e36 0x80c39d8bad1a86 0x16e42ee87890f42 0x57412a88790bb6))) (q (q (w 0x2a4672415d800a 0x4e40a381490e36 0xb40f9878902ba 0x2a842cb415d800a) (w 0x5760ae86f885fb 0xb21afc38b0059 0x1584016420d841a 0xf362b2802c8717)) (q (w 0xb2201c5430059 0x151401644078a82 0x111e2a3802c883f 0x15c2227c46f0059) (w 0x14cc2ba446f8a66 0x11b6299846c8903 0xe5a243c53f0059 0x1423043978a66))))) (q (q (q (q (w 0x1176002845c88c3 0x161224bc55d0059 0x142c344bd800a 0x13160028580897f) (w 0xb2266c0050b05 0xe1c01643838706 0xe562998394870f 0xb21ccc5330731)) (q (w 0xe34016438f871e 0x1356002851c871b 0x169a26ec0050a31 0x1428d44f1800a) (w 0x146600285a28a07 0x116a22fc00508bd 0x142d2445b800a 0x84e29982128a37))) (q (q (w 0xb228ec5330ae5 0x14cc33c45218abe 0x14d64ad802c8a4b 0x11ca29fc5331285) (w 0x1448c44738a66 0x150e00289968a83 0x276a2a2c9850059 0x144284547800a)) (q (w 0x157e00289d48abb 0x28ea2b0ca010059 0x293c01645638a66 0x159e424802c8acb) (w 0x1b722b5c00510a5 0x19ec016456f800a 0x15ce00285b88ae3 0x271a2bac0050dc5)))) (q (q (q (w 0x1443c4581800a 0x161600286e48b07 0xb22c3c0051499 0x260c016458d92e6) (w 0x168e00289d08b2f 0x28f22d2ca4b0059 0x20d401645a78a66 0x16ae559802c8b53)) (q (w 0xb22d6c53314d9 0x14cc51a45af8eb2 0x16e659b802c8b67 0xb22dfcb4d0059) (w 0x2c1401645c1969e 0x17165bb802c8b87 0x216216bc2d70059 0x288401645ed800a))) (q (q (w 0x17fe2998aa28be3 0xee2300ca910059 0x1442e43b98a66 0x18660028a9c8c13) (w 0xb2315c8cd0059 0x27b4016462d959e 0x193661e802c8c5f 0x2152310c6210059)) (q (w 0x14450465b800a 0x19d629988148ce3 0xb233cc533185d 0x2dc4016467b96de) (w 0x1a4600289d68d13 0xb20acc1590059 0x259c016469598ba 0x1a7e00289488d33))))))))) (q (q (q (q (q (q (q (q (w 0xb2351cca70059 0x12c401646058c0a 0x1a965da802c8963 0xb2358cbff0059) (w 0x141d246b9906e 0x1aee59e802c874b 0x26e235ec0051715 0x1425546d3800a)) (q (w 0x1b760028b328957 0x3242371c0051649 0x1431c46e5800a 0x1c4e4cf802c8c73) (w 0x339238cc00510bd 0x34b40164723800a 0x1d7e00289c48eb3 0x35023bcc533114d))) (q (q (w 0x34f4016478b8a66 0x1e603c802c8f8b 0xb23b9c7730059 0x2df401647c79436) (w 0x1f6600289988f97 0x339a3f6c533129d 0x327c016480b800a 0x20d6436802c902b)) (q (w 0xb241bc8d90059 0x14cc2bb484797d6 0x21265f1802c8aef 0x25a428c00513b1) (w 0x2efc0164097800a 0x215665d802c90a7 0x18f231ac0050c69 0x14cc564463d800a)))) (q (q (q (w 0x2036002880c90b3 0x1b9a166c0050599 0x1434946e7800a 0x21762998c6c8d27) (w 0x2e223f5c5330fd5 0x1214016485f800a 0x21b6464802c890b 0x29821a4c5330691)) (q (w 0x14cc4144879800a 0x2206577802c9053 0xb244aca6b0059 0x2ad401648a19762) (w 0x22ce5e6802c914f 0x3482364c0050d91 0x1457948c9800a 0x233659a802c9197))) (q (q (w 0xb239cc7390059 0x2da401642398472 0x23660028c0e919f 0xb246dcc570059) (w 0x11d401648e397ea 0x1f9600287e488eb 0x1f82472ca130059 0x2cbc01647e18a66)) (q (w 0x17562ea802c91db 0xb2478cc650059 0x316c01649039302 0x244665e802c920f) (w 0x190248cca150059 0x140394641800a 0x24860028c7080e7 0xb20ddc0050375))))) (q (q (q (q (w 0x195401646278c4e 0x224600288908cab 0x1bb2257c005095d 0x2c8c0164005800a) (w 0x9be137802c8ddb 0xb2139c2730059 0x7ac016413b8276 0xb617c802c83d7)) (q (w 0xc7a0aec53302b9 0xd409542f986be 0x16142338c8a8257 0x14ce1f387fc863f) (w 0x24a63d686090f55 0x250e03e81050251 0x2c3a4a3cca30e99 0x331c3c249498942))) (q (q (w 0x150a4a7c7ad0f56 0x80c2a34959884e 0x257e09e874692b7 0x2d7a4b3c2031191) (w 0x15ba34ec2870d3a 0x150a4b6c41f0a96 0xf842138973827a 0xf844ac49778e6a)) (q (w 0x26060a0895292b3 0x260e1aa88d30f11 0x134a4c2c2af1a09 0x161434d8bd3064a) (w 0x1e1c3c788c50c9e 0x2b0c3c44325899e 0x17b4267846d064a 0xbee17d82dd07c2)))) (q (q (q (w 0xbec3ca89870f11 0xf842f6835505de 0x2b143c442fb8f1a 0x134c6088bd2930f) (w 0x2d244c38795141a 0x2aac49c82810602 0xaec1db83810b6a 0x16cc273898505f6)) (q (w 0x10dc21983550f1a 0x1a6c3ce8427085e 0x16144c085430bda 0x50406183e10f22) (w 0xc2442142fb8e6a 0x10bc3c687890de6 0x1cd40a083e10a86 0x5063c882fb1516))) (q (q (w 0x1172171c43905c5 0xd6419242fb827a 0x1e5409e85ed1306 0x1e5c2d984e70a02) (w 0x10bc219878d0ef2 0xb8c3ce897705f6 0xc8c3cd856b0ce6 0x50438a884b07fe)) (q (w 0x1cd41f087910f0a 0x2d244e180268283 0xedc28682e1127a 0x12cc2d14027941a) (w 0x5c42408a9301d6 0x28341db85ad004e 0x1e2437988591322 0x1e3421387910a26)))))) (q (q (q (q (q (w 0x5043c28735085e 0xc042c584d6804f 0x16b2170c4e70f2a 0x161434d82e112fa) (w 0x2b7c14d85b30282 0x50401387970536 0x1cd4217878d084e 0xad418785ac804f)) (q (w 0x1cd409e80268283 0x1cd41f08972804f 0x4f44a94027804e 0x9c3ce873507c2) (w 0xb86047829c804f 0x2c44171c6610ae9 0x1c5412e82e085f7 0x8c14b4325827e))) (q (q (w 0x48413f8b5b1386 0x4fc19287150de6 0x1e4441e802712b2 0xa1c2f7879c8b5b) (w 0x9d412745b384e2 0x1b5c262818f04f2 0x1d443c78c37132a 0x1ba127c79b07c2)) (q (w 0x28c43c683fd025e 0x1c54127879d088a 0x1b1c331866b027e 0x16b42b585830a86) (w 0x9c1f08791084e 0x36434e412f8f0a 0x93c379879d05c2 0x150c2d9813f0e2a)))) (q (q (q (w 0x1b1c3cd802707c2 0x15ba127c56b0daa 0xa1c17082470d6e 0x7f466445ad87c2) (w 0x21841b984ad09e6 0x139c4d2879710b6 0xb841388b5b0a32 0x127c3c387510f1e)) (q (w 0x10c42628247031e 0x1e7461b8995086a 0x9c1f0824f0b5a 0x15ac36a86c70f36) (w 0x4bc3c285751202 0x93e08d805a831f 0x2ae21b9c13f0e29 0xb841298b5f1386))) (q (q (w 0x28c43798025050e 0x1e441b9813d0e6a 0x35c55c45ad8272 0x1a745af89c30b67) (w 0x4e414382e104a6 0x4f439a45ad8b5a 0x1bcc1b985ad0d3b 0xad41de82928b5b)) (q (w 0x210e04c89c28d6f 0x216609c808f00c5 0x1a7409c811b0539 0xa7408a8c2c90b7) (w 0xaec65483ad0f1a 0x2a4c17a806f0f36 0x1e4442d80e71096 0xd542d6879d0272))))) (q (q (q (q (w 0x216e02a869d067e 0x20f402c827f1385 0x1a7409c879101ce 0x216442d805b1086) (w 0x2d7a421c69d0272 0x2166421869d008e 0x4e412989c300b5 0x1a72421c8591086)) (q (w 0x2166421802316b6 0x216409c80d105c1 0x1b2c25e485b9086 0xf6c1aa88bf08b6) (w 0x91c5af81e700c2 0x4bc1dc8c3701c2 0xc943cd85ad0f3a 0x1a74091885b084e))) (q (q (w 0x107a097c13910b2 0xcec15d83bb155a 0x1e445af81e700c2 0x1adc20246cb8272) (w 0x1e4420c86cb01c6 0x38e09c869d0246 0x241c15d886f0e65 0x7409780e300f2)) (q (w 0x216409c83250046 0x943c8869d14fa 0xa4a071c85b1086 0x38c024804716be) (w 0x216c34e81390f22 0x35c4e1829c81c7 0x4be34e81390132 0x11c0298b5f0539)))) (q (q (q (w 0x216409780e3025a 0x1bcc34e81391086 0x4be0fb841e81c7 0x168a071c0e306e5) (w 0x342c259432581d2 0x21cc2b943738146 0x1a7614386a2880b 0x1b92365c59b0cb5)) (q (w 0x80c42f473381d2 0x7a428381c69087 0x1612283c285038f 0x216624785858d1a) (w 0x13c242dc9470ff9 0xd5c22d44f589ea 0x24ec00e80e6927b 0x94c12c800a928f))) (q (q (w 0x25ce0d080e692b3 0x60a340c13d0d01 0x80c3d24977832a 0x15ca4bec54705f6) (w 0x4f439f49818c3a 0x4cc09882268e7f 0x16b409e87371307 0x284040833c8b5b)) (q (w 0x2061df823511c2 0x2abc3e280850d31 0x8d63c880a18b8a 0xefe1af89650f11) (w 0xefc05180e30b45 0xefe1af842101d2 0xedc15d83090f11 0xf7c481841f05de))))))) (q (q (q (q (q (q (w 0xefc3a980830112 0x1e443e38421006e 0x152c09742ef86be 0xbbc3c88b26825f) (w 0xd5433843bf8f12 0x11c44a880e90b42 0x8d41af80e31422 0x28c32682ef084e)) (q (w 0x8d63c483bf1206 0x38c177c3550bd9 0x2a643a943bf87c2 0xeb410883bf11f6) (w 0x109c01387910576 0x84607183e10a86 0x134e5e9830509a5 0x1e54274840b0422))) (q (q (w 0x160434b87911322 0x10c41ac88c50c9e 0x38c2f685430656 0x8463c3878f07c2) (w 0x193c27484d30f29 0x2a3c57a88c50f2e 0x1e1c3c782b105ba 0x11b43ca87890b32)) (q (w 0x1dac5e98b0289a7 0x8443cb89cb096a 0xefc3c4899109a6 0x15d434585ed0656) (w 0x16643c885810d2e 0x1b443c685430862 0x16ea108c0e307c2 0x25ec4d684b508da)))) (q (q (q (w 0x8443ce83bf0f22 0x134e23686428863 0x26443c6887b1625 0xefc21884d30b43) (w 0x1e44545806f084e 0x198410887890f3a 0x38c1f085430aea 0x1bc1df85a08863)) (q (w 0x19843c487911516 0x3492269c3e10aea 0x18622d0c7910816 0x145a2ddc371074e) (w 0x16ec21d864506ea 0x1e3c1ac84d317a6 0xcac01381070f0e 0xf8407185ed0a86))) (q (q (w 0x1bc2bd85751202 0x10c410887911516 0x10ec1738d4a89a7 0x25ec2d08bd30b76) (w 0x10c43c984d30f2e 0x1bc108879d0f12 0x1e443c3878f1516 0xcac1df8027020e)) (q (w 0xf8407185ed0a86 0xb0a108c5750d16 0x1ec403742c386ea 0xabc24487890586) (w 0x1e3c31f863b056a 0x150c2ba86610f0e 0x1de21dfc0e307c2 0x51c3794431963e))))) (q (q (q (q (w 0x8440c7c027031e 0x1a44110855a8423 0x171c10380f90a76 0xb7c32288c50d82) (w 0x150c1ba8b130852 0x15d448086610bda 0x1e343f5878881f3 0x29a42bd878501f2)) (q (w 0x1d443c783e100de 0x1e7419180e30f0e 0x27c43c440f98422 0xad43ca8bd308ce) (w 0x11944de84650422 0x10ec1d3839f0a6e 0xc8c08387870f1e 0x3e42058211004e))) (q (q (w 0x38c1f085430f3a 0x1e5a103c5751202 0xd5410383590862 0x112407183e10bda) (w 0x81e10880270f3a 0x16dc3f182891691 0x8862248aa50a0a 0x162c1df8bd30c69)) (q (w 0x844180830b0f2a 0x1e542c5831e8513 0xd1c3c984e70a02 0x1e5c1ac82891156) (w 0x1241aa87890442 0x81c3c6818f0de6 0x1e74013844901f2 0x38c1f085ed0422)))) (q (q (q (w 0x1e344798210804f 0x17b41aa80270da2 0x1d4a013c3e101c6 0x38207cc0fb01fa) (w 0x9344ca40818102 0x2b417d87ff0ffa 0x265411d885e815b 0x1cb41ba82fb0a9a)) (q (w 0x63e38a871f0e5e 0x2e0a103c9010ae9 0x260412242118bbe 0xa2632e88d48443) (w 0x160a00fc01f01b9 0x127c26643479aae 0x23042c0439f908a 0xc7a218c5fb077f))) (q (q (w 0x2ff450c44d389d2 0x1b92282c17510da 0x1ea43c8850501d6 0x231c143874304e2) (w 0x14de12e88ee8a2f 0x14145c7846718e5 0x1ea43c18c0b0d36 0x5d40b988090a2e)) (q (w 0x14dc60f455b82de 0x321c2568c828a6f 0x26543598879098a 0x14dc40887610cea) (w 0x1e443de876708ee 0x145c0ba81730f06 0x15ac36a86c702de 0x5be28288090f52)))))) (q (q (q (q (q (w 0x5be0b7855b0fa1 0x5be0b78cdd100d 0x5bc3e88cb30e01 0xb8c1e4416f8906) (w 0x1b7c25f417387ce 0x229422f41758792 0x13e44388d3a88ef 0x3dc334448382de)) (q (w 0xe1c15d45059082 0x248c3a5846d133a 0x145e0b7849d125e 0x14de01980370249) (w 0x33c22adc16f10fd 0x331c38245a18286 0x255c2ddc6f30e06 0x2f454985750d16))) (q (q (w 0x643a5892f0a7e 0x17160b780870182 0xac42e2836312e1 0x2a4c49183950a7e) (w 0x30400c874b017a 0x297a1cac16f010e 0xe541c382bb05ee 0x64491874b017a)) (q (w 0xe560b780870182 0xf222e2c7ef1065 0xa2641283e70512 0xdb405181730e15) (w 0x1e8a0b9c39500de 0x4e407382471892 0x28342e245df917e 0xa243f28467134e)))) (q (q (q (w 0x1a5c1e487e90bbe 0x160433986630c3a 0xe1c2b585830ae6 0x21bc1d683b30762) (w 0x28c1ca817306c6 0x4405e806f06da 0x248c1aa874b125e 0x641a984170602)) (q (w 0x5ce0b780870182 0x5ca0e6c1cd19a1 0x30400c80170a2e 0xdac4914173810e) (w 0xe4c15a82b10182 0x1afa144c08702e6 0x19cc1e4845f07ce 0xdae2fb85f30cc2))) (q (q (w 0xe560b7825d07e1 0x7321b5c36b1a05 0xe541b541cd8272 0x1bc1b68105039a) (w 0xec449a83b3056a 0xd545a88bc10726 0xc05e80a31246 0x21c06081730512)) (q (w 0x73600c8d26820b 0xd4c1aa830108ed 0x732144c0191246 0xe4c15a80c1020a) (w 0x251a082c08702e6 0xecc0b78a2515b2 0xe4c15a83210762 0x41400c83530006))))) (q (q (q (q (w 0x3040b98b51017a 0x50c07341cd810e 0x5d425582470e9e 0x266c2fe88330b8a) (w 0x289444e817486d7 0x1fd43fe83e70942 0x5d603780a306d6 0x1fe44158ca91059)) (q (w 0x7344b8806f02ea 0xd5418083210a9e 0xc1b6892306a6 0xe640088019002e) (w 0xec41d982b50562 0x4145a88c390726 0x21c06080bd02e6 0xe0c1ea8802817b))) (q (q (w 0x3a082c16f017a 0x5ce05c83530632 0x41405e83d5010e 0x1bd43af86fc82eb) (w 0xa22190ccef039b 0x1bf43868289885a 0x414051832086d7 0x24d41b5410582ea)) (q (w 0x2ec677890911f2 0xebc043834906da 0xf441ea81050ac6 0x5140924175817a) (w 0x2f3c07684108643 0x21c0b9817486d7 0x13720b9c0bd07aa 0x139c25086ab10ee)))) (q (q (q (w 0x19f426f86830ad6 0x5d60ad89350de2 0x22a42168d550ead 0x2c1c3b2865902ea) (w 0x31ac0b2816702d2 0xd241b680a30172 0x4142b183af010e 0x5d605e83d107aa)) (q (w 0x1fc438f83ed0f49 0xa2421a87bb0ec6 0x168c32d85ed1326 0x2ec48483550146) (w 0xdb405e808702ea 0x2cfc26d85b08513 0x2f1c2f643958de2 0x17b42828ce08733))) (q (q (w 0xe641a983010146 0xd8c1a98289072a 0x5d405d890906aa 0xebc043834906da) (w 0xf441ea81050ac6 0x5d659c8173017a 0x16d4148828717a9 0x4e405d801115b2)) (q (w 0x2e457386808023 0x2bfc60040118022 0x5cc0ba80110172 0xf441ea8563075e) (w 0x21c05e81050692 0x5ce09f87168023 0x1c7a144c0f70dc9 0x9c40804349827e)))))))) (q (q (q (q (q (q (w 0xd2438781390512 0xebc00883b302e6 0x158c0ba80e3010e 0x2f408283d107aa) (w 0x24bc05e83d5125a 0x2f2008c0bd07aa 0x2a9c385410590ca 0x119c4a4849f0c32)) (q (w 0x15d434587050b76 0x18740bf88af02fe 0x1c1c38186f30ae6 0x2cfc1e8836d0146) (w 0x11b408283171672 0x34e405e835f0022 0x5bc05e838107aa 0x2f41c083d51006))) (q (q (w 0xf545ab410582de 0x340c2d0832e82eb 0xe5629b83528513 0x1cfc20882271791) (w 0x4e4071839501da 0x176c33584510512 0x28c00180bb0b06 0xebc1d9808706da)) (q (w 0x4141e883d50ac6 0x1ab42b14289817a 0x4405e83d107aa 0x25aa144c1050512) (w 0x156c01e814317de 0x2ada1cac16f10de 0xe660b78351133a 0x5bc1c1886f0399)))) (q (q (q (w 0xa2408280a306a2 0x1c320e6c0bd07aa 0x1bfc3778705095e 0xa721d8c6f50dee) (w 0x4042db80cd0722 0xec43834391850e 0x21bc66883910763 0xe0c2418011020a)) (q (w 0x2ec05e83d50512 0x38c09c80870006 0xf541a8816f039a 0xc342264391817a) (w 0x1c1a1cac55b072a 0xd541cc87030d5e 0x1c2c0ef835112ee 0x48c0668605053a))) (q (q (w 0xcc01b844b050e 0x4e42418003061a 0x354c37e439999a2 0xe641a943ed8dea) (w 0x4141e88391072a 0x2f41ea82890706 0x73404380030176 0x4140088174839b)) (q (w 0x248a008c0bd039a 0xe4a05ec16f1256 0x1eca082c2b50612 0x27c095417590b6) (w 0xf4c1fc886a813f 0x3f4212412b82de 0x4458a41cd862e 0xe4600883d68513))))) (q (q (q (q (w 0x51419084750245 0x1a2c20484928727 0x1dcc23287030aea 0x91410186f4872b) (w 0x1c0c68180e302fe 0x15d430b85830bb6 0xd3c1b183950733 0xe5615e8a11039a)) (q (w 0x1fd43d580f7044d 0x237c3d943d18f26 0x80c54b87af07a7 0x5fc2488245093e) (w 0x1e343af878487ab 0x185c1e883d501c6 0xaf405185750d16 0x2ec00881cd1422))) (q (q (w 0x107a0e6c0030182 0x32c04c857913d2 0xef60948123077a 0x9fc2bc809b0725) (w 0xe4e57c841f050e 0x1e343c2810d0f39 0x278c2ba410d81c6 0x68401d89050e06)) (q (w 0x5141c98a97093e 0x5bc13f88f50016 0xc60188c688077 0xec4b7803519fd) (w 0x23d414882870062 0x4b410786268077 0x28ac47b809b02e2 0xc44b7803509c6)))) (q (q (q (w 0xcec417439382de 0xef409486550682 0x1dcc23880310726 0xc60b780111422) (w 0xc451885711529 0x1dcc23284710076 0x5140518395039a 0xaf400882891422)) (q (w 0xc06080bb0722 0x7341eb403182de 0xc418c84710ee6 0xc06080111422) (w 0x2c4b989a48077 0x9fc141850f12b2 0xaec04d81230642 0xc34019803b09f2))) (q (q (w 0x5140188319006e 0x5bc00180c10176 0xc05d80c10256 0x7b452b81008063) (w 0x33cc02e805b0676 0x1be40b780fd008a 0xce0b7884b028a 0x2c37c81ed052d)) (q (w 0x48c155827f0506 0x34c42580450066 0x51406080cf01aa 0x5bc01880030176) (w 0x39c01186f88067 0xee01886f8806f 0x33e00180bb0046 0x8da069c16f1a11)))))) (q (q (q (q (q (w 0x16a4109844508de 0xa261cb8078839b 0x48c021803d03e9 0x3440678b0101a6) (w 0x5bc00180bb028a 0x39c4ba8958819f 0xc05d8145019e 0x1be2067c16f0066)) (q (w 0x358c00581f59062 0x33c04c80cd0062 0xaae0b780030176 0x34c08d89450075) (w 0x51406780cb0556 0xda065c0030176 0xa0c069811312b2 0x2a01bc16f028a))) (q (q (w 0xa7467980570bb2 0x16a067c16f028a 0x11ba155c0d1052a 0x84c11b83bb02ba) (w 0x940808a3100f2 0x33c005805d0132 0xec155829d19e6 0xdc0fa802f028a)) (q (w 0xc401980cb01fa 0x5bc00180c10176 0xde26088928067 0x68c1c180290575) (w 0x212c42481850cde 0x8c1b4403b82de 0x294c2d3405d8052 0x26c08f81850576)))) (q (q (q (w 0xec02e80e70346 0x32bc29784fd1096 0xa741438003134a 0x5bc0a2825903de) (w 0xb641d980e68077 0x1760b7884b0576 0x68402e8d6b0df1 0x83c01d84b90986)) (q (w 0x5140b6825903de 0x149407e807880bb 0x1140cb8123025a 0xffc42583fd0996) (w 0x1dec29185d912fe 0x32e0b780990006 0x212c1da80450259 0x264001802b0bb2))) (q (q (w 0x73414440cf82de 0x13c07382f307ae 0x33c15782b107fa 0x2c04c80cb1126) (w 0x51458081f303d2 0x2a1a027c16f01a6 0x3444ac81e90086 0xc4019805d009e)) (q (w 0xc06080bb028a 0x2e43ae403182de 0x2ae437c40338062 0x51401980c11276) (w 0xce665816f01a2 0x7cc027c1e91281 0x2ee4c0824280bb 0x30459f865902fe))))) (q (q (q (q (w 0x1c5af81551866 0x5bc12982470146 0x33e05c81668197 0x14741cc843f0781) (w 0x23a208fc689093a 0x1e8c4be41a1988e 0x153c497810d12b6 0x1334385410d80de)) (q (w 0x15d420f88450a96 0x126c24f810d08da 0xd545e5811f0342 0x5c00c8923017a) (w 0x71c6a880cf0182 0x4402e80cb0506 0x33412e82530066 0xc4051814501aa))) (q (q (w 0x13f435a4019848e 0x5bc572403391d2 0x7a4622405d950a 0x23a42848032817b) (w 0x1e74368878c8067 0x301c0c780ad01c6 0x138c2688a64815b 0x13f419a8769056e)) (q (w 0x97451740cb82de 0x245c141804d053a 0x13f415a84d114ca 0x9fc4a1410d82de) (w 0xc2c19983f5189e 0x326427183390626 0x13f415a8be9021a 0xd9437c40cb8196)))) (q (q (w 0xabc06589611256 0x32e0b784fd056a 0xccc29681f3001d 0x34619800709c2) (w 0x13f457d89170016 0x299c0a0410d82de 0x6b40b380190b4a 0x1f45178333014e)) (w 0x2f43b4829d03a6 0x4340f48283009a 0x13f40658afb056a 0x14f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510832658),(2,85771570905110),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(8,14161666199),(12,72844606683779739640062098),(13,127558852821160),(15,55616823422429918951276679),(19,14563565622),(22,1121525515335147634),(24,86321797415051),(25,76171477306276165736333480),(27,9187564034427402395801),(29,4888635183645644653197180171133067),(32,936862535705043083),(37,62871706577759590912499848),(39,1085466478122434704),(40,8670996659618042208395),(44,66498631664601462463430801),(46,1085496717980836020),(47,37783175028475312430604314),(52,9298275991627162337312),(53,247616118186611489771324923925),(55,1753174),(57,50032745381907),(59,30226576958603994689978395),(60,995415378846400626),(61,534854176828936409132123234440),(62,8117414157133615882380),(63,614090803631881119930512515220),(64,4969749967081199627422144073482354),(70,9298280541963685781685),(71,1450038),(75,409860005374984217),(79,4462655056206179614460917306245259),(80,1026944974553014386),(82,1139536064614637756),(83,72846451574386282800087197),(85,65289410557456870878118033),(86,76171477202684574656520279),(89,11437373171306787553299),(93,30790016876566),(94,132505111470253),(95,1657386792527913033),(101,72846451637442726574948509),(103,7932879158553416450186),(105,103915124400267),(113,442401),(118,14631010331),(119,11585073224685896048666),(120,544756790485752738703819907216),(124,986374640459890742),(128,66498963705985443386523794),(129,7822338331537795268742),(130,7896156836882275721362),(135,15385147570105457541179),(136,534853270134576201759936684176),(139,76473745614134474224230584),(140,7674696811760307019912),(149,977399330532171927),(151,115456573587507),(157,76473745632143375913828466),(165,80273610948643),(170,1026919682631073959),(171,94018043199622),(172,1049459124130234482),(173,124804368777350),(174,1121509569061068915),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(183,229),(185,10201022497),(186,12766263911571834994770),(187,194621209362531),(190,118210990121095),(192,1058471271926030543),(193,11275657350),(194,15436406918),(201,9298280541963685781730),(202,103365435777184),(203,127008761233542),(206,7674678797362602967185),(208,74962293182703257513205928),(212,32342455320772237928497170),(215,11544125578),(216,15704875146),(219,1414190210337841178),(221,168799163856272483143475468785030770507810),(222,11437499272096353927190),(223,9150666053128802877545),(225,1085470876638576673),(226,132506990534801),(227,139104395690157),(228,62871669612204502599942280),(229,1139543212648317116),(238,1360118426768850985),(245,623996741871657937073822146674),(248,75264524574524632911257745),(255,777492843671939859775008243771),(259,371),(260,11289920813158069854226),(261,4206154918270511505435),(262,99517816004722),(263,12081062034),(264,2535600816705977789725482202652727),(265,12013682803),(272,30239925518358),(275,517946396431826966),(277,1062978720179241074),(282,120410952581174),(284,1139527816330846322),(287,2434136767347830231678982132613144),(295,57128238951367436309504136),(299,1117024664621220021),(305,30225580726326077036003368),(311,1139542662825025650),(313,1062978720179257458),(324,66801195282514881545879698),(329,564567458592767445992035500180),(331,7674638252319962136712),(332,614088687900872197106937569428),(333,16980582641),(339,179227241062471),(340,35063091916325800731099158),(342,14794739153262386675778),(345,544997684231733304),(348,1139531116678127770),(352,126454038577185),(353,846849518568709254457613541448),(356,936862535504175239),(358,8080367507011749019670),(363,1121530463406276722),(364,8486475169637500305608),(368,103366442352694),(369,343),(375,14026473504),(380,70730241089747271422132338),(381,517963990832963606),(382,108208048306936699987476518),(386,181425459003467),(387,181426532745291),(398,8707921672962785788108),(399,517973337956999210),(400,8117274542246364086412),(402,10402136086),(407,1288149350664634390),(408,1855545174051389472),(414,124258908258418),(419,47834259308566),(420,119856968712225),(431,120410953375858),(435,1085494517279621265),(437,12766281925970344239186),(441,1040450275071164439),(445,9150287690829002579996),(446,9187564041576375746741),(447,846853145309220564801958363154),(449,118211795902578),(450,118211795427475),(451,120410819158130),(453,136905640812658),(454,118211661160562),(455,120410684416114),(459,981901281160478835),(460,1035947770727260182),(463,1896143544348737592),(466,931043344219167655751412285492),(468,71333560125763489681776779),(472,1135039063197351991),(476,121510196109427),(479,381),(486,139104664068210),(489,108208010949533258513596454),(492,68916704763853643288092819),(502,1558365327502049362),(504,75264524628593670587252920),(512,75263491412736369298186390),(513,134155586650226),(514,287),(515,134155586912370),(518,62128514588697),(524,121510397894811),(527,134154512908402),(536,563012083009683516),(541,2515266406971510306941989988876316),(547,1099002567986659442),(551,129208120270962),(557,193520221225040),(558,193520221224992),(560,193519952724000),(561,111611974123661),(564,194620672491619),(565,194621209395299),(566,15705333875),(568,15705358563),(569,15436898419),(576,1117027411990839411),(578,1139531116543623282),(579,134705409843314),(582,7261360160768999016161786257309768),(587,139104933027954),(596,1085492868750647441),(599,309519165923802810023391191074),(600,76473745596098084139671666),(601,14362542103),(606,1693419988130136120),(607,1693419987324829752),(610,1693419988130267224),(611,1117024664621465800),(612,1080992019110232232),(614,1693419988130267192),(617,4612203994514123972650),(618,1657386792527724592),(622,1657386792527921232),(626,62871485216827957417484428),(631,986406526094942232),(632,1711436585126035516),(634,14020088496555383291949),(635,4103505916690493054526937070523963172245274690),(641,1657386792527921200),(643,16980517037),(646,1080994218401956012),(648,1135039063399170220),(650,75264524642111064458494120),(652,1711436585663037500),(653,1711436585662906428),(655,15436218407),(656,136905641074802),(658,1062974317032202355),(665,1117012560395837527),(666,986406529451376754),(671,1103499570611110003),(672,13872496542212319518776),(673,6174736416),(674,1017933926604423282),(675,30790016974870),(676,76171514199767063679664340),(679,1058472919313989746),(684,13724936101522781667380),(686,396360749821411350),(687,48384350666807),(688,623996741871657937073956601970),(689,8043753311868605218931),(690,1139534964968824946),(691,1058473471284658290),(693,413),(694,1026919683100868776),(695,66528238829624),(697,432),(698,420),(699,1135041810433212531),(700,1135043461982617780),(702,940940819941246109653683372112),(704,416),(705,428),(706,359),(707,931043344219167655751412547668),(709,15703916587),(710,124259646742642),(715,124259109585010),(718,1751936542622105623),(721,2147696662),(722,1062978720179503218),(723,8523377665534265466995),(725,76473745596115128784969842),(726,139098690838561),(727,9003029041347177382002),(729,458091013654947857162178830481),(732,614090803705735665615608791154),(734,563013732679901276),(735,124259378307186),(736,1058472920589443186),(737,990912325082046578),(739,213859441066002),(740,1035945575932575878),(741,216058464321554),(742,218257487577106),(743,14315123789751604543522),(744,222655534088210),(745,224854557343762),(746,1121515068901204082),(747,3874262143181686931474),(748,65288783476248604570755208),(749,3514655),(750,3547451),(755,2892057),(756,3514649),(757,3547417),(758,5906235424),(759,14020088512500852293692),(760,76171182131349938308202610),(761,3383583),(764,1121530462063755417),(767,1135041810500395123),(768,581901642342904170429692870770),(769,3187043),(770,1139547609419415666),(771,118211593576471),(772,517972787932479526),(773,66526628151328),(774,3547439),(776,1751936542890541083),(779,3449143),(780,63779392733266),(782,3547447),(784,76472970792321186748522610),(787,121510330515570),(788,3416379),(789,1139547610090455154),(790,9298276030114096889970),(791,71032952232058840738758770),(792,1693419988129865753),(794,58830449360938),(796,2515318406800869481699317691990048),(797,3187015),(798,30226503095057157787484189),(799,14315123812294747291714),(800,936862529195171882),(802,14942313105852063088706),(803,15052993570294320398402),(804,80273610948709),(812,1035926881885814886),(813,6174670880),(815,2842967),(816,3449175),(817,3514711),(818,65591900280288359054712972),(819,3383643),(821,3514715),(824,414375148330893334),(828,76171477031524700146016371),(829,124259244089458),(836,124258907996274),(837,3449191),(838,3481959),(840,32989308665882),(841,562999987039330336),(842,986406529921523826),(843,3416427),(844,8412701704137785655410),(846,1139547609687629938),(847,58827899101234),(848,8412683688093565943953),(849,1139547609687883890),(850,1062978720179298418),(851,9297861641219789971484),(852,1053922586415644778),(855,544997684231667760),(856,1139547610694869106),(859,68916926138282329018409110),(860,75264524660127115456929906),(861,1058472919582457970),(862,3221569574),(865,1085494517682217105),(866,445884953365118994),(868,596749969571990183645884940344),(869,563014282167058464),(870,8892398125847945208020),(872,68725584363552),(873,414381199336103968),(875,563016481593065532),(876,68725584298016),(878,50032946708506),(880,68727262249052),(881,32989308600346),(882,517946946456313882),(883,48384350666774),(884,623996742093032377856596467912),(886,1139540460714762354),(888,9335174029561080512725),(893,188030850195478),(900,1540278906014588953),(903,10470228001),(905,1099007517198532722),(908,66527433523256),(910,3209985700644520198170),(913,113260166905878),(917,1035945575932190859),(921,698121168188039223),(924,9335174021863828021362),(926,1711436585662898236),(927,119857237147681),(933,13893214406),(937,80273610948662),(939,80273610948666),(940,1139528917520367730),(942,113259496685702),(943,50031738748950),(946,981864992377716826),(948,132505983885488),(951,626472622171585122908642083016),(953,1017932277471658098),(955,563012083009585200),(957,128102769434758),(959,8892267487368991449233),(961,1135006073687965820),(965,1058466322847948915),(972,4611951758295341178902),(977,136353803870266),(984,8523364152535823220838),(995,990912328974811250),(997,571997215002210520882378014834),(1004,50583642456090),(1007,119861129461783),(1008,1666451723256750181),(1009,1121528812259319953),(1013,9335038907277064642675),(1014,1135043459364593779),(1017,981883686357368922),(1021,13872496542763753201751),(1029,517964540790104090),(1030,1585333595462623264),(1034,68916815462319288170643570),(1037,1058470171139219594),(1041,9150670557827942711496),(1044,626466576804567740067834151027),(1048,103365435662481),(1050,1139547610090717298),(1051,1139547610493419634),(1052,932356187030601873),(1053,626466576730762747728709083290),(1054,125359158403281),(1055,13893189833),(1057,522480784196984887),(1058,3449209),(1059,136903694655602),(1061,1026940026482163865),(1062,13872496542763753201752),(1063,126458467762203),(1064,517946396431958042),(1065,1058473471284396146),(1066,136904768397426),(1067,66526628208720),(1068,57181517660198),(1070,1135043461982658675),(1071,63779392602162),(1072,544999334170386520),(1073,1058466873409683663),(1075,74962256293719262832951494),(1076,118211393175687),(1077,1026940026280861894),(1079,1026937277300465809),(1081,3547423),(1082,1360143716006101034),(1085,13960339527),(1086,113812943978641),(1088,1121520566325100658),(1089,932354533937168470),(1090,1135043461982617785),(1091,1396146124410372123),(1092,118211527385238),(1093,72846340956976084891861126),(1094,12416606354),(1095,1585335794216992797),(1096,309517352276665844811805638690),(1097,1121523864993988761),(1098,76473745596093685287944306),(1099,103914385932346),(1100,1121530463808848073),(1101,549957784193497929607120731413282958934050),(1103,3514721),(1104,75264303281175584350568562),(1105,707150362641645626),(1107,139102986346610),(1109,1040449725382910154),(1110,1139531116141191322),(1112,2066283055127843782678),(1113,1121525514999603314),(1114,1292580927314640918),(1115,1585335794418778144),(1116,2547999),(1117,117658147283078),(1118,1139536064883155144),(1119,136353803870262),(1120,3416445),(1121,297135834677144667480610062360),(1122,14315123807345938333762),(1124,58827831918618),(1125,544999332492271641),(1126,1139547609419292786),(1127,8671010164368401842290),(1128,139102986379445),(1129,127008023118031),(1130,1585333595194130464),(1131,1139543210634641553),(1132,58827899101210),(1133,1058472916428152946),(1134,1053963273782313099),(1135,13208413754460270542886),(1137,8671010171516301705330),(1138,616563963442885808728456102002),(1139,1085494518957547689),(1141,126454307012635),(1142,1139547609688113266),(1144,8338896712343852466290),(1147,1135039063399211180),(1149,127007553347719),(1150,11585609206372699127834),(1151,136351858401432),(1152,3449203),(1153,986407080079573106),(1154,6494024117452704669832),(1155,968391028141899890),(1156,118211460325511),(1157,8080646800016091431062),(1158,126458467663911),(1159,2332704912893443004169322554933270),(1160,71032804604062505844662386),(1161,68725651472416),(1162,10551947470167238508569),(1164,75264229494198740293148786),(1165,1612345298024710199),(1166,3416435),(1167,455612715245090992391564951686),(1168,66526292607008),(1170,30225580726326077035995175),(1171,13651153631026661179442),(1172,8634112117636982063142),(1173,1085492868750647503),(1175,129207314800838),(1176,9335137998015013953709),(1177,139104597278781),(1179,13651108582383788974135),(1180,9335079442422691348680),(1181,1026922431410020487),(1182,1585329197416120397),(1183,11585073225236054728730),(1185,66498963705985443386458250),(1187,564565946254793216748472639623),(1188,108203325485551235583762470),(1189,9664389143),(1190,3911160149773751246920),(1191,13208922725540399218746),(1192,1058466323049865370),(1193,68725382578205),(1194,1139531116543705242),(1196,1026922431410020491),(1197,517946396499173398),(1198,127008023109834),(1199,128653330300961),(1201,9298280541963685331113),(1203,517972784979566618),(1204,1139543211641512124),(1206,7748434218219788238904),(1207,114363102093451),(1208,9187577558973267247304),(1211,103365301502086),(1212,139104060407869),(1213,9335137998015148269772),(1217,63225878470689),(1221,118211594494102),(1222,1139539912234213546),(1223,120410617782426),(1224,8670996655769617293516),(1225,138553095847963),(1226,563016481593032760),(1232,1292566082363932698),(1233,34760307054594133097775138),(1238,1121528813870252208),(1239,6936839130323467267478334730420246),(1240,139103053611165),(1241,1288061931168702486),(1242,1040456872678252694),(1243,1558314196654440474),(1245,477423346976571410),(1246,1139539913509396685),(1247,1139539913509298381),(1252,8523332624585558409270),(1254,55616491349509745386070151),(1255,563013732679901244),(1257,9187577559523492823249),(1262,118761685926023),(1263,113812741693515),(1264,8412683688093565460615),(1266,1288077325875019802),(1267,2515308503280075497729613917339700),(1269,1121523315976634537),(1273,129206576603275),(1277,1414189112973811762),(1278,1558296054712582203),(1279,1058466873409683661),(1281,132506923425997),(1282,136355549880457),(1283,1121530461929537689),(1284,1396163716999209010),(1285,1026924630164873363),(1286,9335151511563212128460),(1287,132506990280809),(1288,1040450275608510671),(1291,12987070844371237863453),(1294,2535600817311215543840439949131810),(1295,8523422707028097401039),(1297,138553096011869),(1299,3763460089247011454994),(1300,995410430440046736),(1301,1067478470241149130),(1302,1558357079889764378),(1303,544757697290793403921059741836),(1305,70427898814747242860322966),(1307,128657693171867),(1308,138548935098401),(1313,1040450275608436886),(1314,109417084915129657179521066),(1315,132506990485680),(1316,131956831289383),(1322,1085496717980950733),(1324,118207567044679),(1326,2973983),(1327,1121523865866567833),(1329,127008761258150),(1331,1040450275608019079),(1332,136354006221005),(1336,1657393389933232205),(1337,262474119626695491017844785186),(1338,118761684885527),(1339,1666466566462398514),(1341,98967590600762),(1342,1026942225773822109),(1344,1121523315238314134),(1345,564565645203929936007949082760),(1346,1085496717980852429),(1349,1121521666105204940),(1350,11544125595),(1351,1121523315976560841),(1353,1121521666105114777),(1355,136904768684185),(1357,139104060407965),(1359,127008761233513),(1360,1612416766616059942),(1368,130306826453197),(1372,6494033124652764766344),(1374,8523422702080295076047),(1375,129207314809039),(1376,1121528813870317752),(1378,1058466323519676623),(1379,1026940026482221263),(1381,129207784521866),(1382,136903694917813),(1384,8855486620552029077654),(1385,10470252679),(1389,1103511116020621519),(1390,8412701696994047139994),(1393,3689736170494453416007),(1396,128107064975561),(1397,119856968712215),(1398,1026942225639629000),(1400,129206509478033),(1403,14631419931),(1404,12685041810),(1405,132506990731433),(1406,1135039612953682121),(1407,132505044304017),(1413,1121523315305160857),(1414,98968060395691),(1416,12618090910408166268950),(1417,12618090910408166268998),(1420,810742502202212376),(1422,4206154918270847049755),(1424,1135043461982658740),(1428,136904701575337),(1429,9335151511563211866289),(1432,1058471271456170138),(1436,116009685147786),(1440,1026938926433222791),(1441,8707921669663579807883),(1442,132505044336785),(1443,1842008535437951003),(1444,98967590600758),(1445,85765866831899),(1449,129206643695786),(1450,120960977551507),(1452,64986551913254707258335368),(1453,103915124400182),(1454,1540279456911474743),(1455,101716369547318),(1456,8523422703179605336209),(1458,127008761233447),(1459,76472675437228434505547921),(1462,1026941125456904346),(1465,138553096519773),(1468,50180385245267462592258009073000398866),(1469,1612398074918617126),(1471,1040455773166624902),(1472,9335151499467107565724),(1475,1080985420496978064),(1478,11437499272096421175334),(1481,1044962121573064870),(1482,37887480728195765903539943364824760456),(1484,118211393167510),(1485,129758144512172),(1487,11585118260682304167978),(1488,1035947225669755014),(1489,9150666051479267508390),(1490,14832754893),(1492,129207784546474),(1493,62871706577752443885592712),(1494,13825703963),(1495,131951865233435),(1499,1630433370859986986),(1500,14631002247),(1501,9298244509318241452204),(1504,995415378779332754),(1505,65289410570967669760229511),(1509,8892262983769364078737),(1511,138553096110173),(1513,1053968764360220726),(1514,53199082463666751790989448),(1517,13577348635934797389872),(1518,53199119357155449502834823),(1519,7969898747490334834833),(1520,846776247560437913),(1522,1121528814205984944),(1526,14630174747),(1528,1117024664621359272),(1529,1630362445917470779),(1531,9150666051479267770541),(1532,129207314800841),(1536,9298240006262598221958),(1539,136353804386393),(1540,117661569843289),(1541,28455182449),(1542,1053959970750283865),(1546,66498483964537087903039633),(1547,65289927187896921448718471),(1549,1116991675178483832),(1550,1058472370632253579),(1552,896308694488260742),(1553,66196547657538609962229900),(1554,8117414155484147122321),(1557,1085495068377850032),(1561,124806650757288),(1562,1612345298024603689),(1572,11437499272096421175318),(1573,1053941280395296874),(1574,76472675473257231524511897),(1575,113261778665640),(1576,15436726311),(1583,1396163716999208998),(1584,103365905481785),(1587,76171219020334487643259057),(1591,986401578629161094),(1593,13356005721448725102651),(1594,11142315362309506523184),(1595,2028471241696026172677569921589257),(1597,14942425704639981224002),(1598,129207314800721),(1599,13208805619304965660710),(1600,65288783413198209518993543),(1601,15053106169082238533698),(1602,222109000056931),(1603,123617129618052973334986786),(1604,13208413754460270772279),(1606,1085487920612253835),(1609,563012083009732650),(1611,13960298640),(1612,1085496717511073962),(1616,810742502202245148),(1621,8523382168583667310797),(1622,132505043869801),(1624,8892398123648451748008),(1625,132506722099345),(1626,1135035763588415581),(1627,1396182408629731369),(1628,7018496128474099116123375454617626),(1631,1558295504352788539),(1633,12765664862997775466555),(1634,10469457953),(1640,10470162465),(1642,9150666051479267508358),(1645,157234122432534),(1652,136354072559643),(1653,138552290803805),(1654,98967925956720),(1655,10201727009),(1657,101166680875153),(1658,34759827313132582266470429),(1660,981888633891168346),(1662,1139543212648317117),(1664,1288149354020077590),(1665,1288149349859328022),(1669,1040450275608486038),(1670,1135039612953878697),(1671,761196308224680076),(1674,1080981568514555993),(1675,117657945448506),(1679,224306144018503),(1687,56825306493165181198278796),(1688,1139531116342124698),(1689,203417369329699),(1690,626472622171585122908306514120),(1691,13208337187767570735142),(1692,1085492868750631110),(1693,8892357580805170086086),(1698,8671010164919097753807),(1699,8707921672962785812686),(1700,65289853400915678338375816),(1703,954879131560116373),(1704,12416606359),(1705,1558296054712647739),(1709,199018785882147),(1715,1085497266461343889),(1719,1103502869683413146),(1720,127007486189713),(1721,15052993573043837698114),(1723,1026942225639669967),(1725,131956025983003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2202412 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b414e836501e1 0x3c613f81710ed2 0x6c2718525035d 0xcfc19d85270252) (w 0x5c427e8afb0666 0xce44a1410d84fe 0x13f40d78c9909c6 0x9fc0b884fd1686)) (q (w 0x158c056806e823f 0x9cc086811e815b 0x32c05380f102e2 0xad4056411f89fa) (w 0x125454684e0815b 0x94c1168123015a 0x247a0a0c27f02e2 0xc00480310132))) (q (q (w 0x138c24a81af015a 0xd0c19a81411736 0x14a408f84490886 0x3c40f98273021a) (w 0x32c57d80a702e2 0xa6c2a440a789fa 0x29e15a80cb014e 0x212a056c16f0575)) (q (w 0x5bc45e40cb82de 0x4360b783d881e3 0x21aa08fc16f10cd 0x5bc2b0414182de) (w 0x360b7800c831f 0x1a005c16f0015 0x5bc545400782de 0x6be0b7897a835b)))) (q (q (q (w 0x20f20e6c16f0b55 0x5bc53e41e982de 0x8b60b78a9283eb 0x2d02155c16f0b71) (w 0x5bc4da42b782de 0xc360b78b6c8577 0x24e218cc16f0ad9 0x5bc300433382de)) (q (w 0xcee0b78ac68673 0x2bb21a1c16f1255 0x5bc310436582de 0x2960b780a486d3) (w 0x12c21c8c16f0d31 0x5bc35c439382de 0xed60b78abc872b 0x1dba1dec16f15b9))) (q (q (w 0x5bc69d43d182de 0xf660b78d3487ab 0x1f2a1fac16f1075 0x5bc254440982de) (w 0x105e0b78b948823 0xfc2221c16f1029 0x5bc6bb43f182de 0xa4e0b782928897)) (q (w 0x2d82226c16f10dd 0x5bc028445182de 0x117e0b789e080a3 0x45a0aac16f02a9) (w 0x5bc50f411782de 0x11be0b7882888cf 0x24ea23ac16f1455 0x5bc52f447782de))))) (q (q (q (q (w 0x12a60b788948907 0x238a255c16f1661 0x5bc47244b182de 0x130e0b785148983) (w 0x282a265c16f1a71 0x5bc0c044d182de 0x137e0b789108303 0xdf2270c16f1321)) (q (w 0x5bc0f5437d82de 0x13e60b786a083d7 0x2a0a282c16f0d6d 0x5bc4a3450f82de) (w 0x145e0b789588a2b 0x25a2050c16f0141 0x6c20b7c2870892 0x14761418129006a))) (q (q (w 0x5140d88009013d 0x13428481d30a3a 0x319c61987690506 0x11c415a816f1a1a) (w 0x31c63b80c8813f 0x234633416f8656 0x1bea046c19317ca 0x18d20c9c7b9016a)) (q (w 0x1e7c15282a10356 0x28440088d0a8363 0xb3c3a580ca856b 0x3ec0934523856a) (w 0x109c338452583ea 0xa8c15289368a4f 0x113c54284b08a53 0x105432f86fa8a6f)))) (q (q (q (w 0x1eec3dc80f7016a 0xa8429b8181056a 0x6c43e0844f0546 0xa8465f44158f6e) (w 0x81c29442a18546 0xa8e3cf8415040f 0x124a103c2070f3d 0xa8c3df817f0b0a)) (q (w 0x246a151c2a5053e 0x60214fc2a5053e 0x2fe419942a5889e 0x1f243dd835f062a) (w 0xb3c3a581ac882b 0x16fc2334529856a 0x105229bc44f056a 0x1a343358c0b0542))) (q (q (w 0x14dc3df829f0d1e 0x81c17187c10326 0x1f0c3cf87b70362 0xcdc05641938546) (w 0x64e0c987868363 0x83c227816d0035 0xa7e208852c840f 0x3fe2118b5501fd)) (q (w 0x4da150c3f30a85 0x1dc1e442a39342 0x91458e8c5e85c7 0x64c439861d13ca) (w 0x10ac21489e6882b 0x157c03744298326 0x12c22a4c2bd059e 0x156e2278903137a)))))) (q (q (q (q (q (w 0x158605684b11485 0x351c27e80bd04e5 0x2f622782ab09fa 0xd7c05e858905ad) (w 0x12c41da856707be 0x299c16a88cf0b82 0x2fda05ec44f0006 0x4ec5cd82af1262)) (q (w 0x158428085a50616 0x4ee22785650ab6 0x241c688f1031d 0x95c103418f889e) (w 0x5b466a4207841e 0x158415782070c5a 0x63c22786890706 0xe0c1ed4207817a))) (q (q (w 0xaae258856104af 0x169415584fd040d 0x2f40c781570072 0xe622782ab1752) (w 0x1a241e788b31141 0x2f40048313032e 0x4ec01c844f0556 0x60c0b58b0c831f)) (q (w 0x246419e8853041a 0xe40c78157071a 0x113c1558ba9017a 0x277c20940398276) (w 0xf9407a8a26817b 0xdd417d85a3068e 0xedc16c413b8326 0x55e2ff82b10702)))) (q (q (q (w 0x60e0f583cd0e25 0x63e21388ed1969 0x23520f5c54b0805 0xfa4230420787ce) (w 0x90445c8136841b 0xb5e22689f28557 0x168a185c13d0e91 0xffc4814313816a)) (q (w 0x107c2a5851a876b 0x1e642fa81f71182 0xede13d80b51366 0x15e21e7c27104d1) (w 0x10a2209c3bb1362 0x117445b821b05ce 0x211433984bd097e 0x157415585f70be6))) (q (q (w 0x64c0d444fd826e 0x156e0c985cc8353 0x1742000c1930001 0x64c2e945618326) (w 0x13de0c984f68ac7 0xab221dc1930875 0x64c32242ad8326 0x15c60c988c48adb)) (q (w 0x171a2c2c1930c8d 0x64c2e545898326 0x16960c98a1c8b43 0x31ea2d4c193168d) (w 0x64c5bc45ab8326 0x16e60c98c828b63 0x98a2cec1930b39 0x64c30842638326))))) (q (q (q (q (w 0x16fe0c989248b77 0x18e2105c1930415 0x64c03545c18326 0x8fe0c9823e80d7) (w 0x18f22e2c1931ae5 0x64c25745c78326 0x6ee0c981ba895f 0x22422e5c1930c7d)) (q (w 0x64c0b745cd8326 0x1e5c52480ba82df 0x15bc09785468177 0xc60048030825f) (w 0x171a0c9c2891781 0xc5c1864289827a 0x174605885628b8f 0x17222e9c3550eed))) (q (q (w 0xd2a2efc3170006 0xf5a1a5c3f51112 0x3c4162835105ea 0x22d44f243b98772) (w 0x441a543f5816a 0xd2e2118425075e 0x17ee5d081e90699 0x1a22fec44519a1)) (q (w 0x32344e98cd10c16 0x7dc107817111ee 0x2b6c21e8627084e 0x11d41aa87c7158a) (w 0x138c55f8c1d08e6 0xd418b800900a2 0x1c0a034c5c701fa 0x284382851f0c12)))) (q (q (q (w 0x32341a985c9057a 0x1a423883170006 0x1c144b386f48c03 0x284395460b8de6) (w 0x171c074860b0c23 0x1842310c06908e2 0x18462e3806908e2 0x18d432984eb0609)) (q (w 0x162c3c2856317e6 0x1d445e987950f2e 0x160434b80b50162 0x9c41dc85b689d7) (w 0x2fcc136879d09ce 0x1e542c588fd0f0a 0x177407e80e917a6 0x171c2c086970ae6))) (q (q (w 0x347c304426d80d2 0x253c0bf85630946 0x259c3d787ab0eaa 0x2b4444988248773) (w 0x9c42d88831196e 0x1b9407781d7048e 0x5fc4288b8d0406 0x205c3d687470e4e)) (q (w 0x2a41dc8771100a 0x13ac037826d015e 0x18742ee868b0146 0x15cc2ba85a30c1a) (w 0x3a420586210c22 0x171c034860101fa 0xee4102824484db 0x89c3d587ad02fe))))))) (q (q (q (q (q (q (w 0x15d434585730c3a 0x18442ef83c30266 0x1a4300826d01c6 0x3312034c5c701d2) (w 0x2d407e80e9044e 0x1a44ae806f01c6 0x107a136c5c7062e 0x23741dd8505111a)) (q (w 0x33443878451070e 0x257445d80fd0012 0xc5c35d81390006 0x9b403485c7006a) (w 0x11444a585a284db 0x1a44ae806f01d2 0xee613685c7062e 0x1e5441383b70e8d))) (q (q (w 0x244c3da43b79192 0x22342ca83b70f46 0x7a41dd841f03ee 0x1a2446e8495084e) (w 0x241dc83870666 0xd4c41f80fd01d2 0x9b44ae806f069e 0x171c01a83170d76)) (q (w 0x24cc37143b780d2 0x14fc1fa858b0f0a 0x2419980f106da 0xd4c15e883f01d2) (w 0x1a44ae806f04da 0xcce2e383b7062e 0x1e143ce827b0dc5 0xc4c13dc58b0e6a)))) (q (q (q (w 0x9b407e80e90666 0xc5c034895d00de 0x149c43143138b8e 0x3a405a83f506da) (w 0xd3c1aa8353057a 0xc4c4ae806f04da 0xcce03485c7062e 0xccc490858f0f35)) (q (w 0x125423a84e115b6 0xc4c02884e316a6 0xd3c037835504da 0xd4034895d06a6) (w 0x108201ac3170b8e 0x16242b8405186be 0x1a61208541040a 0x237a136c4a71a6d))) (q (q (w 0x1da189c2b314b2 0x140a199c2df0656 0x15ac35e86ab0916 0xee615d806e876f) (w 0xfd613c81b709e1 0x1184174842b00d5 0x227c06480c708ba 0x904155861b0bd2)) (q (w 0x1182035c0a9027e 0x227c09b845d02de 0x2a409f85e90bb6 0x2442c485e082df) (w 0x4fc063806d0756 0x1a4105406d8436 0x1174230842b05ce 0x17ac2f9867f026e))))) (q (q (q (q (w 0x12fc10d806d0bca 0x5bc367861b0c62 0xfcc09f80a900d6 0x1f6c126871a80d3) (w 0x5be2c485ce80db 0x9061b681f510c5 0xeae2278cb10d49 0x4b2215c44f0d11)) (q (w 0x39a245c0470516 0xc7a116c25f045a 0x115440541bb8376 0x97e09981311622) (w 0x1752251c09b0159 0x1a5403044a787ee 0x129c517807903ea 0x13ae4c180e289c7))) (q (q (w 0x96c14e45058e2e 0x12bc393425b83da 0x1cbc39484c9005a 0x1c5c1c981c307f6) (w 0x95413f8855108e 0x1c4439080e302da 0x95609f870f0a0a 0x1c5c397810f0b01)) (q (w 0x96c1c9c271050e 0x1c7c09c82551632 0x13bc387850519de 0x11340304255827e) (w 0x11c0f384a709c6 0x141412a81710506 0x4fc3878cef0272 0x95647f8cf282e3)))) (q (q (q (w 0x1c7c0f683930539 0x21341d087d88727 0x115c1ab8ae30262 0x1abc248826d08b2) (w 0x15ac363817f0942 0x234a136c5750d16 0x1c9c137872f0ba6 0x1c9438d87290a6e)) (q (w 0x1c7c39083c304da 0x70c394829d03be 0x1cb41c98b1904fe 0x95409c84ef01c6) (w 0x4fc3878cef02e2 0x676226819c8387 0x107c1c9c36d0fb1 0x8bc4688223084e))) (q (q (w 0xa5438d819d04c2 0xa1c11c871701ee 0x33bc277871f0272 0x70c09f81710e1e) (w 0x8bc111841e84c3 0x8be2328c888447 0x2e4c33d87290e4a 0x2c640cf819d1966)) (q (w 0xdb443489770446 0x27f46a982950602 0x33bc38782550e2e 0x984397842d0386) (w 0x160c33584ef0e3e 0x1cb409c85750d16 0x1c6c071813f02e2 0x13ac0e1828f027e)))))) (q (q (q (q (q (w 0x11fc2e7417182e6 0x80c0d385390b12 0x67e362819d829e 0x9ac37181a704c5) (w 0x14620e1c5730bba 0x2e6c20184e70a96 0x6e227801a8447 0x9563a7837b0e91)) (q (w 0x592130c2270f41 0x372135c0b90062 0x9645ac826b049e 0x5c40f688310046) (w 0x2224081424f8272 0x18c28b84770092 0x35c0668ab900b6 0x40e14e81010136))) (q (q (w 0x40c049848b0019 0xdee143829d04a6 0xe8613f82830f05 0x122e023807d0205) (w 0xe8414e82530f06 0x4e40b8824f06f6 0x94c24587f286f7 0xdec2168cf9053a)) (q (w 0x109c127813902e2 0x29ec27580a086f7 0x5c4129848b9866 0x13265ee8166894f) (w 0x93c07d80fd094e 0x5c409c829d06f6 0xf741768062894f 0x36406b80cd015a)))) (q (q (q (w 0x4a461280490136 0x4e40b8829d094e 0x19e442f40cd884e 0xdb42bb85f90406) (w 0x129c3998420894f 0x30cc53d80a1051e 0x9c4143827f0506 0x38c213837b019a)) (q (w 0x55a066c24f02e2 0x1aa456d8c010986 0x9742fc85cd0bfe 0x1c0a586490406) (w 0x52c36b8c1a8297 0xe846198a7b0142 0x9fc14180d309a2 0x38c0b88271050e))) (q (q (w 0x122a0a5c0cd049e 0x52c14e8253049e 0x1920abc1710272 0x48c0fa80d71112) (w 0x132401880fd0252 0xa740b88157008e 0x2f7a0abc1390296 0x2dc049852507fa)) (q (w 0x4e40b8814b02ae 0x22c06d83da8297 0x11c4a18d2f082e 0x2405b8093001a) (w 0x113402484e482af 0x2ac1d78193015a 0xdee08083db07ba 0x32c06d81e91755))))) (q (q (q (q (w 0x1921bdc10106f6 0x40c08e8193089a 0x26c06c80d707b6 0xa74129815706f6) (w 0x13ac1c9877281af 0x1d943ab815b01ee 0x35c05c803101aa 0x5c414e825302ae)) (q (w 0x52c066824f0272 0x17e07b805e81ab 0x17c34480110eb9 0x17e53d80071866) (w 0x1b5449f81eb0e79 0x354c33686670bba 0x35e53d80f71866 0x2c8460d86d7088d))) (q (q (w 0x35c1b683db07fe 0x2be41d08c3300be 0xa0c06984d119f2 0x354138828704fe) (w 0x5c407180cd0296 0x2e44e6405f849e 0x21742258078819b 0x48c2248089046e)) (q (w 0xffc065852500fa 0x384012805300ae 0x15e04c80b716b2 0x3560f4896f00f1) (w 0x354109885d046d 0xffc1fe80fd1362 0xf40708123025a 0x33402b81690062)))) (q (q (q (w 0xcf201ec2530132 0x1e0c21680f70726 0x313a02bc3191866 0x306c136865916fe) (w 0x1fcc27580570952 0x1c00686490916 0x29ec6768c330016 0x38c0b883c3007a)) (q (w 0x79c0ef824f0272 0xdb419e405780be 0x1fcc21684eb01ae 0xe8453d8c330916) (w 0xa1c13f84d115f2 0x17c0f3805704e2 0x328202bc0e3049e 0x294025405f827a))) (q (q (w 0x2b2025c0cb01b6 0x1940e982ed0a16 0x59c068803f120a 0xfe4ee83db07ae) (w 0x33c27389050751 0x116422a857d01a2 0x22142b784cd120e 0x91c09c841f0a96)) (q (w 0x1b5436386730b32 0x181c62440cd8ad6 0x223406640d1932a 0x32dc2ab816e819b) (w 0x107c1f081f70ade 0xe1405b857907b6 0x38c06880cd00ce 0xa7412e82470366)))))))) (q (q (q (q (q (q (q (w 0x16640b8813903ce 0x210a033c5730c3a 0xdac39f40cd8d4e 0xdb406680d186be) (w 0x16642c1866b00ce 0x1d343a0873101c6 0x1cdc0f3829d04ba 0x5c4418805f0272)) (q (w 0x15ba033c13d00ae 0x1f642a580cd88aa 0xe0c39f8b8101da 0xfa06ac36d06be) (w 0xf6c05b8d510eb2 0x1d3c02585ad01aa 0x9743a6824700ce 0x17c09c81e7053a))) (q (q (w 0x4f402b81711062 0x12e27f8d66807f 0x5fc18980a30485 0x3561ff88cc80cf) (w 0x39c3ac809515f1 0x80c2e6407b80f6 0x4f466287310e82 0x1b9206bc95f01c6)) (q (w 0x38c1388cc50262 0x2f5208ec03f00ae 0x131c0d181850006 0x48e28082728007) (w 0xaf43a683ff07ad 0x119424784930942 0x43c39f80a106be 0x302c2c0817f0d1a)))) (q (q (q (w 0x5c4071822b0e8a 0x2f3a0a5c13d0e92 0x273c2ee842703fe 0x52c4af85730862) (w 0xa140e081cf1472 0x4f43a48cc504e2 0xda445682f88297 0x257c46c80e901da)) (q (w 0xff406580030246 0x8c12c807b01aa 0x52c02f828d03da 0x15c0b88139198a) (w 0xe08e803f04e2 0x19ec1eb849505b1 0x14b420883f90706 0x73c6b3852b148e))) (q (q (w 0xc0f9811d007e 0x32c03d40d582e2 0xa34011825911ae 0xc0f980d500be) (w 0x5c409c803f023a 0xefc278400380ae 0x2f3c208852d09ce 0xfe20f835f0706)) (q (w 0x14bc14c86cd01ad 0x17e401f84110a5a 0x8cc11882251472 0xa0402b816d04e2) (w 0x5c412981f3053a 0xf0202fc0030272 0x1ee2138bcf0702 0x1ec36b813d0e99))))) (q (q (q (q (w 0x17e401f805f07f2 0x8cc11882251472 0x7cc14e82710502 0xc12980570272) (w 0x43c39f403f82e2 0x95420f858106be 0x9c451c813d198a 0xa0411982250bf2)) (q (w 0x15c09c829d00bf 0xfc0b8800304a6 0xc129805e80f7 0x17e02b803f02e2) (w 0x1d12068c36d01a1 0x60c20380d5845e 0x19ac345895f01a2 0x1d342c18575095e))) (q (q (w 0xc2c07185f904aa 0x1d043988cc5007e 0x5c40018253027a 0xcf206bc0571472) (w 0x257c068818301aa 0x15d4257866b0d16 0x38c12a874d0b06 0x1d043988cc50616)) (q (w 0xe2a068ca39027a 0x35c11480d109d6 0xc02b8cc5007e 0x1d146a2873a81a3) (w 0x1aac26a8bdb06aa 0x139c065874d0ad6 0x1bb413783410bf2 0x3442d688a7079a)))) (q (q (q (w 0xc129813d00be 0xfc18581df02e2 0x5a2001c07b00ae 0x38448480b70062) (w 0xfe04c82530222 0xfc09582b7123d 0x94c0b680990df2 0x4e40b8800319a2)) (q (w 0x11dc00f8006807f 0xc4007401f8172 0xc6688171016e 0x3740cc829c80af) (w 0x3084086405f84b2 0x17c006804d0a1e 0x2ee402b800f0116 0x4e4093812d005e))) (q (q (w 0xfc0018cd102e2 0x118c19f8c96801b 0x107c37286f4805f 0x494074808b0112) (w 0xffc0658b21005e 0x38c268825901c2 0x7c02b828704e2 0xc668800d0506)) (q (w 0xbe09c8171007e 0x1c3437e86e5021d 0x49407485810dea 0x145c07080cb008a) (w 0x9c4071802f001e 0xa0c00f8057050e 0xfc0018cd1001a 0x3a006c13902e2)))))) (q (q (q (q (q (w 0xbe66880fd01f6 0xbc19084630779 0xa3c48f80dd0052 0x4e4141801f00ae) (w 0xfc0018cd102e2 0x242c0564029801a 0x32c06f8021002a 0xbc05c801f009a)) (q (w 0x340148127025a 0xc66881710272 0x2e45e1400d807e 0xbcc1ee401f87fa) (w 0x7c02b80df0053 0x5c409c81f507fa 0x7e006800319a2 0x1be2014c3fd0051))) (q (q (w 0xa4c1b28c2b170e 0xac12c819901c2 0x5c409c877b0052 0xa602b800d0006) (w 0x37c1fe8365170d 0xc02b8029001a 0x15ba017c13902e2 0x14c401780790fda)) (q (w 0x7a41f08247003e 0x1c2c1a083fd1362 0x3406f80cb04ba 0x15c01480dd19a2) (w 0x7e0b880030272 0x96400f852d17e1 0xd040f480dd04ba 0x4e401480df0196)))) (q (q (q (w 0xa54006817100ae 0x4e402b802901ba 0x32c1ee401f82e2 0x1be405c82d1174a) (w 0xc0b8801f001a 0x5f401980ac801b 0xa7412c80d914ce 0xf8425e401f8172)) (q (w 0x1c36d8c17108a 0x9c4141828f0a36 0x26c01f8139003e 0xc6688171001a) (w 0x1b6a00fc5990af6 0x34c28d803b073e 0x14740e9402984e2 0x2b451480a70a12))) (q (q (w 0x36428b80431112 0x15c0078029053a 0x26c3648343003e 0x340498139041e) (w 0xfc0018cd102e2 0xa60f7804e803f 0x1e003800b001d 0xfc01480cd003d)) (q (w 0xd7c511400b8006 0x34049820f083e 0xfc0018cd102e2 0xf84053401f8b32) (w 0x2b41aa809f08b6 0x2b2017ca470a5a 0x6841ee85090596 0x96400c80d91866))))) (q (q (q (q (w 0x139c2788271053a 0x19cc36a862d005e 0xa4107809b0ad6 0x5c400680930272) (w 0x15ec01f800319a2 0x662a6801f0b32 0x26c2cc85790016 0xc6688171001a)) (q (w 0x62005c03f0af6 0x5c4006809b0af2 0x334401f85990af6 0x283c26240198006) (w 0x146c28c845509ce 0x15ac36386d50032 0x2c123829d04e2 0x4e4001803f0052))) (q (q (w 0xa7412c80068017 0x334409c82870a0e 0xa0c00340198052 0x1c2c12e8037053a) (w 0xa400c870d0016 0x34049803f0272 0x2e0018cd102e2 0x2a5c12e826b1465)) (q (w 0x543bd401987fe 0x33a00fc0e507ba 0x64003801f0062 0x4e41ff825d152e) (w 0x5c40068093007e 0x15a003c00319a2 0xfb200cc1710172 0xc441de40299446)))) (q (q (q (w 0x160c3358028805f 0xa74089802f0b32 0xbcc056802b0332 0x26c1ed83dd06da) (w 0x3c09c801901ca 0x33440b8800d0126 0x541ee400f8006 0x5c409c80e5001e)) (q (w 0x89c37a400f8032 0xcec0998131083e 0x16ac0b140158df2 0x38c10780148057) (w 0x26c00385790126 0xc01f859919a2 0x3e0068171001e 0x19c00ac8830df1))) (q (q (w 0x15cc2ba861d0d16 0xf74383870b0786 0x91c00c800701c6 0x34007800b01b2) (w 0x32a006c00302e2 0x3e481835f1562 0xcdc38188ab0df1 0xf8406580a510c2)) (q (w 0x115443080148067 0xf6c1ee836d07da 0x160c335800f0066 0xf0c2db85b50a96) (w 0x260c00c80070e16 0x38c00587070dea 0x343868cd1050e 0x1e2003c1710006))))))) (q (q (q (q (q (q (w 0x1c2fe89b11732 0x3438686f51306 0x38c0018cd10032 0x1e226834e8007) (w 0x230a005c3ff11d9 0x3a4428400d8312 0x2b40458c14802b 0x2dc049838507b6)) (q (w 0xf7419d83de8033 0x115c0dc84f08067 0x15b426e850302c6 0xde2aa8a710b4a) (w 0xd6442b859b09b9 0x92c12484c5006e 0x1c6446086ab0d8e 0xde1f385810ad6))) (q (q (w 0xa0c13f8d0f1895 0x32d4108403b8272 0xfe210841f0fee 0x46417a80ad075a) (w 0x1e54001806f15f2 0xa1c41387ad04e2 0xa0c13f8c4b03da 0x214043803e8087)) (q (w 0x8b44128b210086 0x45402480e701ba 0x8c01d81210236 0x1eb44138c4b04b2) (w 0x9c4143827f0506 0x1e54001806f0272 0xee1a887d48047 0x28c33183cb057a)))) (q (q (q (w 0x176406e858307c2 0x26414e805500a6 0x4e40238c4b04a6 0x8c418800300de) (w 0x17ec2a48350807f 0x1e5433280dd003a 0x3040704043946e 0x1f52022ccf30a2a)) (q (w 0x1141f081e90086 0x312c04c8d2f025a 0x20c4001813919e6 0xa5a021c03f0046) (w 0x107a022c1e901b6 0x1eb444680b51892 0x12f42a582470f2a 0x19fc33b861d108a))) (q (q (w 0x1064030835508b6 0x4e4697812d084e 0x20941f38247007e 0x79c001806f04ba) (w 0x20c402182531896 0x312c0f385b30046 0x20c409c804304a6 0x2ac20940438046)) (q (w 0x312c0f38045083e 0x91c12e8253121e 0x106421388310f2a 0xe2a022cd2f01d2) (w 0xf84534823705f6 0x33cc14980e11896 0x20c3fb80b5008a 0x34bc3d680fb0112))))) (q (q (q (q (w 0xfc021809300fa 0x1bc09c80231062 0x1c9a011c7950006 0xaa011c023027e) (w 0x8c382402b8aae 0x974560402392be 0x13cc64384cc807f 0x13dc26e86cb0b72)) (q (w 0x1dc441281bf07de 0x208440b8023100a 0xad43ea40438746 0x354c3d6404587fe) (w 0xcb4335823f073a 0x1b642c186e105ca 0x30c01188050da2 0x11c405087f7031e))) (q (q (w 0xf0c3028827008a 0x17e42a583ff0af6 0x29d43ec404584ba 0xc43a340498b46) (w 0x28c05b89b30d52 0x217c1b683db13ba 0x160c2ed87ad0406 0x9742fc854b008a)) (q (w 0x1163ca802307fe 0x277405b80310d51 0x7cc382403187b6 0x136143829d1656) (w 0x249c42f88270a96 0x24740a2803106da 0x1e543d682030b02 0x14e65b85ce809f)))) (q (q (q (w 0x1b9407782770b3a 0x15e1018cdb01d6 0x208465b806714e5 0x15440d9828b038e) (w 0x217c29e8c4b104e 0x91c12c8253124e 0x1d1c018804f06da 0x1dc43d6820300ae)) (q (w 0x18744398795100a 0x11441285730bba 0x15d43458581123a 0x11b423387d48063) (w 0x11d2027c03107f2 0xf641ad88230dd2 0xfe41fe80cb008a 0x17e3ea804f0062))) (q (q (w 0x1eb402680570e8d 0x177441387050292 0x153412388730c3a 0x218415985730a96) (w 0x13c40b805f1042 0x20943ca88050ee2 0xc601883e1008a 0x8c2a180a11969)) (q (w 0x13e2388031009b 0x20c421782870e8d 0x312c05087050fee 0x141c2a18427114e) (w 0x11c40188023009e 0x109c1438102809f 0xe341448d530e8e 0x1fdc0a481f306da)))))) (q (q (q (q (q (w 0x1eb405087050ee6 0x19ac01888050ee2 0x13c1f084710b06 0x32d407b804880af) (w 0x15c3d680a10fee 0xc4011804f07c2 0x11ac246404f88e2 0xfbc1f585710c06)) (q (w 0x2014413804d14e2 0x208423888250786 0x1a2c2b586ab037e 0x10a026c8170aea) (w 0x17041f0804908a6 0x13435586c70b32 0x2843fb80f70ad6 0x205c02788210f5a))) (q (q (w 0x1e54011880508e2 0xc60188045104a 0xc601885230fa9 0x2d4011875f0f59) (w 0x1fdc3ca80310fce 0x2d401185a28087 0x1163ca80310fce 0xd14240829b0a19)) (q (w 0x16dc2da809b03a2 0xa1c62681270252 0x3a40758747028a 0x32026c7ad008a) (w 0x3bc122880d04ee 0x18a430b8673127e 0x33d42fa85f70be6 0x11143a380eb19b6)))) (q (q (q (w 0x20143b8804d084e 0x1f9c05a80c30046 0x1eb410180430062 0x9d4006404d8f2a) (w 0x24fc1fa8245101a 0x18a446086170ce6 0x1c742fa85f70be6 0x3610180b513ca)) (q (w 0x188c13c84f50559 0x146a027c2511186 0x13e027821d043e 0xdc42a983e30551) (w 0x8c1f2854280af 0x88202fc0310fce 0xefc02f804f0312 0x13441380570186))) (q (q (w 0x1f9c05a87ad0406 0x1dc440287950062 0x17bc13c816e809f 0xefc027824b0492) (w 0x209c061800d01e6 0xc43f387ad009a 0x1dc440280230f2a 0x2d43d682030a8e)) (q (w 0x3601887e70f2a 0x20143b885a90b89 0x1da027c0310fce 0x279202bc46105be) (w 0x1f9c3ca8023009e 0x1eb4202804f8062 0x134413800d086a 0xaf41aa803a80bf))))) (q (q (q (q (w 0x198433983cb08c2 0xee01185f70be6 0x227c5ae80570795 0xec4f285830cc6) (w 0x1f9c05a802300be 0x1e5440287710062 0x134413800d086a 0x16e42d485a2801b)) (q (w 0x1f5408280ad05ba 0x26c04984210846 0x8c4028771024e 0x1e5401887e7016a) (w 0x10e43a387ad028a 0x2792026c043084e 0x16e41f085a90076 0x2b401082dd01ca))) (q (q (w 0x4418b81050d52 0x108421187d5070e 0x8c40287710b86 0x1d1c21387e7016a) (w 0x9fc62582590872 0xc43ca804d0506 0x10e43a387ad028a 0x8c1928043001a)) (q (w 0x1e5401887e7016a 0xee07482cc8043 0x1e5405a8023008a 0x1a8c41283e70086) (w 0x84413800d050e 0x8601887e7084e 0x843a380eb0089 0xcb402740218f5a)))) (q (q (q (w 0x160c32d86e10bb6 0x209c01080230f5a 0x209412e85930a96 0xf8401887e707ce) (w 0x21cc01d89e4808b 0x2d4011845d0cfe 0x10c3ca80310fce 0x181402240218042)) (q (w 0x1f9c1f3882504ba 0x841f0800d0062 0x8c04b87ac801b 0x1fdc3ca800d0e4e) (w 0x91c15e82fc8043 0x28c008824307ae 0x80c05482448063 0x15cc30e87ad0142))) (q (q (w 0x11c440b817f0042 0x3439387950a52 0xd5443d87088043 0x8c2c185ed0cc6) (w 0x30343f387270f2a 0x863ea800d0042 0x1ac07b820309f9 0x20143b880a900d2)) (q (w 0xfcc3ca824d0046 0x343938021104a 0xcac2cf843a8087 0x12fc22e83a705ce) (w 0xa8c42286730c62 0x4dc2df85f70be6 0x9342ae82ab1162 0x232a022c0a907e6))))))))) (q (q (q (q (q (q (q (q (w 0x1e54010882507e6 0x1792026c00d0e4e 0x178404880c70ad6 0x93401187710b76) (w 0x2a4010882507e6 0x3cc00687270f2a 0x209c02685570aaa 0x844128043008a)) (q (w 0x343938795100a 0x353c612404f8046 0xa1c698844512aa 0x1140748705009e) (w 0x844128023100a 0x1e5402187f70e8e 0x10e3d6800d0e4e 0x2442a380750dc5))) (q (q (w 0xac2cf85e3034e 0xe9c0c8843b055a 0x18c425f82e90656 0x31c06488d508ba) (w 0x9342f286730d8e 0x1dc4205856b07e6 0x844128023100a 0x8543ca800d0e4e)) (q (w 0x17cc48a402b8086 0x1e5400687270046 0x10a2022c02b0fee 0x18c425f82eb12b6) (w 0x1b1c06488b708ba 0x1fdc02285e50ce6 0x93401188050056 0x8441283f30f2a)))) (q (q (q (w 0x10c10a800d0e4e 0x1c9c3ca80a90f5a 0x2a43ca402b801a 0x151a021c00d0e4e) (w 0x15b436085590436 0x11842f380c8808b 0x1c6402282e705d6 0x209402183f3049a)) (q (w 0x1e5400687270042 0x10dc21988050046 0xfcc465802b0872 0x343938021104a) (w 0x20941f985430f2a 0x8c00687270042 0x841508824808b 0x13e011800d0e4e))) (q (q (w 0x31c084810b127d 0x186c30a85e90c52 0x11402787ad1892 0x9341f9802b0086) (w 0x343938021104a 0x168a006c0230f2a 0x62c0ee402b81ea 0x20dc25d80f08087)) (q (w 0xcac171404591da 0x168c2a1866305be 0x1fc42f685830dce 0xcca027c2fb0ec6) (w 0x150c2f687cf0eb6 0x160c33183c90b46 0x18ec2e540578dce 0x198c58982df0586))))) (q (q (q (q (w 0x17e2c185430bda 0x6f2030c6d10e5d 0x17442e24067816a 0x17e02f813b0dba) (w 0x1312034c3590bd9 0x2fb402f406b893e 0xdd42c0891d1a66 0x17c05a813a80bf)) (q (w 0x160448e87e11a66 0x1cd202fc06f06ea 0x1e3c3a887850512 0x1bc2d180b50fbe) (w 0xf9c2e0407581da 0x1e3c2e0879a80ef 0x128401b407b8f26 0x20e05a878880fb))) (q (q (w 0x15e02b83e70fb5 0x11ac043c5630d0d 0x1cd4144878c8117 0x2463c787510f0a) (w 0x28c05a803900dd 0xf8417788d28073 0x15843094097856a 0x26610c80710412)) (q (w 0x27e46488d90ebe 0x402052ca2d069d 0x169c00c83970766 0x1e8a00cc14307b6) (w 0xee2055c3e1056a 0x1fa05bc0a3016a 0x113c4298a630946 0x10440d40b98962)))) (q (q (q (w 0x21f408f404186ba 0x308c20840c18a92 0x30e0a180470efe 0x15141c388db0855) (w 0xb1c41c40c7889e 0x3364bc88d88193 0x2d12067cb6500cd 0x3a402840d18602)) (q (w 0x34e2a185a3084e 0x168a06ac39100dd 0x35e1f3803b8076 0x28c06940d9816a) (w 0xb3c1af83e107be 0x36403740db856a 0xc9c4dd40d981b6 0x2c64058cc30162))) (q (q (w 0x35206ec3091419 0xf4206ac0a3016a 0x15941a184cb058a 0x95c05640df88e2) (w 0xcc50182c5035e 0x241c27c40df81be 0x1c0c0548af10e4a 0x81a073c0a30f26)) (q (w 0xf8402440ef98fa 0x1462024c42d0da2 0x215a07ac47f08fa 0x13fc0aa40bd817a) (w 0x174258831d13d6 0x12d4016844f10a6 0x2e03c800a805b 0x2e00580490fb9)))))) (q (q (q (q (q (w 0x1022022c1cd0089 0x17615782b107f6 0x72a017c0fd005d 0x324c3c040fb99fa) (w 0x3f60a781530ee2 0x4062c185db1a01 0x2baa081c06f016a 0x1861f083ff00c2)) (q (w 0x2fcc082c5611909 0x1f7414385b709ce 0x1f5414480490e76 0x1f343e7875b15ee) (w 0x2bc01c80790912 0x1e8408085810d2e 0x12203cc7890206 0x974575872f01ee))) (q (q (w 0xdb429d854b0b26 0x15d4480806107b6 0x6400f40618146 0x1cec13889b1028a) (w 0x1b9412e83ff1126 0x1d6c57b871b0512 0x2a0403087cd0f9e 0x28c05a80a900de)) (q (w 0x1e8403c82030202 0x57c4b3889a8033 0x1f3c144804904fa 0x16742b086330fb6) (w 0x2144372814f036a 0x15d4480848901ee 0x1bc3e680af0406 0x6403c8101016a)))) (q (q (q (w 0x11a200cc7890f42 0x1fb42e68539010e 0x80c3ad87cf0fba 0x226a00fc5751202) (w 0x21444b381a70ac2 0x15d430b8cb71202 0x313424040798406 0xa1c0a284450b6a)) (q (w 0x1e40748bad0572 0x2a4037871b003e 0x6424480b5015e 0x1d6c3d087cf0fb6) (w 0x20c46268c4e80f3 0x7c37c8287088a 0x16240a285cf0366 0x2eb4125824900da))) (q (q (w 0x168c2a380e901e6 0x1e843ad820300f2 0x6424487db0f9e 0x109c0668cea803f) (w 0x1c6c6378543001e 0xf8416a87a10faa 0xe4448183df01d2 0x2d4054806f06be)) (q (w 0x6400f80a30072 0xf8421f8408801f 0xd7c0698051131e 0x3a45d680d700de) (w 0x7c00787db0b46 0x29dc1ed400f8032 0x1c6c12e83ff0bf2 0x28c05a80a900de))))) (q (q (q (q (w 0x313a00fc7a10406 0x9c414e825b02ba 0x76c679814704d2 0x9145d682470df2) (w 0x80c00f85a31892 0x185c48085dd0f42 0xe600785750ae6 0x2a403783b50e35)) (q (w 0x2912028c0a3016a 0x2340d5813714ba 0x263c558802101d2 0x1742608465089e) (w 0x1e841af80a1008a 0x9746798c4e808b 0x302437c88471616 0x1bc01d872307c2))) (q (q (w 0x3c01c8051008a 0x2dc007c7890032 0xe617783508033 0x25c03783e7009d) (w 0x6400785a319d2 0x1b604b800e808b 0x94203cc5490071 0x21e2b0821d0c4a)) (q (w 0x6ac3be869f0086 0xfa41018c4901e6 0x1e403787a307ce 0x183407484ab001a) (w 0x15d42b985a30c2e 0x64022806d001e 0x76419885c48033 0x91c56085a90ff2)))) (q (q (q (w 0x1d8c1f08c4900ce 0x1f8402f804f0f4a 0x2dc2d1809700de 0x185c2b5800f0912) (w 0x11600c85751202 0xf840d682ef1955 0x3c05a806f056a 0x1ec2027c0450032)) (q (w 0x1b624482b507ee 0x1a7c0a68189010d 0x80c62480f300ce 0x164c1dd8d6e810f) (w 0x345c37a825d08a2 0x1e41f083e9010e 0x2a3c036806f0042 0x168c07484ab08da))) (q (q (w 0x15d430b8045009e 0x6600780190af6 0x268a022c05f0f19 0xf042a584c505ce) (w 0x2b41e38389012a 0x1d4c18482bd058e 0x1e3c47d834f06a2 0xd5401a80270ea2)) (q (w 0x248440684270656 0x12241b98045117e 0x198c2b586c70ce6 0x9c15a806f0b06) (w 0x13e00c879b001e 0xe637382bd0071 0xad4037804f117e 0x13e00c800f004e))))))) (q (q (q (q (q (q (w 0x17e5ad814505c1 0x1e74046c56908a1 0x9ea04ac9530de6 0x1cd407586f3011a) (w 0x186423281810f0a 0x17c39a8095078a 0x97402285930a96 0xad4037848906e6)) (q (w 0x9c0278b29001e 0x97402f40458032 0x1c541f4803880bf 0x1144d9873500be) (w 0x160c2ed804f1652 0x1e1401382b500de 0x1e7200cc00f0032 0x1cd40448a17090a))) (q (q (w 0xe3c2e180ad0842 0xd443a98309058e 0xd5421388fb069e 0x15ac3398921101a) (w 0xb1c0d84039806a 0xd4414385b70472 0xd54213879d069e 0x244490880d0d26)) (q (w 0x15ac3398019001e 0x3c01c87850f1a 0xaec037879b0032 0x2fb201cc00f0146) (w 0x1e6c03785a301ae 0x13e3af878c808b 0xe4022805f846a 0x281a01cc7850032)))) (q (q (q (w 0x114437940898a42 0xe412e8089011b 0x3a04ac00f0032 0x12cc12e8089011a) (w 0xb8205bc0190072 0x1a4c0a2879d050e 0x3363c687850122 0x1bc259825d016e)) (q (w 0x3c05182bb0072 0x109c2e189c8816f 0xd4106845d06aa 0x10fc21040d387d2) (w 0x4dc04680e9070e 0x236069867f10e6 0x2afc07f849701b9 0x117444784270f3a))) (q (q (w 0x17cc1aa8673135a 0x1cd40758cdb0aba 0x25438a83e9011a 0xd403780b70f0a) (w 0x3c01c8019011e 0x17c05b8785009e 0xe600c8785016e 0x1c2c232854508a1)) (q (w 0x340d580d90c6a 0x3a418684ab0602 0x6401c800f13ca 0x1eca027c40500de) (w 0x1bc05a804f01ae 0x6406d404f8072 0x1e2027c04f001e 0xe402fc00f07ce))))) (q (q (q (q (w 0x2d4027875f0ffa 0x1ba027c03900de 0x13c3d9803900be 0x18d2027c00f012e) (w 0x1a5c0d58d5b020a 0x3cc010805f8b02 0x1194440408d8602 0x76c2288635070e)) (q (w 0x23420a86f50f5a 0x3a418684ab0602 0x122405a85a30ae6 0x640278039001e) (w 0x1bc02e806c811b 0x13c00c800f011a 0x9746798d0280bb 0x23638f87f300db))) (q (q (w 0x3dc68b806d14f5 0xfa44238b29011a 0x3b42ed807907c2 0x1bc05a85a30b06) (w 0x13c01c8019001e 0x3c027852900ba 0x12dc473801a801f 0xbe157802e8033)) (q (w 0x49a01cca690961 0x13e147888d11b6 0x4600880850855 0x51404d804f01c1) (w 0x13e227858d0b2e 0x13e02780110b2d 0x1fa02ec3ff152d 0xf84603828d0126)))) (q (q (q (w 0xb4c2a4829d02ca 0x12740b6816b0336 0x4e453184991746 0x91c00780e30006) (w 0x2d40338c4902f2 0x1bc2ba861708da 0x1b600780e30006 0x1ed42a48a9f006d)) (q (w 0x1d543d980ab0f5e 0xc037806d0f4e 0x1b6236800f01c6 0x5941f08d49180d) (w 0xb4c2a480ad140a 0x127453184991746 0x19c6248179048e 0x185c23680b50272))) (q (q (w 0x38c001806f0aea 0x2ac06086f480f3 0x11b403687eb00f2 0xd400780e30006) (w 0xd1c1ba853280db 0x1e605a82bd0a92 0xbea03fc46d019d 0x1fc046c7a50156)) (q (w 0x15d430b80b500f2 0x3c071800300de 0x67400a406d80da 0xdb41bc821f12a2) (w 0x19c29e853902f6 0x15d42a386171202 0x24ba00ac0b50406 0x5407180ab0a92)))))) (q (q (q (q (q (w 0x1194071800300de 0x1b6036800f0302 0x23403cc4eb001d 0xc03780e3016a) (w 0x21a036c06d001e 0x12744b38549018a 0x31242bd846d0042 0x185c0338179016a)) (q (w 0x38c001806f0aea 0x60423280148043 0x38c001806f0042 0x13440934015801e) (w 0x1d5c1f080931652 0x38c09c82d30a92 0x5040724021801e 0x65c00b80130802))) (q (q (w 0x228c0104013893a 0x2a3c0fa801305a6 0xd4205800f0272 0x1e2c451401784ba) (w 0x11b418a80c9077a 0x5cc66286f5002e 0x1b4205800f002a 0x1e412f87a4802b)) (q (w 0xc03785830cc6 0xa7200ac015001e 0x5e0ef81d5079e 0x38c05a813104c1) (w 0x54007800300de 0x33e45f08348802b 0x8609c80f70fe6 0x1d5c04984d10a49)))) (q (q (q (w 0xd41b186c311f6 0x1bd43d081f306ce 0x1e466281730272 0x1e8a033c00f002a) (w 0x1e9201fc3e1007e 0x38c05a806705f6 0x1e40b9803f00de 0x560078003002a)) (q (w 0x19e210838708a1 0xa72036cd7103e9 0x16c55c811508ee 0x17c026405b803a) (w 0x151c20f82010a96 0x8a026c247111a 0x13414e827111b2 0xe1c063841d0602))) (q (q (w 0x170c03380e908a2 0x2d409c848900da 0x3c001806f01c6 0x27402c404d802a) (w 0x1a240ad8c3311f6 0x11441c3843f0b86 0x1340f681e70522 0x28e2026c015006a)) (q (w 0x165c242846518e6 0x4c446481f708a2 0x1a5c026830b12be 0x3c00a82a50b02) (w 0x11d4180805e809b 0xa1c2db82390402 0x1c141d888c9088a 0xa940268cd10262))))) (q (q (q (q (w 0x5400780e30912 0x11f419485c4809b 0x5dc1a98bf30a92 0x158c02f86850602) (w 0x23240a882010ac2 0x4c42c086970912 0x54001806f01c6 0x13a02cc00f0046)) (q (w 0x35c4056404f889e 0x140c68a40798082 0x13c6798b9b09ce 0x204389404f889e) (w 0xd1c027836d0e1e 0x153c24f82bd0a92 0x91c0bc801710a6 0x7dc0088a09048a))) (q (q (w 0x10425880790b2e 0x185c2ee8059089e 0x15ac2ba85730d56 0x1bc07180b50272) (w 0x4600a800f0006 0x17c200bc0f70df9 0xddc18089bb0646 0x1bc3868029136e)) (q (w 0x23ea014c4cf0006 0x25dc056801b05ee 0xa1c05c8239032a 0x1bbc01486b1137e) (w 0x4e42c1866b0dfa 0x113c0078cd119de 0x4402c8017002a 0x12bc3ee4011809a)))) (q (q (q (w 0x8c3eb80fd0f9e 0x9f40d98c4e802f 0x162438d86331062 0x7e4100813d027e) (w 0x2364464875b04e2 0x166413781310df2 0x8c0088015002e 0x39200bc00f01c6)) (q (w 0x7dc123833d1672 0x940bc82450486 0xc3c19c80ad14c6 0x2b2a012c44f0636) (w 0x1c6c01285f1005e 0x1be409e813f0e76 0x185c22780b50272 0x96001806f0aea))) (q (q (w 0x159c0cb82ff1901 0xd1c5ae82bd180e 0x7dc123833d06da 0x298c0bc82450486) (w 0x1ac44de8039015a 0x15d43318617004a 0x38c05a81390b06 0x31c227800300de)) (q (w 0x5400b8011001e 0x2b2c004842a804b 0x26dc3ec830106da 0x19ac22787dd16e6) (w 0x1aa004c7cd0b06 0x16bc1f3801b0a96 0xa1c11c87db1062 0x1cec38d80090d62)))))))) (q (q (q (q (q (w 0x4c437c813d027e 0xc037856b0d8e 0x5c2278011001e 0x31ba008c025002a) (w 0x1c6c18083bd00b6 0x7cc1b3805f0e76 0x1be4100813d027e 0x4e424481311192)) (q (w 0x38c0118011002a 0x25b200bc059001e 0x17143ed8b5d06da 0x1c6c181824704ba) (w 0x7cc02f8563053a 0x8043e787cd027e 0x1be4138815103ee 0x5c09888d91192))) (q (q (w 0x8c2c1866300b2 0x1bc07181390912 0x4400a800f0006 0x662278018802f) (w 0x113c0638a550159 0x3dc13886908037 0x15241d58533053a 0x5e4429854f0972)) (q (w 0x7dc2a38245048e 0xe5454280ad0b2e 0x15d430b80b50272 0x5422780190036) (w 0xc03780170022 0xc72011c00f01c6 0x3b401080a709fe 0x12e41d580090272)))) (q (q (q (w 0x8c016862f0072 0x113c07d80190036 0x540078003002e 0x1b403340098022) (w 0x1ddc44b812c8023 0x77c02a841b0136 0x16c1a98355089a 0x4445182d311f6)) (q (w 0x4e43d0840b0f5a 0x1bd40b98cc5002a 0x4ba008c00f0012 0xdc5ae857f06da) (w 0x1e9c05a87b30f46 0x1bc2c186630eaa 0x77c28140178006 0x9742c8829d093e))) (q (q (w 0x13c42a58271002e 0x4e4274842d0dc2 0x1aac0048173002a 0x3c071856b0daa) (w 0x28142a4849a802f 0x113447d806512ee 0x11c12e87a30f42 0x8e42218cf303ce)) (q (w 0x1ed444b826f1062 0x1ebc00887a5002e 0x5407180030272 0x1eb466281730dea) (w 0x1e82008c00f0012 0xfc2af82bd15fe 0xc03780e30022 0x2400786f502e6))))) (q (q (w 0x38412385468023 0xcf4049808503ee 0x4a00bc44f0856 0x2d7415e87a304ba) (w 0x198c00b836d068e 0x38c05a81390b06 0x104258800300de 0x33140b986f5089e)) (w 0x540088009001e 0x4c0090f42 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,26910933010),(1,1761313),(2,85771570905110),(3,116562125734033),(4,231),(5,5050859798153757913320829321740314),(6,1917034),(15,13651712124109699080215),(19,14563565622),(21,50029926727699),(24,59489240974911546821687636308655530022),(25,118211393142934),(26,14698537099),(29,986336702744494102),(30,532371043084753985566204436625),(33,166030081343529),(34,1117010358956195862),(36,968342645468561434),(37,8892389103251701997713),(40,9187464950283099365399),(41,7870342485614900700145815564681250),(43,1117005963124277270),(45,53198639728297634660753543),(46,136904768675993),(47,4206339590045965967378),(48,41875732727023000396652448259709796375),(52,62128313147424),(55,1753174),(57,50032745381907),(58,119861130002464),(59,307045703955184262902748733472),(61,614087777295482460293313249312),(62,2535600816101920748820185536020513),(65,13825138711),(68,1121513417552896114),(69,513468638280564754),(72,14631010358),(76,4206132398073284149271),(79,282282671080314557489672880154),(80,124259512541298),(82,12766083761537345609754),(83,8892389108201450373277),(86,14228750536),(88,7017998481112405523203669467807767),(89,11437373171306787553299),(93,1080990361922764822),(94,856717076402103846617521774618),(95,1657386792527913033),(97,72845861084894750093549713),(101,119311441690777),(102,8043609162587279114272),(104,132505043869771),(106,986372988440338455),(107,986354844686352406),(111,626472622171585115761480482930),(113,442401),(115,71032878373021097397108759),(119,106394143082204136831901728),(120,139103053766856),(122,208915598712892),(124,986374640459890742),(125,139104396075234),(126,138554169499683),(127,990912328102019210),(139,9335174025161289031864),(172,1049459124130234482),(174,1121509569061068915),(185,10201022497),(186,12766263911571834994770),(187,194621209362531),(192,129207784661199),(207,7504776297393838909698970917077010),(212,3948053620326769426450),(214,136903762043084),(219,1414190210337841178),(221,2515303549404408924402198767779874),(225,3689619063158836887578),(226,132506990534801),(228,62871669612204502599942280),(248,75264524574524632911257745),(250,121510733349021),(261,513442246847520795),(263,12081062034),(273,940905462587521425004127207484),(282,120410952581174),(284,1139527816330846322),(288,8670956116774759931987),(305,3689614557359917858856),(311,1139542662825025650),(317,1135035759427239962),(324,450409994475814941),(333,16980582641),(335,1085497266796888209),(339,179227241062471),(347,118211392749703),(352,126454038577185),(356,936862535504175239),(358,8080367507011749019670),(363,1058462474557333643),(381,517963990832963606),(386,181425459003467),(387,181426532745291),(390,120410416431258),(399,517973337956999210),(407,1288149350664634390),(408,1855545174051389472),(414,124258908258418),(417,132505379938511),(419,47834259308566),(421,76472638732917312979542170),(431,120410953375858),(446,1121528812863586485),(447,846853145309220564801958363154),(454,118211661160562),(455,120410684416114),(460,1035947770727260182),(466,931043344219167655751412285492),(475,4169450606049607680042),(478,986399382491603098),(489,108208010949533258513596454),(490,1085484072322023622),(504,9187564034978970435768),(513,134155586650226),(518,62128514588697),(532,307044495029306095980255969332),(550,116562259992721),(559,968390482009923719),(567,76472712537912401219207283),(568,15705358563),(569,15436898419),(577,136904768585881),(579,134705409843314),(597,129207314800794),(599,37783101309057959738138658),(601,14362542103),(617,4612203994514123972650),(623,8670956120073764397170),(624,1058466323519627468),(629,7718002721),(636,968390482010407057),(646,1080994218401956012),(648,1135039063399170220),(655,15436218407),(666,986406529451376754),(673,6174736416),(685,26642497554),(687,48384350666807),(688,27179368466),(689,27447803922),(693,413),(696,1747451636638908488),(697,432),(698,420),(699,1135041810433212531),(704,416),(705,428),(706,1837523629186318408),(707,931043344219167655751412547668),(708,26105626642),(709,15703916587),(718,213858702868503),(720,26374062098),(721,2147696662),(724,224854087581723),(728,6125535306748698970788585317613586),(733,213858971303963),(734,563013732679901276),(738,1837523629521952844),(740,1035945575932575878),(741,1747451637243011144),(742,37782879916581337575079970),(743,14315123789751604543522),(747,3874262143181686931474),(749,3514655),(750,3547451),(758,5906235424),(773,128652525068314),(774,3547439),(779,3449143),(789,1139547610090455154),(790,9298276030114096889970),(794,58830449360938),(800,936862529195171882),(813,6174670880),(817,3514711),(821,3514715),(837,3449191),(841,562999987039330336),(843,3416427),(846,1139547609687629938),(862,3221569574),(873,414381199336103968),(878,50032946708506),(882,517946946456313882),(888,9335174029561080512725),(913,113260166905878),(924,9335174021863828021362),(937,80273610948662),(939,80273610948666),(943,50031738748950),(977,136353803870266),(995,990912328974811250),(1009,1121528812259319953),(1021,13872496542763753201751),(1041,9150670557827942711496),(1048,103365435662481),(1050,1139547610090717298),(1059,136903694655602),(1063,126458467762203),(1064,517946396431958042),(1068,57181517660198),(1073,1058466873409683663),(1082,1360143716006101034),(1091,1396146124410372123),(1093,72846340956976084891861126),(1099,103914385932346),(1100,1121530463808848073),(1110,1139531116141191322),(1119,136353803870262),(1124,58827831918618),(1132,58827899101210),(1135,13208413754460270542886),(1141,126454307012635),(1152,3449203),(1153,986407080079573106),(1155,968391028141899890),(1158,126458467663911),(1172,8634112117636982063142),(1175,129207314800838),(1182,1585329197416120397),(1188,108203325485551235583762470),(1190,3911160149773751246920),(1191,13208922725540399218746),(1192,1058466323049865370),(1201,9298280541963685331113),(1203,517972784979566618),(1208,9187577558973267247304),(1221,118211594494102),(1222,1139539912234213546),(1225,138553095847963),(1239,6936839130323467267478334730420246),(1241,1288061931168702486),(1266,1288077325875019802),(1277,1414189112973811762),(1279,1058466873409683661),(1281,132506923425997),(1341,98967590600762),(1357,139104060407965),(1360,1612416766616059942),(1381,129207784521866),(1382,136903694917813),(1384,8855486620552029077654),(1385,10470252679),(1396,128107064975561),(1400,129206509478033),(1403,14631419931),(1406,1135039612953682121),(1444,98967590600758),(1445,85765866831899),(1454,1540279456911474743),(1455,101716369547318),(1459,76472675437228434505547921),(1465,138553096519773),(1469,1612398074918617126),(1478,11437499272096421175334),(1484,118211393167510),(1485,129758144512172),(1487,11585118260682304167978),(1495,131951865233435),(1499,1630433370859986986),(1501,9298244509318241452204),(1509,8892262983769364078737),(1513,1053968764360220726),(1526,14630174747),(1529,1630362445917470779),(1532,129207314800841),(1540,117661569843289),(1550,1058472370632253579),(1562,1612345298024603689),(1575,113261778665640),(1576,15436726311),(1583,1396163716999208998),(1584,103365905481785),(1593,13356005721448725102651),(1594,11142315362309506523184),(1599,13208805619304965660710),(1609,563012083009732650),(1622,132505043869801),(1625,132506722099345),(1627,1396182408629731369),(1628,7018496128474099116123375454617626),(1634,10469457953),(1645,157234122432534),(1657,101166680875153),(1665,1288149349859328022),(1715,1085497266461343889),(1725,131956025983003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2202412 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e5c2c58c930f39 0x207a007cbd30f2a 0x5340bf88010b9a 0x3c1018967110e) (w 0x2a6a007c5750c2e 0xbcc1a64011888a 0x3c4220844d0392 0x1bcc00880ff087a)) (q (w 0xc7c26c84e70602 0x1a5c0d5879317a6 0xd4004800f0b02 0x1c0c5b3850c8027) (w 0x22b43a284450022 0x221c07480eb02fe 0x185c009820312ce 0x4e004800f0aea))) (q (q (w 0x28c259846f0695 0x1cd407f8cdb01e2 0xc0437980110292 0x2f4c18f84d909ce) (w 0x160c2ed81ab0f26 0x2400785810d2e 0x560068013006a 0x5fc3a281470e05)) (q (w 0x80c4b3888701d6 0x185c0068013002a 0x221a009c0090aea 0x80c4b3801598a2) (w 0x15d430b80130f12 0x18da009c009001a 0x1c40fe827d0ac2 0x1d7c4fd88d9036e)))) (q (q (q (w 0x1e345f6831f020e 0x6ac3c987510122 0x2427585730bba 0x664868886802f) (w 0x5c101896713f6 0x177400785990026 0x242ba85730c2e 0xb243a9400f801a)) (q (w 0x10941de838f06c2 0x16c2594013806a 0x4c07480f90b46 0x2d2c13d4017828e) (w 0xedc18081df002e 0x1e742748c7309ae 0x1a5c00780a10f12 0x1e5c37987930b02))) (q (q (w 0x24238800d0356 0x18ac1c7820e802f 0x9bc03b879b106a 0x1e3c3cb80170b32) (w 0x3c050806f0f26 0x207a00bc00908e2 0x204a00dc801095e 0x914132826301ea)) (q (w 0x31d40bf81e303c2 0x942010c0fd0036 0x2e7c312802387d2 0x158416680d70086) (w 0x843ba80bb105a 0x15ac36a800d0356 0x177430685750c2e 0x3cc07480b50ae6))))) (q (q (q (q (w 0x862c185db13ca 0x11140088bb70845 0x78c0f082628023 0x5fc1228baf004b) (w 0x443a2874118ea 0x27944d980e90042 0x340d58017016a 0x176c00780a100de)) (q (w 0x18342ba86170b06 0x11c42c086970ae6 0x6c40c40178012 0x77c63082428043) (w 0x84014cc7502fe 0x232446c815104e2 0x18342ba86170262 0x8607181390ae6))) (q (q (w 0x17c1bf82a70609 0xa432b86510c96 0x9c4000855b0b42 0x232446c81510402) (w 0x4e407180b50262 0x198c30b860d002e 0x1bc2c185750ae6 0x24238840b0142)) (q (w 0x27a000c00f001a 0x345f6878d0ea2 0x12ba00bc001001e 0x35ec4c987630fe2) (w 0x11e4247402d81ee 0x1a2c00d802508f6 0x6ac35e81510aea 0x20b402487f88037)))) (q (q (q (w 0x2324037823d0036 0x176c01689e50b46 0x94443401b8b06 0x35ec63a817f0fe2) (w 0x15d430b884f01ee 0x98a016c5730c1a 0x5d41d2847b031a 0xdb40dc827d020e)) (q (w 0xcf435e86370d82 0x8f411d85610c56 0x2bc0a881f703f2 0xb42d188c911b2) (w 0x1b1c335801b0b32 0x11c400b856b0b06 0x3c00681ab0012 0x13b413e40018002))) (q (q (w 0x20640bb813d17e6 0x158401486850c6e 0x185c30686970b32 0x5440fc820104e2) (w 0x15d42b985810042 0x4c405a88c911b2 0x4e4001806f01c6 0x34004800f0002)) (q (w 0x1fd4024881e8003 0x80c0548060801f 0x1e5c45f807a802f 0x8662882448037) (w 0x423981810029 0x242ba86170406 0x313c0ae87da802b 0xa742e781e7196e)))))) (q (q (q (q (q (w 0x5244188247043a 0x9c40d3859d171a 0x1f3c628871b0df2 0x5437288510eb6) (w 0x40c080210152 0x2423985750c2e 0x3dc00c40158406 0x80c00485750c2e)) (q (w 0x2b4408b80328033 0x5c00f8187131a 0x24000857b04a2 0xb612380a90146) (w 0xbe3e780530fb5 0xcc414483071971 0xd6415880f0ffa 0xb401a8cb7033d))) (q (q (w 0x187c3198651043a 0x75c2c4855b171a 0x53c0d281a703b6 0x1b9442880af00de) (w 0x5400c85a313ca 0x15ac00084cf0406 0x185c2c1866b0bb6 0x21d200ac5751202)) (q (w 0x1f5c00cc267004a 0x12ac01087d30f9e 0x15d430b80e901aa 0x1c6a012c5730c1a) (w 0x109c43189ff0196 0x240c1af83e10a86 0x279405180a900de 0x160c2ed80250b46)))) (q (q (q (w 0x4d400c8244804b 0x213c6bd890d0fe2 0x18342ba861701ee 0x1c6a00cc0090ae6) (w 0x22a005c7cd0016 0x12843ed402d82a6 0x1f5c628800b091e 0xd62ba868b0fa6)) (q (w 0xde019817f16f5 0x1bc016803501ce 0x279405180af0152 0x5401280190b46) (w 0x160c2ed8001099e 0x5600485750d16 0x665f681810f11 0xf6c378857712e1))) (q (q (w 0x1a2012c2b1159a 0x1cc2b1403587de 0x1e6c01a8585129a 0x1bc27c839b004a) (w 0x6043c686dd0162 0x1e2437980a315e2 0x160c33580190b46 0x242678473004e)) (q (w 0x9e3cb87510f1e 0x1e2418a80130de5 0x3a40758bed0e6a 0x97404480068027) (w 0x19cc077879b0de6 0x12cc3c4856b062a 0x13e201cc23500de 0x1e7457882870472))))) (q (q (q (q (w 0x24402487890de6 0x4c01c803f8f1a 0x10600a8001004e 0x109c3ce869d0035) (w 0x1bc03a86d30d26 0x9c01c878d0082 0x168c0048001002a 0x400a80270026)) (q (w 0x2b4c12083468027 0x2fe449785c9057a 0x4a00ac3150956 0x1284128401b8262) (w 0xb4312848f186a 0x90c05981f90ac2 0x1f4c3ad8c51048a 0x15d434586170fae))) (q (q (w 0x13ac00a8027816a 0x2400084cf027e 0x38c001806f016a 0x13ac00940158026) (w 0xc03e806e8083 0x113457480ac8087 0x11e12e80890906 0x1b042e584ad0b0d)) (q (w 0x2f42b08589085a 0xf2415e837706de 0x11c40e83e70abe 0xb043fa870315e2) (w 0x1b1c400876d1032 0x160c33586630ad6 0x38c001806f016a 0x98c0dc85b0809b)))) (q (q (q (w 0x216461a847b0386 0x2cc0a881f9005a 0x13e0bf82450486 0x10400d8027009a) (w 0x15cc30b868b0c1a 0x2400084cf0aea 0x38c001806f016a 0x6009813f002a)) (q (w 0x24bc05684df05b5 0x4440f401397f2 0x5fc40088eb0b9a 0x3dc443814d121a) (w 0x6ac4b3820301d2 0x160434b85750c2e 0x91c1f840158012 0x90c38583e10842))) (q (q (w 0xec06b81f50612 0x2bf4186851f00de 0x1468180110142 0x11c407486f9026a) (w 0x185c2c185db0356 0x242c086970aea 0x2a844454005802a 0xadc0ef8907057a)) (q (w 0x1bc35e86eb0066 0x1c0c37c80a30152 0x23242d189e5047a 0x160c2ed81ab000a) (w 0x5400485750d16 0x35c30f8022800b 0x16ec0c5806f0076 0x31d405081f90486))))))) (q (q (q (q (q (q (w 0x2bdc0108c510eb6 0x18342ba86170fa6 0x2400a81350ae6 0x359c27386408023) (w 0x7cc0d5801106c6 0xa24024827c8023 0x124415e80328037 0x63400d87f50f9a)) (q (w 0x18cc0dc81e502c2 0x167435e80a10c1e 0x7e411e80a300de 0x23642d189e502a2) (w 0x5400280111192 0x160c2ba85db0d16 0x6ac00484710a26 0x16a43298304800b))) (q (q (w 0xc7c194875101ee 0x4600481ab0f26 0x4430581c50f11 0x2f4c18f863509ce) (w 0x2400287930356 0x2f2c4238b488023 0xec3c487e307c2 0x1bcc0a38135008a)) (q (w 0x2fb439a823500de 0x56008800501d6 0x232446c80990b45 0x143a88011002a) (w 0x2432002c001001a 0x4d401082450302 0x11cc07b85750c2e 0x60400f40118406)))) (q (q (q (w 0x1bc2ba80171202 0x1423980fb016a 0x124a00ac0090002 0x3c15e84910bae) (w 0x87401781810066 0x69c2ce81db171a 0x1b9430b868b029e 0x80c239857510a2)) (q (w 0x2d403780af0146 0x423980fb002a 0x168c00480050022 0x4600480050022) (w 0x1a2c00780370015 0x280c0d6400b8aea 0xa6c005890300a2 0x2d403780a90146))) (q (q (w 0x133c0578009005a 0x1f1c26d88228017 0x150c2f6842706aa 0x240c1af83e11316) (w 0x2dcc2a140158142 0xaf41ee803307c2 0x1a2c007817f0926 0x241c14f400f8aea)) (q (w 0x37c37c871b03e6 0x2c00a800f09f6 0x2bc05184cf005a 0x2405a806f0152) (w 0x7cc295400b826a 0x12ac0ac84db0df2 0x123a007c0a10a6a 0x2bdc48686fd195a))))) (q (q (q (q (w 0xb40078015909e 0x133c00485750d16 0x30c627400f81d2 0x51c0f880a706fa) (w 0x1c8c02b83e11812 0x1bc25582cd0df2 0x1a2c0168015002f 0x3a426780090aea)) (q (w 0x2c07b80f3001e 0x168c00080050022 0x1400080110016 0x462398018801f) (w 0x6041b180a50f19 0x19ac00887890de6 0x11cc07d85830f3a 0xef444c879a8023))) (q (q (w 0xc5407784e1090e 0x19cc501818112a2 0x1bc00b856b0106 0x3ac5f68735046a) (w 0x4007801101d2 0xfa00ac0050012 0x40078011046a 0x5e00a80050012)) (q (w 0x1bcc5af81f30095 0x1e242598039019a 0x5400b806f0b46 0x24002800f0022) (w 0x3e27580058002 0x17c38180d10fa5 0x236410082710052 0x185c30681311192)))) (q (q (q (w 0x400685750ae6 0x1bc05a80090272 0x3c00280e30006 0x460988004801b) (w 0x30d414e82710385 0x2cc121802d048e 0x1f4c3e78c5103e6 0x15d434586170df2)) (q (w 0xbc400e82da802b 0xd8c659835100c6 0x4e4160870303e6 0x183400a804f0006) (w 0x15d42b986170d16 0xc03780b50272 0x34267801101c6 0x140008009001e))) (q (q (w 0x1626981ba8003 0x91410281fb0351 0x1c5a006c5750c2e 0x2d4054806f00ba) (w 0x12943d98005001a 0x253c4948949093e 0x1a2c3d687550f4e 0x1eac3c2817f0aea)) (q (w 0x1ce43d9400d8012 0x13e415e833511be 0x1243da8033000e 0x241c3d287a1026a) (w 0x2a403787170142 0x1a2c23880a3016a 0x1eac37a817f0aea 0x1ebc00687850012)))))) (q (q (q (q (q (w 0x85c10540078002 0x168c007c2450486 0x5fc00680070023 0x15d430b87850f56) (w 0x1e00087af0012 0x225c137883114f5 0x11542de400d8f6a 0x100c1b6854b16ba)) (q (w 0x7dc679800d067a 0x11c462f8245048e 0x185c2c186630f5a 0x2d43d780090aea) (w 0x33143c2800300de 0x400386f502e6 0x243c287ab02fe 0x6a4002400d8002))) (q (q (w 0x24a4252820503f6 0x1e9c0bf894f048a 0x1eb43c287ab0eaa 0x342ba868b0c2e) (w 0x1c001806f016a 0x2400087850f5e 0x124415e83d4800b 0x14b4056849f066e)) (q (w 0x1e1a18b990a5e 0x1a006c1f30de9 0x1e840378717120e 0x1a2c05180b50152) (w 0x1eac3c2817f0aea 0x4002800d0012 0x1e143d5817f0022 0x2400085750c2e)))) (q (q (q (w 0x127c65986f4800f 0x1c004894f0f42 0x1400085750d16 0x127c4a7862c800f) (w 0xa1c53d8bbb12c6 0x91c679829d04fe 0x5fc122824303ee 0x331405a86f503e6)) (q (w 0x1c09c800300de 0x15d430b868b000a 0x1e1400487ab08e2 0xffc1e940058002) (w 0x1e1ef83db057a 0x1e8416b845f0ead 0x5fc37a8007071a 0x15d434587af0f56))) (q (q (w 0x1c5c05a806f120e 0x1405187850152 0x3a003c0090002 0x1c2d1800d82fe) (w 0x243d585750c2e 0x1e12003c0010f0a 0x1c00280010016 0x168c30b800c800f)) (q (w 0x1e1400487ab0aea 0x24f2003c0070002 0x1fec4d782bf0852 0x1e8c3d2804311be) (w 0x2bc402380130f66 0x91412182170f42 0x1eac3aa87a702fe 0x1bc05a8173000a))))) (q (q (q (q (w 0x1c37a87850006 0x15ac36386730f5e 0x1a2c30b85830cc6 0x2e00480010aea) (w 0x11942478cad0f41 0xa7413888970446 0x90c0fb824719e6 0x1b5430b868b048a)) (q (w 0x7cc0bf856b0aea 0x331405a86f50016 0x1c09c800300de 0x43c280090f56) (w 0xd42b84007800a 0xe6c01286dd0f66 0x60406584f90f4a 0x4d43d08af10b3a))) (q (q (w 0x143aa87a70dea 0x243d7800708e6 0x1c5c05a806f0146 0x2e00087850152) (w 0x1ba006c0310049 0x29ec1ab803d0b8a 0x20c414e85430cb6 0x144405f82870b96)) (q (w 0x1ebc3d38b9b09ce 0x33cc0a3856b0d56 0x13e40d6800c801f 0x1034126806f0f66) (w 0x158c123800f0e2e 0xe641218af10b12 0x1e94197802b02fe 0x1e143d587550956)))) (q (q (q (w 0x1ebc0038473000a 0x1a2c30b85830bb6 0x2c2d180e90aea 0x43d080090002) (w 0xdd422a840e8017 0x2b2c3d2830105f6 0x11cc0028c1d0302 0x242c1866b000e)) (q (w 0x1e14001806f016a 0x43d080010016 0xd8c24f8c7e8007 0x5fc3d086f51966) (w 0x243d585750d16 0x180010f0a 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h15 h23 h48 h55 h59 h61 h95 h96 h97 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u23 (R u15 (R u7 Z308 7) 15) 23)
  have u5 := (R u23 (R u15 (R u7 Z314 7) 15) 23)
  have u3 := (R u23 (R u15 (R u7 Z317 7) 15) 23)
  have u39 := (R u23 (R u15 (R u7 Z320 7) 15) 23)
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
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
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2202412 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4141,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1247,Z2265,Z3493⟩,⟨(R u65 Z441 65),(R u96 Z1539 96),(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨(R (R Z667 u79 79) u93 93),Z1852,Z2787,(R Z3911 u8 8)⟩,⟨Z953,Z2091,(R Z3092 u59 59),Z4015⟩⟩,⟨⟨⟨Z176,Z4158,Z176,Z176⟩,(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3582⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1666 1) 34),Z2652,Z3810⟩,⟨Z717,(R Z1903 u97 97),Z2897,Z3932⟩,⟨(R u82 Z1012 82),(R u34 Z2125 34),(R Z3198 u61 61),(R (R Z4053 u39 39) u93 93)⟩⟩,⟨⟨Z277,(R (R Z1364 u31 31) u59 59),Z2363,Z3635⟩,⟨(R (R Z564 u79 79) u91 91),(R (R Z1768 u3 3) u39 39),Z2691,Z3848⟩,⟨(R u48 Z790 48),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z3953⟩,⟨(R u82 Z1107 82),Z2166,(R u63 Z3269 63),Z4093⟩⟩,⟨⟨(R Z403 u71 71),(R Z1444 u91 91),(R u48 (R Z2460 u47 47) 48),Z3719⟩,⟨Z614,(R u34 Z1801 34),(R Z2749 u119 119),Z3882⟩,⟨(R u18 Z893 18),Z2044,Z2995,Z3996⟩,⟨(R u23 Z1186 23),Z2223,Z3412,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1259,(R Z2275 u112 112),Z3539⟩,⟨(R u65 Z449 65),Z1545,Z2594,Z3786⟩,⟨Z678,Z1880,Z2795,(R Z3915 u8 8)⟩,⟨(R u18 Z972 18),Z2097,Z3111,(R (R Z4038 u39 39) u91 91)⟩⟩,⟨⟨⟨Z187,Z4162,Z187,Z187⟩,(R u82 Z1323 82),(R u48 Z2330 48),Z3591⟩,⟨(R u15 Z518 15),(R u34 Z1720 34),Z2656,Z3823⟩,⟨Z721,(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3936⟩,⟨(R u23 Z1027 23),(R u34 Z2135 34),Z3220,(R Z4058 u93 93)⟩⟩,⟨⟨Z288,Z1398,Z2375,Z3642⟩,⟨Z590,Z1779,Z2696,Z3859⟩,⟨(R u96 Z820 96),Z1985,(R (R Z2964 u123 123) u125 125),Z3957⟩,⟨(R u82 Z1114 82),(R (R Z2193 u47 47) u59 59),Z3318,Z4101⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1469 u31 31) u61 61),Z2511,Z3735⟩,⟨Z618,(R u34 Z1812 34),Z2755,Z3886⟩,⟨(R u82 Z903 82),(R Z2059 u112 112),Z3003,Z4003⟩,⟨(R u96 Z1223 96),(R u48 Z2230 48),Z3437,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1283 u91 91) u93 93),(R (R Z2299 u47 47) u61 61),Z3546⟩,⟨(R Z484 u2 2),(R u96 (R u95 Z1634 95) 96),(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨Z702,Z1887,Z2805,Z3920⟩,⟨(R u18 Z986 18),(R Z2111 u97 97),(R (R Z3119 u123 123) u128 128),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4166,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1331 82),(R u48 Z2341 48),Z3596⟩,⟨(R u15 Z525 15),(R u98 Z1736 98),Z2671,Z3830⟩,⟨(R u15 (R u7 Z726 7) 15),(R u34 Z1922 34),(R Z2911 u128 128),Z3941⟩,⟨(R (R Z1075 u87 87) u93 93),(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128),(R Z4062 u93 93)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1420 u32 32),(R Z2379 u112 112),Z3665⟩,⟨Z599,Z1790,Z2719,Z3866⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2969,(R Z3983 u91 91)⟩,⟨(R u82 Z1121 82),Z2200,Z3325,(R Z4107 u39 39)⟩⟩,⟨⟨(R u1 Z420 1),Z1500,(R Z2537 u97 97),Z3756⟩,⟨Z628,(R u98 Z1828 98),Z2767,(R Z3899 u8 8)⟩,⟨(R u82 Z910 82),Z2067,Z3012,Z4007⟩,⟨Z1227,(R u48 Z2241 48),Z3456,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1293 18),Z2309,Z3577⟩,⟨Z497,(R u96 (R u95 Z1640 95) 96),(R (R Z2642 u119 119) u123 123),Z3805⟩,⟨Z711,Z1894,(R Z2880 u55 55),Z3926⟩,⟨(R u82 Z1008 82),(R Z2116 u97 97),Z3177,(R Z4047 u91 91)⟩⟩,⟨⟨(R u65 Z239 65),Z1343,(R u48 Z2345 48),Z3613⟩,⟨Z547,(R u98 Z1742 98),Z2680,Z3837⟩,⟨Z777,(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61),Z3947⟩,⟨(R u18 Z1087 18),(R u98 Z2158 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4081⟩⟩,⟨⟨Z399,(R u96 Z1437 96),(R u48 Z2453 48),Z3704⟩,⟨Z607,(R Z1795 u97 97),(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2028 48),Z2990,Z3991⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z2218 u111 111),Z3335,(R Z4111 u39 39)⟩⟩,⟨⟨(R u1 Z426 1),Z1509,(R u34 (R u18 Z2551 18) 34),Z3761⟩,⟨Z637,(R u98 Z1838 98),Z2779,(R (R Z3906 u8 8) u39 39)⟩,⟨Z917,Z2080,Z3017,Z4011⟩,⟨Z1236,Z2253,Z3465,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1248,Z2269,Z3495⟩,⟨(R u65 Z443 65),(R u96 Z1540 96),(R u98 (R u82 Z2583 82) 98),Z3771⟩,⟨(R (R Z668 u79 79) u93 93),Z1860,Z2788,(R Z3912 u8 8)⟩,⟨(R (R Z964 u87 87) u91 91),Z2093,(R Z3093 u59 59),Z4016⟩⟩,⟨⟨⟨Z184,Z4159,Z184,Z184⟩,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3585⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),Z2653,Z3813⟩,⟨Z718,Z1905,Z2898,Z3933⟩,⟨Z1021,(R u34 Z2128 34),(R Z3199 u61 61),(R Z4054 u93 93)⟩⟩,⟨⟨Z281,(R (R Z1366 u31 31) u59 59),Z2364,Z3637⟩,⟨Z565,(R (R Z1769 u3 3) u39 39),Z2692,Z3849⟩,⟨Z814,(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125),Z3954⟩,⟨(R u82 Z1108 82),Z2170,(R u63 (R u48 Z3270 48) 63),Z4095⟩⟩,⟨⟨(R Z404 u71 71),Z1452,(R u48 Z2461 48),Z3722⟩,⟨Z615,(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3883⟩,⟨(R u18 (R Z900 u2 2) 18),Z2047,Z2997,Z3997⟩,⟨(R u23 Z1189 23),(R u48 Z2224 48),Z3417,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4147,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1260,Z2276,Z3540⟩,⟨(R u65 Z450 65),Z1546,Z2598,Z3787⟩,⟨Z690,Z1881,Z2799,(R Z3916 u8 8)⟩,⟨(R u18 Z981 18),Z2102,Z3112,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4163,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1325 82),(R u48 Z2331 48),Z3593⟩,⟨(R u15 Z519 15),(R u34 Z1723 34),Z2657,Z3826⟩,⟨Z722,(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z3937⟩,⟨(R u23 Z1038 23),(R u34 Z2137 34),Z3221,(R Z4059 u93 93)⟩⟩,⟨⟨Z289,Z1403,(R Z2376 u112 112),Z3644⟩,⟨Z593,Z1780,Z2697,Z3860⟩,⟨Z830,(R (R Z2005 u111 111) u119 119),Z2965,Z3958⟩,⟨(R u82 Z1115 82),(R (R Z2195 u47 47) u59 59),Z3319,(R Z4103 u39 39)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1470 u31 31) u61 61),Z2512,Z3739⟩,⟨(R u15 Z621 15),(R u34 Z1815 34),Z2756,(R Z3895 u8 8)⟩,⟨(R u82 Z906 82),(R Z2063 u112 112),Z3004,Z4004⟩,⟨Z1224,(R u48 Z2235 48),Z3439,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1287 u91 91) u93 93),(R (R Z2300 u47 47) u61 61),Z3560⟩,⟨Z486,(R u96 (R u95 Z1635 95) 96),(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨Z703,Z1888,Z2859,Z3921⟩,⟨(R u82 Z997 82),(R Z2112 u97 97),(R (R Z3120 u123 123) u128 128),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4167,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1332 82),(R u48 Z2342 48),Z3598⟩,⟨Z528,(R u98 Z1737 98),Z2673,Z3831⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z1932 98),Z2912,Z3942⟩,⟨Z1076,(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128),(R Z4063 u93 93)⟩⟩,⟨⟨Z391,(R u96 Z1432 96),(R u48 Z2446 48),Z3670⟩,⟨Z600,Z1791,(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2971,(R Z3984 u91 91)⟩,⟨Z1126,Z2205,Z3327,(R Z4108 u39 39)⟩⟩,⟨⟨(R u1 Z421 1),Z1506,(R Z2538 u97 97),Z3758⟩,⟨(R u15 Z630 15),(R u98 Z1829 98),Z2768,(R (R Z3901 u8 8) u91 91)⟩,⟨(R u82 Z912 82),Z2074,Z3013,Z4008⟩,⟨(R u96 Z1228 96),(R u48 Z2242 48),Z3460,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1297 18),Z2311,Z3578⟩,⟨Z498,(R u96 Z1643 96),(R (R Z2645 u119 119) u123 123),Z3806⟩,⟨Z714,Z1898,(R Z2881 u55 55),(R Z3928 u39 39)⟩,⟨(R u82 Z1009 82),Z2117,Z3194,(R Z4048 u91 91)⟩⟩,⟨⟨(R Z244 u71 71),Z1344,Z2354,Z3620⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2681,Z3840⟩,⟨(R u15 Z778 15),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),(R Z3949 u39 39)⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),(R u63 Z3265 63),Z4083⟩⟩,⟨⟨(R Z400 u71 71),(R u96 Z1438 96),(R u48 (R Z2456 u47 47) 48),Z3706⟩,⟨Z611,(R Z1796 u97 97),Z2732,Z3876⟩,⟨(R u82 (R u65 Z866 65) 82),Z2040,Z2991,(R Z3993 u39 39)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z2219 u111 111) u123 123),Z3337,(R Z4112 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),Z1510,(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨Z651,(R u98 Z1839 98),Z2781,(R Z3907 u8 8)⟩,⟨(R u23 Z922 23),Z2086,Z3071,Z4012⟩,⟨Z1239,Z2257,Z3467,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1251,(R Z2270 u112 112),Z3496⟩,⟨(R u65 Z446 65),(R u96 Z1541 96),(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R (R Z670 u79 79) u93 93),(R (R Z1874 u5 5) u39 39),Z2793,(R Z3913 u8 8)⟩,⟨(R (R Z969 u87 87) u91 91),Z2094,(R Z3094 u59 59),(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨⟨Z185,Z4160,Z185,Z185⟩,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3586⟩,⟨(R u15 Z513 15),(R u34 (R u1 Z1669 1) 34),Z2654,Z3816⟩,⟨Z719,(R u34 Z1906 34),Z2901,Z3934⟩,⟨Z1023,(R u34 Z2131 34),(R Z3200 u61 61),(R Z4055 u93 93)⟩⟩,⟨⟨Z282,(R (R Z1367 u31 31) u59 59),Z2365,Z3639⟩,⟨Z584,Z1777,Z2693,Z3854⟩,⟨(R u96 Z815 96),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),Z3955⟩,⟨(R u82 Z1109 82),Z2174,(R u63 (R u48 Z3272 48) 63),Z4097⟩⟩,⟨⟨Z405,Z1453,Z2488,Z3726⟩,⟨Z616,(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3884⟩,⟨(R u82 Z901 82),Z2053,Z2998,Z3998⟩,⟨(R (R Z1208 u8 8) u32 32),(R u48 Z2228 48),Z3432,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1271,Z2283,Z3543⟩,⟨(R u65 Z452 65),(R Z1551 u93 93),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z694,Z1882,Z2802,(R Z3917 u8 8)⟩,⟨(R u18 Z983 18),Z2106,Z3113,(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4164,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1328 82),(R u48 Z2332 48),Z3594⟩,⟨Z522,(R u34 (R Z1729 u2 2) 34),Z2664,Z3828⟩,⟨Z723,(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z3938⟩,⟨Z1059,(R u98 Z2145 98),Z3222,(R Z4060 u93 93)⟩⟩,⟨⟨Z293,Z1404,(R Z2377 u112 112),Z3651⟩,⟨Z594,Z1781,Z2699,Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2006 u71 71) u111 111),Z2966,Z3959⟩,⟨(R u82 Z1119 82),(R (R Z2196 u47 47) u59 59),Z3321,(R Z4104 u39 39)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1471 u31 31) u61 61),Z2513,Z3741⟩,⟨(R u15 Z622 15),(R u98 Z1826 98),Z2757,(R Z3896 u8 8)⟩,⟨(R u82 Z907 82),Z2064,Z3007,Z4005⟩,⟨(R u96 Z1225 96),(R u48 Z2236 48),Z3451,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1288,(R (R Z2302 u47 47) u61 61),Z3574⟩,⟨Z489,(R u96 (R u95 Z1637 95) 96),Z2623,Z3800⟩,⟨Z705,Z1892,Z2871,(R Z3923 u91 91)⟩,⟨(R u82 Z998 82),(R Z2114 u97 97),(R Z3121 u123 123),(R Z4045 u91 91)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1334 82),(R u48 Z2343 48),Z3602⟩,⟨(R u15 Z531 15),(R u98 Z1739 98),Z2678,Z3833⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z1936 98),Z2922,(R Z3944 u91 91)⟩,⟨(R u18 Z1081 18),(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128),(R Z4064 u93 93)⟩⟩,⟨⟨Z395,(R u96 Z1433 96),(R u48 Z2448 48),Z3697⟩,⟨Z601,Z1792,(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,Z2977,(R Z3985 u93 93)⟩,⟨(R u23 Z1130 23),Z2211,Z3328,(R Z4109 u39 39)⟩⟩,⟨⟨(R u1 Z423 1),Z1507,(R Z2539 u97 97),Z3759⟩,⟨(R u15 Z631 15),(R u98 Z1836 98),Z2773,(R (R Z3902 u8 8) u93 93)⟩,⟨(R u82 Z914 82),Z2076,Z3015,Z4009⟩,⟨(R Z1231 u87 87),Z2247,Z3462,Z4127⟩⟩⟩,⟨⟨⟨⟨Z172,Z4156,Z172,Z172⟩,(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3579⟩,⟨Z504,(R (R u96 Z1658 96) u128 128),(R (R Z2646 u119 119) u123 123),Z3808⟩,⟨Z715,(R Z1900 u97 97),(R Z2883 u55 55),Z3929⟩,⟨(R u82 Z1010 82),(R u34 Z2119 34),Z3195,(R Z4049 u91 91)⟩⟩,⟨⟨Z275,Z1355,Z2361,Z3632⟩,⟨(R (R Z561 u79 79) u91 91),Z1746,Z2682,Z3841⟩,⟨(R u48 (R u15 Z781 15) 48),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),Z3950⟩,⟨(R u18 Z1094 18),(R u98 Z2161 98),(R u63 Z3266 63),Z4088⟩⟩,⟨⟨(R Z401 u71 71),(R u96 Z1439 96),(R u48 (R Z2458 u47 47) 48),Z3716⟩,⟨Z612,Z1799,(R (R Z2747 u119 119) u125 125),Z3880⟩,⟨(R u18 Z890 18),Z2041,Z2992,(R Z3994 u39 39)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3339,(R Z4113 u39 39)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1526 u32 32),(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨Z653,(R u98 Z1840 98),Z2782,(R Z3908 u8 8)⟩,⟨Z926,Z2088,Z3085,Z4013⟩,⟨Z1242,Z2258,Z3488,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1254,(R Z2271 u112 112),Z3538⟩,⟨(R u65 Z447 65),(R u96 Z1542 96),(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨Z671,(R (R Z1875 u5 5) u39 39),Z2794,(R Z3914 u8 8)⟩,⟨Z970,Z2096,(R Z3096 u59 59),(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z186,Z4161,Z186,Z186⟩,(R u82 Z1322 82),Z2329,Z3589⟩,⟨Z515,(R u34 Z1719 34),Z2655,Z3817⟩,⟨Z720,(R u34 Z1910 34),Z2904,Z3935⟩,⟨(R u23 Z1025 23),(R u34 Z2134 34),(R Z3201 u61 61),(R Z4057 u93 93)⟩⟩,⟨⟨Z287,Z1394,Z2374,Z3641⟩,⟨Z588,Z1778,Z2694,Z3858⟩,⟨(R u96 Z817 96),Z1955,(R Z2963 u125 125),Z3956⟩,⟨(R u82 Z1113 82),(R (R Z2191 u47 47) u59 59),Z3317,Z4099⟩⟩,⟨⟨Z406,Z1464,Z2499,Z3733⟩,⟨Z617,(R u34 Z1811 34),Z2753,Z3885⟩,⟨(R u82 Z902 82),Z2056,Z3001,Z4002⟩,⟨(R u96 Z1222 96),(R u48 Z2229 48),Z3434,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4149,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1282 u91 91) u93 93),(R (R Z2297 u47 47) u61 61),Z3545⟩,⟨Z459,(R u96 (R u95 Z1633 95) 96),(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨Z695,Z1886,Z2804,Z3918⟩,⟨(R u18 Z985 18),Z2109,(R (R Z3118 u123 123) u128 128),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4165,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1329 82),(R u48 Z2333 48),Z3595⟩,⟨(R u15 Z524 15),(R u98 Z1735 98),Z2665,Z3829⟩,⟨(R u15 Z725 15),(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128),Z3939⟩,⟨(R (R Z1070 u87 87) u93 93),(R u98 Z2148 98),Z3223,(R Z4061 u93 93)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1415 u32 32),(R Z2378 u112 112),Z3661⟩,⟨Z595,Z1789,Z2700,Z3863⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2968,Z3960⟩,⟨(R u82 Z1120 82),Z2198,Z3323,(R Z4106 u39 39)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),Z2525,Z3745⟩,⟨Z624,(R u98 Z1827 98),Z2762,(R Z3898 u8 8)⟩,⟨(R u82 Z909 82),Z2065,Z3010,Z4006⟩,⟨(R u96 Z1226 96),(R u48 Z2240 48),Z3452,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1290 18),Z2307,Z3575⟩,⟨Z491,(R u96 (R u95 Z1638 95) 96),(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨Z706,Z1893,Z2872,(R Z3924 u93 93)⟩,⟨(R u82 Z1000 82),(R Z2115 u97 97),(R (R Z3122 u123 123) u128 128),(R Z4046 u91 91)⟩⟩,⟨⟨(R u65 Z238 65),Z1337,(R u48 Z2344 48),Z3603⟩,⟨Z542,(R u98 Z1740 98),Z2679,Z3835⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),(R Z3945 u93 93)⟩,⟨(R u18 Z1083 18),(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128),(R Z4079 u39 39)⟩⟩,⟨⟨Z398,Z1436,(R u48 Z2450 48),Z3703⟩,⟨Z605,(R Z1794 u97 97),(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2025 48),Z2978,(R Z3986 u93 93)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R (R Z2217 u111 111) u123 123),Z3333,(R Z4110 u39 39)⟩⟩,⟨⟨(R u1 Z424 1),Z1508,Z2541,Z3760⟩,⟨(R u15 Z634 15),(R u98 Z1837 98),Z2778,(R Z3904 u8 8)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2077,Z3016,Z4010⟩,⟨Z1235,Z2252,Z3463,Z4128⟩⟩⟩,⟨⟨⟨⟨Z175,Z4157,Z175,Z175⟩,(R u18 Z1303 18),(R Z2324 u111 111),Z3581⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1663 1) 34),Z2647,Z3809⟩,⟨Z716,(R Z1901 u97 97),(R Z2884 u55 55),Z3930⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3196,(R Z4051 u93 93)⟩⟩,⟨⟨Z276,(R (R Z1363 u31 31) u59 59),Z2362,Z3633⟩,⟨(R (R Z563 u79 79) u91 91),Z1754,Z2690,Z3847⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z1944 98),Z2946,Z3951⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),(R u63 (R u48 Z3267 48) 63),Z4091⟩⟩,⟨⟨(R Z402 u71 71),Z1440,(R u48 (R Z2459 u47 47) 48),Z3718⟩,⟨Z613,(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z3881⟩,⟨(R u18 Z891 18),Z2043,Z2994,Z3995⟩,⟨Z1182,(R (R Z2222 u111 111) u123 123),Z3341,Z4114⟩⟩,⟨⟨(R u65 Z440 65),(R u96 Z1538 96),(R u34 (R u18 Z2561 18) 34),Z3764⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1841 98),Z2783,(R Z3910 u8 8)⟩,⟨(R u23 Z935 23),Z2089,Z3086,Z4014⟩,⟨Z1245,Z2259,Z3489,Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
