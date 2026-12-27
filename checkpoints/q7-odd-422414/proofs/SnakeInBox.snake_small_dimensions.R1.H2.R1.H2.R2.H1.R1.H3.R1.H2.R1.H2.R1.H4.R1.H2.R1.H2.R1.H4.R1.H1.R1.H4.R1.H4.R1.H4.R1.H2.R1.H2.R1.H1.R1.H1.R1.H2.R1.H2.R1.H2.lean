import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16912449637) (lf 155655) (lf 155655)) (lf 62125695688745) (lf 14698504347) (lf 3277117)) (node (lf 113809185431687) (lf 1414163272302936090) (lf 132506789404841) (lf 3482023)) (node (lf 32437673631771) (lf 13490512009) (lf 1666395641519816786) (lf 136349643374616)) (node (lf 30239724199943) (lf 133605361377491) (lf 1729453183732744304) (lf 15704342574))) (node (node (lf 79187223900077411688054791) (lf 63225610002451) (lf 16980287645) (lf 3490127)) (node (lf 3422740499) (lf 1135011022027194524) (lf 1630362445917274154) (lf 3375485)) (node (lf 33537319477275) (lf 129207314784459) (lf 68727597867061) (lf 133051376877596)) (node (lf 11879653543) (lf 1761367) (lf 3244301) (lf 16912449590))) (node (node (lf 1138699) (lf 12148170901) (lf 133606435250403) (lf 3391835)) (node (lf 99516339658901) (lf 11953940565911115726914) (lf 110016824881924623227781164) (lf 83572547584016)) (node (lf 10551960965571011592206) (lf 13758980237) (lf 2039929) (lf 16241279006)) (node (lf 90068884478223274941366282) (lf 118211594469526) (lf 3195173) (lf 16107044931))) (node (node (lf 24740957921293) (lf 66524279136281) (lf 128108608643271) (lf 3539303)) (node (lf 118207768879251) (lf 127007083520135) (lf 7584194665) (lf 85772107743256)) (node (lf 352291) (lf 7583948817) (lf 68727329366077) (lf 15704809578)) (node (lf 11879686285) (lf 136903762043081) (lf 3162419) (lf 128657222615126)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 16174686381) (lf 2072795) (lf 3178821)) (node (lf 3288473609) (lf 68723570860085) (lf 136905372803273) (lf 3539315)) (node (lf 50029725442059) (lf 1044953874296258696) (lf 134706483716307) (lf 10940022812)) (node (lf 88858040197222780681601030) (lf 981902380739747986) (lf 3293443) (lf 16912449582))) (node (node (lf 10134610055) (lf 98968060313746) (lf 6376087631) (lf 3162451)) (node (lf 5570453523) (lf 1515697) (lf 129758144512202) (lf 3473789)) (node (lf 12684861581) (lf 129206509461643) (lf 139104933028083) (lf 1335326)) (node (lf 12416589993) (lf 52232641470487) (lf 3375385) (lf 14630469690))) (node (node (lf 5033385995) (lf 9002857885867424759956) (lf 827491) (lf 3539291)) (node (lf 17044108140551) (lf 14228750536) (lf 139104127639757) (lf 9664053264)) (node (lf 18144022437905) (lf 5302214727) (lf 13872528070710125068344) (lf 1335342)) (node (lf 128654337392778) (lf 66526426882121) (lf 3326245) (lf 117661569302606))) (node (node (lf 918828892453707914) (lf 12416622745) (lf 1044962122311188646) (lf 3342697)) (node (lf 48929945346057) (lf 127008023044231) (lf 70926084153393) (lf 10200924184)) (node (lf 1400995) (lf 50033618231379) (lf 1711438235534458940) (lf 16643981347)) (node (lf 8707709976289488486540) (lf 14564368537) (lf 3424567) (lf 138552827412566)))) (node (node (node (node (lf 89070240874630) (lf 136355146301546) (lf 89070240874630) (lf 89070240874630)) (lf 1080961228892078224) (lf 16980336845) (lf 3293509)) (node (lf 720655664502898824) (lf 68723570810909) (lf 1080992019110232232) (lf 3252619)) (node (lf 32437673615371) (lf 58829979639883) (lf 134156727763122) (lf 10469531676)) (node (lf 1384489) (lf 7852433491) (lf 3449251) (lf 14362001462))) (node (node (lf 13355901063) (lf 3825639475) (lf 6375989279) (lf 3359063)) (node (lf 12013723795) (lf 12685025441) (lf 129207784521898) (lf 3408255)) (node (lf 17044242358287) (lf 1053962173263995018) (lf 139104664576181) (lf 548894)) (node (lf 15637749897) (lf 12617996333166656798742) (lf 3522845) (lf 16107044922))) (node (node (lf 11476770955) (lf 1396146674501828630) (lf 1892455) (lf 3228003)) (node (lf 47832447000599) (lf 56630687948871) (lf 132507057627309) (lf 117657408552976)) (node (lf 10805813401) (lf 13893189830) (lf 136904835801273) (lf 1335354)) (node (lf 7315234859) (lf 66526426767385) (lf 3309867) (lf 128656685744206))) (node (node (lf 43433863553039) (lf 16711622809) (lf 66528037642343) (lf 3178861)) (node (lf 84628054252200188107210760) (lf 1646665) (lf 132506990739632) (lf 113259898847256)) (node (lf 1417385) (lf 63228026216531) (lf 16980549821) (lf 442414)) (node (lf 1360113478899417126) (lf 9150562459341049888920) (lf 3211577) (lf 131956025983066)))) (node (node (node (node (lf 4764852231) (lf 138554572243056) (lf 4764852231) (lf 4764852231)) (lf 63225878454323) (lf 1745053) (lf 3244363)) (node (lf 792721505079361672) (lf 12685058205) (lf 59930565173323) (lf 3449251)) (node (lf 120407060603027) (lf 99740291233316286277107722) (lf 66528306159701) (lf 10469810204)) (node (lf 3825606697) (lf 16443416787) (lf 3383707) (lf 15704342582))) (node (node (lf 40133852274697) (lf 7852204085) (lf 63229100089443) (lf 3490135)) (node (lf 14161436819) (lf 614467) (lf 68726792478765) (lf 3539327)) (node (lf 86441664234464075638292494) (lf 893005) (lf 136905641074869) (lf 827422)) (node (lf 32438747488267) (lf 118211661586583) (lf 3473695) (lf 13825065027))) (node (node (lf 11476885643) (lf 31339772813337) (lf 1612345848116297798) (lf 3408231)) (node (lf 30238650327047) (lf 98530627489893313900199942) (lf 1135037413930401964) (lf 131951059927056)) (node (lf 10805780625) (lf 7583948877) (lf 136904768684216) (lf 14630469667)) (node (lf 11879686315) (lf 119311441764505) (lf 3457327) (lf 138552290541646))) (node (node (lf 25840603750407) (lf 33539064422427) (lf 108807751456828358694338600) (lf 3285391)) (node (lf 7969822186296669536392) (lf 860233) (lf 1990771) (lf 126454038577176)) (node (lf 1368103) (lf 102158438002440724053245970) (lf 25636634718) (lf 14362001454)) (node (lf 1450033) (lf 1558297154224275482) (lf 3440955) (lf 15704342629))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128658296356966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695688721) (lf 120410617757850) (lf 3309885)) (node (lf 79174434898054) (lf 1414162721943142426) (lf 136904835915977) (lf 3359091)) (node (lf 50029859676187) (lf 15638143177) (lf 1666395641519816754) (lf 138548666662936)) (node (lf 56628540203047) (lf 120410953375891) (lf 3162371) (lf 16107044910))) (node (node (lf 9597689991) (lf 63225878437907) (lf 16980222109) (lf 3178833)) (node (lf 5570224147) (lf 1548473) (lf 1630361895557480490) (lf 3391869)) (node (lf 10477894764999764770828) (lf 129206375243915) (lf 112434528969722038816768052) (lf 136349911810076)) (node (lf 12416524455) (lf 52232775721043) (lf 3457297) (lf 548922))) (node (node (lf 1812062219) (lf 16443154611) (lf 128658297348258) (lf 3440987)) (node (lf 117108525703317) (lf 1679561) (lf 139104396091627) (lf 85771570872336)) (node (lf 1318945) (lf 1941709) (lf 66528306077785) (lf 16643981342)) (node (lf 90068884532266470469812234) (lf 1777753) (lf 3227941) (lf 16241279043))) (node (node (lf 9887797121270329483274) (lf 66524279021593) (lf 128108608413863) (lf 3211625)) (node (lf 83573018345606) (lf 127008023109831) (lf 62129722695729) (lf 10200793112)) (node (lf 417827) (lf 7583899665) (lf 1711438235534524524) (lf 16107044899)) (node (lf 15906250925) (lf 119311441666201) (lf 3309875) (lf 131955757547606)))) (node (node (node (node (lf 1204363) (lf 138553901154406) (lf 1204363) (lf 1204363)) (lf 11879653521) (lf 1794205) (lf 3195205)) (node (lf 82208726765350394861289480) (lf 33539064438813) (lf 136905372803241) (lf 3228021)) (node (lf 50031738724379) (lf 1663051) (lf 134706483716275) (lf 10469359644)) (node (lf 88859811084653856798556166) (lf 1089990970819895442) (lf 3326211) (lf 475190))) (node (node (lf 11208351879) (lf 133052988022946) (lf 6376087583) (lf 3227987)) (node (lf 82814444134824463330082835) (lf 1515681) (lf 129758144512170) (lf 3539325)) (node (lf 18144022454295) (lf 129207314768011) (lf 136905641320661) (lf 376862)) (node (lf 15637815465) (lf 47834326425623) (lf 3424537) (lf 827450))) (node (node (lf 5033517067) (lf 31339772796967) (lf 860261) (lf 3318163)) (node (lf 30238650343447) (lf 1630279) (lf 139104127639725) (lf 9664118800)) (node (lf 18143888220177) (lf 43435743043599) (lf 13872528070709319761976) (lf 442403)) (node (lf 1417261) (lf 48934106505241) (lf 3211559) (lf 119860592590926))) (node (node (lf 1171471) (lf 16711622837) (lf 127558852591782) (lf 3359083)) (node (lf 84626873552489231146975240) (lf 963883583378350214) (lf 13577380161132188991536) (lf 10200989720)) (node (lf 1466531) (lf 63227757764691) (lf 1711436585663037500) (lf 16644333688)) (node (lf 26941189349415) (lf 16711885001) (lf 3473719) (lf 14630559834)))) (node (node (node (node (lf 1105927) (lf 138554169589866) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 14698520733) (lf 3342661)) (node (lf 792713258540826760) (lf 68723570745373) (lf 1117020816129196200) (lf 3375481)) (node (lf 50029859659787) (lf 50033081278475) (lf 133605831098546) (lf 113260167282716)) (node (lf 3288670247) (lf 5973385237) (lf 3482023) (lf 14630469686))) (node (node (lf 13356032135) (lf 4094074931) (lf 1777825) (lf 3408215)) (node (lf 14161207443) (lf 12416589985) (lf 1941613) (lf 3441023)) (node (lf 52228882915343) (lf 1679437) (lf 134706483601589) (lf 13825064990)) (node (lf 1400875) (lf 12617996332616565440534) (lf 3359007) (lf 16241279034))) (node (node (lf 10403045515) (lf 1396146674501730326) (lf 57731273482279) (lf 3309923)) (node (lf 30238650327059) (lf 47834057990151) (lf 139104127393965) (lf 119856431841296)) (node (lf 10805813393) (lf 113813011087502) (lf 136905574121688) (lf 13825064995)) (node (lf 4094042157) (lf 12691900403601495457864) (lf 3326251) (lf 131955220676686))) (node (node (lf 25840603750411) (lf 1116994424494424216) (lf 66527500754985) (lf 3244397)) (node (lf 101715631349911) (lf 598087) (lf 16175169712) (lf 117657945423896)) (node (lf 1482921) (lf 50033618214931) (lf 16980484285) (lf 475182)) (node (lf 1360113478899417102) (lf 1794139) (lf 3309881) (lf 133055537627226)))) (node (node (node (node (lf 2617434119) (lf 136355683172466) (lf 2617434119) (lf 2617434119)) (lf 63225475784723) (lf 2072781) (lf 3293515)) (node (lf 3422724115) (lf 16980091061) (lf 59930564976683) (lf 3539321)) (node (lf 120407060603019) (lf 120410416455883) (lf 66528306159669) (lf 126454307012636)) (node (lf 7046832169) (lf 1777877) (lf 3424519) (lf 16107044918))) (node (node (lf 110512261177481) (lf 7852236853) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 15944596496403) (lf 680003) (lf 68727060930637) (lf 3244417)) (node (lf 10551960966121102983190) (lf 630797) (lf 1117027414004367540) (lf 15435874334)) (node (lf 58827831894059) (lf 118761685926086) (lf 3490079) (lf 14362001475))) (node (node (lf 13624369291) (lf 66524279136309) (lf 1612345848116297766) (lf 3424615)) (node (lf 47830836371463) (lf 118211393167559) (lf 1135039063399170220) (lf 133050571571216)) (node (lf 1319065) (lf 5302231057) (lf 1121530463204868280) (lf 14631067738)) (node (lf 11611234445) (lf 14564384969) (lf 3506479) (lf 119861129461846))) (node (node (lf 43432789794823) (lf 32439015923739) (lf 108807751488355205353373736) (lf 3375473)) (node (lf 1269787) (lf 598025) (lf 64329148555347) (lf 128653061865496)) (node (lf 30239724216359) (lf 102158438020455122562727954) (lf 8658067577) (lf 14630469678)) (node (lf 26941189365777) (lf 1558297154224209946) (lf 3473723) (lf 16107044965))))) (node (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 11216124826914660876304) (lf 1794261) (lf 3350935)) (node (lf 1187857) (lf 1548349) (lf 136904835915945) (lf 3391859)) (node (lf 32437539397651) (lf 14564270217) (lf 1666395641519685682) (lf 10469228572)) (node (lf 56628003266567) (lf 133605092909203) (lf 3187075) (lf 16241279022))) (node (node (lf 11208302727) (lf 92487031301390908245950482) (lf 1135026967093543068) (lf 3211601)) (node (lf 3422773267) (lf 1548465) (lf 130307900334283) (lf 3416479)) (node (lf 10478020867438799962132) (lf 129207314800843) (lf 112434676543674628493180980) (lf 138548935098396)) (node (lf 11342766217) (lf 48934106587207) (lf 3424531) (lf 13825065018))) (node (node (lf 5033287691) (lf 16443187381) (lf 133056343859362) (lf 3473755)) (node (lf 1237015) (lf 1745097) (lf 132507057873101) (lf 9663922192)) (node (lf 18144022470681) (lf 1679501) (lf 13872528070710125199448) (lf 16912449566)) (node (lf 129204227498123) (lf 66526426882133) (lf 3260709) (lf 16643981379))) (node (node (lf 95118293082253) (lf 11511025036863824265240) (lf 127558852821190) (lf 3228009)) (node (lf 117657878806662) (lf 118211393151111) (lf 70926084186161) (lf 10200834072)) (node (lf 811043) (lf 1513271052682756168) (lf 14020102025498824900668) (lf 16107462768)) (node (lf 12684992653) (lf 136903762043033) (lf 3359031) (lf 133055269191766)))) (node (node (node (node (lf 1335435) (lf 131957099724906) (lf 1335435) (lf 1335435)) (lf 16174686377) (lf 16980336853) (lf 3227973)) (node (lf 88520417992841) (lf 68723570860077) (lf 132506789159081) (lf 3309941)) (node (lf 32437673615379) (lf 50033081294923) (lf 134156727894226) (lf 10469425180)) (node (lf 88859811120682653817520134) (lf 1744981) (lf 3350935) (lf 548918))) (node (node (lf 13355835527) (lf 133052920774802) (lf 6376054863) (lf 3277139)) (node (lf 14161191059) (lf 1450145) (lf 1062978719843958954) (lf 3359103)) (node (lf 18144022454287) (lf 981897982156300426) (lf 136905641320629) (lf 442398)) (node (lf 12416524425) (lf 12617996333166656897094) (lf 3391773) (lf 15435874362))) (node (node (lf 80396297311661228071944203) (lf 30239992635415) (lf 893029) (lf 3514795)) (node (lf 47830836387863) (lf 47834058006599) (lf 139104396091597) (lf 9664151568)) (node (lf 88521223381137) (lf 12322848423038629232654) (lf 136905641238745) (lf 1335350)) (node (lf 3288703019) (lf 66526426882073) (lf 3326247) (lf 13825253454))) (node (node (lf 25840603766799) (lf 12416524441) (lf 127008761233574) (lf 3391851)) (node (lf 84628054144109948558278664) (lf 1035941177416278150) (lf 132507057856689) (lf 10201022488)) (node (lf 1859747) (lf 63228026200147) (lf 16980549869) (lf 16912449571)) (node (lf 26941189316623) (lf 14564270233) (lf 3506487) (lf 126458467762266)))) (node (node (node (node (lf 1543626759) (lf 133057014022256) (lf 1543626759) (lf 1543626759)) (lf 32439284441139) (lf 16980336797) (lf 3211591)) (node (lf 792721505079378060) (lf 11658900734477227950124) (lf 1117024664621220008) (lf 3408249)) (node (lf 50031738740763) (lf 99739700883462732043010058) (lf 2007157) (lf 117658213859356)) (node (lf 3825541159) (lf 14564368595) (lf 3514795) (lf 827446))) (node (node (lf 13745036271623) (lf 3557187605) (lf 1769632) (lf 3424599)) (node (lf 12013756563) (lf 103366442483872) (lf 68727060930667) (lf 3473791)) (node (lf 52228882882575) (lf 630859) (lf 139104933028053) (lf 14362001438)) (node (lf 32438747504683) (lf 119311441748167) (lf 3408159) (lf 16643981370))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 57731273252903) (lf 3342691)) (node (lf 47830836371475) (lf 56630151012359) (lf 1135039063399416012) (lf 126453501706256)) (node (lf 1319069) (lf 13893189774) (lf 136905574121656) (lf 14362001443)) (node (lf 7315267629) (lf 14564384981) (lf 3408175) (lf 133054732320846))) (node (node (lf 43432789794827) (lf 33539064487979) (lf 66528037642313) (lf 3309933)) (node (lf 101715631349897) (lf 7047028807) (lf 16175136944) (lf 119856968712216)) (node (lf 1482925) (lf 63227757748243) (lf 139104597409980) (lf 548910)) (node (lf 1360113478899384334) (lf 50033349713947) (lf 3359035) (lf 136354072559706)))) (node (node (node (node (lf 4764917767) (lf 138554706460786) (lf 4764917767) (lf 4764917767)) (lf 32439284424723) (lf 1679517) (lf 3342667)) (node (lf 5570207763) (lf 16980091053) (lf 1630362445917470794) (lf 3187075)) (node (lf 85772310036618) (lf 129206509478091) (lf 68727329415253) (lf 128653330300956)) (node (lf 7046897705) (lf 16443449557) (lf 3391755) (lf 16241279030))) (node (node (lf 756688309946753158) (lf 12416622771) (lf 106994141352965631956762658) (lf 3277145)) (node (lf 29139004497941) (lf 811075) (lf 68727060930605) (lf 3277185)) (node (lf 10551960966121102983182) (lf 1679563) (lf 1135041812513849524) (lf 15704342558)) (node (lf 58827026554891) (lf 118761685926038) (lf 3522847) (lf 15435874371))) (node (node (lf 13624500363) (lf 31339772715033) (lf 1612345848116068390) (lf 3457383)) (node (lf 47832447049751) (lf 127007486189767) (lf 1974385) (lf 136349106503696)) (node (lf 1319057) (lf 7583948873) (lf 2072701) (lf 15436374118)) (node (lf 15906218155) (lf 16711885015) (lf 3522863) (lf 14362124374))) (node (node (lf 43433863667727) (lf 1414163272303001642) (lf 136905372803303) (lf 3408241)) (node (lf 17044376608787) (lf 14564270279) (lf 64329148424243) (lf 131951596797976)) (node (lf 56628003282983) (lf 133605092925651) (lf 8658067569) (lf 827438)) (node (lf 62125695688749) (lf 12765570287405265141786) (lf 3506491) (lf 16241279077))))) (node (node (node (node (node (lf 1204359) (lf 133056342933606) (lf 1204359) (lf 1204359)) (lf 11879686289) (lf 1794253) (lf 3547567)) (node (lf 1140957193) (lf 33539064504349) (lf 128108608430249) (lf 3424627)) (node (lf 32437539397643) (lf 15638012041) (lf 1666395090623021106) (lf 10469269532)) (node (lf 56628540137479) (lf 133605361344659) (lf 3195139) (lf 16643981358))) (node (node (lf 13355786375) (lf 92487031319405306755432466) (lf 6376087639) (lf 3244369)) (node (lf 5570256915) (lf 1548449) (lf 130307900137643) (lf 3441021)) (node (lf 10478020867438799962124) (lf 120410416439435) (lf 112434676557187076642734132) (lf 286750)) (node (lf 15637749927) (lf 52232775720983) (lf 3522835) (lf 14362001466))) (node (node (lf 2885902347) (lf 16443220149) (lf 133056612294818) (lf 3490139)) (node (lf 17044108140563) (lf 1745101) (lf 132507057873069) (lf 10939924496)) (node (lf 18144022470673) (lf 1695823) (lf 13872528070710125199416) (lf 376867)) (node (lf 94569476931722) (lf 48934106603545) (lf 3309861) (lf 16912449603))) (node (node (lf 918820095555379338) (lf 11511308765289616048152) (lf 127558852821158) (lf 3309929)) (node (lf 1253401) (lf 127007486173319) (lf 8657969257) (lf 10939990040)) (node (lf 1368227) (lf 1728595) (lf 1711438235534524476) (lf 16241279011)) (node (lf 15906349229) (lf 16711885013) (lf 3408183) (lf 136353804124246)))) (node (node (node (node (lf 1335443) (lf 133056611369066) (lf 1335443) (lf 1335443)) (lf 16174686353) (lf 14698586269) (lf 3260741)) (node (lf 97317584773263) (lf 68723570860061) (lf 136904835670185) (lf 3342709)) (node (lf 50029859659795) (lf 58829040082955) (lf 134156727894194) (lf 10469457948)) (node (lf 92370185240710) (lf 5973385299) (lf 3416479) (lf 13825065014))) (node (node (lf 11208417415) (lf 1482805) (lf 6376054815) (lf 3342675)) (node (lf 10403111059) (lf 12685090993) (lf 129758144315562) (lf 3383707)) (node (lf 18144022421519) (lf 1053955576194228362) (lf 139104664576213) (lf 475166)) (node (lf 15637881001) (lf 12617996333166656897046) (lf 3490077) (lf 15704342586))) (node (node (lf 9597722763) (lf 1396146674501828646) (lf 958565) (lf 3162467)) (node (lf 47830433718279) (lf 56630151028807) (lf 139104396091565) (lf 113259361976336)) (node (lf 10805813401) (lf 113813078204559) (lf 136905641238713) (lf 475171)) (node (lf 3020251149) (lf 66526426865689) (lf 3375401) (lf 126457662455886))) (node (node (lf 43432789811215) (lf 16711622825) (lf 1908841) (lf 3457387)) (node (lf 84628054252200188107210772) (lf 1035945575462789254) (lf 16175169768) (lf 10201096216)) (node (lf 10773348927599370633250) (lf 63227623530515) (lf 139104664527037) (lf 16912769148)) (node (lf 25841409253391) (lf 16711884953) (lf 3522871) (lf 128657491050586)))) (node (node (node (node (lf 2617368583) (lf 136355548954736) (lf 2617368583) (lf 2617368583)) (lf 63225610018867) (lf 2072789) (lf 3162443)) (node (lf 792721505079378056) (lf 11658900734476825231388) (lf 1925227) (lf 3424633)) (node (lf 50031738707979) (lf 99740291179273090748661770) (lf 68727597867123) (lf 119857237147676)) (node (lf 7046766631) (lf 1745107) (lf 3547567) (lf 15435874358))) (node (node (lf 22541666230281) (lf 4094107701) (lf 1859683) (lf 3473751)) (node (lf 14161240211) (lf 581699) (lf 62129722712109) (lf 3506559)) (node (lf 10551681742394114621454) (lf 7315497035) (lf 139104933028021) (lf 14630469662)) (node (lf 58827026571307) (lf 119311441748119) (lf 3440927) (lf 16912449594))) (node (node (lf 13624270987) (lf 1515577) (lf 56631493189671) (lf 3359079)) (node (lf 47832446984211) (lf 56630687883271) (lf 1080994218401956012) (lf 128652524994576)) (node (lf 10805780625) (lf 13893157006) (lf 136905573990584) (lf 14362632278)) (node (lf 7315365933) (lf 136903762043093) (lf 3440943) (lf 136353267253326))) (node (node (lf 43433863536651) (lf 33539064487963) (lf 66528037642281) (lf 3342701)) (node (lf 7969822190145161576596) (lf 729161) (lf 132506990739632) (lf 10201374744)) (node (lf 98967590600866) (lf 63228026183699) (lf 1056863) (lf 13825065006)) (node (lf 1360112928808026126) (lf 1558297154224275530) (lf 3391803) (lf 138553095848026)))) (node (node (node (node (lf 4765048839) (lf 138555109113976) (lf 4765048839) (lf 4765048839)) (lf 63225878470707) (lf 2072733) (lf 3457359)) (node (lf 1812127763) (lf 16980091037) (lf 1630362445917470762) (lf 3219847)) (node (lf 1286173) (lf 113813212455051) (lf 68727597867093) (lf 131951865233436)) (node (lf 89464347826477860678582280) (lf 2007253) (lf 3457291) (lf 16643981366))) (node (node (lf 900812294652502150) (lf 12685058227) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 46731190542357) (lf 696393) (lf 110016382146554406048989228) (lf 3309953)) (node (lf 10551960966121102950414) (lf 15906480331) (lf 1135043461982617780) (lf 16107044894)) (node (lf 58827831861259) (lf 118761685827734) (lf 3178789) (lf 15704342595))) (node (node (lf 15944059559947) (lf 66524279136297) (lf 1612345298024710182) (lf 3506535)) (node (lf 47832446984199) (lf 127008023060679) (lf 70926084186217) (lf 138548129792016)) (node (lf 319523) (lf 5302198289) (lf 70926889558077) (lf 15704342563)) (node (lf 12685025453) (lf 14564384921) (lf 3244337) (lf 126458199326806))) (node (node (lf 113809185431691) (lf 1414163272303001626) (lf 132506789404873) (lf 3457393)) (node (lf 17044376608779) (lf 15638012103) (lf 63228563054643) (lf 133051108442136)) (node (lf 56628540153895) (lf 133605361361107) (lf 8658034801) (lf 15435874350)) (node (lf 26941189333009) (lf 14698569931) (lf 3522875) (lf 16643981413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ca410c3810775 0x1abc32b482380da 0x209635785b28caf 0x196c413c6990bad) (w 0x20ae02a83549053 0x20a416c1150275 0x1a6434b482f80aa 0x20ce01483569063)) (q (w 0xb2241ac44108c9 0x11c42a243e387c6 0x1fb408a87ac906f 0x166435685789073) (w 0x20f635786929077 0x1ab241fc06b06a9 0x195c34948418d5e 0x17d635785f49087))) (q (q (w 0x5bc308864b0b8d 0x164c32e48458582 0x21064208692908f 0x212e41b88498af2) (w 0xd4241ec83d0bc9 0xb2c1a8484d8772 0x21461718350909f 0xd5a429c1a70929)) (q (w 0x14c1aa485580ae 0x216618e835490af 0x7c242dc5970b79 0x1424254485d8306) (w 0x218635b857890bf 0x16f42bc85970d71 0x176434085b88b7b 0x219608a813c90c7)))) (q (q (q (w 0x1cbc433c1bb03e5 0x1a742f048698e56 0x17860b782250b7e 0x1592435c2450a7d) (w 0x21b62bd85210512 0x21be100847709d5 0x8a2438c8630279 0x130c2774873847a)) (q (w 0x1c4c192871c90eb 0xfb421a48778e2e 0x21ee1f7843490f3 0x1a8243ec7570021) (w 0x1a0430f487f8b32 0x188632686208c3f 0x16ca2c8c5910bd1 0x109c39b45b390fe))) (q (q (w 0x46408d80109103 0x18fe357863e8233 0x17da441c5950bf9 0x221e2da88858d4a) (w 0x42441c8830c8d 0x18fc350475b8eb6 0x1d463a880109113 0x15e2445c58d0c25)) (q (w 0x106c164488d8d66 0x223e21a83ed07d2 0x224620d84170591 0x17621ecc3d907c5) (w 0x10bc3f443e38b26 0x10bc3e448938e8a 0x10b439a48958e66 0x179244ac8950862))))) (q (q (q (q (w 0x16542f648978d5e 0x226e2dd82531133 0x16dc31ac6990c69 0x18c244fc3b1113b) (w 0x16da318c6930d5e 0x1d3400848a18b22 0x228e34086b48e9b 0x7d42ecc5790bb2)) (q (w 0x17762cb85dc914b 0x1a8a208c4110591 0x16542dd48a78d4a 0x22a644787a08b2b) (w 0x5da09cc89f0271 0x182416047578eae 0x1dbe3b781769157 0x16360b7858d0b91))) (q (q (w 0x179a2e4c5290aad 0x95413f88ad910a 0x22c622084aa915f 0x18cc459c6a50c81) (w 0x22de2bd8744916b 0xd5a45cc8a1026d 0xb6c1ab48bb85c6 0x22fe2948552917b)) (q (w 0x1f7a460c61f0b71 0x13ca461c7e308fa 0x209c2f448c5899a 0x1bf2413c1f50bd3) (w 0x1de2463c7030afa 0x20a464c72b085e 0x232e1ab835100ae 0xd44466c33d0591)))) (q (q (q (w 0x234644f813e919f 0x1caa469c72b0ef2 0x1cd246ac7770862 0x10ac3ed48819102) (w 0x1fd2440c881085e 0x117246bc7430856 0x10c43eb48d988e2 0x10bc3f348db8e86)) (q (w 0x1d2400848dd8e86 0x238621c873c91bf 0x218c09f48e38e82 0x69c27a48e583ea) (w 0x40438d48e78342 0x1ada474c7ad0e76 0x16ee2dd86b78c9a 0x13d2475c5bd027d))) (q (q (w 0x164c33f48ed8606 0x19ae357866a8cff 0xa02173c2e706ad 0x1a1a477c28f0376) (w 0x1abc34146878d32 0x23ce172835691e3 0x23d63c981830fd9 0x23de24e866b0d41)) (q (w 0x1a0a47cc6a50bcd 0x1a4c2a5487f90fe 0x12d427987e291f7 0xc41ab48fd8966) (w 0x24062f4824e91ff 0x160a481c5e903ed 0xc2df89058d3a 0x6dc0de890782de)))))) (q (q (q (q (q (w 0x242e23785469213 0x1a12486c5170e85 0xe9c128490f8d4a 0x163c34985e70a92) (w 0x15dc34186850b32 0x94441e8548874f 0xe9c28283a90746 0x7e427943a38aee)) (q (w 0xea60dd81f6874f 0x1d122c7c4b309dd 0xc2c24e4683921a 0x16142c18002907b) (w 0x161619383548b07 0x84c2cc85e504a1 0x229c33e45998d26 0x19f628a85648bcb))) (q (q (w 0x1752486c5170a09 0x17de2fb89118d4a 0x244e3da81bb0f0d 0x7da48ac21f0505) (w 0x165c2ff49178306 0x246614787168b2f 0x111248dc18308bd 0x17d4350444582da)) (q (w 0x164e2c985ea923b 0x12c248fc32506a9 0xe8a490c05500ae 0x11c447d43a38a2e) (w 0x248e238854a91f7 0x140a492c4c30955 0x103420849278a2a 0x24a616d83508823)))) (q (q (q (w 0x98406588b904a1 0x1a1648886849173 0x17ec495c6810cdd 0x164e2c9865c925b) (w 0x9fa497c45f049e 0x6ec2504931843e 0x24d6352866c9267 0x165c13e49378bce)) (q (w 0x24ee23f84ee9273 0x19b2234c17908d1 0x60c480466d9222 0x18a634e86289203) (w 0x100a30bc69d0c2d 0xc1404c4911864a 0x24fe2bb8922927b 0x15a24a0c17904a5))) (q (q (w 0xf541644943896a 0x25161e083bd05b6 0x251e1ed82db077d 0x25144a4c3970591) (w 0xe04201494b928e 0x253e34c865a929b 0xb224a8c4070591 0x10144a849538736)) (q (w 0x255e17e83bc92ab 0xeea4acc3ff0775 0x6ac249495b87aa 0xb224aec4ef09e6) (w 0xef44afc3d507b6 0x258e2f481f092c3 0x233a4b2c3eb0591 0x19024b3c2c3058e))))) (q (q (q (q (w 0xffc1e048f991f2 0x25ae19e895e92d3 0x154c2ac82450a79 0x25be1e6854892db) (w 0x25c622e859304a5 0x154c2ab81af0921 0x15dc47b856892e7 0x1b9e373801091ef)) (q (w 0x94a4bac3dd0869 0x241430445e98bd2 0xd4304c2c10006 0x3c405f80bb0072) (w 0x241a482c14b01de 0x14fa4bbc215043a 0x1fc2123c571048e 0x10d22b8c6d306c2))) (q (q (w 0x25e616182c707e2 0x24524bdc46f0aa9 0x10b43bc49158bee 0xc0c21a497d8eee) (w 0x258e4b1825492ff 0x26063bc84270ef5 0xef201dc03b0591 0xe7c28649838702)) (q (w 0xd424c3c37f130b 0xb443bb8989864a 0x262e16584410efe 0x26362a981af0aad) (w 0x1b2a4abc9570781 0x100a4c7c77100da 0x33409d4991867a 0x1a942da4993885e)))) (q (q (q (w 0x15e44208548932b 0x1ac24ccc517132f 0x15e41fb899b9166 0xfe447c8250933b) (w 0x182247cc371043e 0x14324cfc30d0626 0x221c14049a18882 0x269608089931347)) (q (w 0x4fa4d3c3dd0779 0x13624d4c2511142 0x83427849ab8686 0x26be25a849c935b) (w 0x9e0138301007d 0x19024d8c47d09e9 0xfec4168995932a 0xda430449b3822a))) (q (q (w 0xfa416449b586e6 0xf9c4b243e987da 0xc4408183fa92cb 0x13bc0f189aa936f) (w 0x1a0432249b989ea 0x128c1fb866f8cde 0x40409d49bb8622 0x1b040a386e0937b)) (q (w 0x254011803e937f 0xb8c1e0403f8132 0xd5c01588ca9383 0x16e02d88569387) (w 0x16ee2bc85bb0279 0xc5c2c586050c39 0x1324254461d8006 0x2716109851090af))))))) (q (q (q (q (q (q (w 0x226612888990c71 0x9424e2c5151389 0x130c3c448a19142 0x8f42638176938f) (w 0x27262ab898d12e6 0x15fc2bd89c70f05 0xebc44e813e938f 0x227e44f813a9397)) (q (w 0x18e24e6c48108cd 0x1ade1d885790d6e 0x15e24e7c5bd1059 0x1a9435849d18d62) (w 0x274e2bc86a38d46 0x184c16049d58ac6 0x15e4451865c8c27 0x11c44ebc4591147))) (q (q (w 0x21cc2ab49d98f06 0x27760ad888e93b7 0x38c4efc15b0869 0x14444af89450162) (w 0xd424f0c2c7073e 0x27224f0c9e105de 0x14ac28889c987ce 0x193431c49e38e92)) (q (w 0x279606e86b68c73 0xb4421487710e56 0x15e4351856893cf 0x1dfc4f387768d47) (w 0x27a635a857893cf 0x1de24ecc9d90efd 0x2784176895b13ce 0x56421a49eb8ef6)))) (q (q (q (w 0xf0c1b086c913db 0x11642a1856293df 0x1abc34c86a10cb6 0x150e2bc86ad0d66) (w 0x27bc3c184c30f12 0x1ba41cf850d086e 0x10a425989eb079a 0x1de44f1878705a2)) (q (w 0x27843bb82ed12b6 0x1ae24adc77f0ef6 0x15e414189e18b2e 0x9fc48e856893c7) (w 0x3ec1098773051e 0x14443a481190e16 0x100c206839f0f12 0x1e0a08cc4b312b6))) (q (q (w 0x12944c2440d9096 0x17ba08cc11912b7 0x94435c85ef8c0e 0x34413089eb8af2) (w 0x27c6147870a93df 0xef24f9c28f0d45 0x257c018c3bb0062 0xb41a849f5858e)) (q (w 0x1de44f389f786aa 0x279e08c877b13ea 0xb444ed85430f0d 0x144421b89f70eee) (w 0x12cc3a4839f0a1a 0x4644fa8779000e 0x26044f383c30efe 0x1e222a1c11913ea))))) (q (q (q (q (w 0x256c2a189db9122 0x1c002811c8a87 0x279e147827e92b7 0x464201840f12b5) (w 0x12944c341198a86 0x190a08cc5430232 0x9522a1c6970d32 0x11044c246978bde)) (q (w 0x11044e441198232 0x1e1c295850d0a22 0x4663a48119138e 0x256e01882ed0775) (w 0xbba4e4c3c30775 0x71a4fac35113ee 0xf744b9405580aa 0x27ee1de877893f3))) (q (q (w 0xfbc37480cd0d6d 0xb2235bc9730786 0x46608c89fd8686 0x1b224ffc0dd0275) (w 0xd0c4a44a0186c2 0x11c422c41198232 0x119c0d185589407 0xe5c1c44a05890a)) (q (w 0x183630682c0940f 0xbaa504c5e50ac5 0x282e23284670066 0x214e232885308d9) (w 0x12ba506c47d0aa5 0x23ac3954a0f9056 0x6cc18584ae9423 0x285621588ea9427)))) (q (q (q (w 0x101c0a1872b0ef6 0xc741aa843500d6 0xf741de895b018a 0x4541414a178592) (w 0x276a50dc7731433 0xc744fa4a1d8afa 0x1ada510c2c9143f 0x13842b1872b0a2a)) (q (w 0xcf4254843708b2 0x1ab435786a105a2 0x15e435986990cb6 0x4643c18a1d0efe) (w 0x288e203877a8d6f 0xb22512c41b0f11 0x28843bb897d0d6e 0x1e0c50e8a170ef2))) (q (q (w 0x1ba235bc2c9144a 0xfbc1d88a17819a 0x4541fd4a278786 0x184630882c09453) (w 0x288c515c42b0af1 0x197434086b50e56 0xd4421b82cb08b2 0x11c42bf831d0952)) (q (w 0x152a35ac77f0f06 0x21061308a2b1082 0x116428a84370a19 0x1a64349865b106e) (w 0x15fc35686b30d5e 0x90c29f4a2d88e2 0x15e2517c50d0a26 0x1e0c3c3857f145a)))))) (q (q (q (q (q (w 0x222c2e64a2d8efe 0x147c13181890582 0x196c41b854b08b6 0x1acc35786990d26) (w 0x1cac4208a2b0d5a 0x15fc3be87470eea 0x28bc21b878708e2 0x21242a5465b8aba)) (q (w 0x196a357c2610d5b 0x10a451682cf05aa 0x1ba4511877f0f06 0x1ddc4ad83c307be) (w 0xb2419981190d6a 0x275a167c6b70f0e 0x109c510877705a2 0x1e0c3c384710afe))) (q (q (w 0x157451784370efe 0x288c16787790d6e 0x152167c9db0592 0x12bc1aa84f303b2) (w 0x65c23d4055863a 0x256a0cbc45908be 0x7640e3465b87ba 0x1ace25484ab0646)) (q (w 0x1cac1568a270869 0x116432e86810c6e 0x1de416886b3086e 0x13bc279846f0cb6) (w 0x1d2402a87770852 0xb3c164877f0232 0xb3c08c895c80ab 0x764279405580aa)))) (q (q (q (w 0x264402c81c70cbb 0x1dec19084af0e92 0x46416482cf00aa 0xb3e10786c880ab) (w 0x1ace22c846f09dd 0x13ca323c64d0c8d 0x25944b985570552 0x15429582c70232)) (q (w 0x1ade066872a8d6b 0x12ba3a4c9e10af1 0x374128465d8cba 0x1036206877e9093) (w 0x286a445c39f00a9 0x275e39582130366 0x1c2a4f0c10b0ee5 0xc2c1fd89e10832))) (q (q (w 0x17fc32089d7095e 0x1ae435886070d4a 0x222c02a85110af2 0x1d2413f45ff8232) (w 0x16405a811c8d63 0xc9420784af0806 0x17fc202877a823b 0xf544ad45ff80aa)) (q (w 0x1caa4bec97d0e93 0x286e3bd89d78856 0x14442ff897d023a 0x47602a81191116) (w 0x12ac254805d0659 0x1dfc50187828bff 0x25f61948a0e9117 0x283e2bd84170f11))))) (q (q (q (q (w 0x472513c0dd0ee1 0x15435a8787141e 0x4761e1843480ab 0x1ad62bc899b07f1) (w 0x23324cdc39b0869 0x15422084a9130a 0xb8c1dd40558232 0x28ae23e84ee941f)) (q (w 0x4f4037815d0d91 0x190632086a50b6a 0x40c516c06f0279 0x28ce4a480549463) (w 0x28d61fc89e10e15 0x63a221c16d0885 0x5b4223418f82ce 0x71e0b481c6888f))) (q (q (w 0x8aa116c16b0459 0x5ac114422b82d6 0x7260b481c88453 0x91a439c16b10e5) (w 0x5840e04247873e 0x20de2bf88368383 0xc62292c44f0a49 0xae418b43198572)) (q (w 0xc5615c8314862f 0x11e20e1c1610385 0x112c23d44798896 0x149e227852688f7) (w 0x89a291c44f0a45 0x58c112422782c6 0x6260af8188844b 0x12fa260c44d0981)))) (q (q (q (w 0xaec1bd44bf889a 0xde615d837886f7 0x62a0c6c15f0319 0xadc16c418b82be) (w 0x10f60b2843c85b3 0x10fa21dc1650875 0x10ac416443f82ca 0x21be2bf886e905b)) (q (w 0x18722f0c1630bc1 0x584484461d8572 0x267e15c899e9213 0x233a4dac2bb1369) (w 0x23244694a378586 0x28e60a4882c91a7 0xa2c4c5890005 0x161c001458b8b16))) (q (q (w 0x862cd80208007 0x1322c3c59f0099 0x1694055404d8b3a 0x2ae2d380aa8b37) (w 0x5ba2cec5bf02dd 0x170c0b7459f8b82 0x169e2e2816e8b4b 0x67a0b7c5c702dd)) (q (w 0x182c160419f8b9e 0xb0630782c08b7f 0x16022bcc6b90af1 0x1af42c045c18d76) (w 0x160635f85808b87 0x1322d6c6a50b59 0x1a642d5404d8d4a 0x8634c80208b57)))))))) (q (q (q (q (q (q (q (w 0x168a2cdc6990b35 0x1a042c345a38d02 0x16be32685ae8b0f 0x2aa2d8c6070b61) (w 0x1a7432740ab8c0e 0xe34f80028b8b 0x16fa2cfc69f0b3d 0x1a4432845bf8d3e)) (q (w 0x173e348862a8b8f 0x1a2a303c6910cc9 0x1a442d2460b8d22 0x1836348860c8b4b) (w 0xb022d3c6790b4d 0x192c30d42c18cf2 0x162632585888c1f 0x1732308c64b0c21))) (q (q (w 0x18142e945cd8c0a 0x162e302858a8ba7 0x420b3c1670021 0x5a4008416d82da) (w 0x5ae0b5801082d3 0x42302c7290021 0x1d94008461b8eba 0x192e38480108c57)) (q (w 0x42326c76b0021 0x1b1c008464f8ec2 0x2600481768023 0x5da006c00d02ed) (w 0xaf421e400f801e 0x10ee15e843a82ef 0x5da21ec2bd087d 0x112421d41778892)))) (q (q (q (w 0x10f6224843c8877 0x26ca21fc42f13fd 0x5144d246518856 0x19e621789e48ccb) (w 0x222a340c42711f1 0x11bc2a9878712ba 0x253c1d684590786 0x143c21b888d0c6a)) (q (w 0x1dfc02a83670232 0x1a4619e84a88d17 0x46434586998a12 0x1842345c0551466) (w 0x3a1e2c3c9078a 0xa9415482090492 0x6ac34c8a1d0f06 0x28743c184ef09e6))) (q (q (w 0x2e43bb82d10d16 0x1de41c48a21015a 0x1dfc02a81191302 0x1ad21e4ca33058e) (w 0x1074385868b93c2 0x15451983670d33 0xab421a469d93ae 0x13cc4ae83dd0d3f)) (q (w 0xf2434e8a1d0f06 0x28cc203877b0232 0x1a7615684f28793 0x154352c33d1291) (w 0xf2408c84410952 0x5c424984f48793 0x257435cc4d903c6 0x1af608589e68d77))))) (q (q (q (q (w 0x1afe1e484430a19 0xb241cb82c9073e 0x34004816a8d8f 0x1cac08a899282d7) (w 0x1c260a181510dd2 0x1af4394c41d0e15 0x1caa3aec9d1110a 0xc7c1aa806b142a)) (q (w 0x31405888df0286 0xef4018895b086a 0x10a446787768ec3 0x1a623b2c77b058e) (w 0x1dec363836713ae 0x42c38546998d7e 0x143a35fc41d07f2 0xf743b5c3890172))) (q (q (w 0x23e61a184f29117 0x269621a85570566 0x1e1a4d9c57b13b5 0x1e1c4b989b3134a) (w 0x222c36386991366 0x1a6428689b30f0e 0xf2436382c70886 0xb1c20d8a2e8d33)) (q (w 0x66417b88449117 0x151c2a28393039e 0x494093828109d6 0x16c42cb867f1062) (w 0x159c35586a90d4e 0xa3c0858471096a 0x10744dc870b0f06 0xccc3a387750efa)))) (q (q (q (w 0x222a1c9c7890f02 0x1aa61e486c70886 0x2602445c4cd12b9 0x1dec350883b0ec2) (w 0xf2436384430a26 0x269614787728ec3 0x107438587610ace 0x1aa429487890a2a)) (q (w 0x1dca3b0c6c70d32 0x1d841ee89810eba 0x1b1c22185130426 0x14a43c483c90ef6) (w 0x159a354c6990d52 0x1dca3aec41d13e2 0x5cc11784930726 0x1dec16388910a7e))) (q (q (w 0x1dfc3c385150792 0x1b1c21a81430d32 0x18fc4eb86be8727 0x1dec3b9875d0d42) (w 0x12823b0c78906ce 0x14a43b049b384f2 0x1aa428a86c70726 0xed43b243938d32)) (q (w 0x1d74350883b1302 0x1b1c3b988910f12 0xe4c34c86a90a2a 0x18e435b83ae8727) (w 0x222c3c146a990c2 0x1e1c2bd857f0f12 0x27ea3b0c6c70ebb 0x15dc4de8993018a)))))) (q (q (q (q (q (w 0xfec24d856a8ecb 0x221445988a70502 0x1cac3b286e893b7 0x1d9621a814302b6) (w 0x1d944f2c54d1371 0x42c14789db0b6a 0x14543c0841d0e16 0x1e242be87830aee)) (q (w 0xf243b085290ee6 0x265409e47618d8e 0x276e2c485e28ecb 0x8d406580c9044a) (w 0x49437486510136 0x10d40a1815b0e56 0x279408587470eea 0xa042b581bf0936))) (q (q (w 0x16c42cb86a10d7a 0x192431f810b051e 0x1dec20e86bf0e16 0x1e241b385150f02) (w 0x1e242be87830ee6 0x15dc3b0875d0a52 0xf2427c86990726 0xeba04dc77b0d8e)) (q (w 0x9fa0dfc5490c62 0xc6c4fa43938202 0x1b1c203809a8b63 0x18c61cb89848137) (w 0x1a6628783990a25 0x1afe1a688c10279 0x218432389e107f5 0x4f439546c78622)))) (q (q (q (w 0x221435e87728ebb 0x15c198476193a2 0x27961ab8351130b 0x84c3bd87610f11) (w 0x283c3bb47618a22 0x1d844c0c4291302 0xe5c1cf877b0e16 0xe6c20284170832)) (q (w 0x13d40f184d88ec3 0x24ac4f444d989de 0x279e3c08783135e 0x1d8616487610135) (w 0x42c2b4888907f5 0x14ac50649f1851e 0xb4c166860893f7 0x18260ae8a00859b))) (q (q (w 0x1cac0818641136d 0x107438584350286 0x19061e487810ec2 0x1ac4f085bb0e55) (w 0xcf420e83550e16 0x19043bb84350286 0xb4c4da45bb8ec2 0x5dc2c586548c83)) (q (w 0x17962f2856493ff 0x1ca418889f10ee5 0x1e043c184b50ec2 0x19e43b847298792) (w 0xd443bc82cb0e56 0x1ca43bb833d10a2 0x16ec1e187610136 0x28562de813a8e53))))) (q (q (q (q (w 0x1c2c10786c9028e 0x4541a1841d09e6 0x1cac3b8877301ba 0x26e2510c7610ef2) (w 0xb3c27a4a3388fa 0x21042ca846f1472 0x1dc43b980cb10c2 0x162c31742cf8e56)) (q (w 0x1e1c16786e88c5f 0xf0c51083dd07be 0x237a167c5bb0e52 0x16ee006800f0012) (w 0x84c394c3670a21 0x11bc0bc846a91bf 0x1d841678a249443 0x28961308996859f))) (q (q (w 0x1c2c4c9c1031325 0x50c0ad81550dd2 0x1e0c25a86a29473 0x289c39546a38f02) (w 0x1d841678a22944f 0x288e15684f4859f 0x1d8416784071435 0x1d861f389fa859f)) (q (w 0x1e0c2bd8a330f0d 0xf244488a1d0f12 0x267a167c2cf0136 0x150c41b43c986ee) (w 0x150e1b883cd07f2 0x256c4a280c51429 0x1ba408185430ef2 0xe5c1cd815b0e56)))) (q (q (q (w 0x10143bd84190e16 0x1e2416787850a2e 0x1e0c3bf82c9082e 0x274c2b345438286) (w 0xe6c2a18434906f 0x10143bd89d70592 0x22241fc45438592 0xfe445a83ae9113)) (q (w 0x27ee1b883cd019a 0x12cc09d85b30ac5 0x256c4a280c512ba 0x1ba408189fb0ef2) (w 0x145c1cb815b0e56 0x10d40a182cf0f0a 0x105c3c484190e16 0x1e1c2a184050ef6))) (q (q (w 0xfe22a1c2c90736 0x275c2a145b393c2 0x150e16484050ef6 0x17fa4c0c9810ef5) (w 0x14042b184370966 0x190c31f86870d42 0x3440df49d787f2 0x27ee51c872a837f)) (q (w 0xdc41fc864910b6 0x28543954a1d93c2 0x28743bc83bd018a 0x1dec21a814313c2) (w 0xe5c1cd85431302 0xb2420284190e16 0x10d22a1c2cf0f0a 0xe6c4c0c5570556))))))) (q (q (q (q (q (q (w 0x150e2a182c9073e 0x28e6135826f0b75 0x42c444c8890acd 0x13f41fc4a3b851e) (w 0x22cc51ec5670d7a 0x20ec4e886a1110a 0x13ca51fc10b051e 0x77426d4a41898e)) (q (w 0x12a4522c4b11487 0x6fe13081be948f 0x292621b85150a01 0x272a333c6110ccd) (w 0x292e1e680cd0292 0x12fe25f86110ce9 0xeb424e892b0c6d 0xdc418882d10872))) (q (q (w 0xb4403781388ceb 0x292e0378a4a8273 0x289628b8a250ee1 0x293606681451429) (w 0x1c2c39581011459 0x50c0ae81550d92 0x12f425d8844949f 0x294e527877294a3)) (q (w 0xef2523c325148d 0x221c35e4a5586ce 0x40c065821f0276 0x28f60858a3c94af) (w 0x1b2252cc10307f1 0x57442d872b1462 0x107438581430af2 0x28c63bd87770a86)))) (q (q (q (w 0x5443648a4b0dd1 0x28c421a4a4b82a6 0x296e01683c09463 0x10743858a3f0ee5) (w 0x297616787850a86 0x29743c4841b0a85 0xc441fb4a5d8ef6 0x298629885ba94bf)) (q (w 0xb22531c3111339 0xfda210c4210846 0xc2c1fb442386ce 0x163433b4a658952) (w 0x29a625a856294cf 0xefc1dd80b30715 0x163a536c2df14d7 0x10dc281458f88de))) (q (q (w 0x29c606283bc94df 0xefa539c2ff09dd 0x83c27a4a7585be 0x29e62208a2e94ef) (w 0xb4c1d880150699 0x29f622084a894f7 0x12a253fc5310a1d 0xefa540c4c50642)) (q (w 0x181c3394a838596 0x2a162c686688c0f 0x152543c2df0775 0x29a202aca79058a) (w 0x46c4a64a698a2e 0x77416184da8237 0x110453e84b10232 0x11b417f84668233))))) (q (q (q (q (w 0x29f419e85fe9513 0xc0c43a4a8b8882 0x1c2c1478836951b 0x1e143c385170816) (w 0x1caa547c789106f 0x4543954a4b9496 0x1dec1b8851713ae 0xdc451d870b083a)) (q (w 0x1de41a38a8f0ef6 0x1e1c3c487850a2e 0x28ee1b88a6293af 0x275c3c088370ef6) (w 0x20de3c487850ef2 0x1dca4ebc30309b1 0x138c2a34837906e 0xc0c5278434951f))) (q (q (w 0x229c2b484b309de 0xa3c2bc89d110b6 0x20dc205870b059e 0x702527c7730f12) (w 0x4040a0828100ea 0x276203ac72b144e 0x1d20e0c77f05a2 0x12ec28f86130ba6)) (q (w 0x229c2b48567097a 0x15e44e8885b0b2e 0x293c3c186a3092e 0x1df4205870b051e) (w 0x1de43c487870eea 0x20dc16782f10ee6 0xbf4525843480eb 0x15423f883506ce)))) (q (q (q (w 0x174e16787790f0e 0xfb41d886b70dd1 0x18d438484350786 0xb442bc888d10b6) (w 0x1de421285d30efe 0x1d43bd82c30ee6 0x174e41b82cf058a 0x109438489d70869)) (q (w 0x1dec16187730ef2 0x20dc16782c500ea 0x174e2e9857910b6 0x46402a830b0845) (w 0x72c0c9858c80ab 0x12cc26d886d09d6 0x10f422e86550bfe 0x7041688471086e))) (q (q (w 0x1df424b80550efe 0x1e243c383470e8e 0xb0c27c87730ef2 0x1d43bd8837059e) (w 0x229c459888d129e 0x1e0c4f4867f13a2 0x26cc1fd40558ba6 0x1e043518311096a)) (q (w 0x1dec3b9878900aa 0x274449a88b300ea 0xe2202ac5d30f06 0x1dc203ac32d0016) (w 0x36c4cf442384c2 0x174e06688ea81b7 0xecc1fb810f01b5 0x289437440db87f2)))))) (q (q (q (q (q (w 0x1e2421a83c307da 0x1ba41e68a248d6f 0x1ade3c486b702b6 0x29e2384c5c502ed) (w 0x10d208cc11907fe 0x21b652e883787b6 0x13624d9c2c514d9 0x2952525c2c308fe)) (q (w 0x101c5184a4f818a 0x16545294a318a86 0x10cc4364a5390c2 0xd1c2a18a31080e) (w 0x294c21a486d80aa 0x15602a886d07b6 0x16ca436ca8d0869 0xdc434545b39166))) (q (q (w 0x1a2c41b87788d17 0x107c204870b0ef6 0x28c63c280551122 0x21d42ff847f0889) (w 0x1b1c3854a538986 0x154204877b083e 0xddc064899e94ab 0xfe41fd813b06da)) (q (w 0x56439586e90206 0x28040a187470efa 0x21842ca86471403 0x29543c08a530f06) (w 0x1024178870b0ef6 0x28c4448841b083e 0x28c63c28055068e 0xf0c1f68a17075d)))) (q (q (q (w 0x21b43638780942f 0x10243bd841f0e16 0x1b1e02a8a31059e 0x98406785cd0311) (w 0x11741d8865504c6 0x11c4168843d0a96 0x125c41a877f0382 0x18d451884f90f0e)) (q (w 0x1e0c4468831129e 0xd6408489b4819f 0xc445318a7b07f6 0x1de437480cf0f02) (w 0xf6c1f682fd0606 0x22cc30f84350786 0x22344e889e90c6a 0x1c2c17887470efa))) (q (q (w 0xb3c204877b083e 0x1b1c3c180551462 0x4265308574819f 0x1dec430859513f5) (w 0x62606780550812 0x40c50a8a4f07f1 0x50c4e888b30e56 0x1dec20f870b0866)) (q (w 0x1de402a80cf0812 0x103c16440558312 0xd0c52140cf8826 0x13ca0c4c4a90962) (w 0xcc0c741c1841e 0x155a019c46708ca 0x2814019440f8786 0x173626284ee8827))))) (q (q (q (q (w 0xb22363c4c50951 0xf5c1644a318912 0x120c23243d787c2 0x119417e8a0a9487) (w 0x29761cf896c94ab 0x25b2530c47d141a 0x256a536c2c50912 0x120c4b649499292)) (q (w 0x2a46138855894f7 0x1e0a42bc32110ad 0x150c53684350c12 0x2a4e02a877b080e) (w 0x140254ac46f12d9 0x2a4a54bc88d0d0e 0x2592549c77b0812 0x2a4c3bd8a99880e))) (q (q (w 0x6a427a4a9380aa 0x6a627784c70b76 0x1114430864714c9 0xb1c262896d08fa) (w 0xdc402a8a6d0a86 0x150a532ca930f0a 0x1caa54dc2c5058e 0x1df41ae834901b6)) (q (w 0x14741b883f70e8e 0xc2c25484370a02 0x150c1a1837107ee 0x2234343864714f6) (w 0x1e0c54d88610c72 0x2a4c02a878914ca 0xd744cf40db8f0a 0x12a21aec5630a3a)))) (q (q (q (w 0x27c00d835d0966 0x111416883b308ba 0xfdc18580db0efe 0x18e4323894f07f2) (w 0x20ec430888d0d42 0x29944b6878308de 0x2a6c02a87470efa 0x2a4c3c283710f12)) (q (w 0x36e22284a88037 0x150c23e84c5067a 0x1184254435d85fe 0xbfc2a18343067a) (w 0x25b454983f314d6 0x15400d87791536 0x12440b9853c8a3b 0xd7428e89f90e8f))) (q (q (w 0x1de44b68a6b05fe 0x15454983f30036 0x107c51a401b9536 0x2a4c430864706e2) (w 0x22421aec01b0f0a 0xfcc535801b05fe 0xd743bc8a9b1526 0x107c500870a86bb)) (q (w 0x191c44882f1086a 0x1e1454988610b2a 0x6c1ae88750f06 0xd764d988908037) (w 0x1a8453184fb0ac5 0xc443c2883b13ce 0x1e043c184b51526 0x1544b6847d0036))))))))) (q (q (q (q (q (q (q (q (w 0x1de227dc7891536 0x147616582d114d6 0x24d424e84b30d66 0x22344e889e7129e) (w 0x1e2427d877f0872 0x1e04188878507e6 0x13ee54d8a930036 0x1e045498a3b0f09)) (q (w 0xd743bc46b38036 0x13ec54983f30d66 0x65c30384c086bb 0xbe419c84e103a2) (w 0x24d422c849d0946 0x147444689d1129e 0x15741ae877f0872 0x1e041888a9b09f6))) (q (q (w 0x1542a0877d0036 0x6e3c28a9307e6 0x1aa20e8c36d0791 0xdc41f786e90786) (w 0x6c02a83dd0ef2 0x4ea00dca930f0a 0x211c22c43398196 0x156429681a886bb)) (q (w 0x1dac28643c98aa6 0x13ee0ae843489c3 0xb3c1f583610d92 0x136228ec0550036) (w 0x154c2ac852d0352 0xb0c28e87830912 0x15400d82cf07d6 0x147629489808353)))) (q (q (q (w 0x15400d82cf07d6 0xc741a8401b8352 0x6a6185884e80ab 0x1192303c28f1479) (w 0xbf44fa46a985c6 0x1dae19286b386a2 0x71a3aec06b0eb9 0x10e422c477d83ba)) (q (w 0xd4442882cb0efe 0xb9441983be909f 0x20ce265857485cb 0x6224cfc32706a1) (w 0xb6c53549e7864a 0x20ac2584a01858a 0x1b1a51dc329146b 0x145c2b346c7863a))) (q (q (w 0x18562df8614947b 0x5fe239817f08b5 0x63a239c0dd027d 0x1a342914a658056) (w 0x1ac1ab45238c22 0x2a4e19e89528d1b 0x2a76430864707f5 0x143254fc2ff06a1)) (q (w 0xcfc2774aa18a56 0xb2424484d89547 0x287e1618a1e954b 0xb8c428898506ad) (w 0x2a9e16d89e4930b 0xcfc35c4aa98586 0x2aae11f82288d73 0x2572551caa309b1))))) (q (q (q (q (w 0x12044d646b98d72 0xfec4ca8140935b 0x130c2794aad822a 0x2ac62418552955f) (w 0x283a559c46f09b1 0x2ad617183bf0166 0x214a55bc1a108d5 0x290a55cc4650606)) (q (w 0x239c2334a4385ba 0x2af607d875c9577 0xeb255fc371075d 0x174c3954ac186e2) (w 0x145c20645d38ef2 0x11c442087709587 0x28943c288350efe 0x27943958a770f06))) (q (q (w 0xbf43c386e90ef6 0x25941f4840b0606 0x10d420e83c30a86 0x54c3c4801b0eee) (w 0xb6c1c283ba9083 0x3341b889ca944b 0x23ee41d88fa9397 0x257c1f485d30dd1)) (q (w 0x10d417e835700d6 0x6c3bb841d0a86 0x174c0a4872a8ba7 0x1b2421a83e90dd2) (w 0x232a2e9c41d1082 0x174a420c2db05ca 0xc7422345d382aa 0x232e161885306a2)))) (q (q (q (w 0xb8c3c3895d1585 0xf0c00d877707ba 0x2b042d986329587 0xb2c561877906e2) (w 0x10941618a370686 0x1ddc54d84350786 0x1c2c3c4877b0036 0xb8c46545b38ba6)) (q (w 0x1e1c00d8777081a 0x11b404789c2881b 0xcfc35c844709e6 0x232e1ab8351063a) (w 0x232c56184b313a9 0x257c3c38517081a 0x6c3bb83dd07b6 0xf0c2d9878909f2))) (q (q (w 0x232e50e8778881b 0x174c385877b081a 0x2a543c3440d8b66 0x12a43c08a69109e) (w 0x22344e8894f114e 0x11141a187890f06 0x109419e885109f2 0x1ddc54d840d0ba6)) (q (w 0x13e406d440d8036 0x36e00d877710a2 0x36c3c088a3109d 0xd0c20684ef08de) (w 0x2a6c2e98425067a 0xa0206dc01b0eee 0x36c465440d9106 0x174c385877b0b66)))))) (q (q (q (q (q (w 0x16ce203895e81b7 0x259435bc6b70f0d 0x16cc3bc84070a86 0x262426c484f81b6) (w 0x228e2a1830305fa 0xb6c465c95906a1 0x150c00d877712b3 0x26943514a37880e)) (q (w 0x1c2c22289e70d47 0x6c3bb84f90ba6 0x1ada4d2c78901b6 0x28dc3bc89a514f6) (w 0x213c203854309f2 0x284235bc0db1536 0xd444b4806b018a 0x6c3bb82db06ae))) (q (q (w 0x25a620385430286 0x20ba4d2c4f914d9 0x13d4258808f811e 0xd5416e82ff088a) (w 0x13e419289f706a2 0x14041d2854493cf 0x253c343883108b2 0x1dfc2378439111a)) (q (w 0x279c3c08a4b1372 0x1de44d287870a2e 0x101c2a186b712d2 0x1ddc06d884f086a) (w 0x109206dc7890036 0xb3c16185d31536 0x1a8a2a1c0db0f0a 0xbf44518351064a)))) (q (q (q (w 0x1c2c3c4801b0eee 0x1e1416782c30ba6 0x150a35bc54301b6 0x100a427c6b7146e) (w 0x154c42d8509157a 0xd441aa82ff0af2 0x50c1618325148e 0xb3c2a186b7086a)) (q (w 0x36c3c2801b0eee 0x174c38587890d46 0x10dc4c589d88a13 0xb3c1618119148e) (w 0x2a6c06d87850a86 0x213c3bc801b0eee 0x1e2435185090f0e 0x2a9208cc5d30e16))) (q (q (w 0xf2616184890792 0x1cac1e680cd11a5 0x1de40a1815b0dd2 0xd441aa82cb00d6) (w 0x174e2218a2e8a13 0x142419283ff1496 0x213c08c83c90f0e 0x36c3c28543059e)) (q (w 0x1ddc54d86b7086a 0xb6c1dd40db8036 0x1caa284c3810233 0xfdc3218635142e) (w 0x1de41a883710616 0x1ddc44883db05fa 0x150e3c280db0036 0x1dea321c2fd13c9))))) (q (q (q (q (w 0xfac44845438a86 0xbf454689e48d47 0x1a2c3bc46b78586 0x1e14448877b1402) (w 0x1ddc2a1841f0e16 0x154a2a1c0db0036 0x1224277868b8ada 0x108c3c3484f9122)) (q (w 0xb3c1f686e907d6 0x20d43bf84710d5a 0xb0c00d877713ca 0xbf418183c30f06) (w 0x150c16783eb0f0e 0xc2c3ae83548847 0x10d40a189e107f6 0x6c3bb841f0e16))) (q (q (w 0x218442d864701b6 0x108e211877b0af2 0x27841fd87650e55 0x1dca3aec06b0286) (w 0xc2c3ae46518ca2 0x21d417f835106ae 0x107c38584350ef6 0x150c16784230d6e)) (q (w 0x1d7606d801b0eee 0x29cc221856d09c1 0x1d744f282db05ba 0x150c16782c30846) (w 0x36c00d87771536 0xb2200dc0db0812 0x5244e540db873e 0x1de4374872b00de)))) (q (q (q (w 0x1e141e183dd07de 0x1e1c244847d0136 0x1e0c10786c90af6 0x108e34f801b0afa) (w 0x13143bc86750f01 0x1e0c1e1896507ba 0x12cc2bd87870afa 0xdc44ad87788a87)) (q (w 0x28b42da88b307f2 0x1c2c36483970206 0x5540ae82c90e56 0x150c21a83430286) (w 0x26c3c2842309e6 0x1ddc23e84890efe 0x15ec3c3857d0f06 0xd0c4b2409b8036))) (q (q (w 0x1092211c57b0f0e 0x156c1a181550a72 0x28e42dd8423086a 0x13bc27a8209041a) (w 0x15f43c1877b0136 0x6c3c4857b0f0e 0x108e35184348137 0x108a29cc2ab0ab1)) (q (w 0x1e1c04d87770c12 0x26a22a1c01b0afe 0x150c3c1455b8196 0x108c219884e8a87) (w 0x182618188908b77 0x52c3958a270ca1 0x1de4374841f0e16 0x1b24188895f07d2))))))) (q (q (q (q (q (q (w 0x13bc53b8781099a 0x15d2328c60910ea 0xac408446758a62 0x294c279848d03b2) (w 0x1e044e38875095e 0x22cc1fd89b70616 0x1b240818a2d0b6a 0x224420d872b0e16)) (q (w 0x10d40a1815502ba 0x1dec2dd87870ca2 0x150c04d801b0eee 0x4263b289b68137) (w 0x13ba158c5970501 0x1a022a1c2c90686 0x28ac359465181a2 0xf7419e86818686))) (q (q (w 0x1e0c2bd878712ca 0x1b2604d801b0afa 0x1d760aa8a1d0e15 0x1dec3b98a570ee1) (w 0x1cac0ad86e90286 0x1b2421a81550e16 0xb141e447658f12 0x1b243b28785059e)) (q (w 0x15f42bd87830f0e 0x1a8c1e4c01b0f12 0x1ade35b88908d93 0x1b243c3857f0f06) (w 0x1b261e4809b0036 0x1e14500875d0ef1 0x26c36484350ef6 0x155a3aec3c91122)))) (q (q (q (w 0x1d7429487658556 0x1d761e486c9086a 0x18d41fd81a90761 0x3342da85b71166) (w 0x21043bc83cd13f6 0x574374872b0206 0x1c2c3ae878702b6 0x10d43bd8891083e)) (q (w 0x26e04d83c90d92 0x6a62bd8a990f0d 0x6c0d484090f11 0x122429c41a98136) (w 0x15f42bd87830f0e 0x101420387890592 0x26c00d84350812 0x9bc2ac401b8352))) (q (q (w 0x6a60f185748137 0x29421e4c39d0a79 0xfe228fc5210a3e 0x110442945218216) (w 0xbc05981668d93 0x1c2e1ef83be8dd3 0x1d763c783610d95 0x1e3a3b9c5110f39)) (q (w 0x1104258477786c2 0x1e061ab878e8eff 0x29423c3c28f0ad1 0x1dca23ac47508ee) (w 0x162a3b9c5150a2e 0xb223c4c10d0222 0x1d3220cc41d0832 0x1442420c00f001a))))) (q (q (q (q (w 0x24420484f816a 0xe741ca850c9083 0x2542451c441072b 0x33446848d38736) (w 0x25462e6896491a3 0xfa02dc05b0e99 0x6c604c81b1060e 0x25a653e84411489)) (q (w 0x29544c5c3030591 0x23ba4e3c4411146 0x2bc02d49cb8216 0x9a4136884080b7) (w 0x40c215813c84d3 0x276616e82c884db 0x1caa4f0c343095d 0x20c1aa49e78306))) (q (q (w 0x23bc48e894293f7 0x29742a94a11851e 0x287610f8502942f 0x1d1e4b6874712e5) (w 0x289e1dd86e9077d 0x164e129859308bd 0x144c28682430451 0x12e625c8564946f)) (q (w 0x144a51cc3810a25 0x29161c0850d0486 0xe0452282290a25 0x254e4c88952948b) (w 0x119423681a7031d 0x29562fb828094a3 0x295e1de895712a5 0x17de0f985f704f9)))) (q (q (q (w 0x12a248ac91503e5 0x128252ec4b10efa 0x29ee0f98a738cda 0x11b2546c30308d5) (w 0xb7c1644a9585c6 0x2af61718a509537 0x5f60c2817d120d 0x1b320c2c4390a01)) (q (w 0x87c2824ac38406 0x14542f284ea958b 0x17962ac855708de 0xb6615b861505b1) (w 0x141230ac843127d 0x17740f84843921e 0x2b2610f824e958f 0x2b2e15e8449120d))) (q (q (w 0x2a0a566c1830875 0xb42364a838786 0xb7c4a9402b8056 0xe8a016c3c1077a) (w 0xbfc1ab43a3843e 0x11f4233495389b2 0x854144827c959f 0x2a3616e8a8c95a3)) (q (w 0x2b4e2df862506c9 0xbba56ac2dd1121 0xfa421a42ef85fa 0x17c030890695af) (w 0x2b6e21c850295b3 0x155a56ec48909dd 0x262c2aa4adf90e6 0x2e456f898b90e6)))))) (q (q (q (q (q (w 0x2b86294850f0a1a 0x2b8e2648aab0ae9 0x2b8c56f839515c1 0x14a4287850d0172) (w 0x143405c898a95c3 0x12c21cac3950a1e 0x1b324c5c4ab067e 0x2b963d28ae386c2)) (q (w 0xd0c2548323038d 0xe544c5822902ea 0xc8e287850d0172 0xe56038807d0d89) (w 0xe54399806d0d9d 0x235646a801a95cf 0xeba574c07d11d5 0x4043894aeb81ba))) (q (q (w 0x1c7a576c7a50e66 0x2bbe3d8873f0202 0x2b7a578c0dd1351 0x143c28680b90646) (w 0x2014168834c8647 0x24e42bc4adf8fa6 0x3400487509273 0x2bce1b087b08ea3)) (q (w 0x1cca3a8c00f0ea1 0x343024af586c2 0x1b1257bc00f0012 0x1a644354af986c2) (w 0x2a24175486b8a1e 0x2bf6220846c95f7 0x14ea57fc44108cd 0x2b943d8453b873e)))) (q (q (q (w 0x13c626184f095cb 0x10d2580c65502ed 0x26441974b0392be 0x14a42ba432f8806) (w 0x2c1e168878e960b 0x11b2584c4390f2d 0xd0c26b4b0b886e 0x1ca628a872889af)) (q (w 0x2c3636183610e3d 0x1b4c3f883610f95 0xb0c1628424961f 0x2c4e25a873c9623) (w 0x38a26bc4d70ae9 0x2bda58ac3bd0062 0x50c21a4b1783ba 0x91411e850e9633))) (q (q (w 0x2c7623884ea9637 0x104a55dc48d1575 0x68415a44138906 0x130c2ba4b1f8346) (w 0x2c8e18887369643 0xbb2592c31107f5 0x2c9e1c58a6b000e 0x127a594c4410645)) (q (w 0xbf441a4b2b8376 0x2c52e4b2d8606 0x144c2968b2f8452 0x2bda598c4410a1a) (w 0xd0c53e4a05940a 0x11045974b33863a 0x2cd631882c8965f 0x2cce22082dd1666))))) (q (q (q (q (w 0x2a2a59bc05d038d 0xcc17f82eb005a 0x2d40588b3702e2 0x2ccc22080070172) (w 0x129c545402d894e 0xc8459a4b399666 0xb430282e11672 0xe22016c05d0882)) (q (w 0x181259cc2eb000e 0x2ce259dc2e9070a 0x181259cc2c90642 0xb0c17085ff070e) (w 0x144c34c8b3b1672 0x1104253805d005a 0xcac302402d9666 0x28ba03ac075070e))) (q (q (w 0xb8403a850d0ada 0x12ac59982c505be 0x2cd4220802d1316 0xb6220802d1316) (w 0xdf42868533165d 0xbac4fe84410d32 0xb453e8b33000a 0x12c43be8a7c85d7)) (q (w 0xb417585338882 0xd8427a873e85d7 0xca597c0930d8a 0x1445978b3d8342) (w 0xb425887331242 0x2a24599830105fe 0x6fa175c44105d6 0xbac29941bf879a)))) (q (q (q (w 0x774502402d805a 0xb8403a8a7d0962 0x2ccc22082c305fa 0xb86016852d0a56) (w 0x262c53e8485162d 0xb841648b391416 0x14ac59984411676 0xb2170c02d0a5a)) (q (w 0x14ac164833d1662 0x5c401942eb805a 0xbf42418a050882 0x110429682e105d6) (w 0x2e411442e1805a 0xb41708b2885d7 0xc062208ae085c3 0xb84005852d0451))) (q (q (w 0xb42208323005a 0x6840d28b2e8a67 0x1ccc0ee805115ee 0xb2416f807480a3) (w 0x1459984b11316 0x14cc34c851305c2 0x2ccc02840758882 0x119c02e8a7d1242)) (q (w 0x1d40e28af7090a 0x14cc287852d05c2 0xb22016c441005a 0x2942028c4c508fe) (w 0x1d60168441000a 0x5d40e341a58efa 0x1c52841c580ea 0xb41cc838905c3)))))))) (q (q (q (q (q (q (q (w 0xb241908a270882 0x1a6429f84830a9a 0x29f403a82eb0a1e 0x11b40e2855d034a) (w 0xbae01688350882 0x2672170c2e10451 0x29f4185873f0afe 0x22043a18367034a)) (q (w 0xbac3a28529070a 0x144c1c387370a1e 0xb422081c505c2 0x9844ee86e28643) (w 0x7c42eb88310a8e 0x24c39686c50406 0x15fc18386050056 0x13cc39f84950642))) (q (q (w 0xbac3a285290e86 0xb8428785130a2a 0x2bdc0ec81db0e56 0x6cc03a81a5038a) (w 0x11b40d3817908de 0x1d601688350882 0x16341e7868f0a49 0x21bc2a5854703fa)) (q (w 0x225c33f869309d6 0x1b8c130824f0bd6 0x1c9c528802f01f2 0x15fc23681790e72) (w 0x8f4120872b0e5a 0x8bc298850f0426 0x125455c8af7060e 0x130c26587430e7e)))) (q (q (q (w 0x11bc27c855d0602 0xb441a846d034e 0x110403a84ab0966 0x110401682e08127) (w 0x1254162853f0a1e 0xb441a846d034e 0x24c4c584db02ea 0x24e22080750956)) (q (w 0x20d404984831669 0x110403a898b005a 0x3e631880508127 0x12ac01688350126) (w 0x2112016c44100ea 0x2a7201cc039006e 0xf3437640758216 0xf3437540938f6a))) (q (q (w 0x79c27941a58f3e 0x76e57a873e838b 0x256a120c87f0ac9 0x1d02170c3bb05fe) (w 0xb0c4a9402d805a 0xc1e24584f485d7 0x1562190c1450671 0x1a0219cc3bb05fe)) (q (w 0x82442045259526 0xd041aa4533841a 0x1f44c780910f1e 0xd5a1a0c77100d6) (w 0xd043c7820b004e 0xab4035807d131e 0x27821a0c72d0ee2 0x6cc0dd87991526))))) (q (q (q (q (w 0x4f42dc83e303e6 0x1dc40fc8101028a 0xb0c375878b0e5a 0x1c32340c3ef0682) (w 0x1e02340c681083a 0x1cb43b8806b00fa 0x1a0634089648efb 0x1e0621783dd0f21)) (q (w 0x7cc3cc81b3095d 0x225e080870c90df 0x10d439687810d01 0x82c4204681855a) (w 0x102c3864781840e 0x4f443281010f26 0x254e20e8ad69243 0x1e443c984071605))) (q (q (w 0x9b24cec42f0856 0x1c342bd81450b7a 0xd0420e87a10f26 0x257c44888d30dd6) (w 0x1a043cf83db07be 0xab421a872d133a 0x29f44e587988683 0x28fc2bc879d0b2e)) (q (w 0x22a438687930af6 0x1074203834313ea 0x1e7c161833d12f2 0x15ec508879a93c3) (w 0x1e843cc84d90202 0x102c20489890e1a 0xd441858aad0f26 0xbf418180cd0efa)))) (q (q (q (w 0x27841f482c90dd6 0x1e2c3b883410f22 0x1cb44ce86810f3e 0xd0615684350736) (w 0x15ec3c88a4d0dd5 0x1e844af83e90202 0x102c20484070e1a 0x19041d8477d8f3e)) (q (w 0xc4c459863507f2 0xbc42da85b7061a 0x3341f88141155a 0xf0c3ca874b0742) (w 0x1dca186c0e7022a 0xfe42b3821306ce 0x221445988a70d7a 0xa3c0a289210b6a))) (q (q (w 0x10743d0870d0af6 0x1e441ed895f1122 0x4541cd879f061a 0x267421a877d0f26) (w 0xc442ee886e861b 0x1e842bd80750af2 0x107420d83430e1a 0xc3437583e9067a)) (q (w 0x1e3c03e877d0f26 0x1dc40fc84350682 0x2674340879f0f16 0x1e3a186c2ad0e5a) (w 0x27dc4fd434180fa 0x1a062158a288c83 0x28f20b5c00f02d5 0x15f44a147738af6)))))) (q (q (q (q (q (w 0x21be2178aea8efb 0x26da490c427157d 0x10ac52c49438852 0x26de2188a2c933b) (w 0x264a432c42b10c9 0x10bc2394993828a 0x27860b28aca88e7 0x148a19cc3e10671)) (q (w 0x15f45084523889e 0x212e2bf884a940b 0x26ea4ccc57b1331 0xb0c2d849bb8852) (w 0x11d622584748b63 0x5f228fc44d0a3d 0x10bc468417d82be 0x4e6216813891a3))) (q (q (w 0x2b022f2c57d0bc9 0xf845004427884e 0x282e2bf8a6887c3 0x294a508c42914c5) (w 0x14fc2874a298586 0xa452d4a2d8d32 0x28fe21c845a947b 0x10f2526c31113e1)) (q (w 0x57457c4a538caa 0x119c544849494b3 0x76e0ed86c494b7 0x1b12531c3610db9) (w 0x17c41324a6982ba 0x296439942658b3e 0x12ac59b84a88be3 0x1740ec81c6953b)))) (q (q (q (w 0x11e20ecc8b114fa 0x1c2424f4479950a 0x282427547098b3a 0x2a1614787729413) (w 0x2ab6255898b09b5 0x24006800f0c99 0x2afe57d846c8c9b 0x2b063f285170fd1)) (q (w 0x27da565c3110945 0x2bc0714ae1864a 0x19be33784a295d7 0x257a57dc3710a01) (w 0xa4c0b74b17883a 0x19e03381e8965f 0x7a636d83610fa9 0x24006800f02d9))) (q (q (w 0x2cce00781669663 0x1e4259ac5170f3d 0xe7c3a341a5834a 0x124654f84908e8f) (w 0x2b6254fc4710a8d 0x49c09280bb017a 0x2ce61c0850c966f 0x49a59dc3810061)) (q (w 0x259259fc04900be 0xf344904b418666 0x14d41cd85569687 0x2ab40f184aa8a6b) (w 0x2d1e10186c4968b 0x2d262bd89d30ee5 0x1a841fc87290acd 0x1ca6430883b0c8e))))) (q (q (q (q (w 0x13d25a5c20d09e5 0x2d3e1068b4d8902 0x15625a8c2d10e65 0x9bc24285550792) (w 0x121610f82508793 0x2532120c2410a05 0x1b8a02cc05900ba 0xd425a9c6f3085e)) (q (w 0x257c4654b5587fe 0x10141648b5305b6 0x10ac37148cb880e 0x232e4658b578dea) (w 0x2d6637884310dc5 0x2432748cb9196 0x5a2327c00f001a 0x1e3a5adc00f0012))) (q (q (w 0x7d25aec7cf0306 0x40438b4b5f9052 0x2d8e09e886516c3 0x29ce0dd8a7310cd) (w 0x7c25b2c47d0065 0x16da342c5030d0a 0x40438e4b678d0e 0x2d8608a8b6096d3)) (q (w 0x60c5958937049d 0x199a5b5c21f0872 0x66c23d83370722 0x128c283850305ea) (w 0x2dac0f8845b08be 0x211c1f184390376 0x179c48785eb1256 0x199e0c1821f049e)))) (q (q (q (w 0x19a5b6c20909e5 0x1c43ea40678392 0x37406586f28393 0x25c60c1897096df) (w 0x2dc612888ad0505 0x2dce3c581bb0f31 0x2dd608581150e09 0x2dde214842b0e65)) (q (w 0x1e9a5bcc1030e1d 0x2dee376872f019a 0x2dbc37580cd0f21 0x7cc431886496df) (w 0x46006801096fb 0x3400780090c35 0x1b40c188e48c37 0x1b343d6872f0196))) (q (q (w 0x1b45be4b7f8dda 0x2b1e563857896fb 0x208252bc38114ad 0x1afa5c0c2ff0606) (w 0x15f44f446bf8862 0x2e1606e82529707 0x9525c3c1010641 0x2e2e04f8b89843a)) (q (w 0x113c0ca823902dd 0x108649d8420971b 0x2b125c7c9951339 0x114c5644ac586e2) (w 0x15e434985ef0a8e 0x14542074b919076 0x2e4e25a8b2a881f 0x16a2206c40d07f5))))))) (q (q (q (q (q (q (w 0x1b409e45a9904a 0xbf434f4825822a 0xd4416482ff09ea 0x1cd40dd8b7c8d3f) (w 0x50c10787790da2 0x1b439a4b7d83f2 0x15862b08546972b 0x16325cbc65302ed)) (q (w 0xb225ccc25f04b6 0x2b0450e4b9b9512 0x2041734b9d8fca 0xb9e495849e8103) (w 0x2732374c3270dd1 0x5e40c187df0882 0x2e7e0888582939b 0x155a5d0c47d0aa9))) (q (q (w 0x230c27a4ba387de 0xb9c5c14ba58fc6 0x11841ab42e7896a 0xac42bc4ba789ea) (w 0x27d4162869e8563 0x27d618e84ae8d3f 0xc944404ba9898a 0x14542b34bab912a)) (q (w 0x2eb641d86a10a1e 0x1ac25d7c14310f5 0x1cd43ed8881022a 0x144c34c83889763) (w 0x15a424d83fa9767 0xd9c28a88888937 0x2ed620587149113 0x221c0a04bb78202)))) (q (q (q (w 0x2edc3ed4bb98502 0x9ac2ab4bb7822a 0x11fc27a4bbb8a5a 0x2efe06c8582977b) (w 0x242a5e0c40b1101 0x123427a490b8a2a 0x2f164ca89429787 0x223a5e1cbc30591)) (q (w 0xe442934bc782b2 0x149e20488808723 0x26da5e4c5bd136d 0xa743ab4bcb90b6) (w 0xc8c259867c979b 0x28d452e467d9162 0x11ea5e7c325146b 0x11ee22d845f05ea))) (q (q (w 0x17bc10e8b8b0d61 0x12cc5954b8b8af2 0x194c21e817e97a3 0x2f4e2c185890b3a) (w 0x23b627988ed13f9 0x13da33ec4410cf9 0x6c61a183450362 0x11040ec84ed0065)) (q (w 0x2f5612f890689ef 0x9ec0a080d917a5 0x96c5ea4bd3842a 0x2f4c12a824f01b2) (w 0x21842ca81831716 0x22344a785790bde 0x28d25e9c1b50372 0x5ec1274a358882))))) (q (q (q (q (w 0x66c2b04bd584be 0x160c21b859d1656 0x93c109821d10d6 0x7c40fc82b504ae) (w 0x158614682850376 0x2f5e086821d13c5 0x9522b0c17b0ac1 0x27825ecc1f70262)) (q (w 0xa345ec818102f6 0x2f5c4f1827d0222 0x165c2f785dd15a2 0x3644f04bdb8af2) (w 0x2e4412a825f01a6 0x87c2bc85ef0306 0x16340bd8ac893c3 0x278421d86551732))) (q (q (w 0x1f7424b8b490512 0x6e42bc85ef0eaa 0x1cd410f8bdb036a 0x2e460dd87e093c3) (w 0x167421e819b08b5 0x1e42c585830caa 0x60c0f881f700e6 0x7dc126814097b7)) (q (w 0x2e7e0868b9e97bb 0xa340c0817b0b3a 0x278c13e8ad117b2 0x15e42cb85ef0bba) (w 0x2f864a8855897bf 0x1e4448b8a350fbd 0x2eac2fd83e30ef2 0x15ec44289d1112a)))) (q (q (q (w 0x2eac41f87e90fce 0x15ec44289d1112a 0x15a241fc7e90fce 0x15ec0f981f911fa) (w 0x17d435085fb07c6 0xbac3f145698502 0x57421a88d30efa 0x15a4035806d0da2)) (q (w 0x2254440883f0fc2 0x17d444286a113a2 0x1cd45db87790502 0x1fa43f3857b0f4e) (w 0x107427b84da8ad3 0xad40b9817503b2 0x1f7c220886b145a 0x1f743dd849717b6))) (q (q (w 0xa1427c87790eaa 0x1c540aa8289051a 0x1e445eb8569051e 0x22344a785790bba) (w 0x1f9c2bd89e30426 0x1e9c39a8bb70fd2 0x1e42b0897683b3 0x7643f08bdd00e6)) (q (w 0x17742f78693126a 0x20ec4e889e30b2a 0x1f743dd88610af2 0x2edc3bc87910eaa) (w 0xa343f3857b0e6a 0xa3c38a81550512 0x2f043d387e90ad2 0x1e9c2b4828f0e2a)))))) (q (q (q (q (q (w 0x11045d641d98fd2 0x1f743dd8bd30fbe 0x6ec3f084f90eaa 0x136e2bd86b10426) (w 0x216412983e916dd 0x1b4412f815d086a 0x1b40f789770f92 0x136c035807900fa)) (q (w 0x1d543ee87bb0d62 0x6d40dc8bb70f22 0x15e42f781bb0fc2 0x34c5df425f8af6) (w 0x5040f7825489b7 0x9d45ea859d09b6 0x16542f7825f0512 0x1f743dd88610af2))) (q (q (w 0x15ec5db87910eaa 0x1b4212fc1b50372 0x2c7410186b309f6 0x11c422d86570cf6) (w 0x12cc0c1869f0fc6 0x12bc3ef85b1086e 0x22045d5877f0962 0x6ec3f0825f112a)) (q (w 0x1f9c2bd81d90366 0x1cd43f487790f22 0x60c5d241d98f4e 0x97e0f981f703f2) (w 0x83c2b0c99b11d9 0x57441fc4350ad3 0x97c47ec06d0da2 0xf8c4e8857d0fc6)))) (q (q (q (w 0x245e39a85fb110a 0x10d4516c41d12c9 0x1c545d6c155146b 0x1e4448b8281051e) (w 0x10d248bc735176e 0x2f060ae8bbf9532 0x2f4e0f9820304bd 0x1c545e9828f14a9)) (q (w 0x2f04368840b00da 0x2edc3c889171102 0x10f422d49178e6a 0x16242378bd38ca6) (w 0x9343ef83ef1522 0x50433e8b6f01b2 0x22342ca86a1129e 0x1d543dd88611076))) (q (q (w 0x19f63f084f90f22 0x19a45ebc43d08f5 0x7fc5d2858d0caa 0x1d543ee81f503f2) (w 0x25da5edc54109f2 0x6d40dc818102f6 0x216c26d814097bb 0x2f6c0ff86610b3a)) (q (w 0x7d43aa87dd0f76 0x13144b284fa97b7 0x7e45ed86d109e6 0x15f43f18bdd03ea) (w 0x1eec10a821d0cfa 0x2edc3c887550fba 0x1f840da81b90366 0x8245204bdb8376))))) (q (q (q (w 0x14b4245875717c7 0xfbc1388ba31522 0x1f8c2ca814116de 0x1ac413f857d0bfa) (w 0x2f4c4614be5976e 0xfbc548858908de 0x16540a08b6f01b2 0x175c2ed857d129e)) (q (w 0x8745ee8bdb0cfa 0x1d543ee87bb17ca 0x6cc5db84f90f22 0x19f60dd87e10372) (w 0x13da5e9c87b16dd 0x1f8c3ef8ba5139a 0x218412a857d0306 0x5042db85950b22))) (q (w 0x9d438a815517a6 0x2edc3c8867d051e 0x245c0dd87e10e6a 0x1de43d387e903b2) (w 0x9ef 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,54408008319304680359378960),(13,770094),(16,127242025229758921382625287),(19,109412682498185),(21,127008760782983),(22,129208119345182),(24,118761685926023),(25,127558852821160),(28,16617053857904990317674203731435069449),(29,954875282531164297),(31,60452784991338113027678348),(38,126033247002113479417102347),(40,8892398125847945208020),(42,129206509478086),(44,1094495120404078731),(45,932330345151381558),(51,4787228084062333346866659438231690),(58,4722789871267363643421),(64,127007485730951),(71,797231153094451334),(73,1116976276444995642),(77,136904768684201),(85,130869245464505973024653331),(103,14698479773),(109,16443343048),(124,73451135939714570308608226),(132,2170450587824091512782729209135118),(140,972895731106570441),(141,8966104026352293486731),(142,1310809),(156,2089306092920087586909012038434833),(179,91819019944070),(180,94018043199622),(181,98968060395688),(182,124804368777350),(183,14905419600110310195234),(187,194621209362531),(190,2089335797133173826439968242941962),(191,13208413748962376736809),(194,13651113095330943262802),(196,1135039063265132746),(197,10847144907794660253702),(198,10847144912192706764806),(199,11275657350),(203,7302553858654636807934968194465862),(207,124523196595302106745061384),(210,1117010365533331510),(212,1139544858761240749),(216,8892253978219376738449),(223,316949224343168704206558650393),(224,16175169681),(225,10994736881380184383498),(226,132503836164269),(227,11544125578),(228,8929151935873978343439),(232,2332724719933924086383570313297926),(236,1135043461848416342),(237,131955220938782),(244,1089984369185931377),(274,11289920813158069854226),(275,11289920815357093109778),(276,12081062034),(277,16241819827),(278,16241811602),(288,316950433269082905973854011442),(291,16645005501),(303,6125904259124032394803949116669966),(306,247605237042488134778759692312),(308,101716369547318),(310,10551947455322220896270),(344,4722789854223926640666),(352,14794739153262386675778),(358,16617114724944771795730637837180223498),(359,16309092398),(364,247614002861602096447494873094),(368,8597218685024632193230),(370,118761685901447),(371,4612194984015730294826),(373,9298244509316563935374),(375,1035947225669755014),(384,1139547611231772903),(387,136905372336297),(390,1450038),(394,12175256455500821782538),(395,12175328513094859710474),(396,12175328519691929477130),(400,86441664338046867269173273),(401,1121530463943221474),(407,8634062630277010899082),(412,1121514518809747640),(416,927771213206642703),(430,1914087023150121030),(444,12470512451469814947858),(445,12470512453668838203410),(456,13724936103172250427444),(457,11584825526706189361181),(458,79170139185167),(465,309521584070567438007828676663),(467,16175169585),(468,11142315338119445266446),(482,122408203798455938494070850),(484,9298280542513239851177),(491,136903762043084),(492,119311441690777),(496,9187568539678377894089),(497,3481903),(500,14564294809),(518,28413114401664562478006298),(519,136901546647641),(520,16980336840),(521,1121523315976634569),(524,1638557),(528,1139543212715466909),(529,16980582560),(531,12618090910408166268998),(541,194620672491619),(542,194621209395299),(543,10551929453568162258970),(545,15705358563),(546,16242229475),(547,16242262243),(564,1044962122311188519),(569,10551929453568162258958),(570,2535600816102142132265419658395682),(572,2434149150677748454006948261855266),(573,891425031574052344718489354278),(578,11437499272096421175318),(584,8855486620551492485288),(589,63145347830456800377844448818769518618),(604,114852675792886373519163437),(607,2271899778577775247328590166507564),(608,13429788193594314162220),(619,9335151511563211866284),(620,1135039612953886924),(621,117570471175457090184601610),(624,9003105606939157643476),(632,1139543212648366256),(635,9298253505513118154766),(637,1769617),(644,8966104026902922125513),(654,139104933011672),(655,2535600817311215543840439949131810),(656,12765570287405265018909),(657,297140974714950986839901093940),(658,75264524579052974906122440),(659,16980295775),(665,132503232192566),(666,139104932765880),(668,136904768684193),(669,136355885498548),(673,132506722140360),(685,232749654376493142173167067150),(688,132505715212448),(692,132505715081361),(696,1080983767000760399),(700,28992077918),(704,1819525176280154224),(705,14351864145614343323654),(706,120410415939723),(707,128451098641342737766514699),(708,14942159955973048975366),(709,15089733908562725388294),(710,15089887040847405711394),(711,16174129257),(712,3449143),(713,31133455732197912253612054),(714,3514655),(715,3547451),(716,1697955469567909910),(717,127242468005662085500534803),(718,14315123789751604543522),(719,14499591230488700059682),(721,3481873),(722,14647165183078376472610),(723,14794739135668052885538),(724,2351385),(725,3449113),(726,3416349),(727,3514653),(728,1035948325181448397),(729,14698619095),(733,16980582641),(734,19261292638),(735,14499591248083033849922),(736,1783496379261190256),(737,1801510777770672240),(738,3187043),(739,3252579),(740,1139547611231617208),(742,132506923630797),(743,3252563),(745,76171477315285565692346578),(748,20335034462),(750,3547439),(752,282280554095039643588122443794),(754,616559428347343398083389521968),(756,1364621477110136854),(759,3547447),(760,113260503113758),(762,3383611),(763,18136064235226508149735438),(767,8707921672962785788108),(770,80273610948638),(771,63145348290971402350547985950191345693),(772,16980451545),(773,3252597),(774,14647165200672710262850),(775,3318091),(776,14942313105852063088706),(777,15052993570294320398402),(778,108505556931442195259129912),(779,3187019),(781,1035926881885814886),(782,262466865186225991416331452422),(783,3481935),(784,3514703),(788,3187027),(789,1080944184179867760),(791,12507189738243388162054),(792,16309305557),(794,3449175),(796,3514711),(799,3383643),(800,113813010645130),(801,8634058130525741744329),(803,3514715),(805,702641815480746012),(806,1116991675178483832),(807,1053941280395296874),(808,284753715308032908034016755737),(811,3383655),(813,9187514494833246453960),(814,1085497268340605101),(818,26296350451642499535708185),(819,163354646046384696539016463816118745096239),(821,3383659),(822,2973999),(823,1562807901146923050),(826,1139544312226742453),(828,4722762847470307696671),(831,3481969),(832,1558295503815794719),(833,1135043453391888414),(834,287236849347309189185243791398),(835,3449203),(837,1139547610829095128),(838,13893156879),(840,129758144512205),(843,1950088878576943126),(844,133605831123122),(846,16175169697),(847,8892366589103936471242),(849,16980582617),(850,14161633480),(852,1044962122311327951),(854,4722911475605470642232),(855,38690090808160015501156377),(856,4722789854223926706202),(857,1035947225669820618),(858,576512435457507354),(859,1139543211507392719),(860,76171477306278366437531848),(861,76171477306278366437540040),(862,11585118278274758623261),(863,23879015370781403396653070),(867,1085496717980852429),(868,74962367014719950362837190),(883,684627416971264024),(884,8080624277619236724887),(900,492747810991224017340240771176099479879714),(901,118210788794518),(916,601692661014597149105469227034),(931,623997044472097268399620161736),(932,8486470664938361307336),(934,80273610948662),(936,98967590600762),(939,963869287847886934),(941,981864992377716826),(942,113259362263094),(944,1121529914053157077),(946,136905573990561),(949,8671005662968872091855),(951,1135006073687965820),(953,1711436585998639164),(955,113257281404945),(958,1711436585461702716),(959,1094503917571096746),(960,98967925956662),(963,14020102025498287628317),(964,123615100291544634567647238),(1040,1094495120471548102),(1041,11142049619144025038865),(1042,708130115585571620661728894993),(1043,1400645875545718798),(1044,2941231),(1045,113813010866315),(1046,10551947470165694996502),(1047,94017909022854),(1048,3449209),(1049,1139544861915447469),(1050,1094503917638443206),(1051,14430052512),(1052,1035947767907999771),(1053,27717009502),(1054,1630414672786972770),(1055,16174547089),(1056,98967590600758),(1057,1878064824006098994),(1058,2028448957264014187371642338213922),(1059,3481959),(1060,11437373169657520209951),(1061,4464634545523806421080),(1062,968389932254576791),(1063,1099011913835307155),(1064,127008023109834),(1065,9150666051479267770566),(1066,113813078196363),(1067,1139539913509396685),(1068,129206509478030),(1069,3547423),(1070,11142297321521979711530),(1071,9039999100585275711690),(1072,28723642462),(1073,2482463),(1074,10551947470165694996494),(1075,11142315338119512449038),(1076,1360145914559447054),(1077,9298276039463032791218),(1078,1139543212648112288),(1079,12617969311018801094687),(1080,11179150264627227738126),(1081,12416606354),(1082,139104396075240),(1083,7490080713748104462364),(1084,13490192537),(1085,16711418009),(1086,963850593868234838),(1087,3121523),(1088,14631485535),(1089,2842939),(1090,3416379),(1091,2580767),(1092,606654394809750490895757049882),(1093,9335169526511208865992),(1094,28186771550),(1095,16979853465),(1096,2072776),(1097,138552827412575),(1098,14362984543),(1099,702593981086949403),(1100,1544765462205054998),(1101,1292563883072208918),(1102,2810143),(1103,232759326963731751916523438102),(1104,1292563883072307222),(1105,1094503917571219669),(1106,4722789847626051534862),(1107,3416445),(1108,87971198894134),(1109,14315123807345938333762),(1110,2580791),(1111,18136064257745605194104854),(1112,1094504467595583658),(1113,3416411),(1114,2842967),(1115,138547123134494),(1116,299598114081900267279946555406),(1117,127008023109774),(1118,118211393167502),(1119,1139547611231748312),(1120,2744607),(1121,9187528005075795230806),(1122,139104395829424),(1123,1135039057694302232),(1124,14362075182),(1125,10201325592),(1126,14228742344),(1127,116562125717702),(1128,26599578080260235488075790),(1129,14698619080),(1130,1687598),(1131,136354072559711),(1132,13208413754460270542886),(1133,136353267253343),(1134,136353804124255),(1135,134156726722611),(1136,1053905541636317214),(1137,1089999759597133854),(1138,232747236229651964539936358414),(1139,16174620839),(1140,126454307012635),(1141,4722789838828884639758),(1142,132505715507376),(1143,94905289007684416478355482),(1144,3383667),(1145,118211392684167),(1146,1035947767102824487),(1147,37782916841616125547069500),(1148,16174915760),(1149,38690090848697360352739384),(1150,8892294461130415529999),(1151,113809588076679),(1152,11179190810219624415279),(1153,1400645325454360590),(1154,3122240455364105195389349438561857214248787978),(1155,2028404384168011861222355525255174),(1156,2170465435547780508135207559380998),(1157,13873055053439984148536),(1158,13651153631026661179442),(1159,3416435),(1160,1058466323049865370),(1161,136347495784491),(1162,284744042720834825738631987214),(1163,75263528040471450194665514),(1164,8043483046404751335483),(1165,13208332681418425950255),(1166,3121467),(1167,129207314800782),(1168,12618090910408166268950),(1169,113643749955255696299327544),(1170,1139543212648317098),(1171,1666466560019808306),(1172,118211393175753),(1173,3481963),(1174,2974011),(1175,31133455732197912253710374),(1176,11585073225236054728730),(1177,13355929156954310008879),(1178,3416427),(1179,2974007),(1180,4722789854223926706218),(1181,132506990731465),(1182,8006792248282808721548),(1183,113643491664804369251631160),(1184,1396207697464320022),(1185,12765628834200219279389),(1186,968389382498779286),(1187,118211393167510),(1188,8486475169637231853768),(1189,118211393192086),(1190,1094495120404332698),(1191,3449191),(1192,1121528814138884313),(1193,10738704537),(1194,1794248),(1195,118211594494102),(1196,986407080080040137),(1197,8486475169637500305608),(1198,1117025214578606280),(1199,14564384972),(1200,118211594518678),(1201,16624574910307145563291670),(1202,16711885004),(1203,13893214406),(1204,76171292834334579537576138),(1205,14564384971),(1206,9298280542513307254996),(1207,113643749955257344492765209),(1208,31435871654542306642878486),(1209,9187577558973267247304),(1210,16711868576),(1211,16616688732438838669006218255830958086),(1212,1117010369090683032),(1213,136905573728361),(1214,129758144356491),(1215,15638012064),(1216,16712106200),(1217,1094495120471548054),(1218,8634116677871190270156),(1219,133605831172309),(1220,129207314800838),(1221,129207784546474),(1222,136905573990569),(1223,79168461332495),(1224,120410617782426),(1225,10551947485558790660121),(1226,2842911),(1227,4722911482202540408888),(1228,4612231017210527285304),(1229,1745056),(1230,1558295504352436253),(1231,120410416398475),(1232,1099011915513651410),(1233,1292566082363932698),(1234,9298280541962477576307),(1235,136903627784342),(1236,232749654376493142173167042574),(1237,138554371817644),(1238,132506990731433),(1239,13356005721448725102666),(1240,136905372786864),(1241,8929264583050610270409),(1242,2028466291749516060052333485178886),(1243,10551893412126692425745),(1244,138554640253160),(1245,3948044634570608992298),(1246,86441664356061815668711446),(1247,5756068777307792465944),(1248,1040449725517127830),(1249,113812742398096),(1250,133604756594739),(1251,73450914551754191149842636),(1252,118211594469465),(1253,94905289007702009469853725),(1255,38689094625413994817773590),(1256,27918336094),(1257,25569525854),(1258,576529479565672542),(1259,9298244509317235048649),(1260,1040448076048335047),(1261,11326598117525976858630),(1262,2072729),(1263,1769625),(1264,21468191652279222893206196797374023370485052923951),(1265,4722789853673566847002),(1266,1053962173465329862),(1267,56628540137502),(1268,28455207006),(1269,4722789852024635015190),(1270,14496768145),(1271,38690090763120168722120729),(1272,316950432973840415854866948125),(1273,4722929492203003142173),(1274,1062978718568915114),(1275,13893189767),(1276,9187577558973267239112),(1277,932356183204905094),(1278,15906537672),(1279,282281160218219458583758716934),(1280,8929206035155875651785),(1281,13208413754460270772294),(1282,37783101309035418944249882),(1283,119861130453138),(1284,38690238436166247409057840),(1285,14020088512500852465771),(1286,1121530463808970968),(1287,1040450275608510671),(1288,576519582283087951),(1289,129758143275051),(1290,4722789838828884672534),(1291,1135044011537268952),(1292,11584965138294637936671),(1293,14630510638),(1294,13651113095330338922551),(1295,1058472370632253645),(1296,127006881423399),(1297,16175136929),(1298,8966090515553747280019),(1299,972895730300936330),(1300,76473487400253688167121097),(1301,136905372827879),(1302,16711884957),(1303,9298276039463033012434),(1304,1121528814004502732),(1305,1135044011470176487),(1306,16711418013),(1307,133605831098514),(1308,1094498968963571890),(1309,129207784562827),(1310,118211594018951),(1311,13208386729564038815782),(1312,132506923172013),(1313,1121523315976560841),(1314,1094498968963571858),(1315,76171182131347190535807180),(1316,1666466567536140370),(1317,1135039612953878729),(1318,2596457946922180315549132560752669),(1319,118761684885527),(1320,127008761233542),(1321,224308023345251),(1322,1364623676401860634),(1323,1094495120403939478),(1324,88518269984798),(1325,9150666051479267508390),(1326,129207784521866),(1327,12765628835850292445263),(1328,9298280542513911357656),(1329,1116971880479072335),(1330,11275657359),(1331,13466573562360965169186),(1332,10804772880),(1333,8929206035155875692742),(1334,9298280542513911234761),(1335,1666456664482406450),(1336,118761685925911),(1337,32644945066125572801159182),(1338,1040450275608436886),(1339,16175136913),(1340,76171477315286115515269330),(1341,32644945066119525420056590),(1342,1094504467595583690),(1343,1139544311555596466),(1344,1085496717980950733),(1345,118207567044679),(1346,14020088512500852023325),(1347,1040450275608510665),(1348,127008761258150),(1349,8966180598543021719758),(1350,1040450824827379878),(1351,930969599633468180381940777009),(1352,136904768684185),(1353,14564286664),(1354,1040455773166624934),(1355,4722888963654916227154),(1356,16711901401),(1357,1040449725651321031),(1358,129758144512172),(1359,113643749955257346237980728),(1360,1121529913046376658),(1361,1135039612953886923),(1362,9298280541963685626060),(1363,8634058129426230116553),(1364,1053962174002225353),(1365,12685041810),(1366,9298240006267967209642),(1367,139104396075184),(1368,1121530463137759433),(1369,1135039612953657449),(1370,1040450275608486035),(1371,1044962120431968425),(1372,9150666051479267909830),(1373,1085494518957547689),(1374,1040455773166624902),(1375,8523413693231168536710),(1376,9298249001915302977622),(1377,648580472641036335),(1378,111829918476942290041921591),(1379,4722789847626051567654),(1380,11437499272096421175334),(1381,13355924648408021327914),(1382,13060772240176380764199),(1383,1121528813870399654),(1384,11585118260682304167978),(1385,33853612676369613555564610),(1386,139103724757191),(1387,13691519129),(1388,16616688715103144019930474951534026758),(1389,13651113095330943262770),(1390,136905372827849),(1391,6774919088359350094984720541106190),(1392,129207314800775),(1393,79172421148730),(1394,131955220938810),(1395,113259361722383),(1396,38689094571364202219560982),(1397,85222352937094),(1398,113260167282715),(1399,131951865233435),(1400,232759023588511171590498803726),(1401,131946697408529),(1402,113257281208337),(1403,98967590600734),(1404,79172421148702),(1405,13651113095330339184727),(1406,1094503917571063974),(1407,1094503917638443174),(1408,224308023312483),(1409,14430077088),(1410,1139547611231781052),(1411,927798153926205494),(1412,1035891143395270710),(1413,127006881923171),(1414,1080949682140209180),(1415,1080983771161952346),(1416,138553096478876),(1417,1053911039865626654),(1418,972895731106119826),(1419,14564384925),(1420,1769505),(1421,133605830893749),(1422,111225898316026438285582384),(1423,103365435777184),(1424,1139544862318485692),(1425,981843547941068830),(1426,12765628835850292420634),(1427,4908912642396202648349303235002568),(1428,1121530463943221479),(1429,13355929156955920621615),(1430,1094503917571219657),(1431,1000293334364073782189368819741),(1432,124806650757288),(1433,6641602578041531351174),(1434,1116961434917298230),(1435,3166841942105464870330712589260270865372815366),(1436,1099011914909573335),(1437,1094495120471548039),(1438,1044962122311016615),(1439,85836500474483299611451403),(1440,16711884877),(1441,103367622207080622914215958),(1442,9298240006267967250602),(1443,648580472037040158),(1444,563016481593081916),(1445,16175169705),(1446,132506654736553),(1447,16175128745),(1448,927798153926205470),(1449,117657945497624),(1450,120410684907718),(1451,119856968753176),(1452,113259898986520),(1453,810742502403670154),(1454,1035941169227751463),(1455,1616818657659502606),(1456,981870484633411611),(1457,708167594684214036332414230542),(1458,1121528813870399656),(1459,3039519),(1460,8633778846316015902747),(1461,284758853980834193189330411567),(1462,16175169709),(1463,117657944973335),(1464,17833722122377505911554070),(1465,128646484713515),(1466,85768014356507),(1467,13825204315),(1468,702611573541429275),(1469,117657945194519),(1470,596751782997775215625392275515),(1471,4665330586136624708362962993537056),(1472,1094502817254269129),(1473,233104854622302),(1474,11437373169657520111647),(1475,86441664356074460052430873),(1476,11437247068317056942099),(1477,38689094485802407912849427),(1478,14905496164052754554914),(1479,1292583126337576989),(1480,8634040044099287244843),(1481,109412398870107956040917039),(1482,963817602411536399),(1483,222109000056931),(1484,123617129618052973334986786),(1485,1040455772965273766),(1486,7505115548278825726657081645686839),(1487,117570471193471488694116358),(1488,1121530463808970936),(1489,136905573728409),(1491,8892371099850389192846),(1492,1085496716705767594),(1493,129206979223647),(1494,2039965),(1495,16711360545),(1496,65894352951968873040011314),(1497,8966135553199758000274),(1498,120410885242908),(1499,963817603216957467),(1500,232750863449850680044907839502),(1501,136905506881717),(1502,132506654941360),(1503,16711901344),(1504,16711901329),(1505,1085484072120484009),(1506,10588913033502492188701),(1507,16979796113),(1508,38689094571355955815202833),(1509,15975236169797300600849),(1510,9335016375533220200534),(1511,129207784661199),(1512,13356510121307851415599),(1513,1121513965697097751),(1514,11437526291494759424041),(1515,59822521789457141373682874577469112358),(1516,6288294709540321106910483858055195),(1518,2028404386284037923464322595741730),(1519,1427417850506677007530128195947216313386287135),(1520,1121528814138884280),(1521,16175161517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216433ec9650869 0x1b43e486d102ba 0x17a242cc06b00fa 0x7d412b82ab17a6) (w 0x1a7c3f182030bca 0x12cc147818312ca 0x1b4438a87df0b62 0x2f04205877f095e)) (q (w 0x13dc44a88811756 0x6cc0dd87e110b2 0x1de43c881d9122e 0x7663d387350fd2) (w 0x9f42fa86a10ee5 0xa3c5da44f7843e 0xfa227bc4f70bcb 0x13dc44045e9880e))) (q (q (w 0x1f743dd857b17be 0x87c39a87e90eaa 0xf8c12f44f78fca 0xd5212fc7910bf6) (w 0xbac0ae84351526 0x1b442c87c90da2 0xa0c12f806b00fa 0x87c39a87e3176e)) (q (w 0x80c2fb425f8f22 0x1c54368828f00da 0x2f7c440840b1782 0x13dc3f3825f0afa) (w 0x1fa43aa87dd0f76 0x1e443f2821f0e6a 0x27843438b9c84bf 0x1fa42bd87e5111a)))) (q (q (q (w 0x179412044f79582 0x12bc25884b3086e 0x2b0427b88811756 0x1f9410f87e90af6) (w 0x1cd45db86b089ef 0x30c29e8ba28bcb 0xfbc13880f70182 0x5040aa80c516de)) (q (w 0x179414782790e2a 0x1cd43f488610b2a 0x3063c887e5043e 0x50409e8baf16dd) (w 0x10d44c589648187 0x1c542818155086e 0x243c13f828f0abe 0x2edc06185b5110a))) (q (q (w 0x1f9410f87e90182 0x6cc27b87e710b2 0x97c0dd87e10f22 0x13aa060c7790e6a) (w 0x19fc23788c30406 0x24c428a85fb0aa6 0x1114147824108a2 0x1c5436884b3086e)) (q (w 0x12bc4b28bb70962 0x2eac203840b1782 0x1f9c06085771102 0x6cc0dd87e109ee) (w 0x7643f2821f04be 0x1de43c887a70e6a 0x6ec49c40c18fd2 0x162c529817e8187))))) (q (q (q (q (w 0x1f8a07bc21d12ee 0xe44283417f89e2 0x1a3c0ecc43b0a06 0x9062ce858d0b8a) (w 0x1104287890b08cd 0x45c20a87da84bf 0xe460988734822f 0x105638a81010e69)) (q (w 0x53c20a44f7853e 0x98437984f7056a 0x7e41c8825304ae 0x53e14081f103ee) (w 0x11c40bf44f78306 0x7d422e81f908de 0x13c200ec015003a 0x643f181f503f2))) (q (q (w 0x116c22f846f08e2 0x94c5cc8655087a 0x6e40da80f7003a 0x1f743dd87e109ee) (w 0x53a07bc1830eaa 0x74483414f8376 0x9540dc81b504b6 0x1eec13e8bd5049e)) (q (w 0x760c187550fba 0x1f8400e821f01ed 0x17742f7894f029e 0x15e44468b8b110a) (w 0x2f3200ec18313a2 0x10843f140f78536 0x5dc59584b3096e 0x45c2c489770ca6)))) (q (q (q (w 0x97c14087e1082a 0x84c10e824b17ba 0x13e43aa87dd0f76 0x5ec0c081790fbe) (w 0x11bc27587e2829f 0x22c423389250966 0x146c281417f8882 0x1056329816f0876)) (q (w 0x1622210c10d0e69 0x1cd425bc07900e6 0x13de100816f09e3 0x146e0e981b503e1) (w 0x1284595804513fd 0x75e0e981d710ce 0x13044338515151d 0x12cc19b80450aea))) (q (q (w 0x19dc0bb8b2b0946 0x25dc2ce858d0b8a 0x92c12f87e103ae 0x84c10a821d04ea) (w 0x15743aa87dd0f76 0x6040bc87df050a 0x1f6a29ec4f902f6 0x2a2439a81150822)) (q (w 0x138c26044118882 0x162c28a86770a8e 0x12cc19b80490aea 0x1262ae8b2b0946) (w 0x41e08381170e29 0x75c2c58b010091 0x9441c8809f10ce 0xa1408387550f76)))))) (q (q (q (q (q (w 0x1eec21081d68093 0x41414b409f8eaa 0x16742d385830c02 0x41c024825b013e) (w 0x1eec4f184110fc2 0x1f7c2ae87550fba 0x17bc2ee89d1126a 0x13e444688310af2)) (q (w 0x7ac0bf87e08093 0x14f402481b30376 0x17744e889350fbe 0x19ec44688310af2) (w 0x5ec0c081791076 0x1d543dd84f08093 0x11042978b9a813f 0x41e5b78734820b))) (q (q (w 0x22141408bb70e69 0xe4412941178baa 0x15e444285ef0502 0x27c0b7417f93a2) (w 0x2abc3f181fd0402 0x45c0fb81f103f2 0x87410a87550fba 0x20ec42b8880813f)) (q (w 0x2a2434c86930592 0x60c3ef844104be 0x41a0ebc7e502f2 0x15bc3ab8b1f02b6) (w 0x22c453f850f0996 0x1f7c129844104be 0x223400e85ef1062 0x1e440eb87e50af2)))) (q (q (q (w 0x3dc33a8756803b 0x130c5578209041a 0x6cc293801c84bf 0x84c3f081d7013e) (w 0x94a00ec791043e 0x4cc09a8281115a 0x45c0fb817f0e6a 0x20c40a7409f8376)) (q (w 0x27444468885126a 0x149c0c1821f0fca 0x763c8801d013e 0x57404fc5610869) (w 0x1cd403686d10267 0x45c0fb81f103f2 0xe6c47641178376 0x2edc47e8bb8826b))) (q (q (w 0x6ec08b824d0e6a 0x15fc3f1825f0fc2 0x87c3f2801d0aee 0x13dc0f8401d8f22) (w 0x1eec2ee851b03ee 0x2dba08bc7550fba 0x5fe39a814f93ba 0x45c1c8c5270af1)) (q (w 0x97c3f1857f03ae 0x94a08bc7e50f22 0xe443c885ef02fe 0x60c293804883af) (w 0x87c00e87e503ae 0x180c14b40498f22 0x146c0fb8321096e 0x17ac2f683e30b2a))))) (q (q (q (q (w 0x1eec3798b6f04a6 0x157439a87910eaa 0xbf421a41d793ba 0x1f6c27a846b16fa) (w 0x1f7c448840908fe 0x1f8c0eb81790306 0x1f8402485770afe 0x7413b8275022e)) (q (w 0x87410a82130fce 0x1bca00ec791043e 0x502024c26113ba 0x12400e41178b7a) (w 0x3043bc87910f4e 0x5fc128401d8fce 0x75e2f7839082ff 0x5fe0eb817f0f21))) (q (q (w 0x1e445db8b6f16e1 0x27743f081bb0e6a 0x5fc2bf87e304be 0x1de43c887a70092) (w 0x5fe00e87e70182 0x27742c88b6f04a1 0x10520ebc9310bf2 0x2f5412785890306)) (q (w 0x34c0dd81b9036a 0x278c48785ef01b2 0x97e4e8857913d6 0x75a0a7c14f04a1) (w 0x1e443f28735176e 0x15d421b892683af 0x6ec3f084c3124a 0x221448782830366)))) (q (q (q (w 0xe442f3814e8723 0x15fc3f181d7050a 0x1cd45db852704be 0x1e443aa87dd0f76) (w 0x53e3bc87e50fce 0x5fc0a780490fcd 0x3043c887a7003a 0x1261388ba2803b)) (q (w 0x13844b28ab10885 0x132c2698891082e 0x3dc3ab8b050812 0x3de294826b04de) (w 0x3dc0a7c6a30b91 0x108a07bc01d0182 0x149c4f5417f82b6 0x1e4410f817f16de))) (q (q (w 0x10245d841d78e6a 0x90212fc791043e 0x6ec0da82550306 0x16dc48a890f0b22) (w 0x52410181370b6a 0x108a09bc21f00da 0x4dc368826f82ba 0x5fc3798b6f04ba)) (q (w 0x1f740eb825f046e 0x1f8c2a0855d0eaa 0x1cd45db87910b76 0xc8420f8714826f) (w 0x17f42ca817f0de6 0x1cd45db87911262 0x2e420ebc1370aee 0x22140a0828310b2))))))) (q (q (q (q (q (q (w 0x97e2f685e70b2a 0x243c1f188670481 0x16e403682030516 0x4ec36887150b6a) (w 0x1f740a1815d02aa 0x9740c184230eaa 0x97c2428255046e 0x75c0bf86f316de)) (q (w 0x1cd45db81370aee 0x16ec3f185410aba 0x3dc3f28791043e 0x3043bc87a7003a) (w 0x30643181f2803b 0x13cc27a84d11461 0x4de0dd827c81ef 0x1302082c4c90209))) (q (q (w 0xbf4235417f94ce 0x97e29b84d683af 0xb221c8c07d10c9 0xc444994411891a) (w 0x123651488908843 0x13460dd8a5510cd 0x7da113c9db044d 0xeca269c13f10c6)) (q (w 0x89a278c2b70576 0x10fa052c163014a 0x246a113c0dd1142 0x103c28244f785a2) (w 0x141603686c2881f 0x1b8a1a0c3410e59 0x146e1d08b6f01a2 0x334293c07d027d)))) (q (q (q (w 0x14f60068b5a8a6f 0x22922b0c4c913e9 0xcec30e45bd8306 0x205c26188108bcb) (w 0x1c7c08187f08bcf 0x17b65e2826c8bd7 0x11722fbc85b04d9 0x1ac230ec18316be)) (q (w 0x42c38946778426 0x112c2a2468f8f96 0x9e40f9469f889e 0x1f6c06e87928de7) (w 0x1d5e2ca826c8eab 0x46004800f0021 0x1e2a3bcc24302d5 0x244c40847db822a))) (q (q (w 0x215e48182548fcf 0x2afa42cc21f0d61 0x7441fc48a582f2 0x14b42ab41d187f6) (w 0x1f4425a87d2915b 0x24007864a9187 0x3c315464b801a 0x141a315c00d0012)) (q (w 0x2112476c21f06e2 0x21163b187fb0f82 0x155247ec98b0591 0x6ec50c45558a5a) (w 0x6ec33786809207 0x241e0c18a3e8cdf 0x20422fbc5f70c91 0x242e409880d0b76))))) (q (q (q (q (w 0x244e0b5800f1765 0x1ebc39e88250dad 0x1ccc41286ce922b 0xa7414d8b30922f) (w 0x5d414d84d6924b 0x24ce5a3873e924f 0x177442d81f5027a 0x1c8c4e587f49273)) (q (w 0x272e3da8811103e 0x1d0c4e6c10111dd 0x276e3da881f0e46 0x27863d881bb1019) (w 0x8460b981750421 0x27d63d2807d0e5d 0x1b3a4ffcac30f61 0x26da50cc7d30406))) (q (q (w 0x24ec2224a298202 0x225e44b878a9463 0x1f6440c83610dbd 0x18a6314837894a7) (w 0x295636681010d85 0x1fba533caef0406 0x8345574a7f922a 0x34004875a951f)) (q (w 0x130c4d64ab1801e 0x2afe5768a14935b 0x2b0e3fa81150f69 0x9b25a3c06d0d99) (w 0x2d6e39287d900fa 0x2a7255fcae9157d 0x4543fb4b5f8986 0x2ae41df4b718f6e)))) (q (q (q (w 0x2e2e502871296fb 0x1f2a4edc9db1021 0x13d248bc7a5122e 0xb8c5be446388c6) (w 0x1edc0dd881296fb 0x26cc37488509723 0xb8c55c8853141e 0xb8c1df46e994b6)) (q (w 0x340048b3290a7 0x27d408a87ca8013 0x3609f813b00fa 0x20ca0d4c1a909ad) (w 0x14ee29d8833853a 0x1c3c599c1030f51 0x26f441687169737 0x2e8e25a89d4973b))) (q (q (w 0x1b6a438c87103e5 0x57c5c641c98392 0x14ee0ba853a971b 0x2c721e4c1730791) (w 0x112c23c4b1d8afe 0x12fe22684be88f3 0x254a578c42f15e1 0x58c5ee414d829a)) (q (w 0x10b62168536974b 0x5fa29bca671265 0x58c4bb417f889a 0x299e2188ae892ef) (w 0x2cda574c4311791 0x10a45924b378296 0x20962158824964b 0x14f20e8c42903a1)))))) (q (q (q (q (q (w 0x15bc28741dd83ba 0x14f65a8873a8853 0x2d4636e83cd0d81 0x26f25d7c9950a41) (w 0x80c36b4bb1819a 0x13425d9c1bb13c2 0xfc25dac06d0406 0x1e9a1f8c4351336)) (q (w 0x42c3924bb78126 0x1b4c0a486f49793 0x5243614bcd8e6e 0x1b40a3826c97a7) (w 0x1d1436f87f70e4a 0x26fe4df86e297ab 0x2f6e3a281450e49 0x2f7639f81450e3d))) (q (q (w 0x2f4a5f2c40715ad 0x2d8a5e9c9bf028a 0xfc25f3c8610b2a 0x190e4bc84350c86) (w 0x2812278c4f10f75 0x24f401f4be98216 0x79c556403f886a 0x2ab642d8b62927b)) (q (w 0x1cea5f5c5170e05 0x1eb437c871b1762 0x2f7437e4bed8fbe 0x116c00f82d897df) (w 0xb661b086d6803f 0x1b625f8c1550869 0x2fce39f8aef136e 0x18fc13f88df0a41)))) (q (q (q (w 0x257c4ad45f58bea 0x2fca46fc381080e 0x1ba25f9c14302ba 0x1aa454a8b7d034e) (w 0xe4e14783928d53 0x1cf43828be90e6d 0x51439046e98e5e 0x1ba439f4b7d8dfe)) (q (w 0x2a1e54382c897d3 0x1c843d989cd101d 0x1ac45d8ae6939b 0x1b41364bf5907e) (w 0x2fde3d4870f0d9a 0x17842e580010319 0x2caa000c1630b3e 0x64c0008449089a))) (q (q (w 0xa040fb81d30466 0xf8c0dd88671206 0x16d42dc8885126a 0x21a439e4001822a) (w 0x11361098902831b 0x2b9c0ed8be715c9 0x1c140a586c48b3f 0x1cda2f0cbd3137e)) (q (w 0x2fca434cb7516c2 0x26f438d49bf82aa 0x2fdc3974bd38e76 0x1f4000839097ef) (w 0x2fee1658a0297f3 0x1f2a5fecb450569 0xd325ffc7a5139e 0x29c222bc1f708ae))))) (q (q (q (q (w 0x1744154a718786 0x20ae44582c880bb 0xd44161833f12b9 0x2dc289433f93ca) (w 0xccc48240b7816a 0x1cf421787e09803 0x1cdc21887ca8fc3 0x10c43e74b7796ee)) (q (w 0x10c43e94c038e76 0x10ac39d4c058e7e 0x10ac3a24c078fda 0xb0c4484c098fee) (w 0x1d1421887d89817 0x1814215875a981b 0x1fc4215873e8eb7 0x1b4c5b08bb4981f))) (q (q (w 0x10ac3f7877b0f52 0x2ed642a83508ef7 0x24643d44c1185b6 0x574374842b0ef6) (w 0x2132374ca1b02aa 0x18123bdc3b910aa 0x1cea302c87d085e 0x1cfa3efc7df085e)) (q (w 0x2722426c7e3085e 0x6142a282cb06ce 0x195c47888311406 0x10e42bb86a10d4e) (w 0x10ac39e485588e2 0x10ac369487d8fde 0x215642a8a0a9233 0x1f424e4c4310fa9)))) (q (q (q (w 0x1d02609c73d0862 0x145c42a49c99392 0x158c43f818490ab 0x15dc504487f8aee) (w 0x30561ed8a009413 0x305e3f9842b0e81 0x303c10189191265 0x234c5d589d69233)) (q (w 0x22042d884350d66 0x25664ac82c893af 0x1d6e1dd877b0eb5 0xb6c4ae83430d75) (w 0x23c27946bb867e 0x2eae5d48355011f 0xc9435c83031545 0xbfc1764aa38d66))) (q (q (w 0x1c4c3c387a49833 0x289c0b68a949837 0x1cba55ac2e3156a 0x306a60ec7a50862) (w 0x10bc3684c1b9186 0x307e42682031266 0x1e9e3d3842f0e5d 0x10c639684310f1d)) (q (w 0x2d62234c46f08d1 0x2d66218826102b6 0xe8c130815b0dc5 0x1e421d1c42f0e5a) (w 0x1d023c8c72d085e 0xe8c3a04c21885e 0xe8e00e87a7085e 0x224c56085171841)))))))) (q (q (q (q (q (q (q (w 0x1cb421587929583 0x308e18e895e9843 0xca461182e51569 0x10ac3974c2390a2) (w 0x257c440442b8f52 0x9840ad8b56984b 0x56c5a94b579842 0x307a5a9c79104c2)) (q (w 0x24dc24e4c1f82ba 0x11940bc843704a6 0x127618182fd151a 0x2ad2083c51b020d) (w 0xc7e4288985063e 0xb9442883291569 0x12d443f8c028653 0x30141b385150906))) (q (q (w 0x29b419c85570ab2 0x272421a8b5911b6 0x151a28dc257181a 0x17bc418825308d2) (w 0x282c06286ab0d4e 0x292c16f8c05077e 0x145c60984310aee 0xb8426c4469981a)) (q (w 0x1a9e203895f0812 0x23c43498ab30a8d 0x30143538367030a 0x145c203857710aa) (w 0x304c6018409181a 0x1014164840908d2 0x1d920c2c40712be 0x300c1b3887f0a2a)))) (q (q (q (w 0x301424182e1096a 0x61446d8a6d12da 0x111c60689c9086a 0x10141648c130a36) (w 0x616204840712be 0xffc24184450311 0x236c53683390ab2 0x257c204843516b2)) (q (w 0x61420284070592 0x940c7446984ae 0x11fc235830911ce 0x94c5108546804b) (w 0x1a2447885ef0d26 0x940c484370a02 0xefc1b383ff018a 0x10242bb82df0776))) (q (q (w 0x146e1708a228a03 0x23c4486821f1839 0x12a425985630d42 0x15dc28d836707fe) (w 0x303428b8501086a 0x257c20282c90812 0x307228dc431080e 0xffc4b080c5090a)) (q (w 0x101c21884090312 0x11c42a3869b0bde 0x300c222851b180a 0x257c21885770a02) (w 0x61420284070592 0x1024606851708d2 0xffc0c444699392 0x25b424182e1088a))))) (q (q (q (q (w 0x102423488db14da 0x101420382c912be 0x101c4ac4185830a 0x6160c285b3080a) (w 0x2c419c80f31629 0x257c4b08a39145e 0x101c1648409106e 0x288a170c381080a)) (q (w 0x101c16488371702 0x151a234c185080a 0x17bc3498251138a 0x11c450186610cae) (w 0x1406218857716b2 0x95c2c9818311a9 0x301428088db0672 0x20dc170843708d2))) (q (q (w 0xb2c2188961018a 0x257c41082df1806 0xe0420284070592 0x142416442e1830a) (w 0x101c0c282e112be 0x275c4264185880a 0x158c0bc84b5151a 0x1a542f788a704a6)) (q (w 0x9843f085490d36 0xbf446581071312 0x15dc1e1843307d2 0x225420488930f22) (w 0x61420284070592 0x1c54217870485c3 0x10d219cc1850816 0x2b0417088930746)))) (q (q (q (w 0x10d21d1c1850812 0x72218c18516a6 0xc2c4d788e3085e 0x213424788930922) (w 0x1f8424187df14da 0x10244b682ff1312 0xb241d188dd12ca 0x61444a8405080e)) (q (w 0x1a843c387a6885f 0xce42bb842f0cd6 0xbfc4c487e1096a 0x29b4426889512da) (w 0xb241d188dd12ca 0x6144498405080e 0xfa446543a38812 0x1e4420382610862))) (q (q (w 0x292c551442f830a 0x1272218c2fd1312 0x11a617e83510616 0x110c49f85990a1d) (w 0x213425a84690fbe 0x262428a87e10862 0xfa417e82e1020e 0x102444987910786)) (q (w 0x101420382c9112a 0x61446e842f0746 0xbfc5aa8a2e85c3 0x102452584d90886) (w 0x288a218c405080e 0x10c44c4846985fe 0x101c1648895086a 0xb840c283a3080a)))))) (q (q (q (q (q (w 0x23dc14787a68863 0xc2c1ff8a2f086e 0xb2444a82dd06a2 0xe8c19c8405080e) (w 0x224c218884d096a 0x2c7219cc409030a 0x195c33d8435183e 0xb2c464818311b2)) (q (w 0x61442687df0f22 0x28bc1ff8351093b 0x1f8425a83390886 0x22542048893080a) (w 0x213417088dd0746 0x100a19cc1850862 0x1743028387109e 0x145424e84b3095e))) (q (q (w 0x11c432b86930a8e 0x10dc16587df1406 0x291c4c489f712d2 0x10c44268339064a) (w 0x101c204857705c2 0x237421783a3112a 0x120c29c405d830a 0x14e421a42e1886a)) (q (w 0x101c02e89650673 0x2f041538066885f 0x14b40b58a0903f2 0xc9c28685130a2a) (w 0x10d4205835107fe 0x2594170844309aa 0x123c17f846f0746 0x2a9442684b5085e)))) (q (q (q (w 0x102444987e1112a 0x101420382c900ba 0xbfc29c4067830a 0x259421a80671312) (w 0x61444a82c900ba 0x261202ec407080a 0x1aec033c851067a 0x61602e8b771102)) (q (w 0x303c3548855180d 0x235c43e8447030a 0x30544488c09182e 0xb8602e888116ee) (w 0xcf41a1885112b9 0x17bc242842a8747 0x31425985630d56 0xca44b08b5712ba))) (q (q (w 0xb244af83971336 0x308444085770746 0x235c4488c090a2e 0x622217c05d16ee) (w 0x286a218c891067a 0x30844cd8b5712e2 0xeec06282cb00ba 0xb244af839712c2)) (q (w 0x301c22284710862 0x10bc60788d71846 0x22045bb8c1505c2 0x2a9a170c05d182e) (w 0x22040c288910836 0x174a0c2c05d16ee 0x2a4c4b38851076a 0xb845bb839b12be))))) (q (q (q (q (w 0x10be02e88911102 0x2244604805d0dd1 0x10d402e8185181e 0x2ddc4408aa9085e) (w 0x60c50d418580ba 0x10dc1658213125e 0xe7c31883bb0a22 0x30841d182c906fa)) (q (w 0xca460388d716ae 0x2ddc17081850866 0x622217c05d1102 0x10c63188a2f0d4a) (w 0x13ac398819f0a3d 0x24641e880cb01d2 0x58c0ad815d1196 0x94c127893f0a8e))) (q (q (w 0x195c2f7867b0d26 0x15dc0c1845b0cc2 0x303c2388b571842 0x10c421b8a1b00ba) (w 0x10cc1948c07085e 0x61444082e111ae 0x1744488c0916ee 0x67e1d18b0281d3)) (q (w 0xb2c13086151405 0xf7c61289671196 0x235c61088810786 0x301c21a805d16ee) (w 0x303c21884370882 0x220444880e9033e 0x1745bb818505c2 0x251c172875a81d3)))) (q (q (q (w 0x3a41ed82db144a 0x1745bb888105c2 0x2b6c10f842a81d3 0xb2c22c8659121e) (w 0x155c28a839f14d6 0x305c21c8c2104ae 0x3a41ee8a1708de 0x61602e88911102)) (q (w 0x1ac1a183a703e9 0x1a941cb83550592 0x17bc12980c5077a 0x60c22d86610bba) (w 0x3a41ee8c2116ee 0x61450d805d1102 0x21f46038c170872 0xc7c4488a1708de))) (q (q (w 0x2ddc07483dd05ca 0x25ca0c2c05d1102 0x22440c2819f8e8e 0x3a41ee82e5063e) (w 0x61602e888116ee 0x1ac0fc861d1435 0xd441aa84f30596 0x301c610833d0686)) (q (w 0xc7c44889b908de 0x2ddc07483dd05ca 0x246216dc05d1102 0x30840c181f502ba) (w 0x1aac2ee8a1b00ba 0x1ac25a85150ac6 0xb6c1aa8c0f12e6 0x61431882c9067a))))))) (q (q (q (q (q (q (w 0xb9418f8c070886 0xf7421a8b770aee 0x2244604888101d2 0x12a20c2c05d10fa) (w 0xe7c164833d0686 0xd5404784ac85b7 0x25c2047c33d0686 0xef41dd80c50596)) (q (w 0x95c04782c9072e 0x308450d82db0aae 0x111460382e5086a 0x11bc5bb81850652) (w 0x220407483dd142e 0x2eaa047c05d1122 0x24ba170c33d0686 0x10dc16582570426))) (q (q (w 0x18c41dd85570a22 0xb84164837d073e 0x10d46108a1b0306 0xf741948c0705ca) (w 0x1744408b7701d2 0x20ba047c185011e 0xd0c1aa84af02ba 0x25cc1cf82c9067a)) (q (w 0x61419482e5011e 0x22041ee843516ee 0x2c42047c0e900ba 0x3ce0a880f30b92) (w 0x251c07982e501c5 0x10d40478a01144a 0x220407483dd16ee 0x1d743cd405d80ba)))) (q (q (q (w 0x3a62f78940811f 0x3ce3f78a050f51 0x1a20c2c3cd0de1 0x246048809703c2) (w 0xe20f0ca9b1041 0xe607780f1017a 0x1e6438688ef0f15 0x119c0d0830685c3)) (q (w 0x1bf2183cb6508fa 0x130c2ff431f84c2 0x15fc2bd88188653 0x1f6459287f68747) (w 0x2f243fb43a79026 0x10ae1b086c087a3 0x2932217c2610df5 0x1c72218c4b50afa))) (q (q (w 0xa3c3898717164a 0x16d444288b30502 0x127602e8b61173a 0x1cf438284310e7d) (w 0x10c602e87370e66 0x12b62bd857d102d 0x274c60d857d0fa5 0x1cfa26ac05d095a)) (q (w 0x1bc369450195f2 0x142602e89cf11d6 0x1cdc3998a110e79 0x1742848bfe8a37) (w 0x17408a83f88a13 0x15de41689950a3f 0x6ec2bd828f0561 0x1f643eb87130d1e))))) (q (q (q (q (w 0x10322c9c05d0fa2 0x166602e810b051e 0x1c8c37086af0e19 0xc442cc45d380ba) (w 0x1bd435787928bff 0x1742e985ff0fea 0x1fd42ff87228c0b 0x27ca302c6050af6)) (q (w 0x12b43f88717096a 0x9e43be461580ba 0x191c35084a1164a 0x2e0c430883b1256) (w 0x128602e84b50afa 0x187602e86770e51 0x11041a186310849 0x42c30e46579516))) (q (q (w 0x2ee40a18bf48cb3 0xef44ad80c5093a 0x17f4323852106ce 0xa3c46a88ef0376) (w 0x1ccc389868f0fa2 0x127602e87d90f96 0x1f4477888716c5 0x2742330c05d16c2)) (q (w 0x22cc2cc87230af6 0x2dd41888b250376 0x15ec30e459980ba 0x166438e8811051e) (w 0x23bc382459996ea 0x216c2cb8a7f0722 0x256c1b383f90c92 0x10d4519814302ba)))) (q (q (q (w 0x2c4424e8b750b32 0x198230ec05d11aa 0x1cdc3f787171632 0x2c4424e88d50c3a) (w 0x19ae27d8bd48c3b 0x2c94324885b11aa 0x187440987f707a2 0x1a7224ecb11093a)) (q (w 0x10d4212861d8686 0x127432b895b072e 0x2c9224ecbf11622 0x17640fb4677932a) (w 0x25722ecc05d0306 0x22b4598467b8686 0x12a410682090566 0x1282347c34311f2))) (q (q (w 0x128638f871d0622 0x196226acbf109a9 0x2fc42504659851e 0x127425684d50cb2) (w 0x135649584208943 0x12843f78bf10c29 0x147c38244a1893a 0xd9c4e886591166)) (q (w 0x12b4588865712b6 0x128602e84a1093a 0x128234ac3850451 0x277c37a44a197e2) (w 0x2fc402e8717170e 0x15e442d87930e6e 0x128424e84ad00ba 0x1f4c5c587d08943)))))) (q (q (q (q (q (w 0x1c7c4f085fe8d4f 0x2c443945ff901a 0x196c44489728d53 0x1abe02e8b1116ea) (w 0x10d435581431559 0x1f44c085150ace 0x10c45ba801b0d4e 0x1354322443180ba)) (q (w 0x17fc38e8b25096a 0x2dd421886a7051e 0x128400d849d0cae 0x1432218cbf100ba) (w 0x143a26ac55308c2 0x192421b8597089a 0x4541888b250cde 0x19be589873e889b))) (q (q (w 0x1434287826b0d29 0x2eb458846958aae 0x32c38646a793f2 0xd9c38285770dc2) (w 0x256c147814302b6 0x10c458886af086a 0x10c65f8849d0942 0x6c5f886570bfd)) (q (w 0x1274218857d0fa6 0xd9c5d745ff80ba 0x10d438f865b137e 0x17424e87d31622) (w 0x10c42be85ff17e2 0x19845f444318942 0x10d400d87ef0286 0x12745f887170cae)))) (q (q (q (w 0x17fe02e84310f96 0x1b4c3558b611795 0x50c0ae85670e6e 0x1f2c38b8435051e) (w 0x17fc353851517e2 0x127421887f10afa 0x54c21a44318942 0x192442d866a893b)) (q (w 0x6c32b83d1074e 0x12862188bf100ba 0x216c3a289b70dbd 0x10d4324814302ba) (w 0xf444ad83670a42 0x1fdc3ec8b110e4a 0xe8c40f45ff80ba 0x10c45f885fe8cc3))) (q (q (w 0x166400d44318942 0x11bc4dc44a180ba 0x1fbc0dd86150c0a 0xf0c32b85930942) (w 0x10c400d83df07ba 0x257438f44a180ba 0x1c8c38d85d308e2 0x257425645938cb2)) (q (w 0x25743f845938b26 0x15ec3c9826111f6 0x164c3fa86f50fda 0x2c5c4af84a10686) (w 0xf0c1ee83df07b6 0x1cf2250c05d0862 0x83c5ea459394be 0xa14109886b056a))))) (q (q (q (q (w 0x128c1408283086e 0x204c1e8801b1722 0xe8c4e8459980ba 0x216c2cb892b0b32) (w 0xc4432486451166 0x1fdc3ec8813074e 0x166602e83d1103e 0x206447d82610f41)) (q (w 0x195c33d880b0746 0x257c40f87030b32 0xf7c1ed8433162e 0x128421883c307ba) (w 0x148438e43a380ba 0x2744459805d1422 0xb7c012443180ba 0xef40628b9c8943))) (q (q (w 0x10c459283670e7a 0x16544e888b316ea 0x26da218c05d10c2 0x165439b86d316c2) (w 0x10c602e88610862 0x144a2ccc05d1075 0x174e1de8a370162 0x164e02e851f0b25)) (q (w 0x17fe02e889b0275 0x1f4c406844d0e7d 0x128444846058fe2 0x6ec14146158746) (w 0x192442d859714fe 0x19ae02e8b7507f2 0x2d8c353c8870505 0x1fbc39b81bb16c2)))) (q (q (q (w 0x50c0ae8ae70cd6 0x14341098367086a 0x6c30a84430a1e 0x384114461580ba) (w 0xe8a070c3bd0a22 0x6ec4dd466b9122 0x1f5c2bf87d28d57 0x20442bf880c8d5f)) (q (w 0x1fd42bf87f08d77 0x1ca605880e28dd3 0xef4018851101c2 0x1745ba86b481c3) (w 0x2d8403e81168e8f 0x1743a387cb0e6e 0x1fd42268742822f 0x45c2bf86af0d76))) (q (q (w 0x110c16f83bf018a 0xd9c1c282290a1e 0x249c00d860501c2 0x2a1c22140e180ba) (w 0x1854070866a822f 0x3861d1841f0746 0xc4435584570e75 0x245448b813d0376)) (q (w 0x19142ee885b0c3e 0x2b9c5ba83f90c92 0x32c269438580ba 0x1e4c37a81bb0306) (w 0xe143f787ed0e6e 0x110c57385d306ce 0x12840a1815d02b6 0x17400d866b086a))))))))) (q (q (q (q (q (q (q (q (w 0x45e08b85d2870b 0x27b421881470da5 0x21842ca8b870dea 0x1f2c38b87370f26) (w 0x1cfa218c05d0e8e 0x1b72226c7430afe 0x10d40ae8bf30afe 0x216c2268b19136e)) (q (w 0x1ba42c98b750c92 0x45c1b384310d5e 0x14bc1c2866b0586 0xe8c20f83a301c2) (w 0x21b41568aae81c3 0x5742cf43859122 0x10c602e84350286 0x2a241df802f14a1))) (q (q (w 0x2012017c44105be 0x1e6a22bc8090afe 0x117c22c818309ce 0x10dc0a085b7129e) (w 0xeec2e980c50596 0x2192250c05d077a 0x147c324885b1632 0x2dd422b84a106ce)) (q (w 0x2b9c21886e9089a 0x6c448802f09f6 0x1741d180e1070a 0x298a017c3a3083e) (w 0x2dd413f40e18afe 0xb241cb83ba8863 0x110c1a1848308c2 0x2cc44928833160a)))) (q (q (q (w 0x154c4c6869504d6 0xe8c01785290b92 0x11861ed8890805f 0x17d2017c3a3005e) (w 0x2d6a1d1c05d0216 0x1c944098745178a 0x284438e44a18fb2 0x257c4a444e78e26)) (q (w 0xf7c21a451f8cf6 0x164e1cb87488aa7 0x274445989430e5d 0x1c3c3d787a50f52) (w 0x1ed42bd805d005e 0x139a2cfc02f0f6e 0x146c4e888b3133a 0x17dc4ce44e780ba))) (q (q (w 0x174e25686608a37 0x17d638981450de1 0xd9c37683df12b5 0x22cc42d83f90642) (w 0x1cbc08189d10af2 0x1742e9870f0f16 0x167c32b802f0a3e 0x147e01787a91622)) (q (w 0x1c3c3978b8f17ed 0x2674399459f8f52 0x267439e45f78e26 0xfdc2fb83110e3a) (w 0x9b4399460580ba 0x167c16746158e26 0x50c32d836702ba 0x2c4401784351466))))) (q (q (q (q (w 0x1ec22cfc51f07ba 0xd8c23c466195c6 0x126c2b184eb0476 0x22cc453867f02f6) (w 0x16d42dc88e5036e 0x185408180cb10e2 0x1ccc3c78a190d9e 0x1f4446187d30de2)) (q (w 0x17457387530e26 0x1cfc2f5810886c7 0x76a084c05d101a 0x9b452c44799286) (w 0x42423c864910b6 0x42416c814315ce 0x9b65868ae70286 0x9b43e9857d06c5))) (q (q (w 0x50c2a084a10286 0x5741678b0f08a2 0x15f42b1426d82b6 0x422167c8c30fa6) (w 0x1b6439f82d980de 0xb3c273857d0e3e 0x294c302863f0d42 0x12d42be89d4859f)) (q (w 0xb3c3fb87ef0fe2 0x25cc32d851506ce 0x10d40a1815d04da 0x147c1ee8b110b3e) (w 0x1a94347426d80ba 0x164c21a84250cb6 0xf74588826d0cae 0x60c36542cf8a3e)))) (q (q (q (w 0x217c4b943638daa 0x1a942128343059e 0x9b432b865b0b26 0x9b6588851f07ba) (w 0xb3e02e86770279 0x55423ccb170869 0x1e6a136c26d0943 0x2fda273c8050306)) (q (w 0x17400d84350286 0xfdc324885b09f6 0x45c3d783670622 0x107c20b841b0f52) (w 0x1b3208bc05d08c2 0xe1457944eb80de 0x9b401787a50d9a 0x9b4230811709f6))) (q (q (w 0x2232017c02f0f4a 0x118421a411780ba 0x147e02e86b484db 0x2c9a2cfcb230e79) (w 0x164e017895b0b26 0x1816542891d0d79 0x4fa09dc05d0275 0x1741d6413f80ba)) (q (w 0x4f602e813c875b 0xfea0a0c05d0281 0x1741fc43fb80ba 0xfde02e83f687f3) (w 0xeca1d8c05d0761 0x1741d743b380ba 0xff602e83fc875f 0x23aa1a6c05d0699)))))) (q (q (q (q (q (w 0x174472461580ba 0x195e02e89a88c7f 0x26f232dc05d1331 0x1744f5466b80ba) (w 0x19fe02e89ee8cef 0x15e2347c05d132d 0x1744e8457980ba 0x1aae02e88608d2b)) (q (w 0x6fa35ac05d13d1 0x1744f141bf80ba 0x1d1e02e8a148d7b 0x27c2303c05d0c0d) (w 0x17400d474980ba 0x1d6e02e8ade8037 0x148203ac05d00e9 0x17454b452180ba))) (q (q (w 0x1e4602e884a8ebb 0x2752190c05d0641 0x1745b147a780ba 0x1f8602e8b7e8fbf) (w 0x1ac2417c05d1691 0x17420646b180ba 0x20c602e8b86881b 0xb9a419c05d1705)) (q (w 0x17424d42e780ba 0x30e02e80c28937 0x2ee241dc05d17bd 0x174563484b80ba) (w 0x16f602e85bc909b 0x24e2158c05d0561 0x1742ad484f80ba 0x215602e88588ab7)))) (q (q (q (w 0x23ea42cc05d10e1 0x1745d1485f80ba 0x134e02e84d290c3 0x2e72435c05d17cd) (w 0x1745f6487180ba 0x21fe02e8bb090fb 0x2afa356c05d0d59 0x174006488180ba)) (q (w 0x13c602e84f0801b 0x273a444c05d113d 0x174293488d80ba 0x17602e8bd28a4f) (w 0x18fa3abc7570d55 0x26541fd48938306 0x1d9244ac9930616 0x187421a82c9073e))) (q (q (w 0x14944b2439f886a 0x29b21cfc39f07ba 0xfac56e84890d16 0x334444439f873e) (w 0x111c1598be08a4b 0x201c23e846509ea 0x1bc46881390596 0xe7c3ea815d0db6)) (q (w 0x1d040ad86ff019a 0xb4453088068273 0x12fc2b5461d8786 0x49c11a81cf0a46) (w 0x18b41bd8943024a 0xecc1ad80a90582 0x4e41e583c70c3a 0xe4c14781010cca))))) (q (q (q (q (w 0x1f0c3fe854109ba 0x229c45988850b5a 0x4fc2db86350b6a 0x1bc0ad86ff019a) (w 0xe7c3ea815d0db6 0x1ecc2dd881d0e82 0x4e64aa85928153 0x1f941ee8a6d14c2)) (q (w 0x73c0a180a8839f 0x1d02054c39f0b76 0x201c0e482d111a2 0x1bfc1078a2b0f0a) (w 0x25941f781350686 0x73c3ea84350786 0x726054839f0b76 0x52c36d820f0361))) (q (q (w 0x10d44b283ef0dfe 0x1c82054c0a90392 0x26a054c0a9175a 0x18e41d8409b8916) (w 0x1cb20e7c65f0393 0x10b2083cb6f020e 0x1be436a873b0292 0x12bc185834d05a2)) (q (w 0x7cc0fa81b316ba 0x18dc2ee885b0c3e 0x8d657383af0c76 0x1e2a1adc899075d) (w 0xd5c573439f8fc2 0x60c42b43cb80d6 0x3de10480f6885b 0x122e270852d1225)))) (q (q (q (w 0xeca25fc4c70cb9 0xa3c3d644c7913a 0x122419c45238e36 0xab447c82c88673) (w 0x18765988631086a 0x1d843188a410885 0xce45dd861d0412 0x23e416480a90136)) (q (w 0xce404d861d0412 0x1c3a04dc0a91776 0x1ea43d287af0bda 0x16540c1805c8673) (w 0x7cc10985db10ae 0x12bc1b381b30a22 0xe7c2218ae7046a 0x178424586b30a9a))) (q (q (w 0x8341868a2b09de 0x4d41a181f9041e 0x41c20c80f70592 0x2a400d8a93003a) (w 0xfac1ee83e70786 0xfac469809b07de 0x29b44aa405d8136 0x17427c85bb1532)) (q (w 0xb440e784f68137 0x1eb426888028153 0xfe20e7c52311d2 0xf9e2da82359166) (w 0x1f243e583710bed 0x165c498872c8917 0x2dd414785210c92 0x1c143a2872f06e2))))))) (q (q (q (q (q (q (w 0x1e4a268c5bb0e6e 0xa3c2da88851262 0x1c5c3fb86f510fe 0x1742688b610b76) (w 0x26c0a1815502b6 0x4ec4168b788a47 0x283452484648a9b 0x24841d983c30596)) (q (w 0x16d42db890f0c6a 0xe8423e81070a9a 0x5540ad809b09a2 0x119602e83710286) (w 0x122c168899d0e35 0xfda245c3710742 0xb2c24583510616 0x16dc45986350766))) (q (q (w 0xdc4232854d0b6a 0x55402e809b09a2 0x148c3d443f78286 0x41c1fb44658136) (w 0xfde0ad83a108ca 0x1a944fd4465803a 0xe2c003800b0b26 0x15642ab847d0732)) (q (w 0xf742dd8a6d02ba 0xe5c47c84248733 0xf741de83990566 0x26c2dd815508ca) (w 0xe2a159c05d09f2 0x13e404d80b3072e 0x14e21ccc2b300ba 0xeec53682ed08fa)))) (q (q (q (w 0x17427c85bb0062 0x72176c3f7003a 0xfdc176846587ba 0xb6c3b242ed8732) (w 0x20c1aa833d0662 0x56c01880e30016 0x2c441cc82b302ba 0x2984222809b02aa)) (q (w 0x17427c85bb05da 0xfdc23283f7003a 0xace5ca86d08063 0x1cfc3f183710a35) (w 0xb6e2be87f10e3e 0x1fc2176c06f027d 0x1cfc36c87d305b2 0x4f216cc57d0e3e))) (q (q (w 0x30409f43998202 0x27021fbc06d0183 0x78c4d843838706 0x165435541e39456) (w 0x15e2245c14108cb 0x217c403846b01d2 0x9841f882fd0606 0x15a440a857f0f3a)) (q (w 0x1f944b280cd1036 0x1d0427d83c312be 0x3a637f8143083a 0x1d02268cba504a5) (w 0x1bfc07486db0292 0x3a45be874081d3 0x146e5d281f481d3 0x83c36d81470e81))))) (q (q (q (q (w 0x10d420c8721026a 0x148e074814310f2 0x1d22b4c3ed09f5 0x1fcc15884b31426) (w 0x2554080828f0f0e 0x5342b48721139a 0x254c39045938f66 0x1a842c986db028e)) (q (w 0x15f42bc85990b2e 0x1d040748143103a 0x148e29188150f0a 0x1c842b481470db5) (w 0x1d04291841f1122 0x6ec35e40e981d2 0x7a627d81e88a47 0x208a2f6c2fd1311))) (q (q (w 0x145c4b745f78406 0x18b61b8851e8c3b 0x89a31bc4c70281 0x20aa113c21f0202) (w 0xb0c16385cd0902 0x10462088874858f 0x120623e89511419 0x1a122e6cad513c9)) (q (w 0xd6a32ec183043e 0x8d4319435b843e 0x95211ac3711242 0x10242464633843e) (w 0x197e10f855a891b 0xfe2332c06d0279 0xdc41d9468586e2 0x21c42a687a88d17)))) (q (q (q (w 0xf3406683ae8d4b 0x1d862be87d88da3 0x1a523b2c6390765 0x59425147859086) (w 0xdc450847c982c2 0x1f9603e81408fc3 0xff40a0834b0765 0x40e08183208697)) (q (w 0x1ad22aac26b0aa9 0xc6c4ec48239256 0x97a18dc35506ae 0x2ef4448425f82ea) (w 0x5460a889529057 0x1c32416c8b70e85 0x55439686cb1452 0xc52421c14302ba))) (q (q (w 0x16a40774315866a 0xde4051809d0276 0x15fc4918796813b 0x72435540a38f3e) (w 0x1e9a0e4c2d101df 0xbf454943798a2e 0x21c61aa83570b53 0x10d243fc07d0f05)) (q (w 0x16a61aa83570b52 0x21fe035887f0fa6 0x57436c806d0f05 0x174a43fc73f10fe) (w 0x174a444c41f146a 0x2266204895507d6 0x226e1ee84610ba5 0x2fbc4b382cb11a1)))))) (q (q (q (q (q (w 0xf0c1f789650dfa 0x1bf444a8350913b 0x174c44889dd05fa 0x1fc42f587e3113a) (w 0x222444c889b0e3e 0x17ac1fd4895886a 0x22cc2f5c4090fe2 0x4fc1a4889d8b6a)) (q (w 0x22543e98bdd11a2 0xf3406685d310fe 0x174a444c889102e 0x222644486fd111e) (w 0x20541688a8b1009 0xd0c16d810911a2 0x25943f886fd17de 0x10d444c83c307de))) (q (q (w 0x1f4c38f84231032 0x22241d0887f112a 0x10d216dc889146a 0xb6c39f48899136) (w 0x211216dc8890fc6 0x161c17b83cf066a 0xa2c044897701e2 0x2b6442580c10b56)) (q (w 0x5ec5d285b70b72 0x6043358215043a 0x98406588b90bfe 0x1e6c3c187b115de) (w 0x1cfc3fd87630f82 0x50c43f88170e3e 0x1bf40ae86d902aa 0x48a044c2db02b6)))) (q (q (q (w 0x227409e40f1817e 0x50c0aa871f01fe 0x161e16d873f10fe 0xe401b81990115) (w 0xa4414980bf108a 0x1d8c3e081270246 0xa3c3d840378ff6 0x50c045c1270073)) (q (w 0x1cfc07f81550e3e 0x1b640aa871f00be 0x161c40c488982ba 0x4f42da85ad1112) (w 0x1cfc0a1887f01fe 0x161e16d81550e3e 0x222617b82f311a1 0x22cc0aa85eb1031))) (q (q (w 0x21fc0a1813d0b6a 0x3b22f5c2db0e7e 0x49244ac0cd078e 0x1c7c01cc0bf0072) (w 0x16b40ad86fd02aa 0x21fc0a1813d0b6a 0xb5440248998e7e 0x156405d84830b16)) (q (w 0x21c12b895501da 0xfec01b89050fe2 0xf4c1ee83bf018a 0x57436c87630fc6) (w 0x56c37e81550e3e 0x22cc2d685870a82 0x168c2db85ab0b6a 0x18f4309813d0b72))))) (q (q (q (q (w 0xd9435f82cb0582 0x17ac44c85bf0c4a 0x50c3fd87c10112 0xb5643f82db0e7e) (w 0x15643f8848312a9 0xf0c1d28257133a 0x3ae06680ed01d6 0x2ec07580870245)) (q (w 0xb54169875b0b06 0x18941b283470d7e 0x1d8c3e085bf1156 0x1c7c0ae86d90ff6) (w 0x161c0ad86fd02aa 0x16ac2da88b30b5a 0x4f42dc861f0b6e 0x226439f887f0286))) (q (q (w 0x3ae16d80890bd6 0xbc44aa83fb0fe1 0xb5609e85b51166 0xb54075833b0115) (w 0x4f42da85ad0bd6 0x1c7c39f814310fe 0x2252045c2db02aa 0x160c3068035017e)) (q (w 0x1672075c6230c4e 0x22a16ac2910526 0x22e16d815515de 0xcee16d815515dd) (w 0x60c3e9834908b9 0x1e6c3c18491100a 0x14e4237848f0906 0x16dc4a7808b0616)))) (q (q (q (w 0x21fc0a1833b027a 0x2241f582db0e7e 0x125c4aa82d8874b 0x198c3298197087a) (w 0xb042df86110b86 0x1fec3e08525078e 0xf7409c42d98e7e 0x13e416c87e3077f)) (q (w 0x65a16cc8050a82 0x16fc18c86630872 0x149431b83c706e2 0x20541df87e3019a) (w 0xd1c1af834905b2 0x1b640aa87fb0f82 0x15040ad86fd02ba 0x253c04583350112))) (q (q (w 0x50c19d813d0b6e 0xe9416d873f10fe 0xdcc4ce4197900a 0x3ae444836501d6) (w 0x3c41c7808701d9 0x18a416a4087817e 0x12640ca80bb0ad6 0x117422c890501da)) (q (w 0x2b4c17c82f705f6 0xef416580c5010e 0x67c1b384f90776 0x224428a83f91032) (w 0x3ac3f183dd13f2 0x20140cb8315062e 0x1b643fd87630f82 0x1bf40aa871f02ba)))))))) (q (q (q (q (q (q (w 0x22c19a808902b6 0x16d445388b30b5a 0x4f42db894f0b56 0x1cfc43f81430676) (w 0x1f8a043c3a505b6 0xd7c44487d310a2 0x214407587e281e3 0x1d8c3e087d3062a)) (q (w 0x1c7c0ae86d90ff6 0xc2c0ad86fd02aa 0x16d4459808b066a 0xcec09e85b70b56) (w 0xb6c39f887f0286 0x110445240eb810e 0x4c01a8021102a 0xfcc4da83710212))) (q (q (w 0xd1c38f87fb0ec6 0x42639f87e3019a 0x18dc08489550fe1 0x4f42db87e3019a) (w 0x2f442241098e7e 0x24140768061032a 0xb0431e83d3006e 0xdb406480350042)) (q (w 0x20641fc881503a2 0x255444887f1005e 0xd1c1a481090742 0xe9404380f101d6) (w 0x1b643fd87630f82 0x1bf40aa871f02ba 0xc2c044854102b6 0x22cc2d6808b066a)))) (q (q (q (w 0x168c2db85ab0b6a 0x50c19d813d0b72 0xde16d873f10fe 0x3c401cc0390c19) (w 0x57436c87fb0f82 0x56c37e81550e3e 0x16b404583350616 0x50c19d813d0b6a)) (q (w 0x186416d873f10fe 0x2242a0860f0b02 0x1f041af803880c3 0x16d42d6871f0ff6) (w 0xb5201cc87f027a 0x126404e856b032a 0x13e43f8843d07f2 0x27e40cf89550a2a))) (q (q (w 0x117422c87e307ba 0xbe417b82f31112 0xe41b282f1057e 0x188c2ae8061100a) (w 0x185c2e385cf0b02 0x1fec3b186190c1e 0x55438f815d0db2 0x2242a0815b0dfa)) (q (w 0x229c459808b066a 0x4f42db894f0b6a 0x1cfc43f81430676 0x19043e9403985b6) (w 0x57401c80370082 0x106045830b05b6 0xa4c42c81ff1089 0x20643c180bd017e))))) (q (q (q (q (w 0x1fc42048b3f0246 0x1bf4020835f0626 0x16d42d6833502b6 0x21fc0a1833b027a) (w 0x17c045804b0e7e 0x55438f8039006e 0xde16d815d0db2 0x23401180f50079)) (q (w 0xc2423583570346 0x120c16e84350ab2 0xcdc0bf402387d6 0xf641184a28073) (w 0x2a4a020cbe90e89 0x1a04387404b87da 0x10d2030c7050e2e 0x19e4186404b8096))) (q (q (w 0x12bc00d820f0082 0x15e42ee81f30366 0xb2c00d801d03f2 0xd0c1aa806b06a2) (w 0xf7c1f783e90ba6 0x53410784350786 0x106447804b17ca 0x12e3f881150f61)) (q (w 0x21e0f385731355 0x1af2045c6970af1 0x2e3c081408d843e 0x2f64438392813b) (w 0x1aaa05fc21f1062 0x221c0a040c98afa 0x3b61c9810101d7 0x4f2078c46510c9)))) (q (q (q (w 0x33c39040f588ca 0x5e43f981011512 0x201c0fb8391027a 0x15e42ec85dd10b6) (w 0x6ec3a0807d01d2 0x206a067c497088e 0x15f42bd881500ba 0x40416787f28207)) (q (w 0x207420f87210812 0x1e7407480cf0206 0x33e00d874100fa 0x15fc40d83eb03d1) (w 0xd1c448848d102a 0x40409e85950d56 0x1f4074841f0e42 0x33c407801b0e82))) (q (q (w 0x4042058720819f 0x216c1c8813d0fe6 0x33c40e81030af2 0x6c3a080e900fa) (w 0x45420587f2819f 0x53437f41098e82 0x4ec03680cb0db6 0x1d040748109027a)) (q (w 0x1b42c986da8213 0x404418813d0dfe 0x1e743d9874101d2 0x216c2cc86a10036) (w 0x1c82091c5790b2e 0x15e442d81230212 0x4263d9801b0f3a 0x1c8406581010e8d)))))) (q (q (q (q (q (w 0x20744ee841f0dfe 0x1e743a080e90212 0x2f4440741098f66 0x21640fc8aaf09e6) (w 0x25dc2e2807302ee 0x2e94140828b0b3a 0x8540c1817b0302 0x206c130825104a6)) (q (w 0x1d9c3fe87c30b76 0x404065801b01d2 0x16442da8935110a 0x277437f88310b6e) (w 0x107c390879d0e82 0x201c01188908247 0x1b4101863f0306 0x3a4211815d0db6))) (q (q (w 0x277437f80cb0036 0x15fc40d879d0e82 0x40c40e8123102a 0x1ecc06787d50212) (w 0x2640278068819f 0x32c446404f812e 0x3a6036885880d3 0x18fa081c07d0699)) (q (w 0x131c239410980da 0xb44345412381ba 0x102420d8330832f 0x149c4608102833f) (w 0x1cec1fb86d483a3 0x1c941cc874483cf 0x33409f41e98f6e 0x454000813c857f)))) (q (q (q (w 0xb0606883b08003 0x1cfa0b4c0b502d1 0x50c38f87b10cd6 0xb6629481a8859f) (w 0xafa05ec0bd0cd5 0x1b0c370871500da 0x15fc32642bf8e0a 0x1d843e942db8c56)) (q (w 0xbe620486e885e3 0xbee326857b0edd 0xaca184c399057d 0x2dea159c06d16a2) (w 0x3a2184c13f0612 0x102435b40e98202 0x15ec3eb4315886a 0xc662bd861c862f))) (q (q (w 0x19ea020c1590081 0x15f443043318586 0xafe2f082be866b 0xde219dc57f10bd) (w 0xd0c58243498af6 0xd9614684b886bf 0x1ed2044c0e10111 0x2bbc2bf87230202)) (q (w 0x1b742bf86d881c3 0x1fd42bd87f686f3 0x1b7c2bd86dc8723 0x1ed42bd87b68727) (w 0xf442bd8722874b 0x1c7a1dfc3910216 0x2cca1e3c7230afe 0x15fc3da43d196c2))))) (q (q (q (w 0x3ac21843d38f62 0x1c7a075c44d16ea 0x13821f6c7250afa 0x14ac26a4431805e) (w 0xce619c872e88bb 0xfe61fc89950279 0x119637a80cb0f25 0xe9e3a28b71074d)) (q (w 0x1e92247c2610d1d 0x124639987cb022a 0x12665b089a30fbd 0x4f225cc2610fe9) (w 0x134a263c7df1736 0x8c405244d58196 0x1cec54f8742814b 0xe761ce853e8463))) (w 0x1e3c3d280690de1 0x1f4a292c7330f96 0x2cba294c73f00fa 0x53f846e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,14499438098204019736582),(4,98967590600871),(6,86446239810629487265308694),(7,98967590600851),(8,810742502202146832),(13,46),(14,1753174),(15,487301631484064890391735115939970007236679),(16,127242025229758921382625287),(17,136904701501641),(18,1085494518286459078),(19,109412682498185),(21,127008760782983),(22,129208119345182),(23,133605294268622),(24,16712081569),(25,127558852821160),(27,16107184240),(28,307042983687451524422865059874),(29,954875282531164297),(30,576519582752784426),(31,6494010606654292369548),(32,113811332997265),(36,16712106137),(37,1080983764852793371),(38,126033247002113479417102347),(39,61661710828967140980301960),(40,8892398125847945208020),(42,129206509478086),(44,1094495120404078731),(45,932330345151381558),(46,16712081522),(48,1558365328307208220),(51,1053969321029198031),(52,38688983800832165461352473),(58,576510785049026589),(64,127007485730951),(67,15906717885),(68,1117024658647949391),(69,576490992228941846),(70,4722884429266077171738),(71,131955220938806),(72,61661120461090940959932552),(73,1116976276444995642),(77,16712081627),(78,3357676746823233151001),(79,16174678176),(81,113648177664725744968204342),(82,282270278373169389826809610246),(84,255045270022387708618862878742),(85,130869245464505973024653331),(91,133605830647955),(94,37781108803955435071840278),(95,37783174879836731571675161),(96,14508844018487257410486286),(97,4722848401019082522671),(100,28723617905),(103,1982578),(109,16443343048),(112,9150666010241070784539),(116,146091433479693359695507202065),(117,41210936033913551933218653600139624462),(118,37781108803954885181751310),(119,576509136654090262),(120,4722776342873476685838),(121,579421829454921940609269997594),(122,576478346570055694),(123,136905372631213),(124,73451135939714570308608226),(129,12322780866295170981919),(130,76473598089726430331855014),(131,14362542103),(132,14508844000472858901004305),(139,3440768),(140,972895731106570441),(141,8966104026352293486731),(142,1310809),(145,26297162157928485549760526),(153,16174678161),(154,16175014064),(155,11585037196439035723823),(156,1035946675981107400),(157,1288047087694594070),(158,1288047087694594062),(159,1288047087694561294),(160,1288046537603203086),(166,10537345169),(167,139104933011640),(168,1286297),(179,91819019944070),(180,806238351946498182),(181,98968060395688),(182,124804368777350),(183,14905419600110310195234),(187,194621209362531),(190,2089335797133173826439968242941962),(191,307042983687456028022492430370),(194,7600743172038122463310),(196,1135039063265132746),(197,10847144907794660253702),(198,1360215733547810830),(199,11275657350),(203,103367400792108542871592982),(207,139103926050954),(210,1117010365533331510),(212,9335151511563211866289),(216,8892253978219376738449),(223,38690090862199362336251929),(224,16175169681),(225,10994736881380184383498),(226,132503836164269),(227,11544125578),(228,4722830402015615115286),(231,579425457376132966859451785230),(232,23879015370789649801011222),(235,1044962121707233446),(236,61816607172050968150277726847409487922),(237,131955220938782),(238,130304208887976),(240,73450766923757856256327884),(241,136905372786861),(243,569495943164133042764090966038),(244,10552672603038189617166),(264,131953543487632),(274,11289920813158069854226),(275,284752505349182113926925770781),(276,12081062034),(277,16241819827),(278,16241811602),(280,931005871429500872170928537630),(282,4243161012903637893142),(288,4125806661722910743014263376384913609589063714),(291,16645005501),(303,9335174029561348718773),(306,247605237042488134778759692312),(308,101716369547318),(310,16980304032),(311,16980582545),(344,576493741612023834),(345,614082942625356764696279244815),(351,86446092011554648097153052),(352,12617969311017995788313),(355,9335169526511544410281),(358,16617114724944771795730637837180223498),(359,10552618562593588379670),(362,117270416639030957860732957),(364,76473745663680669208248497),(365,9150666023438097121409),(368,94909310618605151255388186),(370,118761685901447),(371,563012083009732650),(373,9298244509316563935374),(374,10551893412126692392977),(375,1035947225669755014),(376,1135039061318180942),(380,1139547061273763930),(381,9298276004824792498305),(384,1139547611231772903),(387,136905372786914),(388,5801299032134907307719703222542350),(390,1450038),(394,139104395845792),(395,1117005965943611470),(396,113643639274792352479641625),(397,1040451924674601102),(399,8855121769051915231287),(400,10551785325185745502233),(401,1121530463943221474),(404,76473450479738995181469900),(407,8634062630277010899082),(408,136355616964813),(410,68727262290027),(412,70730204155699233122680846),(413,544997684231733304),(415,74962293200719308108980422),(416,113253321924623),(420,68727597850732),(421,57496048109911269118111202800784588822),(422,1504245711217672206),(429,284752808613771781502900035606),(430,1914087023150121030),(431,1139547611231527100),(433,1035907082286850064),(434,114852675792886373519155245),(444,1117024658647949328),(445,12470512453668838203410),(449,8523382168583599734931),(450,16980517099),(456,1135043460169998426),(457,1135043455203942416),(458,79170139185167),(460,10551803340134145040398),(462,1135043461982658740),(463,69518843086589820649463840),(465,124830593980743173806710813),(466,138555109154874),(467,12766281934770598953084),(468,11142315338119445266446),(470,1540279456911474758),(471,1540279456911474710),(472,1540279456911376406),(473,1540278906820018198),(479,76171477202652687275352091),(482,122408203798455938494070850),(483,1117024659453255708),(484,1135044011537260713),(485,108861315211279),(488,981870482754347035),(489,136355549028410),(491,136903762043084),(492,119311441690777),(496,9187568539678377894089),(497,3481903),(499,157786026164250),(500,14564294809),(502,1135039057962737692),(504,1117010368755138712),(507,14508844018487257410486289),(508,3357676734178849406990),(509,190221619118106),(510,1558295504352788506),(518,3357640720776872411162),(519,111834825621627465345155122),(520,9335137998014074421417),(521,1121523315976634569),(522,549957784193497929607120731413282958934050),(524,1638557),(528,109411771653779054783848495),(529,16980582560),(531,12618090910408166268998),(532,9335147006313780191410),(533,684626315781464088),(534,31131869222130632009891854),(535,8633760840166997958711),(536,9003105606939157627086),(541,194620672491619),(542,194621209395299),(543,10551929453568162258970),(545,15705358563),(546,16242229475),(547,16242262243),(550,136355549028382),(555,1117024664419311718),(558,75264598429080764441837767),(560,16980320471),(561,1085494517145403559),(562,981868287690530839),(564,132504641659041),(569,10551929453568162258958),(570,2535600816102142132265419658395682),(572,14429716637),(573,891425031574052344718489354278),(576,1121530463809003751),(578,11437499272096421175318),(581,576477796478664718),(582,1139543762806857934),(583,4722911482202137485337),(584,119860592492571),(588,539789007449265794708884676622),(589,7708172342585058639871938595741722),(590,14496800913),(592,1761437),(598,136355549028477),(603,122406174417886809864421391),(604,9150566894760553275417),(607,132506923385005),(608,13429788193594314162220),(611,10552519480644684996622),(616,51509613241051774149857492653679403030),(617,14206428078128464511811598),(618,136187610749469958703415500814),(619,9335151511563211866284),(620,1135039612953886924),(621,117570471175457090184601610),(624,9003105606939157643476),(627,1080990361922691111),(629,648561780943216655),(632,188030850195478),(635,108202661326189092844003375),(637,1769617),(640,131951059656734),(642,5756032695184325312527),(644,539804122121374739676910575638),(653,50180385245266858240042181398203031566),(654,139104933011672),(655,70374851756058),(656,1558295504352665629),(657,4722848400468722704410),(658,8043708241232077111328),(659,10551893420373096783894),(660,1080977167783157775),(665,132503232192566),(666,139104932765880),(667,8855139796090580492315),(668,136904768684193),(669,1139547061408850093),(670,1035941169831927838),(671,1000293334364073784938147889181),(673,132506722140360),(678,10552240221733660123158),(681,14429716633),(682,136905507012789),(685,16926990841650492131713038),(688,1139539912234213546),(692,13490135185),(696,1080983767000760399),(699,3357676749022323531798),(700,3539072),(705,14351864145614343323654),(706,120410415939723),(708,14942159955973048975366),(709,15089733908562725388294),(710,15089887040847405711394),(711,16174129257),(712,3449143),(714,3514655),(715,3547451),(716,3383424),(717,127242468005662085500534803),(718,14315123789751604543522),(719,1053962164874338334),(722,14647165183078376472610),(723,14794739135668052885538),(724,13892845710),(725,3449113),(726,3416349),(727,3514653),(728,1035948325181448397),(729,14698619095),(733,16980582641),(734,4722830383871055749134),(736,1783496379261190256),(738,3187043),(739,3252579),(740,1139547611231617208),(742,9335106470618062250188),(745,138555110064257),(748,4722830383870988599310),(750,3547439),(752,85772108693537),(754,262466865149147846887761592326),(755,9335169524304802873450),(756,14698619033),(758,1058466323519627465),(759,3547447),(760,113260503113758),(762,7600761203478323535903),(763,11142342353119804121105),(767,16926990787607296603275286),(770,37783396492986988307562525),(771,7708172398800220013494626989596701),(772,16980451545),(773,3252597),(774,14647165200672710262850),(776,14942313105852063088706),(777,15052993570294320398402),(778,576478346570022926),(781,1035926881885814886),(783,3481935),(784,3514703),(790,576523980329639962),(791,12507189738243388162054),(792,16309305557),(793,11437499272096353927190),(794,3449175),(796,3514711),(799,14508844000472858901004302),(801,74962034874235885305725080),(803,3514715),(805,810742502202245148),(807,1053941280395296874),(808,284753715308032908034016755737),(811,16926990841650492131688462),(812,8965694149300729634845),(813,563016481593032760),(814,2353044271366085089298874074783786),(815,284744042757759830836367269902),(816,131951059656762),(818,10551749296938616569873),(819,163354646046384696539016463816118745096239),(821,10551803340134145040406),(822,2973999),(823,1080992561818869790),(826,1139544312226742453),(827,576491542320398358),(828,4722762847470307696671),(830,16711778464),(831,4722911466257004249113),(832,1558295503815794719),(833,1135043453391888414),(834,1558308699096408090),(835,3449203),(838,13893156879),(839,576527280542253112),(840,129758144512205),(842,3408000),(844,133605831123122),(846,16175169697),(847,1693423836756484184),(849,16980582617),(850,10552519480644684996630),(851,1292565532004139034),(852,12416606359),(853,3506304),(854,576527279736946744),(855,1117024662808698958),(856,576493741612089370),(857,1035947225669820618),(858,3473536),(860,76171477306278366437531848),(861,1117024664687747178),(867,1085496717980852429),(868,74962367014719950362837190),(872,12618117929806504124441),(883,684627416971264024),(884,1117024663614005338),(889,91276150149420264703877134),(900,492747810991224017340240771176099479879714),(901,118210788794518),(916,98416492470406),(931,576478346570055702),(932,38690238400125353480118301),(934,80273610948662),(936,98967590600762),(938,981902372550991895),(939,4722776328030002585614),(942,576524531696156754),(946,1932092074401251350),(949,8671005662968872091855),(953,1711436585998639164),(955,113257281404945),(956,134702188298408),(957,968389932254158987),(958,1711436585461702716),(959,1094503917571096746),(960,98967925956662),(962,576524531696025650),(963,14020102025498287628317),(964,123615100291544634567647238),(968,544999334170386520),(979,70377133736044),(996,199018785882147),(1005,50031403196443),(1007,86446239585456102966550542),(1008,4722884455656772526159),(1010,10551893420373029634070),(1011,136355146301483),(1040,1094495120471548102),(1042,86441553675605619815735313),(1043,1400645875545718798),(1044,2941231),(1045,139104396042416),(1046,138555109154846),(1047,68727597850684),(1048,10551803352778528759833),(1049,28455182449),(1050,1094503917638443206),(1051,14430052512),(1052,1035947767907999771),(1053,174245343079359018887799839951105105870879),(1054,1630414672786972770),(1055,16174547089),(1056,98967590600758),(1057,1288118009416081462),(1059,3481959),(1060,11437373169657520209951),(1061,18136064199188363872485390),(1062,576487143736950822),(1063,1072128614883190179116829851662),(1064,127008023109834),(1065,1040450275608486038),(1066,4722884429816101527578),(1067,16624574905800796888285198),(1068,14508844018487257410519054),(1069,3547423),(1070,11142297321521979711530),(1073,2482463),(1074,10551947470165694996494),(1075,11142315338119512449038),(1076,119857236893723),(1077,65892213129641477445771278),(1078,1139543212648112288),(1079,12617969311018801094687),(1080,14564319374),(1081,12416606354),(1082,139104396075240),(1083,7490080713748104462364),(1084,13490192537),(1085,16711418009),(1086,86446682568575984750870560),(1088,62265435670790992851886102),(1089,2842939),(1090,3416379),(1091,2580767),(1093,9335169526511208865992),(1094,4722776342873476685846),(1095,16979853465),(1096,2072776),(1097,255032272593907155633241767950),(1099,85765531099163),(1104,1292563883072307222),(1105,1094503917571219669),(1107,3416445),(1108,87971198894134),(1111,18136064257745605194104854),(1112,1094504467595583658),(1113,3416411),(1114,2842967),(1116,299598114081900267279946555406),(1117,127008023109774),(1118,118211393167502),(1119,1139547611231748312),(1122,139104395829424),(1123,1135039057694302232),(1126,14228742344),(1127,116562125717702),(1132,13208413754460270542886),(1135,8966153568148090634440),(1136,1053905541636317214),(1140,126454307012635),(1142,111829881506892948957519927),(1143,94905289007684416478355482),(1145,118211392684167),(1146,1035947767102824487),(1148,16174915760),(1150,1058470171474722986),(1151,113809588076679),(1152,11179190810219624415279),(1153,94904624852840169098043423),(1155,108203104088588605979025455),(1156,2170465435547780508135207559380998),(1157,1053910490579599466),(1158,13651153631026661179442),(1159,3416435),(1160,1058466323049865370),(1165,13208332681418425950255),(1167,129207314800782),(1168,12618090910408166268950),(1170,139103456174248),(1171,1139544862251368629),(1172,118211393175753),(1173,3481963),(1174,2974011),(1176,11585073225236054728730),(1177,1080943078694838302),(1178,3416427),(1181,132506990731465),(1182,76171182140359338062487722),(1186,968389382498779286),(1187,118211393167510),(1189,118211393192086),(1190,1094495120404332698),(1191,3449191),(1194,1794248),(1195,118211594494102),(1198,1117025214578606280),(1199,14564384972),(1200,118211594518678),(1201,16624574910307145563291670),(1202,16711885004),(1203,13893214406),(1204,76171292834334579537576138),(1205,14564384971),(1210,16711868576),(1211,2028404386284037923462673126735878),(1212,1117010369090683032),(1213,136905573728361),(1214,129758144356491),(1215,15638012064),(1217,1094495120471548054),(1219,133605831172309),(1220,129207314800838),(1221,129207784546474),(1223,79168461332495),(1224,120410617782426),(1229,1745056),(1231,120410416398475),(1232,1099011915513651410),(1233,1292566082363932698),(1234,9298280541962477576307),(1235,136903627784342),(1237,138554371817644),(1238,1139543212648358057),(1240,136905372786864),(1241,8929264583050610270409),(1244,138554640253160),(1248,1040449725517127830),(1249,113812742398096),(1251,73450914551754191149842636),(1253,777502516148493557004636192815),(1261,94909975115782900746747951),(1262,2072729),(1263,1769625),(1264,1080992560945946667),(1266,1053962173465329862),(1267,56628540137502),(1270,14496768145),(1274,113253590360079),(1278,15906537672),(1279,1080943079298834479),(1280,8929206035155875651785),(1281,13208413754460270772294),(1283,119861130453138),(1285,14020088512500852465771),(1287,1040450275608510671),(1289,129758143275051),(1294,13651113095330338922551),(1295,1058472370632253645),(1297,16175136929),(1298,8966090515553747280019),(1299,972895730300936330),(1302,16711884957),(1303,9298276039463033012434),(1304,1090003616814358729),(1306,16711418013),(1307,133605831098514),(1308,1094498968963571890),(1309,129207784562827),(1310,118211594018951),(1311,13208386729564038815782),(1313,1121523315976560841),(1314,1094498968963571858),(1317,1135039612953878729),(1319,118761684885527),(1320,127008761233542),(1322,702640708787593232),(1323,1094495120403939478),(1324,88518269984798),(1325,9150666051479267508390),(1326,129207784521866),(1328,9298280542513911357656),(1330,11275657359),(1331,4722722293080878473238),(1332,10804772880),(1333,8929206035155875692742),(1335,1666456664482406450),(1336,118211593576471),(1337,32644945066125572801159182),(1338,1040450275608436886),(1339,16175136913),(1340,76171477315286115515269330),(1341,32644945066119525420056590),(1342,1094504467595583690),(1344,1085496717980950733),(1345,118207567044679),(1347,8523368657785053659340),(1348,127008761258150),(1349,8966180598543021719758),(1350,1040450824827379878),(1351,139104396075177),(1352,136904768684185),(1353,14564286664),(1354,1040455773166624934),(1356,16711901401),(1358,129758144512172),(1359,113643749955257346237980728),(1360,1121529913046376658),(1365,12685041810),(1367,139104396075184),(1368,981883686357368922),(1370,8523368657784717525126),(1371,1044962120431968425),(1372,9150666051479267909830),(1373,1085494518957547689),(1374,1040455773166624902),(1377,1117012562408628251),(1378,111829918476942290041921591),(1380,11437499272096421175334),(1381,13355924648408021327914),(1382,13060772240176380764199),(1383,1121528813870399654),(1384,11585118260682304167978),(1387,13691519129),(1392,129207314800775),(1393,79172421148730),(1394,131955220938810),(1395,113259361722383),(1396,4722722284834474115089),(1397,85222352937094),(1398,113260167282715),(1399,131951865233435),(1400,26296202859679909463449614),(1402,113257281208337),(1403,98967590600734),(1404,79172421148702),(1405,13651113095330339184727),(1406,1094503917571063974),(1407,1094503917638443174),(1408,224308023312483),(1409,14430077088),(1411,927798153926205494),(1412,1035891143395270710),(1413,127006881923171),(1415,1080983771161952346),(1416,138553096478876),(1418,972895731106119826),(1419,14564384925),(1420,1769505),(1421,133605830893749),(1423,103365435777184),(1424,1139544862318485692),(1426,1558304301049831450),(1428,1121530463943221479),(1429,13355929156955920621615),(1430,1094503917571219657),(1432,124806650757288),(1434,1116961434917298230),(1435,386577385510921004679042050606237191643142),(1436,1099011914909573335),(1437,1094495120471548039),(1438,1044962122311016615),(1440,16711884877),(1441,103367622207080622914215958),(1442,9298240006267967250602),(1443,648550235332927503),(1445,16175169705),(1446,132506654736553),(1447,16175128745),(1454,1035941169227751463),(1455,1139543212648317100),(1456,981870484633411611),(1458,1121528813870399656),(1459,3039519),(1460,8633778846316015902747),(1461,284758853980834193189330411567),(1462,16175169709),(1464,1135026961186545691),(1465,128646484713515),(1466,85768014356507),(1472,1094502817254269129),(1474,11437373169657520111647),(1476,11437247068317056942099),(1478,1819518574713471015),(1480,1135035757279698987),(1481,109412398870107956040917039),(1483,222109000056931),(1484,123617129618052973334986786),(1485,981870484566302747),(1487,117570471193471488694116358),(1488,1121530463808970936),(1490,247607957310063223079140941863),(1491,8892371099850389192846),(1492,1085496716705767594),(1494,2039965),(1497,72544182901655031775617067),(1498,13893157003),(1499,1117010365533331514),(1503,16711901344),(1504,16711901329),(1505,1085484072120484009),(1507,16979796113),(1510,981868291314892833),(1511,129207784661199),(1514,86447494243329625943932975),(1515,59822521789457141373682874577469112358),(1516,6288294709540321106910483858055195),(1517,1134992876326101017),(1521,16175161517),(1522,14698152089),(1525,9297843626821280489496),(1527,1080949682677350433),(1528,1769629),(1532,18943669410329915909079727572120764447),(1533,13208765039629923311714),(1534,623994324019996167825358405792),(1536,3122383375952297372136621685297776514333548554),(1541,2072781),(1544,118211393167499),(1548,1049465170840576134),(1553,129208120172751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77625481dd0961 0x87c1fe88830505 0x37439d44b186e2 0xe6c2a1456b8f2e) (w 0x15ce1b383ae8a87 0x156208dc32b0235 0x14b4191432b92ca 0x2c1c2b541dd83ba)) (q (w 0x14f41d783ad10de 0xf340e443ad875a 0x14b63718735020e 0x20b22acc0b10459) (w 0x150c530456b80ba 0x1964397458188fa 0x255439b856b0b0f 0x106438288910e8a))) (q (q (w 0x181c397456b89f2 0x148444189308b27 0x18122d1c28f16ea 0x170e39785bf843e) (w 0x1cb22e7c371037d 0x1d144aa87370b86 0x22443a184190e0a 0x165c2c945c38e82)) (q (w 0x16642bc86470d42 0x1cdc39f857d0192 0x1c14448874512aa 0x1cba2c9c7410832) (w 0x25d439a83710b46 0x1d144aa87370062 0x1d0420c87051122 0x164e2c9872d0b86)))) (q (q (q (w 0xd7621b835d0d69 0x1cda2b5c56b0b25 0x106438289550b0e 0x22443a2873f0afa) (w 0x17822c3c5930ad6 0x164e20d841f15ae 0x95c13481a50145 0x6965b08b9a8147)) (q (w 0x9a636b81470e39 0xee105803b009d 0x2242027c3e70275 0x6ec15843e78906) (w 0x104620b84108563 0x205a2d1c7db0f25 0x1e4438d45c38406 0x1b8a2f5c71f0e46))) (q (q (w 0x21e2302c743079a 0xc41f6460f82b6 0xd5c02b8ab48c2f 0x116202bc2e510a2) (w 0x984386401f803e 0xb5c0c3845e88b3 0x248445a8520830f 0x116437042d786e2)) (q (w 0x6e403b85d888b3 0x35e06b8b8880ef 0x18660ce819508b5 0xb7c5968a271511) (w 0x2c243cc461d8882 0xbce1798a028c47 0x17b61cd85ed0591 0x70a312c6210699))))) (q (q (q (q (w 0x15a44aa41c38ba2 0x130c34883288ad3 0x27944e18afc8653 0x2cb416445d185ba) (w 0x25fc24946279146 0x1ff457d87dc8927 0x18a622784490fd6 0x23fa118c6830461)) (q (w 0xc7452e462b8052 0x18f631c83ae8c6f 0x6be23381af14b5 0x1c3c1468b990e19) (w 0x1052233c7070e32 0x2a7c23b84750466 0x12f428b857f0a8e 0x12ec309861108ce))) (q (q (w 0x45c41783490d0e 0x15fc38887070e32 0x2a1a20ac517066a 0x1c5c38a840707b2) (w 0x1d741b3836d06d6 0x16341c686550876 0xd2411b84bd08ea 0x1c443838719105e)) (q (w 0x116428b83350afe 0x15fc2a48545033a 0x1a4a19ac5170f22 0x13742f583350b32) (w 0xcd639185170afe 0x10541e789df0dc1 0xf0c2cc869305ee 0xbde391857f066a)))) (q (q (q (w 0x2e5a19ac93d0955 0x6ec433885d096e 0x12dc2ec817686db 0x8042ce816f0b8a) (w 0x6ec5c9836d03fa 0xd6e1b8835a86db 0x5e40d98a8911f9 0x245988ace871b)) (q (w 0x2af453288f28013 0x2cb454943cf952a 0xb8c1a8805700ce 0x12fc0e34067805e) (w 0xeea0e3cba9063a 0xf661eb82c908ba 0x11e220ac5510869 0x32c1fb415382a6))) (q (q (w 0xc8413088a088bb 0x51c33244678196 0x11de10183f688eb 0x3a225ec20d1785) (w 0xe642dc83e30a36 0x146e0658526897f 0x56421a80410269 0x56613082528083)) (q (w 0xb02231c46306ad 0x3541a542c1879a 0x6ac55b40d586e6 0x149e56783f08697) (w 0x222a2a4c15b15ad 0x52417645518586 0x184e08a81408bd7 0x183410d836f0a0d)))))) (q (q (q (q (q (w 0x5fc33886730b06 0x7540cd84e30982 0x213417a80450032 0x15e42ee8a3f03ee) (w 0x1a5448786b5108e 0x11621c803d066e 0x1dca0cdc3c3091d 0x3f400c858305aa)) (q (w 0x98c09d813f01fe 0x196c0a286a110b6 0x1c342cc857901de 0x66c3a5878d0f2a) (w 0x2fac3c840198786 0x66e38080ff9122 0x7562ae835d145d 0x33c0ea88910e05))) (q (q (w 0xed437c84710336 0xc7402a88510596 0xf544af83db0786 0x1bc41ee87010afe) (w 0xd441da8a2e80ab 0x118422183d50de2 0x7a0cdc96b07ba 0x1ad428c884705e6)) (q (w 0x1bdc2bf84710f22 0x257c19983c30742 0x7e06783dd0e02 0x257438184b30691) (w 0x1bf20eac7011116 0x33c21c81d5003e 0xf741ed86f90336 0x214200fc6fb12be)))) (q (q (q (w 0x1bc44af801f067a 0xcc402a86fc803f 0x1bc400f831d10a2 0xba00fc95f07ba) (w 0x7c1a383db11be 0x1c0407f80ce80ab 0x1be41ed83c300aa 0xcc437e405587ba)) (q (w 0x1564af83dd00aa 0x33c417828f0dd9 0xd0c38186e11516 0x154448841912aa) (w 0xf74380801f068e 0x20ba02ac3db12be 0x1b84067819b851e 0x1c041ed841900ce))) (q (q (w 0x1c0c2d986ed07ba 0x2ce401741d588c2 0xf0c3c8821b8a2a 0x154221801f068e) (w 0x75437c83dd0e02 0xf0c07f42638dfa 0xf7438086fd07b6 0x75437c8263019e)) (q (w 0x87c10c826481ff 0x1a1c1b286190a06 0x166408b86a1129e 0x1c0c2bd865b0a2e) (w 0x1b9406784390aa2 0x98e38086f90dee 0x15ec2b184b312b9 0x1a841ed80ff0e02))))) (q (q (q (q (w 0x1c040ea857b0b32 0xd1c381821b07ba 0x3fc37682630886 0x15437d801f03aa) (w 0x15441e183dd12be 0x3fc1ee81d512be 0xa3c5f886e0803f 0x1664350801f0ace)) (q (w 0x1bb438087030af6 0x2cec394851080ab 0x3fe00f83811306 0xa3c3c383a30d41) (w 0x257420c84b30dc2 0x3fc37a86ed0af6 0x15428b80cf0a2a 0x1b9a10dc7010e06))) (q (q (w 0x86c131ca251822 0x33c07f802f05ca 0x7c02a85150a2e 0x10d202ac7010e06) (w 0x15600f80550062 0x19a02bc2e300ad 0x944aa40ff9042 0xeec1cb80ff14d6)) (q (w 0x1b8c0378756804b 0x15ec0a1815d0d82 0x1bd40338a610e02 0xb7c20c89550dc2) (w 0x1bc43818435004a 0x9600f805500ae 0x98a02ac40900cd 0x2244204802f05ca)))) (q (q (q (w 0x10d2033c01f004a 0x224453582ff1446 0x9400f840900ce 0x22fa012c025082e) (w 0x3144c1406787ce 0xe2c58a40ff8dea 0x10d40ae842a8437 0x9437e801f0de2)) (q (w 0x15f414786b084c7 0x22442048a0085ab 0x33c10f82d50e06 0x98c37580250dfa) (w 0x1b8400f86e30202 0x1d1a131c6ed175a 0x15f4080865901fe 0x1b8c131851d0e06))) (q (q (w 0x10d45d681430dc2 0x1bb401286fd003e 0x224403588bc81ff 0xb5442d87030732) (w 0x1c042bf821f0af2 0x4040a186eb01fe 0x10d40aa86e10dc6 0x9437e801f0dda)) (q (w 0x1bd41b3852084c7 0x191c0628983077a 0x98c06786ab0e8e 0x1c0401286fd0afe) (w 0x1b8c080814301fe 0x7c21a81550dc2 0x2ba437842638dda 0x1b04371810104c6))))))) (q (q (q (q (q (q (w 0x50c0aa815d0dc2 0x3fc380857f086a 0x7c01286fd0dda 0x962598420803f) (w 0x15d207fcafd019d 0x1914142892b004a 0x6ec1888b25081a 0x98e0dd883a804b)) (q (w 0x87c10a821d06d9 0x1ad413185dd1256 0x28e406742638af2 0xbce11b859c85cb) (w 0xcde365806f0f1d 0x1cdc3f884770da5 0xd7620485cc8693 0xdc437a83cd0fe9))) (q (q (w 0x3a21b2c3b10766 0x1b2c3cc878b0376 0x2d1a1b6c01b0e1a 0x14143a386150202) (w 0x277437d436f8c2a 0x19a1cbc2610717 0x200c1cb87e70d46 0x16444a78187170a)) (q (w 0x50432a85b7087a 0x85413d80cf0b1a 0x58400e80dd043e 0x1e40dd87f9036a) (w 0x1c720c3c01b0302 0xe5e0a08101083e 0x2e140fa8199030d 0x16e42c883e304aa)))) (q (q (q (w 0x1e40c083970b6e 0x6c0dd801d01ba 0x2e140cc81f4830f 0xf8c2db859102f6) (w 0x148414b41998b72 0x169c2c4860106e6 0x45413f823702de 0x25dc42484090fde)) (q (w 0x6e40da81610aba 0x6c0dd87bf0ff2 0x16442da88b3110a 0x9741c543738b6e) (w 0x16441b9817b170a 0xdce00d81bb0b6e 0x57421183150d75 0x1f403687d10dae))) (q (q (w 0x9842688466872f 0x11842e443a18202 0x9041b980cf003a 0x243c0c185411722) (w 0x2e7c0f781410b6a 0x5840da817b0b3a 0x1efc3fc8ba50302 0xe8e00d8b730376)) (q (w 0x157c4f0850300b9 0x243c13f83a30afa 0x10ec0a085b5110a 0x16342ce8655173e) (w 0x5ec0f781b502c2 0x1fe45d281830302 0x6c5b981bb0f7e 0xf56018887a8747))))) (q (q (q (q (w 0x25d445780d10039 0x28d438e810b051e 0xc1c37d88030306 0x2efc22383d50fde) (w 0xc448584f9043e 0x20343cc854100ba 0x1cf45ba846687ab 0x10363cc81550e3a)) (q (w 0x9b400e80d106b5 0x98420684350786 0x1fba1adc799043e 0xe82206c35b0812) (w 0x20c406585b70b22 0x1e640aa871d0e7a 0x5021d0c7bf0ff2 0xe5c08a818706e6))) (q (q (w 0x34439e801d0f32 0x9b4204801d0fde 0x2e441c587990742 0x1ebc1ea87e70af6) (w 0x95c12c83a2830f 0x32c25f863f0ab6 0x1b5c5d9873d072e 0x5540ae86fb0e3a)) (q (w 0x1fe43cc814302b6 0x15f440987af0f7e 0x108c0c384dd0d76 0x13742be86bb1026) (w 0x21ec1d24187830e 0xdce0c381bb111e 0x25d404e83710039 0x1743d48a350e1e)))) (q (q (q (w 0xe942be87b1177e 0x1bb43978b731722 0x2760c381bb06e6 0xce41c5c1450e1d) (w 0xe5e3978409083e 0xe5a1d0c4230139 0xe841e9831513ea 0x6ec1b986ed013a)) (q (w 0xc5c3ec409d830e 0x1b7c2be86d8862f 0x88410b890886e7 0x94c128817b0302) (w 0x1e842be879a842f 0xde2be80368443 0xe5e3fd857d1001 0xe863a2857d0e7d))) (q (q (w 0x206440582031125 0x1e7a1d1c03700da 0x492215c79b0afe 0x180405d80fd052a) (w 0x156c12c85a71212 0x15f40db81bb02c2 0x16b431f818102f6 0x1b4065813f0b6a)) (q (w 0xf0c600896481fb 0x92c10b80cf0a3a 0x16dc2d5859101fa 0x32c036813f0c7e) (w 0x1b344ff872f1722 0x5742be86ed0e1e 0x27841e9815b02aa 0x5845b987ab0f46)))))) (q (q (q (q (q (w 0x50c0c381bd0376 0xab441540fd813a 0x164412981830f5a 0x1b4130813f0b6e) (w 0x1bb436687e7074a 0x6ec0ad815d0062 0x3f404e8143030e 0x1c0c2bd870081fb)) (q (w 0x1bb20dbc15b024b 0x1e2c07e80cb02b6 0x2760c381bb013a 0x2740c381bb0e5d) (w 0x21744148906813b 0x79a0c3c97b01fb 0x152417e85e108d6 0x258c0bc81831122))) (q (q (w 0x41a0dec41f0836 0x6f413681e78a92 0x90c2ba84ed086a 0xab4186816b0836) (w 0x8340fc8213013a 0x21720dec209041e 0xbec183861b1202 0x95c11e85331662)) (q (w 0x8340fc8213013a 0x15ec3cf42178412 0xfdc065824b8f42 0xc40db882d0726) (w 0x156c37042958286 0x102c2f089db08b2 0x40408a839117ca 0x7cc2ea88850506)))) (q (q (q (w 0x20b41c983a500da 0xfda22cc09d052a 0x10642b583630bc2 0xf741f5810712c6) (w 0x11645d080490aae 0x1de40de8217061a 0x274106820f0412 0x1c0a024c1f90426)) (q (w 0xe840a28bef0afa 0x16a417841bd87da 0x30410bc06b00fa 0xf741f78107037a) (w 0xe8451a8459886a 0x11de2e981f9055a 0x94400e80cb003d 0x7cc2eb85911092))) (q (q (w 0x27423b44c180da 0x3a41bc44778092 0x50c0aa815d078e 0x3a60a380e889a3) (w 0x115c1bc820b14b5 0x7c442e847502f2 0x17ec2fe83e30b2a 0x107c1e380e10506)) (q (w 0xb6428583d3089a 0xc340d482430456 0x2740fc804908ee 0x6bc22b40498426) (w 0x164412781790306 0x95c07082830bf2 0x11341e982b5083e 0x22e440b41a98856))))) (q (q (q (q (w 0xde4101806d0dfa 0x5540ae84d101c2 0x10ac0d4814302b6 0x1de20d4c3d3089a) (w 0x13cc26784cd1786 0x84c285852f0352 0x127c496890285b3 0xf4c35d844d0dd2)) (q (w 0x10dc22184b31056 0xb64204850d0aea 0x27411582290172 0x10c216cc0490426) (w 0x20ac17f8443067e 0x131a19fc4171122 0x1cea218c1a50d4e 0xce4218872d085a))) (q (q (w 0x41c17f83510796 0x2584448882b033e 0x8b42ac800b0172 0x56c0ae84f5067e) (w 0x102447c841f0286 0x8f412184d7056a 0x84c04e82d902ea 0x259428e419f8092)) (q (w 0x8ac121c35f045b 0x67e0cf85bb04be 0x1b4101855b0df9 0x156c125425f8982) (w 0x20b41c981b700da 0xdca16cc15d0286 0xc411083a104be 0x50c0ad815d05b2)))) (q (q (q (w 0x2e84285844684bf 0x105415a4339860e 0x1ae41aa433f8062 0x20b403e831705d6) (w 0xbae03584f5067e 0xd5c0d68271004d 0xdcc0ae8097056a 0xe8403e806d05e2)) (q (w 0x149a013c06b0ba6 0x118c0ae8041079e 0x1b418b8393174e 0x2d3c4d8882d00fa) (w 0x1ac01382eb1496 0x15242f08430804f 0x1061a189550832 0xe9441682131496))) (q (q (w 0x28ba04bc13309e6 0xb1411582290172 0x110c4d5804102ea 0x84c2798133012e) (w 0x8aa020c3a5105a 0x17415a84f9047a 0x2062020c0410062 0x30410189ff01da)) (q (w 0x32c00f8106812f 0x185c1b98097035b 0x50c0ad815502ba 0x8a61d082210ba6) (w 0x745788a350379 0x1aa413880b9134e 0x8a415a825710e6 0x1042e982210742)))))))) (q (q (q (q (q (q (q (w 0x274024819f004e 0x51c04b40418426 0xfbc01f404986e6 0x1b4024403f886a) (w 0x5c40f2803f06e6 0x37451a83ed0542 0x8841d089a7003a 0xea01fc2a70ba6)) (q (w 0x16a45738095068a 0x106c01d409580d6 0xf4c0a384988077 0x53c2268379078e) (w 0xec04185a9065e 0xa7420b816b012a 0x2d405c803f053e 0x8ac003800b0162))) (q (q (w 0x27415382a31556 0x10411f82850426 0x202c2be8804807f 0x104152803e812f) (w 0x17427c822a807f 0x2d601f8041047e 0x53e0a1815b0611 0x10411f81c505f5)) (q (w 0x28ba0cfc0b5007e 0x110c55580b90c62 0xfc0cf8041169e 0x10411f822b016a) (w 0xce40c3861a816b 0xbec327877900ba 0xabc0ef820d0a66 0x8fc04e80b503f2)))) (q (q (q (w 0x3a05ac03f0082 0x51c42c400f841a 0x21c279419f80da 0x14342b78b4a810f) (w 0x3c0b58b4d0886 0xfc1158aab0172 0x10411f80b5053a 0x60c03684d4801f)) (q (w 0x6dc1258393105a 0x202201fc1430062 0x212a020c80b0af6 0x20b403681010196) (w 0x92c0aa81b70e4a 0x51c4d18398816b 0x204a05cc06d0202 0x87c2bd88010e12))) (q (q (w 0x92c04e83a513b6 0xe4026416b82c6 0x9dc119805f02d6 0x2d4392825f12ee) (w 0x15ec13088010f8e 0x16d4442893513b6 0x134c09f815f0302 0x20b40fd81ff0196)) (q (w 0xe4c01f824b074a 0x57401881b7052a 0x137404e814302aa 0x13604f8087004e) (w 0x1cec51a806d039d 0x13410781f9052a 0x111c183880b013a 0xd8c02fc05d09f2))))) (q (q (q (q (w 0x17427c8447060e 0xc32043c04d041e 0x21e02680870306 0xc4416583510f1d) (w 0x128c22f87930616 0x1e643cb8623177e 0xf543d740b580ba 0x3f42c7849e82d7)) (q (w 0x175449a805d0872 0x17c36a41b783e2 0x253c05a816b036e 0x7c42ea85d7126a) (w 0x13e42238307010e 0x7e414a84dd00ba 0x17e04e804d041e 0x21e409857b1021))) (q (q (w 0x33a05ac4931371 0x83405a416b8a26 0x83c04e81f9052a 0x2c9205ac05f009a) (w 0x255420c8391077e 0x1c40f985d51166 0x83c1c9809d03f2 0x17c1d28087009a)) (q (w 0x2f52043c0b51496 0x22142ca89cb0af6 0x1ac0f985d50bb6 0x10d44aa841910e2) (w 0x2d45258087062e 0x7e4107829500be 0x2792026c09d009a 0x2244204831508d2)))) (q (q (q (w 0x2d7202fc04d0836 0x30426981f91056 0x50c57387330196 0x1bc43c7843509f6) (w 0x1cca043c41b0a92 0x7e410786cf01d2 0x1c4c04387a5026a 0x13420f809d00be)) (q (w 0x7dc336849e80bf 0x2bda043c1830872 0x44325875101d2 0x13cc0fc820f0412) (w 0x2ac205ac675083e 0x1c453983110812 0x4632780110ea2 0xe2405682a90491))) (q (q (w 0x102420b802f0a22 0x7e410780110a62 0x2d426784b3001e 0x13404e805f068e) (w 0x110c58d82488023 0x14441c4882b015a 0x14c42048417005e 0x13402f8347001e)) (q (w 0x2cc42b6850e815b 0x2d42678011015a 0x3e026800f013a 0x1bea008c10b0049) (w 0x2dd401285e706b6 0x17c02685bb09ba 0x1bd41308b6a804b 0x1e4c3f787f50fda)))))) (q (q (q (q (q (w 0x12cc02685bb004a 0x1eb44fa8086804b 0x152401287af0f16 0x102420f856d1056) (w 0x12cc02f8347013a 0x3c067804d099a 0x179c20686fa804b 0x21e02685bb09ba)) (q (w 0x1bd439b8bcd0a35 0x152404384210f26 0x17542ed89350b2a 0xd1c04e8ae703e6) (w 0x133425980cf00be 0x83c0fc800f009a 0x1c453d400f804a 0x1ebc3d486cd0622))) (q (q (w 0x7e41078409001e 0x13404e84b3004a 0x182421a400f80be 0x3c27984ef055a) (w 0x44558400f809a 0x1d443258409048e 0xa7c14e829b0c9e 0x17c02685bb001e)) (q (w 0x231420b8bc2801f 0x3e026800f041a 0x2cac251830f02fd 0x60c0c081770b12) (w 0x87c2184011843a 0x2740d2885913fe 0x2243574025801e 0xe642be87b0809b)))) (q (q (q (w 0x5541d083ed03d2 0x15f4406405f8286 0x165402f40879026 0x3c04e81f70bb6) (w 0x2b64bb827c8113 0xd9c21b84ff02d5 0xd8c10184e6816b 0x3c04e81f703e6)) (q (w 0xde405c844c826b 0x5ae007809d02ba 0xe820bfc10b05f1 0x108c1b941b78846) (w 0xe820dbc1b700da 0x61a0e2c37300da 0x199c32e82570a2a 0x128c24f82b909be))) (q (q (w 0x3f42ea844b126a 0x24cc2a0885d0872 0x3f6007809d0e76 0x27940a18ae70049) (w 0x102420d82ff0846 0x61e1f584fb083e 0x14e40db85930049 0x107c204800f030e)) (q (w 0x3f2012c3eb09f6 0x13ec012872f0826 0x33c223889107d6 0x9444840fd8486) (w 0x3f4121873d019e 0x80c0a483f6804b 0x47c0a3836c81fb 0x3c3cd86cb0406))))) (q (q (q (q (w 0x6de20f870c830f 0x1cb4012826f030e 0xa9c2114025804a 0x11d41bc4025804a) (w 0xec2ca83c701c2 0x217426885db083e 0xf4c20b842b013a 0x61e012800f089a)) (q (w 0x4d609a886308e9 0xec04a83c706f2 0x3c2268417083e 0x1b409a4095804a) (w 0x5740aa8379078e 0x7e40d48277012a 0x2742288443030e 0x94007844d07a6))) (q (q (w 0x128c01c849e812b 0x24d42e281770073 0x1d8c3fd85b50b3a 0xf1c1018475050e) (w 0x5740aa83790a6e 0xf4c35d855d013a 0x94007844d0322 0x24d401c413583a6)) (q (w 0x11d421b87630b6a 0xde40d782870406 0xec15a83c701c2 0x74c09a841f163e) (w 0x1aec2ae809d03f2 0x11340c883d3082e 0x3c012809508ae 0x3840cf83788073)))) (q (q (q (w 0x134420f803b078e 0x11341e98417013a 0xde204ac025001e 0x4d601d83c70172) (w 0xf4c20b809d083e 0x5de012800f089a 0x5dc0aa816b078d 0x3c1e980950072)) (q (w 0xa9c09a4039804a 0x113401c8285053e 0x3c1e98417013a 0x14c44934039804a) (w 0xad45e38272812b 0x9ca09ac29d040e 0x67c0fc82b513ba 0x4d41bc829d013a))) (q (q (w 0xf4c0bf809505b6 0x3c226800f004a 0x107c1e34177804a 0x3c0128177030f) (w 0x7dc2e2801082ef 0x5bc2ce82610ab6 0x205c37e893507c6 0x16e43b187fb0f82)) (q (w 0xa1c0ff82030b6a 0x384036819f08ea 0xde41e3844d02d6 0x50c0ad815d02aa) (w 0x27416d81cb02ee 0xf4c35d842b0aba 0x3c0678095004a 0x440b880388023))))))) (q (q (q (q (q (q (w 0x745e3801e8023 0x94215814101ba 0x16a43574039801e 0x57401c806b00fa) (w 0x1654418847506f2 0x27407082830bfa 0x10ac00883d3043e 0x11340078025078e)) (q (w 0x4620f800f004a 0x27fc40c828f0171 0x9341f183f70bee 0x27402f82290b72) (w 0xfb41b981430442 0x71404483a102aa 0x96008800f02ba 0x1bf447788870641))) (q (q (w 0xe640c8aef0f62 0x116202fc14908b9 0x28d41d0809d03f2 0x9400780110ba6) (w 0x8040c187088113 0x9c0f984d309ca 0x87c10a82850516 0x24d41f182830502)) (q (w 0x20c42da85b9110a 0x15f43b687b70202 0x6f446380390196 0x21c1cb8221013a) (w 0x9451a83ed0742 0x224008800f0ba6 0x3c00885d310f6 0x153c57f400f804a)))) (q (q (q (w 0x4615a80cf1652 0x212c1418285043e 0x604273859d173e 0x3c2698ad102f2) (w 0x1d8c09f85b5110a 0x11ec04b40258f82 0x19a419a843d0882 0x33c2c682b50caa)) (q (w 0x94c10f821504ae 0x940d981eb04aa 0x7ec4ff87631032 0x125c0fc81ff0406) (w 0xe5c1108541001e 0x16dc4a7859106e6 0x961d081c5027e 0x9fc220828517f9))) (q (q (w 0x16741208b9f019e 0x2e9432b825704b2 0x125c0da80370f8e 0x22141cb8541001e) (w 0x6cc0b085b5121e 0x25c0c0817b00be 0xf8c01281f50306 0x32c0e2813f0b72)) (q (w 0x8841d083730292 0x1ec42be87b6804b 0x12dc10281f4804f 0x9742d2816f0bbe) (w 0x8545d281b504a6 0x1d8c3e08281043a 0x32c2be828f017a 0x16442da88850202))))) (q (q (q (q (w 0x20c42dc83e30b6e 0x10d45a08062806f 0x85409385a50b42 0xe6042825504ea) (w 0xad406784411689 0x95c12c82850482 0x2e9404b865704fe 0x150424b80390306)) (q (w 0x22142d681010196 0x16dc2c885b5121e 0xdc3e3876d1062 0x2140078a3507da) (w 0x8841cb83a1004a 0x9c0dc81b50366 0x5ec12e8252804b 0x87c0088096806f))) (q (q (w 0x7e40bc8183050a 0x304269884b0506 0x16d44428101004a 0x20c42db8591006e) (w 0x9c0078a3507da 0x85c11083a10196 0x231c1d08a35037a 0x131454e40118846)) (q (w 0x266c2dd80f7084a 0x13e45888581088a 0x16ec02e809b146a 0x902008c00f0022) (w 0x94413f80cf046e 0x40425f81b50602 0x1be4442890f0b22 0x60c2da85b70dda)))) (q (q (q (w 0x18fc239857d02f6 0x41c03682030182 0x1b8c37e88c7003a 0x7c37286c10dc2) (w 0x125c37586ef0dee 0x5740a18541001e 0x96008803102aa 0x162405d83750155)) (q (w 0x5bc344884f0302 0xe600784970482 0x1ce42818b671061 0x17610f844f0892) (w 0x18e0bd8827006d 0xadc15d81230e61 0xb2201cc0630072 0xe457380230ac2))) (q (q (w 0x15040b081b30372 0x17410f855d08a2 0x18e0078301019e 0x5ec2fc86870481) (w 0x3f44b182830e4e 0xa2c143805d00c6 0x15742288541092e 0xc04067821f0406)) (q (w 0x9641204063801e 0x195c0cc890f036a 0x1c142da80fd00da 0x125c3838719057e) (w 0x87c083801d001e 0x18e42788b36810f 0x57c0bd81810b5e 0x18c49888af0bfa)))))) (q (q (q (q (q (w 0x33c02e821f003a 0x1cda031c00f0602 0x18c08581010812 0x5740a18541010e) (w 0x1144012803102aa 0x3c18080cf0aba 0x4408382ab0a6a 0x21e34287a880c7)) (q (w 0x16d4459840907a2 0x1c3c397806d029e 0x33c0aa815d00c6 0x4400e800f0602) (w 0x243c12c81d880c7 0x89c2e3860b043e 0x1cfc2e087b10b6a 0x2260a182cf0e3e))) (q (q (w 0x102436983710aed 0x22403186cd14d2 0x150424b801d020e 0xc40aa815d0286) (w 0x33c2ae8451004a 0x18e008800f0602 0x18c1ee83e70a71 0x287406740638022)) (q (w 0xcf42548a7d086e 0x120c28a80db0686 0xaac29c80270aae 0x902044c3dd0062) (w 0x24c43b682590516 0x40410f80bf044e 0x1241c68254812b 0x4c4bb4049801e)))) (q (q (q (w 0xb2c4258a510372 0xd9c40c83b3051e 0x12fc289820303f6 0xc8c29580490426) (w 0x40404a80cf0882 0x224013801d09e2 0x243c2c88635006e 0x4fc2da85b7110a)) (q (w 0x7141f683a10196 0x1144031839706e6 0x50c2a0800f092e 0x44018815502ba) (w 0x32c1d14027804a 0xe7a01bc3730742 0x12c41a4404993fe 0x7408384ab0366))) (q (q (w 0xb242ab83e10ada 0x297431b830b12ca 0x5545e78a3b10d2 0x33c15585350092) (w 0x3c1538243088a 0x5740188025006e 0x18e01380110286 0x216c427818310f9)) (q (w 0x1a2420783ac8113 0x741b880890c76 0x2265738049043e 0x86c29c80071831) (w 0x2c3a04ac3dd14d6 0x55443480950112 0x33c15585350092 0x9c01b82a70486))))) (q (q (q (q (w 0x18c0a18031004a 0xdc204801102ba 0xc40ae8143004e 0x1dda013c0250022) (w 0x1b2c0078445179e 0x126605822c806f 0x88c05d83770b35 0x9fa031c101018e)) (q (w 0x1e4a044c2870432 0x11440be803700c6 0x6e40da87950f1a 0x80c0fa878b01d2) (w 0x33c396898f0d96 0x2244241832a806f 0xdc3cb82ab0836 0xf8c02480cf0112))) (q (q (w 0x16d42db85b9110a 0x263c3c583990202 0x1e6c110870d0e5a 0x5540ae8143004e) (w 0x4601280110062 0x7e4107805f0725 0x422012c24b0ba6 0xe4c013c0cb0292)) (q (w 0x92c2e981f9041e 0x494416809f0063 0x255201bc0110ba6 0x2bf2024c02f1702) (w 0x63c01080410596 0x10f4009803508b6 0x6e410f8977019e 0x195427a846f074a)))) (q (q (q (w 0x9843e287ff0b1a 0x16444a7825504a6 0x7ec26985b702c2 0x32c018813f03fe) (w 0xe4c416802700da 0x49401b814302ba 0x3c24b85d30496 0x170a009c22f0022)) (q (w 0x32c2ff802704c2 0x2abc21580e106f2 0xad40a1815d02aa 0x5142ff4021801e) (w 0x107c0658115078e 0x2c84204842b0dd2 0x3c0108257048a 0x2abc1e940318536))) (q (q (w 0x1132018c00f0062 0x15fc37e4035955e 0xc43808aaf006f 0xc6008800f006a) (w 0x130c33a8a311121 0x1c042bf86fd16be 0xa6c00781750022 0x2244156886c80bf)) (q (w 0x18e0098031001e 0x129435980a90d5d 0x189c22b84e1086e 0xb5c06785310cea) (w 0xf0c00e80d107a6 0x1ba41e384fb1606 0x106c2048417083e 0x10ac02f829b001e))))))))) (q (q (q (q (q (q (q (q (w 0x18c108815d0022 0x3a009c0130062 0x944164031870a 0x24ec54984af0366) (w 0x44092800f086a 0xe9432f882c804b 0x2a2c06740638496 0x1a7401284f28113)) (q (w 0x4412581830082 0x2562208a9c804b 0xe4a04bc5a9062d 0x4404b8071107e) (w 0x57414a407180d6 0x1c60f781ed00e2 0x2bfc220869900a1 0xb641098063019e))) (q (q (w 0x1040bc800f0286 0x27a031c24b0306 0x75c2a1409789da 0x18c04b809b886a) (w 0x5e4130802500e2 0x92c0c18041024a 0x9601880110026 0x60c02081790135)) (q (w 0x4401880130496 0x20b405f83a480c7 0x18c038c1550e46 0xc440f824b024a) (w 0x25a031c011004a 0x494125806300e2 0x440188025103e 0x2bfc22080f880c7)))) (q (q (q (w 0x5e40078063019e 0x4c12581830082 0x1c8a031c0310022 0x20b400880bf0832) (w 0x4440f81250496 0x254067847f074a 0x5d412581830082 0x18c2778011001e)) (q (w 0x960098031004a 0x6d402e84670481 0x16d4442890f0506 0xf1c07081450cd6) (w 0x32c067821f083e 0xf4c52d844d0882 0x17c0bd818308ae 0x942e984ad0856))) (q (q (w 0x8bc009817902be 0x4e0078011092e 0x189c54584fb0ba1 0x1a0450981f6804b) (w 0x213c2dc864907c6 0xde42f0806d104a 0x115c0c1844d001e 0x57409a40318856)) (q (w 0xf4c43480250062 0x224420f841b0a76 0xb6c26584090dd2 0x96008800f0026) (w 0xc60078b3116bd 0x940188209155d 0xbea012c013001e 0x4c01285d317c6))))) (q (q (q (q (w 0x1ffa009c011001e 0x174a012c8010af6 0x2d3c2e94031813e 0x2f5a02fc0110026) (w 0xe942e28669017e 0x16742c6881f0e46 0x5840fd825904c2 0x60c01f802704a6)) (q (w 0xc40aa805f0082 0x9426e8191092e 0x4fc2db894f0b22 0x524036824b0196) (w 0x4cc1c98125105a 0x3c2e98013041a 0x121c44840258022 0x68c010403188d6))) (q (q (w 0x4c012803502f2 0x132010c00f0022 0xc401fc08505c6 0x440098025135a) (w 0xdc41fc4031801e 0x33c20486e9022a 0xecc1b389a08083 0x2bf454e82cb020a)) (q (w 0xc400e80410882 0x4fc2db86350042 0xf4c0b880cb0292 0x9401a806d135a) (w 0x8600780110026 0xea018c0370e01 0x57420f80359336 0xc40b8802106f2)))) (q (q (q (w 0x4c01289ad0856 0x72010c011001e 0x6e40da82870072 0x174075803f02be) (w 0x9c1fb806d1172 0x2dd41e385e10196 0x157420f834b089a 0xde40fc803108a2)) (q (w 0x10ac1e980cf043e 0x6ac57f84090dd2 0x44010820b0342 0x3c0098025135a) (w 0x110421488b08043 0x24c413f80cf0426 0x2e42da81b3110a 0x5fc065806d027e))) (q (q (w 0xf4c1bc814b089a 0xf1c142842b0062 0x26b40088021053e 0x9e0078013004a) (w 0xa7c013815d0069 0x9400981710042 0x10f4274845a8043 0x167403c85c50c7e)) (q (w 0x125c0dc81b512ee 0x9e10f8183001e 0x1e403981fd12ed 0x1da401381f710ba) (w 0x95440b87c50ffe 0x253c1f1825904c2 0x16dc2dc85ff0b22 0x60c41881450202)))))) (q (q (q (q (q (w 0x10ac22680cb07a6 0x940098191030e 0xc4010801108ae 0x440098025151e) (w 0x27742e94011801e 0x277400840138022 0x23b45b381408043 0x72012c0dd022a)) (q (w 0x1b401280278aa6 0x2544168437019e 0x7041c9824b153a 0x56c5f28391074a) (w 0x8400780130022 0x1522010c01316da 0x3c0088021098a 0xcc42a4400f8026))) (q (q (w 0x21ec00780130022 0x184a007c01102b6 0x3c00d401180fa 0x4e20d835c801f) (w 0x3d2010c8790b0d 0x215a012c00f00fa 0xc60b0816302be 0x3c1b885170eb9)) (q (w 0x3c25d87a6806b 0x44c18983fc806f 0xee08780d48073 0x23410f81ef0115) (w 0x22c4067403f801e 0x1361c080ce8083 0x33a02ec511019d 0x13e4223405f8882)))) (q (q (q (w 0x1c6007854a80c7 0x151a03ec00f0a89 0xdf40674085801e 0x2561bf80ce8117) (w 0x159204bc387019d 0x3c2b3409b801e 0x2a629580ce813b 0x33a055c00f0c29)) (q (w 0x13e422240b9929a 0x2fe4c380ce8177 0x19fa060c00f0ced 0x3c33c40c7801e) (w 0x36e53c80ce81ab 0x1662070c835019d 0x3c34740e9801e 0x3d6007857881d7))) (q (q (w 0x1a5207bc00f022d 0x3c35540f9801e 0x42600786b4820b 0x33a087c00f037d) (w 0x3c3a341178c62 0x49600786068247 0x33a099c00f0e91 0x13e44d9413594fa)) (q (w 0x53e41080ce8297 0x33a0b1c4e1019d 0x2914067416b8d92 0x5c619180ce82df) (w 0x33a0bac969019d 0x3c03a4177938e 0x5f659d80ce80eb 0x33a0bfc4f90791))))) (q (q (q (q (w 0x1640674187946e 0x63e52b80ce80b3 0x30a0c8c00f0935 0xc0406740c3801e) (w 0x67e007883a8333 0x21320d0c77f019d 0x3c34f41a3801e 0x6ae00785bc8353)) (q (w 0x21520d7c00f14cd 0x3c43541bd801e 0x70646f80ce837f 0x1e1a0e2c00f0d59) (w 0x3c44041cb801e 0x75e007888c839f 0x33a05bc0b7019d 0x3c2ec402f805e))) (q (q (w 0x77e0f080ce83b3 0x19620f0c00f0a3d 0x14220f2c0cf001e 0x3c31641e9801e) (w 0x7c627c848c83db 0x1a2046c00f0119 0x3c0e44069801e 0x7de00787e08393)) (q (w 0xf20fdc555019d 0x3c245403d801e 0x3be00780ee83ff 0x33a102c00f0f09) (w 0x3c29642079542 0x82e00785228413 0x3c2108c00f091d 0x3c29240f1801e)))) (q (q (q (w 0x86600785ce842f 0x33a08dc11b019d 0x3c03b41dd83ba 0x86e30e80ce80ef) (w 0x33a10ec00f0561 0xf6406742218c4e 0x89e27c86288447 0x33a114c00f0461)) (q (w 0x3c022422b9306 0x660078018808b 0x33a02ac055019d 0x1474067406780ce) (w 0x8be0078262845b 0x33a007c00f06dd 0x12406742318cea 0xa3c0c882808093))) (q (q (w 0x238459540cf8216 0x6b20c8c73b0e7a 0x87c105423f82b6 0x42e08581ec8483) (w 0x1e7c0cd84610f41 0x90e1ee878b0e1a 0x1e2a123cbc70d95 0x7438687930216)) (q (w 0x56c083410b8486 0x42e204810a8493 0x18e44908a990f25 0x90c00e83c3020a) (w 0x92c1f781068497 0xa4c132424b8486 0x1cb406687730522 0x1a84386874b0f2a))))))) (q (q (q (q (q (q (w 0x3a4349807d033a 0x196c121801d166a 0x42c3d0824b0f3e 0x64375424d8786) (w 0x934125879f166a 0x90c00e810b0f42 0x14fc3b940198e5a 0x641f483330c22)) (q (w 0x3bc1d782f506d6 0x196c03e819d049a 0x18e4125879f166a 0x3a408286930d42) (w 0x90c00e810b0f42 0x1e343a587950e1a 0xc3415a40198786 0x1f4142877280fb))) (q (q (w 0x3a412b86a102aa 0x3be00c83c30cb6 0x640778a2d0f3d 0x3bc20f87a081df) (w 0x18d407b40198032 0x1cb2085c92101df 0x1bac20f870d028a 0x1cb40a38246833b)) (q (w 0x1e2a0cec1b7033a 0x643d0870d03ca 0x1bac5f287931632 0x674386872d028a) (w 0x6de0a8819d8286 0x28a121c21300b9 0x1f458f879b08d6 0x1940948841097a)))) (q (q (q (w 0x3a434987810132 0xc0c1f582fd060a 0x106420e839b162e 0x1cb2032c19d0286) (w 0x6dc37586cb0292 0x2c62032cb1900ca 0x3bc36840998032 0x11e402e801d06ce)) (q (w 0x1e7c122823d0132 0x67414c807d04d6 0x6dc375872d0286 0x41c0eb406580ca) (w 0x1f63c580650e5a 0x128403e840b0f25 0x314429810680fb 0x28e42d80f48133))) (q (q (w 0x4a60aa80190869 0x2db203ec15100f9 0x1b40d5419d899e 0x6de423810880db) (w 0x3d211ec03f03fd 0x8040fa42458bde 0x4bc26d859d02f6 0xa5c0e981f2825f)) (q (w 0x140a0e9c279046e 0x6d40fac43b171a 0x180c0e9827d0186 0x60c0c085890ca6) (w 0x954088812d021a 0x177410f823d0182 0x1a1c07a85970bde 0x2b3428140c381ee))))) (q (q (q (q (w 0x194c11b823b1592 0x6d40dc8589025e 0x4ac10581bd011a 0x1a1c06180d901a6) (w 0x3d407b85dd0bde 0x2c40c740c3843e 0x2c60b782e5016e 0x244205bc5150485)) (q (w 0x134507844300b6 0x16cc115817d0162 0x72c20487a080b7 0x19ac25985b5114e) (w 0x1e2c396870d095e 0x2bc3a6811b00b2 0x3140be80650802 0x1dc2057c5b30456))) (q (q (w 0x2e4185872d03a2 0x53c1658065015e 0x1e3c2d9822b018a 0xb7c4aa405b80b6) (w 0x53c0588443015f 0x2f9202dc05b0b66 0x16c083811b82b6 0x43e28b810e8257)) (q (w 0x1fd40a7c2610cb5 0x5be068810b0fee 0x812087c371021d 0x187c084417d86e2) (w 0x1b6101806c8213 0x2aa0e8c5490bc1 0x1d9408241d38d1a 0x2cc31580e48407)))) (q (q (q (w 0x38c4f6808281cb 0xedc05983570052 0x3943bd80e50772 0x2ce1ff8a068053) (w 0x632014c0290231 0x6c57381ff1266 0x562071c0f50bba 0x18bc1bd40e581a2)) (q (w 0x724101838f014e 0x48c021807b05a2 0x11ac39d407b8156 0x5e4165845508de) (w 0x98407282c1038a 0x18e407a85ef0dc6 0x150439a8605020a 0x4661da82ee814f))) (q (q (w 0xae400d81bb0079 0x15a0acc7a3057a 0x424081418d87ae 0xd4416e89548213) (w 0xae415b8108840b 0xadc06e82028213 0x308c3dd422b8576 0x5660ac87bf0456)) (q (w 0x1dd40ac81090f71 0x6dc22f41098e62 0xaf415b87750306 0x2f3a084c1090f7a) (w 0x2bac4c8415980be 0x426084878c836f 0x8ae02f8007030d 0x68a11bc05f022d)))))) (q (q (q (q (q (w 0x14427981b303f2 0x86c164816b1316 0x5e411582370712 0x14003805f01c2) (w 0x2332003c0ff0036 0x5c424181dd0152 0x3840d3805f000e 0x17c528400781fe)) (q (w 0xe240c34007800e 0xb7416f832d0016 0x17c4c581a10592 0x2e02f8117000e) (w 0x45c2b6802f02c5 0xb7408b82c880a3 0x1c264805f00a2 0xb7418e82c880a3))) (q (q (w 0x105c09a80898112 0x1a028c00700a2 0x17c08b81350112 0x2a611b89fd0113) (w 0xbfc0ba8b3d09e9 0x1c02f82c31512 0x2c04484a700a2 0xc1404840078152)) (q (w 0x14619280b88017 0x292044c9a30275 0x11cc12a8b850086 0x42442d85ef087e) (w 0xb8c06a801c8123 0x54c36f40a58596 0x2a63a28bdb0292 0x2e6164822114e9)))) (q (q (q (w 0xba41e0804d000d 0x2e404583bc81c3 0x5a417240b98442 0x262c0038059031e) (w 0x16602f80e10172 0xb32038c47100e1 0x9840e240b98212 0x51c2b486d881c3)) (q (w 0x3fe38f873f17de 0x27602e85150139 0x6a08bc28504f9 0x60c0724135804a) (w 0x1cfc29481fe82c7 0x5ae0ad887a82d3 0x16220bac1090789 0x4242c541878212))) (q (q (w 0x68e08485828343 0x1e22001c1090005 0x4240cf41a78212 0x77608484b6833f) (w 0x2e7a10dc10912ed 0x42411742218212 0x11608480448457 0x4ba056c1090159)) (q (w 0x424061412f8212 0x1ee084807a8187 0x2de07580b70181 0x1612075c11f07a1) (w 0xb745da405380a6 0x101c0e8410992aa 0x47e2c2807f0816 0x2aa08cc11906a1))))) (q (q (q (q (w 0x6ac39d41d18492 0x1fc0e8872d1266 0x47c0848119086a 0xc9c00d858500d6) (w 0x267c17f8a23000a 0x25541938119086a 0xc9c20180050212 0x14c19389551252)) (q (w 0x22cc0bb83a6800b 0x202c3d080f902de 0x1d1406687d90392 0x14e3f4881f079a) (w 0x202c321810b000d 0x14c53b88190676 0xb24181840b0fee 0x1e8424e82611336))) (q (q (w 0x28d4066881f079a 0x5245ed87e90dbe 0x50c2a487030152 0x2a0c46c40538e8a) (w 0x25f40e3407f8676 0x13f431e4109898a 0x34410880c1020a 0x75c3fa40d184c2)) (q (w 0x9f4023827e8233 0x1f5c13086f0823f 0xb44312810482df 0x7462298502838f) (w 0x4ba108c0cb035d 0x2342ee82890372 0x30c11e80f5037a 0xa340de408d80ca)))) (q (q (q (w 0x23603280c3011a 0x140c0d1844f0b39 0x58410f81b50372 0x1ed40a787b6825f) (w 0x8344288492829f 0xf6c1ee85431526 0xcea0d1c435013e 0x16fc17b41b984c2)) (q (w 0x8840da859c841b 0x30c10f808d033e 0x17c019408d80ca 0x19417b80c28067) (w 0x2c2061c7190e0e 0x60c38d800700be 0x30c07a85ef04a6 0x514065870f00ca))) (q (q (w 0x6c0a9801f00ca 0x13ec1ed85868187 0x1c3a061c0c3033f 0x19444880a90456) (w 0x1c7400d87190e0e 0x30c00f819f028a 0xf6c27d40a982a6 0x1c8c13080a88187)) (q (w 0x67c0a2806512ea 0x7c0a980c30286 0x83c0d88b028153 0x50c0a980a917de) (w 0x17840a184788153 0xbdc38f40a98152 0x154c05440c38e4a 0x27d40ff40a98286)))))))) (q (q (q (q (q (q (w 0x29c4242419f847a 0x31412941b18cb6 0x1cfa03fc18300fe 0x21a40de42298452) (w 0xa60148946845f 0x8de03581ab0035 0x78211dc0a506ad 0x6a0f0c123149e)) (q (w 0xb140ef4243835e 0x462111c3d70446 0x2d2066c3cd019a 0x60c27b82550426) (w 0x248418c87f6816b 0x1b3208cc63b0d36 0x374319424785da 0x92e03e870c8493))) (q (q (w 0x1952095c0dd0255 0x1eb2126c43d0342 0x1ffa008c7ed0022 0x8ac3f741a98352) (w 0x9660a9801c84a3 0x89611281dd0bc5 0x27920b3c1671529 0x9642a6425d92ce)) (q (w 0x2f1c37681ad1686 0x97e03580f084b3 0x5d40c382d3084d 0xec01c843b0ca6) (w 0x145c0fb8035006e 0x1edc42d86390c8e 0x1bb45e380f5020a 0x1d3c3d287b50d9a)))) (q (q (q (w 0x10201ac3710f56 0x2cc06d40378966 0xe602f84050312 0x812020c05f017d) (w 0x5e423640b3864a 0x63c00e40bf8492 0x62613d825482eb 0x4fc0e7815315cd)) (q (w 0x73a09fc1050b2a 0x16cc0ef418f8816 0x25520efc405080e 0x2e4c40f41f79496) (w 0x7da102c811102e 0x5cc1ce42638812 0x11ac1b3849500ba 0x5e454680a510de))) (q (q (w 0x18e42c88213170a 0x37408280f70182 0x1fac2ce405d8786 0x12120b9c1150442) (w 0xc744a54265835a 0xb1c208426b86aa 0x31406e817484e3 0x21d417f895c82eb)) (q (w 0x54438742738986 0x9fc109809c84eb 0x3ec0268885114e 0xbc00e405180a2) (w 0x255c0e0409d81ba 0x1ac0a04213809a 0x50616583ab06ae 0xb440e383f50765))))) (q (q (q (q (w 0x1d7c173876c838f 0x12e20b0c16102ca 0xf7c0ea826500d2 0x2242034c0f70b22) (w 0x964366414b8296 0x6b43da87a90bd6 0x52c1ef806903aa 0x96608286390b2a)) (q (w 0x1a92132c23f0869 0x75213bc26517e2 0xf0c1ef8069029e 0x53e082859504ee) (w 0x52c12c80690f49 0x3400d4069829e 0x52e00e80dd001b 0x1a6082859500d2))) (q (q (w 0x131c0a7c4fb066d 0x165403481290032 0x54c0f44069820a 0x966034802e83ab) (w 0x37408285950019 0x96612c800d803a 0x1e2c3cc8bf90035 0x96413cc7930f1e)) (q (w 0x1a62288069000e 0x3140d680af0e15 0x2bc09f801a815f 0x5ba09fc069015f) (w 0x62c0d78ae70ad2 0x5c0ca80030b96 0x10c086824902be 0x3dc05581230b22)))) (q (q (q (w 0xe06e821f0182 0x15a4376809301a1 0x374055806f0d9a 0x7400187a50f6a) (w 0xe0348451027e 0x165400bc14f0731 0x643c581050e1a 0x77c001806f8252)) (q (w 0x3740c7400380d2 0x6c001801d0127 0x404012400380d2 0x1e3c3c5807d0e1a) (w 0xe00d800300d3 0x16540a583dd04ed 0x1e8209fc003020a 0x165c19b812504de))) (q (q (w 0x3d40df86a10c8e 0x1c343c980e9020a 0xc09f878b0252 0x1f4406787128297) (w 0x1c09f8278829f 0x88a09fc4510296 0x26a0a5c04d080e 0x22428a81b3006e)) (q (w 0xa3c02f812b02e2 0x229c442810105c2 0x1c341a083990b6a 0x3f437540378f16) (w 0x1b2c3cd8b73020e 0x9bc2dd819907de 0x1f401b87a100ce 0x6c0a5801d0126)))))) (q (q (q (q (w 0x4fa001c13f0006 0x63c00d4037815e 0xdc00e80dd00cf 0xe001806f027e) (w 0x1e3c01bc5a30269 0x165425084c680df 0x7445d806b020a 0x59a044c00301ba)) (q (w 0x2624031409382da 0x141c180930056 0x7417188bb0112 0xae00180c501ba) (w 0xc044c2e303a5 0x10d40ad82b28127 0x1ac11d83c309f6 0x24c00180ab0137))) (q (q (w 0x1bb2049c01b0056 0xf94035846510ca 0x32c00e80571176 0x2eb435240af81ba) (w 0x4142ca8003015e 0x290c4aa40fd8126 0x1ac07e891f00c6 0xc049802b0156)) (q (w 0x644ef80988057 0x92a049c02b0006 0x16543c580930cd6 0x1e62015c02b020a) (w 0x1c38687a1019e 0x46c3c9807d13ba 0x3d435086470b2e 0x1e2c01580e9020a)))) (w 0x93820e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,127007417696287),(2,14698537099),(3,129208120197234),(4,9187564043223227007144),(5,537327639682967164737387872394),(6,8043744299711010701343),(7,5756032695184392445974),(8,708171223749105185153064624150),(9,139103926280399),(11,708166992065821007653045002269),(12,14563565622),(13,46),(14,1753174),(15,14429650968),(16,10738671646),(17,136904701501641),(18,355810211233259546),(19,10738671702),(20,118761685901513),(21,127001310789663),(22,129208119345182),(23,119861197521010),(24,247723820377620494),(25,1058473471284412530),(26,337594337939219327039181577739691977015312),(27,981828153100206111),(28,5111781310923926682495376069640306),(29,856757880895007686586643243027),(30,58830449360938),(31,34758794277445106273533967),(32,1058472920723660914),(34,168799163856272483143475468774585410043938),(36,128107534729330),(37,1080983764852793371),(38,120410953375858),(39,3357676734178849406998),(40,8458346702737832351681698790342715),(41,138552156323873),(42,139103724822642),(43,127008090284239),(44,1058472920454709362),(45,120410952581174),(46,343045836792525602329555549342773268635679),(47,129208120270962),(48,1558365328307208220),(49,15705333875),(50,442401),(51,986401570239537174),(52,927771213206650911),(54,4169428061659701960721),(55,981897972088569887),(56,13872496541113814548536),(58,50032745603101),(59,3800385095994014294027),(61,2312449737668424247267662166745110),(62,1286198),(63,7261870225915882372859095769604143),(64,127007485730951),(66,1693419988130267192),(67,12766128746953534029850),(68,8523364149775298715670),(69,118211795902578),(70,1282446673161905833061823545805127997584539654),(71,131955220938806),(72,71946777681972486200700469567958466566),(73,8523359562063031820311),(74,120410819158130),(75,120410684416114),(77,614088082847770100095082815503),(78,8043708220336456851479),(79,16174678176),(81,287),(82,8523328116583991533599),(83,963853891261620254),(84,1761313),(85,17594266599438),(86,52174227224088951577941800193437548550),(87,5801385710607451656062147418644503),(88,124259512541298),(89,129208120205519),(90,7261870192064704909931283600498710),(91,63473070155292609173970966),(92,2028456387322359838346022978994186),(93,15436898419),(94,37781108803955435071840278),(95,6288118973741781913952178510684191),(96,30790016974870),(97,9298276037809067155484),(99,544983387359035417),(100,28723617905),(102,614084149226629904365609279513),(103,940939013525403961419945697309),(104,4464630028179209642009),(106,396364600662482975),(107,11437373171306787553299),(109,76171477279255118197964914),(112,544992735422504985),(113,8855491110952751022102),(114,11437526309087280939033),(116,413),(117,119848848039963),(118,37781108803954885181751310),(119,343),(120,409860003831472142),(121,579421829454921940609269997594),(122,432),(123,420),(124,416),(127,1080984317562060833),(129,12322780866295170981919),(130,428),(131,14362542103),(132,132506923425997),(133,517963990832963606),(135,37783396492986990186651673),(139,1414234190802993194),(140,71783423479384008735369059903935291414),(141,1794201),(142,1310809),(143,1414163272303001611),(145,17594266632214),(146,940939013525403965817992208413),(148,10537033782),(149,986350996395646999),(151,503637012683250568798615480422418822086662),(153,4612172457219889520669),(155,11585037196439035723823),(156,1035946675981107400),(157,1288047087694594070),(158,1288047087694594062),(160,86445833446351303824629786),(166,10537345169),(167,63145348291003441873324978191420997691),(168,1286297),(169,14429692049),(172,1058472920723611762),(176,138554169499683),(177,93696215596118192817561625),(180,8855364958479628582934),(181,2039961),(183,9150512885651294593079),(185,4421711386238358975924283461820422),(186,8080367521303252688919),(187,71032915275520298536501362),(190,522480784801194034),(191,1135044010798555251),(194,7600743172038122463310),(195,1823976541990764550),(196,93693927983656080322551830),(198,1121523315238363340),(199,8080601671648692920342),(200,896339319089083022074815307806),(203,103367400792108542871592982),(205,563016481592795165),(206,16980517037),(207,62263922709014175803457558),(208,1841990940500246534),(209,132505581248672),(210,119857236664347),(211,15089702383366206349318),(212,206724829847640),(213,463901001410535438),(214,83566574952471),(215,355810211233259542),(216,6288079354822128305727094372368439),(219,8080619772916675043462),(220,4464621029226359218201),(222,517946946456313882),(223,8043483010116975058958),(224,8486488680436113932402),(225,14905446625006609326090),(226,66527433523256),(227,846782120068754462747490697230),(228,463919145969901590),(229,1711436585125765149),(231,7600761145750876053526),(232,111829918476949987696984103),(234,539806844491995742121731809302),(235,409860003831472150),(236,463901001343385614),(237,131955220938782),(238,14942074387581001416719),(239,127008291610738),(240,7969961763792337756186),(241,136905372786861),(242,563012631691485213),(243,14362968087),(244,65894057876106442438860822),(246,63228026216474),(248,1139543212648153203),(250,67133519155187911042231414372339908647),(251,1135039612953878747),(253,136904768397426),(255,17044175241230),(257,47834259308566),(258,7342856273263960832298133620219951),(259,1121520566325100658),(260,7895891077218414747678),(261,481917599077490714),(262,5030423856781267796783771928715319),(264,2914833287466285522969),(265,8486488680436113522802),(267,981897978665615392),(268,36574286205931623916429337),(269,247605841542286926641138581510),(270,481918149437284378),(272,14351832620417824284678),(274,2312328408058450683973249662074895),(275,1666451723256750181),(276,931007081019907739284209598494),(277,2535581007247792588184223685558303),(278,139104932790386),(279,8043483040905179914295),(280,1139540460714762354),(282,4243161012903637893142),(283,78621994049584),(285,8523328085247910141983),(286,34758794277445106609111062),(287,88514377277463),(288,4243233054552609906714),(289,43432857034774),(290,311),(291,86443509120555472889569302),(292,93695994163116321102151711),(293,442396),(294,34458297014635613919461382),(296,318540519436464545891058730275676124102687),(302,128657491878086),(303,644064778452729887),(305,132506856513755),(306,118750947041303),(308,8633778867209890963487),(309,1058464123824816270),(310,16980304032),(311,16980582545),(312,1139547061341741225),(313,9335169526511544615111),(314,10268131356),(362,4612194957624229470234),(374,10551893412126692392977),(377,117269494126184688160931874),(387,136905372786914),(394,139104395845792),(397,1040451924674601102),(399,8855121769051915231287),(404,9335137998015014060238),(410,9298240006267967348906),(411,927820691699654671),(413,544997684231733304),(422,1504245711217672206),(434,846825948315481241548315213846),(453,702593429921849369),(458,79170139185167),(460,10551803340134145040398),(467,12766281934770598953084),(468,11142315338119445266446),(471,1540279456911474710),(472,1540279456911376406),(500,14564294809),(504,1117010368755138712),(509,190221619118106),(535,8633760840166997958711),(541,194620672491619),(542,194621209395299),(545,15705358563),(560,16980320471),(562,981868287690530839),(569,10551929453568162258958),(576,1121530463809003751),(578,11437499272096421175318),(584,119860592492571),(590,14496800913),(592,1761437),(620,1135039612953886924),(629,648561780943216655),(635,108202661326189092844003375),(637,1769617),(640,131951059656734),(656,1558295504352665629),(670,1035941169831927838),(676,1671321),(680,1139547061341700301),(681,14429716633),(692,14698094737),(696,1080983767000760399),(697,1540347076943732758),(707,1638430),(712,3449143),(714,3514655),(715,3547451),(719,1053962164874338334),(721,119850391560219),(724,13892845710),(727,3514653),(728,1035948325181448397),(729,14698619095),(733,16980582641),(735,37783396492986988307603485),(750,3547439),(752,85772108693537),(754,262466865149147846887761592326),(756,14698619033),(758,1058466323519627468),(759,3547447),(760,113260503113758),(762,7600761203478323535903),(763,11142342353119804121105),(770,1116976276444995614),(775,1646745),(780,1612345298024603689),(784,3514703),(796,3514711),(801,74962034874235885305725080),(803,3514715),(808,284753715308032908034016755737),(813,563016481593032760),(816,131951059656762),(823,1080992561818869790),(830,16711778464),(832,1558295503815794719),(833,1135043453391888414),(835,3449203),(849,16980582617),(850,10552519480644684996630),(857,1035947225669820618),(867,1085496717980852429),(889,91276150149420264703877134),(938,981902372550991895),(949,8671005662968872091855),(958,1711436585461702716),(996,199018785882147),(1007,86446239585456102966550542),(1010,10551893420373029634070),(1047,68727597850684),(1049,28455182449),(1051,14430052512),(1052,1035947767907999771),(1054,1630414672786972770),(1055,16174547089),(1057,1288118009416081462),(1059,3481959),(1060,11437373169657520209951),(1070,11142297321521979711530),(1075,11142315338119512449038),(1076,119857236893723),(1079,12617969311018801094687),(1083,7490080713748104462364),(1090,3416379),(1096,2072776),(1099,85765531099163),(1107,3416445),(1108,87971198894134),(1113,3416411),(1117,127008023109774),(1127,116562125717702),(1136,1053905541636317214),(1140,126454307012635),(1142,111829881506892948957519927),(1146,1035947767102824487),(1158,13651153631026661179442),(1165,13208332681418425950255),(1167,129207314800782),(1170,139103456174248),(1177,1080943078694838302),(1178,3416427),(1186,968389382498779286),(1191,3449191),(1194,1794248),(1199,14564384972),(1202,16711885004),(1203,13893214406),(1210,16711868576),(1212,1117010369090683032),(1223,79168461332495),(1229,1745056),(1234,9298280541962477576307),(1244,138554640253160),(1248,1040449725517127830),(1261,94909975115782900746747951),(1262,2072729),(1267,56628540137502),(1274,113253590360079),(1285,14020088512500852465771),(1294,13651113095330338922551),(1295,1058472370632253645),(1297,16175136929),(1306,16711418013),(1310,118211594018951),(1317,1135039612953878729),(1320,127008761233542),(1322,702640708787593232),(1324,88518269984798),(1335,1666456664482406450),(1344,1085496717980950733),(1352,136904768684185),(1367,139104396075184),(1372,9150666051479267909830),(1373,1085494518957547689),(1377,1117012562408628251),(1378,111829918476942290041921591),(1380,11437499272096421175334),(1381,13355924648408021327914),(1392,129207314800775),(1393,79172421148730),(1394,131955220938810),(1395,113259361722383),(1398,113260167282715),(1402,113257281208337),(1403,98967590600734),(1404,79172421148702),(1408,224308023312483),(1409,14430077088),(1413,127006881923171),(1416,138553096478876),(1426,1558304301049831450),(1441,103367622207080622914215958),(1447,16175128745),(1454,1035941169227751463),(1458,1121528813870399656),(1460,8633778846316015902747),(1464,1135026961186545691),(1465,128646484713515),(1481,109412398870107956040917039),(1484,123617129618052973334986786),(1494,2039965),(1499,1117010365533331514),(1503,16711901344),(1504,16711901329),(1507,16979796113),(1510,981868291314892833),(1511,129207784661199),(1516,6288294709540321106910483858055195),(1533,13208765039629923311714),(1553,129208120172751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261233 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e6403580010035 0x16c02c88bb0f26 0xc22880c50126 0x92a000c78b0056) (w 0x1e2c02cc1230202 0x2660eb87928127 0x11ca000c0010125 0x7400080030136)) (q (w 0x7a049c0a30036 0x15c00fc0cb07be 0xc04980010112 0xf40d08b008113) (w 0x3e449a81bb0f92 0x24c5d688768127 0xc2c1a3810d0202 0x25421b82068127))) (q (q (w 0x1ebc0f7831b007a 0x247c18580930122 0x1ac021807906aa 0x374055812301ea) (w 0xfcc000800308a2 0xf601580890036 0x22ec4e08a3d036d 0x15c0c6804d07ca)) (q (w 0xac001803d003a 0x2eb40d2402b8112 0x7406e8123007b 0x10e01580890002) (w 0x4140558595015d 0xac171835700d6 0xc04480430002 0xe21788108003)))) (q (q (q (w 0xca015c1850fad 0x2a04164847f1576 0x190a019c05f0082 0x17bc08c404382aa) (w 0x1bd41e68261090a 0x1fdc05e871702a2 0x17e18a80dd043e 0x53a00fc01f04c9)) (q (w 0x22645388b3110a 0x2a42048c063060d 0xf0c052409387ca 0x9240bc846d086a) (w 0x3dc2c880630286 0x403280a9003a 0x1ebc50587b680c7 0x102403187b50f62))) (q (q (w 0x1fda031c0e90d42 0x69406187f101e6 0x80c4ee815106e2 0x18e406e82cb06ca) (w 0x194054801d020a 0x6c000806304ba 0x101c2f6843480c7 0x18c00080958286)) (q (w 0x3dc2c880be80c7 0x403280a9003a 0x30c0cd87f48137 0x27740a883710fee) (w 0x18e416583650406 0x3ac04640af820a 0x140c3f88239047a 0x2bc04d843711da))))) (q (q (q (q (w 0x12140af818102f6 0x164406e821f0492 0x7407b8687044e 0x23600080650152) (w 0x26e3d4811d0215 0x19406e8143011a 0x18c00080a9003a 0x8c4aa40638036)) (q (w 0x21a046c0630047 0x4140ff8647007e 0x2345d681a501ba 0x2a400e801b00c6) (w 0x1bb201fc00100ca 0x1b340a4814704ea 0x219c21d812e80c7 0x177407b868703e6))) (q (q (w 0x45c15a408781ea 0x140a046c1f903d6 0x219c043843b0472 0x5ec0d38655011a) (w 0x95c01882490302 0x164434385dd0b2e 0x3d4060812d021a 0x114410f819f01ee)) (q (w 0x7403280dd0286 0x21e01f80010152 0x15a41e180d10dd9 0x194054801d09f6) (w 0x21c3d887a515c6 0xd2057c03f0002 0x2bc3d48b4306c2 0x37422881050c72)))) (q (q (q (w 0x4054801d00ca 0x1ed401f87b10f4a 0x2f040d24035810e 0xd40cf8661146a) (w 0x3740a180870f4a 0x4054801d00ca 0x7d201ac01b007e 0x69c0da81870caa)) (q (w 0x4dc08f827d021a 0x3dc343821f037a 0x6040af80f50b2e 0x8f409686f2807f) (w 0x6c01fc08d007e 0x17742cb82570492 0x3dc07a80c10b22 0x2a400e80dd0286))) (q (q (w 0x42288065043e 0xb2c0bc8b0a810f 0x17740a1803e811b 0x30412b80f50b2e) (w 0x1644124821f01ba 0x194054801d01ee 0x2be08a8234807f 0x2f3407681510e2d)) (q (w 0x16a403580af0fee 0xc5404f83c3041e 0x7406e8143086a 0x2be032821f0152) (w 0x1bb40a2840b0e1d 0x20fc03140bd8236 0xd404380bf8286 0xbcc42440358002)))))) (q (q (q (q (q (w 0x60410d80ad0442 0xea438c819303fa 0x404088803103e6 0x3dc2c880dd025a) (w 0x7407a85970bba 0x942043c1bb0152 0x12c5b880310fd6 0x7406e812d022a)) (q (w 0x8ac3ec40318152 0x5a43f281610f9a 0x4142ca80dd0062 0x812056c0a9003a) (w 0xc21b8b93063e 0x259402e8ab900a6 0xf0c052896707d2 0x6c0a18409086a))) (q (q (w 0x2a400e80f9126a 0x47411d400380ca 0x50c01881ff00d6 0x2a400e806501ba) (w 0x400180130036 0x21c1344003806a 0x374071840b01fe 0x17600d80a9003a)) (q (w 0x5843f2822b16d1 0x3fc2fa81a900a6 0x101c204840b0786 0x1745e084fb0ad2) (w 0x3a4349801b01ba 0x2a400e81050b2a 0x14e001800100ca 0xc405687e50fa1)))) (q (q (q (w 0x74082859501ba 0x69407140318152 0x19406e8bc7083e 0x17600080a9003a) (w 0x21e0d287e50be9 0x14c018805d083e 0x6c08285950006 0x2a400e806501ba)) (q (w 0x25c01c40038002 0x104204816b01b6 0x102c0034039800e 0x13ec4bc81768083) (w 0xe402085e11782 0x50c001800702b2 0xe01a80010152 0x292c1e180a5119d))) (q (q (w 0x50c21a83151336 0x2243e5405380ca 0x22440d283a70fca 0x3e406e860f02a2) (w 0x6c08286470b2a 0x14c1318065003a 0x17600080a90006 0x50c51a80a907e1)) (q (w 0x22420f8a4a8113 0x1654131805d010e 0x37400d8053020a 0x4054801d00ca) (w 0xcc00340538006 0xe01a800300a6 0xd4425a84371079 0x4c05287b714a2))))) (q (q (q (q (w 0x18c21a80810786 0x24d400187af0286 0xce000806501f2 0x1024090877d0f6d) (w 0x21ba029c40b0e1e 0x10d405c83c306d2 0xc4408983590206 0x1f9402987a90076)) (q (w 0x50c00d80330f4a 0x1ebc3a787ab01ba 0x165407486a10006 0x41432386390c42) (w 0x403280a9003a 0x1bb2019c0030f62 0xcc01c80410716 0xc01a80010152))) (q (q (w 0x60008003017e 0x19401f81830491 0x86a001c0a9003a 0x952019c20103fa) (w 0xcd201ac1af16ba 0x6ac0fc82b5053e 0x11940d9825702ae 0x2f6456486d30262)) (q (w 0x69447a806d04aa 0x6c08a88390096 0x3d42ee80f70b22 0xe610f80010176) (w 0xce13d803310b9 0xd43e787cd0fa6 0x6bc0358079123e 0x3ec08881750156)))) (q (q (q (w 0x3d42ee80f70b22 0x2b0c2378092806b 0x5cc21e825b08b6 0x6d41008655049e) (w 0x7640d581a704f6 0x4c406c875508ca 0x20e407b894f0b22 0x4543ac800111ea)) (q (w 0x95403c80328077 0x23d43f5803b0156 0x45408888390096 0x3d42ee80f70b22) (w 0x59412640338002 0x401a80328077 0x9140014033892e 0x6240ec40358036))) (q (q (w 0x11c4133403f8306 0xec2f9845b0c32 0x94c06b821503ba 0x1f3c3a98b5d04aa) (w 0x3dc4a7859102d2 0x1e408285950fca 0x10606e81ff00e6 0xfa001c0030035)) (q (w 0x2a400e80dd025a 0x8cc112813c80a7 0x87409185950142 0x70a02ec1050416) (w 0x6ac02381cd030e 0x34c06c813103b2 0x9a012c01b004a 0x11e06e81ad047e))))))) (q (q (q (q (q (q (w 0x6e437640638f16 0x12840a887b5176e 0x1ac48f86a5175a 0x1e2c3d680630156) (w 0x1b600081050b2a 0x1eb43a784970049 0x1e94121878b0002 0x1b63d8806d004b)) (q (w 0x263a03cc4a10349 0x6409481bf09f6 0x22602381228103 0x2ec5e780810072) (w 0x6e2040c06d0002 0x20e456186f5019a 0x12e09181d70096 0x11c02d85b103cd))) (q (q (w 0xcc091405b8002 0xce00d808100da 0x204036805b00b2 0x5403985e480b3) (w 0x1d42d780a1024e 0x32416a828f01e2 0x1d2c1a3815b1152 0x5603e870d0f36)) (q (w 0x54083825f04d5 0x31402387930b46 0x16400d806d092e 0x540198098802b) (w 0x1c3200ac06d00b2 0x11c00c8129002e 0x54082859500da 0x4ac109801c802f)))) (q (q (q (w 0x2740374033818a 0x400a80170066 0x48c01c85a2802f 0x1b400a801700ce) (w 0x54c03d801c8073 0x69441c84910eb2 0x409181d703d2 0x5400b80670072)) (q (w 0x16c019401580da 0xac03840178002 0x1f4c3e787d702de 0x17b427d80828057) (w 0x14570891f080e 0x1e94108801a8067 0xcc08d878b0dda 0x1e3c05188428073))) (q (q (w 0x46c08381ad1606 0x2ec540803900ce 0xe600a80330002 0xcc01c801700cd) (w 0xe60d28122802f 0x2dc202cc0630942 0x2eb418a87b5021e 0x1ea43c581a502aa)) (q (w 0x16400e8371009e 0x5436385490dda 0x1ea403180010176 0x257c0f0404f802e) (w 0x5c083846500f2 0x17c00e40598a92 0xf403c87f502aa 0xf608a81a50b46))))) (q (q (q (q (w 0x13c01e80590245 0x2ec3638015002e 0x16a201ec0150002 0x55404f81f9046e) (w 0x6942d18839009f 0x22c16440598002 0x41c4af8029128a 0x164091405b818a)) (q (w 0x4242a4805b002e 0x9400ac015007a 0x7c0ea8038804b 0x340128015002e) (w 0xda006c015002e 0x3400a878f002e 0x1245118836801b 0x50c04d40158382))) (q (q (w 0x3200bc0a9003a 0x37404a8017006a 0x3403280a9003a 0xf0c27d86cc802f) (w 0x1ec43d281c906c2 0x19400e80dd0f5a 0xc00fc0010152 0x3400b80f50bde)) (q (w 0x1ea40cb87a48007 0x2bc05f40178f5a 0x2f2012c00d012a 0x5a01bc00d006a) (w 0x9401b803501de 0x7406e80010006 0xe00680650152 0x1ed200bc76b0869)))) (q (q (q (w 0x19f40c186ed01ca 0x17bc00d8a1f0a92 0x740a187ad01ea 0x400680a900ca) (w 0x50402987ec804b 0xc2c1d883af0d02 0x50c21a86b30786 0x194054801d01ba)) (q (w 0x18e432385ef0036 0x5c08280f50b2a 0x3401281430152 0x102c47440258002) (w 0xac1e181c90fca 0x3742b484fb1782 0x4142ca8065003a 0x405480e90d26))) (q (q (w 0x14c205871a806b 0xd457381ff0202 0x7c032801d01ba 0x405480f50bde) (w 0x94006801b003f 0x20fc20585e0806b 0x340a180350236 0xf0c0e48010806b)) (q (w 0x3740a6849d0056 0x3a434981050b2a 0x7fc02089f48023 0x125c04381a501ce) (w 0xc032801d01ba 0x940828595006a 0xe000800d0152 0x15c2008ca350021)))))) (q (q (q (q (q (w 0x7fc41c8491038e 0x50c001801115ce 0xd4032801d01ba 0x2a401281050c72) (w 0xe00d8001001a 0x12440e380530f51 0x7fc31c85ef1072 0x6c573810501ea)) (q (w 0x9401a8003107e 0x7406e80010286 0xe00680650152 0x2ac006c06b0b51) (w 0x64080805c804b 0x11c3a587990e1a 0xc21a802500c6 0x17dc36540198816))) (q (q (w 0x3c023879b16e6 0x1774205801902ba 0x6600d800301ea 0x23a401f81630dd9) (w 0x102c0a0806b13b6 0x21bc16583570812 0xf0c1f4896501aa 0x19421a85b101ba)) (q (w 0x640a180a9003a 0x17bc08286390b2a 0x400180f50b2e 0x11c0c740198036) (w 0x6c03480190036 0x6c00c801f0032 0x101c00589548033 0x3c035815d086a)))) (q (q (q (w 0x2e20580050156 0x10241f883031371 0x46c0d18435177e 0x1c344c78398801f) (w 0x102c0058063008e 0x165400d800f02ba 0x17840018019020a 0xc205800f02ba)) (q (w 0x4f2005c0190236 0x73c57381ad112e 0x6408d883f0036 0x102c00581050b2a) (w 0x2bb41768a54803f 0x9608285950246 0x8fc3c588430f1d 0x165400f815d004a))) (q (q (w 0x2e205800b020a 0x2c0a1883f0bc1 0x2e00c811b0816 0x1ec437681b90f69) (w 0x128402140198f5a 0x2c00fcbad02a2 0x343ef40258006 0x414091859500c6)) (q (w 0x2244c7400d834a 0x48c2ca80630fbe 0x32015c1a5020a 0xaa006c0250016) (w 0x94006802b82ba 0x51437a400d8016 0xcf41fd806107d2 0x35416583530616))))) (q (q (q (q (w 0x1ac0a184350786 0x37400581a503fe 0x414323801d00ca 0x36012800d0152) (w 0x41c1e1804b0031 0x53451a849d003a 0x1f40aa800b02a6 0x37401340198002)) (q (w 0x55403e8025835a 0x7a41238490804f 0x2c00c80270276 0x660828595001a) (w 0x3400580110035 0x2a400e800102aa 0x20e2008c07d0032 0x6c0718ae7007e))) (q (q (w 0x4457280f50bde 0x64054801d01ba 0xc000800b00fa 0x940914011801a) (w 0x2c0088019834a 0x4143238b24804b 0x943cc87930f1e 0x440d2800d0006)) (q (w 0x8fc09140258016 0x34012815d011e 0x960058011034a 0x7fc00d803113e9) (w 0x2a40d2801d01ba 0x6a013c00300ca 0x340138bc7010e 0x7406e81050b2a)))) (q (q (q (w 0x194054800b0022 0x19406e80e3004a 0x69401280a9003a 0x2c001800d0022) (w 0x460aa883e801b 0x85c05581e909d5 0x20e40e38490804b 0x9e054801d025a)) (q (w 0x7fc018cae70035 0x18e40128bcd004e 0x6b4008801f020a 0xc000807d02a2) (w 0x32008c00d0016 0xd3c3594025907e 0x68c21a825d0b52 0x2c0088018804f))) (q (q (w 0x1e4c19b80f08033 0x9c01280190f16 0x4001800b001a 0x7fc41f80308033) (w 0x2a400e806501ba 0xc00080270032 0x2c00881a5001a 0x2c008802a8003)) (q (w 0x20a000c0010286 0xe002891f15c2 0x10e40c180451235 0x3dc4a7873b0322) (w 0x1c9c39c80f9126a 0x2e640d840058376 0xd9c00e843b0caa 0x24340be8503051a)))))))) (q (q (q (q (q (q (w 0x87c2288517105e 0x3dc34380f50bde 0x37c05a82028017 0x13dc03b80d70076) (w 0x17bc24b818305a2 0x3607b894f01ea 0x157439780050e55 0x78c00440058002)) (q (w 0x26048847d03f6 0x145c56481d10109 0xf0c0704011843e 0x44ee84350dc6) (w 0x1d0c39f873b08e2 0x148439b40198002 0x253c03f40258e0a 0x1cac07a80f70bde))) (q (q (w 0xf340e2402b8002 0x1cec238802b003a 0x56c37182610002 0x43a1873f0032) (w 0x24cc57381aa8033 0x161a018c72b0057 0x8b2014c3dd0052 0x21a400e81ed0d46)) (q (w 0x1cdc3978bad0052 0x1b1457a80010812 0x64000873f04de 0x98408d86e28053) (w 0x3a434987430452 0x16cc00b40358002 0xf3400e4037886a 0x984147833b00a2)))) (q (q (q (w 0x56c0aa86e30e0a 0x1cec07c872f006e 0x20dc0e040378002 0x8242b485008073) (w 0x4399873b0e86 0x10cc5fd83ba8077 0x2c40268039086e 0x1d0c01a80370076)) (q (w 0x1cec3a28833108e 0x1b8a01ac0010e7e 0x2b14130801d0aa6 0x834341822902aa) (w 0x1a4c3a187450e5e 0x1cfc07b868701d2 0x79438240378002 0x2c442c340398942))) (q (q (w 0xe405381510077 0xaa01cc7370e8a 0x79400d870502a6 0x1cdc01b80388057) (w 0x43978743006a 0x1a0c50e40358052 0xde397873b11c2 0x102c01ec1cb0e09)) (q (w 0x439787450cde 0x6e201fc0e90d42 0x54421a86e30786 0x1cdc067870502aa) (w 0x1cec3a287430e7a 0x191c000872f0e7e 0x1a8407a8597020a 0xa401a803f01d2))))) (q (q (q (q (w 0x5e4ba8016806b 0xfe39b822f03c9 0x2eb4382828f002e 0x1cec5e08030802f) (w 0x4945d687048083 0x10e02087370e8a 0xac00e800d0035 0x1ccc02087370086)) (q (w 0x324323872f002e 0x1a8407a85970e8a 0x439f873b01d2 0xe0ae8002801b) (w 0x5e382828f007d 0x57400b80030061 0x1cec3a2800d02aa 0xf2001c0010e5e))) (q (q (w 0x1cbc3a2866f175a 0xc07486a10002 0x3601480350007 0x2abc1ab81f9046d) (w 0xa6000873b04e6 0x9c457b89250461 0xa420483290176 0xa6261819d0002)) (q (w 0x16c13089e704a5 0x277400286e30aa2 0x17bc39e87430e76 0xae014800101ea) (w 0x1cec13680210411 0x1cf2010c0010e66 0xba002c001000a 0x56c10480050162)))) (q (q (q (w 0x1d0c01587330042 0xa422180010e76 0x13c2124005801a 0x860d1899b143e) (w 0x55438285bf0071 0x3401987370042 0x1d0c3a2873b0e5e 0x27a010c001000a)) (q (w 0x6c57381ab03f2 0xae000873b107e 0x4400a81e50e6d 0x1b8c104870504c2) (w 0x1a1c015815b02aa 0x3a407b85ef0d26 0x1d0c010873301ea 0x4397873b0e8a))) (q (q (w 0x9a008c005001a 0x11bc0e2400f801e 0x16c400e84d90c0a 0x98406787370162) (w 0x56c0aa86e30e0a 0x1d0c3978443001e 0x1cf43a281050c8e 0x3a435080f50b2e)) (q (w 0x407b8687006e 0x46c0588208801f 0xbc10440218002 0x1cdc067870502a2) (w 0xdc00787330042 0x191c2cb86a10d0e 0x41407a80e901ee 0x1cec3a287430e7a)))))) (q (q (q (q (q (w 0x4422180010e5e 0xea002c005001a 0x5a007ca35177e 0x5543a2872f0066) (w 0x4600085bb001e 0xf7400a89a50271 0x2d439540158b76 0x74083853d0406)) (q (w 0x5c2f7894f002a 0x4439980f501ee 0x1d14007815b02aa 0x16ec000872f0e76) (w 0x255424489b88023 0x1a8438280cf0e6e 0x3a40aa86470b2e 0x1cf4007810501ea))) (q (q (w 0x16ec000872f0e8a 0x34002800f8022 0x7b420f8868800b 0x102439b826d003a) (w 0x36000802d0e5e 0xb4205819b0e09 0x72008c0010e5e 0x54425086e30432)) (q (w 0x1a0c0088737041a 0x1cfc397800d0e8a 0x36000802d0e86 0xb4204819b0e89) (w 0x340aa87050e5e 0x72008c0010e86 0x1b8c130872f0ca2 0x17c200ac0010e86)))) (q (q (q (w 0x1cdc43480151846 0x340ad81550022 0x1cfc3978005005a 0x15cc05b400d8002) (w 0x196c0ef801d020e 0xf0c2f486e304c2 0x420484350e8a 0x43a181050c72)) (q (w 0x277413680a68023 0x54425080a6802b 0x543a280cf0e0a 0x3a435080110e6e) (w 0x41432380f50b2e 0x439787430e7a 0x1d1433781ca8023 0x3a4350872f0812))) (q (q (w 0x400881550e0a 0x29c2308056802b 0x33c3a285f10e86 0x55438280150e6e) (w 0x165c350801102b6 0x41407a80e90c8e 0x1cbc39f800d0e7a 0x2b12006c001000a)) (q (w 0x8c00a40118d06 0x102405981f70166 0x107c0124015800a 0x5a010c1050c8e) (w 0x843a28011175a 0x1cdc611801d06e2 0x3dc34380010e5e 0x1e00a8005000e))))) (q (q (q (q (w 0x1a843238597019d 0x3a408280f50e0a 0x1cdc0098745003e 0x54000872f0e7a) (w 0x62003c005000e 0x7c400640118052 0x40038011005a 0x9840d887348023)) (q (w 0xd9c08d86e3018e 0x87c005890d0e6e 0x17bc3438005005a 0x443a280f501ee) (w 0x1c9c39784970e86 0x1402005c0010e72 0x1c39985bb04de 0xa008c0010016))) (q (q (w 0x2f0457c4003801e 0x56000873f0027 0x1cbc00a8a35002d 0x43a280070e66) (w 0x1cfc52c800b0022 0x5600080070e66 0x120428a8a6f16c9 0xb410f817f002a)) (q (w 0x3dc34380110006 0xe000872f0016 0x2b2c1d4808d0699 0x1cdc2cf83950376) (w 0x1884204883f0036 0x24d407a85dd020a 0x1cbc006800501f2 0x439980030e7a)))) (q (q (w 0x90400d400b800e 0x102443480a700aa 0x1d0c005815502b6 0xc000872f0e7a) (w 0x42c3400b800a 0xc005800d1496 0x40ed4005800a 0x2e002826f000e)) (q (w 0x167c0998a350e09 0x19bc39f80130e6e 0x1ccc39f8a590e8a 0xc00380010e5e) (w 0x22003c0050016 0xc003800f169e 0x872d000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h32 h40 h55 h59 h61 h95 h96 h97 h110 h112 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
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
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4151,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1189,(R u110 Z2311 110),Z3602⟩,⟨Z333,(R (R Z1471 u31 31) u61 61),Z2680,Z3830⟩,⟨Z621,(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61),Z3938⟩,⟨Z934,Z2102,(R (R Z3290 u32 32) u48 48),(R Z4029 u87 87)⟩⟩,⟨⟨Z113,Z1251,(R u110 Z2374 110),Z3686⟩,⟨(R u1 Z420 1),(R Z1551 u93 93),(R (R Z2724 u55 55) u61 61),Z3873⟩,⟨Z674,Z1886,Z2978,Z3958⟩,⟨(R u82 Z997 82),Z2170,Z3375,(R Z4049 u91 91)⟩⟩,⟨⟨Z194,(R u82 Z1322 82),Z2525,Z3735⟩,⟨Z497,(R u34 (R Z1729 u2 2) 34),Z2779,Z3895⟩,⟨(R Z750 u31 31),(R u98 Z1938 98),Z3071,(R Z3978 u79 79)⟩,⟨Z1046,(R (R Z2222 u111 111) u123 123),Z3489,Z4095⟩⟩,⟨⟨Z261,Z1404,Z2623,Z3792⟩,⟨Z542,Z1782,(R u40 Z2871 40),Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2021 40),Z3195,Z4008⟩,⟨(R u82 Z1114 82),Z2257,Z3553,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1223 96),(R u112 (R u110 Z2358 110) 112),Z3632⟩,⟨(R u40 Z372 40),Z1507,Z2690,Z3841⟩,⟨Z627,(R Z1850 u104 104),Z2946,Z3942⟩,⟨Z938,(R Z2112 u97 97),Z3325,(R Z4033 u87 87)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1282 u91 91) u93 93),(R u63 Z2396 63),Z3697⟩,⟨(R u1 Z426 1),(R u96 (R u95 Z1637 95) 96),(R (R Z2747 u119 119) u125 125),Z3877⟩,⟨(R u110 Z717 110),Z1894,Z2992,(R Z3962 u79 79)⟩,⟨(R u82 Z1007 82),Z2183,Z3432,(R Z4055 u93 93)⟩⟩,⟨⟨(R u1 Z212 1),Z1337,(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨Z517,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787,(R Z3900 u87 87)⟩,⟨Z782,(R u40 Z1959 40),(R Z3094 u59 59),(R Z3982 u87 87)⟩,⟨(R (R Z1075 u87 87) u93 93),Z2231,Z3496,Z4103⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1432 96),(R Z2643 u119 119),Z3800⟩,⟨Z574,Z1792,Z2877,(R Z3922 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2065,(R (R Z3201 u46 46) u61 61),Z4013⟩,⟨Z1126,(R u112 Z2262 112),Z3575,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4160,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1231 u87 87),(R u110 Z2363 110),Z3639⟩,⟨(R Z401 u104 104),Z1519,(R Z2696 u114 114),Z3854⟩,⟨Z632,Z1866,(R (R Z2961 u123 123) u125 125),Z3947⟩,⟨Z970,(R u34 Z2125 34),Z3333,(R Z4039 u91 91)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1290 18),(R u63 Z2402 63),Z3716⟩,⟨(R u65 Z446 65),(R u96 Z1646 96),(R (R Z2752 u119 119) u125 125),Z3882⟩,⟨Z735,(R Z1903 u97 97),Z2998,(R Z3967 u79 79)⟩,⟨(R u82 Z1012 82),(R Z2195 u59 59),Z3458,(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1364 u31 31) u59 59),Z2594,Z3769⟩,⟨Z522,Z1763,Z2795,Z3907⟩,⟨(R u112 Z816 112),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3117,(R Z3986 u93 93)⟩,⟨(R u18 Z1083 18),Z2243,Z3524,Z4109⟩⟩,⟨⟨Z310,(R u96 Z1439 96),Z2652,Z3810⟩,⟨Z590,Z1799,(R (R Z2907 u119 119) u128 128),Z3928⟩,⟨(R u82 Z906 82),Z2076,(R u110 Z3222 110),(R (R Z4017 u87 87) u91 91)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2273,Z3582,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4164,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1242,(R u112 (R u110 Z2368 110) 112),Z3665⟩,⟨(R Z405 u104 104),(R u96 Z1538 96),Z2706,Z3861⟩,⟨Z651,Z1877,Z2968,Z3953⟩,⟨(R u18 Z981 18),(R u98 Z2151 98),Z3341,(R Z4045 u91 91)⟩⟩,⟨⟨Z159,(R u18 Z1303 18),Z2499,Z3722⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),Z2762,Z3886⟩,⟨Z746,(R u40 (R u34 Z1917 34) 40),Z3007,(R Z3973 u79 79)⟩,⟨Z1037,Z2211,Z3464,Z4079⟩⟩,⟨⟨(R u65 Z237 65),Z1397,(R (R Z2615 u55 55) u59 59),Z3786⟩,⟨Z529,Z1768,(R Z2804 u114 114),Z3914⟩,⟨(R u112 Z821 112),(R u40 Z2014 40),(R (R Z3122 u123 123) u128 128),Z3997⟩,⟨(R u82 Z1103 82),Z2253,Z3540,Z4113⟩⟩,⟨⟨Z317,Z1455,Z2671,Z3823⟩,⟨Z615,(R u40 (R u34 Z1811 34) 40),Z2912,Z3934⟩,⟨Z917,Z2088,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4023 u87 87)⟩,⟨Z1182,(R (R Z2299 u46 46) u61 61),Z3593,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4153,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1192,(R (R Z2328 u111 111) u125 125),Z3603⟩,⟨(R (R Z347 u79 79) u87 87),(R (R Z1473 u31 31) u61 61),Z2681,Z3833⟩,⟨Z622,(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),Z3939⟩,⟨Z935,Z2103,Z3317,(R Z4030 u87 87)⟩⟩,⟨⟨(R u65 Z115 65),Z1254,(R u110 Z2375 110),Z3689⟩,⟨(R u1 Z421 1),(R u96 (R u95 Z1633 95) 96),(R (R Z2726 u55 55) u61 61),Z3874⟩,⟨(R Z693 u46 46),Z1888,Z2989,Z3959⟩,⟨(R u82 Z998 82),Z2171,Z3395,(R Z4051 u93 93)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),(R (R Z2537 u97 97) u114 114),Z3737⟩,⟨Z498,(R u98 Z1735 98),Z2781,Z3896⟩,⟨Z777,(R u110 (R u98 Z1948 98) 110),Z3085,(R Z3979 u79 79)⟩,⟨Z1048,Z2223,Z3491,Z4097⟩⟩,⟨⟨(R Z270 u2 2),Z1414,Z2630,Z3794⟩,⟨(R (R Z559 u79 79) u91 91),Z1789,Z2872,(R Z3919 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2030 40),(R (R Z3198 u46 46) u61 61),Z4009⟩,⟨(R u82 Z1115 82),Z2258,Z3560,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1225 96),(R u112 (R u110 Z2359 110) 112),Z3633⟩,⟨Z374,Z1508,Z2691,Z3845⟩,⟨Z628,Z1852,Z2947,(R Z3943 u87 87)⟩,⟨Z940,(R Z2115 u97 97),Z3327,(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1283 u91 91) u93 93),(R u63 Z2398 63),Z3701⟩,⟨Z429,(R u96 (R u95 Z1638 95) 96),(R (R Z2748 u119 119) u125 125),Z3879⟩,⟨Z725,Z1898,Z2994,(R (R Z3963 u79 79) u87 87)⟩,⟨(R u82 Z1009 82),Z2185,Z3434,(R Z4057 u93 93)⟩⟩,⟨⟨(R u1 Z213 1),Z1343,(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨Z518,Z1746,Z2788,(R Z3901 u91 91)⟩,⟨Z788,Z1971,(R Z3096 u59 59),(R Z3983 u91 91)⟩,⟨Z1076,Z2232,Z3500,Z4104⟩⟩,⟨⟨Z300,(R u96 Z1433 96),(R (R Z2645 u119 119) u123 123),Z3801⟩,⟨Z586,(R Z1794 u97 97),(R Z2881 u55 55),(R Z3923 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2067,(R (R Z3202 u46 46) u61 61),Z4014⟩,⟨Z1130,(R u112 Z2266 112),Z3577,Z4125⟩⟩⟩,⟨⟨⟨⟨Z88,Z4161,Z88,Z88⟩,Z1235,(R u110 Z2364 110),Z3641⟩,⟨(R Z402 u104 104),Z1520,(R Z2697 u114 114),Z3858⟩,⟨Z633,Z1867,(R (R Z2964 u123 123) u125 125),Z3949⟩,⟨(R u18 Z971 18),(R u34 Z2132 34),Z3335,(R Z4040 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1293 18),(R u112 (R u110 Z2474 110) 112),Z3718⟩,⟨(R u65 Z447 65),(R u96 Z1649 96),Z2753,Z3883⟩,⟨Z739,Z1905,Z3001,(R Z3969 u79 79)⟩,⟨Z1023,(R Z2196 u59 59),Z3460,(R Z4062 u93 93)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1366 u31 31) u59 59),Z2598,Z3773⟩,⟨Z524,Z1764,Z2799,Z3908⟩,⟨(R u112 Z818 112),(R (R Z2006 u104 104) u111 111),(R (R Z3118 u123 123) u128 128),Z3993⟩,⟨(R u18 Z1087 18),(R Z2244 u48 48),Z3525,Z4110⟩⟩,⟨⟨Z314,(R Z1444 u91 91),Z2656,Z3813⟩,⟨Z597,(R u40 (R u34 Z1800 34) 40),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3929⟩,⟨(R u82 Z907 82),Z2077,(R u110 Z3223 110),(R (R Z4018 u87 87) u93 93)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2276,Z3586,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4165,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1245,(R u112 (R u110 Z2369 110) 112),Z3668⟩,⟨(R u1 Z414 1),(R u96 Z1539 96),Z2710,Z3864⟩,⟨Z653,Z1880,Z2969,Z3955⟩,⟨(R u18 Z983 18),(R u110 (R u98 Z2154 98) 110),Z3343,(R Z4046 u91 91)⟩⟩,⟨⟨Z186,(R u18 Z1306 18),Z2511,Z3724⟩,⟨Z460,(R u34 (R u1 Z1668 1) 34),Z2767,Z3889⟩,⟨(R Z747 u31 31),(R u40 (R u34 Z1918 34) 40),(R Z3015 u114 114),(R Z3975 u79 79)⟩,⟨Z1038,(R (R Z2217 u111 111) u123 123),Z3465,Z4081⟩⟩,⟨⟨(R u65 Z238 65),Z1398,(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z530,Z1777,(R Z2805 u114 114),Z3915⟩,⟨(R u112 (R u96 Z822 96) 112),(R u40 Z2015 40),(R Z3123 u128 128),Z3998⟩,⟨(R u82 Z1108 82),(R u112 Z2254 112),Z3542,Z4114⟩⟩,⟨⟨Z318,Z1464,Z2673,Z3826⟩,⟨Z618,(R u40 (R u34 Z1812 34) 40),Z2920,Z3935⟩,⟨Z922,Z2089,(R u63 Z3265 63),(R Z4024 u87 87)⟩,⟨Z1185,(R (R Z2300 u46 46) u61 61),Z3594,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1208 u32 32),(R u112 (R u110 Z2356 110) 112),Z3613⟩,⟨Z353,Z1500,Z2682,Z3835⟩,⟨Z624,(R u98 Z1840 98),(R (R Z2935 u59 59) u61 61),(R Z3940 u79 79)⟩,⟨Z936,Z2106,Z3318,(R Z4031 u87 87)⟩⟩,⟨⟨(R u65 Z117 65),Z1259,(R u110 Z2380 110),Z3690⟩,⟨(R u1 Z423 1),(R u96 (R u95 Z1634 95) 96),Z2732,Z3875⟩,⟨(R Z694 u46 46),Z1892,Z2990,Z3960⟩,⟨(R u82 Z999 82),Z2172,Z3405,(R Z4053 u93 93)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1329 82),(R (R Z2538 u97 97) u114 114),Z3738⟩,⟨Z512,(R u98 Z1736 98),Z2782,(R Z3897 u79 79)⟩,⟨Z778,(R u110 (R u98 Z1949 98) 110),(R Z3092 u59 59),(R Z3980 u79 79)⟩,⟨Z1059,Z2226,Z3493,Z4099⟩⟩,⟨⟨Z287,(R Z1415 u32 32),(R (R Z2641 u119 119) u123 123),Z3795⟩,⟨(R (R Z564 u79 79) u91 91),Z1790,Z2874,Z3920⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u40 Z2032 40) u48 48),(R Z3199 u61 61),Z4010⟩,⟨(R u82 Z1119 82),Z2259,Z3572,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4158,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1226 96),(R u110 Z2361 110),Z3635⟩,⟨Z384,Z1509,Z2692,Z3848⟩,⟨Z630,Z1854,(R (R Z2959 u123 123) u125 125),(R Z3944 u91 91)⟩,⟨Z941,Z2117,Z3328,(R Z4036 u91 91)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1287 u91 91) u93 93),(R u63 Z2399 63),Z3703⟩,⟨(R u65 Z441 65),(R u96 (R u95 Z1640 95) 96),(R Z2749 u119 119),Z3880⟩,⟨Z726,(R Z1900 u97 97),Z2995,(R (R Z3964 u79 79) u91 91)⟩,⟨(R u82 Z1010 82),(R Z2191 u59 59),Z3452,(R Z4059 u93 93)⟩⟩,⟨⟨Z218,Z1355,(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨Z519,Z1751,Z2793,(R Z3902 u93 93)⟩,⟨Z814,(R Z1984 u55 55),Z3111,(R Z3984 u91 91)⟩,⟨(R u18 Z1077 18),Z2233,Z3506,Z4106⟩⟩,⟨⟨Z308,(R u96 Z1437 96),(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨Z587,(R Z1795 u97 97),Z2898,(R Z3924 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2070,(R u110 Z3220 110),Z4015⟩,⟨Z1135,(R u112 Z2267 112),Z3578,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4162,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1236,(R u110 Z2365 110),Z3644⟩,⟨(R Z403 u104 104),(R Z1522 u32 32),(R Z2699 u114 114),Z3859⟩,⟨Z634,Z1874,Z2965,Z3950⟩,⟨(R u18 Z972 18),(R u98 Z2145 98),Z3337,(R Z4042 u91 91)⟩⟩,⟨⟨Z146,(R u18 Z1296 18),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3719⟩,⟨(R u65 Z449 65),(R (R u96 Z1658 96) u128 128),Z2755,Z3884⟩,⟨Z742,(R u40 (R u34 Z1906 34) 40),Z3003,(R Z3970 u79 79)⟩,⟨Z1025,Z2198,Z3462,(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1367 u31 31) u59 59),Z2604,Z3774⟩,⟨Z525,Z1765,(R Z2800 u114 114),Z3912⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z3995⟩,⟨(R u18 Z1089 18),(R u112 Z2250 112),Z3538,Z4111⟩⟩,⟨⟨Z315,Z1452,Z2664,Z3816⟩,⟨Z608,(R u34 Z1802 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3930⟩,⟨(R u82 Z910 82),Z2080,(R (R Z3225 u125 125) u128 128),(R Z4020 u87 87)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2294,Z3589,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4166,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1247,(R u112 (R u110 Z2370 110) 112),Z3670⟩,⟨(R u1 Z415 1),(R u96 Z1541 96),(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨(R (R Z665 u79 79) u93 93),Z1881,Z2971,Z3956⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),Z3363,(R Z4047 u91 91)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1316 82),Z2512,Z3729⟩,⟨Z471,(R u34 (R u1 Z1669 1) 34),Z2768,Z3890⟩,⟨(R Z748 u31 31),(R u110 (R u98 Z1936 98) 110),(R Z3016 u114 114),(R Z3976 u79 79)⟩,⟨Z1039,(R (R Z2219 u111 111) u123 123),Z3467,Z4091⟩⟩,⟨⟨(R u65 Z239 65),Z1402,(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨Z531,Z1778,Z2859,Z3916⟩,⟨(R u112 (R u96 Z823 96) 112),(R u40 Z2017 40),Z3177,Z4006⟩,⟨(R u82 Z1109 82),(R u112 Z2255 112),Z3543,Z4116⟩⟩,⟨⟨Z320,(R (R Z1469 u31 31) u61 61),Z2678,Z3827⟩,⟨Z619,(R u98 Z1827 98),Z2922,Z3936⟩,⟨Z924,Z2093,(R u63 Z3266 63),(R Z4026 u87 87)⟩,⟨Z1186,(R Z2302 u61 61),Z3595,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1222 96),(R u112 (R u110 Z2357 110) 112),Z3620⟩,⟨(R u40 Z366 40),Z1506,Z2683,Z3837⟩,⟨Z626,(R u98 Z1841 98),(R (R Z2938 u59 59) u61 61),Z3941⟩,⟨Z937,Z2109,Z3319,(R Z4032 u87 87)⟩⟩,⟨⟨(R u65 Z118 65),Z1260,(R u63 Z2394 63),Z3691⟩,⟨(R u1 Z424 1),(R u96 (R u95 Z1635 95) 96),Z2736,Z3876⟩,⟨(R Z695 u46 46),Z1893,Z2991,(R Z3961 u79 79)⟩,⟨(R u82 Z1000 82),Z2177,Z3410,(R Z4054 u93 93)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),(R (R Z2539 u97 97) u114 114),Z3739⟩,⟨Z513,(R u98 Z1739 98),Z2783,Z3899⟩,⟨Z779,Z1958,(R Z3093 u59 59),(R Z3981 u87 87)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2227,Z3495,Z4101⟩⟩,⟨⟨(R Z295 u66 66),(R Z1420 u32 32),(R (R Z2642 u119 119) u123 123),Z3799⟩,⟨Z565,Z1791,(R u40 Z2876 40),Z3921⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,(R (R Z3200 u46 46) u61 61),Z4011⟩,⟨(R u82 Z1120 82),(R u112 Z2261 112),Z3574,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4159,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1228 96),(R u110 Z2362 110),Z3637⟩,⟨Z387,Z1510,Z2693,Z3849⟩,⟨Z631,Z1862,(R (R Z2960 u123 123) u125 125),(R Z3945 u93 93)⟩,⟨(R (R Z964 u87 87) u91 91),(R u34 Z2119 34),Z3331,(R Z4038 u91 91)⟩⟩,⟨⟨(R u65 Z128 65),Z1288,(R u63 Z2401 63),Z3706⟩,⟨(R u65 Z443 65),(R u96 Z1643 96),(R (R Z2750 u119 119) u125 125),Z3881⟩,⟨Z729,(R Z1901 u97 97),Z2997,(R (R Z3965 u79 79) u93 93)⟩,⟨(R u82 Z1011 82),(R Z2193 u59 59),Z3456,(R Z4060 u93 93)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨Z521,Z1752,Z2794,Z3906⟩,⟨(R u96 Z815 96),Z1997,Z3112,(R Z3985 u93 93)⟩,⟨(R u18 Z1082 18),Z2239,Z3508,Z4108⟩⟩,⟨⟨Z309,(R u96 Z1438 96),Z2647,Z3806⟩,⟨Z588,(R Z1796 u97 97),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3926⟩,⟨(R u18 (R Z900 u2 2) 18),Z2074,Z3221,Z4016⟩,⟨Z1141,(R u112 Z2268 112),Z3579,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4163,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1239,(R u112 (R u110 Z2367 110) 112),Z3661⟩,⟨(R Z404 u104 104),(R Z1526 u32 32),Z2700,Z3860⟩,⟨Z638,Z1875,Z2966,Z3951⟩,⟨(R u18 Z974 18),(R u110 (R u98 Z2148 98) 110),Z3339,(R Z4044 u91 91)⟩⟩,⟨⟨Z158,(R u18 Z1299 18),Z2488,Z3721⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),Z2757,Z3885⟩,⟨(R Z745 u31 31),(R u34 Z1911 34),Z3004,(R Z3971 u79 79)⟩,⟨Z1027,Z2200,Z3463,(R Z4064 u93 93)⟩⟩,⟨⟨(R u65 Z233 65),Z1394,Z2610,Z3784⟩,⟨Z528,Z1766,(R Z2802 u114 114),Z3913⟩,⟨(R u96 Z820 96),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3120 u123 123) u128 128),Z3996⟩,⟨(R u18 Z1094 18),Z2252,Z3539,Z4112⟩⟩,⟨⟨Z316,Z1453,Z2665,Z3817⟩,⟨Z614,(R u40 (R u34 Z1810 34) 40),(R (R Z2911 u104 104) u128 128),Z3932⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2083,(R u63 Z3235 63),(R Z4022 u87 87)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2297 u46 46) u61 61),Z3591,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4167,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1248,(R u112 (R u110 Z2371 110) 112),Z3684⟩,⟨(R u1 Z417 1),(R u96 Z1542 96),(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨Z671,Z1882,Z2977,Z3957⟩,⟨Z995,(R u110 (R u98 Z2160 98) 110),Z3366,(R Z4048 u91 91)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1319 82),Z2513,Z3733⟩,⟨Z472,(R u34 Z1720 34),Z2776,Z3891⟩,⟨(R Z749 u31 31),(R u98 Z1937 98),(R Z3017 u114 114),(R Z3977 u79 79)⟩,⟨Z1043,(R (R Z2221 u111 111) u123 123),Z3488,Z4093⟩⟩,⟨⟨Z249,Z1403,(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨Z532,Z1780,Z2870,Z3917⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2018 40),Z3190,Z4007⟩,⟨(R u82 Z1113 82),(R u112 Z2256 112),Z3547,Z4118⟩⟩,⟨⟨Z330,(R (R Z1470 u31 31) u61 61),Z2679,Z3829⟩,⟨Z620,(R u98 Z1828 98),Z2932,Z3937⟩,⟨Z926,Z2096,(R u63 Z3269 63),(R Z4028 u87 87)⟩,⟨Z1188,(R u110 Z2307 110),Z3596,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
