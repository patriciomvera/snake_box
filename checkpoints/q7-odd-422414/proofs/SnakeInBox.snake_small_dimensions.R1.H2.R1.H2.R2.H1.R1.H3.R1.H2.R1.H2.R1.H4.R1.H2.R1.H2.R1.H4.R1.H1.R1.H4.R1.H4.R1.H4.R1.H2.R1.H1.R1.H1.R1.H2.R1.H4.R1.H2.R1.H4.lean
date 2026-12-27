import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3288702989) (lf 14832804051) (lf 3162451)) (node (lf 11745222791) (lf 102266662445218) (lf 123709890928797) (lf 95667175669776)) (node (lf 50029859659795) (lf 68723570860085) (lf 7584194665) (lf 11678277678)) (node (lf 864778000343957648) (lf 598087) (lf 3178773) (lf 119859653066816))) (node (node (lf 4764852231) (lf 3154468879) (lf 53332287348761) (lf 3514795)) (node (lf 5570256915) (lf 12685058197) (lf 1594329250314862626) (lf 10200989720)) (node (lf 102815008776339) (lf 139100906021037) (lf 1666395090623021106) (lf 16107044899)) (node (lf 1384611) (lf 1794251) (lf 3178789) (lf 16107724912))) (node (node (lf 1812062219) (lf 62125695688721) (lf 1558295504352788506) (lf 3244399)) (node (lf 99516339658901) (lf 66524816023607) (lf 1859751) (lf 10469425180)) (node (lf 10478164998020038606860) (lf 175926222979120) (lf 1693419988130267192) (lf 15369355310)) (node (lf 11745419399) (lf 13557612686) (lf 3326259) (lf 14630559834))) (node (node (lf 17043571204107) (lf 106114751733905) (lf 68725718605853) (lf 3424633)) (node (lf 83573018345606) (lf 1414163272303001642) (lf 15168258218) (lf 95668115193886)) (node (lf 10671562897) (lf 1679555) (lf 139104060407996) (lf 983094)) (node (lf 15637749897) (lf 102158438020455122562727954) (lf 3440961) (lf 983141)))) (node (node (node (lf 1597575) (lf 12684992683) (lf 14564368533) (lf 3490135)) (node (lf 3288473609) (lf 3557187605) (lf 139103053717661) (lf 9664225296)) (node (lf 50031738707979) (lf 68723839311925) (lf 7584161841) (lf 12483584058)) (node (lf 1335331) (lf 860233) (lf 3424537) (lf 131954281152576))) (node (node (lf 11208302727) (lf 97318524510351) (lf 66526963769417) (lf 3228003)) (node (lf 14161191059) (lf 31339772796951) (lf 958565) (lf 10201251864)) (node (lf 120409073901723) (lf 139101174472877) (lf 68727329415253) (lf 983075)) (node (lf 1482921) (lf 630859) (lf 3309861) (lf 1597560))) (node (node (lf 5033385995) (lf 62126769446953) (lf 120960977617098) (lf 3482023)) (node (lf 47830836387863) (lf 66524816023605) (lf 1908841) (lf 13087506460)) (node (lf 8117414155484147122316) (lf 1597507) (lf 68727329235005) (lf 138550143057966)) (node (lf 3825541159) (lf 7584096333) (lf 3506487) (lf 14630715482))) (node (node (lf 25840603750407) (lf 7084346957107568115856) (lf 68725718556701) (lf 3187075)) (node (lf 10330573028832560988180) (lf 103916399648939) (lf 13429734148748914294828) (lf 10603749406)) (node (lf 15100797073) (lf 1876169) (lf 3227907) (lf 13087752250)) (node (lf 10994466657705893576714) (lf 1744981) (lf 3178821) (lf 16107061360)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 1540279456911474758) (lf 3440987)) (node (lf 1204243) (lf 4094074901) (lf 9298167940976811278492) (lf 131951059927056)) (node (lf 87421711769739) (lf 68723570745373) (lf 132506990739632) (lf 1335363)) (node (lf 811043) (lf 14564270279) (lf 3391773) (lf 704579))) (node (node (lf 11208417415) (lf 96768768688270) (lf 123709622395033) (lf 3211625)) (node (lf 12013756563) (lf 1396146674501828630) (lf 2007269) (lf 131951596797976)) (node (lf 8043492070650799079562) (lf 7084401006900703232156) (lf 112434676543674628493180980) (lf 11677384750)) (node (lf 1876149) (lf 630797) (lf 3309863) (lf 15033172054))) (node (node (lf 11476787339) (lf 106114751783081) (lf 120410617757850) (lf 3506547)) (node (lf 47832446984211) (lf 66524279021593) (lf 16175145161) (lf 10469810204)) (node (lf 157232243326990) (lf 811075) (lf 1711436585662906428) (lf 1597494)) (node (lf 7046897705) (lf 7584096273) (lf 3391803) (lf 131956428636256))) (node (node (lf 9731956871) (lf 32439284441139) (lf 139103322218715) (lf 3416479)) (node (lf 1269787) (lf 103366643826842) (lf 16980484301) (lf 123155906297886)) (node (lf 15100780697) (lf 1026937276964864194) (lf 3449251) (lf 15369453626)) (node (lf 102816082649227) (lf 5704933397) (lf 3342661) (lf 16912449650)))) (node (node (node (lf 2617319431) (lf 3288719403) (lf 1777753) (lf 3375457)) (node (lf 1812127763) (lf 12148170901) (lf 6510321753) (lf 85772107743256)) (node (lf 120407060603027) (lf 139101174472891) (lf 64329148424243) (lf 14630469667)) (node (lf 1859747) (lf 1663051) (lf 3440927) (lf 15033172035))) (node (node (lf 40133852274697) (lf 35737416622125) (lf 51133398212635) (lf 3309933)) (node (lf 1220629) (lf 35737953558581) (lf 1908935) (lf 86871887822876)) (node (lf 1286173) (lf 35738222010417) (lf 138554908639412) (lf 11677646894)) (node (lf 30239724199943) (lf 15906480331) (lf 3359023) (lf 933974))) (node (node (lf 15944059559947) (lf 132504104607919) (lf 68725987057755) (lf 3342709)) (node (lf 47832446984199) (lf 101716906541208) (lf 15906463915) (lf 10469965852)) (node (lf 10671595673) (lf 1859779) (lf 139104127525053) (lf 827446)) (node (lf 12416589993) (lf 63227757764691) (lf 3522875) (lf 16107044965))) (node (node (lf 10671480971) (lf 92484965266054652776169490) (lf 139103053766861) (lf 83572547584016)) (node (lf 32437539397643) (lf 35738222026805) (lf 9298240007367613317292) (lf 10604134430)) (node (lf 12953264273) (lf 13490512007) (lf 3383707) (lf 138550948364346)) (node (lf 6862972516324592599178) (lf 7852499029) (lf 3162443) (lf 6862972516324592599178))))) (node (node (node (node (lf 1138823) (lf 7315267629) (lf 16443416787) (lf 3359063)) (node (lf 11745353871) (lf 98968060313746) (lf 139103322218701) (lf 9664118800)) (node (lf 32437673615371) (lf 33539064438813) (lf 925805) (lf 442403)) (node (lf 1008893188419813520) (lf 5973286983) (lf 3277077) (lf 123158187999296))) (node (node (lf 2617434119) (lf 3154436111) (lf 66526426882121) (lf 3539297)) (node (lf 5570453523) (lf 16443220149) (lf 827491) (lf 102264782405656)) (node (lf 120407194820755) (lf 139100906021021) (lf 2007157) (lf 16107462768)) (node (lf 1417379) (lf 14698504331) (lf 3195173) (lf 933955))) (node (node (lf 2885804043) (lf 35737416605713) (lf 121510733439179) (lf 3285391)) (node (lf 1237015) (lf 66524279136297) (lf 15235342503) (lf 102265050841116)) (node (lf 12684861595) (lf 12953559217) (lf 1693419988130136120) (lf 131953073193006)) (node (lf 783718705347707014) (lf 1654926) (lf 3359031) (lf 15369715802))) (node (node (lf 17043571204103) (lf 132504104607913) (lf 68725987057749) (lf 3449251)) (node (lf 86871620378758) (lf 1414163272303001626) (lf 1941613) (lf 10603642910)) (node (lf 12953313433) (lf 1745091) (lf 3162371) (lf 16912449590)) (node (lf 1400875) (lf 120410819158163) (lf 3506497) (lf 1876088)))) (node (node (node (lf 1204363) (lf 15906218155) (lf 16443482325) (lf 3539287)) (node (lf 10035244958226898321416) (lf 7852171315) (lf 139103053652125) (lf 9664380944)) (node (lf 85231410240267290920763402) (lf 68723839311917) (lf 925745) (lf 12885426211)) (node (lf 319523) (lf 598025) (lf 3490073) (lf 12885835840))) (node (node (lf 10134610055) (lf 97318524477583) (lf 66526963769369) (lf 3309923)) (node (lf 10403111059) (lf 31339772698647) (lf 1876195) (lf 119856968712216)) (node (lf 120409073868947) (lf 139101174472861) (lf 68727329415221) (lf 1335416)) (node (lf 1876137) (lf 6241755211) (lf 3326245) (lf 16912449603))) (node (node (lf 5033517067) (lf 62126769446929) (lf 120960977617050) (lf 3359091)) (node (lf 47832447000599) (lf 35737953443865) (lf 66528037642313) (lf 10469687324)) (node (lf 1302559) (lf 581699) (lf 68726792364093) (lf 12482723894)) (node (lf 7046766631) (lf 6510190609) (lf 3522871) (lf 138553095848026))) (node (node (lf 9961448974183116652550) (lf 8855234388183685070992) (lf 68725718491165) (lf 3219847)) (node (lf 10330573028832560988168) (lf 102816351084699) (lf 16980517101) (lf 13087522846)) (node (lf 15101075615) (lf 1745101) (lf 3293443) (lf 12482953274)) (node (lf 102816082665643) (lf 5973385299) (lf 3195205) (lf 16107110512)))) (node (node (node (lf 1597587) (lf 15906218125) (lf 1540279456911474710) (lf 3490139)) (node (lf 1543675923) (lf 7852236853) (lf 9298154428528259072156) (lf 9664610320)) (node (lf 102815008792731) (lf 106115557187765) (lf 16175169712) (lf 1597603)) (node (lf 1368227) (lf 15638012103) (lf 3490077) (lf 1597526))) (node (node (lf 13355901063) (lf 96768768655502) (lf 123159866671304) (lf 3309929)) (node (lf 14161240211) (lf 1396146674501730326) (lf 1908963) (lf 10201481240)) (node (lf 8043618172539944263826) (lf 9298010295745849426076) (lf 112434676557187076642734132) (lf 105564793733166)) (node (lf 1026919682631073954) (lf 7315628109) (lf 3326247) (lf 827478))) (node (node (lf 13624270987) (lf 97318524493969) (lf 1810525) (lf 3539315)) (node (lf 30238650327047) (lf 94298575369917379513745432) (lf 16175145129) (lf 15369207836)) (node (lf 1288046537603203086) (lf 1630403) (lf 1711436585126035516) (lf 704566)) (node (lf 11879653543) (lf 1513271053890715720) (lf 3440955) (lf 15033319520))) (node (node (lf 10671497359) (lf 32439284424723) (lf 123709890977949) (lf 3441021)) (node (lf 32437673631771) (lf 103366643761306) (lf 16980484269) (lf 10604027934)) (node (lf 12953297041) (lf 1630279) (lf 3482023) (lf 131953878499386)) (node (lf 12550791339) (lf 6241853525) (lf 3162439) (lf 16912449656)))) (node (node (node (lf 4764803079) (lf 3288719399) (lf 53332287348821) (lf 3408225)) (node (lf 3422740499) (lf 16443154611) (lf 193520556802136) (lf 86871619387416)) (node (lf 102814874558603) (lf 103916399665309) (lf 1666395641519816786) (lf 14631067738)) (node (lf 368681) (lf 1486229663507824650) (lf 3473695) (lf 15033983072))) (node (node (lf 900812294115631238) (lf 35737416622121) (lf 1558296054712647754) (lf 3342701)) (node (lf 10182981059645284720658) (lf 66524279136309) (lf 1908903) (lf 10469269532)) (node (lf 51129237069845) (lf 1441187618913452080) (lf 134705476960436) (lf 119858445107246)) (node (lf 10846892702916925472774) (lf 15906611405) (lf 3457327) (lf 983126))) (node (node (lf 24740957921293) (lf 132503030849681) (lf 53332555816989) (lf 3252619)) (node (lf 87421443301523) (lf 1531963) (lf 15839543498) (lf 138548935098396)) (node (lf 10671595665) (lf 630857) (lf 139104597410012) (lf 1876022)) (node (lf 11879653513) (lf 63228026200147) (lf 3350935) (lf 16108003440))) (node (node (lf 11745222795) (lf 92487031301390908245950482) (lf 121510733389981) (lf 85771570872336)) (node (lf 50029725442059) (lf 35738222026797) (lf 925743) (lf 10604183582)) (node (lf 15100747921) (lf 13490512007) (lf 3391755) (lf 12885450816)) (node (lf 4094009387) (lf 6241820693) (lf 3342667) (lf 4094009387))))) (node (node (node (node (lf 1204359) (lf 7315365933) (lf 14832836821) (lf 3408215)) (node (lf 6420178585566483398790) (lf 1482805) (lf 123709890863261) (lf 102264245534736)) (node (lf 50029859659787) (lf 68723570860077) (lf 7584194609) (lf 1335350)) (node (lf 1008911880251736208) (lf 7047028807) (lf 3326229) (lf 12885729344))) (node (node (lf 4764917767) (lf 11142049619144025096206) (lf 66526426882073) (lf 3162467)) (node (lf 10403094675) (lf 9002857885867424759956) (lf 860261) (lf 105563317338136)) (node (lf 102815008776331) (lf 139101174472885) (lf 68727597867123) (lf 933923)) (node (lf 1482915) (lf 1663115) (lf 3227941) (lf 1597554))) (node (node (lf 5033287691) (lf 62126769446957) (lf 121510733373595) (lf 3309935)) (node (lf 17044108140563) (lf 66524279136281) (lf 1630375) (lf 105563585773596)) (node (lf 14832345243) (lf 12953526449) (lf 1693419987324829752) (lf 11677876270)) (node (lf 1384489) (lf 1622158) (lf 3408183) (lf 131956025983066))) (node (node (lf 25840603766799) (lf 132503030800529) (lf 68725987057741) (lf 3506553)) (node (lf 1253401) (lf 1414163272302936090) (lf 68727060930637) (lf 102265185058846)) (node (lf 15100797081) (lf 1679561) (lf 3187075) (lf 105565599039546)) (node (lf 32438747504683) (lf 116562394103954) (lf 3522881) (lf 16912449637)))) (node (node (node (lf 1335435) (lf 12685025453) (lf 9003002018649834406036) (lf 3359067)) (node (lf 11879456911) (lf 4094107701) (lf 8265136760400524181660) (lf 119856431841296)) (node (lf 85232590957988797898440714) (lf 68723839311901) (lf 132507057856689) (lf 12886237248)) (node (lf 352291) (lf 7047159881) (lf 3522841) (lf 12885884992))) (node (node (lf 11208351879) (lf 96768768688294) (lf 66526426767385) (lf 3342691)) (node (lf 12013723795) (lf 11437233557518980268054) (lf 1908965) (lf 123155503644696)) (node (lf 120409073868939) (lf 139100905971869) (lf 68727597867093) (lf 16912449571)) (node (lf 1482925) (lf 761933) (lf 3162407) (lf 16913031292))) (node (node (lf 80396297311661228071944203) (lf 106114751783085) (lf 120960977551514) (lf 3391859)) (node (lf 30238650327059) (lf 66524816023593) (lf 66528037642281) (lf 119857237147676)) (node (lf 157232243359766) (lf 614467) (lf 1711436585663037532) (lf 12885426230)) (node (lf 3825606697) (lf 7584096329) (lf 3211577) (lf 15033213024))) (node (node (lf 9731956875) (lf 8855301943827363070096) (lf 123709890978005) (lf 3375485)) (node (lf 10330573028832560971784) (lf 846779546229620890) (lf 16175177933) (lf 10603905054)) (node (lf 10537345169) (lf 1876173) (lf 3326211) (lf 119859250413626)) (node (lf 11745468587) (lf 6241820755) (lf 3260741) (lf 138554572243056)))) (node (node (node (lf 873787397950750854) (lf 1433647) (lf 1540279456911376406) (lf 3539291)) (node (lf 1812111379) (lf 12416622771) (lf 9298167940976408625308) (lf 9664659472)) (node (lf 120407194837147) (lf 106115557187757) (lf 16175136944) (lf 704547)) (node (lf 1400995) (lf 15638143177) (lf 3359007) (lf 14630469699))) (node (node (lf 13356032135) (lf 96218677297294) (lf 119311240331416) (lf 3342697)) (node (lf 14161436819) (lf 1396146124410372118) (lf 15638225095) (lf 10201530392)) (node (lf 8043618172539944263818) (lf 9298023808193998979228) (lf 139104664330421) (lf 11677491246)) (node (lf 1368103) (lf 7315496973) (lf 3309867) (lf 1876054))) (node (node (lf 11476885643) (lf 132503030849705) (lf 53332555817045) (lf 3178869)) (node (lf 47830836371463) (lf 106115288703129) (lf 15906660555) (lf 131951865233436)) (node (lf 10671579279) (lf 1663171) (lf 139104664527069) (lf 14630469686)) (node (lf 12416524455) (lf 1513271052548505616) (lf 3473723) (lf 15033368672))) (node (node (lf 11745239183) (lf 63225878470707) (lf 139103053766869) (lf 3539325)) (node (lf 50029859676187) (lf 102816283967642) (lf 139104396091597) (lf 15369224222)) (node (lf 15100780689) (lf 1468213065706651654) (lf 3514795) (lf 12483182650)) (node (lf 11745452171) (lf 7852466261) (lf 3211591) (lf 11745452171)))) (node (node (node (lf 1543626759) (lf 3288719375) (lf 53332287348809) (lf 3440993)) (node (lf 5570224147) (lf 12685090997) (lf 15101296856) (lf 10200834072)) (node (lf 120407060603019) (lf 139100906021045) (lf 1666395641519816754) (lf 15033172003)) (node (lf 434217) (lf 1679563) (lf 3490079) (lf 1876163))) (node (node (lf 1006739467) (lf 35737416622097) (lf 1558296054712647706) (lf 3162479)) (node (lf 10182981059645553156114) (lf 35737953558569) (lf 15637995687) (lf 10940022812)) (node (lf 51131384569877) (lf 175926223011896) (lf 66528305946681) (lf 123156980039726)) (node (lf 10846928731713944436742) (lf 13624729743) (lf 3162419) (lf 16912449622))) (node (node (lf 42333143965709) (lf 132504104607917) (lf 68725718605901) (lf 3375481)) (node (lf 87421443301511) (lf 33539064487979) (lf 15839543466) (lf 10603487262)) (node (lf 12953313437) (lf 696393) (lf 139104597409980) (lf 16107044918)) (node (lf 15637815465) (lf 63228026216531) (lf 3375425) (lf 933989))) (node (node (lf 96217938911367) (lf 92487031319405306755432466) (lf 139103053766813) (lf 86871082516496)) (node (lf 50031738724379) (lf 35738222026781) (lf 24562761774) (lf 138549069316126)) (node (lf 15101075609) (lf 1630343) (lf 3244303) (lf 13087801408)) (node (lf 3020251149) (lf 7852433429) (lf 3211601) (lf 3020251149))))) (node (node (node (node (lf 1335431) (lf 11879686315) (lf 16443449557) (lf 3424599)) (node (lf 3288473613) (lf 3825639475) (lf 139103322218653) (lf 105562780467216)) (node (lf 50031738740763) (lf 68723570860061) (lf 925801) (lf 12482723875)) (node (lf 1008911880117485712) (lf 729161) (lf 3375385) (lf 15369502784))) (node (node (lf 4765048839) (lf 97318524510375) (lf 66526963769429) (lf 3195235)) (node (lf 12013707411) (lf 31339772796967) (lf 893029) (lf 10201096216)) (node (lf 120407194820747) (lf 106115557073053) (lf 66528306159701) (lf 1335410)) (node (lf 1417385) (lf 14698504331) (lf 3260709) (lf 983107))) (node (node (lf 2885902347) (lf 35737416572945) (lf 120410684874907) (lf 3342703)) (node (lf 30238650343447) (lf 35737953542169) (lf 127558517047462) (lf 10469531676)) (node (lf 14832607389) (lf 106115490054320) (lf 2072701) (lf 11677925422)) (node (lf 3288670247) (lf 13557612686) (lf 3424567) (lf 14630666330))) (node (node (lf 25840603750411) (lf 132504104607889) (lf 68725987057693) (lf 3539321)) (node (lf 48932092846103) (lf 1414162721943142426) (lf 68726792233005) (lf 105563719991326)) (node (lf 12953313425) (lf 1745097) (lf 3195139) (lf 12482797626)) (node (lf 32438747488267) (lf 119860928987282) (lf 3547567) (lf 16913309820)))) (node (node (node (lf 1597579) (lf 15906250925) (lf 48934106587159) (lf 3391835)) (node (lf 11879456905) (lf 7852204085) (lf 9298167940976811344028) (lf 123154966773776)) (node (lf 87421711769747) (lf 68723570810909) (lf 16175169768) (lf 1597475)) (node (lf 417827) (lf 7047028745) (lf 3244315) (lf 138551351017536))) (node (node (lf 13355835527) (lf 792729753094504590) (lf 123709622493337) (lf 3178857)) (node (lf 14161207443) (lf 1396146674501828646) (lf 1941733) (lf 15369175064)) (node (lf 6862900449933387776138) (lf 139100905906333) (lf 112434528969722038816768052) (lf 16912769148)) (node (lf 1876141) (lf 893005) (lf 3211559) (lf 14630469718))) (node (node (lf 10403045515) (lf 132503030849709) (lf 990912328639266970) (lf 3424627)) (node (lf 47830836371475) (lf 66524816023577) (lf 13282160193960214593576) (lf 123155772080156)) (node (lf 157232243359758) (lf 680003) (lf 1711436585663037500) (lf 548918)) (node (lf 7046832169) (lf 6510157841) (lf 3359035) (lf 15369764960))) (node (node (lf 96216999387271) (lf 1466419) (lf 123709890977997) (lf 3391869)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 16175177901) (lf 119857371365406)) (node (lf 12953297049) (lf 1876181) (lf 3350935) (lf 123157785346106)) (node (lf 12550774955) (lf 7852433491) (lf 3293509) (lf 983154)))) (node (node (node (lf 1006706695) (lf 26941189349415) (lf 1540278906820018198) (lf 3318163)) (node (lf 3422724115) (lf 12685058227) (lf 1843297) (lf 138548129792016)) (node (lf 102814874558611) (lf 106115557187741) (lf 132506990739632) (lf 1335382)) (node (lf 1466531) (lf 15638012041) (lf 3408159) (lf 14631329882))) (node (node (lf 22541666230281) (lf 1450033) (lf 1794139) (lf 3244397)) (node (lf 7748434236364146507923) (lf 1515577) (lf 15638225063) (lf 138548666662936)) (node (lf 8043618171440365453450) (lf 1581121) (lf 138554908639444) (lf 13087653934)) (node (lf 30239724216359) (lf 14832738507) (lf 3326251) (lf 16107044950))) (node (node (lf 13624369291) (lf 106114751783057) (lf 53332555817037) (lf 3309941)) (node (lf 47832447049751) (lf 106115288604825) (lf 15906660523) (lf 10469916700)) (node (lf 87421510402190) (lf 1728707) (lf 139104664527037) (lf 15033172022)) (node (lf 11342766217) (lf 1728595) (lf 3506491) (lf 138553498501216))) (node (node (lf 96217938911371) (lf 63225610002451) (lf 121510733455517) (lf 3383707)) (node (lf 32437539397651) (lf 1548349) (lf 139104396091565) (lf 131951999451166)) (node (lf 15101075613) (lf 1646791) (lf 3547567) (lf 12483231802)) (node (lf 12550758539) (lf 5973385237) (lf 3342663) (lf 12550758539)))) (node (node (node (lf 2617368583) (lf 3154468903) (lf 66526963769431) (lf 3490145)) (node (lf 3422773267) (lf 16443187381) (lf 1859683) (lf 95667712540696)) (node (lf 120409073885339) (lf 103916399599773) (lf 1666395641519685682) (lf 15033720928)) (node (lf 10773348927599370633250) (lf 14698520779) (lf 3522847) (lf 16107044931))) (node (node (lf 2885787659) (lf 62126769446959) (lf 1558296054712582170) (lf 3211631)) (node (lf 99516071190675) (lf 35737953558553) (lf 1859783) (lf 95667980976156)) (node (lf 10478164998020038606868) (lf 175926223011888) (lf 1693419988130267224) (lf 11677769774)) (node (lf 11745435815) (lf 1654982) (lf 3309875) (lf 123159932829786))) (node (node (lf 1171471) (lf 132503030833297) (lf 51133398229021) (lf 3408249)) (node (lf 86871620378770) (lf 33539064487963) (lf 15839346858) (lf 10940039198)) (node (lf 15100797085) (lf 11953940565911115726914) (lf 139104597278908) (lf 933942)) (node (lf 15637881001) (lf 102157552558725185994768402) (lf 3408193) (lf 1876082))) (node (node (lf 10671480967) (lf 102816485367955) (lf 139103322218709) (lf 9663963152)) (node (lf 32437673615379) (lf 68723839311931) (lf 1974385) (lf 11677319203)) (node (lf 15101075601) (lf 1646665) (lf 3457297) (lf 12885606464)) (node (lf 7315234859) (lf 14564368595) (lf 3293521) (lf 7315234859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x906120824b0e65 0x904340823f0d0d 0x165633b85948483 0x1fd60a686818bba) (w 0x17723fbc0510785 0x10ac35847f98cee 0x5323fdc7eb0fa2 0x14404247fd820e)) (q (w 0x1ffe03a83c280a3 0x178a2f2c5770bc9 0x20062ce83410aea 0x1784401c6630cc1) (w 0xd04403c541100b 0x150c2bb86669013 0x19dc2dc480b8b3e 0x2036331861c8b73))) (q (q (w 0x165430c46618cc2 0x204633b865c901f 0x173a409c6770c31 0xf4433e45cf8cee) (w 0x17bc30b85a8902b 0xd0240bc35f033e 0x170a40cc543100a 0xe8422448119022)) (q (w 0xd541ac84da9037 0x207e1b983be903b 0xf0a410c04f0785 0x15dc2cf4823873a) (w 0x20960f982348b3f 0x209e3e2845b0da9 0x1b52414c0d70ff9 0xdcc1e2482b85fa)))) (q (q (q (w 0x20be09082f0905b 0x16f2418c107029d 0xb0415745bd8cd2 0x20d617f833a9067) (w 0x177241bc0c702a1 0x20ee17088398b9e 0x1e0a41ec59902a1 0x1e3a41fc16f02e2)) (q (w 0x21063c0878308e2 0x1b32421c4eb0a1d 0x1a040a848458742 0xb540d94847867e) (w 0x160c32185ec9093 0x19bc338861a9097 0x1e4c38b8014909b 0x21460418730909f))) (q (q (w 0x187a429c5790cd9 0x21562f1861f8c42 0xacc2b8c5710b8d 0x19bc33885de90af) (w 0x183242dc33f10b3 0x217e30c885d8cee 0x1742430c5750bad 0x218e2cb85d18ce2)) (q (w 0x52430c8610c25 0x19b238dc7970e36 0x1eb400a479790ba 0x1c3400a47ad8e5e) (w 0x1e6c00a470d8efa 0x1c2400a471f8e3e 0x212c05d47098ed2 0x11fc1b840bb86be))))) (q (q (q (q (w 0xb5c424477d8906 0x15ce2b985ba9093 0x4ce09a800b0265 0x4d60078013025d) (w 0x16ee1aa83570891 0x150a425c6770b85 0x212c2ee4865900a 0x1722434c2b310cf)) (q (w 0x12c42ad486b8aea 0x198c303486d895e 0x1054438c59910df 0x21d633b860290e7) (w 0x15c42cc48778cba 0x167443582b490f3 0x1d44382801490f7 0x1d4c16087ba8e0b))) (q (q (w 0x11e41b8487d8efe 0x1d4c20f876088f3 0x19c4337487f8eae 0x15d62ba859c9103) (w 0x1f522cec7f90c05 0x180e3ab87830582 0x1ce418982510365 0x8343b587b50e2e)) (q (w 0x221604182309107 0x1c5e3da87170365 0xbba443c5e906bd 0x1572444c195032e) (w 0x2124445c4af0962 0x1cbc0d948499112 0x13ec3f6472f8fce 0x223627d84ce9113)))) (q (q (q (w 0x15be0cf856f0b55 0xcfa2d5c31905e1 0x4a40ab488f90aa 0x224e0f9822c9123) (w 0x49444ac07702ad 0x22660f984de912f 0xd1a44dc08302ad 0x17442e2489d84b2)) (q (w 0x228615a82e3113f 0x183a451c1230029 0x229e30288a58ce2 0xf7421e48a9887a) (w 0x171c331883c9157 0xefc02980848b8f 0x21cc0a84053878a 0xbfc17e86da907b))) (q (q (w 0x1b5c17e8774915b 0x1afc1868748915f 0x144c105822c9163 0x20040a848b3849e) (w 0x1c0439b8014916b 0x1b3c07a87be8e03 0x22e60f88230916f 0x22ee39c841f0e8d)) (q (w 0x1b3c3eb84610f7d 0x82410884de917b 0x23061be83c4917f 0xb62461c4c90a29) (w 0xd02462c1a7035a 0x198c32748c7847a 0x192a464c5d30c9f 0x232e2ee86778cee)))))) (q (q (q (q (q (w 0xefa466c3d10d19 0xcf2467c35306aa 0x234e2a888d190b2 0x193446ac6710b89) (w 0x236613782ee91af 0x1252429c8530c95 0xd8c2dd8451022a 0xd8e1aa835706c2)) (q (w 0xf1246dc3d10f6d 0xa7417840338066 0x220432f48dd852a 0x238641c82e291bf) (w 0x1684471c6690ac5 0x1502472c19f0002 0x149c2a148e78992 0x23ae215854291d3))) (q (q (w 0x1932476c5250df5 0x19dc32e464d8ce2 0x1ef429287ba91df 0x192c28e48f18f72) (w 0x192e13785798af2 0x138c28748f38bba 0x23b647686fc91eb 0x158e2b285630001)) (q (w 0xad416282750fdd 0x96428a45658566 0x23e601a83c491ef 0xad247dc5250a3d) (w 0x8d247ec2e1113e 0x100424a48ff91f2 0xafc16086b49203 0x241641c82e49207)))) (q (q (q (w 0x241e39882c10e65 0x15422bbc5770bb1 0xb1447545d98a4a 0x242604183c291d7) (w 0x1382485c5cf0cd9 0x1ab202ac05500ae 0x1f5430182c502c6 0x243e1d083c6921b)) (q (w 0xd02488c3a10785 0x13ac26e49138582 0x1584205848c922b 0x24660f98230922f) (w 0x157a48bc9170ab9 0x156a48dc52305ee 0xf4437b491d89d6 0x248616086e6923f))) (q (q (w 0x1482491c8db0d15 0xf44345492584ea 0x11e623a8478924f 0x101c29d49298892) (w 0xcf443382b09257 0x227e44f82e0925b 0xa8c2ad492f8aca 0x83411849318ac2)) (q (w 0x74c11849338412 0x24de13a82e2926b 0x21f416281630d51 0x24ee20183e49273) (w 0x1fa249ec4d10a1d 0x102c2b0493f87a2 0xd541ab84509283 0x180633486009287))))) (q (q (q (q (w 0xd7c1ef89458bd2 0x1f243d488a2928f 0x252626484c69147 0x1a424a5c3190abd) (w 0x8fc4a6c743047a 0x9044a6423f842a 0x253e162878c929b 0x1b124a8c46f06e1)) (q (w 0x6b41364953860e 0x235646a860e92ab 0x150a4a8c46d12a1 0x25662928957884a) (w 0xf1a4adc1f50469 0x238c2f4495d8106 0x2392471c35f0002 0x524afc27104e6))) (q (q (w 0xbdc2b041a18342 0x258e203855a92c3 0x25963d780fd0d95 0x1242447c88f0935) (w 0xefa247c48f06d6 0x11c42af44918742 0x25a6032868292cf 0x203c24d496b8e62)) (q (w 0x25be064814c92db 0x3aa4b8c6710b2d 0xac2168c03705a2 0xf7413a843d11aa) (w 0x25bc43182e491ab 0x171c158497381e6 0x25d6186833c8b8f 0xcf24bbc29b0a75)))) (q (q (q (w 0x4a4178486590ca 0x25ee131851092f3 0x1ff4307c9710c1d 0xe6a4b8c107087e) (w 0xd7c2f486690bf2 0x10c421783708bf3 0x230e11b88c292fb 0x25fe16783410a8a)) (q (w 0x260614d82a305dd 0x10fa4c1c0f30299 0x24d411a498588b2 0x261e02b8820926b) (w 0x217e21e885f0935 0x184c28d86210ca1 0x15b42ed85fa9313 0x18224c5c0010736))) (q (q (w 0x21e4158486b90d6 0x1d224c6c14d10f3 0x203424d498f89d6 0x21c40a846078c0e) (w 0x5324c8c413101b 0x264e06b887390e6 0x1afa4cac42b0935 0x116422d87490646)) (q (w 0x17c62f8835e932f 0x55a2e1c8130b85 0x21642a9481380f2 0x266e03683c29333) (w 0x126a304c6210c11 0x19be33786710c36 0x267631185e512e9 0xefa2e5c5e70b95))))))) (q (q (q (q (q (q (w 0xb8a017c3c3005e 0x106424e499f860e 0x268e06b814c9343 0x17a24d2c3bb0939) (w 0x17a61af86250cd2 0x18744d3c86f0825 0xb140be869e9353 0x1122483c731120e)) (q (w 0x10fa4d5c39f08de 0x17bc1af49ad820e 0x26be167833c8bdf 0x1cca4a2c94506bd) (w 0x188430949b1867e 0x18363fc860c8c27 0x126a3fcc0d70561 0xbdc1a3499d933a))) (q (q (w 0x26d6236881a9367 0xdc24dbc31705e1 0x132429f49b9873a 0x70e0c981c29377) (w 0x14ea29bc4b10a6d 0x65c141453b8962 0x7e60ca81f88507 0xf9a1f2c35707c9)) (q (w 0x12c429c43e786ae 0xa060cb82808a73 0x253227cc4af09f1 0xd5c49d494d866e) (w 0x24ae258892a86af 0x7a249dc4b112ed 0x1294267418d831a 0x133e254853083d3)))) (q (q (q (w 0x14ca1cdc34d0735 0x12a429745318952 0x9f60c7827c8a5f 0x9e213dc18f04f5) (w 0x129c2744279831e 0xf861a783e089d3 0x6f21efc34f07bd 0x62c0dd41bd8316)) (q (w 0xdd61a583748377 0x2232250c1910941 0x1dc4ad4533894a 0x24e649c87ba911b) (w 0x262a451c72b1145 0x15ac0004977869a 0x15b62b680008ad7 0x22b3c5670001))) (q (q (w 0x15ec02640018ad2 0x15a62d0819e809b 0x67a2bdc5a3033d 0x169c0cf45a18b4a) (w 0x67e2d4819e8b47 0xd7a2d2c5eb06bd 0x190427e435f8bda 0x16a631f84fc8b4f)) (q (w 0x13f22f5c64509f9 0x18f427e45ed8c8e 0x1646338859089fb 0x1622026c6710099) (w 0x19242bf45898cc6 0x162e310858a8aff 0x16322c9c6210b25 0x19a4312458d8bce))))) (q (q (q (q (w 0x17ce33485f28bcf 0x13f22d6c6690b59 0x19ac31344fd8cd2 0x159e33585668c43) (w 0x16922bdc66b0af5 0x196c31445a58cd6 0x632d80008c4b 0x168a2d0c65b0b41)) (q (w 0x190c1af45a38c86 0x17fe30b85fe86bf 0x17ba2b5c6170ad5 0x176c2c245ef8c2e) (w 0x16ce2ed85b28b0b 0x17022dbc5db0b6d 0x176c2b645c18bb6 0x64e0c980148adb))) (q (q (w 0x520d2c1a50029 0x62400a41998332 0x6560ca80148313 0x520cbc1970029) (w 0x1c4400a41a38346 0x185e36f80148bb7 0x52313c7270029 0x1af400a46298e46)) (q (w 0x5639580148c7b 0x6ca003c0070365 0x440d9400d801a 0x6ce38981b28023) (w 0x128625183510941 0x66231fc4031275 0x1c3c0c4419986b2 0x176e1a485da8313)))) (q (q (q (w 0x185a0d9c79d0365 0x1e9431346178dd6 0x18a63d086288c4f 0x5231ec6c90c79) (w 0xc6442440158f52 0x190e2e882e28c83 0x65a322c0fd133d 0xcf2323c00d000e)) (q (w 0xb3c4ba464985fa 0x198e307814e8cb7 0x104a2dfc56b0b7d 0x35c334c54310ee) (w 0x165a335c731120e 0x3d44d146438c86 0x1af60a786e08ce3 0x10fa36fc30b0add))) (q (q (w 0x3f4387c5530f2e 0x26ba388c30708c2 0x15b4316471385fe 0xd0440285448e47) (w 0x143c11b84c90e4f 0x1c380472b8a26 0x25ba3cec00d0022 0x1a7c35f87a181ea)) (q (w 0x269a424c17d02ee 0x15824c5c599084a 0xadc4d9499f8632 0x26be271854c934f) (w 0x104a4d9c7970879 0x1094064843d114e 0x14042a049bd87ba 0x1a7c212866a937f)))))) (q (q (q (q (q (w 0x19ae0b5817d0dc2 0x22c44ba88590aa1 0x241c1ee866b0e66 0x120435f84530e72) (w 0x1d24292846d0e76 0x32c334446d88fe 0xdc4236874688ff 0x11b63a287370e82)) (q (w 0x25bc334c60f0879 0x5f4370869f01ea 0x26cc2a8466b82d6 0x10f242cc30701fa) (w 0x154432289b38a32 0x270e340833c9383 0x12724e2c4ef0a25 0x16741a049c788da))) (q (q (w 0x109416780c90826 0x904399869f0dc2 0x5d40bb817102be 0x1a7c07a89bc8b3b) (w 0x27260b4817b0dc2 0x157a4e5c06112ed 0x9d44c649cd8806 0xc3442d8550939f)) (q (w 0x13e242dc52508c2 0x136c27089d18416 0x179432d869e93a7 0x1544120867502f6) (w 0x1ccc230830d10b6 0x3244c5465b8a4a 0x1b841ee88491317 0x21260be869f02d6)))) (q (q (q (w 0x32c20949d58e72 0x2766016819293af 0x1cc223fc2c508fd 0x21d44edc4130196) (w 0x157c17b833d0bba 0x196c3998749059e 0xf742ce86bf13aa 0x10bc20387390d3e)) (q (w 0xdc43a189c70832 0x1d1c23687370e82 0x17bc319459d8e8a 0x1094064899093ab) (w 0xcf448d854293bb 0x182c43a85e50cba 0x13a42f786389237 0x15ec31881e893bf))) (q (q (w 0x1c8e39184a08c63 0x263c292847f0e61 0x212439982cf0e56 0x10bc39c869f07ba) (w 0xdc42ce89c70832 0x1d143a387370e82 0x263e1d0844c8b3b 0x111c4c3802f0e01)) (q (w 0xac428c8542888f 0x278e01d80ee93c3 0x271c1ffc3ff1035 0x1d041b8859d0e76) (w 0x2162236c46d0e6e 0x48c380459d88c2 0xe844e94859824e 0x274e07889a2938f))))) (q (q (q (q (w 0x27024f2c4ef0a21 0x10f24e0c46101fa 0x15824f3c0f508c2 0xa8c29d49e98546) (w 0x26264c4843a8547 0xa8e2ad82a30ac1 0x15822adc7410f39 0x7a23cec453132e)) (q (w 0x122c1b8499783a2 0x12d4287448b8912 0x258e202896293d7 0x15342a8820509d1) (w 0x18de31b84e893db 0x14fc2a684c911e9 0x27be1c9850e91eb 0x133a4f8c2670a29))) (q (q (w 0x27ce29f8545051e 0x104420a809d07c1 0x14fc4cb8542813b 0x146c05183de932f) (w 0xe7c26d43df8a3a 0x19bc2a849f589da 0xcf442a849a93ef 0x17bc31c89ec90ab)) (q (w 0xf7e4a283de8c73 0x251609683a70899 0xbc24f6c5b10375 0xc6417949f9888a) (w 0x26a64d4849a93f7 0xbcc4fec2970505 0x210a500c2f513ff 0x46c1794a03872a)))) (q (q (q (w 0x113405983e4940b 0x11bc1cf89ab140f 0x26bc28749ab86d6 0x136c0f784f8935f) (w 0x7bc1794a0989c2 0x200c47a4a0b862a 0x11dc1b848f59102 0xeec4e8447788f6)) (q (w 0x136a23dc4db09c2 0x281c22449d189da 0x283617f833c940f 0x1582507c2ff067d) (w 0xa0a508c4f30642 0x284e17782f30162 0x2856279832f0ac1 0x11b250bc4c91085))) (q (q (w 0x127250cc36706d6 0xcbc2ad4a1b88a6 0xbfc447455b865a 0x116c50a86be943b) (w 0x31c0a64a1f88a6 0x116433689ae9443 0x288e27b855c935f 0x207a512c39d077d)) (q (w 0xc1c4e04a278732 0x1044513843a9383 0x281a514c87510ba 0x11ee4e3847b06d6) (w 0x25dc2fb835b06e9 0x9402480990ada 0x104c208843b087a 0x3c442c86bc9457)))))))) (q (q (q (q (q (q (q (w 0x17c20883d708a2 0xefc1e1802f06e6 0x216610581f88d7b 0x1c020e3c1c7102d) (w 0x14c2380c07100da 0x205e28d85210516 0x100e20584031035 0x11ea4ebc42113ad)) (q (w 0x11dc226447b8742 0x10440128374945b 0x13c41514a2f8826 0xf745154a3186e2) (w 0x26be4dd89ae9457 0x126c30d88f50c39 0x15341d7863891eb 0x28ce3fb84e08c73))) (q (q (w 0x258c2194a35874a 0x26ba51bc4eb1406 0x10141ff49af8cba 0x28e61bb83be87ff) (w 0x28ee1d083ff0866 0x111a4e8c39d13a1 0xe8440d844d0166 0x1986330849a888f)) (q (w 0x15ba51ec3670919 0x14fa122c2450492 0x140c283854d11be 0xe8435e42498a4a) (w 0x237e28c82b08d7b 0x1cea51fc0d702a1 0x21d442e8a2b0d7a 0x1cd431186190b3e)))) (q (q (q (w 0x22ec39c87450dfe 0xf7451446bd8e7a 0x22ec35e849a8dff 0x21d451546bd8e7a) (w 0x12cc42148bb90ba 0x17bc32b852e9457 0x290e02f83c49483 0xfd614983f51481)) (q (w 0x1532520c3a50785 0xdc21fac55307ea 0x29162758a0312c6 0x291e1b2836b0865) (w 0x144a4bdc4d312f5 0xdcc20a4a4989d6 0x126c45d86189497 0x198e331843c949b))) (q (q (w 0x154a527c3a912ed 0x17bc32b4a518a06 0x2956229844694a7 0x1cf435e84590e76) (w 0xdf41e34a578e92 0x295652a86bc94b3 0x24b617f82751259 0x136c26e83a503f1)) (q (w 0x13ac50f879d14b7 0x221c2f98a2e8f3b 0xbdc19589b0943f 0x142c291855f1363) (w 0x12842f2864d0a36 0x287c2f3860b0c0a 0x1cfc3a183cd110e 0x115422b84530e6a))))) (q (q (q (q (w 0x1cf435e845b0d7e 0x1cec3a2873907ba 0x8dc4d8473f94ae 0x134c32985110bca) (w 0x1584291855b0a36 0x1e74275891d093e 0x116c35f84530e7e 0x1ce41ee873d0d7a)) (q (w 0x156e52b873b0e8a 0xa8e1b584f50545 0x1af439e84990ab5 0x74c0e144f594aa) (w 0xde61bc83c48ab7 0x104235ec3dd0825 0x1494432473f87ba 0xe441ce846c8f3b))) (q (q (w 0x26c627a83c3078a 0x295606483dd1321 0x17c3a284190e72 0x111c34f873b1362) (w 0x12740af81710dc2 0x229c20b49b189ea 0xddc1e24a578876 0x105a52ec4f508da)) (q (w 0x2294437843b144e 0xf740a885970b32 0x1b8439d87390192 0x1a7c52e874500be) (w 0x1214239815f02e2 0x1b8627a89b108a6 0x22c42a885250e8d 0x19ac51487330cda)))) (q (q (q (w 0x13d420c873907ba 0x1afc3a4873b08c2 0x218417248b18dc2 0x1d0c32d87469363) (w 0x1cec23083dd0cd6 0x13d439c86bf0e92 0x8dc42d465b8dc2 0x1ccc32d85130e8e)) (q (w 0x269439c83dd0cd6 0x1184458849d0926 0x1afc27a8a190e76 0x124232dc7490dc2) (w 0x13d2335c46d0722 0x196c27a866b1356 0x1b861bb84908cd7 0x19ac24e846f08da))) (q (q (w 0x11b63a284f50cb6 0x276a237c77d1461 0x212439982cf1236 0x1a7c3a3841908da) (w 0x13d439c83dd0862 0x184443789da8cb7 0xe6432d84530876 0x1ce434f83bf07ba)) (q (w 0x286423784310722 0x13d423687370e82 0x11be39d87450832 0x18542f289070681) (w 0xddc1df83990876 0x21244e487330482 0x1cec3a3873907ba 0x1afc3a2877d08a6)))))) (q (q (q (q (q (w 0x1d04237849d090e 0x1d0c23684f50e6e 0x1df426888428cb7 0x1d04236846f093a) (w 0x11be32d84f50e6e 0x11b42378471088d 0x31c2e3444789ea 0x11be06588d488db)) (q (w 0x10f227ac46713ed 0xf443ab465b81fa 0x1d8c19186c08cd7 0x1a0a34fc45908b6) (w 0x116450e473387a2 0x1d06233899c8e6f 0x1d0e1868467111d 0x1d823a3c4fb10a1))) (q (q (w 0x7cc17a4749859e 0x21460f182309093 0xbd2458c999141d 0x10843a948d583ee) (w 0x266606d86a1120f 0x15b24cec07b0785 0xcf2081c0ff0206 0x1542164c2c90612)) (q (w 0x15b6184833d051e 0x269611c823b0ad1 0x272617f8905141d 0xb1e17c82c70679) (w 0x276e11c823b033d 0xbd24fbc39d0ffd 0x1c1250cc2f3052e 0x28763ad8011001a)))) (q (q (q (w 0x146a514c7470789 0x47c1794a318a4a 0x297e248875494bb 0x1cca530c39108b2) (w 0x13ec39883c500ea 0x29843b18a030eba 0x8ac2ad47338722 0xf243ae402d805a)) (q (w 0x149c3b18a1f1086 0x188425089890a4a 0x18444378a2f0bea 0x28ec3aa83dd0876) (w 0x1d7c3b087530732 0x10643ac874f077e 0x125c1c8839506fe 0x135426345278e66))) (q (q (w 0x1454287802d0ab7 0x29543af4621877e 0x18843ae87470dc6 0x17c1df83a10eaa) (w 0x10c43508753078a 0xe541c885270eae 0xc1c27a43918832 0x149422c88f4872b)) (q (w 0x149e22d885e8863 0x10c2310c0071439 0x1bfc33644318832 0x290c52a47338a9a) (w 0x1184360815f0dc6 0x25f435087530e66 0x1d8c29284310eae 0x1d4427184ed09d6))))) (q (q (q (q (w 0x1d1e3af84190eb6 0x1d5c360815f0dc5 0x110422c8461020a 0x18ac1cc856b0876) (w 0x127c250809b09b6 0x104c28d851f004a 0x1c0c3a783dd0e7e 0x21d442e86770ea6)) (q (w 0x1064292853f0cba 0x1d1c28784c90ebe 0x1df451b47478ec2 0x1d1c3b18a450546) (w 0x1d1e1c8875b0ea2 0x8b247ac02d0789 0x1d1c52f49898976 0x287611484de8e8f))) (q (q (w 0x2774350897d0cd5 0x1a0c3b0875307ba 0x28a402f80750dc6 0xdc41ff8755078a) (w 0x1d7c27d8731144a 0x1d6c1c887470eba 0x7cc17947478ea2 0x149445d89ae943f)) (q (w 0x1d8c3b084590ea6 0x1d7c381874f123a 0x26be27d87309177 0x157a514c07b078d) (w 0xe944ce4a3b852e 0x298629287609487 0xf74302864d0a36 0x1d8c1ff87550e7e)))) (q (q (q (w 0x13b4275875f06e2 0x1d4451a84df093e 0xe941b983910eb6 0x13ec3ae87470ea6) (w 0x1fdc20c8a430e62 0x1c4c3a647f7874a 0x5dc389c7610d42 0x56c341442f885e)) (q (w 0xea42fc86e3079e 0x10f421d81070212 0xfa4217875708b2 0x17941ee87590e9e) (w 0x182c2bb89c10d82 0x1cfc30288a51102 0x4263a383730832 0x27064e884ed13d5))) (q (q (w 0x22a24f5c4bf09b5 0x1b02454c73f07ba 0x1d54399817108c2 0x10d43af847b0a4a) (w 0x1d8c25f87610866 0xdac4f584e309e2 0xe444e08753073a 0x27aa219c7470832)) (q (w 0x1cce22c843b0732 0x150c16781770e99 0x25f43b086a10a4a 0x22941ee87330eae) (w 0x1cfc43a865d0c0a 0xdcc20c83ff0eaa 0xdc44b187630e8e 0x1d443ad83910866))))))) (q (q (q (q (q (q (w 0x258c3b189e70d82 0x1cfc30288a507ba 0x10cc1b883ff0eaa 0x10643a8875b0722) (w 0x1cce3a383730ebe 0x9e24e0c4d90469 0xa1c316842f0b82 0x146c2a187570942)) (q (w 0x1d8429284310a3e 0x1fdc1be87050122 0x1974326860b0bca 0xf744f386c110ea) (w 0x1d4c39f8605114a 0x1d1c1b9875f0832 0x10cc1b883ff0eaa 0x9e63a8875b0722))) (q (q (w 0x117406a804512ed 0x11040a6814f0122 0xdf407887051152 0x13e410982110292) (w 0x151c4f386c104f2 0x102420287f70e06 0x2294305859f07ba 0xffc3aa873f0c0a)) (q (w 0x1d6c1c8843306e2 0xdcc3af84190ea2 0x5263a987330e8e 0x12c4bb80d50ff9) (w 0x22a422082e50756 0x1c0c191874b020e 0x182c2bb859f07ba 0x1d8c39f8605114a)))) (q (q (q (w 0x25bc350421385ee 0x22a422d875712fa 0x24410986c101ea 0x1d8c2af837d0e0a) (w 0x1cfc305859f0292 0x1d1c1b984190ea6 0x1d5420384050fee 0xe44219837107fe)) (q (w 0x5263af87510eb6 0x1d8c4b189c10785 0x8d40f9874b0212 0x1b8c3a98083098a) (w 0xdc41ff87550292 0x1d443ad83910866 0x1d32084c7470ebe 0x25f40b586a112fe))) (q (q (w 0x101445d87610eae 0x197430585e5080e 0x1b8c3a9873f10ea 0xdc41ff87550292) (w 0xdcc3af84190722 0x1cc427d875d0e8e 0x1d443ad84330212 0x52622c849a8213)) (q (w 0x2ce22680b30891 0xf12109c0c91079 0x114c24d42798106 0x11044538410850f) (w 0xffe01a82788723 0x101609281210e09 0x1882204ca5313e5 0x1d4119442f8eb6))))) (q (q (q (q (w 0x1a0c0b5866a8863 0x6fc116443382ce 0xbcc05882ee8893 0x1cc607a814e8c43) (w 0x1472399c4790895 0x247c378474784ea 0xa6c141467d8cfa 0x20f6477851a8fef)) (q (w 0xcd2454c905067d 0x23be10688bb852e 0x65a48fc8690681 0x200c2a0497f815a) (w 0x27ae0f88a009383 0x27ce0ca81930469 0x290e1a9835512b9 0xcfa48fc2bf123d))) (q (q (w 0x216426d4a5385fa 0x11f4365485989c2 0x29961eb852094c7 0xaba533c2750a3d) (w 0x128c4724a6984ea 0x143c3ed4a6b86a2 0x177442582ae94db 0x20f641e853e94df)) (q (w 0x386001800b01c1 0x1cca1f2c40107c9 0x250c1b38475139a 0x11d603f88c08803) (w 0x2392399c5250f95 0x138202cc05900b6 0x104a02dc4dd0772 0x119c24d49cd81ae)))) (q (q (q (w 0x29ce06388b494e3 0x1e2253ac4ef09b9 0x35c2e34a7789f6 0x12740a2849294f3) (w 0x29f62b585b494f7 0x29fe34982570f15 0x1f7c00680070c4d 0x94412680069503)) (q (w 0x3400387089507 0x64c11647098ee2 0x6cc0068007032a 0x8b402789d8950b) (w 0xf7442f49d98462 0x1c260088708950f 0x2a12544c62113b1 0x2a241794a858022))) (q (q (w 0x1c00686169513 0x1bd637a80110dea 0x2a2e2ae840b0a75 0x443864a8d8ac2) (w 0x1e1e3c38007001a 0x2a3e03b807d0349 0x150a2cec5250b39 0x2d42284a918cc2)) (q (w 0x2a5614e82ee9527 0x7660ec81d50459 0xc842798a8b1421 0x2a2e1908a129423) (w 0x137229dc9410a75 0x24cc17944f389e6 0xa5454a494183d6 0x14e629d8538952b)))))) (q (q (q (q (q (w 0x14ee22c845b0db5 0x1dbc09281210e3d 0x2a661e88684952f 0x2a6e3e4842b0d55) (w 0x2a763b7845b0d85 0x55a288c4eb0a21 0x4a41794a9f80fa 0x1b3423387ca9543)) (q (w 0xf443494aa38a76 0x1a5c2928692954b 0x2aa629287c6954f 0xbb2303c6070d79) (w 0x944008831304fe 0x1382176c229049a 0xd9c2494aab83e6 0x2a8c45e436786ca))) (q (q (w 0x22f60e082328927 0x1bd2537ca6f0675 0x29d2556c255049e 0xc8c52e41ed83da) (w 0x2abe18c834694bb 0x27a627589e91239 0xbdc558c4eb0ab9 0x2ad627d86f69567)) (q (w 0x109423f4ab789d6 0x13b4268837088ff 0x1ddc21286a29573 0x1d8421286a09577) (w 0x107c21286ac957b 0x1ad421087d4957f 0x10ac3544ac1957e 0x2b043dd8ac38f62)))) (q (q (q (w 0x2b1e429854e958b 0x2b2635984210fa5 0x64a45cc0771171 0x112c24941939486) (w 0x16dc2fd4acb88a6 0x9bc29182a48bf7 0x4fc17185510172 0xc1c2c885d11102)) (q (w 0x2b3629a8370854b 0x2b0a380c0750e01 0x443234abf957e 0x6460c88a6a8c8f) (w 0x2ae2508c1ad1421 0xd342fc4a6b895e 0x10061b784008bf3 0x37e06f800501c5))) (q (q (w 0x27aa071c1b30c8d 0x15f403546478016 0x1dc4384406b8002 0x1c261d087fe8afb) (w 0x2ca3ffc30d11a5 0x3f454349eb88e2 0x17341694ab988b6 0x149427a42d38af6)) (q (w 0x2052561c3070b9b 0x1ec30b481582e6 0x20401946178102 0x2b4618385d8959f) (w 0x16e26e805b09f1 0x3427cc01113e5 0x93412881b31506 0x3400880149507))))) (q (q (q (q (w 0x1ec2569c7e3000e 0x1f4c56ac7bf0d7a 0x1ee429287bc95af 0xbe1d0802e95b3) (w 0x144a330c6610a89 0x2ac0984adb89ee 0x279c3cb855095bb 0xc541898a848f2f)) (q (w 0x2b8626c83be95bf 0x267a571c0ab05e1 0x13ac4cf4ae588e2 0x2ba627b856095cf) (w 0x288a575c3dd0a35 0x26f229cc4f70a72 0x1f9a511c0f508c2 0x1f9e3f187df0a4a))) (q (q (w 0x543d685251501 0x1f9c003800d0022 0x3400881988f5b 0x1fa23f3c4ab000e) (w 0x1f1a576c7ed0a4a 0x4c2577c6d708c2 0x2bc631082f300ae 0xbc2579cabd0ea5)) (q (w 0x2962549c12b1526 0x7cc5444a598102 0xd541b08a0895eb 0x130c1e0436186b2) (w 0x2bde04088fe9413 0x8c257cc11f0899 0x1bc11a4afb84b6 0x2bf621286bc80df)))) (q (q (q (w 0x2bc24a4c3731291 0x83c26e4aff888a 0x21d457e4b0180b6 0x126c42685d89607) (w 0x2c162698514909b 0x9442244b0784c6 0x2c2e09589d89613 0xac2586c1f31611)) (q (w 0x2b1c28e4b0f84ea 0x2a540ec87e69623 0x2c561cc89089627 0x65258bc1eb0c41) (w 0x50258cc011000e 0x3cc3664087810e 0x12b4257850e9637 0x2c7e3278598963b))) (q (q (w 0xbba58dc1071635 0xc642ae4b218632 0x6d40f1822c9647 0x1aa42368752964b) (w 0x35c06386a8964f 0x44003871e9653 0x41c35c4b2b801a 0x3d43614b2d81fa)) (q (w 0x1b94064876a965f 0x3243a94b318d46 0x2caa599cb290d42 0x445404b2b8f9e) (w 0x202e4058a209503 0x288259ac0d70565 0x7bc2794b3781e6 0x2ce6065891e89e7))))))))) (q (q (q (q (q (q (q (q (w 0x63259dc2bf0679 0x2cf617082e3008e 0xaca59fc60f13cd 0x17442b882e5043e) (w 0x22d25a0c5970b32 0x299a5a1c23d00ca 0x210c29b4a6787ba 0x274425a8a24968b)) (q (w 0x2d14275893d06e2 0x170432c4a258a6e 0x9ee145827b0a5e 0x8fe11f82410f11) (w 0x90618684610f2d 0x273a297c9b1087d 0x53a2e0c7531666 0x26c6083879780ca))) (q (q (w 0x17ba5a3c0650dd9 0xe843d74b4988c6 0xc2618486de9697 0x118e23284630be1) (w 0xbc236fc4651691 0x66c0dd4b4984fe 0x9d45348023167a 0x2d362e7884b161e)) (q (w 0x15ba5a7c0230375 0x213a5a8c2c30576 0xe644d64b53822e 0x2d5e08f898e96ab) (w 0x153a5acc05f1221 0x26fe4408803137e 0x1c5a5adc1e305cd 0x1d1a5aec321063a)))) (q (q (q (w 0x266a3a3c7b915b2 0x1c4460499b8746 0x16b62d681ba96bf 0x213a5b0c0230ad2) (w 0x5bc3654b638382 0x2d9e03d823096cb 0xb825b4c3a10165 0x2692464c51d1192)) (q (w 0x91c1ea4b6b8c02 0x119433b83de87ab 0x1774213842908b2 0xf7e19e879d11a6) (w 0xcf25b6c9230f61 0x168431b4b6f8bba 0x95412787168b43 0x1ebc08389848c6f))) (q (q (w 0x137a5b8c3990742 0x2dd62768b73873a 0x2dde28984ef0e2d 0x8c25081030c59) (w 0x20cc58782e30e8e 0x1e4442585cf0cee 0x9d417f85470e2a 0x14144ef4b798f72)) (q (w 0x80c1f9838d0766 0x150c2a085d90a9e 0x177432e866d106a 0x1eec43e8ad916f2) (w 0xbfc2a387b30f22 0x2de63a987b90efe 0x15ac2d885b51699 0xe7c26f4b4d808e))))) (q (q (q (q (w 0x2994228439f89da 0x41c27087af093e 0x19dc1718b7101e2 0x1bb2276c5cf10ba) (w 0x106450d4a6596f2 0x2b643ce88d316e3 0x1daa5bcc7b90a8e 0x3c444d4a6594ca)) (q (w 0x2c3c17180c316f7 0x2dbc13a884b0b9e 0x25925bec2ff16df 0x2c544c24b7f82b2) (w 0x2dfc17185d70c26 0x20c4884b158f5e 0x59458a87b096ff 0x2df415f86a916fe))) (q (q (w 0x1d4c3dc827505fe 0x2640118b4c962b 0x2c3c53482e305c2 0xcf42ee884b0b9e) (w 0x2c543bf4b4d84ea 0x293a532ca650ed6 0x293e06680d3008a 0x2cca58ac1f509c1)) (q (w 0x248a5bec7fd02de 0x2142491c25904ae 0x21460a782e500be 0x3cc5c0c1770d95) (w 0x167c2bb88509707 0x20c4527898490a3 0x175c2ba86130ffa 0x17e2527c10705c6)))) (q (q (q (w 0x12c1d483db070e 0xb9c4c2843d0936 0x16542e888a50c32 0xc1c3658b7d0b2e) (w 0x1c543d98459149e 0xf6e083875304ea 0x1ff4527c17d1665 0x9d417185d70aea)) (q (w 0xf6c3d881070ea6 0xc1c5c04b7d8ed6 0x1dac1ed87b116fa 0xf1c2718a1c87b7) (w 0x127c25f88f11622 0x151c12c847b0742 0x2c942b24a1d8f72 0x16642e8857105c2))) (q (q (w 0x6d449745658b2e 0x17c118823303c6 0x1aa45998565106e 0x24c05d45658ea6) (w 0xe1c294852b075e 0x15442a9813f029a 0x19d42c985750936 0xb8c42885d70c46)) (q (w 0x5bc36580f308ce 0x15943d9879101ca 0x53205dc75304ea 0xb8c2eb8575149e) (w 0x287405d87b11706 0x1ebc3b5875304ea 0x1ec205dc7b907b6 0x2d6459345299246)))))) (q (q (q (q (q (w 0x9d41a3816f056e 0x14ae3b587530f72 0x1b2c29581770a51 0x1ebc05d82f7060e) (w 0x2ee3dc876b07b6 0x1bb21edc3d10f61 0x6d447e40bb8176 0x14ae118823303c6)) (q (w 0x54a05dc0bb14c9 0xf6a2b2c2e510c6 0x96405d87b702d6 0x214653282570d16) (w 0x29a247ec4610f5d 0x187c2b8849b01ce 0x6d417085d70ba6 0x8c4119852b03c6))) (q (q (w 0x1aa423383070106 0x5740b187b10d96 0x1dac3dc827502d6 0x214405d8a650ea6) (w 0x14ae1ed87b68177 0x17aa428c0d30ac5 0x134c28845eb8bde 0x155e2ab85129247)) (q (w 0x1502497c16d0d15 0x196a50ec65d039e 0x21f45a64a4f88b6 0x1d4c3bf87150f22) (w 0x14c2532c2150f72 0x157c3de453187de 0x72c5b04b2585ee 0x21f42a08833161e)))) (q (q (q (w 0x9d438a87b30f76 0xbe417d87530f72 0x2c94593c5230efe 0x17742f0884b1006) (w 0x2c9443e8340964b 0x29943bf8237042a 0x6d443e8a6894cb 0x173c17081e3045a)) (q (w 0x1d4c3dc82751096 0x2d3652487b6964b 0x2c942ee833f0a16 0x1dfc05d87bd0ed6) (w 0x200c593855e964b 0x8542ee85e11096 0xbdc3b580bb0f7a 0x19742508578964f))) (q (q (w 0x142412285410c5a 0x1ecc3dd887d0682 0x13ac3db877f0e2a 0x1ee413a80bb0f7a) (w 0x1584291876b0ea6 0x2ec3de8b270abe 0x1dfc59282f905ee 0x2ec3b58a650ed6)) (q (w 0x299626c83c68a13 0x1ee227bc4f70e2d 0x1d4c3b58b2584ea 0xfac1d488e2964f) (w 0x334069804516c3 0x20c44d6843d0936 0x15d4309861f0ffa 0x1ec408382e30bae))))) (q (q (q (q (w 0x122c24387af06fe 0x1ed43d9879108fa 0x114c37687930e2a 0x238607988e096fb) (w 0x334069803d0ac5 0xf60798983029e 0x15d40a082010ad2 0xae417185d70b26)) (q (w 0x1e4419f833d057a 0x1dfc3a987150f66 0x1b2c47080f308a6 0x2386376875316fa) (w 0x334069804316c1 0xb9c4d6843d0936 0x217430f814d029e 0x17742f185950b9e))) (q (q (w 0x21844d64b61820e 0x158c021804505ce 0x5340a780cd01a6 0x91c4974043820e) (w 0x1ecc3c880430ad2 0x17f41ea40438e2a 0x17c42d2819f048a 0x126c1f583a90bde)) (q (w 0x229430c89ad087a 0xd0402185970b2a 0x1ec40838b6110fa 0x122c24387af06fe) (w 0xbf417c86cb08fa 0x1ecc3c888e105f6 0x1d4c3c987150f6a 0x10e22986ed0efe)))) (q (q (q (w 0x126c17d83eb038d 0xd041d4843d055a 0x15c430c8b3b058e 0x16642ca8b61114a) (w 0x41c3fe89710b2e 0x121c3d7837f0f62 0x1ecc3c8847d0916 0x114c3c987150f6a)) (q (w 0x190c59b4045857e 0x11436582fd01e6 0x142402186a91666 0x1ef43a9876b164e) (w 0x10e376877f0176 0x3c45ad404582b2 0x20c44d8235038f 0x2c3c53480c3036a))) (q (q (w 0x212c2e787b904ea 0xafc11b83410bba 0x92c5a642458d52 0x29a442585dd0682) (w 0x1a2c0418233036a 0x1aa415f87b902b6 0x1dfc0218045048a 0x1dac3a980bb0f7a)) (q (w 0x10c43e8b6e808b 0x1dfc02286cb05fa 0x10e3b587b90ea6 0x1162ee85cf126d) (w 0x9163dc817d0b81 0x91e162817d0d51 0x5dc36580f30489 0x1eec3768529048e))))))) (q (q (q (q (q (q (w 0x17043dc42458ea6 0x9140b58528855b 0x157a122c0430ed6 0x77c28843d5853e) (w 0xf5438b852b07d7 0xd1c0b988c50d16 0x2ec3de832b02de 0xf541a3432b8086)) (q (w 0x155c48e43d5864a 0x6fc21889268a13 0xca438b85298f62 0x91428487b707aa) (w 0x142605d87bd0086 0x249a27bc3eb09ed 0x14ae3d882d902f2 0xb5c3548ac51015))) (q (q (w 0x148c27b87b70a56 0x1eec3a9855f0ac2 0xcac36580f307aa 0xadc3b580bb0f7a) (w 0x9142848043068e 0xb641f588da8657 0xd1c0b381630d16 0xcac37683d50a12)) (q (w 0x10c05d87bd0f62 0x91c156432b848a 0x3cc0be87530f76 0xcac02181770d96) (w 0xcac0b5876b0dda 0x14a43db432b8086 0xca42ac87170a26 0x91405d87bd064a)))) (q (q (q (w 0x1eba1eac0430656 0x167c3fe8b3714c6 0x2ccc562849b0c46 0x1ec422987530d52) (w 0x1a2c56d88da87d7 0xb5416b81790e2e 0x1dac1ea834707d6 0x91402180bb0f7a)) (q (w 0x2db21eac7b10656 0x200c2a284c90a22 0x24e4562849b0c3a 0xf54376816702c6) (w 0x2ec3de87530f62 0x114c12287bb0086 0xab437642458656 0x2594123816b02fa))) (q (q (w 0xcac122848708e2 0x2ec3de87530ed6 0x1c5a021c7bb0086 0xe1c44340bb8652) (w 0x126c1fb803d0762 0x15d430f813f0282 0x17a201ec0f30b26 0x10a421384a108ca)) (q (w 0x2b643ce83df11a6 0x1ef43d987910f72 0xe845198858827f 0xbfc09f87b0848b) (w 0x1eec43e876b0f7a 0x21f45bc413f8efe 0x4fc3de877f0f76 0x1dac3de877f05fe))))) (q (q (q (q (w 0xb9401e85d6827f 0xaba01ec0f308ce 0x1d4c5928247913e 0xcae40188e6855b) (w 0x18bc1d8c4290a65 0x200c2f385430a82 0xb8446485d30942 0x6dc47887b904ea)) (q (w 0x1ec43b58753055a 0xab63dd80430e72 0x10a4213846513bd 0x19b42a185d90a9e) (w 0x1ee413a84ed0cba 0xab40f181e511e2 0x1dac3a987b30f22 0x1ce427d87bd0f62))) (q (q (w 0x1b2a156c7bb0086 0x1ecc3c8816f007a 0x15aa01ec7b10e2a 0xad40338069019a) (w 0x18ac2b98571044a 0xb8425085d50ba6 0x1ee456c82751192 0x1dac3a987150f22)) (q (w 0xf563dd80430e72 0x193c31684a10e8d 0xb842b285d30206 0x6e411182a70556) (w 0x1dac38a879107aa 0x1bb415680430e72 0x1542153c7530f76 0x19dc274866d08ca)))) (q (q (q (w 0x2b643a382751622 0x18b431d84a10f72 0xab415381e516a2 0x1dac3a987150f66) (w 0x13ec3de87b10dda 0xa9e3dd80430e72 0xb140328b250b8d 0x5cc3548b330d16)) (q (w 0xaae3dd875302de 0x19742a183b10a81 0x18d425087470cee 0x1c543d9856f0c5a) (w 0x2b643de8301060a 0xc1c15586ca855b 0x4fc37687bd054e 0xa9e3b580430e72))) (q (q (w 0x1d1c06680d30e45 0x17142ba864d02a6 0xc0638a87910b92 0xaac01e83070d95) (w 0xab201ec7bd0ea6 0x29a4123884b143a 0x9d456c821b0432 0xf435442ab8f72)) (q (w 0xa9c10c82ab058a 0x4fc3b587530f76 0x10c39c87b10dda 0x143c20c89ba807b) (w 0x153c22984e3093a 0x173c401866d0bb2 0x642153c2e10ba6 0x34c3a382bb0586)))))) (q (q (q (q (q (w 0x22843278a69019a 0x79c0f285d30602 0xa9c49b8221043e 0x2b645c0830701e6) (w 0x1edc37687bd0f76 0x1ee413a873909f6 0x33442840d38ea6 0x1dac069803c819b)) (q (w 0xe5201ec13f0086 0x5740b186cb158a 0x204458740d38f62 0x79616288eb0323) (w 0x1ef43dd8ad901a5 0x34e09f803d0ed6 0x12820f3c4590aa1 0x5ac06942a78bce))) (q (q (w 0x91a01ec13f007a 0x1ee413a8a6f0432 0x10c39c87530ed6 0x87c41d833a81a7) (w 0x34c3dc82750436 0x10c39c87530ed6 0x1482069c77f10fa 0x1964250851d0a62)) (q (w 0x4fe2b4856f0bce 0x122424584d11689 0x13ac123c5610aba 0x1e4c3da84fb0f6e) (w 0xbdc01e80430e72 0x1dac06982fd0d96 0xc9405d40d38efe 0x15742058a248177)))) (q (q (q (w 0x13ac4bd80bb0ac2 0x1e4c3da84fb0f6e 0x34c01e80430e72 0x10e27d8738807b) (w 0x137a05dcb330dd9 0x1c5a069c207041e 0x1572103c26504be 0x210a14ec29f053a)) (q (w 0x8dc52442ab83ba 0x259c495849c855b 0x1b5c29286da8577 0xc06160833c8587) (w 0x23ea1cac2c10d81 0x16fc13e43b187ba 0x1fcc22c87c887ab 0xfae11e891287bf))) (q (q (w 0x287a1fbc3dd0a3d 0x7c4502446585ee 0x13b602f88468913 0x126a27bc0490bf1) (w 0x20411a45098a92 0x14a60da88248a23 0xbc417a82090669 0x42c7810c8a57)) (q (w 0x17bc1d78552821b 0x53a1d7c2b913b6 0xd3c20b45318d02 0x27c1ea45578696) (w 0x7cc223409f831e 0x156604088bc87ab 0x111a1e0c3730781 0x21e44d14565845a))))) (q (q (q (q (w 0x1ec49a457381ae 0x17064a084468b7f 0x126a037c1f300dd 0xe5c01d45d5883e) (w 0xe5e1ee89e68077 0x126c1e8841f0fd5 0x170e2e182b08bd3 0x1a6a2fec4590c0d)) (q (w 0x1a82321c6a114f2 0x1a9232cc9030e92 0x198238ac903129e 0x32c34d466188b2) (w 0xea42fc47479666 0x29d22fcc43b020a 0x8741a0474983de 0x6cc0068b189017))) (q (q (w 0x13c62788b729077 0x2146338845b12d9 0x227e008800d0261 0x228626d83551371) (w 0x1a42462c5f506e9 0x116c52648c989d6 0x23861b9873e91b7 0x1372473c7df1501)) (q (w 0x1a0a489c7e71076 0x8f4493c6950582 0x113a495c33f067a 0xbc42b0863f09b2) (w 0x11f4191811f0abe 0x114c4b0444f94ba 0x24be20f872a88fb 0x24e634b84590d19)))) (q (q (q (w 0x253e36a830d0fd9 0x1f124b0c04f0261 0xbd24b2c6d501ea 0xcfa44fc83b113e) (w 0x17442ee82e50432 0x215210cc5970b2a 0x2ba242ac41f0582 0x129429f496d865e)) (q (w 0x285c3c449718952 0x1ebc06b8754935b 0x26ee4338b349373 0x13ac524825f1225) (w 0x26ee4dd83409227 0x22d42cc821b10ad 0x88c4dd485782a2 0x281608d8b5293b7))) (q (q (w 0x287600180050261 0x118a44fc0e3113d 0xd542704a258612 0x41c3a5435986b2) (w 0x13de1d484f69467 0x42a132c2651609 0x1512000c0010b1e 0x1c5a085c2c1083e)) (q (w 0xe5436c458f8636 0x9d41ee8520872b 0x298e1068ada94bb 0x53a537c45b0d89) (w 0xc943f34a7581e6 0x6b413543298652 0x13ec3e84a818352 0x205640a86f695b7)))))))) (q (q (q (q (q (q (q (w 0xa1a574c4eb12f5 0x41c3bb42878c32 0x10ac3bb4b118f92 0x2c9641d8b209633) (w 0x1b6258ccb190d45 0x1bb2593c7f308ce 0x15423cbc68b0f2e 0x15463de87bb15b2)) (q (w 0x5242cc3a110b1 0x20b420a4b37930e 0x2d160328a549677 0x1ff252dc4eb14b5) (w 0x12425a6c6bd10e2 0x41c3424b5386e6 0x5440a680650d1a 0x2a7654e876c96b7))) (q (q (w 0x13825b0c6090d79 0x24042284b6d832a 0x10843db4901889a 0x20c30b4b6f8d62) (w 0x8fe10a823e8c2f 0x14e2571c0ad15c5 0x129c4ef4539835a 0x129e25385a093bf)) (q (w 0x257a2d0c9431459 0x2bfc179495f831e 0x10264b88408945b 0x1e4228bc3bb0a2d) (w 0x2bfe1a587a30e7e 0x2dce346845b0cf5 0x2c92105c20b1075 0x3f42934b2581c6)))) (q (q (q (w 0x157c1518acc8a4f 0x2b360d884790abf 0x1faa5bcc1ff05c1 0x109433c4b7d89f6) (w 0x11c415d4b818d2a 0x2e0e55d876a8577 0x1b6a5c2c4fb0fd1 0x1943984b8781fa)) (q (w 0x1a4c3e386d71713 0xc4c5694b8b8df2 0xc4c4734b8d862a 0x155c3c84b8f862a) (w 0x2e4e108805a9723 0x1dae3b5841f0edd 0xd860f983611511 0xb0a5cac4d91211))) (q (q (w 0x2aa42a9854f08c2 0x2cc31342c38a9e 0x1f5c20f87bc9553 0x2e660f182e4972f) (w 0xc9e193824d068d 0xb8a5cdc4fb088d 0x2e7e1838b9d81e6 0x1a12568c46115a1)) (q (w 0x2e263b686c31712 0x2caa5d0c1e305c1 0x2e8e38b8ad3083e 0x2e961eb84531035) (w 0x1fac3db841f0fa1 0x2ea63b58776974f 0x2eae5968b1b0ddd 0x29225c4cb890dc9))))) (q (q (q (q (w 0x65402d4bad84b2 0x116433781e6975f 0x1b60368a4083cf 0x27ca337c45b0c0d) (w 0x1cc0ab4a439486 0x484089863c9763 0xf5c22989a89767 0xe424d4c451089a)) (q (w 0xe461e18399105a 0x1c9e28585070e4d 0x52537ca6f0f01 0x14e25dac121024a) (w 0x82652d89150412 0x213252dc05f0721 0xa6c51d4bb785fe 0x27be4f783be9477))) (q (q (w 0x2ee63c784670d89 0x2db25ddc41f1099 0x1d457d4b6d8b76 0x2efe03a83c4977b) (w 0x243a482c90514a5 0x49c4094bc186fa 0x290e0418a429027 0xdae1b583b9140d)) (q (w 0x153a03cc0791481 0x3c449b43b991a2 0x2ee3a380ba91a3 0x20ea114c2290109) (w 0x8a4270474784ba 0x2bc42704229946a 0x29060d18bae9077 0x2ebe186852511a5)))) (q (q (q (w 0x18a2520c1991481 0x1c8a5e1c121024a 0x1c543a64bc586a2 0x2e1e5c387ca8e2b) (w 0x183c5e3c1070879 0xc1c2974bc98ffa 0xd9451e4bcb81fa 0xbf44e18982947b)) (q (w 0x20ae41587889387 0x28825e6c6590681 0x2cfc5c44bcf81ea 0x1db43bc86c30dca) (w 0x45c0ca89d8967f 0x45c0cc49d98236 0x13ec39d4b898236 0x8dc17b8a888e77))) (q (q (w 0x27042cc4bd1867a 0x2f465e883409383 0x19123a3c2630e8d 0x1762568cad11216) (w 0x8ba485c2e31216 0xacc11b805f036a 0x167c2e5834102a2 0x2ec371422f8bca)) (q (w 0x96422340bb9666 0x2f2e2308bca97a7 0x105a297c0fd0a5d 0x218432d487190e2) (w 0x5343fe8b2e97ab 0x2d1e5a3868a965f 0x283241dc1f31075 0x294a5ebc8310d02)))))) (q (q (q (q (q (w 0x1f4a298c0f30a62 0x92c3494bd9954a 0x2f7603a869297b7 0x2861f680a111c5) (w 0x238e1fd809511c5 0x31407480950299 0x37406d8626812b 0xb5c16a88e697bf)) (q (w 0xb5e27d874485ab 0x9e42234be18fd2 0x2f96484844697c7 0x1f1a46ac12511a9) (w 0x1af43c04be7820e 0x144403d819697d3 0x149443b895697d7 0x21c40a94bed95fa))) (q (q (w 0x2fc613a857297df 0x11025f9c86b0829 0x9542234bf587ba 0x183e307844097ef) (w 0x1e006800709f1 0x19c2006ca951425 0x111a27cc0f50c1e 0x32c3a64bf9846a)) (q (w 0x32c3b04bfb8d4a 0x7fc1724bfd8d6a 0x196438a41ff840a 0xa8e24182a28e2b) (w 0x1df2241c2750569 0x155624e8555127a 0x2ffe083860f1061 0x2f42600c0c7123d)))) (q (q (q (w 0x17ec0c64c0383e6 0x12c1d5839b8736 0xb8c5e3844103f6 0x19442bb861305ce) (w 0x12e08385210ca6 0x1c3a0fdc4530879 0x137427084e30732 0x1ef407884610982)) (q (w 0x1c14b831d05ea 0x1ed43c981d30456 0x17ee10681f305ee 0x165439880830dd9) (w 0x8d402f833f0bba 0x8dc0f982f70bf6 0xb6c10a88830efe 0x1c3e1d084508bf7))) (q (q (w 0xf417a8c05816a 0x1654376814f01e2 0x17c3bf833f0bba 0xe3413b8946980f) (w 0x147428d846908d6 0x17ec2a8879d0a82 0x1e443d987b915b2 0x177433b87bd0f76)) (q (w 0x178440185df1102 0xcee11b82f70676 0x119c20c849d0f61 0xe363ff886508a6) (w 0xc6c18e833b0d95 0x1dfc24f81f305de 0x2dda19dc63704b2 0x1f9a103c265040e))))) (q (q (q (q (w 0x1dfc28a831504c6 0x1a2c3a984b307d6 0x279438b4207840e 0x18dc1168449096e) (w 0x81c39c446983e6 0x28145a4420788d2 0x187c0a4446b909e 0x1546400814e896f)) (q (w 0x2a222c7c31f0b1d 0x9360f58315049a 0xc5618983150e2d 0x844279820f06c1) (w 0x13ce37083708423 0x2362400c0b50505 0x219642582af03e6 0x219446cc5dd1805))) (q (q (w 0x10fa4a3c7930646 0x1e4c46c49e588b6 0xf4021877f10fa 0x7cc2fd84489693) (w 0x53c02f882496ef 0x4a458586ed03a6 0x21240788b770f5e 0xc8418e826f0e2e)) (q (w 0x212c43282af03e6 0x251c3658b490b2a 0xf402187530f26 0x213a432c87d0efe) (w 0x4ac09683a114b2 0x11844d987fe928f 0x1ebc57b8a050d96 0x9bc42480f1128e)))) (q (q (q (w 0x1774425885d055e 0x1ef43c981f31806 0x1dfc3dc887d10ca 0x219601e80430ea6) (w 0x1bb24a3cb0d0629 0x2a3c2cf89b3829e 0x1474412865300be 0x127c3c988f10982)) (q (w 0x9bc50f80f10c42 0x7cc27f805b05de 0x284c3dc8793049a 0xf4021894703e6) (w 0x2d8c11a424d90ca 0x2092478c12502aa 0x2c8c26a8a059412 0x4c423883da951f))) (q (q (w 0x2a3c27043db809e 0x188447883db145a 0x1e4c54482570d16 0x28ec0f98a1f028a) (w 0xbbc509829b049a 0x10c43281f3128e 0x1444427424d807a 0x220c50f8621009e)) (q (w 0xb6c0f98825045a 0x6d401e8043042a 0x301c3d74257849a 0x27f436585fb0106) (w 0x209412b82f70646 0xf40f9822d046e 0xf6e021824d036a 0x6a40d6806f04d9))))))) (q (q (q (q (q (q (w 0x1884509804f109e 0x209412b84ff143e 0x6d401e81f3045a 0x1bb2037c043049a) (w 0x13c0a7884f00fa 0x17c4fe884901e2 0x165412681b5104a 0x1dfc43e8c030bba)) (q (w 0xf43c9804304ae 0x4844d945fb80de 0x2b6428e486581e2 0x2194424826f07b6) (w 0x17c3dc806f0bf6 0x1eec12681b5104a 0x300c2ee86770b2a 0x10c12b877f10fa))) (q (q (w 0x220e24f803d0f26 0x17ec1ed88651091 0x16544418b0100de 0x17c43e8c030bba) (w 0x1dfc0f98825045a 0x10c12681b504ae 0x10e3c9803d09fe 0x1be18e89810ab9)) (q (w 0x2a32126c1f31229 0x73c3184257853a 0x1edc126803c839f 0x1224235424d8086) (w 0xc341c643db8b1e 0x2bdc1c6c3db0d96 0x95412c877f10fa 0xf402187b70c6e)))) (q (q (q (w 0x15044028bd088d7 0xc54264877f10fa 0x11ac54484490a2a 0x10c3db803d0f26) (w 0xdf41c6446b8f7a 0x200c2a084c9098e 0x1dfc43e83410bc2 0x18dc12a8259044e)) (q (w 0x10c3db803d046e 0x21f44038974844f 0x2704432438d8efe 0xc5444e82f1056e) (w 0x10c3db805f071a 0x8ca2fdc7bd007a 0xf6c36585fb0976 0x213c13f84c9160a))) (q (q (w 0xf402187b70ab2 0x2c1438b851503e2 0xf40f580430f6e 0x1eec56c846b044e) (w 0xcea0f8c24d0f7a 0x1dfc43e834111e6 0x1edc3a9823704b2 0x89e01e849f0086)) (q (w 0x21244698b0b11f9 0xa5c3bf887d0d96 0x2a2417b83150b1e 0x1e4c3de8ad9044e) (w 0x11a43dd81a90f72 0x7c40f980430f6e 0x13ac0374227807a 0x7c423481f3044e))))) (q (q (q (q (w 0x7c602187b7007a 0x143c11b84c91011 0x12cc28742278a26 0x10c51587b6849b) (w 0xf6e1628a908677 0x1534177864b0cd9 0x11a624f84e309ae 0x936021824d0f6d)) (q (w 0x574550816b0925 0x11a4329859f0f2e 0x99c3dd8ad90a3a 0xbbc1a380f104de) (w 0x1edc26b800d05e6 0x7c439c87b90086 0xf419d87bd093e 0x1794103424d849a))) (q (q (w 0x1eec56c854f0cea 0xc54189897b09c6 0x1edc01e824d05ee 0x81e19d87bd0086) (w 0x1ef41608ad90771 0x1dfc27187bb049b 0x2b64113446985ee 0x1dfc23487bb0582)) (q (w 0x89c26b8a1288d3 0x11a43bf82c115b2 0x10c3db833b040e 0x11a63dd803d0ea6) (w 0xfac28a832b0bc1 0x9a43dd887d15b2 0x7c439c87530d16 0x1dfc19d80430f6e)))) (q (q (q (w 0x11a40d681a9040e 0x11a625a83be8657 0x114c20c849d157d 0x2204401854d0a86) (w 0x8dc1a085df0bc2 0x1b2c0b684690a2a 0x138c26a824d061a 0x1eec43e8ad9044e)) (q (w 0x1ef402187b70ea6 0xcac103877f0676 0x1ebc57c86ca840f 0x936229845908ce) (w 0x131a195c47716ad 0x8a41e1433b91ea 0x188417884d90242 0xcec1be884f04fe))) (q (q (w 0x98c38b8315146a 0x143c107820713e2 0xf402187b70a2a 0x93422c8b4a841f) (w 0x114c20c849d0f62 0x2204401854d0a86 0x21f41a085df0bc2 0x1ef401e87bb15b2)) (q (w 0x210c10782298efe 0x143c28a84e3046e 0x1572107c0430f6e 0x89c2918ad916ba) (w 0x1ec40af80ba8677 0x1a2c22c82b302da 0x1ebc1f5854d0436 0x17942e588810452)))))) (q (q (q (q (q (w 0x1b2c333865f0656 0x1ef456c838d0a82 0x21f419d84e309d6 0x1d4c3c9803d0efe) (w 0x13240f887390f6a 0x83c3dd84d109a6 0x1e5a114c0430f6e 0x3c43d8817f02d6)) (q (w 0x1c5c26c88dd049a 0x22042a684ef001a 0x1504333865f0b3e 0x7c439c87bd15b2) (w 0x144c27187bb0992 0x134c18a8347056e 0xf402187b7041e 0x10c3db851309d6))) (q (q (w 0xcae29a8b22849b 0x1e5c1c6c1550789 0x261430a859f0972 0xbc41cc87af01e2) (w 0x12743d884db0806 0x1ce414d840b080e 0xcac3de84d3062a 0x213c13f882e87d7)) (q (w 0x2d94599440388ea 0x123a203c1510e62 0x1aa4206817d02de 0x150429f82c50832) (w 0xf9c20385991006 0x1d4c178827f0532 0xa663d78ad9007a 0x10fc29f8b710f61)))) (q (q (q (w 0x16644528803130a 0xa6407887970b2e 0x1ebc20186ed168e 0x136c1cc83a1074a) (w 0x1ef418a84c90e72 0xcac3dd8ad907d6 0x99c269825d0e2e 0x83c114824d0a1a)) (q (w 0x10c3db81f1040e 0x143445041f1807a 0x134410387b5049a 0x7c402187b7041e) (w 0x21f4535833a840f 0x1eec0f882070efe 0x1edc3c9803d09a6 0xa72021c20f0086))) (q (q (w 0xc5c1a341f189d6 0x21fc2e64207856e 0xc6c542420f8eae 0x14f45334229863e) (w 0x172c06b89cd161e 0x1844327886f0c2a 0xc44bf424d87ba 0x144a14cc8251092)) (q (w 0x191c14c431589b2 0x20c3a884051136 0xcee567889a862f 0x1cdc3b18b950ac1) (w 0x1d5c3a686a1120e 0x5140ae814302b2 0xc3aa813702be 0x8dc288833b000a))))) (q (q (q (q (w 0x20c412874b0466 0xe1ff80831222 0x9e404184c50469 0xcee17e8904826f) (w 0x210a1f3c0fd13c9 0x5243ae87630972 0x1b040ad868307a2 0x21d4452861907ce)) (q (w 0x266402184150c0a 0xdcc382874b0186 0xbdc48b43eb8eaa 0x116c5e5852f0ec6) (w 0xffe3ab87550d82 0xffc08783eb1135 0x78c18b874b0eae 0xf1400181f50e0a))) (q (q (w 0x13641ce83991222 0xfae09b80830786 0xbf429781091435 0x5ac3a6815f0d82) (w 0xf0c3aa839907d6 0x1d2c09b81e31222 0xe0418003062e 0x221a18bc9e90ec5)) (q (w 0xbc21f5c3cb079e 0xc644a5844b0c7e 0x2a041a343ff88e2 0x159c2fa8a2e8807) (w 0x104c06780d5020a 0x101639f838507ba 0x1bba203c7f50679 0x103639f84151372)))) (q (q (q (w 0x112e3bb82c10ec9 0x1be4234c9930ebd 0x1d7c51f86f888d7 0x1f140838772891f) (w 0x134642484468977 0x134e46a81f713fd 0x2e7a1bdc37b098d 0x954224450d90c6)) (q (w 0x15064358b0e8a23 0x35c3dc458f882a 0x17ee1d28b148b9b 0x97612e826311cd) (w 0x2c8a155c2ab1491 0xafc53946118fee 0x18de041848e8c63 0x209231fc93504d9))) (q (q (w 0x192e0f9823103a6 0x7cc27083bd098d 0x193e0588960877b 0x18442758a810505) (w 0x1a2e11b89228c23 0x1aa606b8871147d 0x1a32382c24f01c5 0x2fa43bf47318d7a)) (q (w 0x1dfe0f984dc8e73 0x2f223c9c6070f89 0x29c23cbc3dd08b2 0x1fec4d447af883e) (w 0x1ef606584148f6b 0x12f428a47f58842 0x201e25f83be897b 0x1d72404c9d1073a)))))))))) (q (q (q (w 0x51451644338866 0xc6459089fb1476 0x14362868982905f 0x21960328b81168d) (w 0x2a2a435c37704f1 0x4b4313487d835a 0xc8447348838256 0x23c603f81569143)) (q (w 0x82a479cae302ad 0x4945d9420b895e 0xdae1dd836a91eb 0x244a108c2110efd) (w 0x6cc00343bb8556 0x6ce25281ce800f 0x2820e7c14b10c9 0xef441240a1869e))) (q (q (w 0x134e00584d2877b 0xeba2aac4b10aa9 0x1d2410843398672 0x37606e8a9e8423) (w 0x2a421d7c91b0825 0x24843714749883e 0x23f6291894a90cb 0x2c92482c0fd0d9d)) (q (w 0x1bea489c3191116 0x168a1d8c6ef0762 0x1bea2d1c23b0ada 0x300a48bc6f1132a) (w 0x246e160883310ce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782645162543749576811622776838),(1,11745353782),(3,8412526041763293757582),(6,103366643884202),(8,1026919682631073939),(10,80273610948728),(22,11879637135),(23,1794183),(25,10134601863),(29,1049431081818857606),(30,1523798),(33,86),(34,11843327642267988451354),(37,284755831075894770665110487071),(38,126033247002113479417102347),(40,6420237140058287759494),(41,891808394335355014),(42,15167873163),(44,16616688715103144019930474951534026758),(45,1135039062660710570),(53,163421989087055435124835434502),(54,1187979),(55,1139540460647653546),(60,1302667),(67,85837127663791151585116177),(74,86448526675474818955157523),(78,846853145309220565352855535686),(79,282270278373146871828672757766),(80,2028471242300489109506482273075206),(89,120960977551507),(93,10604445719),(102,117570471175457090184601610),(105,13557440685),(110,788217356300263559),(111,10604445847),(112,10201784459),(113,1026919683100868776),(129,123615100291544634567647238),(132,1777718),(133,113643491624268673533354039),(134,1825580289944514897476308764278790),(153,981886983952629915),(154,878304192523108507),(155,11745443999),(159,61479310120983581664321861974965420066),(164,1585335794821455960),(196,80273610948643),(198,1342097980676988938),(200,13909362977973501091862),(201,6457112614357087371398),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(207,14905419600110310195234),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(217,33853797089752859659304994),(221,1324083581899038726),(222,1324087979945549830),(225,95668787273862),(227,1414224301640867890),(231,5608458765685466849295),(236,101716571013289),(242,299616552599018869327990562838),(243,4612208489316584456252),(244,1621357445551554600),(246,132506319184045),(248,139104395665589),(252,837765199746654346),(253,1558366973212639258),(255,1414190210337841178),(259,869297544232149049),(260,1139543212044009646),(261,130304208887976),(263,67704458129436442028851229),(264,124257364730029),(265,3247018808625449869326),(268,10588723865274370351130),(275,8892393559568301957176),(276,68915745429563624255717533),(279,1072108970797933207916078424086),(287,1080969473349263407),(288,37783211917454912755327005),(290,124259512303790),(291,76473450484243692709707933),(292,4612231017211802386520),(294,859166961513258265664530341919),(299,139104060145849),(302,1085473625149415538),(306,16174620817),(316,13288988831),(317,36272091640008663909163026),(318,11289920815357093109778),(320,12483723443),(321,12081062034),(323,226514227175512),(332,58639802121807689665331338),(334,139104060121269),(337,139104395993293),(338,8458230325794783856397525666996250),(339,3186787),(341,16980517033),(342,16980516913),(349,1139534415481241780),(353,940910600227007776968172994620),(355,1441187618846318617),(356,1441220608355999797),(360,84629271881429188815798289),(361,2028399433919380983149711151349784),(362,869296444452053106),(363,11677876337),(374,564558995484809328130700501135),(384,1441218405574606903),(388,123617277192009961460531234),(394,132504775688363),(395,1085488468623065142),(403,869295894897729693),(404,1139535513248047272),(405,9335115467920034455733),(412,34712057819312087065511462699363766470859855093794),(413,2398342468351354445850),(427,16443400338),(428,1597610),(431,14794739153262386675778),(432,9298239980426826743983),(433,1135030266098114719),(435,1135028616763613340),(437,15906595021),(442,179225227747334),(444,13490045063),(445,1044959371854135431),(454,13288857755),(456,5239285192883954139162),(458,85766269509660),(459,104576695600647841765384221),(461,2804242894467625213962),(463,132505849667754),(471,5131994359914411246737367526473750),(472,916141521358084541188770512926),(476,4612208495362153349176),(477,1139543212178178193),(478,1044959370914685094),(480,13557153863),(490,12550758446),(493,36574286124867380446683161),(495,1135026960918650973),(496,12470512453668838203410),(498,14832787602),(499,12765583798203610259485),(501,14315123814493300736017),(506,517249969341432039186687935647780430217282),(507,13651113095329869389874),(511,9335065931622668263578),(512,1139531116543705242),(513,72542670466868099532832912),(514,56826829556904488068081402730051264539),(515,2398346976348290105366),(516,62476231120297846563851675032787419202),(518,103371201069098900751310918),(535,98967590600758),(536,96768768655505),(537,131954348646454),(547,1425454),(548,96768768688297),(549,864793386929299511),(551,139102919286941),(561,123315045737123898500644930),(562,102816082509885),(564,4206254013406440054810),(565,5829684586034089213978),(566,2066283061724846432270),(567,2332704912893443004169322554933273),(570,1302663),(571,8412710713539151020189),(572,9335079443522806939842),(573,138554573078747),(574,139104059367485),(575,4464634531228745654297),(577,11437499272096353927190),(580,846779546028187787),(581,9335079443521531822237),(583,1288116362497679374),(584,1794246),(585,1135030266030686301),(592,2900067),(595,33853944681719847509622818),(603,1932112966128984152),(605,8855419042361449373723),(606,132504507252903),(615,13724936101522781667380),(616,102816283836462),(617,102815008768139),(628,1639371844329504812),(630,5276061572045281157142),(632,16980222122),(633,1026941125792465090),(634,4612208489316382900253),(635,450406147259170843),(636,27506272499037494252396573),(638,26106265646),(644,12987070842172886155325),(646,4611951758295274070038),(648,132502896591017),(651,1085495068377850032),(659,3579078226249758760989),(660,102816082411559),(661,76169411027718040785748122),(663,27808651491857247890653213),(664,2398342468350616248334),(665,1621353595046060072),(667,16913440980),(668,139104395690157),(669,1134992874514653275),(672,12654984380961251581974),(680,2398328957551734112270),(682,9335156015711991300290),(683,188022327369750),(684,11812593799),(685,1067480668660351142),(687,626470506071740400000493387957),(689,14351864145614343323654),(690,96768433111086),(691,14499438098204019736582),(692,14315123789751604543522),(693,14942159955973048975366),(694,14020966716625669070901),(695,15089887040847405711394),(696,3449143),(697,3209985700644520189978),(698,3514655),(699,3547451),(700,1860050425496748082),(701,14499591230488700059682),(702,837768498281513018),(703,3481873),(706,3350805),(708,3449113),(709,3514649),(710,3547417),(711,284752808613717738307371589654),(712,3416349),(713,3514653),(714,3383583),(718,37783396492986989851140125),(719,3547423),(720,8412701696994047139994),(721,545876061361665667304111665923973613715490),(722,14499591248083033849922),(723,26576027694),(724,26307592238),(725,1139516821147631770),(726,1751925546499235846),(729,3350823),(731,3350827),(732,3383599),(733,14765744323),(734,3186995),(735,96218677321867),(736,842268248410013742),(737,1589801458478759958),(739,2066283061724846407694),(741,3547447),(742,62675854024727),(743,3383611),(744,3416379),(746,1585333595798208599),(748,14020088512500852293692),(749,80273610948675),(754,3547457),(755,3187043),(756,12987588745134581932049),(757,33853612676368513775452206),(758,27381334062),(759,14942313105852063088706),(760,15052993570294320398402),(761,3187015),(764,7017961338679986579646068434395163),(765,15168037003),(766,37783175050993312446734358),(767,3318097),(768,3187027),(769,123158187999289),(771,34760196396652087829258262),(772,3514711),(774,2842945),(775,1292583126337929242),(776,626455997449087350175765250192),(777,3514715),(779,96217066496030),(783,3514721),(784,103366643761299),(786,3252579),(787,80273610948722),(788,1080944184179867760),(792,2398324453952106733582),(795,10552325818719385870350),(796,7707625169460437396075983185444930),(798,702641815480746012),(799,594269253827259660749346308238),(800,9334921798841869369497),(801,47758178076820217367035918),(802,11585118278274758623261),(803,102816082509963),(804,1441187618846343197),(805,102816082632846),(806,3416435),(807,8043586647342552670351),(812,10201079865),(813,12765561280206010277917),(816,37783396443450693089165368),(817,3394610782210705539086),(820,1292583676697788442),(821,123152886054929),(823,34760196392146838866862102),(824,10551947485560401289245),(827,3383667),(830,1080987066475610142),(832,2629919),(837,139104395534385),(847,6973711486325084610614),(852,3210102802481504575502),(862,12618090910408166268950),(879,122408351372412926619615298),(880,1794249),(890,810742502202261534),(895,15237528569424879747159),(896,80274080784430),(898,72846193157825370428661928),(900,14698274961),(902,864771402066083904),(903,14698561690),(904,4612172457219889520669),(905,11806780981873840971830),(906,12886147129),(907,98967590600790),(909,981864992377716826),(911,1008886590141939808),(913,3652752582862803386374),(915,544997683224911928),(917,8892393559566422908984),(919,1135006073687965820),(920,846816878641549360890871201808),(921,9298140864396686942298),(923,37782510941183410327478320),(924,103371201222221288081719318),(925,119858445295706),(927,12618090910408166268998),(928,4612122915974116999197),(929,4612122915974116933661),(931,8892357570357997478059),(932,4464634536726975143992),(949,1008908579233275962),(958,9335079445721964413122),(959,129757540212911),(963,864790096045736000),(969,4868318081494279149040043335278614),(971,309519770017737215012013072406),(974,37783396492985339442855992),(976,10551947485558790660121),(982,1135006073687965813),(983,12987070844371909402653),(986,39881383675577487804458058596901117974),(990,12617969311017995788313),(1011,124806650757288),(1018,12618009843414642122777),(1019,16443138194),(1020,11437373169657520209951),(1021,1080987066072694873),(1022,1288079525166702614),(1023,4612208486566060294173),(1024,14161445043),(1025,3449209),(1026,3088705),(1027,1859786),(1028,1974477),(1029,1441187618644942863),(1030,188568324718606),(1031,2892063),(1032,3088695),(1033,120407194779787),(1034,8855306436980622762014),(1035,921139219441970303187357958226),(1036,4464634531777360625712),(1037,14765744338),(1038,1933507),(1039,1654855),(1040,13557260427),(1041,1679502),(1042,102816082608270),(1043,8855419025868775497821),(1044,10551947485560669921311),(1045,8855301932278463569979),(1046,1163335),(1047,76472048338016765945921694),(1048,1288079525166702606),(1049,11437526296992653131814),(1050,11806479192865622130736),(1051,1288059732078305294),(1052,2629947),(1053,68312352435422231763599516),(1054,36574286205938771480477778),(1055,86321931223104),(1056,8154325639884241059904),(1057,16980517096),(1058,111610899939356),(1059,2398346971950243561486),(1060,102816284008602),(1061,3383607),(1062,37783396492990289057349692),(1063,80273610948694),(1064,29319808829440772280672285),(1065,3121523),(1066,36573585126071831024336951),(1067,19647110851797799667941390),(1068,1017933924792647818),(1069,37783396492986988710199325),(1070,3383643),(1071,3579082731499056414746),(1072,2842939),(1073,2580767),(1074,864777997994369054),(1075,2629943),(1076,1445686270402805782),(1077,13490315423),(1078,16980418780),(1079,3449175),(1080,1292580927314640918),(1081,3247018808625449877526),(1082,3383639),(1083,3088727),(1084,1292563883072307222),(1085,1292563332980850710),(1086,139100771688618),(1087,15033114678),(1088,3416445),(1089,986391133134307442),(1090,96768768688287),(1091,14315123807345938333762),(1092,138554572242991),(1093,16980418748),(1094,96218408804491),(1095,3579082729848245289008),(1096,986391133402873998),(1097,102816149790886),(1098,788217356300238987),(1099,842269348257251467),(1100,129755929600175),(1101,96217939001494),(1102,1085473625686343855),(1103,564566551271195428713596698780),(1104,9334903784443024310386),(1105,5866762749257175728218),(1106,3416411),(1107,2842967),(1108,2398346977998698528794),(1109,12765664863547799822362),(1110,1134992872366907451),(1111,837755300248821821),(1112,37782916774043986845720624),(1113,132502896615590),(1114,2398328957551734079502),(1115,8265123215508995563547),(1116,842269899086880907),(1117,9298023808193931870364),(1118,96768768458887),(1119,13557538989),(1120,1163399),(1121,16174096433),(1122,215509111463942),(1123,1441187618644942865),(1124,1139541007517220880),(1125,3039553),(1126,981863891188064346),(1127,195),(1128,11585253399457786454071),(1129,4612208486566060326968),(1130,102816283877515),(1131,3039543),(1132,15200990917880462188600),(1133,284755528844466903999817465885),(1134,102816753819802),(1135,93696068076206599713513494),(1136,12618469225971206258775),(1137,16617236399593237087901235419493253126),(1138,2028404384168011861222355525255174),(1139,98967590600818),(1140,13872496542212319518776),(1141,13872496542762679066649),(1142,1134993975368638494),(1143,9298023808193931911324),(1144,87421510402183),(1145,6936818032266620067982),(1146,842260551895662620),(1147,132506721984687),(1148,11208343687),(1149,13651153631026661179442),(1150,1139531664957333621),(1151,96218677100679),(1152,76170591763467142023053466),(1153,83567246254135),(1154,8264843959346414444571),(1155,53332287078425),(1156,13557424287),(1157,309521584070553912365539541018),(1158,1008893734148317239),(1159,14698463374),(1160,1794190),(1161,9334921798841533825192),(1162,139104396001450),(1163,12987516721075648184345),(1164,102816149790862),(1165,480377258981699927665851908134),(1166,139104597450972),(1167,2398324453952576495638),(1169,139104395591849),(1170,13651108582383788974135),(1171,79169199742992),(1172,76472970792326687528386754),(1173,1441231049958326319),(1174,37783174906860530037088278),(1175,72846488039973085749190712),(1176,139104060407989),(1177,103915594293390),(1178,96218677321870),(1179,11585073225236054728730),(1180,9298140877039728304144),(1181,16443408563),(1182,16175169737),(1183,131949046538257),(1184,842269349196808334),(1185,14698438810),(1186,120960977428619),(1188,124255954870343),(1189,1139544860908855483),(1190,1080959577744744497),(1191,9298239962829606625341),(1192,8412728729038447247554),(1193,7084252354570109820987),(1194,8855301946026721869968),(1195,13872496542762007986201),(1196,113643639274792352479641625),(1197,96218408665227),(1198,111063963394207),(1199,2028404386284037923462673126735878),(1201,139104060383445),(1202,8855419025868774957083),(1203,1139544861244612796),(1204,648548036309671951),(1205,783705503623798799),(1206,1139543211641249949),(1207,1288077324264357913),(1208,206716307021912),(1209,26296350451642499535708185),(1210,1441220604597829661),(1211,2804242887868810346502),(1212,986391685037965471),(1214,8412728726838417309849),(1215,873796744135131270),(1216,134702725243050),(1217,1288061931101593622),(1218,12765709902292852490266),(1219,1269899),(1220,128104917229738),(1221,10588976081698453446681),(1222,2066283061724846440470),(1223,14765744282),(1224,3247018815222519611406),(1225,3247018808627060531226),(1227,113652309244507547402698824),(1229,14698029195),(1230,13557424267),(1231,1139540462862344379),(1232,15101296729),(1233,1288077325875011610),(1234,117269494144196338226946082),(1235,106114683740217),(1236,66196141802114400809312278),(1237,15101288653),(1238,1139516266358054976),(1239,11677868086),(1240,10551947470166701629457),(1242,123709756711122),(1243,869297544366366874),(1244,119852807479319),(1245,26296534905579585715617823),(1246,299616249518986732073845473305),(1247,1042471548207216034318083653688),(1249,2398342472748662759446),(1250,16174678189),(1251,1135039062661095628),(1252,4611978784841981575194),(1253,188189554585013794579136241670),(1254,12617969311018801094687),(1255,34758794281953104282992662),(1257,1288114711418036255),(1258,13318999627365622546498),(1259,12618009843415447429145),(1260,58639802126322834567553158),(1261,215421213946507966182945185807),(1262,4464503924087350042638),(1263,33853944717761840547381292),(1264,7626953570371634206016490371997718),(1265,4381495706021261461097490666356870),(1267,12765709898993713274909),(1268,139104395952309),(1269,1139534415481356435),(1270,1819479540909793286),(1271,132506990493897),(1272,132506721984657),(1273,7158124910807975280774),(1274,132506319544525),(1275,13758750865),(1276,8154447280511064170674),(1277,1139516821147566234),(1278,12685041810),(1280,102815746965650),(1281,139104395927753),(1282,1022428178638299278),(1283,120960977633482),(1284,124808127111310),(1285,106115422855322),(1286,1441220604597854264),(1287,1441220604597854256),(1288,16980074669),(1289,103366643843242),(1290,139102986281117),(1291,16980516969),(1292,102816485294234),(1294,981871590655615111),(1295,103366643802266),(1296,1288059732078313497),(1297,309521584070549423607439925273),(1298,20771215915288153484462613428554760226),(1299,614471),(1300,111063963394187),(1301,16980517091),(1303,12619041168280206852168),(1304,13651153631026661310546),(1305,837719562094108699),(1307,139104395985113),(1308,1654985),(1310,1008927827197239452),(1311,1288077325875011598),(1312,9298239983722609852550),(1313,788217355763269766),(1314,9335137994166119268546),(1315,15034163405),(1316,16980517040),(1317,1540340479873966102),(1318,284755528881373903497284042786),(1319,12765583798204147130397),(1320,1711436585461579836),(1321,1441187618846277661),(1322,34759975017706601956188174),(1323,27808651550416138681237526),(1324,13557424263),(1325,3357703786016605945871),(1326,111829881506892948957519927),(1327,13288292406),(1328,68727329415222),(1329,139104395698349),(1330,130305416847502),(1331,111829918476942290041921591),(1332,11437499272096421175334),(1334,129757943210096),(1335,8043645193034236928064),(1336,1585335794821431325),(1338,1288061931101593614),(1339,131954280759343),(1340,3209985700644520189966),(1341,76170628652458287556034715),(1342,11031450212346624032774),(1343,797233348962942992),(1344,1080963428250927248),(1345,8412584591307564245134),(1347,34760196396652087829258266),(1350,139104060145844),(1352,4464634536726975152184),(1353,986399381686542483),(1354,102816753819818),(1355,8264857502583775559738),(1356,837748703112208442),(1357,981868288160776281),(1358,8265123232005697019962),(1360,986391685037899935),(1361,1135026963334570077),(1362,79172488536161),(1363,1134986279055695888),(1364,8117553791810533376114),(1365,124258371461295),(1366,8892141388779454971934),(1367,1139516821147680944),(1368,139104597450940),(1369,139104597450813),(1370,131951998918686),(1371,1139541008456212510),(1372,34760196392146838867107869),(1373,837753099548024890),(1374,83568857112630),(1376,123155503587415),(1377,37783396492990288788676637),(1378,15033630809),(1379,1670904189016703036),(1380,1008889887065841751),(1381,9298167934925336166493),(1382,76473450407667105881620661),(1383,11745288327),(1384,37783396492986988307562525),(1385,98967590600824),(1386,103371422700243763445039126),(1387,12618581872587074895894),(1389,131956428505135),(1390,8043492070650799120522),(1391,68915893012529460567990440),(1392,15906422955),(1394,9335115474518849102011),(1395,1139543211641413819),(1396,139104395731113),(1397,13651113095330339184727),(1398,1135039055613829232),(1399,981870489063276637),(1400,65893947393870761792094364),(1401,10201276470),(1402,873801694353686703),(1403,11745443975),(1405,1085463728873414798),(1406,103367622207080622914215958),(1407,188022595977283),(1408,1135039062660751530),(1409,124826055505240290765250582),(1411,16174817449),(1412,106114617524393),(1414,106115422871721),(1415,11437499272096421175318),(1416,981886981401468955),(1417,8375664084311025746090),(1419,846779546028318867),(1420,837753100084912186),(1421,981870484633411611),(1422,1974501),(1423,3039519),(1425,1139544861982597307),(1427,1134992876058189917),(1428,83566574952471),(1429,1008905284121591904),(1430,711654509138894875),(1431,10552375365460568563734),(1432,837756402310529047),(1433,10200801303),(1434,11437373169657520111647),(1435,85221950144632),(1436,3210026233041032364057),(1437,1540309143792574486),(1438,94911671369464737698267180),(1439,5111707018198229858482824394784815),(1440,710595718614070529746301829142),(1441,2398328957001978265617),(1442,284753715345052492021589286929),(1446,34759975017706603835285526),(1447,1324083581899038743),(1448,123617129618052973334986786),(1449,1794119),(1450,12766061180315008196639),(1452,1794063),(1453,86446239720610822038478870),(1455,1187975),(1456,15827824379233628250134),(1459,96768768688267),(1460,14765744275),(1461,102460152853917130836795426),(1462,68312426362018359441178758),(1463,1080947480969617497),(1464,15100256345),(1465,8043483056850581823504),(1466,16174915754),(1468,11585046203638290464813),(1469,96217938968603),(1470,16107110447),(1471,14698274975),(1473,102264782659642),(1474,16107061295),(1475,9298140883638609731611),(1476,1022419930287661190),(1477,86446239594516636052111407),(1478,869298644482064504),(1479,869298644482064498),(1480,22951780374),(1481,9298240007367478976682),(1483,1135030259722166361),(1484,1414224295265525786),(1485,1425521),(1486,11584825526706189361181),(1488,1414224295265525810),(1489,1008905284121591897),(1490,14697603155),(1491,131956428636249),(1492,123157785288762),(1493,981871590654828571),(1494,139104395731119),(1495,37783396492987538466078749),(1496,87421510402193),(1498,842260551895662712),(1499,309521584070576447957808717883),(1500,9298023790046486437952),(1501,37783396492990289057341500),(1502,132502896590993),(1503,13288988817),(1504,14698004615),(1505,8855279415932480438384),(1506,445875056015392774),(1507,12765561280206010277919),(1508,3394610782212584628246),(1510,175932061524016),(1511,10551947467966604615705),(1513,132504104607790),(1514,11621863147636018077725),(1515,37782289463144991978414094),(1516,123154966921329),(1517,648581026087968817),(1518,96216864931856),(1519,716156463526002802),(1520,16107552882),(1521,13288857646),(1522,13557293102),(1523,981847394889228315),(1525,58639506973911307412193423),(1526,309521584070549423609117614102),(1527,26297162157915291007500302),(1528,34759827313132582266462234),(1529,1400667868462891030),(1530,12765664862997775466522),(1531,132503030800430),(1532,93469629595694),(1533,864774697177841687),(1534,83570937487383),(1535,3357676757270472679438),(1536,2398324453952576544793),(1537,11806790008317904691256),(1538,120408536989843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248635182cf0eed 0x1d2a4a3c8650df5 0xb043f5444b8896 0x28324b0c75d0f12) (w 0xc343bc497b8582 0x1c124cac8ad0d86 0x2fac11a470584aa 0x11341f284509333)) (q (w 0x22c617f88b087cb 0x129a317c5f30c5d 0x1244bb4205840a 0x13824d9c0250136) (w 0x2fba105c4db0416 0xefc1b983c300be 0x48401a81929383 0x2bbc3f84035904a))) (q (q (w 0x218643089368327 0x11fa4e8c27515a1 0x20ec22349e587ba 0xbcc32782ee9077) (w 0x3d459686c28c9f 0x1b4c364877c93ff 0x287c2234a1b890e 0x2c6c4ff876c945b)) (q (w 0x19a6334814c93ff 0x174458789a7126d 0x269e2cc85710b2e 0x248a519ca330ea9) (w 0x109434d4a3584aa 0x17cc2c04a3b8df6 0xa2401c80bd06ea 0x162407480eb07e2)))) (q (q (q (w 0x5444ee85990146 0x162407540a3884a 0x54405185990036 0xb1421280c708da) (w 0x23ec13a86c08147 0xfc616286c08513 0xf7435e88a70cb5 0xfc61f886988cb7)) (q (w 0x104a1acc1f306b1 0x237e43a884b11be 0x29ae3ab85730de1 0x14a602f85290ec9) (w 0x172c41b87fd0566 0x141c2a24a738b3e 0x1c545398667150b 0x111c352878d0e9a))) (q (q (w 0x26b43c74a8989f6 0x199c0a485451512 0x1e342158a730c46 0x1a943a680c70e2a) (w 0x7c020810c935b 0x53404a82b3161e 0x167c2c685cb106e 0x149453885430cce)) (q (w 0x1c2c3bd88430f1e 0x14a204ac0c70856 0x172c41b82b3161e 0x1c02086c0c70b3e) (w 0xe8448886870166 0x132404a878907a2 0x199c24d854508a6 0x26b43c0810d0c46))))) (q (q (q (q (w 0x1d343c6842b042a 0x1e2204ac6a50e2a 0x13243c788430a0e 0x199c47585450a4a) (w 0xe2c471410d8856 0xacc00f80670a53 0x20dc0a680eb01d2 0x4342cf858d0b96)) (q (w 0x1dec3c2849b075a 0x436063842b0e16 0x172c41b82230565 0x111c08686230b3e) (w 0x1e3435280c7012a 0x9a204ac7150e9a 0xea086ca490556 0xe94514403b83c2))) (q (q (w 0x1c062928a6683c3 0x1aca3c2c1070881 0x26b637c87b912de 0x148428e83dd0e65) (w 0x1f7457587b28e67 0x12a625484a30f82 0x1bda019c02b0065 0x1c3a3d9c69100ca)) (q (w 0x1b12539c0af0156 0x22ec50f4397872e 0x7cc57b4a899092 0x2552545c4fb088e) (w 0x17c35449558352 0x148c3a44a8f86e6 0x178417b89be953f 0x7cc60186210bbe)))) (q (q (q (w 0x103c33b88fa937f 0x1b0255fc92d0bba 0x2e643614ad996a2 0x138c2a5889909be) (w 0x1b0c1828ad88a97 0x18f2182c6bb0da2 0x18f64a281f315ee 0x128421484cb1079)) (q (w 0x10a6292862d08c6 0x15dc440854b0a9d 0xa22231c6670cbe 0x132e2928501158e) (w 0x14fa2a5c41f0d95 0x152c18284630996 0x3c431e86c30852 0x206c1eb844d0166))) (q (q (w 0x1b4427d86bf108a 0x14ec22985250d8e 0x127c23d43058a8e 0x19dc40d83d70a36) (w 0x151c27f85430cba 0xc1424c86d90a4a 0x1b642a384530926 0x152c36c43058d9e)) (q (w 0x1b6418282490d9e 0xf5c4da84f2860b 0x26ac23d849f0a36 0x9420280008853) (w 0x10f414480490136 0xf7421d86bd0e7e 0x1b2c21486cd07ee 0x19b443a885d0cee)))))) (q (q (q (q (q (w 0x1b4c29f85010a9a 0x13fc36386bb0d92 0x10f2000c5250a8e 0x10ec35e873f1366) (w 0x10a436683f707ba 0x1aec36486d30d96 0x19dc440854d09ca 0x197432f887510ba)) (q (w 0xc142a384ff0002 0x1b02000c6d90a4a 0x963618bc7049a 0x19a44df80f11401) (w 0x1afc0f986c9072a 0x9436080d709f6 0x9636c85250d96 0x1a64012817d0d89))) (q (q (w 0x1b6418286cb084a 0x2542012c6cd0002 0x94024c49106ee 0x1b4c24e81650d72) (w 0x1b2c21286990d92 0x436c83050832 0x1b34024881a8003 0x1b2c00083d707ba)) (q (w 0x618286c90da6 0x961f889590d31 0x1ae436282c10ff1 0x1974012816502fa) (w 0x12632986770b96 0x1b4c38084290d99 0x1b2c29285470d92 0x1b0436582750092)))) (q (q (q (w 0x2662126c4ff0d86 0xd843108b010982 0xfda144c1f305de 0x149413780498092) (w 0x149402443618d82 0x2fd403189ca8093 0x19442cf861302a6 0x2e4c26e43f18ca6)) (q (w 0x9dc1f8851a87ef 0x23d435c80d70092 0x19ec1b0884901e2 0x27941ee869902f6) (w 0x1b0429286bb08ba 0x2114059863c8093 0xfdc24f80490d9a 0x9340f98a8b0512))) (q (q (w 0x114c27d86bf0d96 0x13fc36483050002 0x16a000c5470db2 0x1ff2024c1f30422) (w 0xd0c56f405b818e 0x93621586608423 0xa2629287490085 0xc1622c824d0d66)) (q (w 0xd8622989e907bd 0x1e2a1f8c55b077d 0x10160bb817517b6 0x13c02b8a0912b5) (w 0x18841798af70332 0x1240f98b0d171e 0x1d7c48d87ee8853 0x193c1378235036a))))) (q (q (q (q (w 0x1e2c0f987a505de 0x11762e6875e887b 0xcfc2ee8595029a 0x2f7448c44638f16) (w 0xbdc23182370496 0x3c43c586f9087a 0x132e0908626887b 0x220c5c4843d024a)) (q (w 0x1f403b8626887b 0x282c58388e680ef 0x189a03ec2830242 0x9fc179812508ea) (w 0x1fc203ec07d0626 0x248c2e487c7096e 0x32c16c82b10e1e 0xa5440087b91592))) (q (q (w 0x9bc3af82b7068a 0x1acc175816b0fa6 0x170a25bc07d02c6 0x2b040658a71058a) (w 0x18443dc87f10fde 0x5ac3e9826f0ebe 0x1b5c0b186b302ce 0xd1c12e827f02ba)) (q (w 0x1f603e82e9096e 0xa0c14a81670805 0x2ec2141c07d13fa 0x1f4c55282958242) (w 0x1fa414180ad02d6 0xb143f7407d80fa 0x5f4359846d0507 0x81c0c142e98ebe)))) (q (q (q (w 0x1ee2072c0e508da 0x165430c82078baa 0x2b2c3f785cd02a2 0x9743af82b7155e) (w 0x1f4c05880b504fe 0x12de2e685c68807 0x394359816f0806 0xb5c3f4825d05d2)) (q (w 0x19413f826f0ebe 0x1d1403e86f90d26 0x2f3c38787c681cb 0x31c15885c90aea) (w 0x1acc0b986d70506 0x2c405a80e502f2 0x1f437c826f0ebe 0x39648887c68163))) (q (q (w 0x1a4c0b986d7179e 0x172402f80650aea 0x1d7c06382b108da 0x9bc03e86f90506) (w 0x1fba12ec75f0e8a 0x2ac43f887b90f5e 0x165427d86190fd2 0x1b5c3af85cd02a2)) (q (w 0x5bc37c869300ca 0x1acc0be87d302f2 0x27f403e874504ba 0x21e203ec0b10fee) (w 0x2c60638a21058a 0x5f422982070fa5 0x81e2ca861915ce 0x5f43e987af0f71))))))) (q (q (q (q (q (q (w 0xb5c3f482070fe2 0x1b5c2ca86190fde 0x123c3dc420782de 0x81c34980650296) (w 0x1be2103c74502f2 0x1f4a103c20702c6 0x1fbc162824d02fe 0x144c26484eb0fe2)) (q (w 0x1acc3af89f104ce 0x292c029425d8f8e 0xbc43f78a1d084a 0x2f3c2cc886f0f72) (w 0x1acc3af814b018e 0x81c5f0825d0f8e 0xbc2029c6d700fa 0x1be446a84750996))) (q (q (w 0x2e3a029c07d00a6 0x2f840298283960e 0x52456487b880a7 0x26dc0a28ae70fe2) (w 0x19441b85950c32 0x5740bb86f90fa6 0x1f1c359875f00a6 0x81c5f0825d0d26)) (q (w 0xbc2029c74500fa 0x1f65f0807d0506 0x1f40a2c02f1105 0xea41e9405380a6) (w 0x22c2ff804d0072 0x86c02c819f12be 0xb7418181b9036e 0x2d04159827304e2)))) (q (q (q (w 0x15fc3f782c50162 0x16642cd84fb0ae2 0x2cb406380650b2e 0x1acc37c86d71716) (w 0x1c940be816b02ee 0x1f1c3af87dd0f46 0x14c3ba8693092e 0xc1201cc17f0e8a)) (q (w 0x1fc40bc86b3058a 0x144c26484eb0fde 0x13ec3f4826713e2 0x1f4c3a2804d8ebe) (w 0x277a02cc7c70072 0x107420d83f503fe 0x26140a485d50752 0x41c3ee87a308b2))) (q (q (w 0x22e515820880fb 0x1fa43dc807d0fe2 0x174445288810c32 0x26c42cb859509f6) (w 0x1d1437c80590d26 0x1f4c3e380530eea 0x22c3f440598072 0x1f6029874509f6)) (q (w 0xe141ba862f03d1 0x1fd4159824d0372 0x107c06582c505a2 0x21d431185cb0b1a) (w 0x22e22c85d50c32 0x1fbc04581630d65 0x1fc427d804d0d26 0x1f1c3af874500fa))))) (q (q (q (q (w 0x1ee402c80390fa6 0x91425f84908073 0x3aa01cc03900a6 0x107c3f7404d8112) (w 0x2743dc40538f72 0x6cc300835d070a 0x8e411d82930ad2 0xd0419e85430a8a)) (q (w 0x18742f288751006 0x1f7439286230c32 0x1e2c16784370e8a 0x16616b842b0072) (w 0x1f61d0802f1551 0x266c02c849b08a6 0x1663f786b30856 0x1acc044c42b0fdd))) (q (q (w 0x3b404980bc8117 0x6cc1c7852d01d6 0x9342a1858312ea 0x1fbc2b685a3059e) (w 0x8dc11c8a490fe2 0x1f1c3a287dd0e4a 0x188c2c685e509fe 0x1874401861b1102)) (q (w 0x27601c878b0936 0xd040cfc2cf0fdd 0x126c31185e5013a 0xeea04ec0390f16) (w 0x114c22c87f113d2 0x2e143e387df013a 0x16435980890e8a 0xe40cf878a80b3)))) (q (q (q (w 0xfe44ea85328113 0x126c3f785430a8a 0x17842f188030c3e 0xf3c0458089118e) (w 0x1acc3ee87a30796 0x16434980390f16 0x1d04267409d8e8a 0x17bc2c28657017a)) (q (w 0xfec04985430be2 0x126c07580ed0fde 0x1e8c1e583cf0116 0x200c01b819d0fba) (w 0x178c30f85e10b12 0x2741658693118e 0x1e2c3a286b300b2 0x10943dc40378072))) (q (q (w 0xddc1f840598d66 0x1d7c1b987bc8127 0x1354403409d898e 0x177443a87b9013a) (w 0x132428a81d30e56 0x231c2f088030a8a 0x1d1401c878b0d66 0x145413487ef00b2)) (q (w 0x151439584c909de 0x178440187ef00b2 0x1e2c3498745118e 0x2e1435980890072) (w 0x1e843a940598e8a 0x165435987c7179e 0xe4c28a40898df2 0x24442488951011a)))))) (q (q (q (q (q (w 0x1f7c0b487a50112 0xdc3e981750dae 0x3d44d6408980b2 0x1b5c044807d0f8e) (w 0x1b40b486f902ea 0x1e2c1a085dd0b2a 0xdc3e980590072 0x1f416187ee813b)) (q (w 0x17742ef80891102 0x5d436b8975061a 0x29243f880390f16 0x27411b851309c6) (w 0x16401b87d300da 0x1acc0cf8745170a 0x2d0a01bc0390f16 0x1be43af82c10b9a))) (q (q (w 0x1fbc01c878b02ca 0xdc3a2817b0d26 0x5241f683e080b3 0x2dac20f84130baa) (w 0x21bc2ee86190592 0x1fbc3f885990b2a 0x87422e8a4902a2 0x1f4c3ee8725046e)) (q (w 0x1ee404880390f16 0x1d140368b5f0c4e 0x22602c82d70fd2 0x524229807d0f8d) (w 0x1643e9841f0baa 0xd04160875e8123 0x1e2c04886230bca 0x27603687b90072)))) (q (q (q (w 0xadc05f808f01dd 0x13ac12f872b11ce 0x1fc452482ab146e 0x107c01c878b013a) (w 0x189c3dc87d30fde 0xdc02c806d16be 0xb044ed88b480db 0x1fbc03680c30ebe)) (q (w 0x1e2c3a287b90112 0x1b616b87e90072 0x13ac04985a11201 0x137c4c384b50986) (w 0x144042839f09c2 0x24441d0802f0922 0x1f4c3ef83d10fd2 0x1b4349814b00b2))) (q (q (w 0x188c2cf848e8113 0x1940a587d30292 0x1b434980890f8e 0x14e2044c74500b2) (w 0x24e086808f94c6 0x1f4c3dc841f0111 0x1fa404987f10fde 0xe402c806d09f6)) (q (w 0x58401b406d8e8a 0x1b5a044c06d0df2 0xe43c5830d02b2 0xde03686f9006e) (w 0x1e43f780910f71 0x178c30f806d0df2 0xe43c58037067e 0x1d140448693047a))))) (q (q (q (q (w 0x24fa01bc0390f16 0x1fc404486930126 0xe402c87d3006e 0xf440b287d2806f) (w 0xe60b087e90d26 0x130407080551129 0xe601c8037111a 0x22bc0af815b17b1)) (q (w 0x189a036c7e900b3 0x1b450f81210382 0xe417b8037046a 0x1640f98a1f02aa) (w 0xe63f482f7006e 0x1e2c0b3816b17b1 0x27a01cc7e90072 0x230202cc01705be))) (q (q (w 0x1ff43e3406d8102 0x3c450f870f0eea 0x35c4e689a307ae 0x21d43af8079806e) (w 0x1024333865d0b3e 0xdc43dc83e9083e 0x1d44fb83c506ee 0xf341e485070d26)) (q (w 0x1e943ef87a307a2 0x1fa43f7854705ee 0xa4402c4089806e 0x3a407582b10082) (w 0x16342e5848f1346 0x1d7c06b87a30b3e 0x6c2d640598df2 0x133c07582b30caa)))) (q (q (q (w 0xa4c1f785890ae2 0x15142a18599099a 0x199c03c89cd082a 0x109416280590c16) (w 0x35c17b8037042a 0x18fa00dc6f90ebe 0x287c441887d0c9e 0x1e2c45781f315ea)) (q (w 0x1acc0bd817d02e2 0x2243e987b90036 0xdc3d287ef00da 0x1be43f4854705ee) (w 0x20bc509401b8072 0xda01cc1f31556 0x130c51440598c8e 0x15402b804f104a))) (q (q (w 0x22619f878a80af 0xae018802b1049 0x189c4bf80ab1091 0xae01b802b0f4a) (w 0xdc015805700b2 0xc616282b28057 0x12da02bc1f3006d 0x8d402f884904de)) (q (w 0x7b202bc057006e 0x17344c140598982 0xb943af85d70aea 0xc1c01b823103c6) (w 0xc541e1409181e6 0x1b5c04886f8813b 0x260a048c7750fe2 0xcfc2ee859508ba)))))))) (q (q (q (q (q (q (q (w 0x64a055c237060e 0x260c2cb82a51222 0xd141a1875f0b9a 0x244055878b1506) (w 0x3cc3f880370fbe 0x2463ba86d70df2 0x1f6229807d0325 0x18ea055c7f114a2)) (q (w 0x1740c684e90b6e 0x5042a981fd007e 0x1a4c055807d017f 0x164410a807500f6) (w 0x165c2e882e51102 0xdc53a830701e6 0x1be43f886d700be 0x64a03ec7750122))) (q (q (w 0x2fa048c03716fe 0xcfc2ef85911102 0x8540f18231046e 0x175c2c980868157) (w 0xc1c05582e50676 0x96c04e4087806e 0x27601b808315f6 0x21c055c0fd01c9)) (q (w 0x1b5c048809d0d26 0x1f404187f10eea 0xf12043c7e9006e 0x1e2c12c8233097a) (w 0x1f401b8083010e 0x96404440878fd2 0x140c3884089846e 0xf0c1cc89110f8e)))) (q (q (q (w 0x1fc436b80370106 0xfc02e839a8123 0x504172843f03fa 0xfe2c885d1114a) (w 0xb942e7866d14a1 0x1dd4048808680bb 0x10943de407d80fa 0x5445ac87c6810f)) (q (w 0x29f202dc0c700b6 0xb8c0ff818d0136 0x474313409185ca 0x7cc4c0409d8232) (w 0xcfc11b8448817f 0x1be40a785950bba 0x7cc325805f02aa 0xdc0d481a70662))) (q (q (w 0x1e2c0a182f701e2 0x43618e88a081db 0x47617b823708c5 0xed428282bd094d) (w 0x300c19f856d0402 0x22042ee81410aa6 0x1d7c2cb85950b22 0x47448c805f029e)) (q (w 0x1c9437c81450326 0x1b5c17b80f10f4a 0x1fc401b878b0286 0x189a076c0ed021a) (w 0x49411a811d91f2 0x7cc07681550242 0x10ac28440ed806e 0x1acc0bb87d311d6))))) (q (q (q (q (w 0x22743af82d50fde 0xbfc183878b0dae 0x200c30c82e505ee 0x165c2cc85950ba2) (w 0x5dc03e4125806e 0x20c0a786f88283 0x5020a1c03700be 0x23920a2c54705b6)) (q (w 0x90c00e8061018a 0x1a4c0a7814d058e 0x5c40ba86f90d66 0x1e8c392807d02be) (w 0xcf40e682db0fba 0x175c2e785750bba 0x1e2c4e482ff05ca 0x53200ec547028a))) (q (q (w 0x24fc53f40c58b9a 0x1f4c01b814584b2 0x1a4a0c6c337003a 0xc1c36b83d102e6) (w 0x17600e87d300ba 0x1b5c3e3809d131d 0x174229846708b2 0x6342ac801d0fa6)) (q (w 0x5bc16c405d806e 0x6b40d3809d864e 0x1fa401b8143024a 0x6b404e419380ba) (w 0x3140ae86f8813b 0x8cc0df809d024a 0x6343af80370326 0xb6c03e805d0fd2)))) (q (q (q (w 0x142c3f4405d8a8e 0xea410184a6813b 0x261422c856d0aa6 0x13fc072833d039a) (w 0x17743368143013a 0x175c2e785750c26 0x1e2c4e482ff05ca 0x1c9400e87d300ba)) (q (w 0x1760448036803b 0xb942e785dd1492 0x122a044c01d0fe2 0x1e943ef89e9127a) (w 0xdc12a824f11ce 0x1e2c457809d89d6 0xdc0448a4904b2 0x22600e87f105b6))) (q (q (w 0x743f8801b1151 0x49611b878b0112 0xcdc53f8089127d 0x6363e98037024a) (w 0x1acc4b9816b0df1 0x22400d87b902fa 0x4940c681770dae 0x1e2a092c01d0fe2)) (q (w 0x26ea0a2c037028a 0x28343ba418d8582 0xb0401b87a51806 0x67616687ee8327) (w 0x1d421884c50789 0x67e01b83d10d26 0xdc1e88bbf0d25 0xdc02f86368367)))))) (q (q (q (q (q (w 0x514457833e836f 0x1f1c1f386150bca 0xdc48483990742 0x51609c82db046e) (w 0x706507860d1309 0x73648a84bf04f1 0x1fa43f786590e4d 0x7043f8808b039a)) (q (w 0x5743c541c1806e 0xe641d087c70382 0x56411b80371212 0x4940f181450dae) (w 0x226c57b84ca824b 0xdc015889703e6 0x1fc404e893e8383 0x574349878b0e6e))) (q (q (w 0x2ac3e386d702b6 0x8dc01b80830e1e 0x7043ba812501e2 0x2bc06d87b91592) (w 0x3c401b889b092e 0x7360e08775024a 0x1dd40ac81450dad 0x2b3c31341458382)) (q (w 0x1e2c48f81b5111a 0x2ac3af86d702ba 0x55c06181450d66 0x49407881cd00ee) (w 0xdc11b81c10eea 0x17242c5804c824b 0xafc3dc82b31592 0x125c061875f123e)))) (q (q (q (w 0x20c11981b50d66 0x189a0a2c037024a 0x22140fa810f0ab2 0x5143c541c1806e) (w 0x226c0ad815d0d26 0x51609280370382 0x174c16288031509 0x6c3af82e50fde)) (q (w 0x2243f887e90116 0x51436b80ab003a 0x78c35981f30eea 0x49401b8083110a) (w 0x22e02c822c803b 0xae01b802b1135 0x48403b88bd0c4d 0x49401b88b90056))) (q (q (w 0x1e2c12588a88057 0x1f40b187e90036 0x56444281e30112 0x584349802b0eea) (w 0x3c400e8037024a 0x226c0fa8bde8057 0x740928037110a 0xfb42f5401d8056)) (q (w 0x17541c0819f075a 0x21bc30c84150826 0x1f743d185990b2a 0xae3dc8037042a) (w 0x1dd4083890f0f8d 0x17c1198919098a 0x35c01589a302a2 0x14c3dc87ef0ebe))))) (q (q (q (q (w 0xae00e86f9006e 0x1de4888be70189 0x27a43f8819d1449 0x1f743d1872508a6) (w 0xd04127825511ce 0x17411b82590f16 0xdc12d8693079e 0x6741a040c58056)) (q (w 0x8dc01b82590f16 0x14f42a641258056 0x5163ee87a307ea 0x13ac2ae80bf115d) (w 0x5143f8819f813a 0x31424d8125040a 0xd0417b83cf0796 0x22042ee861900ba))) (q (q (w 0x1c940a785970b2a 0x13fc11b801d0df2 0x96c34982590f16 0x93c12a88e7050a) (w 0x1e2a062c02b006e 0x9544738259033e 0xbdc0158037049e 0x45c08e8824824b)) (q (w 0x1dd436b8a1f0912 0x4943f88a0f061a 0x1e2c11b805d05ee 0x176015803704b2) (w 0x1f7439283090bd9 0x189a08ec037042a 0x122431080ef0052 0xa601b831b0182)))) (q (q (q (w 0x96400e84970309 0x306015803704b6 0xdc0f980291049 0xfcc29e827a8053) (w 0x154c2a782a90136 0xa43ba809105c6 0x1e8c392811d0182 0x9643c584ff042a)) (q (w 0x18c127825511ce 0x173c15b841900c2 0x1acc06185df1102 0x17742ca814d01ce) (w 0xdc12d869300ba 0x1be4062805f0056 0x2740c24029803a 0x96424b80290fe2))) (q (q (w 0xac01b825b003a 0xdc12c878b033a 0x109c1f540298056 0x5343af87ef019a) (w 0xa41a085dd0b2a 0x8dc3ee87a30e4a 0x31403082590f16 0xac01b825b0d26)) (q (w 0x392014c01d0df2 0x179402e40918292 0x223a02ec0910c46 0x1fc44f4812508a6) (w 0x31402f802900ba 0x954127878b11ce 0xac11b803704b2 0xdcc23487b88053))))))) (q (q (q (q (q (q (w 0x1fa400e86f90366 0x34a014c0530052 0x1dd408387c70742 0x1be401b820d143e) (w 0xa4078802b003a 0x7422e86f880a7 0xe8451c85a080bb 0x24608386d70f8e)) (q (w 0x94432584ed0f15 0xbd417b829711ce 0x1be401b81f3143e 0x3c40158237003a) (w 0xae02e80530052 0xac3ba80f30121 0x3c400e86f90fbe 0x21bc59d401d8052))) (q (q (w 0x16544b740298b32 0x1acc37c85dd020e 0x10140b8815f141e 0x1dd400e87d300fa) (w 0x5043e9402b8fe2 0x6dc4884053803a 0x92c50785dd0b2a 0x1ee401b87090d26)) (q (w 0x14c3c587f10eea 0xac3e3405d8fd2 0x1ee4029878b00ba 0x8dc59c402b8fd2) (w 0x8d444286b3036a 0xb9437c81e302ca 0x16542e788290286 0x1f4c160833d0bba)))) (q (q (q (w 0x14e3dc8037003a 0x1ee40b5882d08d5 0x2da02ec01d0fa6 0x9bc1eb81330172) (w 0x15cc4ee813901d2 0x11ac31380a30b12 0x1a4c2cc86f901be 0x1d40a1808300f6)) (q (w 0x32c162805d00be 0x1e2c0be86b3084a 0x1d7c3ba87b900a6 0x10dc01b801d0fa6) (w 0x1be40af86d680a7 0x1b4029810701fa 0x1dd400e87d3006e 0x14e015801b0fde))) (q (q (w 0xe844f5899d0c4d 0xac02987c700da 0xae00e87d3006e 0x188442383190f15) (w 0x8dc37c862701ae 0x224c4ae8a2900be 0x2aac26084bf104a 0x1d7c01b81f30f72)) (q (w 0x10f402b86f880a7 0x7741de80830582 0x11240df864b0f16 0x189c310810d0632) (w 0x7cc0368053074a 0x1fbc015875f0036 0x6da00dc7e9006e 0x64c41285dd0b2a))))) (q (q (q (q (w 0x1fc43dc87ef0982 0x6c214878b0092 0x6e3af802b006e 0x59415880cb0d65) (w 0x15cc2ee86f91096 0x9bc3c582c10682 0xbbc11b825901e2 0x1f4c3d28af5143e)) (q (w 0xae01b81f3003a 0x286447387050115 0xac5c780ed1092 0x7cc28887ef0ebe) (w 0x6c3dc80370fbe 0xdc4c485148057 0x55c37c40538036 0x8ac1598b350186))) (q (q (w 0x8d202bc037036a 0x1ee40298057036e 0xcf42ee884b0b2a 0xbdc3af87ef0582) (w 0x9e2029c0370f16 0x1be40aa8235098a 0x1ee402980f11346 0xb0419e85dd0b2a)) (q (w 0xbdc3af80370fde 0x2ac36b40538f16 0x22400e87d302be 0x1be202bc77503c6) (w 0x17742ca805700ee 0x1d7c3f782c1067a 0x6c029878b05ee 0x16540db802b0eea)))) (q (q (q (w 0x1fbc160833d0bba 0x1d7c3c582f70f72 0x740bb87d280a7 0x248c473405780a6) (w 0x14c12c802b0666 0x17602b801b006e 0x17203bc32500f9 0x96402b8077138a)) (q (w 0xac00d803700a6 0x14e2aa8ab0806f 0x1f7c03e82a3148a 0x6c01b802b0f4a) (w 0x1e202bc01d0fa6 0x10942ee859510ea 0x1ee43af87ef179a 0x1be40b886b3006e))) (q (q (w 0x15c0bb878b02be 0x16a01bc01d0fa6 0xb3c3af833d0d02 0x29243f882ff0fde) (w 0x1be43c58037046e 0x5c4359815f02ee 0x6c015877500ae 0x1b1200dc01d0fa6)) (q (w 0x102c29b401d81fa 0xf0a015c49d0aaa 0x258c21a403796aa 0x221a02bc4eb1406) (w 0xb8202dc45508ae 0x17613a8a69042e 0xe40aa80350789 0xd618c8a1f00aa)))))) (q (q (q (q (q (w 0x7cc4cc822b1411 0x188401a84d506b2 0xc6459181f305de 0xd61288913017e) (w 0xd41a381f30019 0x7ac43e40358632 0x2a045574035806a 0xe618c8a13001a)) (q (w 0x15618c838d05e1 0x204c4788c05032d 0x1de09489791286 0x1e635880cb0eb9) (w 0xd1c0ef81f11225 0x1f618c826713e2 0x22603280a30425 0x26a2045c45311f9))) (q (q (w 0x19bc3aa81290742 0x2af40ae86c10036 0x114c57340918086 0xf4424d875d0137) (w 0x25ac0a885950c32 0xd434180910dc6 0x1d72048c043157a 0x2844048807d135e)) (q (w 0xdcc52f407d806a 0x1b8c4b5821314aa 0x10c55e803502d6 0x1f43ab801b0d42) (w 0x1f603e875702fe 0x6c0b588db0ead 0x1dc0ae87550d82 0xc6403e80c30176)))) (q (q (q (w 0x10c55e874f0e06 0x4a454983e480ef 0x246583891280fb 0xbc407889a3156d) (w 0x167c2e582b104de 0x131c1b984150c16 0x77c006825709ae 0x9841a382b703aa)) (q (w 0x245a006c4470632 0x264c43a869b0c32 0x1364229881f082a 0x2a5414e80f11296) (w 0x244c0b388dd053e 0x1364417409d82fe 0x2ae1e088728147 0x244405584fb12c9))) (q (q (w 0xd42238ac50086 0xa6c4fc848c8157 0x267c2ae832b076e 0x2aa051c3190146) (w 0x28c04e8aaf011a 0x2b1405d800d1226 0x2844021803500ee 0x2ae0bf817302ce)) (q (w 0x1ae433789110ddd 0x2abc04680ab0de2 0x3400d8173013a 0x5fc0b38ac50176) (w 0x2844021803500ee 0x99c0f88346811b 0x2ec0068913011a 0x10c0bf8167158a))))) (q (q (q (q (w 0x1dc50880350632 0x27940458606801b 0x1bec37886ef0117 0x2324591408d8d36) (w 0x279452a852300ca 0x274044868c813b 0x1a545a287c88113 0x19440640898112)) (q (w 0x27635586790d7a 0x4e4227808d0112 0xd40218183088e 0x2b1427f800d00ee) (w 0x22c366408d8036 0xa1c4a5408b8db2 0x2a42055c52311be 0x1f2416280ab0136))) (q (q (w 0x22e0ae808b0cde 0x22c34c866f0d55 0x7ec573408b82ba 0xac413782f101e2) (w 0x18141ee85cb114a 0x243456b87bf0c16 0x1dc18c80430116 0x22e046801b158a)) (q (w 0x1f414d84d91645 0x23404589791542 0x22e50880910632 0x25e40788a870d55) (w 0x2ac4229829b05e2 0x2c1c489801b15ce 0x22c05d80cb0d5a 0x284418c8043158a)))) (q (q (q (w 0x2074015408b80ee 0xc6402b84eb1562 0x10943e4402b8116 0x105420b83dd0d56) (w 0x171c21286fa80af 0x28fc55b408b8c86 0xdcc02b860b0b3e 0x77454684d7098e)) (q (w 0x6c540826b03a6 0x17245b086ee811b 0xadc15885c70116 0x6c18c808d068e) (w 0x13ec3d9408b8072 0xe417583ff0116 0x34508804304de 0xd422380770056))) (q (q (w 0x1cc2045c16b0176 0x95a048c1cf00ca 0x244046834714ca 0x287402b808506e6) (w 0x111c0bb802b001a 0xbbc0fb816b0176 0x21bc01a8a110036 0xbc407889a30b32)) (q (w 0x1dc02183190116 0x14d426c8a06811b 0x11c44b38ae50576 0x23455a40918632) (w 0x111c04582ef0122 0xac01a831902d6 0xf445b9849a8117 0x1ab40658ad6811b))))))))) (q (q (q (q (q (q (q (q (w 0x126c04688268123 0x26e304861f0122 0x13ec02a837d1785 0x15618c82f1088e) (w 0x1f4403c88270f25 0x1a6407d87228157 0x148406c80d10d3a 0x1af457f89d710be)) (q (w 0x2b14021873b07ba 0x23ac3e440b98036 0x148c28f83dd0d56 0x21d405c84531296) (w 0x199401a808d0c32 0x1dc006809b0ca2 0x22c562801b0156 0x1cf204dc0430056))) (q (q (w 0x9bc055809b09f6 0x10c33e815d00aa 0x22c562800d006a 0x157202ac01b0056) (w 0x1f420084d91276 0x113c0c1812912f2 0xd418c803900aa 0xae045802b001a)) (q (w 0x6c04e84fb0111 0x111c5998ac50086 0x60c09c803500ee 0x34045802b0296) (w 0xac0a58183089e 0x136a006c00d0116 0x2b32015c4eb0146 0x70c0048a1d06f2)))) (q (q (q (w 0xb40e9891304d6 0x58c0bc8aaf02de 0xd418c8a110c82 0xac489402d801a) (w 0x5f4557816f04c6 0x34508864102c6 0x136402883c28057 0x252a028ca811426)) (q (w 0xdec23c892906ae 0x2400283191116 0x287413581dd09b2 0x5e40b1802d00a2) (w 0x1904015816f155e 0x3401a83191422 0xd40158a811426 0x28443208179155e))) (q (q (w 0xdc2015c00d0632 0x207422283b7147a 0x267c2ae840b09b6 0x5f40b7888b0056) (w 0x2a02015c00d0632 0x5e45578a8d1086 0xd418c8a110c82 0x135c01c402d801a)) (q (w 0xac259802d09d6 0xae006803502f2 0x17a4400870f104d 0x35c0a885950c32) (w 0x2e6c3ae86910f66 0x19f456d85ab088e 0x2ac2016c4471502 0x16ac01687470536))))) (q (q (q (q (w 0x5e40b1802b13f6 0x5bc3208aaf02fa 0x222c01a8a11001a 0x532006c0430632) (w 0x279c36c402b934e 0xd61ee84f8805b 0xf745fa83991381 0x268c2cb88a50036)) (q (w 0x1f243dd876101ae 0x3c4090812b0df6 0x14657b8b368073 0x1bec30b88ff1769) (w 0x1560788039029a 0x17c04181510df5 0x165402a884880ef 0x2b4c19f82970bba))) (q (q (w 0xbdc1188933046e 0xbd202acb8d0f1a 0x8b40da82b504de 0xe44238571046e) (w 0x1dc00a86fb0b32 0x17c03d80830102 0x1e3417b876100aa 0x14202aca1f171a)) (q (w 0x15602a80518072 0x8dc02f8465108d 0xe411682ed0f1a 0x16fc04080150fc6) (w 0x1de49a80830df6 0x1d8403ec0d70f75 0x24d404186fb00ee 0x1f402a4077837e)))) (q (q (q (w 0x25fc3b0889b0df6 0x14005803905ea 0x68a01cc0770f52 0x8344998b670102) (w 0x1ea450c82f315a6 0xe6028803900ee 0x249c343405183e6 0x1de415877280ab)) (q (w 0x191203ec2c1175d 0x44444a408997aa 0x17744258b0e8117 0x2760d8855e8137) (w 0x28e3df841f0f91 0x2e620c849d0ff5 0x2fe3ea8a4f0db1 0x262a060c87b02a5))) (q (q (w 0x1c52062c96f07ba 0x28b206fc16b02ca 0x39637180bb1686 0x177402f885d006d) (w 0x3943a5871317ae 0x1d540af81470dc6 0x11cc240876314f6 0x1a0c2298487090a)) (q (w 0x1c543a6810902ea 0x396084849c806f 0x5c40728177006d 0x1dac42886e4806f) (w 0x10c361876d0ede 0x7600e878081cb 0x1f22073c9050f7d 0xaba076c6d901fa)))))) (q (q (q (q (q (w 0x1bda07dc2b1169e 0x1af446640fd82ba 0xa02086c60915aa 0x149423f4111852e) (w 0x1722092c7d5023b 0x2c3a086cb0f021a 0x1d5c3b781338196 0x29a446b8a5c8273)) (q (w 0x1dcc29386d48283 0x516465833e8287 0x2420abc5cb0271 0x60e304861f0936) (w 0x1f520c9c3dd13ad 0x7cc09b419d87be 0x67e1ac8af4826f 0x1e3a09bc137088d))) (q (q (w 0x21b20d9c99512a6 0x5c435741b788e2 0x1dc44e889e50da6 0x10c4e3877f0f86) (w 0x6c22387ad0eb6 0x12bc1b684ab09f6 0x6bc0d5872f0fc6 0x12b453684ff0362)) (q (w 0x1dfc5cd41bf895e 0x2c7429787db0ee2 0x82c26e839903c6 0x286c0d584ab0362) (w 0x12c42ae82f706d2 0x1f0c4368453095e 0x13720dbc1bf036e 0x188c2bb82e103c6)))) (q (q (q (w 0x9d43f187170baa 0x12ac0d8875b0036 0x6dc3e781af0356 0x12bc258855d05ee) (w 0x6fe3b8886d08a6 0xc8c24683a10415 0x6c42ae886d037e 0xdb425881ab0956)) (q (w 0x6fe0db84af06de 0x11ec12484590f85 0x12ac3ed801b1746 0x6ac39781b70f9e) (w 0x143c3f181b1035e 0x6ae0df84af095a 0x6be160841f0e4d 0x4d609a84730b75))) (q (q (w 0x6c620988770a89 0x6de3fe81070c1d 0x1fca0dfc94d067d 0x26543b241c1972e) (w 0x6dc3a541b38366 0x6ac1b841c38eaa 0x73e0d5877c839b 0x25f20eac1ab08f1)) (q (w 0x6ac00841df8356 0x7a60d58a448023 0x122a0f5c1ab08ed 0x6ac07141ed8356) (w 0x7c60d58ade81c7 0x227a0fac1ab048d 0x6ac2d041f78356 0x7f60d5895083f7))))) (q (q (q (q (w 0x8a2003c1ab000d 0x6ac38241ff8356 0x6ae0d582108403 0x270a018c0cb0061) (w 0x14a4075420381ae 0x2e42102c3ad01d2 0x28c2103c79101ae 0xcf2105c34f06a2)) (q (w 0x1dec3fc89a305be 0x111c15f880a8423 0xb0415683408427 0xd3c1a88924842f) (w 0x84416087a68453 0x182c2f2859f0b96 0x1dec3c880d70aae 0x17c35487908423))) (q (q (w 0xd3c1a589190457 0x8461088766845b 0x1824103422d845a 0xd4413a85210ca2) (w 0x67a118c01b069e 0x8c43b38b0d03e2 0x8bc305419f845a 0x1e9c06b82c11722)) (q (w 0x9643bd81f30f22 0x67c12c8211033e 0xd3c1a68784833f 0x54c06b879083e3) (w 0x167c13a82e70442 0x67c39a86530aee 0x7aa0a9c01b0452 0x3cc22686c71472)))) (q (q (q (w 0x1e541d0815301e2 0x8a4328861303e2 0x2442079c3490036 0x54e1a7834b0456) (w 0x1a9a108c2650021 0x26dc3bd821302da 0x88c34482b504de 0x3d436386a900ca)) (q (w 0x172c452844101e2 0x2e4430586050bca 0xd3c1a6834b01ae 0x3cc3b3819f0e6a) (w 0x3ce3c881530f2a 0x5943cc841f0f4d 0x10442ab80cb0d4e 0x3cc374834f0696))) (q (q (w 0x6c11486510c12 0x179410b41538f22 0xd3c1a584110c16 0x343bd87910f4e) (w 0x1e620a9c1530ece 0x107c353816d82ca 0x1e443d38153084a 0x5b20a9c0f30dd2)) (q (w 0x1a9c3048411083e 0x1eac105811d0ca2 0xd2c3d3879102a6 0x3cc374801b069e) (w 0x11045bd86e881e7 0x71c270415383e2 0xd3c1a6815282db 0x1e7c27d873482a7))))))) (q (q (q (q (q (q (w 0x81c37440f381e6 0x1944114801a833f 0x81c4538bf4838f 0x4ac37487950f22) (w 0x2124078834d0242 0x194400d852104de 0x71c3b3834f06a2 0xe9450241f181e6)) (q (w 0x7c42ed807b0bf6 0x71c3b381f315ee 0x4b43ca407b81e6 0x2bdc07885db0882) (w 0xd340f98849038f 0x3cc03d8613069e 0x7cc0e38a1e83e3 0xd3c1a681f113fa))) (q (q (w 0x71e03d861301e6 0x3cc1d28909033d 0x2e420cfc07b0c12 0x243c3ca81530186) (w 0x176a040c08106fa 0x71c3b38081033e 0x1ec309860901e6 0x48c22087948103)) (q (w 0x1ba4061889b01e2 0xd3c1a682071722 0x1ec309860901e6 0xbf45ce407b8102) (w 0x3ce51c81fa8103 0x1e0a03dc07b0e9d 0x7320a9c7d7001a 0x67e1a98377073a)))) (q (q (q (w 0x4be22680b3025d 0x192c4a08a19000d 0x2cd402141c783e6 0x8741a085dd1096) (w 0x35c02141f18446 0x1d740f888570eba 0x71a0f8c33712c2 0x28fc4d1805f01e2)) (q (w 0x1f4403c87b483e7 0xc7c0f78a12840f 0x1bdc05887ea8417 0x21ca109c77304ea) (w 0x1edc5d380d716a6 0x84c35886f702fa 0x84e091812b01e2 0x17744d183010f75))) (q (q (w 0x2042eb85cf0aea 0x3c4109878900ee 0x46436a81230dee 0x1d74095877304ea) (w 0x7f45d340778036 0xefc1b983770822 0x4c228844d07ae 0xe8430487b700ee)) (q (w 0xc1c2bb8ba08427 0xdac3f6865309be 0x7340ea85210daa 0x2164370849f03f6) (w 0xf5c00d87730016 0x4c03b844307c6 0x9d403b8b690e1e 0x131a114c01b0ee6))))) (q (q (q (q (w 0xad401d849f036a 0x19342b880ef0a42 0x165c2cc83730832 0x35c51f86a91322) (w 0x2a41eb801b000a 0x1dc44d86f70f6e 0x2e44c8403b815e 0xadc53c40b98f6e)) (q (w 0x35c1eb80b90076 0x2bc03b889b0dee 0x207c354403b8f6e 0x1edc1eb803b0886) (w 0x1c24057889b0dee 0x1dcc13a8b5900ee 0x1dc424875d0036 0x214488403b816a))) (q (q (w 0x2e601d800b000a 0xec0df82130bc5 0x2d405c897905ee 0x58c0b58206816b) (w 0x2e41d080b50f12 0x124205ac7b700ee 0x2e61eb8911151e 0x1bda103c0731121)) (q (w 0x1edc05782070172 0x8a2057c0b50eba 0x1c3c3ae80af0076 0x218c040403b80ee) (w 0x26c32440779306 0x209c5d38a4c8103 0x1c840b281590fa2 0x1ec01d87c50f6e)))) (q (q (q (w 0x1341a0409b8036 0x182c15f85e50b1a 0x1d740ae86bd0f12 0xec3e2889b0186) (w 0x136087809b0d62 0x19341a082cf102d 0x28bc30586050bca 0x179c2f986570942)) (q (w 0x1ec1e783eb0bde 0x116407e8789047e 0x111c526845708aa 0x1f643908691009a) (w 0x2dbc1ee86b10296 0x1f1404d801b0f6e 0x1360ad807b0076 0x1f42057c2bf118d))) (q (q (w 0xa52026c04d02be 0x209c30381430186 0x26c0b487d10ff6 0x1f1400d87b707ba) (w 0x2aa05ac04d0076 0x26c01d87b70ff6 0x3f615f80808173 0x1d7407e816b0f11)) (q (w 0x1340b580b8840f 0x2c0c3f542138036 0x2be22380af0bba 0x2bc44d80830531) (w 0x81c3b982130f12 0x2c009875d00f2 0x1f143db809b0d62 0x2e434886d50076)))))) (q (q (q (q (q (w 0x2be00d804d016a 0x1dcc3ae80cb040d 0x1b5405c80af1786 0x1ac400287b7009a) (w 0x28fa002c01b0136 0x299a026c3010d02 0x71c223409b8c9a 0x1dcc25d89ce815f)) (q (w 0x140f986f6816b 0x2e42ca88d88173 0x2d45a184470026 0x1e240ba8691057e) (w 0x6c3ae8b2902ee 0x1ac401d80050dee 0x1af205ac7b702e2 0x22943e288ab16e2))) (q (q (w 0x5342cc886f0b2e 0x1bdc01d80b512ca 0x5f435840b5800a 0x2d605a87b68173) (w 0x1bdc05a80d70f6d 0x2d600d875d000a 0xd7a0e3c07b0ad5 0x1ec2f741f380f6)) (q (w 0x84e03d8886840f 0x1692114c07b0be1 0x1ec2b1422b80f6 0x8be03d8566845b) (w 0x40a118c07b1499 0x1ec4ef410380f6 0x8d603d86de8467 0xce2066c07b0199)))) (q (q (q (w 0x1ec31c423980f6 0x27e03d809e8477 0xfaa121c07b11c5 0x1ec035424780f6) (w 0x16e03d805a80d7 0xf203dc07b0409 0x52c4ff420585b6 0x6b60d6820a849b)) (q (w 0x1ec202cc0591165 0x21c44d140918122 0x119c469420b81ae 0xe8c00583e4849f) (w 0x2db2128c3a31042 0x9440cc825116d2 0x8b410940b38166 0x84e15888e904ee))) (q (q (w 0x27a212ac2c113c1 0x11c171425788e2 0x11419f404785c2 0x96e2b9803c808b) (w 0x97625d877304ea 0x90a066c0610199 0x126c1c5801708ae 0x162c30f80eb01d2)) (q (w 0xac44c680410b92 0x1ea121c0c708da 0x20dc24d8017020a 0x15d430f80eb029a) (w 0x217a00bc0c70b16 0x9f408284570a32 0x160c2de822d03e6 0x25c1fe80bd0b02))))) (q (q (q (q (w 0x3ac074838f0032 0x84c04f40198516 0x41400f84570712 0x188c0a688370936) (w 0x642c3858d0b2a 0x23ac2a282b30516 0x90c00b86650b92 0x2ca00bc42b018e)) (q (w 0x1ee01780198742 0x2c204bc1351285 0x20e4180409f84ea 0xf6c35140b1926e) (w 0x27205ec7771632 0x1d9204ec32d03da 0x1b52075c781020e 0x1472000c6db0002))) (q (q (w 0x1bec47685d910a6 0x7ce5de8446826b 0x163a109c075088d 0x90e24c83c506e6) (w 0x27341c080210141 0x29e402080d70b1e 0x1fe42e486090ae6 0x172c15840a184ea)) (q (w 0x986319853284bf 0x3a409d813d126d 0x17242e2858b0ba2 0x1d0c3df40e9961e) (w 0x4ee36687810f96 0x4f64148b1f0e01 0x1f22131c2070c55 0x254373426b8d7a)))) (q (q (q (w 0xbfc3ce40958f06 0x70c383801684e3 0x6c421c8107094a 0xf74303866f018a) (w 0x60c1d680a0802f 0x1d543b68b0f0b92 0x5e00b87190f82 0x55a050c5410d79)) (q (w 0x2b545f6860b02a6 0x2eac06241578f7e 0xdc3aa86e30e96 0x70e22c82308363) (w 0x15c443782550825 0x17f43bc42559006 0x2aac22342738eda 0x9e60e385b084ef))) (q (q (w 0x8c40e18453062d 0x9ee20f87550e06 0x9ae437825504d5 0x19a213ec86f0e72) (w 0xf7408387e100b6 0x28c20f841d01ae 0x1d8202dc20510fe 0x85c3e5427b84f6)) (q (w 0x1f243c085e112f6 0x81406b8b4d04fa 0xa060d787c4840b 0x120a141c9e90de9) (w 0xbfc385428581ae 0x107c29281c303ce 0x1bec06b879683cf 0xa1e43f841f0382)))))))) (q (q (q (q (q (w 0x1bec4a387270ded 0xf44035428b8dce 0xa4606b8b4c80d7 0x1b02149c22f1189) (w 0xbfc2ce80b1006e 0xa5e20f81c2852b 0x1b343e482c10405 0x3943bb42038eaa)) (q (w 0xf4402a40e58e96 0xa6e4b887e08533 0x7d214ec2fd0161 0x1a2c56941f589d6) (w 0xbdc196832f067e 0x1f9a14fc7a903ea 0x24da152c96d1262 0x1e343b087f305fe))) (q (q (w 0xab60b886aa8553 0x1aac54d82cf0f39 0x8dc0a242af8f92 0x148c17b89230a36) (w 0x2a7448e8561054a 0x1dbc5d4823108a6 0x127c27587070eca 0x8620a2c03d07ba)) (q (w 0x41c418866308fa 0x102c411848c8433 0xbdc0fa8ab10ac2 0x17c10e82211152) (w 0x111c275881d0432 0x23841df4219820e 0x2ffc2cc839910de 0x2cba110c3dd1062)))) (q (q (q (w 0x16545d48abb02e2 0x35c2ee85e104d6 0x1d943bb874b042e 0x285436042b1807a) (w 0x8c4293842f08a6 0x9d43ab887f04f6 0x1894250804b031e 0x13fc10a8a350b4e)) (q (w 0x107c102418f87ba 0x8643a687830f1a 0x12720c7c3dd031e 0x24f40f48219839e) (w 0xf4158818f0546 0x29aa0c7c4eb103a 0x21fc20f82750582 0x88652d822083d3))) (q (q (w 0xf74083814b03d2 0xa8e20f829084f7 0x1c1c3b78ba90385 0x2cc45f642b1807a) (w 0xac40b886a31242 0xf41ee82410d86 0x1de43bb85250296 0xf2120c18f0eca)) (q (w 0xaa42eb85751052 0x15ca154c1070ec2 0xa543b182750582 0x9ee1ee810704f6) (w 0x9ec3a6813d0f1d 0x63c12082a9007a 0x63e0b886b6827b 0x14fa09ec13d0035))))) (q (q (q (q (w 0x8dc2648a0f100a 0x90629285130a1e 0x200c50788c30a7d 0x153c33a86730bca) (w 0x149417f824109c6 0x109415682028483 0x1db4102803d0146 0x4f43aa87c90f02)) (q (w 0xa94104413d8036 0x107c01e420589d6 0x67e1f4819e84f7 0x4f43ae896104b9) (w 0x1ddc225872684bb 0x3343fe42959752 0x4fc329859f1062 0x96a066c2750ad2))) (q (q (w 0xbec17c80cd057a 0x9d4083824b008a 0x12c153805a819b 0x1f5401e83dd0522) (w 0x13ec02dc76104ea 0x180a09fc25d052a 0x6bc01e425b8532 0xa96341868f0533)) (q (w 0x1ff401e80d70cd5 0x92c1a085dd0b2a 0x96e14a825b054a 0xf443f83dd0721) (w 0x1c9a152c1070582 0x1d4152803d03d2 0xa54083813f04b6 0x52c12e84fb088e)))) (q (q (q (w 0x1efc14c8754827f 0x4f409f87c90f8a 0x1ca43f080cc827f 0x2632066c7610eee) (w 0x1a540bd87151652 0x41c13a8547019a 0x3363bb87610552 0x105c01384230525)) (q (w 0x2cd44e681050202 0xf41ee89a301ae 0x17742ca884b10ea 0x416383824b0682) (w 0xf7410581750499 0x1d41e28373007a 0x13ec22381050d0a 0x974066874b0896))) (w 0x105827e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135039057962623004),(1,11745353782),(2,131952066846832),(3,810744151738220686),(6,16980123835),(8,98967590600851),(10,80273610948728),(11,20463453957054619468328462840241464426498642616342),(12,14765744262),(13,114),(14,8043645193032022056987),(18,930978063257944152151251673116),(20,1292611164287197206),(21,477898052143236709364611104790),(22,104577839343832351218745375),(23,1794183),(24,11437526309087280939033),(25,1237127),(26,34759975013195857113899037),(27,15100780598),(28,102816082641016),(29,131956093378672),(30,1523798),(31,8457992613195251348015912824553489),(33,86),(34,34759015660898587941142554),(35,1414163272303001611),(36,1135039062660833455),(37,284755831075894770665110487071),(38,36573216069578322816000014),(40,12550791288),(41,9335137992516784636092),(42,105562780409872),(43,103371201042077302919839766),(44,16174669997),(45,4543799549294580949385976108924959),(46,6369444173129812637842476311650351),(53,279803767026875183949909409798),(54,1433735),(55,1139540460647653546),(59,2398342469450127876118),(60,1080947480969535511),(61,1802459),(62,37783396492987538466070557),(64,34759015656393339046174742),(67,12618117929805699014681),(68,37782326473739374294351901),(69,788217356501565579),(70,106393515609144219029741656),(71,16980517037),(72,103371422700264104410153015),(73,1139543209762209936),(74,8265006123021954342976),(75,1013430325769355422),(77,126034796857414182844719159),(78,9335137978771412787357),(79,36574249060222102396944409),(80,284753715345052498620337020950),(81,1008926169338945623),(85,4868332967906213989869155313713239),(87,102814673125422),(88,36574249087246450819522586),(89,120960977551494),(90,131956496031856),(92,1080987618579972120),(93,10604445719),(94,56220658944749553590943799),(95,104580348240637964166250555),(96,16624574865262352122691598),(98,36574249204354882658844697),(102,4564017586016189780047725381296159),(105,13557440685),(110,788217356300263559),(111,15100796985),(112,10201784459),(113,98968060395688),(114,8265123232005831753786),(115,8265123215508995792923),(116,2332707387865794179039422354497558),(117,8043645209524696244251),(118,981870488727281691),(121,120410080518298),(125,93702597957880921314410536),(126,34759015656392787545497622),(129,15089702383366206349318),(130,539799892430474061465646481439),(132,1777718),(133,113643491624268673533354039),(134,304929225144997745510997878428741939945494),(136,12685099187),(142,37783396492984790827851801),(146,554634920774896850668200845337),(151,66499000662538279307149450),(153,93695994163116321169399833),(154,5111558446955810182499035397898270),(155,12550660142),(156,767590531065540951830738436121),(157,623989487689375270816709279792),(158,1085487369850142751),(159,67707889543628761902620703),(160,284755831075917288663650066470),(161,594267439663483219696270639186),(162,42041723989504930258261343135031058490),(164,1585335794821455960),(169,1008909129190473792),(171,304929224678502319489074725318529946689558),(182,11585573202866460909618),(193,1062220261596219708961398120503),(196,80273610948643),(198,36573216069575573567225887),(199,1135030811692597272),(200,13909362977973501091862),(201,103367400765086945107173401),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(206,1135030266030391389),(207,13624729685),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(213,869298644482121896),(214,12550774941),(215,4464621025927757307959),(216,4564081958899634599394319069003801),(217,1135012671697158205),(219,3357676757270472679446),(221,1324083581899038726),(222,1324087979945549830),(223,11806997166751857778748),(224,138553498501209),(225,37783175050993312446734370),(227,1823976541990764550),(230,116561924391106),(231,1139534415615557826),(234,1139532216458084546),(236,101716571013289),(239,1013429226861772953),(240,13288988811),(242,299616552599018869327990562838),(243,475406758482079015850253934651),(245,995415927595483293),(246,1139532215182966941),(248,1080925487582535711),(249,132502560841774),(250,1139543209896542365),(251,65893357062023359596052636),(252,837765199746654346),(253,986399382491603098),(254,1013431426891710658),(255,6973711529761297465501),(256,1085466478256726191),(257,65892212958520086983303199),(258,76473450412163007585255581),(259,1824012830304206920),(260,1139543212044009646),(261,3210102802481504575514),(263,67704458129436442028851229),(264,1085466477786718353),(265,9731956782),(267,11807055750379109621815),(268,1139534415280013506),(272,284753715345052511264921870362),(275,8892393559568301957176),(276,1837523629186318408),(277,1769969634775760968),(278,1751918947952836614),(279,1769933346462318598),(280,34760196396652087829258274),(281,4132561611054912176172),(282,14942425704640249831496),(284,4237311745521495003114192187113910479922520098),(285,940872213068901049325681541192),(287,1080969473349263407),(288,72842392862798617900490811),(289,2880386919247455449561810877210646),(290,124259512303790),(291,1747451637511389201),(292,4612231017211802386520),(294,981886983817388059),(295,37783211944467164335374365),(296,1794187),(298,1042382087327481035551121268758),(299,1139543211977171125),(302,8043645209528119459871),(303,1950089428668399638),(304,1819511978650361896),(305,1598832848935682120),(306,16174620817),(309,1042411403778606690308607893526),(312,37783396492985339442847800),(313,5111707018196643172749321368453142),(315,124258371461166),(316,1328580582980009990),(317,102262702350425),(318,1042411406619526875401050054678),(320,594277109778700493727029796919),(321,76473450412155310601125918),(322,93695994163116321102151711),(323,5111721865014633860011865336897595),(324,4612231017210728644664),(325,1080969474289106974),(328,34759975017706603835482143),(330,8265006138412499476538),(331,37783396492990288990232610),(333,25233760344),(334,36574249087245900795060250),(335,11807055750381525991489),(337,299616249703454172812820275231),(341,16980517033),(343,539787800921775141481546784828),(361,2028399433919380983149711151349784),(384,1441218405574606903),(404,1139535513248047272),(432,8892312527760626819165),(433,1135030266098114719),(435,1135028616763613340),(442,179225227747334),(456,5239285192883954139162),(458,85766269509660),(459,7018189138991282721664266175774751),(463,132505849667754),(471,5131994359914411246737367526473750),(472,916141521358084541188770512926),(476,4612208495362153349176),(490,12550758446),(498,120410080493714),(507,1135039062660849834),(515,2398346976348290105366),(518,103371201069098900751310918),(535,98967590600758),(537,131954348646454),(547,1425454),(548,96768768688297),(549,105565598990393),(567,2332704912893443004169322554933273),(570,1302663),(573,138554573078747),(575,4464634531228745654297),(584,1794246),(585,1135030266030686301),(592,2900067),(595,33853944681719847509622818),(596,24832065637),(605,8855419042361449373723),(616,102816283836462),(617,102815008768139),(632,16980222122),(634,4612208489316382900253),(635,450406147259170843),(636,27506272499037494252396573),(638,26106265646),(646,4611951758295274070038),(648,132502896591017),(651,1085495068377850032),(659,3579078226249758760989),(661,76169411027718040785748122),(664,2398342468350616248334),(672,12654984380961251581974),(680,2398328957551734112270),(690,96768433111086),(692,14315123789751604543522),(695,15089887040847405711394),(696,3449143),(697,3209985700644520189978),(699,3547451),(700,1860050425496748082),(701,14499591230488700059682),(702,837768498281513018),(714,3383583),(719,3547423),(724,26307592238),(729,3350823),(732,3383599),(736,842268248410013742),(739,2066283061724846407694),(741,3547447),(743,3383611),(744,3416379),(746,1585333595798208599),(754,3547457),(755,3187043),(764,7017961338679986579646068434395163),(769,123158187999289),(771,34760196396652087829258262),(772,3514711),(777,3514715),(783,3514721),(784,103366643761299),(788,1080944184179867760),(792,2398324453952106733582),(804,1441187618846343197),(806,3416435),(807,65893393987035604224016527),(813,284754017687192385712879280150),(817,3394610782210705539086),(820,3394610782210705539094),(824,10551947485560401289245),(827,3383667),(847,6973711486325084610614),(852,3210102802481504575502),(862,12618090910408166268950),(890,810742502202261534),(895,15237528569424879747159),(902,864771402066083904),(903,14698561690),(906,12886147129),(909,981864992377716826),(911,1008886590141939808),(917,8892393559566422908984),(919,1135006073687965820),(921,916151799441142539984130727986),(932,4464634536726975143992),(963,864790096045736000),(974,37783396492985339442855992),(983,12987070844371909402653),(985,8855148803294063091727),(1011,124806650757288),(1021,1080987066072694873),(1022,1288079525166702614),(1023,4612208486566060294173),(1024,14161445043),(1025,3449209),(1028,1974477),(1031,2892063),(1032,3088695),(1034,8855306436980622762014),(1036,4464634531777360625712),(1037,14765744338),(1039,1654855),(1041,1679502),(1044,10551947485560669921311),(1049,11437526296992653131814),(1050,11806479192865622130736),(1053,68312352435422230622732334),(1055,86321931223104),(1056,8154325639884241059904),(1059,2398346971950243561486),(1061,3383607),(1062,37783396492990289057349692),(1063,80273610948694),(1066,36573585126071831024336951),(1067,19647110851797799667941390),(1069,37783396492986988710199325),(1070,3383643),(1072,12802558334100885135386),(1074,864777997994369054),(1075,2629943),(1076,1445686270402805782),(1077,13490315423),(1079,3449175),(1082,3383639),(1086,139100771688618),(1087,15033114678),(1088,3416445),(1092,138554572242991),(1097,102816149790886),(1101,96217939001494),(1105,5866762749257175728218),(1106,3416411),(1109,12765664863547799822362),(1110,1134992872366907451),(1112,4612172457769041354800),(1115,8265123215508995563547),(1117,9298023808193931870364),(1119,13557538989),(1123,1441187618644942865),(1125,3039553),(1127,195),(1128,11585253399457786454071),(1129,4612208486566060326968),(1134,102816753819802),(1135,1022573837773095336522956595222),(1142,1134993975368638494),(1143,9298023808193931911324),(1144,87421510402183),(1145,6936818032266620067982),(1147,132506721984687),(1149,13651153631026661179442),(1152,76170591763467142023053466),(1153,83567246254135),(1155,53332287078425),(1157,309521584070553912365539541018),(1158,1008893734148317239),(1159,14698463374),(1160,1794190),(1162,139104396001450),(1166,139104597450972),(1173,1441231049958326319),(1174,37783174906860530037088278),(1175,72846488039973085749190712),(1178,96218677321870),(1179,11585073225236054728730),(1180,9298140877039728304144),(1182,16175169737),(1187,105563719933982),(1188,124255954870343),(1191,9298239962829606625341),(1194,1080969475833340048),(1195,13872496542762007986201),(1196,113643639274792352479641625),(1202,8855419025868774957083),(1204,648548036309671951),(1206,1139543211641249949),(1211,2804242887868810346502),(1213,11806479223652350386231),(1217,1288061931101593622),(1219,1269899),(1224,3247018815222519611406),(1225,3247018808627060531226),(1227,113652309244507547402698824),(1228,7158142941151282643090),(1232,15101296729),(1233,1288077325875011610),(1234,117269494144196338226946082),(1236,66196141802114400809312278),(1244,119852807479319),(1245,26296534905579585715617823),(1246,299616249518986732073845473305),(1250,16174678189),(1256,37783396492986988307603485),(1257,1288114711418036255),(1259,12618009843415447429145),(1260,58639802126322834567553158),(1265,4381495706021261461097490666356870),(1266,36574286205931623916429337),(1267,12765709898993713274909),(1268,139104395952309),(1270,1819479540909793286),(1271,132506990493897),(1272,132506721984657),(1273,7158124910807975280774),(1274,132506319544525),(1280,102815746965650),(1284,124808127111310),(1285,106115422855322),(1286,1441220604597854264),(1287,1441220604597854256),(1288,16980074669),(1289,103366643843242),(1291,16980516969),(1292,102816485294234),(1297,309521584070549423607439925273),(1299,614471),(1301,16980517091),(1302,103366643630126),(1303,12619041168280206852168),(1305,981886976972283931),(1306,139104395583657),(1308,1654985),(1309,711652309981650974),(1311,1288077325875011598),(1312,9298239983722609852550),(1313,788217355763269766),(1315,15034163405),(1316,16980517040),(1319,12765583798204147130397),(1321,1441187618846277661),(1323,27808651550416138681237526),(1324,13557424263),(1326,111829881506892948957519927),(1328,68727329415222),(1331,111829918476942290041921591),(1332,11437499272096421175334),(1335,8043645193034236928064),(1337,14698078355),(1338,1288061931101593614),(1339,131954280759343),(1340,3209985700644520189966),(1348,76169411027715291604025498),(1352,4464634536726975152184),(1353,986399381686542483),(1354,102816753819818),(1355,8264857502583775559738),(1356,837748703112208442),(1358,8265123232005697019962),(1359,9039449585005080797240),(1361,1135026963334570077),(1363,1134986279055695888),(1366,8892141388779454971934),(1368,139104597450940),(1369,139104597450813),(1370,131951998918686),(1372,34760196392146838867107869),(1374,83568857112630),(1375,436943330768375441550184389349291197915186),(1376,123155503587415),(1377,37783396492990288788676637),(1378,15033630809),(1384,37783396492986988307562525),(1385,98967590600824),(1386,103371422700243763445039126),(1390,8043492070650799120522),(1392,15906422955),(1396,139104395731113),(1398,1135039055613829232),(1400,65893947393870761792094364),(1401,10201276470),(1403,11745443975),(1406,103367622207080622914215958),(1411,16174817449),(1412,106114617524393),(1415,11437499272096421175318),(1416,981886981401468955),(1417,8375664084311025746090),(1419,846779546028318867),(1420,837753100084912186),(1423,3039519),(1427,1134992876058189917),(1429,1008905284121591904),(1438,94911671369464737698267180),(1439,5111707018198229858482824394784815),(1446,34759975017706603835285526),(1448,123617129618052973334986786),(1452,1794063),(1453,86446239720610822038478870),(1460,14765744275),(1466,16174915754),(1468,11585046203638290464813),(1470,16107110447),(1471,14698274975),(1473,102264782659642),(1475,9298140883638609731611),(1485,1425521),(1490,14697603155),(1491,131956428636249),(1492,123157785288762),(1493,981871590654828571),(1494,139104395731119),(1499,309521584070576447957808717883),(1500,9298023790046486437952),(1501,37783396492990289057341500),(1504,14698004615),(1505,8855279415932480438384),(1506,445875056015392774),(1508,3394610782212584628246),(1510,175932061524016),(1513,132504104607790),(1521,13288857646),(1522,13557293102),(1526,309521584070549423609117614102),(1528,34759827313132582266462234),(1529,1400667868462891030),(1530,12765664862997775466522),(1531,132503030800430),(1532,93469629595694),(1533,864774697177841687),(1534,83570937487383),(1536,2398324453952576544793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fd422f80cf12ed 0x165442e803f0ffa 0x18c03085dd0bbe 0xf417e853114a6) (w 0x1c0c01b824b0d82 0x41c06682c100aa 0x117c4bb405589f6 0x33c42e803f17ea)) (q (w 0x18c03085dd0bbe 0xbf42988341080e 0xdc34186c10496 0xf45f881070e06) (w 0xfe08384fb00aa 0xe44105817b1579 0xf1401e837307ba 0xfc27d844700ea))) (q (q (w 0x4fc12e8105020e 0x212c4dc8b0e807f 0x1f1412583410bba 0x5d410140558eaa) (w 0xb0402a868d007a 0xfc3b687c90eaa 0x26a01fc13d027e 0x20a42b985970a7a)) (q (w 0x1d3413a803d0522 0x1e343b280eb0f02 0x1dca01fc01b007e 0x7ac03d4055852a) (w 0x35c03b86d900c3 0x1ddc3b08275007a 0xfc1d08a390f52 0x26a42cc89d280c7)))) (q (q (q (w 0x1d2c01e80d704aa 0x1ea03ac3a11752 0x3c42b9407783aa 0x1d8c0fd82750582) (w 0x1d8a04dc2ff0366 0x33620f884d10aa 0x114c03d409b8136 0x1dc01e809b019f)) (q (w 0xe8451c8075119e 0x24b2031c063007e 0x1dc01e87d701ae 0x1dbc3cd87570c06) (w 0xfc1d08a3900c6 0x207c4c940638036 0x107c06b89a901e2 0x1e0c3c6874d007a))) (q (q (w 0x18e01f83a100c6 0x1ec03aca3903f9 0x18c04b809b8742 0x2caa01fc03f0296) (w 0x18e4f4896d146a 0x14fc1c4823504c1 0x3ba075c41f0cce 0x11cc00c410583be)) (q (w 0x114c4d082408033 0xe1c11d413d91a6 0x5c4362413f8936 0x33c2ea41e98d4a) (w 0x1de4f78076819f 0x1da0f5c2ab0fcd 0x26a203bc3a109d6 0x8a20a6c14d01e2))))) (q (q (q (q (w 0x3fc03542038206 0x203c0a640418082 0xdfc1eb8a2e80d7 0x1b040fd870f0bee) (w 0x29d406a80f10206 0x167c43a8151029e 0xe8406786230c32 0x21fc3b08703007a)) (q (w 0x27b206acb59092e 0xe0401383ad040e 0xa6c20a849b07b2 0x2e9424d40ff9322) (w 0xf5c38741039322 0x127c173852101e2 0x5362238245043e 0x53e1e884fd048d))) (q (q (w 0x8540a781790d29 0x40c560841b029a 0x186414280cf0fc2 0x16542e8864d0ae2) (w 0x125c51f85970b32 0x35413a803d01ae 0x1d440d40d596b2 0x21bc20983d70742)) (q (w 0x2af436089830b32 0x1d5c0be80370176 0x15ea0a7c14b0ea2 0x16bc49b86cf0606) (w 0x11440dd80f10232 0x264420a83d7004e 0x21bc2cb85d101ae 0x15c414281c90316)))) (q (q (q (w 0x9d453c8a3f0b32 0x5b422840278f9a 0x147c28e83d7093e 0x14f401341198742) (w 0xa3c12887d50e3e 0x1d2013c27514f2 0x2cc08c8027012e 0xa140a6821514b2)) (q (w 0x16642e8864d0ae2 0x9d40a58a3f0b2e 0x3540a78b590742 0x1aa013c01b007a) (w 0x1ae1d080cf083e 0x1dbc03a8177025d 0x9440a583a100d6 0xf43a580d70ed2))) (q (q (w 0xb9a013c0270eee 0x6e41c083ad0406 0xa1420a85d5043e 0x17442b8886f0c32) (w 0x165c2cc859507b2 0x9d406b8a3f1322 0x72407f4097883e 0x15c44378619050a)) (q (w 0x171c2cc85951006 0x35613a80d7147e 0x7c0108bf30569 0x860b786ce803f) (w 0x166428c880312ad 0x35c51f89910b8e 0x5bc36040ff858a 0xf745a685270176)))))) (q (q (q (q (q (w 0x125c0a5887f0eaa 0x1f1415187ea8233 0xa402089a2829b 0xa4402f801f0e32) (w 0x7e13a80d701aa 0x7c051841f00b5 0xf408c814d09f6 0x14943e4401f892e)) (q (w 0x7a014c51d0f96 0x5cc54c401f804e 0x1dcc24b814b01ca 0x7e00d8027003e) (w 0x1d5451983dd0441 0xf424b874b10fe 0x1aac16280168083 0x934083841f02de))) (q (q (w 0x125c12c802b1622 0xdcc206401781ae 0xad42e48609078a 0x1f2404b805f0446) (w 0x52c14887190f82 0x1f9a015c27501ae 0x23c1048ae906c2 0x107c1ee82871792)) (q (w 0x5c223802b0146 0x10406b84970296 0x5e01e8027003e 0x114c58389e90af9) (w 0x2ea41398607011e 0x10406b80170eda 0x7c24b8027007a 0x7e29281e4802f)))) (q (q (q (w 0x2e200bc0170035 0x12ec3b987eb013e 0x5c01387d10eba 0x1a82015c44709f6) (w 0xf4229817d137a 0x1d5c3aa8a33093a 0x1b32020c1090ec2 0x1f2c3df850d02ee)) (q (w 0x15243eb405b84ea 0x193424e893714ce 0x10642cb84530ba2 0xf7414888291792) (w 0x16e06b805b020e 0x99c28e8b1f16b5 0xca42ae8a490a46 0x13ac5748209093e))) (q (q (w 0x9d422380d700b6 0x9c00b802b0082 0x5ec59f405b807a 0x1de408e86a302e2) (w 0x27a204bc76d07ba 0x13ac2be893d039e 0x2c1c01e8097011e 0x10402d87770ede)) (q (w 0x9c0a5802b119e 0xae00d8447002e 0xf40d8817d0d41 0x932020c7610eae) (w 0x1aac04f805b82ee 0x25e3e487bf02fa 0x12841d583f304c5 0x6dc5e483830946))))) (q (q (q (q (w 0xf74148820b0096 0x9d406b8097020e 0x1040158215007a 0xae013814b002e) (w 0x5f4351805b0189 0x1ddc3b6876f007a 0x6c01380170056 0x9e2308088802f)) (q (w 0x5fc1c988f70109 0x2444248807b03fa 0x2972015c251005e 0x922020c0d9178a) (w 0xf4059841f08a6 0x13ec223806d0df6 0xe8400b801b0dee 0x1c6c0c482968097))) (q (q (w 0xe9c1f2405b802a 0x2b0a005c00b024e 0x109c09f4085883e 0x9d452e80288113) (w 0x2cc51c81d48053 0x13ec2238a59012f 0x12c37e409f8742 0x5c37b86f1013e)) (q (w 0x149c40a86b88097 0xf437d83dd083e 0x12c37780170dca 0x2f02025c0170de2) (w 0x27e314807f80fe 0x2dfc22384fb000a 0xf205cc04b04a2 0x1db454e8b190462)))) (q (q (q (w 0xb1409940c58e0e 0x1a6206ac7c90d56 0x3541ee89d7149e 0x18642e5887510ba) (w 0xf4562808d0c46 0x5740b38163018a 0x1fec055803c811b 0x2360ae8163011a)) (q (w 0x2ae36686bb0461 0x23602580b90119 0x2e63e88b7f1735 0x1f5448680cb02ad) (w 0x1ab419b803d158a 0x12c04680b902c6 0x822025c01b119e 0x127c2bc408d975a))) (q (q (w 0x126c10485230c32 0x107c5d68ab108a6 0x1bd401e832513d2 0x1bec37c8ae904ea) (w 0x5c372804b011e 0xe844fa89008173 0x274448586ef01e2 0x1bf435c830704ea)) (q (w 0x1bec05d801e818b 0x7e34d86f90dfa 0x7a072c4210461 0x5c05c86e502de) (w 0x4d424f80c4803f 0x1be413a804b0df6 0x7c35c830708ce 0x5c05c86fd0dca))))))) (q (q (q (q (q (q (w 0x119c29280bc803f 0x2e63bc86c30eee 0x31635b81930f95 0x912046ca2b0119) (w 0x243c1be84bf13e6 0x2024480812302aa 0x41e1d0825106c6 0x60c2e48ab901a9)) (q (w 0x2e401e8ac50156 0x41c551801b02c6 0x12c00f815d011a 0x9601286d8803f) (w 0xf409c881112b1 0x1f5c00d87d5121a 0x1bc40b186ad011a 0x7e00b804b003e))) (q (q (w 0x1d41d08251025d 0x2360bb804b8742 0x2ec51d80e908dd 0x1a6c16286e5007a) (w 0x1bbc5d580170df6 0x5f40bb86b9011a 0x5c372801f0df2 0x2e610a81f8811b)) (q (w 0x111a06ac21504d1 0x94c22340838106 0x46649a8446820f 0x111a091c893088d) (w 0x2ab422341278892 0x4ce0ec8446825f 0x111a09ac89b088d 0x2c4c2234139962e)))) (q (q (q (w 0x52e10a8244827f 0x111a0a6c2150411 0x1c223414f93b2 0x5460ff8446800f) (w 0x111a001c003088d 0x2bdc22341558a22 0x37606e844682af 0x111a0b3c86b088d)) (q (w 0x2664223416d96fe 0x5e6100844682df 0x111a02cc059088d 0x85404941838356) (w 0x1b603684468127 0x111a024c049088d 0x14422341899512 0xe601c844680a3))) (q (q (w 0x111a0c9c215037d 0x290c22341ab83c2 0x22e04584468363 0x111a0dbcb09088d) (w 0x85410241b9946a 0x6fe52c84468377 0x299a031c063088d 0x297400d41c991da)) (q (w 0x1dc21941cf893e 0x7c00b86e30ea2 0x13d4530801a83ab 0x1d8c1838757120e) (w 0x5740ea86c10e96 0x5c37181630d42 0x39402141d5803e 0x58c35087030036))))) (q (q (q (q (w 0x1d5c0ea875508b6 0x5c371815d0d82 0x2340b5801f803e 0x5ac371408d919e) (w 0x5e046801f002e 0x178c249861f019d 0x1b6c456864910aa 0x142c022401f8582)) (q (w 0x173c4688134808b 0x283449685dd0186 0x173c5bc408d85fe 0x32c12f40e58466) (w 0x31435b860b057e 0xafc065892c82bb 0x5c02a876483ab 0x1bc420f828a80ab))) (q (q (w 0x10c0b681d98df6 0x1c545fd824283c3 0x107c1188a6f02b2 0x1c2c3c687830f02) (w 0xa043e440838106 0x22e070808a83cb 0x43c09a80c30219 0x22c0d8815b000a)) (q (w 0x10c0ac8715158a 0x7943df408b80da 0x3b417e804481c3 0x11613d8ba70db2) (w 0x50c29381af0db1 0x10c07083dd008a 0x1b3c073829c808b 0x20c04580450faa)))) (q (q (q (w 0x1540f0804303b2 0x62022c017007e 0xeba00cc3a1037e 0x121c0b88a3b0176) (w 0x25ea02ac6fb0086 0x15437e81c91196 0x10c00c86ef07ba 0xa7435c40198df6)) (q (w 0x1b9c00c804b1756 0xfc37d88650dca 0x2ca00cc045002e 0x12e1d0806d00ea) (w 0x9ac12585e11799 0x1a8c0b480cb0d0a 0x1d9402181651706 0x640258773002e))) (q (q (w 0x3a432d4055808a 0x1b1402584250f02 0x57c06f86a517f6 0x1b6021878d02ca) (w 0x3f2041c54115f9 0x22e35586cd0196 0x4d434c80f10539 0x2bf2061c0c30196)) (q (w 0x2042e486990c12 0x59404580c3161e 0x20406586b48117 0x57c04586d902ca) (w 0x3860b289028117 0x154036804b0116 0x10c02280170032 0x4c0d886ea8033)))))) (q (q (q (q (q (w 0xfc00c8009001e 0x24bc0214009802e 0x9c437e800f89d6 0x1b9437d886504f6) (w 0x4e00b803f0dce 0x9c437e84eb125d 0x1bec4328043083e 0xa0a00cc6f10dce)) (q (w 0x11604784870372 0xfcc21683b301c9 0x9c41dc88d30bba 0x1bf4476897b05fe) (w 0x13fc0b8869b008a 0x2cf2022c2750df6 0x16c42da80fb0336 0x20cc011804b838e))) (q (q (w 0x3e407b884b0b9e 0x192404080b10bba 0x1bec02286b905fa 0x1b9c00c82750dba) (w 0xfc37d88650dca 0x1db200cc009002e 0x116229845900f6 0x1563b78159017a)) (q (w 0x1540d9824f0d85 0x112c00787790a4a 0x5c3b787770eca 0x2a7c55840558012) (w 0x10c4f4832d08a6 0x1b604781b90f0e 0x172c587815917f5 0x149420f85430cce)))) (q (q (q (w 0x1b6036878f0086 0x1e3403681590e29 0x11c13c80fa80db 0x29a42a282f70396) (w 0x200c55880d901a2 0x148c46f85cb0aee 0x1d2431186190c3a 0x27a420f84530936)) (q (w 0x23c0dc87870086 0xa2203dc70b04ea 0x1ee03d878f1772 0x1c3422180db016d) (w 0x78c06e800b09be 0xb8c17080f1003a 0x5c17b81110542 0x148c50b853e803b))) (q (q (w 0x15dc401801d1562 0x114c24d86230c3a 0x1e1c02189e9083e 0x5c04784eb0372) (w 0x214021401d84ea 0x1ec38a801d0f1e 0x1e343c1806d0d8a 0x6402a8009002e)) (q (w 0x18c0b381ec803b 0x572031c2c1001e 0x107c138815902da 0x9c2036c2c104ea) (w 0x1b43eb897b157e 0xb0413a80630086 0x364068804a80c7 0x173c17e8081008e))))) (q (q (q (q (w 0x10c38e86cf1096 0x9d410b800f0bba 0x264025400f8582 0x2c3c023818b0046) (w 0x177442585cf14d2 0x6cc025c3010162 0x5c1608063001e 0x6402a82750012)) (q (w 0x59c04e400f803a 0x18e04781b915a6 0x240a036c08d0fe5 0x18e031806d02b2) (w 0x1f2407688611155 0x1eec4f4845300ee 0xbf404781b915a6 0x67c115406d8db2))) (q (q (w 0xf3c2d48be517c6 0x240c0b086950796 0x18c03687f3011a 0x7400787e10faa) (w 0x6400484ff00aa 0x3c0af8018801f 0x1db45c186fe803b 0x27a412b816508a6)) (q (w 0x85c2be85dd0086 0x64004808f0372 0x5c3b28777001e 0x1e740b28b8280ab) (w 0x7402a81b30ef2 0x5c3bb87650896 0x20a00ec00f0032 0x1560c787cb0196)))) (q (q (q (w 0x10944f480a11081 0x151c3528bfb0f0e 0x30c5874063811e 0x18c10b85dd1096) (w 0x6e4021816501be 0x2562036c15f092e 0x1c543528bfb0322 0x1ee3c7804302ca)) (q (w 0x6cc03d82c10095 0x740af827500da 0x5c0048019001e 0x1ad406587ba8013) (w 0x57c36c808102ca 0x3c00e80090f1a 0x1e3407080170032 0x3c00c80170012))) (q (q (w 0x13ec3b94009919e 0x29dc004400f8012 0x6d44a44019802e 0x20cc20881cf0216) (w 0x212c43a86771006 0x50200ec5dd0bc2 0x26942f384a10436 0x74180834105f2)) (q (w 0x76160827507ba 0x743e2800b013d 0x143e88043174e 0x2ad427d87210fb2) (w 0x3c00b803f0012 0x2e0048b7d0032 0x1b54040816500f1 0x10c27d82c102be)))))))) (q (q (q (q (q (q (q (w 0x5c01f8009156a 0x2df400c800b001e 0xe841f2400b8012 0x15dc02e8834801f) (w 0x6617f85e50b96 0x23c15589e90f0d 0x1dc3c0823108a6 0x12e13d80170e16)) (q (w 0x1761d0811501e5 0x79c56187810d8a 0x9ec021804b0f1e 0x1e343b2800b0f06) (w 0x12e00b803f0dce 0x594155871500c5 0x7a2031c4970f1a 0x26c3c08ad113ca))) (q (q (w 0x10c031878f0a4a 0x1e3437382750096 0x2c00b803f0eca 0x1dc0a2876c8097) (w 0x2a42031c017029a 0x18c3bc8525008a 0x1ddc225876f1752 0x2acc1704045802e)) (q (w 0x20cc28e821f0a46 0x177442585cf0cee 0x2fa031c275042e 0x19442f28613053e) (w 0x1f241ee8a5d0ca6 0x127c03180770086 0x2c022804b029a 0x4c378406d8012)))) (q (q (q (w 0x1f2a009c017007e 0x70400f801d00ba 0x10c3eb872d0fca 0x103c32988fa803b) (w 0x74138892d0032 0x4c13a82c10086 0x4540fd401d8012 0x145c06980b8803f)) (q (w 0x124448084b5073e 0x7c03f80b31146 0x9441d0814b1472 0x11c020401f886e) (w 0x177406886530b9e 0x9d4506892d0032 0x139c458401985fe 0x179c103856f134a))) (q (q (w 0x283a020c62b0c5a 0x19dc2f2866d0472 0x10425080290ca6 0x107400c82bd0572) (w 0x1f240ce82310836 0x1f543f98043003e 0x4c00e87290fc2 0x12c005804500da)) (q (w 0x5a404940138012 0x4740b286a28033 0x1db41ee80190ef2 0xfc372809b0086) (w 0x2c0098009002e 0x53424f8062803b 0x6cc5c380b0803f 0xa6160801700aa))))) (q (q (q (q (w 0xa429282ff0279 0x7400f809b0086 0x12c00580090582 0x5c436c401d8026) (w 0xf740ea80270d6a 0x6402187c90fe6 0x1ddc37d82750136 0xfc0258013003a)) (q (w 0x233c0058009002e 0x8e419f40098036 0x1e1a005c5dd0cda 0x243714013813a) (w 0x1b8c0048002803b 0xe0048017007e 0x7600b803f0039 0x243ae84fb0005))) (q (q (w 0x1d8c2298bb6803f 0x1fc1d080770166 0x1d443a580170e9a 0x243b0827b003a) (w 0x146c465892a804f 0x127c291826505ee 0x53448e81bb03ea 0x116c3b184530d82)) (q (w 0x1d540e1823107ba 0x1d34001803d004e 0x9ec3a88703002e 0x1d5c00d80090ec2) (w 0x9c200fc01f0012 0x59406f876315e6 0xc27d875d0032 0x1d2c00b874d003a)))) (q (q (q (w 0x1d8400d8009003e 0xe8404b40038012 0x2bf43524009919e 0x1ebc3c740178f02) (w 0xa00ec78d0f06 0x9fc001401f85b6 0xa61898002804f 0xa01ec31d0005)) (q (w 0xf54001403f83de 0x11609680028083 0xa023c12b0005 0x4a4001404b823e) (w 0x17608d800280ab 0xa031c1130005 0x45c001406d8242 0x1fe177800280f7))) (q (q (w 0xa040c2f10005 0xbd400140838646 0x22e1908002810b 0xa046c31f0005) (w 0x1a7c00140979416 0x27609180028133 0x2a5a04fc6210005 0x2844001401f803e)) (q (w 0x2c62e080028143 0xa059c8dd0005 0x2bc400140b7952a 0x2f654980028173) (w 0xa05fc1390005 0x53c00140c3827e 0x34629580028197 0xa069cbc30005)))))) (q (q (q (q (q (w 0x284c00140d983ee 0x37641d800281b7 0xa06fca2d0005 0x1bc00140e189a2) (w 0x3960a8800280df 0xa073c4d30005 0x280400140e991e6 0x3ce13b800281db)) (q (w 0xa07bc87d0005 0x60c00140f98c9e 0x126024800281f7 0xa07ec1890005) (w 0x144001400d801a 0x42e50c800280a3 0xa01cc0390005 0x54c001410d826e))) (q (q (w 0x2be0578002821f 0x1a001c1ad0005 0x42c05880078232 0x268c51f80f100be) (w 0x17c16085508163 0x1c0978787085e 0x4465fb8bd3046e 0x2454275806f03d5)) (q (w 0x22c05f406f8082 0x75c2b2408b8022 0x255419a40bf83b6 0x2dc1b389e28227) (w 0x4c406c849d014a 0x5c40ef817b15ba 0x394046826c816f 0x1d343388780811b)))) (q (q (q (w 0x25c08587e681cb 0x10400681b70092 0x25405d8846822b 0x4160828180812b) (w 0x2fc08384f1030a 0x20c04581270266 0x29c08580df022a 0x38402080ed015a)) (q (w 0x35c13e85988117 0x3bc20c81090162 0x9b406180bf012a 0x130404e8237041a) (w 0x10c02482f703b2 0x30407a87808093 0x216a04ac04d01ae 0x1d8c3aa86830496))) (q (q (w 0x11843ff409d8e9a 0x251c37786fd11da 0x6d404e80950dce 0x23410680010aca) (w 0x1c52000c2f70022 0x13653c804d107e 0x1bf418088cb0761 0x3f401b804d0dce)) (q (w 0x125c05a8001034e 0x84c38780430092 0x2bc02f805104de 0x42c40080df05ee) (w 0x22c07680ad014e 0x6c08a804101c2 0x1e0c5dc8bba8003 0x83c36040498f1e))))) (q (q (q (q (w 0xf12026c7610ec6 0x22dc20340518972 0x124c02480cd0582 0x28c09d404981ae) (w 0x38c0bc89c48117 0x40aa80e10216 0x12402640018082 0x118446940498086)) (q (w 0x1bbc37e88ed0d72 0x3ca046c6e7128e 0xe8402380450332 0x290404180da808b) (w 0x25603d805d034a 0xf400382130309 0x407b800d012a 0x5ba04ec04102ae))) (q (q (w 0x27c07c80b91412 0x27204fc0dd00fe 0x68456e80a5020a 0x13c1098133017e) (w 0x13c401e800701b2 0x25404f800d01ee 0x1040008157008a 0x6dc0148010800f)) (q (w 0x84c10681310226 0x12fc5fc85650356 0xfdc0ab80450982 0x11404a809f000e) (w 0x1e020800102ae 0x442027c0f700dd 0x1ec02e80cb034a 0xe0ab80f10006)))) (q (q (q (w 0x1644c380b70301 0x1145ba81f302aa 0x166000804102ae 0x3ec02c80490119) (w 0x13c001809f05ee 0x40ab8039008a 0x6020800702aa 0xe04584931155)) (q (w 0x608680010035 0x220422c80890291 0x1e2ca86190b2e 0xaca01cc3f701b5) (w 0x31c15f86310436 0x1cac0bd8a3a8083 0x1bb449786f10126 0x13ac00686e70002))) (q (q (w 0x11600686fb128e 0x2ad2004cbc10011 0x7d2022c001008a 0x29dc00040498106) (w 0x13ec0f8404f801a 0x1760bd809280b3 0x109420f86a50f06 0x1b12037c78d0002)) (q (w 0x394132893d0026 0x9f403285990d0e 0x1e041ee806f1322 0x13c04784eb00ee) (w 0x10c06b800d0002 0x1640004013808a 0x13e2027c013008a 0xf7436c86a9144e))))))) (q (q (q (q (q (q (w 0x177410b87c9053e 0x2f3202cca3f0b2a 0x88c10e82b310ce 0x14d4558407b9206) (w 0x24f456981cd007a 0x13ac34a882304ca 0xb0443482168107 0x17c03282230106)) (q (w 0x13c047807700b2 0x11402180d70026 0x13ec00040138002 0xbdc029887e808b) (w 0x343a688471322 0x2642b0404f8086 0x1d5c43f823108a6 0x174029c0430e06))) (q (q (w 0xf7411b804f0176 0x13ac03b87551492 0x3400080450eba 0x4c08480430dc6) (w 0x24f410c8052809f 0x1d54022875d09d6 0x424027805f0012 0x109407f40098026)) (q (w 0x11644480008027 0x253c1e380710325 0x3c0cc804b06fa 0xe84128847b0076) (w 0x106c2fc8668801f 0x5c43e8404b88b2 0x1aa436a83830096 0x1f141ee86bd13ce)))) (q (q (q (w 0x177402086b1001e 0x1654452857110de 0x35c51f85970b32 0x13ec3ec87890086) (w 0x662007c0450002 0x11ec01d890f06fa 0x21d4005403b84a2 0x15a41ba830b082e)) (q (w 0xaf415c841d0836 0x17d422c89bb0462 0x5d4116822f0fa2 0x1a403389650202) (w 0x35c39087d90002 0x1f42020c7c507ba 0x104334845902f6 0x35c01d87c507ba))) (q (q (w 0x1ecc60086b10086 0x13ec111821d0f12 0x3c02f80450002 0x5f43e8400f8012) (w 0x1b52020c7eb00d6 0x1c4f387d102e2 0x229402087c507ba 0x28fc00985970d62)) (q (w 0x1fac576804301ae 0x11400084fb0fb2 0x10c5d381c2800f 0xec3e2817f0fa2) (w 0x427d87210f66 0x3c003805f008a 0x9543f940078012 0x1b12007c78f0382))))) (q (q (q (q (w 0x106c005401d803a 0x40c593830d083a 0x180c1ca87290fc2 0x3c00e88570582) (w 0xe8404d8a3900c2 0x18642cc80d70002 0x2e0218a3f0b2a 0x12c3c1860310ad)) (q (w 0x28c1ee86a90706 0x193425488a5001e 0x166406b827d0b2e 0x215a007c043147e) (w 0x763c787f30582 0x1e3400b883f072d 0xf7401640178f02 0xb0448187c902e2))) (q (q (w 0x125c00e801710ae 0x2294437800b001e 0x35c51f85970b32 0x2e00480010086) (w 0x3e3c7818d0fe5 0x1e043c182970f19 0x6343e440178e16 0xe641b98a56803b)) (q (w 0xb602f83c3078a 0xf74016818d0339 0x35c0078017003a 0x13e40ba86c4801f) (w 0x763c0868707ba 0x5c434680350cf5 0xe6400e807b02f6 0x35c5ac800f0786)))) (q (q (q (w 0x194111821d0086 0x24000800b00be 0x1ac01780148017 0xbc38f400f84a2) (w 0x1844808047001e 0x20241d082511472 0x1c021800901ae 0x1f2c0e086bc801f)) (q (w 0x28c1ee804a802b 0x762cb88a5083a 0x3ac016c1d10a7d 0x126c3e485250a86) (w 0x200c2cf801d0d7a 0x165430c859910de 0x279c0108ac4803b 0x743df8ad507ba))) (q (q (w 0x400784a9002a 0x1934452800901ae 0x28fc2cc886f0b2e 0x1ada007c00b0086) (w 0x563e587f315fa 0x4e3e480130d55 0xf744f381770049 0xac0be80150026)) (q (w 0x2294401886f001e 0x2451f85970b32 0x2c003804301ae 0x181c0b98492801f) (w 0x1f2c0e087d70d2e 0x5602889f08027 0x19fc00982970d1d 0x19e2009c6950d1a)))))) (q (q (q (q (q (w 0xf74009847f02fa 0x543468695154e 0x3c02f80651222 0x4005804301ae) (w 0x2003c0070012 0x265a005c007156a 0x2d44253863506b6 0x14fc146831103a2)) (q (w 0x200c4268a910a9a 0x186c30e84671102 0x18420f80cf0d72 0x1bb437888ed0df6) (w 0x1b741d0809b1472 0x1c00486fd0de6 0x1bea007c00b09fe 0x1bf436e86f1052e))) (q (q (w 0x3c37786ed0012 0xc341dc4013800e 0x1b9c4a3822709c6 0x5c435c817d0df6) (w 0x23b437d89e50d36 0x3c37786ed0026 0x1c00486fd0016 0x1d2401682d2800f)) (q (w 0xc34188830f1006 0x134064861d08ce 0x18403580cf0d82 0x28e43b08a6110fe) (w 0x1d8c3ac87030742 0x1d82005c7570086 0x1d5c0058755052e 0x2e02187630e06)))) (q (q (q (w 0x1a84331817b12d1 0x114c51180f507ba 0x12743b086c10eaa 0x400580370136) (w 0x1b8c08480430ec6 0x1e3a003c009000e 0x6540764009802e 0x3e23a80d28017)) (q (w 0x3b407384750329 0x13ec002800f000e 0x2a007c0070002 0x278a005c00701ce) (w 0xd9452381a90166 0x61c03b8495066a 0xf8c05488bf028e 0xe845b480bd00e6))) (q (q (w 0x4e488870f14e6 0x8c200ac03311e1 0x1e0c3c08a6f00de 0x24a00bc00f0e16) (w 0x4562801d82c2 0x42010c00f000e 0x24aa012c9e90556 0x179417b803d0422)) (q (w 0x126c20586231562 0x840128453091a 0x12400b88090142 0x2010c00f0002) (w 0x760078007003a 0x21d400e8ac50121 0x1d5c3ea82170bba 0x10c02480170042))))) (q (q (q (q (w 0x13dc21d4017801e 0x24ac2ee885d0006 0x1a541ee830d047a 0x7040b087e10db2) (w 0x2b1420f841b0146 0x2a8c0218009083a 0xbdc15787ca8007 0x1cc0b080e90dfe)) (q (w 0x1f2a00ec49b0c32 0x24ac186872d0462 0x2ac31185e5003a 0x2455180030936) (w 0x3143b140038086 0x20642ee852510ea 0x67449c823d118e 0x1a540188678803b))) (q (q (w 0x2f34463821b0d06 0x126c31185e50b96 0x5645628715003a 0x10c004800302b6) (w 0x124c03e86ce8007 0xf7408e86ad02b2 0x1d5c3df87d50fae 0x1c00b80090006)) (q (w 0x2c00980430002 0x1c00a800f000e 0x1cbc02d884e8007 0x6840d281a3122a) (w 0x261c00f8199032a 0x11d4003806d00aa 0xe003800f0006 0x260138b0701c5)))) (q (q (q (w 0x2040148b070021 0x427d80050012 0x2c0038003012e 0x2562004c007002a) (w 0x1f2c35587c9058a 0x217440188ab0eaa 0x2b1424d86190c3a 0x492007c00d0086)) (q (w 0x1d5c3df86ad07ba 0x10c19b800f021e 0x18c0b1800d0926 0x1c00480f100aa) (w 0x13bc45d40038006 0x21406d84dd0072 0x1d45b440098216 0x3600580030742))) (q (q (w 0x1e32007c0930001 0x1e3c5fd878117da 0x1452008c7150d4a 0x36c00488ef0966) (w 0x2b82004c10b010a 0x4e28a85130972 0x1adc355885b0d31 0x18b42d981bd010e)) (q (w 0x8c5fe87330942 0x17c1b9822500ae 0x19dc13780e9098e 0xcd426b85b910ea) (w 0x74c28785dd01a2 0x7745e681a9038a 0xfc009823701aa 0x34008800903c6))))))))) (q (q (q (w 0x10c27d8005001e 0x1c00181690002 0x1c001815f0016 0x1400a8006800b) (w 0x16001800702ca 0xc004c16b000d 0xcd403f4005800a 0x65c0d18195034a)) (q (w 0x140368063130e 0x1e412a4005800e 0x2f3402185e1084a 0x1e243f5875d0d62) (w 0x640b4823f09f6 0x5ac00380030002 0x12000c003000e 0x24000800708ea))) (q (w 0x1c00181650006 0xe1a980018036 0xc1df83550001 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h80 h95 h103 h115 h117 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1088 18),(R u98 Z2148 98),Z3697⟩,⟨(R u103 Z345 103),(R (R Z1283 u91 91) u121 121),Z2368,Z3900⟩,⟨Z631,Z1507,(R u55 Z2860 55),Z3982⟩,⟨(R u80 Z824 80),(R u40 (R u34 Z1800 34) 40),Z3412,Z4069⟩⟩,⟨⟨(R u1 Z101 1),(R u55 Z1145 55),Z2230,Z3763⟩,⟨(R u1 Z424 1),(R u82 Z1331 82),(R (R Z2511 u51 51) u53 53),(R Z3923 u91 91)⟩,⟨Z656,Z1535,(R (R Z2938 u59 59) u61 61),Z4009⟩,⟨(R u82 Z901 82),(R u117 (R u103 Z1892 103) 117),Z3488,Z4096⟩⟩,⟨⟨(R u1 Z205 1),Z1192,(R (R Z2302 u47 47) u61 61),Z3821⟩,⟨Z497,Z1401,(R u123 (R u115 Z2635 115) 123),(R Z3944 u91 91)⟩,⟨(R Z695 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4027⟩,⟨(R u115 Z962 115),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3561,Z4125⟩⟩,⟨⟨Z302,Z1225,Z2339,Z3860⟩,⟨(R (R Z562 u91 91) u107 107),(R (R Z1469 u31 31) u61 61),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3963⟩,⟨(R u80 Z808 80),(R u98 Z1731 98),(R (R Z3227 u125 125) u128 128),(R (R Z4048 u91 91) u124 124)⟩,⟨(R u82 Z1012 82),Z2089,Z3616,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1107 82),(R u98 Z2158 98),Z3722⟩,⟨(R u40 Z372 40),(R u18 Z1296 18),Z2374,Z3904⟩,⟨Z638,Z1513,(R u55 Z2866 55),Z3986⟩,⟨Z830,(R u40 (R u34 Z1811 34) 40),Z3434,Z4075⟩⟩,⟨⟨(R u65 Z117 65),Z1158,Z2240,Z3769⟩,⟨(R u65 Z441 65),Z1344,(R u34 (R u18 Z2561 18) 34),(R Z3929 u107 107)⟩,⟨Z660,Z1541,Z2971,(R Z4013 u124 124)⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1906 34) 40),Z3495,(R Z4100 u124 124)⟩⟩,⟨⟨(R u1 Z212 1),Z1200,(R (R Z2323 u111 111) u125 125),Z3830⟩,⟨Z519,Z1407,Z2647,Z3948⟩,⟨Z722,Z1659,Z3196,Z4033⟩,⟨(R u18 Z972 18),(R u40 Z2025 40),Z3578,(R Z4131 u124 124)⟩⟩,⟨⟨Z317,Z1229,Z2348,Z3866⟩,⟨(R Z588 u16 16),Z1478,(R Z2776 u53 53),Z3967⟩,⟨(R u80 Z812 80),(R u98 Z1737 98),Z3321,Z4052⟩,⟨(R Z1046 u53 53),Z2117,Z3632,(R Z4162 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1120 82),(R (R Z2191 u47 47) u59 59),Z3737⟩,⟨Z406,(R u18 Z1305 18),Z2379,Z3914⟩,⟨Z646,Z1520,(R (R Z2907 u119 119) u128 128),Z3991⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z3452,(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1179 u95 95) u119 119),Z2267,Z3794⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨Z666,Z1547,Z2990,(R Z4017 u91 91)⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1918 34) 40),Z3505,(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z232 65),Z1213,(R (R Z2328 u111 111) u125 125),Z3840⟩,⟨Z528,Z1414,(R u115 Z2679 115),Z3953⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z3200 u61 61) u64 64),(R Z4037 u91 91)⟩,⟨(R u18 Z985 18),(R u40 Z2031 40),Z3591,Z4137⟩⟩,⟨⟨(R u103 Z333 103),Z1236,Z2358,Z3875⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R u117 Z2787 117),Z3972⟩,⟨(R u80 Z816 80),(R u98 (R Z1745 u66 66) 98),Z3333,Z4058⟩,⟨Z1063,(R u34 Z2126 34),Z3641,(R Z4166 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u55 Z1133 55),Z2223,Z3758⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),(R u40 Z2446 40),Z3918⟩,⟨Z651,Z1530,Z2922,Z3997⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z3463,Z4085⟩⟩,⟨⟨Z159,Z1184,Z2285,Z3816⟩,⟨Z459,Z1395,(R u123 (R u115 Z2628 115) 123),Z3940⟩,⟨Z671,Z1617,(R (R Z3013 u121 121) u124 124),(R Z4023 u107 107)⟩,⟨Z934,(R u98 Z1937 98),Z3536,(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨Z249,Z1217,Z2332,Z3849⟩,⟨Z532,(R (R Z1444 u91 91) u124 124),(R u117 Z2736 117),(R Z3959 u124 124)⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1695 65) 98),Z3223,(R Z4042 u91 91)⟩,⟨(R u82 Z1007 82),Z2067,Z3596,Z4145⟩⟩,⟨⟨(R u103 Z341 103),Z1256,Z2363,Z3895⟩,⟨Z626,Z1501,Z2805,(R Z3978 u121 121)⟩,⟨(R u80 Z820 80),(R u103 Z1779 103),Z3341,Z4064⟩,⟨Z1070,(R u34 Z2134 34),Z3661,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1089 18),(R u98 Z2151 98),Z3716⟩,⟨(R u103 Z346 103),(R (R Z1285 u91 91) u121 121),Z2369,(R Z3901 u91 91)⟩,⟨Z632,Z1508,(R u55 (R u40 Z2862 40) 55),(R Z3983 u91 91)⟩,⟨(R u80 Z825 80),(R u34 Z1801 34),Z3417,Z4070⟩⟩,⟨⟨(R u1 Z102 1),(R u55 Z1148 55),Z2231,Z3764⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨Z657,Z1536,Z2965,Z4010⟩,⟨(R u82 Z902 82),(R u103 Z1893 103),Z3489,(R Z4097 u121 121)⟩⟩,⟨⟨(R u1 Z206 1),Z1196,Z2307,Z3823⟩,⟨Z512,Z1403,(R u115 Z2636 115),Z3945⟩,⟨(R u80 Z700 80),(R u80 Z1646 80),(R (R Z3094 u59 59) u64 64),Z4030⟩,⟨(R Z964 u91 91),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3572,Z4126⟩⟩,⟨⟨Z305,Z1226,Z2341,Z3861⟩,⟨(R (R Z563 u91 91) u107 107),(R (R Z1470 u31 31) u61 61),Z2753,(R Z3964 u91 91)⟩,⟨(R u80 Z809 80),(R u98 Z1732 98),Z3317,(R Z4049 u91 91)⟩,⟨Z1023,Z2097,Z3618,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),(R u98 Z2160 98),Z3724⟩,⟨(R Z374 u16 16),(R u18 Z1297 18),Z2375,(R Z3907 u107 107)⟩,⟨Z639,Z1515,(R u55 (R u40 Z2869 40) 55),Z3987⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1812 34) 40),Z3437,(R Z4076 u121 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1161,Z2242,Z3773⟩,⟨(R u65 Z443 65),Z1349,(R u98 (R u82 Z2577 82) 98),Z3930⟩,⟨Z663,Z1542,Z2972,(R Z4014 u124 124)⟩,⟨(R u82 Z909 82),(R u34 Z1910 34),Z3496,Z4101⟩⟩,⟨⟨(R u1 Z213 1),Z1202,(R (R Z2325 u111 111) u125 125),Z3833⟩,⟨Z522,Z1411,Z2664,(R Z3950 u107 107)⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),Z3197,(R Z4034 u91 91)⟩,⟨(R u18 Z974 18),(R u40 Z2026 40),Z3579,Z4132⟩⟩,⟨⟨(R Z323 u39 39),Z1231,Z2349,Z3868⟩,⟨(R Z590 u16 16),Z1490,(R u117 Z2781 117),Z3968⟩,⟨(R u80 Z813 80),(R u98 Z1739 98),Z3325,(R Z4054 u107 107)⟩,⟨Z1051,(R u34 Z2119 34),Z3633,(R Z4163 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1121 82),(R (R Z2193 u47 47) u59 59),Z3739⟩,⟨(R u1 Z408 1),(R u18 Z1306 18),Z2380,(R Z3915 u121 121)⟩,⟨Z647,Z1527,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3992⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z3456,(R Z4082 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1180 u95 95) u119 119),(R (R Z2270 u107 107) u124 124),Z3799⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),(R u123 (R u115 Z2622 115) 123),(R Z3937 u121 121)⟩,⟨Z667,Z1551,Z2991,Z4019⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),Z3506,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z233 65),Z1214,Z2329,Z3841⟩,⟨Z529,Z1415,(R u115 Z2680 115),Z3954⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),(R (R Z3201 u61 61) u64 64),(R (R Z4039 u91 91) u107 107)⟩,⟨(R u82 Z997 82),(R u40 (R Z2032 u39 39) 40),Z3593,(R Z4138 u121 121)⟩⟩,⟨⟨(R u103 Z335 103),Z1247,Z2359,Z3876⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),(R u117 Z2788 117),Z3973⟩,⟨(R u80 Z817 80),Z1746,Z3335,Z4061⟩,⟨(R u117 Z1064 117),(R u34 Z2128 34),Z3642,(R Z4167 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u55 Z1136 55),Z2224,Z3759⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3919⟩,⟨Z652,Z1532,(R (R Z2933 u59 59) u61 61),Z3998⟩,⟨(R u18 Z890 18),(R (R Z1875 u39 39) u53 53),Z3464,Z4086⟩⟩,⟨⟨(R Z190 u66 66),Z1187,(R (R Z2297 u47 47) u61 61),Z3817⟩,⟨(R Z483 u2 2),Z1398,(R u123 (R u115 Z2629 115) 123),Z3941⟩,⟨Z678,(R (R Z1628 u31 31) u64 64),(R (R Z3015 u121 121) u124 124),Z4024⟩,⟨(R Z940 u51 51),(R u98 Z1948 98),Z3540,(R (R Z4122 u107 107) u124 124)⟩⟩,⟨⟨Z261,Z1218,Z2333,Z3854⟩,⟨Z539,Z1447,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3960⟩,⟨(R u80 Z805 80),(R u34 Z1719 34),(R (R Z3224 u125 125) u128 128),(R Z4043 u91 91)⟩,⟨(R u82 Z1008 82),Z2070,Z3613,Z4146⟩⟩,⟨⟨(R u103 Z342 103),Z1259,Z2364,Z3896⟩,⟨Z627,Z1502,(R u63 (R u55 Z2815 55) 63),(R Z3979 u124 124)⟩,⟨(R u80 Z821 80),(R u115 Z1782 115),Z3363,Z4065⟩,⟨(R u18 Z1081 18),(R u34 Z2135 34),Z3670,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1094 18),(R u98 Z2154 98),Z3718⟩,⟨Z347,Z1288,Z2370,Z3902⟩,⟨Z633,Z1509,(R u55 Z2863 55),(R Z3984 u91 91)⟩,⟨(R u80 Z827 80),(R u34 Z1802 34),Z3420,Z4071⟩⟩,⟨⟨(R u1 Z103 1),(R Z1150 u31 31),Z2233,Z3765⟩,⟨(R u65 Z437 65),Z1337,(R u34 (R u18 Z2557 18) 34),Z3925⟩,⟨Z658,Z1539,Z2966,(R Z4011 u121 121)⟩,⟨(R u82 Z903 82),(R u117 (R u103 Z1894 103) 117),Z3491,(R Z4098 u121 121)⟩⟩,⟨⟨(R u1 Z207 1),Z1197,Z2311,Z3824⟩,⟨Z513,Z1404,(R u123 (R u115 Z2640 115) 123),Z3946⟩,⟨(R u80 Z701 80),(R u80 Z1649 80),(R (R Z3096 u59 59) u64 64),(R Z4031 u121 121)⟩,⟨Z970,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3574,Z4129⟩⟩,⟨⟨Z308,Z1227,Z2343,Z3863⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),Z2767,Z3965⟩,⟨(R u80 Z810 80),(R u98 Z1735 98),Z3318,Z4050⟩,⟨Z1025,(R (R Z2114 u107 107) u121 121),Z3619,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1113 82),Z2166,Z3733⟩,⟨(R u80 Z387 80),(R u18 Z1299 18),Z2377,Z3908⟩,⟨Z643,Z1516,Z2898,Z3988⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),Z3439,(R Z4077 u124 124)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1177 u95 95) u119 119),Z2243,Z3774⟩,⟨(R u65 Z446 65),(R Z1362 u31 31),(R u98 (R u82 Z2583 82) 98),Z3931⟩,⟨Z664,Z1545,Z2977,Z4015⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1916 34) 40),Z3498,Z4102⟩⟩,⟨⟨Z218,Z1210,(R (R Z2326 u111 111) u125 125),Z3835⟩,⟨Z524,Z1412,Z2665,Z3951⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z3198 u61 61) u64 64),(R Z4035 u91 91)⟩,⟨(R u18 Z981 18),(R u40 Z2028 40),Z3582,Z4133⟩⟩,⟨⟨(R u103 Z330 103),Z1234,Z2356,Z3873⟩,⟨(R Z591 u16 16),(R Z1494 u95 95),(R u117 Z2782 117),(R Z3970 u107 107)⟩,⟨(R u80 Z814 80),(R u98 Z1740 98),Z3327,Z4055⟩,⟨(R u117 Z1053 117),(R u34 Z2122 34),Z3637,Z4164⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1129,(R (R Z2195 u47 47) u59 59),Z3741⟩,⟨(R u1 Z411 1),(R u82 Z1316 82),Z2381,(R Z3916 u124 124)⟩,⟨Z648,Z1528,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3995 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),Z3460,Z4083⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1181 u95 95) u119 119),(R (R Z2273 u107 107) u124 124),Z3800⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),(R u115 Z2623 115),(R Z3938 u124 124)⟩,⟨Z668,Z1552,Z3010,Z4020⟩,⟨Z917,(R u34 Z1924 34),Z3524,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),Z1215,Z2330,Z3842⟩,⟨Z530,Z1432,(R u117 Z2732 117),Z3957⟩,⟨(R u80 Z752 80),(R u98 (R u65 Z1692 65) 98),Z3220,(R Z4040 u91 91)⟩,⟨(R u82 Z998 82),(R u40 (R Z2034 u39 39) 40),Z3594,(R Z4139 u124 124)⟩⟩,⟨⟨(R u103 Z336 103),Z1248,Z2361,Z3879⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),Z2793,Z3974⟩,⟨(R u80 Z818 80),(R (R Z1769 u39 39) u51 51),Z3337,(R Z4062 u121 121)⟩,⟨(R u117 Z1065 117),(R u34 Z2131 34),Z3644,(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u55 Z1139 55),Z2228,Z3760⟩,⟨(R u1 Z421 1),(R u82 Z1325 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3920⟩,⟨Z653,Z1533,(R (R Z2934 u59 59) u61 61),Z3999⟩,⟨(R u18 Z891 18),(R u117 (R u103 Z1881 103) 117),Z3465,Z4090⟩⟩,⟨⟨(R u1 Z195 1),Z1190,(R (R Z2299 u47 47) u61 61),Z3818⟩,⟨(R Z484 u2 2),Z1399,(R u115 Z2630 115),Z3942⟩,⟨Z690,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3087,Z4025⟩,⟨(R Z941 u51 51),(R u103 Z1997 103),Z3553,(R Z4123 u107 107)⟩⟩,⟨⟨Z262,Z1223,Z2337,Z3858⟩,⟨Z543,Z1452,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3961⟩,⟨(R u80 Z806 80),(R u34 Z1720 34),(R (R Z3225 u125 125) u128 128),(R Z4046 u91 91)⟩,⟨(R u82 Z1009 82),Z2076,Z3614,(R Z4147 u121 121)⟩⟩,⟨⟨Z343,Z1260,Z2365,Z3897⟩,⟨Z628,Z1503,(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55),Z3980⟩,⟨(R u80 Z822 80),(R u115 (R u103 Z1791 103) 115),Z3385,Z4066⟩,⟨(R u18 Z1082 18),(R u34 Z2137 34),Z3690,(R u18 Z1082 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1103 82),(R u98 Z2157 98),Z3719⟩,⟨(R u40 Z369 40),(R u18 Z1290 18),Z2371,Z3903⟩,⟨Z634,Z1510,(R u55 (R u40 Z2865 40) 55),Z3985⟩,⟨(R u80 Z829 80),(R u40 (R u34 Z1810 34) 40),Z3432,Z4072⟩⟩,⟨⟨(R u1 Z104 1),Z1156,Z2235,Z3767⟩,⟨(R u65 Z440 65),Z1343,(R u34 (R u18 Z2560 18) 34),Z3926⟩,⟨Z659,Z1540,Z2968,(R Z4012 u121 121)⟩,⟨(R u82 Z906 82),(R u117 Z1898 117),Z3493,(R Z4099 u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z1199,Z2320,Z3825⟩,⟨Z518,Z1406,(R (R u115 Z2643 115) u119 119),Z3947⟩,⟨(R u80 Z713 80),(R (R Z1654 u95 95) u128 128),Z3177,(R Z4032 u124 124)⟩,⟨(R u18 Z971 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3575,(R Z4130 u121 121)⟩⟩,⟨⟨Z314,Z1228,Z2345,Z3864⟩,⟨Z575,(R (R Z1473 u31 31) u61 61),Z2773,Z3966⟩,⟨(R u80 Z811 80),(R u98 Z1736 98),Z3319,Z4051⟩,⟨Z1037,(R (R Z2116 u107 107) u121 121),Z3620,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1115 82),Z2174,Z3735⟩,⟨(R u80 Z396 80),(R u18 Z1303 18),Z2378,Z3909⟩,⟨Z645,Z1519,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3990⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),Z3445,Z4078⟩⟩,⟨⟨(R u65 Z127 65),(R Z1178 u119 119),Z2262,Z3793⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨Z665,Z1546,Z2989,Z4016⟩,⟨(R u82 Z912 82),(R u40 (R u34 Z1917 34) 40),Z3500,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z231 65),Z1212,(R Z2327 u125 125),Z3837⟩,⟨Z525,Z1413,(R Z2670 u51 51),Z3952⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z3199 u61 61) u64 64),(R Z4036 u91 91)⟩,⟨(R u18 Z983 18),(R u40 Z2029 40),Z3589,Z4134⟩⟩,⟨⟨Z332,Z1235,Z2357,Z3874⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),(R u117 Z2783 117),Z3971⟩,⟨(R u80 Z815 80),(R u98 Z1742 98),Z3328,Z4056⟩,⟨(R u117 Z1058 117),(R u34 Z2125 34),Z3639,(R (R Z4165 u121 121) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1130,(R (R Z2196 u47 47) u59 59),Z3756⟩,⟨(R u1 Z414 1),(R u82 Z1319 82),Z2435,Z3917⟩,⟨Z650,Z1529,(R (R Z2911 u104 104) u128 128),(R Z3996 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z3462,Z4084⟩⟩,⟨⟨Z158,Z1182,Z2276,Z3813⟩,⟨Z455,Z1394,(R u115 Z2624 115),Z3939⟩,⟨Z669,Z1606,(R (R Z3012 u121 121) u124 124),Z4021⟩,⟨Z922,(R u98 Z1936 98),Z3525,(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),Z1216,Z2331,Z3848⟩,⟨Z531,Z1437,(R u117 Z2733 117),(R Z3958 u121 121)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),Z3221,(R Z4041 u91 91)⟩,⟨(R u82 Z999 82),Z2064,Z3595,Z4140⟩⟩,⟨⟨Z340,Z1251,Z2362,Z3881⟩,⟨Z624,Z1500,Z2794,Z3977⟩,⟨(R u80 Z819 80),(R u115 (R u103 Z1778 103) 115),Z3339,(R Z4063 u124 124)⟩,⟨(R u117 Z1069 117),(R u34 Z2132 34),Z3651,(R u117 Z1069 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u55 Z1142 55),Z2229,Z3762⟩,⟨(R u1 Z423 1),(R u82 Z1329 82),Z2488,Z3922⟩,⟨Z654,Z1534,(R (R Z2935 u59 59) u61 61),Z4000⟩,⟨(R u18 (R Z900 u2 2) 18),(R u117 Z1886 117),Z3467,Z4095⟩⟩,⟨⟨(R u1 Z200 1),Z1191,(R (R Z2300 u47 47) u61 61),Z3820⟩,⟨Z488,Z1400,(R u123 (R u115 Z2634 115) 123),Z3943⟩,⟨(R Z694 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z4026⟩,⟨(R u115 Z950 115),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3560,Z4124⟩⟩,⟨⟨Z300,Z1224,Z2338,Z3859⟩,⟨(R (R Z561 u91 91) u107 107),Z1453,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3962⟩,⟨(R u80 Z807 80),(R u34 (R Z1729 u2 2) 34),(R (R Z3226 u125 125) u128 128),(R (R Z4047 u91 91) u121 121)⟩,⟨(R u82 Z1011 82),Z2086,Z3615,(R Z4148 u121 121)⟩⟩,⟨⟨(R u103 Z344 103),Z1267,Z2367,Z3898⟩,⟨Z630,Z1504,Z2859,Z3981⟩,⟨(R u80 Z823 80),Z1799,Z3395,(R Z4068 u107 107)⟩,⟨(R u18 Z1083 18),(R u98 Z2145 98),Z3694,(R u18 Z1083 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
