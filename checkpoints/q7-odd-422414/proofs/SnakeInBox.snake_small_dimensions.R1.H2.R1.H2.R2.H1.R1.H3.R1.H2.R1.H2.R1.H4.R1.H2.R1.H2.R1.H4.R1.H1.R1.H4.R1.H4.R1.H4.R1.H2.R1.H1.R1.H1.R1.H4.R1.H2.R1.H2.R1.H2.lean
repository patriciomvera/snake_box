import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2576197 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126458199326806) (lf 90119) (lf 90119)) (lf 811043) (lf 16309199059) (lf 3293463)) (node (lf 3154255887) (lf 62126769446929) (lf 14967005387) (lf 3539279)) (node (lf 47832446984199) (lf 136901614297241) (lf 131957033582792) (lf 13087408144)) (node (lf 85837127663781805736280076) (lf 1859779) (lf 13724918087124272316500) (lf 16643981347))) (node (node (node (lf 2617368583) (lf 131956831289446) (lf 2617368583) (lf 2617368583)) (lf 126455515504774) (lf 14295916693) (lf 3195173)) (node (lf 783705509597364358) (lf 16308953267) (lf 16980353237) (lf 3514795)) (node (lf 118209782210711) (lf 102816351084699) (lf 129757540335786) (lf 13087473688)) (node (lf 1288047087694561294) (lf 1035945575462789314) (lf 1693419988130267224) (lf 12214362166))) (node (node (lf 110510650499207) (lf 11745452171) (lf 999917878962176150) (lf 3277107)) (node (lf 1812111379) (lf 1548437) (lf 133056343859394) (lf 3375473)) (node (lf 7969822190145161576596) (lf 12953559227) (lf 16040911023) (lf 117658213859356)) (node (lf 35736342749209) (lf 1486229663507824650) (lf 8389566557) (lf 126456320278586))) (node (node (lf 13624270987) (lf 1360112928808026126) (lf 136903762043093) (lf 3473729)) (node (lf 86321931657363) (lf 100617260679318) (lf 1071984270166999206) (lf 3219847)) (node (lf 10537361555) (lf 1441187618644951072) (lf 7718330451) (lf 10603986974)) (node (lf 88521357631633) (lf 183623408467982) (lf 1949918) (lf 14362894422)))) (node (node (node (node (lf 1138823) (lf 138552827412566) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 16309182611) (lf 3162395)) (node (lf 25840603750407) (lf 132504104607889) (lf 122060556353738) (lf 3359063)) (node (lf 118207768879251) (lf 136902151184537) (lf 16040960203) (lf 126453501706256)) (node (lf 6936696433977169445004) (lf 1745091) (lf 16712114419) (lf 105564793733166))) (node (node (node (lf 10134560903) (lf 133057014022256) (lf 10134560903) (lf 10134560903)) (lf 7046766631) (lf 14832803989) (lf 3162407)) (node (lf 88520417992845) (lf 102816619585683) (lf 16980353181) (lf 3309923)) (node (lf 7896026205551489900690) (lf 103366643761306) (lf 68727060930605) (lf 131951596797976)) (node (lf 720663361889681550) (lf 1646665) (lf 136905641238745) (lf 12214640694))) (node (node (lf 1138699) (lf 4094009387) (lf 53332287348821) (lf 3424567)) (node (lf 5570224147) (lf 31339772796951) (lf 958565) (lf 3539313)) (node (lf 1269787) (lf 16980091067) (lf 1657386792527921200) (lf 131951865233436)) (node (lf 53330676293663) (lf 761933) (lf 8389369917) (lf 138550948364346))) (node (node (lf 7453250302387237781643) (lf 1071953480082866318) (lf 136903762043033) (lf 3178821)) (node (lf 954848893111279762) (lf 66524816023607) (lf 1908841) (lf 3391869)) (node (lf 102815008776339) (lf 106115490054320) (lf 134706483716307) (lf 133051511095326)) (node (lf 106113677910161) (lf 925769) (lf 3260675) (lf 15435874371)))) (node (node (node (node (lf 1597579) (lf 16241279072) (lf 1597579) (lf 1597579)) (lf 88858040197222780681601030) (lf 6241820755) (lf 3522845)) (node (lf 87420906365067) (lf 131954281685136) (lf 122059885199514) (lf 3539287)) (node (lf 100615582834823) (lf 4094124059) (lf 15906463915) (lf 138548129792016)) (node (lf 8117414155484147122316) (lf 116561924391106) (lf 139104933028053) (lf 11677728814))) (node (node (node (lf 11208351879) (lf 138554706460786) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 1540279456911474710) (lf 3375405)) (node (lf 97316510998665) (lf 1089973376620322962) (lf 1827031) (lf 3457383)) (node (lf 1253401) (lf 35738222026781) (lf 16980484301) (lf 86871887822876)) (node (lf 999887088878010510) (lf 7047159881) (lf 136905573990584) (lf 136351656640566))) (node (node (lf 2885902347) (lf 7315365933) (lf 53332287348761) (lf 3211577)) (node (lf 10403094675) (lf 1396146124410372118) (lf 1612345848116297766) (lf 3252619)) (node (lf 32437673615379) (lf 139101174472861) (lf 1085498367919587504) (lf 10603487262)) (node (lf 35736342732817) (lf 15906480331) (lf 139104664395965) (lf 12885688384))) (node (node (lf 112159850864778) (lf 35737416622125) (lf 977398781112287384) (lf 3293509)) (node (lf 47830836387863) (lf 66524816023593) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 12550660251) (lf 1597507) (lf 134156727894194) (lf 12214255651)) (node (lf 106113677861009) (lf 7584096333) (lf 3350935) (lf 16241279043)))) (node (node (node (node (lf 1006706695) (lf 16107044965) (lf 1006706695) (lf 1006706695)) (lf 127005338427527) (lf 7852433429) (lf 3473695)) (node (lf 96217938927759) (lf 63225610002451) (lf 68725987057741) (lf 3375457)) (node (lf 118208171532435) (lf 11584825526706189451290) (lf 15235375275) (lf 100065759117336)) (node (lf 17044242358287) (lf 127008023060679) (lf 1135043461982863572) (lf 136351119769646))) (node (node (lf 13356032135) (lf 32438747488267) (lf 119311441748167) (lf 3457327)) (node (lf 792721505079378060) (lf 2007219) (lf 1585320401323098144) (lf 3309929)) (node (lf 119307817394327) (lf 35738221912093) (lf 16175194343) (lf 102265050841116)) (node (lf 18144022470673) (lf 15638143177) (lf 1024059) (lf 13087752250))) (node (node (lf 11476770955) (lf 11142049619144025096206) (lf 66526426865689) (lf 3350935)) (node (lf 12013756563) (lf 828762948696850582) (lf 128108608643239) (lf 3473785)) (node (lf 87421711769739) (lf 35738221944865) (lf 1990771) (lf 105563719991326)) (node (lf 53328528744465) (lf 15906480269) (lf 139104597278908) (lf 133053792796736))) (node (node (lf 25839664226315) (lf 35737416622097) (lf 14967087259) (lf 3359055)) (node (lf 47832446984211) (lf 12416639129) (lf 132506789404873) (lf 100065222246416)) (node (lf 1286173) (lf 811075) (lf 2007157) (lf 14362001443)) (node (lf 864779649611399312) (lf 12470512450370236071954) (lf 3547567) (lf 16912449603))))) (node (node (node (node (node (lf 155659) (lf 131955757547606) (lf 155659) (lf 155659)) (lf 1315106069726691362) (lf 16309215443) (lf 3424537)) (node (lf 25840603750411) (lf 106114751783057) (lf 14967005339) (lf 3162451)) (node (lf 84023517438318590189256710) (lf 12953526425) (lf 136355080093896) (lf 117657408552976)) (node (lf 121506840682651) (lf 11953940565911115726914) (lf 13724936101522781798484) (lf 16912449571))) (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 126456052375686) (lf 14832836821) (lf 3260709)) (node (lf 783713206178758790) (lf 12550824083) (lf 14832803997) (lf 3539297)) (node (lf 118209782145159) (lf 846779546229620890) (lf 130857051963562) (lf 117657945423896)) (node (lf 1288046537603203086) (lf 963880284776317062) (lf 1693419988130267192) (lf 13087719478))) (node (node (lf 110511187370119) (lf 12550758539) (lf 999917878962077846) (lf 3309875)) (node (lf 3422724115) (lf 2007229) (lf 827491) (lf 3441009)) (node (lf 7969822186296669536392) (lf 106115557187741) (lf 1974385) (lf 10469769244)) (node (lf 53328528793625) (lf 1679563) (lf 8389566525) (lf 131953878499386))) (node (node (lf 11476885643) (lf 97318524510375) (lf 119311441764505) (lf 3506497)) (node (lf 117108257235091) (lf 1515577) (lf 8781695141208057757862) (lf 3277179)) (node (lf 102814874558603) (lf 106115557105825) (lf 7718330419) (lf 10604027934)) (node (lf 106113677910173) (lf 794701) (lf 3162371) (lf 786499)))) (node (node (node (node (lf 1204359) (lf 827488) (lf 1204359) (lf 1204359)) (lf 30239724199943) (lf 8929188018558074372242) (lf 3244315)) (node (lf 2080497671) (lf 105564995960976) (lf 122060556353690) (lf 3424599)) (node (lf 87421443301511) (lf 1531963) (lf 16040960171) (lf 131951059927056)) (node (lf 8117288054694580748428) (lf 1679561) (lf 139104664576213) (lf 11677491246))) (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 1761367) (lf 3309863)) (node (lf 97316511015053) (lf 133603213631667) (lf 139103053717661) (lf 3342691)) (node (lf 7896026202252887867526) (lf 846779546229620890) (lf 13429734148748914294828) (lf 133051108442136)) (node (lf 8191075032088930599054) (lf 598087) (lf 136904835801273) (lf 126456051843126))) (node (node (lf 1006739467) (lf 4094042157) (lf 66526426882133) (lf 3473719)) (node (lf 3422773267) (lf 1396146674501828646) (lf 1892455) (lf 3277173)) (node (lf 17044376608787) (lf 139100906021021) (lf 132507192074417) (lf 133051376877596)) (node (lf 18143888220177) (lf 893005) (lf 68727329235005) (lf 12885450816))) (node (node (lf 1155085) (lf 1071953480082833550) (lf 136903762026649) (lf 3195205)) (node (lf 1237015) (lf 31339772715033) (lf 66528037642343) (lf 3416479)) (node (lf 10671579283) (lf 106115490054304) (lf 134706483585203) (lf 136350046027806)) (node (lf 88521223381137) (lf 925793) (lf 3285391) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 16643981408) (lf 1597587) (lf 1597587)) (lf 88859811120682653817520134) (lf 7852433491) (lf 3359007)) (node (lf 96216999387275) (lf 1466419) (lf 1810525) (lf 3244381)) (node (lf 118207768879239) (lf 3959840811) (lf 16040878283) (lf 85772107743256)) (node (lf 8117414157133615890572) (lf 1630279) (lf 16980582645) (lf 126455514972206))) (node (node (node (lf 13355835527) (lf 138555109113976) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 1540279456911376406) (lf 3359023)) (node (lf 97317584773257) (lf 1515699) (lf 1826975) (lf 3506535)) (node (lf 84628054252200188107210772) (lf 68723839311931) (lf 139104396091597) (lf 10469269532)) (node (lf 999886538786652302) (lf 14564270279) (lf 136904768684216) (lf 138550679928886))) (node (node (lf 5033385995) (lf 90673421238059478307651596) (lf 66526426882073) (lf 3391803)) (node (lf 10403111059) (lf 101717107957911) (lf 1612345848116068390) (lf 3375481)) (node (lf 32437673615371) (lf 16980091037) (lf 1085498367919587504) (lf 95668115193886)) (node (lf 53328528777233) (lf 13758980237) (lf 139104127525053) (lf 12885729344))) (node (node (lf 112160656171146) (lf 62125695688749) (lf 1117012018828214424) (lf 3342661)) (node (lf 47832447000599) (lf 66524816023577) (lf 108807751456828358694338600) (lf 86871082516496)) (node (lf 12550627475) (lf 581699) (lf 134156727763122) (lf 12482723875)) (node (lf 725166411895472272) (lf 7584096273) (lf 3449251) (lf 16241942642)))) (node (node (node (node (lf 2617319431) (lf 16241279077) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 14564368595) (lf 3490079)) (node (lf 96217938911371) (lf 11289920815357025861650) (lf 53332555702301) (lf 3440993)) (node (lf 118209782145171) (lf 103916399648939) (lf 130857723248842) (lf 102264782405656)) (node (lf 10551681742394114621454) (lf 118210990497927) (lf 2039929) (lf 138550143057966))) (node (node (lf 7305658333200028598407) (lf 10994520700901422022666) (lf 122610110881943) (lf 3506479)) (node (lf 792721505079378056) (lf 1548473) (lf 1859683) (lf 3342697)) (node (lf 119307817394313) (lf 68723839311917) (lf 16175194287) (lf 105563585773596)) (node (lf 35736342749213) (lf 15638012041) (lf 942139) (lf 117660227125306))) (node (node (lf 13624254603) (lf 1360113478899417126) (lf 66526963769417) (lf 3375425)) (node (lf 14161240211) (lf 101167352135846) (lf 131407143526567) (lf 3506553)) (node (lf 102815008792731) (lf 1441187618913452080) (lf 7852679251) (lf 10603749406)) (node (lf 53330676293657) (lf 1062970472097464460) (lf 139104060407996) (lf 136352327729216))) (node (node (lf 17043571204103) (lf 62126769446959) (lf 14832787659) (lf 3440975)) (node (lf 30238650327047) (lf 16711622839) (lf 136904835915977) (lf 102264245534736)) (node (lf 33537051025429) (lf 1630403) (lf 68727597867123) (lf 786467)) (node (lf 319523) (lf 14430150867) (lf 3383707) (lf 16913031292))))) (node (node (node (node (node (lf 286739) (lf 133055269191766) (lf 286739) (lf 286739)) (lf 1368103) (lf 14430134419) (lf 3490073)) (node (lf 2080497675) (lf 132504104607919) (lf 14966939803) (lf 3293523)) (node (lf 87421443301523) (lf 16711688377) (lf 136355549880520) (lf 9664462864)) (node (lf 86322065875085) (lf 1646787) (lf 139104933028083) (lf 100067235512366))) (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 16443449557) (lf 3309861)) (node (lf 1140973581) (lf 16308986035) (lf 16980353229) (lf 3162467)) (node (lf 6715326495144419672198) (lf 103366643826858) (lf 1941613) (lf 10201333784)) (node (lf 122606352326811) (lf 1035937878814244998) (lf 1693419988130136120) (lf 117659958689846))) (node (node (lf 110511187435657) (lf 102266259726474) (lf 999917328870719638) (lf 3326259)) (node (lf 1812127763) (lf 1098981675520901268) (lf 860261) (lf 3457393)) (node (lf 7969822190145161576584) (lf 139101174472891) (lf 7584194609) (lf 10469810204)) (node (lf 35736342749201) (lf 1663115) (lf 8389501021) (lf 133053390143546))) (node (node (lf 13624369291) (lf 96218744414351) (lf 136903762043081) (lf 3522881)) (node (lf 10537345173) (lf 35737953558569) (lf 1071984270166769830) (lf 3309947)) (node (lf 10537361547) (lf 106115288670369) (lf 7718199347) (lf 126454441230366)) (node (lf 88521357598865) (lf 925773) (lf 3187075) (lf 1597536)))) (node (node (node (node (lf 1597575) (lf 15435874400) (lf 1597575) (lf 1597575)) (lf 56628540203047) (lf 1744981) (lf 3326235)) (node (lf 3154239495) (lf 131954281685166) (lf 122060556288154) (lf 3473751)) (node (lf 100615985504407) (lf 4094124083) (lf 15906660555) (lf 133050571571216)) (node (lf 8117414157133615939732) (lf 1745097) (lf 16980549875) (lf 13087653934))) (node (node (node (lf 13355786375) (lf 138554572243056) (lf 13355786375) (lf 13355786375)) (lf 3288670217) (lf 48934106587159) (lf 3162411)) (node (lf 97316511015049) (lf 133602945163411) (lf 139103053652125) (lf 3359079)) (node (lf 7896026205551489900678) (lf 102816283967642) (lf 16980517101) (lf 136349643374616)) (node (lf 999887088878043286) (lf 860233) (lf 136905574121688) (lf 131953610063926))) (node (node (lf 1812062219) (lf 3288702989) (lf 53332287348809) (lf 3506487)) (node (lf 5570256915) (lf 1396146674501828630) (lf 57731273252903) (lf 3309941)) (node (lf 17044376608779) (lf 12953559197) (lf 132507057856689) (lf 136349911810076)) (node (lf 35736342732825) (lf 630797) (lf 14020088509751603462204) (lf 13087801408))) (node (node (lf 86321394720907) (lf 1071952929991475342) (lf 136903761928345) (lf 3227973)) (node (lf 17044108140563) (lf 66524279136297) (lf 66527500754985) (lf 3383707)) (node (lf 102815008776331) (lf 106115489988768) (lf 133605898215603) (lf 138549069316126)) (node (lf 106113677893785) (lf 794641) (lf 3293443) (lf 16107044931)))) (node (node (node (node (lf 106662426919046) (lf 16912449632) (lf 106662426919046) (lf 106662426919046)) (lf 100617059360903) (lf 7852499029) (lf 3408159)) (node (lf 87420906365063) (lf 32439284424723) (lf 68725987057749) (lf 3293533)) (node (lf 118209782161559) (lf 3959840795) (lf 16040878251) (lf 86871619387416)) (node (lf 1302559) (lf 6912925767) (lf 16712114389) (lf 131953073193006))) (node (node (lf 11208417415) (lf 32438747504683) (lf 1540278906820018198) (lf 3408175)) (node (lf 720655664502898824) (lf 1548467) (lf 14967038111) (lf 3539303)) (node (lf 84628054252200188107210760) (lf 33539064438813) (lf 138554573168844) (lf 95667980976156)) (node (lf 1318945) (lf 15638012103) (lf 1121530463204868280) (lf 105565599039546))) (node (node (lf 9597722763) (lf 1433647) (lf 66526963769429) (lf 3522875)) (node (lf 12013723795) (lf 101717107859607) (lf 1612345298024710182) (lf 3424633)) (node (lf 10404224881745549475850) (lf 1581121) (lf 132507124990128) (lf 100066161770526)) (node (lf 53330676293661) (lf 15906611405) (lf 139104597410012) (lf 126456722931776))) (node (node (lf 1171471) (lf 35737416622121) (lf 14967087315) (lf 3244363)) (node (lf 30238650327059) (lf 11511308765289750265880) (lf 108807751488355205353373736) (lf 9663963152)) (node (lf 12550627467) (lf 614467) (lf 1099011914909499570) (lf 12885426211)) (node (lf 864779649745649816) (lf 1728595) (lf 3482023) (lf 16643981379)))) (node (node (node (node (lf 4764803079) (lf 16643981413) (lf 4764803079) (lf 4764803079)) (lf 100067236438150) (lf 14832804051) (lf 3522847)) (node (lf 96217938911367) (lf 12550856883) (lf 68725987057693) (lf 3473761)) (node (lf 100615985488007) (lf 103916399648923) (lf 130857723248810) (lf 105563317338136)) (node (lf 1288047087694594070) (lf 127007083520135) (lf 66528306077753) (lf 102266795671606))) (node (node (lf 9740205152083120300038) (lf 102816082649227) (lf 122609976533143) (lf 3522863)) (node (lf 792721505079361672) (lf 1515669) (lf 13060808269526108487714) (lf 3309933)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 1958119) (lf 10469531676)) (node (lf 53328528793629) (lf 1044953874296258696) (lf 207816020082746) (lf 12483035194))) (node (node (lf 10403045515) (lf 1360113478899417102) (lf 53332287234073) (lf 3408193)) (node (lf 14161436819) (lf 101167352135830) (lf 127008828350631) (lf 3539321)) (node (lf 10671595675) (lf 1441187618913452064) (lf 7852679219) (lf 13087522846)) (node (lf 53330676293649) (lf 614471) (lf 1139544861982818492) (lf 138551351017536))) (node (node (lf 25840603766799) (lf 62125695688721) (lf 14832787611) (lf 3457359)) (node (lf 47830836371463) (lf 106115288719513) (lf 136905372803273) (lf 105562780467216)) (node (lf 51131384569883) (lf 1663171) (lf 66528306159701) (lf 16107044899)) (node (lf 352291) (lf 133605092925651) (lf 3326217) (lf 14362083414))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136353804124246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724216359) (lf 133605092909203) (lf 3522841)) (node (lf 3154239499) (lf 132503030849681) (lf 14161633435) (lf 3342675)) (node (lf 100615582834835) (lf 16711622809) (lf 16040960227) (lf 9664503824)) (node (lf 121508719763613) (lf 1679555) (lf 136905641320661) (lf 102266258800686))) (node (node (node (lf 9597689991) (lf 138553901154406) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 16443482325) (lf 3326245)) (node (lf 79724190736521) (lf 16308920467) (lf 14832738461) (lf 3260771)) (node (lf 7895918115861830975622) (lf 103366643826842) (lf 68727060930637) (lf 126454038577176)) (node (lf 122606352326807) (lf 1035945575395639430) (lf 1693419987324829752) (lf 12214599734))) (node (node (lf 109960827576454) (lf 3288703019) (lf 1777753) (lf 3359031)) (node (lf 3422740499) (lf 1499191) (lf 893029) (lf 3482023)) (node (lf 7969822190145161560200) (lf 12685107357) (lf 7584161841) (lf 126454307012636)) (node (lf 53328528793617) (lf 630859) (lf 8389500989) (lf 136351925076026))) (node (node (lf 13624500363) (lf 1071953480082866342) (lf 119311441666201) (lf 3547567)) (node (lf 117108525703317) (lf 35737953558553) (lf 1071983720075411622) (lf 3342715)) (node (lf 12550643867) (lf 869298094524989600) (lf 63228563054643) (lf 131951999451166)) (node (lf 106113677910169) (lf 794697) (lf 3227907) (lf 1597541)))) (node (node (node (node (lf 1204363) (lf 16107044960) (lf 1204363) (lf 1204363)) (lf 56628540137479) (lf 5973385299) (lf 3391773)) (node (lf 3154370575) (lf 131953275027600) (lf 120960373571738) (lf 3490135)) (node (lf 118208171548823) (lf 4094124075) (lf 15906660523) (lf 136349106503696)) (node (lf 8117414157133615939724) (lf 1745101) (lf 16443662549) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 136355683172466) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 1540279456911474758) (lf 3309867)) (node (lf 97317584773263) (lf 133603213598867) (lf 1135028616360984732) (lf 3424615)) (node (lf 7896026205551422750854) (lf 1548349) (lf 16175177933) (lf 138548666662936)) (node (lf 999887088878043278) (lf 598025) (lf 136905574121656) (lf 133053121708086))) (node (node (lf 2885804043) (lf 7315267629) (lf 66526963769431) (lf 3522871)) (node (lf 5570453523) (lf 1396146674501730326) (lf 1612345848116297798) (lf 3342709)) (node (lf 32437673631771) (lf 16980123837) (lf 132507124990184) (lf 138548935098396)) (node (lf 53328528777241) (lf 14832738507) (lf 139104664527069) (lf 117660629778496))) (node (node (lf 112710479126669) (lf 1450033) (lf 1117012018962530504) (lf 3260741)) (node (lf 30238650343447) (lf 66524279136281) (lf 66528037642281) (lf 83572547584016)) (node (lf 10671579275) (lf 106115221553312) (lf 134156727894226) (lf 11677319203)) (node (lf 106113677893777) (lf 925713) (lf 3326211) (lf 16107724912)))) (node (node (node (node (lf 1105927) (lf 15435874405) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 6241820693) (lf 3440927)) (node (lf 96216999387271) (lf 63225878470707) (lf 53332555767837) (lf 3318163)) (node (lf 100615985488019) (lf 3959775259) (lf 16040681643) (lf 95667712540696)) (node (lf 18144022454287) (lf 6912794631) (lf 16980549845) (lf 133052584837166))) (node (node (lf 13355901063) (lf 25841543503883) (lf 122610110882003) (lf 3440943)) (node (lf 792713258540826760) (lf 1466517) (lf 6510288929) (lf 3211625)) (node (lf 88520954929301) (lf 68723570860061) (lf 1974511) (lf 100066027552796)) (node (lf 18144022470681) (lf 13490512009) (lf 1024115) (lf 12482797626))) (node (node (lf 10403029131) (lf 26941189316623) (lf 53332287332377) (lf 3277117)) (node (lf 14161207443) (lf 100617327796375) (lf 128108608643271) (lf 3449251)) (node (lf 87421711769747) (lf 35738222010417) (lf 132507124957360) (lf 102265185058846)) (node (lf 35736342700049) (lf 14832738445) (lf 139104597409980) (lf 131954281152576))) (node (node (lf 17043571204107) (lf 62125695688745) (lf 14967087307) (lf 3342667)) (node (lf 47830836371475) (lf 12953526455) (lf 136905372803303) (lf 95667175669776)) (node (lf 6862900449933387776138) (lf 680003) (lf 133605831098546) (lf 1597475)) (node (lf 864779649745649808) (lf 63227757764691) (lf 3514795) (lf 16644595832)))) (node (node (node (node (lf 1543626759) (lf 16912449637) (lf 1543626759) (lf 1543626759)) (lf 126456052433063) (lf 16443416787) (lf 3178789)) (node (lf 711647915559436422) (lf 12282388627) (lf 12839492372788570325020) (lf 3490145)) (node (lf 118208171532423) (lf 103916399583387) (lf 130857723052202) (lf 10201096216)) (node (lf 1288047087694594062) (lf 127008023044231) (lf 66527500640313) (lf 105565330604086))) (node (node (lf 84122371432583) (lf 12550791339) (lf 999917878962176198) (lf 3162419)) (node (lf 1204243) (lf 2007225) (lf 16309346531) (lf 3285391)) (node (lf 7969714099905612644488) (lf 11658900734477227884572) (lf 1958063) (lf 13087506460)) (node (lf 18144022437905) (lf 1663051) (lf 2072701) (lf 12483076154))) (node (node (lf 11476787339) (lf 1360113478899384334) (lf 66526963769369) (lf 3440961)) (node (lf 7748434236364146507923) (lf 101167352037526) (lf 1071984270166999238) (lf 3187075)) (node (lf 102814874558611) (lf 1441187618913386528) (lf 64329148424243) (lf 117658348077086)) (node (lf 88521357631641) (lf 581647) (lf 1958111) (lf 14362001475))) (node (node (lf 2080514063) (lf 35737416572945) (lf 14832722075) (lf 3490127)) (node (lf 47832447049751) (lf 136902151184567) (lf 136355549880550) (lf 9664225296)) (node (lf 51131384569877) (lf 1728707) (lf 68727597867093) (lf 16241279011)) (node (lf 417827) (lf 118211795902611) (lf 3162391) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2241ac403087d 0x1bf213ec27d0502 0x9f613e86f704f6 0xa0641583eb1025) (w 0x184a356c6ed0d59 0x20e632d88378dda 0x1b5c31b483b833a 0x204a41fc6af107b)) (q (w 0x1c9a420c80d09d6 0x1bb432d484388be 0x203c22f8728908b 0x17e433248479056) (w 0x185a424c3610ccb 0x2032425c6af0dae 0x198a421c8251086 0x213630d83610bee))) (q (q (w 0x1b52427c149064d 0x214e32f88518dae 0x215e1b088558b46 0x1b0e36a86d70d85) (w 0x18742d285f90db9 0x216e25f84de90b3 0x18ca42ec4670721 0x1b5c34d485f8dda)) (q (w 0x168236ac6d510c3 0x20dc34c486389d6 0x1b4a433c1a110cb 0x1bb434c48698dda) (w 0x21b635686d290d7 0x21be3b383f30de5 0x80c33886970c49 0x17d435848718706)))) (q (q (q (w 0x2116422863290e7 0xb72434c8690c8d 0x17e430e487585c6 0x9b243bc19f0c3b) (w 0x83412d4879847e 0x21f6119832890f7 0x18cc0cf825d0292 0xb7a309c5fb0c26)) (q (w 0x146a43fc111042a 0x52419448818ad2 0x221613d83609107 0x221e31c86c70c31) (w 0x1d5a444c3310e91 0x110a445c753047e 0x714382488d8226 0xabc00a488f8392))) (q (q (w 0x18fe36f863e9123 0xb2a449c1210365 0x13bc2a4489585d2 0x221c0cf44ef84ee) (w 0xc4444cc261112f 0xcbc427489b861e 0x18641ae819f109f 0x18e42fd85f50cb6)) (q (w 0x3bc0d046338c66 0x14b42a7489d8386 0x22862c28572913f 0x682451c52d0a35) (w 0x6c2452c35f1072 0x1f8400a48a7821e 0x1a7e350869e9153 0x1b1c33e48ab8cc6))))) (q (q (q (q (w 0x19fe350867e8cfb 0x522f9c5f30c91 0x194a456c16102ca 0xd2c40a46538dd6) (w 0x1ee445648af8f7a 0x1fec00a48b182ce 0x22d63e680149167 0x5245bc7e50029)) (q (w 0x118c42e48b98f72 0x217610b826688c7 0x97c31cc5f50c71 0x4c0bb46618cc2) (w 0x5bc00a48bb8022 0xdfc24448bd82d6 0x1bb432348bf86fa 0x230e42985a49183))) (q (q (w 0xb3c462c8c10cb5 0x23262fb864c918f 0x1a2a465c61b059e 0x233e30b88cd8dae) (w 0x1bb434448d18866 0x185a46ac6d311a7 0x232416848d78be6 0x1e8c00a48d98c36)) (q (w 0x18f62fc863c91b7 0x201a46ec8cd0cf5 0x237e3e787a505d2 0xe42470c21705c1) (w 0x113c3d848e3894a 0x1a62472c7a70f4a 0x1bac37448e791a6 0x17de2fb861a8dd3)))) (q (q (q (w 0x204a30dc4690b61 0x23a63d387d105d2 0x80c32886e10c41 0x66e468819a8ca3) (w 0x188c14d85eb0c81 0x23ae33483828bd7 0x17c610185f10c4d 0x5a4313c1050359)) (q (w 0x23be2c285b091db 0x16c2478c1750651 0xd1419348f38b12 0xc9c031832491eb) (w 0x6bc02f832c91ef 0x22ac1af48f982da 0x23f60b881b291f7 0x23fe1bd837f0889))) (q (q (w 0xda2480c23f0a3d 0x12fc28e4903850a 0x241e330835e920b 0x19e2484c16b0359) (w 0x13dc41646798dda 0x16142d6490b904e 0x243e33e8618921b 0x244640184f71001)) (q (w 0x1922489c8730d19 0x23440d04649907a 0x19ee36b867a907b 0x245610b854109c9) (w 0x1d5a48bc21704d9 0x16dc2dc87690556 0xcc43a749198eda 0xcc43e2491b8666)))))) (q (q (q (q (q (w 0xe04273491d8e96 0x13ac269491f86f6 0x248e42681a09243 0x5217ac65105e9) (w 0x23fc00a46518f1a 0x249e253818a924b 0x682494c23d04d1 0x1d1a495c25f110e)) (q (w 0x24b63e08765029e 0x24be1a0829d0649 0x24c608382a905b9 0x1e62362c5f50d89) (w 0x155a499c78f089e 0x24de2d3893589d2 0x6b249cc27906c1 0x24f6087893b83be))) (q (q (w 0xc9a49fc3f31005 0xd724a0c2b30576 0x192413049438cb6 0x251e36f85e2928b) (w 0x252610180070c3e 0x16924a5c4e90b45 0x117c2d2457d8afa 0x253e2bd876a929b)) (q (w 0x1db24a8c26f0aa9 0x21141af494f929e 0x178c003495384ba 0x191c16645e38bca) (w 0x5ac45b45e58bf6 0xb3c43485a68bf7 0xb9c174872c90d3 0x1e14174878892ab)))) (q (q (q (w 0x25660b8848a92af 0x195243ec32f10f9 0xbbc2d245f98bf2 0x2536177894c8cab) (w 0x192a4adc20d09a9 0x18429145f58bea 0xba41b0495d80be 0x258636a85a692bf)) (q (w 0x17524b1c52d0a39 0xcbc2ec49658af2 0x14b42ea49678af2 0x25ae174875892d3) (w 0x238a49fc93f0e05 0x25b624488e38942 0x25be0b984050921 0xd74462c8c50599))) (q (q (w 0x25ce15c85d892e3 0x25d624985790bb1 0x25de2ed82c30ba9 0x1c8a2fac5f50d61) (w 0xb1c46f82ef03ce 0x25ee27c854e92f3 0x25f61be837f0921 0x19a4341c6df0d05)) (q (w 0x260627484ce92ff 0x17624c1c0f30e49 0x9e43854985868a 0x95413d89878f2a) (w 0x261e13e89869313 0x12424c5c2ef0fb5 0x1b5c357498d8806 0xcde19b873a931f))))) (q (q (q (q (w 0x264601a80390889 0x1bf24c9c4230721 0x265e3eb899587de 0x96a281c5030a9d) (w 0x114c2d249998c92 0x267646086c09337 0x17d626985f5059d 0xb824cfc63904b9)) (q (w 0x6b406c89a18442 0x1c8400a49a3822e 0x269e2f982cc934b 0x26a61b782bb06d9) (w 0xe0c00389470cd1 0x251e15a836a8cd3 0xa544a449ab8566 0x26be04881ae935b))) (q (q (w 0xb824d8c4bb0ae1 0x13a42d749b38556 0x26de155832c936b 0xe8a4dcc4250ba9) (w 0x23ec25c49bb8766 0x26f6201844091f7 0x26fe25283c30919 0x15ba446c4631119)) (q (w 0x114425c49c1884e 0x11141d984409387 0x1e1403e86f8938b 0x17ae2f58202938f) (w 0x100c41449c98aba 0xf5c05b49cb8b76 0x241629e8904939b 0x273e0ce88cf0861)))) (q (q (q (w 0x122a4e8c8650971 0x6724e9c491079e 0xaac2bb49d581e2 0x276614f82dc93af) (w 0x6824edc4bf0add 0xd724eec2cd11ae 0x230c1ae49df867a 0x27860b883269187)) (q (w 0x12444f1c5190659 0x13dc2ab49e582e2 0xdaa4f4c5df13cf 0x9bc49a49eb83da) (w 0x27b617983610b4e 0x27be15c82c30649 0x23424f8c14f0339 0x27ce4ea80f108a2))) (q (q (w 0x6c24fac5310a35 0xaac2b849f783ca 0x27ee0ae81ae93f3 0x148a4fec3eb0f21) (w 0x163c2b749ff878a 0x14d2501c4bf1403 0xdac1b78289069e 0x2440f281a8940b)) (q (w 0x2326464868e940f 0xcbc1944a09859a 0x283614982cc9417 0x674507c8d70599) (w 0x284e15985b09423 0x13a42d782e30599 0x1a8432686b3099e 0x1e1450ac4330d1e))))))) (q (q (q (q (q (q (w 0x3cc38b4a178526 0x1e3c1ca8a1708d6 0x12ec509844708c2 0x1e142c3856f0ae6) (w 0x218425c4a178f26 0x10cc0de88618d16 0xe5449980ff0e6a 0x1e443a984930946)) (q (w 0x12c4259848f0f1e 0x1e145018793142e 0x10c446781a09433 0x287650985729437) (w 0x1e5250fc58708c2 0x3cc50a4a2187d6 0x284c223846b0e2e 0x1e4c2c385730526))) (q (q (w 0x23440ce4a158f0a 0x1d4c512c0ff1447 0x1cd2513c14902de 0x70c0e7875302b2) (w 0x6f445687349453 0x5bc3a94a2b8f1a 0x1e3c4998a271456 0x1e3c1ca8a150f22)) (q (w 0x148c25d87850962 0x1e4c2ef8a1900c6 0x1b40344a159406 0x289e12189b69433) (w 0x1e6a516c45f0971 0x123c2508a2f8b72 0x6f439a4a318f0e 0x28545138a309467)))) (q (q (q (w 0x28de1a8836a946b 0x28a445e89f30ea5 0x284c23587910e2e 0x5243c685870ae6) (w 0x22f65018793072a 0x135426782290421 0x10bc34786a10d66 0x1964315868707f2)) (q (w 0x1c2f685ef0d2e 0x1dbc3c580fd01ee 0x52402487531446 0x24cc0b7878f072a) (w 0xb1c20685590f22 0x177c03185230976 0x2812206ca030f26 0x75437b878905fa))) (q (q (w 0x1d4c0ac873503a6 0x6d45148a2b0e2e 0x28d445e840d0f22 0x28541c784b10f1e) (w 0x143c196440d878a 0x1e3451888910aee 0x22f62dc87868edf 0x15cc2c5879b02e6)) (q (w 0x103400a876f01b2 0x224445e476f8f1a 0x15bc2c5879b0aee 0x10343b7878d0a1a) (w 0x1e2417f8a04881b 0x6d40ec81db0dee 0x1d4c0a489f28edf 0x1e443b784b3091e))))) (q (q (q (q (w 0x1c5c50b878f072a 0x15cc509846b0846 0x1e4c1c78587143e 0x28161a189ea8edf) (w 0x2856155858f0ae5 0xf8c339c6730705 0x287e2c58a2e942f 0x287c514c2a10ae5)) (q (w 0x28563c28a150f0e 0x5240b38a330339 0x128c51984b8943f 0xd444f54a2b8926) (w 0x1c5c3c4879b0606 0x5dc0e181c90b72 0x52450f819d0f0e 0x1a6430b8a2b091e))) (q (q (w 0x1a2434586ed0dae 0x12cc3a980ff0866 0x2c0048933142a 0x12c43c8878f072a) (w 0x10363c9840d0ede 0x1036206850d1401 0x1032344c03909c1 0x12ec291440d9406)) (q (w 0x191e43586468d17 0x1782376c2cd0972 0x1a3a283c56f0a0e 0xc0c1b7468f8d42) (w 0x21ae28485e08edf 0x27ae351866513bd 0x1102327c6670c9d 0x141a501c43f006e)))) (q (q (q (w 0x21ac2068489084e 0x1b1c346440d881a 0xcbc44144278866 0x1b1e32782d08a0f) (w 0x21ae50183a5087d 0x882441c4470971 0x285616d82dd006a 0x1e52213c4270d61)) (q (w 0xe4429786b193fa 0x672206c78d081a 0x14bc5104a2b81fe 0x1e3420684010722) (w 0x10041c8440d8f22 0x28c627584ce945f 0x1bdc38b82890edd 0x7240e381c30f12))) (q (q (w 0x23342184a33836a 0x14f42f04a358d36 0x162415085709473 0x19b633683829477) (w 0x137c27080390745 0x28fe28284de947b 0x28a2520c5850ba9 0x19c41c14a298b12)) (q (w 0x290e1e184888ce3 0x15bc522c2b90aed 0x29260de84b8948f 0x133c26a822909e9) (w 0x292e29b85e08453 0x15cc526c2b50bad 0xa9445e4a4f8b0a 0x293c3cd85890ae6)))))) (q (q (q (q (q (w 0xfe44bf8382917b 0x14dc45e850292ff 0x2882358c40d0d62 0xa2437b48bd8a6e) (w 0x293e0e481c70f12 0x294626784e90a9d 0x1222529c8bd0bc1 0x5d42484a558846)) (q (w 0x296607f82cc94af 0x175252dc5370a05 0x27ac25c44a18942 0x1e4c518879493d7) (w 0x169c429835c94bb 0x25fe1f1897e94bf 0xc9a33dc67b0d5d 0x29860ad86af8686))) (q (q (w 0x298e13784e90aa1 0x291a532c3c30721 0x1ac63588a67897e 0x6c2534c4f70a9d) (w 0x177c535c1ad00ba 0x29be17988c294db 0xd82538c07f033d 0xd416d4a7385ce)) (q (w 0xbfc2d84a7585ba 0x13061c084c094ef 0xe821d3c37b074d 0xdec1d143a186f6) (w 0x102e1bf840a8747 0x26321d2c37b0749 0xd544c3498d8962 0x26ee1bd89ba930f)))) (q (q (q (w 0x160a278c4c509e1 0xdd41e045838992 0x8ee0fe823a8783 0x13d2279c4c509e5) (w 0x13242c044f5898a 0xa6e0ff829a8b03 0x14aa108c1fb0421 0xddc1fc452b898e)) (q (w 0x84e0fd821287f3 0x201a25ec2010979 0x13244e4497992f2 0x17b62f680069393) (w 0x1a2f7c5ef000d 0x17a400345e78bce 0x17a630f8202800f 0x80a30fc6210405))) (q (q (w 0x189410146218c46 0x94e31882528407 0xe0a311c66b0705 0x1b8c2de43838cde) (w 0x18c637285bc8c4b 0x183a2dec6e70b79 0x1b5c301460f8dd6 0x181635086048c07)) (q (w 0x1842303c6670c0d 0x1b7c35246118cce 0x17fe36f85fe8ccf 0x18a2304c6df0c11) (w 0x1b7c31646298dbe 0x187e370861e8c5b 0x179a311c6e10c45 0x1b4433645e78da2))))) (q (q (q (q (w 0x19b635f86a68cd7 0x1882003c6bf000d 0x1afc1c146218d7e 0x180634b86008707) (w 0x1a52337c6970d09 0x1a5c2f646858d2e 0x19c634b86708bdb 0x18322fec6590bf9)) (q (w 0x1964322460d8cb2 0x17be32c85ee8c8b 0x12f626183790979 0x52261c3810029) (w 0xdc400a46598eee 0x1a5e3f380148d2b 0x52350c75d0029 0x1fcc00a46a58fd6))) (q (q (w 0x1afe3f780148d4f 0x52368c73f0029 0x1c0400a46d78fee 0x1b860ff89c88dbf) (w 0x133a371c1c313e5 0x28bc35846e59226 0xf0c28d46e78f1a 0x1cfe198835c8dd7)) (q (w 0x4aa3bbc3d50aa9 0x35c4d047e7805e 0x17b432149138016 0x169446a84309393) (w 0x185c42885a693e7 0x29ee46e83e094f3 0x15da4e0c41d1381 0x67a20fc571083e)))) (q (q (q (w 0x178253ec3e1121e 0x3dc2f74a7f8a72 0x130a540c1a101fa 0x1aaa541c11d022e) (w 0x214c2d34a858bde 0x9bc274885386c2 0x26c2543c5550a9e 0x45c16e49b18526)) (q (w 0xd142ed4a89855a 0x2a361fa84309517 0x176c2bc832f1185 0x2a4607889ce951f) (w 0xd724f9c0f313e5 0xc400a4a939072 0x27ce17789f2952b 0x169254bc6710d71))) (q (q (w 0x1b4c54cc35d12ce 0x2a6e34888d30cca 0x14ae29586710d79 0x1af630f86b709e1) (w 0x66a54ec0950361 0x19420cdc39500fe 0x122424580d300ca 0x169254fc4411406)) (q (w 0x27b2550c2cd0abe 0x185c41b88510cb6 0x14a429388709547 0x14a617189de8a4f) (w 0x1232552c1490339 0x1752553c3bf0292 0x5245154aa98b22 0x244e06e89129557)))))))) (q (q (q (q (q (q (q (w 0x1112556c293064d 0x75447d4aaf8066 0x13c611884f09563 0x2ace25584ad0721) (w 0xd724dcc4231371 0x13e426f4ab583b6 0x2ae615c8326956f 0xdb2519ca330ea5)) (q (w 0xed42a74abb8512 0x2afe0878442957b 0x216a337c66f0d51 0xa242ab485b8a7a) (w 0x2b0e25f851a9583 0x160c2d04ac58a7a 0x2b262c68570958f 0xfe2565c21109a9))) (q (q (w 0x2b3621784330192 0x2b3e20684f910b5 0x1942568c52d12ed 0x13c42d24ad3873a) (w 0x12cc51944f18b42 0x2b561a7836a9467 0x19ae3358693093d 0xdba349c52f0dd5)) (q (w 0xf4c05a46eb8512 0x227e29b889e95af 0x2a7e2588403153d 0x1aea56cc4f9113d) (w 0xf0c3734adb8be2 0x216c56784f91586 0x17c05a86f695bb 0x19441f681b500b2)))) (q (q (q (w 0x1a6c1db839d0972 0x2b0c29188cd081a 0xfd4204847b085e 0x12ba1dbc393097e) (w 0x12e256fc98d02ca 0x1782455c35d1156 0xe3456f4ae18962 0x100c35883c50716)) (q (w 0x2b8e0b2898c95bf 0x1232572c1710359 0x2ba60ba8ae7878a 0x227c27c88e312ed) (w 0x1e6c296878d15d7 0x123a576c7970b6e 0x2882577c175078a 0x11dc4bb4aed95da))) (q (q (w 0xfac3ca852d0a36 0x294c57684c10bbe 0x2bb63cb85b70f36 0x2b4a578c55b0861) (w 0x2b0c291840d0486 0x1b9a579c53d097e 0x2bcc1e183c515a6 0x299c2dc84090f0e)) (q (w 0x14f456e8ad10f36 0x10341c5853495a7 0x2882579c53d1586 0x2bca569caed15a6) (w 0x11ec1db8ac3159e 0x14f4499878f14ce 0xed4270447b8926 0x11dc2f04acf89ce))))) (q (q (q (q (w 0x14f42b785cf1586 0x2b7451045cf897e 0x124c23d85cf076e 0x24cc3c7853d15a6) (w 0xd1419443b795da 0xf7e1ef843288f7 0x2b4e46985cf8342 0x17462b985d1064d)) (q (w 0x25a251aca350971 0x2b761f587950b1a 0x2bce3c385b90f36 0x15cc57ac2bf1429) (w 0x2bb41db8af30556 0x12ec2868a5095ef 0x14b42ed4af9948e 0x1e5257ec34515f7))) (q (q (w 0x287c24783eb15f2 0x1a44346861d10e6 0x2bdc3c280ff0866 0x294c2ef84b30ea6) (w 0xe54576893315e6 0x287e3c783b70f26 0xb0c579c167064d 0xe2c1c68573095e)) (q (w 0x16e43c386b10556 0xcc45584af78f36 0x2be61a785d69563 0x9bc55887890b1a) (w 0x2bfe29b852d0aaa 0x155a4c0c981113d 0x133c25c84e9149e 0x291c439869b0976)))) (q (q (q (w 0x3fc219868d119a 0x24cc3c78af70f0a 0x3fc2194a4f8926 0x1a6415588d30f0a) (w 0x6f43c384b90ba2 0x293c254873515fe 0x177c25984790ea6 0x124c1f5879514a6)) (q (w 0xe545768933143e 0x17463c783b70f26 0x146450fc2c30ae1 0xaac2468327065a) (w 0x1d4c24e8a48949f 0x29260b381710e6a 0xd6c0da826f0175 0x255c2d285c306ba))) (q (q (w 0x1b4c34886650f12 0x7bc0394af791a6 0x2bdc14480bb016e 0x1d41f686f70082) (w 0xfac1f086e70f2a 0x123452783bf0786 0x10243cc8ae90ca2 0x2924346867d15da)) (q (w 0x1a6c3cd85b90f0e 0x17441fa842f119a 0x1e3c1db8793072a 0x294452e4a4f9266) (w 0xcb42b884bb0a1e 0x1e4c3cc82ab15ea 0x13a45604a518bbe 0x16942d086f712ae)))))) (q (q (q (q (q (w 0x1a6c25c85c107da 0x28cc46986d3119a 0x294451085df0f32 0x16e43c38a49149e) (w 0x1a344398aed0f36 0xfd421788cd0d36 0x1e4c1ca89330ba2 0x25a21dbc78f076e)) (q (w 0x1e6629b852d1102 0xede5768add076d 0x17441db847514a5 0x1e6c5688a20876f) (w 0xca22e8c7970b6e 0x255e1968881856a 0x1ac41dc889f1441 0x2922519c5b90f36))) (q (q (w 0x6743cd88370d32 0x11143ca80eb113e 0x1ac41d983b907d6 0x6f40a48a9f088e) (w 0x5c43a981670e6a 0x1e1c25884030916 0x17442018a9f1466 0x2af421f45d1876e)) (q (w 0x2bfc29684471467 0x1e5c2dc879b0a6e 0x12a439a8a210b76 0x1e5c3cd840311c6) (w 0x12c43c685bb0b72 0xee444f4a498926 0xe6c448832c949f 0x10fc1dc854e94a3)))) (q (q (q (w 0x263428c850d14a2 0xe3452384af02ce 0x1ac429b8adf0716 0x294620184b10f1a) (w 0x14dc2968a4f1465 0x1e3452888e31467 0x2bb451084030962 0xedc2e88a490f0e)) (q (w 0x16341528570876f 0x29260b183288ba3 0x38406f4a518486 0x29761ca842e94a7) (w 0xdaa54fc5350a35 0x14c44bb4add8682 0x2bb615582da95bf 0x1e424b3c96706b9))) (q (q (w 0x128c1c843b7876e 0xf5429a4af5894e 0x12cc5254af78a36 0x29a2580c75315ff) (w 0x227a534c53d0a5a 0x238c1f5879509fa 0x2c1617f83689607 0x872583c2890aa9)) (q (w 0x2c2627084df0072 0xca2585c4470b61 0xb8c2d74b0d8ba6 0x11841c84b0f86c2) (w 0xecc51e446188ca 0x11ac1c84b1189be 0xc241b74b1388da 0x2c5e18485b2962b))))) (q (q (q (q (w 0x122a58cc33306b9 0xd442ed4b1b82c2 0x164c17d85ae963b 0x19c435c8228963f) (w 0x27d61e189f49643 0x2c8e2c983490bb1 0x14c42ed831f0a41 0xeda592c3c3137e)) (q (w 0x1e6c2dd87871646 0x1e3458187970b6e 0x1e5c2db879b0f22 0x177c5924787876e) (w 0x14f42604b0393ea 0x2c9e58185e1164b 0x16c2594c2a905c1 0xa741934b2b85f6))) (q (q (w 0x227a597c347165b 0x14e42ab4b3189d2 0x2c4421c86b09667 0x216c25f853d0766) (w 0xed421f44398f1a 0x1624595478d8d62 0x100c258878c9657 0x2cd620485768f1b)) (q (w 0x67259bc8e31481 0xf442444b3981de 0x12945204b3b87aa 0x12c459d8460967b) (w 0xaac1934b3b8806 0x100c23286b0967f 0x146a5a0c787076e 0x21cc26784bb117a)))) (q (q (q (w 0x1e4c1ca842f0d1a 0x1b9c1fa83c3158a 0xee445ec6b1081a 0x1e1c223879109d2) (w 0x2c025a1cb410f1e 0x1ac4236871701e2 0x111c217843307ea 0x162415285729603)) (q (w 0x16240ed8b0e968b 0x2b0423687890e2e 0x155c37b840d04de 0x1a4433283ed0a9e) (w 0x27f43ca85371602 0xedc21c8793072a 0x2d043c787870f22 0x2cec59e440d9686))) (q (q (w 0x5c4194443988c2 0x1e4e18385b08def 0x1a4c22885690e2e 0x14dc37388bd0d62) (w 0x1e343c784e909fa 0x12cc0d746b19442 0x1c5e2c485ac8dcf 0x1e1c3c8840d0d62)) (q (w 0xaec2eb43b7876e 0xe442998a40881b 0x2852358c40111c6 0x13f438b47878556) (w 0x12f433385e88f1b 0x22f627b82208f2b 0x2c22430c861085d 0xe424fec5b30602))))))) (q (q (q (q (q (q (w 0x2a02510c8e31552 0x1232540c19f029a 0x26e42374aa995ea 0x682580c52d149e) (w 0x38c06f4b0f81d6 0x934025894881c7 0x1b5636a84b88097 0xb3259dc3450649)) (q (w 0x3fc0d0455f8abe 0x2d060f7836a967b 0x16025a1c2ff06d5 0x264a5a3c6710d9a) (w 0xc0c1b54b49879e 0x289a5a6c3451697 0x46c2204b4f82ea 0x161c2b74b51880e))) (q (q (w 0x10240b9849096a7 0x2d5e200856e96ab 0x14b452789b90721 0x293e0f1836c9373) (w 0x15525acc2af0659 0x13dc4fe4b5b8a5a 0x19c436649fd8bbe 0x2b6056804696bb)) (q (w 0x28fa58dc4091635 0x25da5afc4df0772 0x151c1b04b618a66 0x2d8e428865b0b4e) (w 0x230a55fc463157d 0x45c0d64b658af6 0x2da61a6818896cf 0x17625b5c5930b61)))) (q (q (q (w 0x16342eb4b6d8b1a 0x2dc608681b096df 0x13425b9c4bf0ae1 0xf4c0384b758976) (w 0xd406b801487a7 0x2de608f81b296ef 0xca25bdc2410a3d 0xfac3d34b7d847a)) (q (w 0x12744f54b7f8f5a 0x2e061f587ac93d7 0x2e0e19e849d11f5 0x1be25c2c2f30f61) (w 0x8fc1964b8787da 0x2e2e03180149713 0xcb25c6c28304d5 0x16e43ce4b8f8486))) (q (q (w 0x117c17988aa9723 0x2e56422825c9727 0x2e5e0a881530bdd 0x2e6613882750bd1) (w 0x80a5cdc51904d9 0x12425cec27104ea 0xad41964b9f82e2 0x2e8e0b383289743)) (q (w 0x2e96212841b0add 0xca25d3c09704d5 0x13042914ba9847e 0x2eb625f8ba49757) (w 0x2ebe0b581050365 0x12225d8c2b50bb1 0x20f25d9c48d01b6 0x124c25c483d81e2))))) (q (q (q (q (w 0x2ede1528324976b 0x2d2a563cb5d158d 0xabc1934b5d869a 0x2eee1a6836a9773) (w 0x214e13d84eb10a5 0x21b62d3886d09a5 0xe425dec5351585 0x2eb45888bbf8772)) (q (w 0x15c25d6c4bf0a7a 0xc925e0c2a50b12 0x12e25e1c32901b2 0x16e42c14bc58d32) (w 0x1b3632186cd0536 0x16dc3de82ab1021 0x11a43924bc78b72 0x1cc25e4c2e711d2))) (q (q (w 0x238c2454bcb83a6 0x2f3e102825e979b 0x139c274820510d1 0xbc00a4bd189be) (w 0x108c2454bd381aa 0xb5c1964bd58722 0x231e463836097af 0x525ecc11f116d)) (q (w 0x4644844bdb81aa 0x11041d983a49213 0x2f7e2028bdd888a 0x291a5f0c3ef0e09) (w 0x9244a44be38806 0x2f564e98bd497cb 0x1eea5f3c21705bd 0x2fa61978333064e)))) (q (q (q (w 0x139a463c2e7118d 0x7441af421d843a 0x2f243d34beb8662 0x17ee0b785fa9793) (w 0x6b25f6c2450a45 0x12a43a04bef8232 0x2fce0b781ae97e3 0x29ca5fac2970595)) (q (w 0x211412d4a7384f6 0x196c46082ca97ef 0x29562898a5497f3 0x14825fdc53717d9) (w 0x2ff61e1848d07aa 0x2ffe018803309cd 0x1114220839917a9 0x45c454439991fe))) (q (q (w 0x10742464c01823a 0x4aa601ca570816 0x6ca602c009001e 0x8e44a44c079802) (w 0x10742054c09846a 0x3036106880c9817 0x16ba607c4fd0a9d 0x29325dfc2b3177e)) (q (w 0xacc2d74a4d8a62 0x29341bf8bbe9823 0x2e942c285710ade 0x29362c285711426) (w 0xf4628e83d10a45 0x1bca609c3eb0fa1 0x140260ac081011e 0xfac3eb4c178772)))))) (q (q (q (q (q (w 0x303660687a69833 0x9ec4914c1b87d6 0x307e07f89ce983b 0x10c2610c3951079) (w 0x304c3eb4c2381fe 0x1d640e386fc984b 0xfac3b04c278fa2 0x15c460b8c109853)) (q (w 0x30ae1f587fc9823 0x2034616c3eb1041 0x244dd821c985f 0x53c3a449bb848a) (w 0x1d0a618c7c30ece 0xfac3de8761029e 0x16e440a4c339862 0x12e261bc7bd186b))) (q (q (w 0x307c3b34c39893a 0x30cc61b83eb1222 0xb409e81b516fe 0x5410c84e7006e) (w 0xadc0c889bb0482 0x16ac23882b5054a 0x148c58883d90716 0x11d42598ac5177a)) (q (w 0x14f421b84810906 0xdfc52684cb1472 0x15c42b780dd07ea 0x248a21bcba5088e) (w 0x10dc60845ab81de 0x14dc3498bbe886f 0x15bc1bf8ba5086e 0x30a43b344378ae2)))) (q (q (q (w 0x2f44478c269377 0x3fc4ee40bd836a 0x15c421b8a12977f 0x284e1f58766886f) (w 0x3046410839507c1 0x147260fc3eb1005 0x1d62619c3d10a6a 0x17b43174c3b811e)) (q (w 0x1c3414187d88c5f 0x30fe0b8832c987b 0x42c620c09d0361 0x189e0b586269887) (w 0x2a52622c3eb0d7d 0x2a56134826700ba 0x2a52623c3ed0df5 0x15c25e1c3291786))) (q (q (w 0x27445a4c49857e 0x313629d82669897 0x313e37e83ed0fa1 0x1692625c09b1895) (w 0x5b445a46d58daa 0xfb437e4c5182d2 0x315606e849098a7 0x139a62bcacf0745)) (q (w 0xe543e74c59897e 0x12fc2704c5b8faa 0x317e15d832498bb 0x1ef2630c1e51539) (w 0x20aa631c6fb07da 0xacc62f4c6587de 0x5b40b488b698bf 0xfcc37d4c678f7a))))) (q (q (q (q (w 0x14b42a84c698f86 0x31b60ab8bee98d7 0x2fba637c40717b9 0x1b7a5f7c4b502d2) (w 0x31c604e80990136 0xb82639c3eb0e15 0x2544924c75842a 0x31de09084b50122)) (q (w 0x6ca63cc53d09c9 0x31ee25a811f0066 0xca263ec3ed0e1d 0x31fe0b681af00be) (w 0x2f4e0d78bd3064d 0x155a640c5850bad 0x31fc5e94c838a6e 0x31fe1f6872497a7))) (q (q (w 0xdaa43cc53f10f1 0x148a642c34118be 0x2f844074c87847e 0x322e1f687029913) (w 0x3224639c3ed18e5 0x323e2b987d8991b 0x4962208a030249 0x32465ff821904d5)) (q (w 0x9aa649cbf906b5 0x177c64ac02f006a 0x325e16f82db17b6 0x16bc60bcc170b61) (w 0x27bc03183269933 0x152264dc2b90586 0x327e13d8c9d89d6 0x2e8a650c045027d)))) (q (q (q (w 0xd141b44ba38696 0xa9420f83909947 0x1da43ab8693194b 0x329e3ae85b70b72) (w 0x329e6538ad10ed9 0x15424bdc53912f5 0x5da2a8c4f70a72 0xd242eb4ca980ca)) (q (w 0xfb43794cab8b26 0x32be2c985ac995b 0xaec658c8e30bb1 0x32ce27e85930eba) (w 0x16c265ac52d0bad 0x32be2c98caf1966 0x13f447185a912d1 0x32be44f8caf0eba))) (q (q (w 0x122a424c26f1091 0xd4c2ec4cb382ce 0xee41d9885a996f 0xe6625883989973) (w 0xe44500c4011401 0x1a841ce83c31977 0x19c25f875d054e 0xe7c20386a0997b)) (q (w 0xe7420486a0997f 0x32f42bb841f14ca 0x32f625f875d00ce 0x330620483c50d41) (w 0x32ec25f839d148e 0x1d7429e8cbd07a2 0x32fc5234cbb897e 0x1a4c2824cbd897e))))))))) (q (q (q (q (q (q (q (q (w 0x1d7451e8a010722 0x32f2500c4bf0a7a 0x148c500898d00c6 0x280625f853d1976) (w 0x163451ec5b90ed9 0x1d5c58482a10ae2 0x32ec29182410486 0x12fc29e8a01076a)) (q (w 0x32f62048a469977 0x1a824f9c45313e5 0x28041ce8cbb197a 0x28062c4839d897e) (w 0x32ee2b882a1086d 0xe761ce8a01097e 0xe42500c4bf1499 0x2ef265ec52f09f2))) (q (q (w 0x163465e85050716 0x15c420f8589177b 0x904562821d0542 0x14f43ae800900ce) (w 0x107e1ce885b097e 0x91406e82190d41 0x16245e0856f0ae2 0x1a8410c8244997f)) (q (w 0x15bc2b880dd054a 0x3742c78bbc81bb 0x139c3ae8511197e 0xe7442d84bf0a7a) (w 0x121c1934bbd883e 0xb0c5de8ac3048a 0x107c06e82b9148e 0x12fc29e839d09ce)))) (q (q (q (w 0x9542dc888a9587 0x3742c6876d1586 0x107c1ce84bf09ce 0x1b3c2c140dd8a7a) (w 0x168c13985f108b2 0x1b4c2a484ef0b4e 0xb2c32588c10d8a 0xd40a1871505de)) (q (w 0x1d8c3a88255043a 0x107e3aa84e7040a 0x107c3a982191981 0xa4c15082b3056e) (w 0xeec2c6856f0ae2 0x1dac3b3850516be 0x15642df8a010a5a 0xe7442d84e709d2))) (q (q (w 0x37428e85250a46 0x14d220fc53d097e 0x37428e841f07a2 0x329a1e8c53d097e) (w 0xf4427c8cbd1382 0x14741ce885b0eba 0x37629e84bf01ba 0xd3c1ceca3d0ead)) (q (w 0xbfc16d43d18682 0x11664998790883f 0x13be22784530e49 0x13bc39684511025) (w 0x1ff422f87228ea7 0x24ce3a988071117 0x245a561c9251151 0xed443549178a82))))) (q (q (q (q (w 0x11444084b5f887e 0xfac3944bbd8e56 0x32f602f8266994f 0x9aa65fc53f0bc1) (w 0xf640384cbd997a 0x6340c985db00ae 0x330606e876880af 0xc9a59cc1b71671)) (q (w 0x8f45ed4cc38546 0x122a662c3270652 0x7743b04cc78926 0x27ba447c88f0de6) (w 0x16541c84cc9847e 0x332e07281468b2b 0x11c2666cb13060e 0x2dda667c38b071e))) (q (q (w 0x16c1e94b7786fe 0xf4e258883480b7 0x2402349c5370d25 0x48460048358a7e) (w 0x224e25a88929203 0x2d72447c88f184d 0x13bc4454b5d83da 0x222e1be8b4889df)) (q (w 0x2eba250c58b0941 0x12cc4fd4b498966 0x242625a890893f7 0x3182366c55d0d99) (w 0x12cc3134baf8216 0x300629b8c6a8c4f 0x2792613c12318e9 0xd545e449e58966)))) (q (q (q (w 0x301e4498c069793 0x2d1a446c00d1119 0xdfc3584b478992 0x2afe25a8abe8d63) (w 0x2e0a05ec1950179 0x131c2934b8383aa 0x318629d85e08a4f 0x4b25eac97d17a9)) (q (w 0x2c0a094c1290016 0x76c5c9412d894a 0x2c9e2528b269607 0x2e4e40a81bd0e9d) (w 0x5da557c02f155d 0x155a0bbc0090016 0x1a241d14c6b850e 0xda2344c85b097e))) (q (q (w 0x31d617b885b869e 0x1bc2668c3ed0e21 0xbdc1b44cd387da 0x335e1ca84d299ab) (w 0x336603a820504d5 0x209a66dc3ed0e11 0x14ec2aa4cdd872a 0x338601782de99bf)) (q (w 0x1cea671c15716cd 0x2b3c2824ce5839e 0xfac4064ce789c2 0x33ae25985e099d3) (w 0x574676c10d0359 0x916033824499df 0x2b12678c51d0a36 0x28da122c905048a)))))) (q (q (q (q (q (w 0x2b6c2794a3783c6 0x2b6e26d857089e7 0x16ba679c1e31775 0x13ac4174cf58586) (w 0x315c2734cf79046 0x33e61ec807298af 0xc9a67dc0131171 0x45416e4cfd81a6)) (q (w 0x340629b855499ff 0x1c32681c2ab1891 0xc92682c82907de 0x98c1b44d078466) (w 0x195a497c341125e 0x315419346578c42 0x14fc5e14c5582e6 0x100c5014d09847e))) (q (q (w 0x5340a585ee9a17 0x343e0b3848c9a1b 0x295a688c68f0869 0x21fc3504d13878a) (w 0xa1c1344d159262 0xcb268cc53b1a2f 0x25c1364d1b853a 0x147c59285209a3b)) (q (w 0x2c9615583248a43 0xaac576803505b9 0x348614e82dc9a3f 0xfb43b04d23806a) (w 0x23fc1d989929a4b 0x19ca4c9c441088a 0xc467043e587ca 0x349e08d82dc99c3)))) (q (q (q (w 0x331a694c21705b5 0x16dc3b44cc787ea 0x34b60b98a949a57 0xe4c1ca83d30ebd) (w 0x34be2d984e909a6 0x16ca698c5b71981 0x3cc43448839106 0xb32434c2ef08a6)) (q (w 0xd241934297852e 0xe8e25883a29a67 0x34d603180671319 0x34de08b811d1349) (w 0x324269cc66106b5 0x21141ad4c918bbe 0xaec16e484584ba 0x20fe41f825e9a77))) (q (q (w 0x34f62eb854d0b5d 0xda214fc29f05b5 0x34f61a785931a7a 0x13d269fc5850b5d) (w 0x14e458444f5952e 0x2c2629b8962952f 0x34f26a0c3450bad 0x3bc3914d3d860a)) (q (w 0x8342fa4d4381fe 0x74c0e786ee8beb 0x1d5c07887ba9a8b 0x3c43d24d478e36) (w 0x1c126a1cd430e32 0x24aa0dfc1bf0386 0x8344124d49841a 0x264c2454d4b8f62))))) (q (q (q (q (w 0x3536258840313a6 0x353e1da83b907a5 0x27041e984d716bd 0x26346a783911116) (w 0x12c424589d312fa 0x22c445d44d78806 0x23c1f049c1801a 0xb3a6a9c3951aa3)) (q (w 0x53c59c4d5581fe 0x35660f4836c9aaf 0x26c26adcbf706b5 0x168c44a84d10af2) (w 0x26c642885f3131e 0x6ec4ef88391455 0x59c0b887430ec2 0xefc3454d5d8292))) (q (q (w 0x357e1ca8d5309aa 0xd7a6b0c02f0359 0x7041ae4d6384f6 0x348c16f4d6585ce) (w 0x35a614a82d09acf 0xf6429a4d6b818a 0x20542c688109adb 0x1ef46b7c5b90b76)) (q (w 0x326c67e80149ae3 0xb6c16e80350586 0x35c46b9c2b9057e 0x23c4954d758fca) (w 0x35e62db88109aef 0x35ee2c98589102a 0x35c26bec64f1aa9 0x18e412e8233064a)))) (q (q (q (w 0x3fc04781a10c32 0x12cc25887610ffa 0x35d43d387910572 0xda4137836b036a) (w 0x1ff26b8c2c3057e 0x163440a84b11aba 0xb0c19387d10f4e 0x23a46b787bd0572)) (q (w 0x30726aecd751ae2 0x1d0c047880f0376 0x11e40b3876115a2 0x1e442db88150966) (w 0xb0c1938d710fa2 0x23a46ae88110572 0x35bc3de8d711aea 0x3fc3fe47919af6))) (q (q (w 0x307625984b10ec2 0x1e466ba87a70f22 0x1b3a6aec89f0b31 0x12a42ec46458c8a) (w 0x35c640487411adf 0x9f64c4827d0fad 0x291a146c28d0171 0x15ca4c4c38106fe)) (q (w 0x23145394d758556 0x26468b48c585ce 0x14dc2968b0694e7 0x345e03e819e960f) (w 0x19c26bdc23f1785 0xbcc55a4d7f892a 0x360611f8ba2956b 0x56c5e9cbd30359))))))) (q (q (q (q (q (q (w 0x126424a86729b07 0x35fe24c8d7e9b0b 0x361e10d811105bd 0x17c26c4c1751151) (w 0x57c4544d8b85da 0x23c612188f09b1b 0x610980010475 0x6ba6c7c1110281)) (q (w 0x9041344d918132 0x24a604989289b27 0x67a6cac49d0e81 0x5644d74d97811e) (w 0xf8c22a88709b33 0x198c34f83e70972 0x56c0f18bd29b37 0x24fc3fe4d9d8686))) (q (q (w 0x368620485729b3f 0x16ba6d1c1530bc5 0x14bc2aa4da589ee 0x36a60a787409b4f) (w 0x36ae29783c30a3d 0x6a26d6c1c90ff9 0x1ff26d7c10502ae 0x16e43dd4db187da)) (q (w 0x36d610282d09b67 0x24fe1428283127d 0x1ff26dbc07504d5 0x2d74391493f927e) (w 0x36e60de81c30e82 0x16c26ddcb5d0e81 0x155a6dec589060a 0x3ec2f14dbf89f2)))) (q (q (q (w 0x36c66d887029b83 0x35ba6e1c3531011 0x20246e18d6f8b1a 0x15e44a54dc39b66) (w 0x35be1a98d6e9297 0x20026e2c52d19bd 0x14c45894b7396e6 0x372661588029b8f)) (q (w 0x6026e5c4550ce5 0xd7c32e860f014a 0x124c56840a58662 0x20dc0cf80a51b9b) (w 0x53c198835f0cb6 0xa1c381826f0f76 0x370c3a08dc90ebe 0x2966d988090f9e))) (q (q (w 0x37226e1c58d1969 0xc41114dc59b8a 0x36cc6e288089b9f 0x11d42b940a5814a) (w 0x374641b819e9b8b 0x374e41b83150339 0x67430b830d134d 0x2db26eac311134f)) (q (w 0x374c32d4dd786a6 0x376e2dd88049bb3 0x376a6eec52d0aa1 0x2c4a052c7bb014a) (w 0x36b40524ddf894a 0x33aa052c7cf0ebe 0x25a2052c0a50a7e 0x16142ec4dad8af2))))) (q (q (q (q (w 0x24fe49f80a49bc3 0xda46f1c2bf0bb1 0x2946d98809069e 0x337c6e44de5927e) (w 0x24fc6d988090ba6 0x355c5f84cdf9bca 0x24cc25c86a30c3a 0x1ff424987a50e46)) (q (w 0x36e466f83690606 0x2946d988090f76 0x2fc63fe8de5127e 0x169c2748c011b3d) (w 0x24cc25c869b10a2 0x35640da81e712f2 0x2fc43af834f06da 0x36cc40487a50ffa))) (q (q (w 0x124c49f8807014a 0xee4471493f9bca 0x37225f8c8ef1a7e 0x2024052893f1a7a) (w 0x244459940a59b66 0x135249fc8011006 0x40c0128b33897a 0xa545cc86670bfe)) (q (w 0x83416582cf17ea 0x1eec2dc880897eb 0xbb410382ca99bf 0x12f411784d09aaf) (w 0x17bc2f186ab0bd2 0x96c13080830112 0x5446d14d59841a 0x368e07a8dc09b3f)))) (q (q (q (w 0x1c8a6d9c4bd09a1 0xb3c45482ef0216 0x6bc07580d302de 0xdaa6dcc4b30362) (w 0x1d412f4dc1860a 0x9c412d4dc984de 0x225414a83131ab2 0x196c42f88c10d5a)) (q (w 0x8340e4835d0b76 0x14b424989649ab3 0x2fd44018b03129a 0x1ab4428825b04f6) (w 0x196c32f885f1182 0x1ff43ef8d59041a 0x34024b2c7ff0ef2 0x34064018bf58a5a))) (q (q (w 0xd6c6acc26f04f6 0x230418988949bcb 0x237c6f2865b12ca 0x1e9410687cf100e) (w 0x724047889892cb 0x1ff4052878f0ebe 0x13f460048998f9e 0x9bc13d88030d62)) (q (w 0x13a41718d3e9bcf 0x263c32d84d11bca 0x379c12d863710be 0x83414983130ae6) (w 0x293425d85850f4a 0x1f3c4b285bb100a 0x1eec052878f19be 0x300427e8b369bcf)))))) (q (q (q (q (q (w 0x9bc13d88030a5a 0x14c459b4de98fc2 0x1c8c6f5c46d1626 0x324c17182e711de) (w 0x16ec4028de71bd2 0x1eec3f0820d12ca 0x337c052878f0f4a 0x17fc08149658f9e)) (q (w 0xb3c4a68b99003e 0x2304428825b04c2 0x379432d865f10be 0x15c444c8579032a) (w 0xa4c14a83150626 0x1e3c3d287790ffe 0x12fc3fe8cdf014a 0x237c2dd88051002))) (q (q (w 0x1eec3e78965100e 0x196c46087a5112a 0x1f3c46f88071bca 0x17fe052878f19be) (w 0x2b3c1c8858b16ad 0x27d42ff8899840a 0x16ec402853d097e 0x200466f87bb0fc2)) (q (w 0x280440245ff92ca 0x259440085ff0b76 0x160a2ffccdf0f76 0x267444a4965882a) (w 0x22524cec20d193e 0x2b3c10289999332 0x2674400853d097e 0x14c4401839104f6)))) (q (q (q (w 0x176c2c585250a5a 0xc3c40284a90bb2 0x1f8440385bb061a 0x337c052878f0f4a) (w 0x17fc1988741065e 0x20124cec7cf0f76 0x26742dd8d710b0a 0x1f3c2ff832f0662)) (q (w 0x17fe66f85bf0f76 0x1d7c4cec4b30365 0x1d40a480eb0332 0x324e2a4880296af) (w 0x9ce13782731a01 0x1d7c38181e91b71 0x1e603a808300f2 0x1e44d682771a01))) (q (q (w 0x96c00f826f04e6 0x1de43ff87df04c2 0x2a1213bc20d100e 0x134426984bd004a) (w 0x200c1a78dc2950b 0x1b2c2c14c9f89d6 0x169c25e84550cda 0x263c680c4d10b46)) (q (w 0x9dc1674d7190a2 0x1b4c6804277841a 0x340632588c110e6 0x16fc6b8863704ee) (w 0x36e213bc20d100e 0x26b4044875f12f2 0x96c03a807904e6 0x1de43ff87df04c2))))) (q (q (q (q (w 0x2b524d6c80705da 0x1e40d1875f12f2 0x12f435483970bda 0x263c2fb84d109a6) (w 0x1f7c4d686370c76 0xc5414a820d0ef2 0xc4c13b82c905c6 0x17fc2dd8805193e)) (q (w 0x2943c78cdf0ffa 0xb263d288070f76 0x96c26882730f29 0xb24325863910e6) (w 0x1ffc189827705da 0x1e9410687fd0ef2 0x201464f80a50f1e 0x17fc40387bb0b76))) (q (q (w 0x3404165427799be 0x8343fe85bf0593 0x327c052878f0f4a 0x201c3dd85bb100a) (w 0xe5e13b8cdf0bfe 0x17e41688b570631 0x12f426886b50c9e 0x96c1398d8b0d56)) (q (w 0x8343bc87ff04c2 0x54c30081028bf3 0x9425e8a850d52 0xb4426884d31ad6) (w 0x194c2f9898f0632 0x1f7c2fc86350c6e 0x96177820d0ef2 0xdba081c26f04bd)))) (q (q (q (w 0x1d7c4bc8db91b92 0x18f432782d11b46 0x1aac25e84d10d6a 0x8e411a8d8b0bd2) (w 0xe5c17182ed004a 0x1f7c1068c9f04ee 0x1e3c3d287790ffe 0x201c2ff8cdf014a)) (q (w 0x963dd85bb100a 0x200425f82931591 0x1eec2dd880519be 0x9de047878e8473) (w 0x9841198963183d 0x201425f853d0ffa 0x1ac12943978b76 0x9cc2ed818f0a4a))) (q (q (w 0x17a41a884a903da 0x5240a78d9f0e82 0x1de43ff87df0632 0x3ec6a180f51812) (w 0x194c2f98d5705a2 0xe5c31a863710be 0x1de43ff87df0472 0x201c66f878f0f4a)) (q (w 0x14f4675875f04ee 0x1eec01288010bfe 0x12fc4fa8899014a 0x201401288010a7a) (w 0x337c3dd87e10b76 0x22404185ec804b 0x9469e8c1e80d7 0x962ff87fd19be)))))))) (q (q (q (q (q (q (q (w 0x63e125823504b5 0x8d62ac8c9f1b65 0x238c1c8858b0bb1 0x94e25981b08473) (w 0x3ac07a875f03ce 0x1b0457d8c9281eb 0x63c3a0885f0952 0xcbc1258251066a)) (q (w 0x3d400f85ec831f 0x984168807500f2 0x8d435a863d0c9e 0x362c39182030d56) (w 0x63c16482ef05da 0x1ffc3ef820d193e 0x20142df87a50ef2 0x6f46b7874080f3))) (q (q (w 0x16ec40287fd1136 0x814567823881eb 0x27d43af827701ea 0x200429e84bf19d6) (w 0x2943c787e100f2 0xcbc2ff87fd19be 0x2014012830f061a 0x378203cc7bb0b76)) (q (w 0x1e4403830517e2 0x9419785bb100a 0x337c3dd87e10bfe 0x1e66a1875e804b) (w 0xb72052c88704b9 0xa1c2aa40f59892 0x217c5e782de831f 0xd7c452865b01d6)))) (q (q (q (w 0x8e61508a14846b 0xb6c65e8c9517b5 0x3262128c21717ce 0xafc20642738572) (w 0xa842c68dc484ef 0x292c5688ddb0593 0x325a19ac0250f76 0xcd44014397997a)) (q (w 0x2aca19acc2b19be 0x23bc69f8de10772 0x2c7c2c98c16881b 0x17fe24989688bf3) (w 0x12fc300c2a11591 0x1aa610284d28c6b 0x176a3cac26f17e9 0x11b42d948998952))) (q (q (w 0xb6a44dc30109f6 0x2cd24bcc2b50576 0x3ac16f49ad855a 0x2012542c1a1040a) (w 0x20412e4ab38b6e 0x2b3e3ee8ac984f2 0x1ecc59ac2e906b9 0xba439b4b578fba)) (q (w 0x2fc625981f6979f 0x230a4e4c9c90535 0x8fc1344c098b82 0x29e62748a78982f) (w 0x9724afc27912bd 0x96243ec35f10fa 0xca416f8233040a 0x684197814901d6))))) (q (q (q (q (w 0x18f430e835f033e 0x8541cb42598cca 0x8f45244c93801a 0x325e03a88a49493) (w 0x12e264fc5b70fb1 0x172e2d2835d0b96 0x20dc428865b0d32 0x1b4c2e54d018c2e)) (q (w 0x1934460869f0cb6 0x2cf466c8d548b97 0x19045b2829a99b3 0x32c1938007065e) (w 0x52402680210526 0x2cf45158d55059a 0x172c25986f301fe 0xc2c37c82e91a02))) (q (q (w 0x1c4437a86ff036a 0x1c3237ac44f0dfa 0xd1c1934d578b6e 0x35c60b38b2e9ad7) (w 0xaac6ab4d8b83ee 0x1bd46c581a705ba 0x355e1f687110e1e 0x2aaa46bc8d71aa9)) (q (w 0xd8432d8941106e 0x1c3a6c5c2e304de 0x20b237ac3ed0dea 0x59c68d4d9f87e6) (w 0x355c17c86f49a37 0x12e40be835c8deb 0x17dc34f865b1456 0x1eba6abc64d1182)))) (q (q (q (w 0xa945c44db38b6e 0x3f407b804a9b73 0x5240cf819d0302 0x18442db87af1b72) (w 0x2e0c25c86a30c3a 0x1cdc3aa849d067a 0xbc43d487710f42 0x1eba025c44f05d2)) (q (w 0x1cdc19e8db916ca 0x36e610288788c23 0x184459e8d5500ea 0x2aac22785cb1a02) (w 0x34044f587310e6e 0x20b2025c44f0096 0x13a42a3826f0aae 0x214432d85a706c2))) (q (q (w 0x151e0ce8617106e 0x20dc46983df1679 0xc9c1978b570cb6 0xb3414985470292) (w 0x1db417480ff1aae 0x113c02587b30e9e 0x2cf403a8c168097 0x12e413786a30c3a)) (q (w 0x20cc24e87b11706 0x22c6868a1687bf 0x20743fa8b3d1456 0xa8c5c446118f02) (w 0x305c04b80930dae 0x16dc1f88b469557 0x197429386e90b9a 0x9bc143835f1056)))))) (q (q (q (q (q (w 0x2aaa1f8c7810fea 0x1bd40f281eb0096 0xf344384527836a 0x149c0a48181049a) (w 0x20dc307865b06be 0xb941f886110c2a 0x1ec43c0881d0fea 0x1134419833d093a)) (q (w 0x1d343b583df0892 0x1bd40f281eb0096 0xfac415424d836a 0x230466c828707bf) (w 0x9344ef865b106e 0x20cc3a687b10ed6 0x7940f581b50096 0x299c3ec424d8dea))) (q (q (w 0x10cc1fa8c5b0b6e 0x12e434c88d31846 0x1e7c227849d01fe 0x1d643ee87db0e76) (w 0x5342f643f18856 0x6840cf80fd01ee 0x80c30e808f0a4f 0x12e413a82710d46)) (q (w 0x1e8439b849d1706 0x184622787a90ee2 0x182e2f3860b02a9 0x1ccc10580830196) (w 0xb340d0819d0e7a 0x34042e589eb1aaa 0x113c30882e901fe 0x1cc417489ea8c23)))) (q (q (q (w 0x197622786110eaa 0x2e74438c08f1245 0x5340a5820b0bda 0x3fc6ab85471aaa) (w 0x1e0c3a7876d05d2 0x19743fc881f0f66 0x1aa105c30b089e 0x187459e8a2b0296)) (q (w 0x2e0c25c86a3173a 0x23c59e4aab893a 0x17342db8580982f 0x17c433886cf0796) (w 0x160613882e5173a 0x1ba432d835f13be 0x112460b8615106e 0x127419e8aab089a))) (q (q (w 0x20cc3a687b10ed6 0x82c3fa881d0f02 0x6d41f8824d076e 0x93637a81e503d6) (w 0x8f414e81750659 0x2e226abc6d10d9f 0xc841344dc3853a 0x67c075807505ba)) (q (w 0x34526e2c149033a 0x18746e18dc502ea 0x2e0c25c826f0d46 0x21fc4988d57093a) (w 0x345436788b29a2b 0x345643f8931089e 0x20dc552c0eb1549 0xa7432d82dd065a))))) (q (q (q (q (w 0x24c134826f06be 0x1dac36b833d047a 0x21fc68a88330e9a 0x16dc3a54d159262) (w 0x9826e1c2ab1aaf 0x37260d08dc5910e 0xcb410280eb0466 0x370c6f2c2db05ba)) (q (w 0x355a6e1c3b7011e 0x370c0ba86d11a3e 0x355e68a89310e62 0x15cc3bf881b1291) (w 0x2240a583f506ee 0x6840ce84310106 0xb7419380eb0586 0x44412186a09b87))) (q (q (w 0xa7416e832d1b86 0x17b45ce4dc39262 0xaac3bf881b0fe2 0x22407580f705ba) (w 0x379e0cf819d0106 0x1da40ba8d1f0d41 0x16dc6e181491bce 0x1a8c34c861d11a6)) (q (w 0x2e0c25c827504e2 0xedc4988d57093a 0x37926abc44f1a2a 0xedc6e1c08f053a) (w 0x379e6ab876d1a2a 0xb7c190821b1755 0x22cc68f811105ba 0x355c6f38175090a)))) (q (q (q (w 0x23c6f24bab9262 0x37961db82ab1aaf 0x37946f3c5b7105d 0x2eac419876b1a2a) (w 0x34560da81eb03ca 0x1fdc68f81750029 0x2eac4198d151bce 0x24c40f281eb036a)) (q (w 0x16dc1fa8c8e9a2b 0xc9c07582c30862 0x327a647c7dd05ba 0x2a946474de58556) (w 0x1a8c30e8de505ba 0x113c25c869911a6 0x1f6c3ee873b093a 0x93468a8759154b))) (q (q (w 0x1bd40f281eb036a 0x1cd46c58cd8849b 0x172c185865d0e6e 0x113c4f587311a02) (w 0xfc22e5c2f905c6 0x25022e5c5cb05f2 0xb8c07f85470292 0x1eca2a3c7dd089e)) (q (w 0x172c3b6854705f2 0x362c66c84588a8f 0xb8c21587b1182e 0x20dc46082f90fb6) (w 0x1dac4ef89eb0cb6 0x151c3ed88330e9a 0x7ac0f2824d05c6 0x308a126c1b50dea))))))) (q (q (q (q (q (q (w 0x15e4469857307ea 0xd7446188110cb6 0x1d84193832f16ca 0xcec13f89488b97) (w 0x308c1ae8361019a 0x17dc347865b1456 0x1934460807700f6 0x172c14982cd177e)) (q (w 0x3fc3f1877b1016 0x21e422c40778ec2 0x355403a807d040a 0x196c41b88c1167a) (w 0x10ac193832f06ba 0x1d8403f8bbe80f7 0x1d8403d807684ff 0x204c40a827f0526))) (q (q (w 0x1f443d388e902ce 0x1ee5e38d6a80ef 0x1ea13fc839033d 0x6d40ef807702ce) (w 0x2fc41268705102a 0x19042db829a80ef 0x134010814b000e 0x2cf45158d55059a)) (q (w 0x277c32d88371182 0xc2c3d388e901fe 0x1d0c3b087e30ef6 0x52003c8150fa2) (w 0xcb416e81110486 0x2f1c03dc9310fca 0x22da22cc2f9102a 0x24c416e811102ea)))) (q (q (q (w 0x116417c8815178e 0x7ac0f2800708b3 0x1de0da824d00ee 0xfe40aa860d0d0d) (w 0xddc21a40cd819a 0x7ec168424d86e6 0x8fc1db45cb83fe 0x197613583b68c1b)) (q (w 0x9bc03a820504ae 0x7fc06589c884af 0x271c13c89528deb 0x8cc37c823f076e) (w 0x271e60a860c8e6b 0xeda5b2c735167a 0x323e383823f04f2 0xfe40028b9d0c19))) (q (q (w 0xeac6bf88eb0d06 0x308c2198499092a 0x323c07f824d0972 0xf2c295400586be) (w 0x93e2e6824f0a8a 0x17c21e5c2710c19 0x93c6c283cb0b96 0x113422485b10af2)) (q (w 0x8ac6478005088e 0x1a64126835f06ba 0x1ba42f988cd0cb6 0x2d9430a8617106e) (w 0xcbc2db873501fe 0x123a002c32d064e 0x16c402d846b0816 0xa9415c82a30322))))) (q (q (q (q (w 0x14215834701ca 0x20dc2238bc4800b 0x7ac0da800480b7 0x32b40b3807703be) (w 0x28aa002c1eb03be 0x12115c0ff141e 0xcfa002c077060e 0x7ac668433f8cae)) (q (w 0x2292002cd71000a 0x130c29143cb80fa 0x15161f588288a57 0x172e2db85210a5e) (w 0x172c353800d1625 0x93a2e5c5b10b6e 0x256a263c5cd098e 0x27bc2e545cd872a))) (q (q (w 0xd7c22485808b97 0x1ba432d8aab13be 0x185441b83b707ce 0x127419e8a2b047e) (w 0x1ebc3f8877f1036 0x2d142e585b70e96 0x5d4242848302e6 0x52403b859b036a)) (q (w 0x242c2d94581800a 0x172e25c83eb088e 0x2c82306c3eb1215 0xf9c1f18449072a) (w 0x166c25c83eb0b96 0xeda32bc81f0ff2 0xe54485473584f6 0x18323bfc43307d6)))) (q (q (q (w 0x16bc68e83b7041a 0xc8416882b9040a 0x10d2306c7b30526 0x172c32b83950ac2) (w 0x16bc223877e8ac3 0x242c2ab45cb8b62 0x9ec106826f105a 0xedc047826104ba)) (q (w 0x172c4f78233047e 0x185c30c88cd0c72 0x16043d980ff1456 0xc1c0a48077036a) (w 0x2d14695458180ee 0x6942c0876d0906 0x111c51a458180ee 0x16245a285b107ea))) (q (q (w 0x1a8c12b86c68caf 0x16c422384b911f6 0x267a12bc2930572 0x2774363c61906ae) (w 0x8fc1db808f0342 0x1dfe19783290466 0xf8c2248b47049d 0x1a641af84b907ce)) (q (w 0x185441b86e90cb6 0x11245a384c6849f 0xd7c25c83cd089a 0x196c34c8181049a) (w 0x20dc30786e9119a 0x3fc51586150c2e 0x15e42634181867a 0x111c22684490b62)))))) (q (q (q (q (q (w 0x1a64126835f0972 0x20dc37488cd0cb6 0x195a1e6c6150c2e 0x8fc4ab44c781fe) (w 0x23c374c3b70c1f 0x1d2c19e83cd167a 0x131e07f84c70b6e 0xf6a51ac23f1a39)) (q (w 0x1b44054c03b0152 0x4ec589821f0742 0x143c121813908da 0xdfc24084bf047e) (w 0x2f041968da10b62 0x1d2c1528589168a 0x10ac263849d0b6e 0x6540fb8581036a))) (q (q (w 0x6821edc077000a 0x15b421b44c7879a 0xe84054456b8ad6 0x11b409d8b13043e) (w 0x8fc2878243002a 0xdfc24084bf01d6 0x195c1968da10b62 0xa942c48b451782)) (q (w 0x1cdc24e85b70f5e 0x1dc0da842b07b6 0x140ca81f70b02 0x1cc2054c077060e) (w 0x111c43043a18966 0x16245a285b107ea 0x34c43b48765072a 0x6d42db8bf103ca)))) (q (q (q (w 0xc1c054800500ee 0x12741d043db80ee 0x2a600280a907b6 0xf6e3b681e519a1) (w 0x23c4ee86c71679 0x2ab43bf46c781fe 0x16c59e477f865e 0xae412b85b100b7)) (q (w 0x23c02d425781fe 0x8fc16183b70b62 0x1dfc12b832d064e 0x2e74452405b81fe) (w 0x218611f83b7011e 0x80c14982e50455 0xcbc19c817d064e 0xdf41e18b128407))) (q (q (w 0x16c4235840b091e 0xb9615282b90546 0x80c17288610659 0x125c24d83e70ce2) (w 0x207c3fc842b00b6 0x80e07f874f0f06 0x2a43d981b5060e 0xf6c03b80050b02)) (q (w 0x4e459540a98152 0xb9618082ab05ba 0xb7416181390b61 0x9821edc301064e) (w 0x1b42235c20500a2 0xf322c0c74b1a3e 0x444350819d093a 0xcf414e82dd01d6))))) (q (q (q (q (w 0x5240d281750b02 0x16dc1808931036a 0x218614e83da8b03 0x5d445945818b02) (w 0xc0449882dd0222 0x361c2604aab8b02 0x5d424285231166 0x24c455582ab0642)) (q (w 0x2a443085810602 0x314a002c077000a 0x120c5a240a983d6 0x1f64183865690c3) (w 0x7943ac80ff0b6e 0x2a439d849d18a6 0x1f7403b81b50f3e 0xb943ec40a9800a))) (q (q (w 0x143ee80a90b6e 0x17cc6da400580ee 0xf2e13c83ca8153 0xcb413382931b69) (w 0x9bc1db85f3047e 0x2cf445283cb0c2e 0x7dc0b3807f0efe 0x1c142598c1d0ec2)) (q (w 0x143d387d1036a 0xe543338b328caf 0x27a44068b99041a 0x9bc13d898f101e) (w 0x23c59e88a50c2e 0x3fc19e877b1016 0x16dc15288108eff 0x21841964aab902a)))) (q (q (q (w 0x1dfc1db823f1556 0x1d0c3b085b71022 0x1e9c32b81eb03ca 0x20543e88077036a) (w 0x347c45b4657800a 0x2f1c03d881102ea 0x24c400288150b6e 0x1632b80770602)) (q (w 0x9a203bc0a90c2d 0x2cf203dc32906c6 0x113c25c40a980ea 0x12e4227870e8caf) (w 0x1274668486187da 0x21864308aad99a6 0x2c5c63984f719b5 0x27ba58bc4b9088e))) (q (q (w 0x8342d882610466 0x1a6425c8b17088e 0x2cf430c88370c72 0x2c5e60a8b870612) (w 0xc2463983411205 0x6d45568b17076e 0x32b40f381f103da 0x2742184c1e703e2)) (q (w 0x1ec1db4b17889e 0x1d460a89c70292 0x2e1c0da8b3d1456 0x6d443086a30c3a) (w 0x7c40f68309195a 0xfb4386407b83ce 0x334415585b70613 0x2c8603d81f1138f)))))))))) (q (q (w 0x16dc3534b33800a 0x23cc64d8b479166 0xb7409c811114ee 0x1ec17e89311666) (w 0x24bc1db4b33800a 0x1a8c30e81a1182a 0xb7407582db10c2 0x7b40da8b33138e)) (w 0x1ec17e81e703e2 0x92f800a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(2,5111756546984652663547511597899863),(3,41875712380232054693714568132082458656),(18,117660227911766),(37,23021304838008278297375965850836431884583461986336),(43,76472675504782428916056208),(45,2776766757104808060692746439671030273496317983),(53,122406174417886809864421391),(59,1292624905967648790),(60,7896026205551489368087),(61,5111756537916491486278637495001175),(82,1292559484488859662),(84,10552181672741024563231),(86,900817241850847366),(94,7084342434813826048031),(102,34457485285851971472023562),(110,133606166216734),(113,64383048328715367900954771),(122,1094498966547349654),(129,1360184397399375886),(146,549710667370013839713662861458),(148,963870386419859607),(150,139103389196475),(187,837756402579759239),(192,1393959929387752558282313976173497257237389338),(199,1085498367919120529),(205,255042247670697459528776204305),(223,79167052046361),(257,12656163642211092096673832114316079019387347242752736453984287),(261,2810217874902563440507195753817717267499442208),(264,10846928735012546469894),(265,10847144912192706764806),(270,71939609680754869359984774),(276,7302553858654636807934968194465862),(277,26296202859679909463449626),(282,3732416472773544201412099336036366),(284,1094501165637755054),(285,1342104577746755594),(290,1094504467326779566),(294,188022327369750),(295,3200327097113337269127989346208660406762176544),(296,71939609536631984769859759),(297,87971601760398),(299,2776766756606246009098708908605590586989477919),(300,71948258538071699694848073926311141390),(313,1121528264047132851),(315,16980476089),(318,8855301942176215605295),(319,1445673074652561422),(320,16644964472),(326,72542633510316360774828172),(331,11437499272096421175318),(333,1378164162030886930),(335,101167352037523),(356,1139544311354597559),(370,9187573026233427173529),(378,297135834677153674679864803352),(388,133050571571297),(410,14362820694),(411,7084252354570109820987),(415,307039355139028683867243692060),(449,14794739153262386675778),(459,589326863472449989976341733542),(460,1040449725516693654),(462,138550948642846),(464,122606015725596),(465,122608969900166),(466,126457260597382),(467,126458200121478),(475,1425454),(480,181424519471114),(485,19647258389713345988182033),(486,390685533178879042964072601814665930211350),(488,106115556950046),(489,133605160050886),(493,75262532177550832647225497),(495,136355548954721),(498,15053052125886106107970),(504,41875712380230542650987294672103669792),(508,1522279351851835410),(517,1089988771796639890),(518,76473745663655377353769117),(527,1121502422369714342),(531,1616840650576674838),(539,1121530463943147702),(540,9335174031209475530946),(556,1135009922716737632),(560,1121515618656944322),(561,977399330331181209),(565,11142585547498675355659),(573,1139516821147566234),(592,139104530301141),(606,23757471843),(608,16242229475),(609,124804368777350),(611,2776693245810271447508434458242450909292576782),(619,133606300901530),(631,117657945710681),(632,931039717331005828323848421448),(633,297137347494842340576483147810),(634,2434166482744992868098160277864488),(641,9150670558927857172680),(643,102815746203675),(656,133056746307754),(659,8215084017477969459191774877818894),(660,11806749441829015650333),(661,8781559999678762795142),(674,133057014022241),(675,23021416404347057332878523198153491626866143584288),(680,1121528814205984944),(687,93696068076206599713513494),(688,32705024531982047864966992011002303159717576572950),(693,1121529912039489715),(702,13872496542212319518776),(704,338958293476900944741739433841886159888449),(705,1675407238955417684),(714,1121531011081502914),(725,160949132097932079029763121166),(734,224308694499386),(741,6937208081493306227497653152440342),(742,13208332681419566800943),(743,103373709511025554413051926),(744,139104530219195),(753,14351864145614343323654),(754,1860017436120989718),(755,14647012050793696149510),(756,1747451633954258978),(757,282280554242609088729612304402),(758,14942159955973048975366),(759,15089733908562725388294),(760,1842027226129039394),(761,3449143),(762,31435871654542306642878486),(763,3514655),(764,9335174029561080250551),(765,87421577379936),(766,3350793),(767,139104597450845),(768,139104530219191),(769,3449113),(770,3514649),(771,3547417),(772,3186971),(773,163425615864559321056148537350),(774,231992561304715630003058694727017665842775313416462358),(775,12550791322),(776,247751485599961818526485355357382442745887),(777,1022595298862544476828044877838),(781,1121530462063755417),(782,3547423),(783,1769969632091111458),(784,1805998429110075426),(785,14499591248083033849922),(786,219910647988282),(787,87971601784979),(788,3186983),(790,3186987),(791,11031450212346624032774),(792,222109671243834),(793,750248187656341085507639566350),(794,139104530260151),(796,3481903),(798,3547439),(799,3186995),(802,3055923),(803,2892087),(804,2548015),(807,3547447),(808,783706608773414958),(809,3416379),(810,13872496542762075086873),(811,12987052816778924843040),(812,80273610948643),(814,1071953479478657070),(816,1445681871819423758),(818,3547457),(819,3187043),(820,2028448957264014187361744988487686),(821,307039356319737415769300418588),(822,3285347),(823,2908499),(824,14942313105852063088706),(825,15052993570294320398402),(828,3383631),(829,2941263),(830,3481935),(831,3514703),(833,3187027),(834,3318109),(836,8966189604093008986312),(837,130855441088611),(839,3514711),(841,16175087821),(842,80273610948675),(843,80273610948709),(847,3514721),(848,711649014735487006),(850,1035908187906162790),(851,1089951383434608754),(852,1612380482799722566),(854,3383655),(855,869297544366366874),(856,9335174031211086110920),(862,277330306866276256178097160226),(863,1080944184179867760),(865,3088753),(866,3481969),(867,1764730586160950542496173423591455),(870,1819518576525467666),(871,102816619552907),(872,702641815480746012),(874,36574286124867380446691360),(875,1116972981198831736),(879,657604719695413264),(880,4316799350066922192914),(881,3579060201952221806617),(882,1544791853705740358),(883,87971601793166),(884,12550619182),(885,1085473625417711761),(886,240188176162094098593387642902),(890,34456821090471478885957638),(891,103366643761311),(907,136905507012824),(922,95665095450673),(927,11806208973589243494429),(937,136349643120727),(951,106114684551321),(955,1085498366912733360),(959,2776746329859855924775517137338949815865958429),(963,8966153550553824026798),(966,1121529914053034185),(968,134705141104736),(969,136905573990553),(970,16980516913),(972,9335147008512400974026),(1011,7896026202252887867535),(1050,129755929600175),(1051,3383583),(1052,2629919),(1053,1445673074652561430),(1054,26599578080260235488075790),(1055,1616818657659502606),(1056,1117019159009239136),(1057,1117019161626460249),(1058,19647258430254539801444366),(1059,1117024659184681049),(1060,1950155949793017888),(1061,2941215),(1062,1292568830941724704),(1063,102816283074587),(1064,3449209),(1065,299615645461891771489036132384),(1066,1445722008624889912),(1067,36574286156377732283760672),(1068,1292599621294161976),(1069,139101174431920),(1070,8781690611216795689130),(1071,3383599),(1072,871585959133831136440144814112),(1073,13872496542763753201752),(1074,2892063),(1075,1589788262728384526),(1076,4464580488031405129753),(1077,69521425955105635693035714),(1078,36573843430029008950460454),(1079,1080950781651984414),(1080,19647110820272602343530518),(1081,3481959),(1082,100617260548153),(1083,1950076232918056974),(1084,102816082608270),(1085,11142297321521979711530),(1086,6491118845475226862268143154495502),(1087,828762948495417479),(1088,102816351076506),(1089,106394659649572349860872224),(1090,11806425149669892284448),(1091,2482463),(1092,8855139778499468304443),(1093,121510599155912),(1094,8191322754810400415879),(1095,105563720646689),(1096,8965991420966902775942),(1097,968374535870169230),(1098,11437526296992653131814),(1099,1364608281359892494),(1100,139104060145821),(1101,1121523314298642585),(1102,10551974489564368805902),(1103,16980517096),(1104,1139547611231568050),(1105,1139543212849643722),(1106,19647258394216945615552526),(1107,8191322730618527359118),(1108,963850593868234838),(1109,29319845722916825407619104),(1110,106663165255814),(1111,851266649558089786),(1112,86322065752122),(1113,1134987379708313724),(1114,864771402066083904),(1115,80273610948704),(1116,837749804301860922),(1117,878304192523108507),(1118,9187564044322335940742),(1119,14899970243),(1120,3383607),(1121,36574286084320138514333728),(1122,279794095952431733781381193750),(1123,19647073926779507122053142),(1124,2810167),(1125,1292563883072208918),(1126,3449175),(1127,2810143),(1128,1292581477405999126),(1129,3383639),(1130,3088727),(1131,10588822942266880737311),(1132,1292563332980850710),(1133,819735405792378934),(1134,2810191),(1135,9150548936445525671993),(1136,1040432131183337622),(1137,139103053611202),(1138,1117010367546597430),(1139,2892119),(1140,1116998272918749241),(1141,14315123807345938333762),(1142,8191196629828960985235),(1143,1139547611231617208),(1144,12617998475),(1145,136905506881720),(1146,1139516821147631770),(1147,103366643826827),(1148,8191196639724632793227),(1149,29319845722916825407553568),(1150,999901932284985486),(1151,122060220686486),(1152,824246153117778006),(1153,1085473625686343855),(1154,133606502359210),(1155,19647258394225192422604814),(1156,118208238706835),(1157,9298280537558256320614),(1158,1139547611231748312),(1159,2744607),(1160,9187528005075795230806),(1161,1035943925054292115),(1162,1044962120432017583),(1163,1040432130981970062),(1164,1135007723425087518),(1165,1134992872366907451),(1166,8929061886975671803965),(1167,130857387450534),(1168,13208413754460270542886),(1169,19647110820264355939139598),(1170,8191322725120096682118),(1171,7563885732483294199948),(1172,8781492448984833335435),(1173,14508844000472858901004302),(1174,8486340030308973068315),(1175,41875509632898274435196676280783921183),(1176,842274297670213779),(1177,136353804386393),(1178,132507124498537),(1179,113647919446372146884575288),(1180,11806208971939372072977),(1181,8191070527389791625366),(1182,8191322730068637335705),(1183,9187442415792154263638),(1184,12550873242),(1185,1855518784631537696),(1186,1400645325454360590),(1187,106115221577888),(1188,247607956756593337525648572422),(1189,1693488165703065656),(1190,13872496542762679066649),(1191,9298275992726473170974),(1192,132507124990001),(1193,19647258394225192691040270),(1194,1116976274834137143),(1195,12550750362),(1196,999920077649698975),(1197,13208332681418425950255),(1198,130857051480203),(1199,96718529974000387191210001),(1200,1589837195895308344),(1201,1139543212849643690),(1202,1675407238955417693),(1203,96723400612527874823880736),(1204,139104597450972),(1205,7084261359569871495198),(1206,9335052415876587913410),(1207,999917328333758611),(1208,19647258430258388293386262),(1209,139102986404019),(1210,139100838338653),(1211,16980476124),(1212,12685074598),(1213,132506990731465),(1214,14899765402),(1215,282280555681603766709285044242),(1216,13209008299979827855430),(1217,684599925757370391),(1218,1139544860908855483),(1219,1080959577744744497),(1220,1990851),(1221,9150449786876590481433),(1222,133605092835482),(1223,3449191),(1224,999917328870465671),(1225,8191349782456284315798),(1226,105562780868672),(1227,131954281414720),(1228,299601136580997818730529767462),(1229,13872496542762007986201),(1230,87421510402190),(1231,1914056233065988110),(1232,8486326530506415587462),(1233,569519520206555583657253429382),(1234,684627416971264024),(1235,151046518514938761147261861910),(1236,12953452704),(1237,12953477280),(1238,133605830877331),(1239,8191075032088930558091),(1240,8539496118570289373311757392994342),(1241,1094477526070509718),(1242,136905573728361),(1243,1094477526070542490),(1244,1139543211440177346),(1245,16107421726),(1246,1094496769738989718),(1247,139103120760986),(1248,878304192523100218),(1249,12986944727638752886809),(1250,999917328870744214),(1252,282270278373142358882592571398),(1253,1080982122229792827),(1254,8154384215269987958920),(1255,26599578134303431016529942),(1256,1292586425544015904),(1257,122059885224090),(1258,10551929440923711389721),(1259,1094498968359362743),(1260,101167351906451),(1261,134156727935186),(1262,16926990841650492131688462),(1263,11806479192865420607517),(1264,103366643826847),(1265,1022428728394137754),(1266,1022432576684834975),(1267,1121528814340202672),(1268,1121528813870375088),(1269,37782510927659966457446429),(1270,7626978365444732549724533231452185),(1271,16443203754),(1272,10551803340134145040406),(1273,4464634531228745654297),(1274,139104194674893),(1275,8191070525190499868814),(1276,1099011914909311159),(1277,87971601817742),(1278,616566985868164856487181926553),(1279,130857051701387),(1280,139104933011687),(1281,999917878962176135),(1282,869297544769020057),(1283,5866758253904959512715),(1284,1544765462205054998),(1285,102815746965565),(1286,1396214294534086678),(1287,1292563883072307222),(1288,16926990841650492131721238),(1289,131951999328286),(1290,1035929081647349934),(1291,15052993577441682849858),(1292,61057026490673648194666635),(1293,26599578134303431016497166),(1294,1121530463943065810),(1295,133605830926514),(1296,9335174027360312295618),(1297,26599578080260235488083990),(1298,26599578080272879938953242),(1299,1094477526070411403),(1300,136905506832567),(1301,10551929453568162258970),(1302,12987052816778924392473),(1303,1094490721619607746),(1304,13208413754460270772294),(1305,9335137990867450216649),(1306,8781492448434473541767),(1307,1139516820946149533),(1308,1892574),(1309,136905506963639),(1310,138549068783646),(1311,74962256325246109491986630),(1312,1139547611231781084),(1313,122060556353741),(1314,134706483708114),(1315,16309305554),(1316,846779546028187787),(1317,1974494),(1318,139104933011682),(1319,869298093987979421),(1320,103366643654795),(1321,63475173277808086433841299),(1322,8818566106408933826770),(1323,999914579554689163),(1324,11437373169657520209951),(1325,1117025214578606280),(1326,1540287703315832914),(1327,36573843362462369485094944),(1328,869297544366383261),(1329,1085498367918546993),(1330,116561857282242),(1331,16309346514),(1332,139104932995303),(1333,999887088878010507),(1334,1076448282543308939),(1335,36574286084320138514137113),(1336,1288047087694594065),(1337,8892402596457995296913),(1338,101167352135815),(1339,1121530462130938039),(1340,1292661194280861752),(1341,188571210792974),(1342,2730433392477196206094),(1343,16175128798),(1344,8296213655892576140887563882962958),(1345,1022417731398590602),(1346,86444985328445285539766286),(1347,596759038729228549665967243296),(1348,1094475876803010707),(1349,1139540462862344379),(1350,1540347076943732758),(1351,5132056291677862923232846442594336),(1352,26599578134303431016529945),(1353,1292568831210225696),(1354,71938244396500788295458962),(1355,8892375605650314936494),(1356,7626978369070845925781767211909152),(1357,849303339624973870246088081440),(1358,8191075032088662122631),(1359,9298240007917234913482),(1360,7626953570371634206016490371997718),(1361,710650429111635222223405711385),(1362,2810231487028109251840368551113271888444653599),(1363,122060555247643),(1364,8191264205815952941210),(1365,138551015923808),(1366,1134992877668802653),(1367,999917328870269063),(1368,29319845722916825340444701),(1369,133055269281878),(1370,11806461196059701379097),(1371,8892402627248079315142),(1372,134702792401050),(1373,1085473625686147217),(1374,1085498367919333575),(1375,7933018794883762348185),(1376,1085498367650832529),(1377,8191029988944757440598),(1378,133606502359242),(1379,511805285337479959051515661745160391819330),(1380,1360122824748253201),(1381,7261830577983853547571568783458310),(1382,103375628089503363965288518),(1383,91283197404676953634848785),(1384,16980517084),(1385,124832142809185222264086550),(1386,139101174431904),(1387,7564079388915934544008),(1388,139104396042441),(1389,9003105614086855344295),(1390,106115422945440),(1391,16980345037),(1392,1949911),(1393,1094492920508293259),(1394,999901932352168086),(1395,122060555894923),(1396,122060556165259),(1397,1139543212715466946),(1398,1094477526137757862),(1399,120960373448843),(1400,12618099930801560543254),(1401,103366643826845),(1402,121509458231453),(1403,9298240007917235052746),(1404,139104597409985),(1405,139104395952316),(1406,1139543211641413819),(1407,1974431),(1408,1139547061341593814),(1409,4464548965583463874585),(1410,1121502422705299632),(1411,139104395731089),(1412,139104396001450),(1413,136905573728345),(1414,9335119975917305544858),(1415,1288112508703596558),(1416,71939646596776410427867330),(1417,1121515617918664857),(1418,1121502421899804825),(1419,10588976087196683132960),(1420,11806479192865622130720),(1421,1094496770006950035),(1422,1139540462862344349),(1423,139104932921527),(1424,5111756537916491472767838612889687),(1425,139104932823227),(1426,1094478076094898346),(1427,1139543761531543739),(1428,842273746773524627),(1429,136905506881719),(1430,103366643867802),(1431,102816619405466),(1432,16980516969),(1434,11806461178467179749408),(1435,9335174031210750476482),(1436,10551785325185745502233),(1437,1139516821147631786),(1438,10551929453568162258958),(1439,1094478076094898330),(1440,869298094524833937),(1441,1121502422705299616),(1442,136905506832571),(1443,1135040156803350662),(1444,87421443268750),(1445,106115489857689),(1446,1139516821147484313),(1447,133603213631627),(1448,8966117537701804040339),(1449,1121529913046376658),(1450,1094496768799236243),(1451,792357794553648545187936829472),(1452,1094477525197996179),(1453,139104396099760),(1454,12953297049),(1455,70428415494743934782554306),(1456,139104395952333),(1457,1042470036902331519248535846944),(1459,8191178615430451511443),(1460,7121163874714264961164),(1461,139104932790456),(1462,139104530170044),(1463,139104530301116),(1464,8191178615430451503246),(1465,9003105600339402604630),(1466,1612413468148555814),(1467,116009685147786),(1468,8191322730068435910791),(1469,1071986467243679883),(1470,846779546028163211),(1471,16107618358),(1472,131953609941046),(1473,4612122915974116933661),(1474,9150404751430072582169),(1475,100065222598710),(1476,102816284008602),(1477,873792346357121158),(1478,8781519470032237764750),(1479,102816283836555),(1480,102266796220470),(1481,1134992876326101023),(1482,1445681871819456526),(1483,123615100291544634567647238),(1484,14315123796898765725730),(1485,8781672607813335302286),(1486,14905419607257471377442),(1487,999914579554689183),(1488,103916399575194),(1489,139100771664029),(1490,133605831155925),(1491,8781442908838572466311),(1492,103366643802266),(1493,12656157512229202664675402711450756457969143747965819350949920),(1494,8966158070648139251906),(1495,999886538719502471),(1496,139104597278899),(1497,122060556288147),(1498,1585388571379564576),(1499,133603280773290),(1500,1094478076094660755),(1501,106115221422237),(1502,1089954680358510679),(1503,26296202859679909463449614),(1504,136905506963643),(1505,71938244450550581296488618),(1506,1855536378965327904),(1507,100617327452256),(1508,8006855301971831169081),(1509,5829873742162616893457),(1510,9335052415876453646490),(1511,6715317470896962609180),(1512,4827785482278861670450123736801302),(1513,67102541172092063523791002),(1514,999918428382363802),(1515,6899906535768877908119),(1516,7932816107058786025568),(1517,873796744135131270),(1518,8486502191235264069766),(1519,8486502191231237513350),(1520,9664602208),(1521,16309305559),(1522,2028404386888058061867123749240838),(1523,1040432681274695830),(1524,64684099083895969310842941),(1525,11806208973588706598929),(1526,8781668103664690380938),(1527,968376734960574611),(1528,1004408280825692304),(1529,999887088877944971),(1530,16980517040),(1531,1445681871819456550),(1532,1445686270402904102),(1533,8892348568106947690634),(1534,1017935575335125146),(1535,1071983720074961031),(1536,139104396050608),(1537,599230082293228958457462407307),(1538,963870386017198219),(1539,67102135213099909569921110),(1540,309521583258879161472656015392),(1541,1089992620221554834),(1542,1035927976296177703),(1543,1121528814340243657),(1544,100954161410866409458188302),(1545,12885827648),(1546,86871082655759),(1547,10551929453569168900127),(1548,131954281029696),(1549,1035927977437028391),(1551,131955757424726),(1552,31133086873864435977625614),(1553,12617969311018801094687),(1554,16107700288),(1555,968374537145409671),(1556,10604126238),(1557,14362222678),(1558,131956831207521),(1559,16108011622),(1560,8855274911783164182555),(1561,1135039063466459306),(1562,16912220219),(1563,16912957536),(1564,12987070831177165439005),(1565,864777994169081871),(1566,8929021365024385925136),(1567,102816283967647),(1568,8191142586633432514695),(1569,8191142586633432539271),(1570,1080944184179867745),(1571,102264245854266),(1572,133605830893746),(1573,7084337941660231131200),(1574,1085464278964977830),(1575,12886081600),(1576,7084391984856363483200),(1577,105562780737600),(1578,999910180568653971),(1579,8781690634858845749382),(1580,1094505566838505638),(1581,1035945574924869696),(1582,1094505566905884838),(1583,12550873258),(1584,16175055023),(1585,12483428410),(1586,136355548954641),(1587,716157561896435770),(1588,1080966174814773306),(1589,1085498367650685073),(1590,8191322730618527391891),(1591,73450730043779953600913542),(1592,788217355763310608),(1593,16107307105),(1594,139101174423728),(1595,7932924197847889485967),(1596,127558852591782),(1597,968383331963191431),(1598,136349106503777),(1599,10200743953),(1600,1139547611231781052),(1601,16175136944),(1602,106115422830752),(1603,1071980969685639343),(1604,16107307104),(1605,117657408643158),(1606,1966224),(1608,8523413698176957669511),(1609,71939314343690258917744775),(1610,1071953480082710663),(1611,43221496398194943306489878),(1612,1121530463741853880),(1613,16443203723),(1614,13577348635934797389872),(1615,133053792886848),(1616,65289410570967669760229521),(1617,1139516821147680944),(1618,8966135545502237212859),(1619,131951596675096),(1620,7490215850328657715346),(1621,139104932954299),(1622,86871083065374),(1623,1139547611096924190),(1624,1139544859566686396),(1625,999920077649698973),(1626,139104597450940),(1627,139104597278877),(1628,133606166700233),(1629,136905574211810),(1630,1071953480082833547),(1631,1818799),(1632,127004197142558),(1633,103366643630227),(1634,58639839069350577686372486),(1635,122056126210131),(1636,16443203759),(1637,7969822190145430036616),(1638,75263159416379038799962248),(1639,119311374590104),(1640,138548129792097),(1641,85771571437596),(1642,106115490046128),(1643,1612345848116207654),(1645,126453501706337),(1646,1135033558256771143),(1647,138552827920470),(1648,101167351849095),(1649,8191178615430451536019),(1650,7084252339176946802713),(1651,9150666055327894225062),(1652,15435964518),(1653,1949855),(1654,8191178615430451511449),(1655,8191178615430451536025),(1656,1071986468854382766),(1657,106115221414045),(1658,136904768463032),(1659,9150675058121249792105),(1660,130302598029450),(1661,878304191180750906),(1662,846779546229465235),(1663,968375087236792473),(1664,710615365946220198338247458848),(1665,1094498966815842487),(1666,133057014268018),(1667,103366643826731),(1668,873801694353686703),(1669,1094496769738989703),(1670,123615100178952994481725446),(1671,999920077112828061),(1672,1932092074401251350),(1673,122059885076619),(1674,23021416404352208091359721423053263164038508634177),(1675,10551749296938616569873),(1676,1085463728873414798),(1677,102816619511965),(1679,1094477526137757831),(1680,102816686727318),(1681,842274297670328455),(1682,10603446289),(1683,968375087236792467),(1684,1040432681274720431),(1685,133051511185438),(1686,71938244446040934288015515),(1687,7261719205697075494927780381245470),(1688,127004197232670),(1689,139100771729562),(1690,133605092581515),(1691,6752224486891466080280),(1692,19647258430254539801411598),(1693,103916131205270),(1694,139104932995265),(1695,1139547611231748280),(1696,1139544861982597307),(1697,963870386016215063),(1698,684626314707345437),(1699,7896044219949998620695),(1700,255032272593907155633241767950),(1701,9150620988537844391975),(1702,133605092442262),(1703,133606300901577),(1704,1504242962169978911),(1705,12322888959833321889823),(1706,11437373169657520111647),(1707,463045192032744552131226501151),(1708,9335016318900652875823),(1709,19647258430254539801444390),(1710,9150688575525725470932),(1711,7261929653990899269770839247339551),(1712,8191075032088930541703),(1713,11806425149670160719904),(1714,11806208974138932191257),(1715,842274297670189191),(1716,11437247068317056942099),(1718,138554573168781),(1719,16980533405),(1720,12550856861),(1721,134703195054263),(1722,1099011913835569335),(1723,1771099121151472033814),(1724,16241369184),(1725,8781523980780100255919),(1726,15975272211790069809183),(1727,122408351372412926619615298),(1728,139100771704989),(1729,67102541172092063523791005),(1730,123315045737123898500644930),(1731,1040432681274515591),(1732,7896048721899956518998),(1734,64684431138816591129526358),(1735,65288783485255803557019783),(1736,8191142586633432547473),(1737,1071953480082636939),(1738,7895909093815544946774),(1739,1288055334098952218),(1740,8191075032089131884683),(1741,53337727750049118955086436978370297888),(1742,8191228173170173534365),(1743,1135039055814991889),(1744,134156727500947),(1745,117570471175457090184601610),(1746,1121530463808970936),(1747,132507124736176),(1748,7895909072372517560347),(1749,132507124736170),(1750,139104395952245),(1751,5903674262249740066958),(1752,14362476630),(1753,133053121798198),(1755,1071953480082833423),(1756,102816082411559),(1757,963876433397727260),(1758,136905506881729),(1759,1085498367583789232),(1760,136902151209120),(1761,56524071293046436391026719),(1762,1292558934397468686),(1763,9335174027910940475545),(1764,14206428078128464511811598),(1765,1010195645752699359689353789506),(1766,16980516957),(1767,126456052375695),(1768,1860004240370647054),(1769,15237276345301798739990),(1770,18438295717155610491609110),(1771,139104530170013),(1772,11843075435739241242646),(1773,133055268962363),(1774,1139547611097522352),(1775,9335174019114847453337),(1776,1139547611231649980),(1777,139102986404025),(1779,136355683213432),(1781,9335174031209475358873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576197,get4 s2576197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c19281111715 0xd043ae829d05ba 0xbf449881e7125e 0x313203dc00500f6) (w 0xc6e14289030636 0xe4c21a83f514cd 0x203a497c4bf09ce 0x8341db8be10636)) (q (w 0x24bc6bc431b840a 0xb44102831b101a 0x2cf430b85f3119a 0x3fc382881500fe) (w 0xc0c14987610f4e 0xefc119868a8637 0xe546a9826109aa 0x34b4247468b841a))) (q (q (w 0xefc1fa823f050a 0xf8421a83b7101e 0x1f941ca868b17c2 0x24be382807f01fe) (w 0x120c4e3c341064d 0x24bc40684bf0aee 0x23344c786390cfa 0x1fc59e86170c32)) (q (w 0x1e9c40a8d790e0a 0x79c03d831b0ec2 0xc6e0da800503e2 0x23da497cbc71029) (w 0xb7408888b70682 0xc6c49782fd1262 0x1c32002c00500f6 0x33441f685b7054a)))) (q (q (q (w 0xc6e32382cc80f7 0x3fc22782e90dd9 0x191e3ee87b31066 0x131a376c23f1101) (w 0xa943a5833d011e 0x11e424986ed076e 0x1f62376c0ff0b6e 0x1bb62db86ed054a)) (q (w 0x16dc37682a50f5d 0x1403d81eb036a 0x1f7402d87b28ddb 0x124c0da86ed1667) (w 0xeda376c00508f2 0xfc418586110096 0x16dc152882e8c23 0x7ac37686470c22))) (q (q (w 0x1424981b500f6 0xa943b4407b8526 0x1ee03d876d0b6e 0x61e0c38183064d) (w 0x273413788fb193d 0x1a8c30e8b3d00ea 0x36cc24981b50972 0x108c09d84af1666)) (q (w 0x6d45a285b1088e 0xcbc23a81f70926 0x61c23c83270586 0x4ee00284b300f6) (w 0xeda308c6111bcd 0x1844419804b0416 0x15cc0da813b07e2 0x11d423c83270586))))) (q (q (q (q (w 0x14259807b030e 0x4ee2db876c8097 0xb0c2b9804b0ed2 0x1ec23a8479064e) (w 0x2502025c0050966 0x14025807b88f2 0x2a92308c29d0097 0x379c41946479a2a)) (q (w 0x11e41ed86468ddb 0x18440c3807b03ee 0x12c00284b3036a 0x7dc2c08d1487b7) (w 0x1d64308818700f6 0x12cc02583db0eda 0x271c590804b800a 0x12e002804b08f2))) (q (q (w 0x15cc6bc41879556 0x11d423c83270586 0x140258815030e 0xb9c0798970800b) (w 0x61e1dc84708097 0xf6e2d885af0846 0x20b22c0c0f31189 0x23c3aa461187d6)) (q (w 0x271e0478bbe8c8f 0x27364aa8b850e31 0x262e4aa898b0e39 0x10ac6a180f30e29) (w 0x2c862db872e954b 0x682599c5b70e55 0x2e160788b65811e 0x1e4a60ecb330e5d)))) (q (q (q (w 0x14b454347938b26 0x3366124825c991f 0x1a7c2d289750971 0x25d632f866310a2) (w 0x175a68ac52d1055 0xb7268ec3491ae6 0x124c36a4d6b85f2 0x175c2ed8d798af2)) (q (w 0x36d613d880e9b17 0x3400880131889 0x14b429887931626 0x2c4a622c5df000a) (w 0x32aa6f2c56f0702 0x31162ef8005188a 0x379e2ed8479064d 0x14c46f4cb130f25))) (q (q (w 0x146f6ccab0fca 0x284a622cc450bbe 0x377c3c94def995e 0x2ae42ec4ddf9646) (w 0x37c6254834b02ce 0x37ce3d88c170ed5 0x1eb451582e910b1 0x37d622783eb0ece)) (q (w 0x196c41b8a2b1425 0xcbc5c082e906ba 0x11e46fa85790bb2 0x1d9a6fac4b30292) (w 0x2e0417483eb138e 0x1d9a4e3c3270526 0x196c41b83eb182e 0x2e0460bc2e906ba)))))) (q (q (q (q (q (w 0xf7c6fa89c7065e 0xedc29689c78966 0xb444bd8d4a9bef 0x379c2ed829311c6) (w 0x22926fcc7b10fee 0x17cc6fc832f12a2 0x37cc04780ff0c2e 0x12cc2ef87b10ed6)) (q (w 0xba41a48d8a9be7 0x298c2d04d8b889e 0x8cc31e885104ba 0x12e419486a30d36) (w 0x175c24984790af2 0x23c1a485df0bb6 0x37cc2278d8b0eaa 0xedc0da8df7138e))) (q (q (w 0x156c2c14a638966 0x188c36586b709e2 0xe541f583e30706 0x308c21984b90822) (w 0x20dc42888cd0d32 0x2cf41f3844f0c2e 0x30ec3ed879f01fe 0x298c3e987cb0eb2)) (q (w 0x12cc1db85bf036a 0x188e2968de68707 0x203c32d835d065e 0x2cf4149827b106e) (w 0x23c07f89dd1246 0x1d843e887a711d2 0x6d462284b30706 0xe0e1db85df000a)))) (q (q (q (w 0x359a531c3c50a3d 0x22da622c3010222 0x14b435f4d6791e2 0x176c690811107d6) (w 0x2cb4498847902ea 0xc7453a852a9bf3 0x177c0ba8485063e 0x141a48df88a57)) (q (w 0xa7453a4dfb8bbe 0x37ee6fd83829bfb 0x1e4416e81370589 0xe0c6fd8349053a) (w 0xe0c17c85df000a 0xe0e19e88a4826f 0x2ae26fdc4b10ff9 0x12c46454ab9868e))) (q (q (w 0x37fe09b8dfb026e 0x38062d885891565 0x9840cf80510475 0x18b431e861d041a) (w 0x9c45cc86a3127e 0x2e0c25c826f04f6 0x1de43ff8e01088e 0xc1c0478809093a)) (q (w 0x1f3c3d2875f0e82 0x37ec49fc30b0962 0x6d46ff81eb03ca 0x2e72700c3b7026e) (w 0x12c46d84e038ce2 0x3ec1f186689c0b 0x67c0d0814b029a 0x196c22a845b106e))))) (q (q (q (q (w 0x1d0404789df13d6 0x20243af880711be 0x1ffc3bc87cf0f4a 0x1ccc701414b8fbe) (w 0x12c40a544558e8a 0x38140f581e51bf6 0xedc09b81b51c02 0x184e309865a88b7)) (q (w 0x12c4399c7e11bbd 0x184e30983609bf7 0x34346e5c3e31b95 0x1a7c0cf83e70972) (w 0x380632d8663106e 0x381629685df0aa9 0x200c3098e0784de 0x38261db808f07d6))) (q (q (w 0x382e24d84970ce5 0x382c6e5cdcb0971 0x67c1f380fb1a1a 0x198c41b869f0342) (w 0x3824197835d0cb6 0x237c3af8741011e 0x1ff43e787a5100e 0xedc3ef87ff0ef2)) (q (w 0x984324889481f7 0x38361f38e0a9c13 0x7946fd84b101f5 0x6d422d8dff03d6) (w 0x347c6c4445b826e 0x20241728ab29b13 0x12c422d81370e66 0x37ee09b8db085cb)))) (q (q (q (w 0x3d400b84bf0441 0xd7c0758e011366 0xcf41db808f0706 0x355a07ac2ab093a) (w 0x277c17189311b12 0x3d413882751b36 0x12742db88050556 0x1de43ff87df1012)) (q (w 0x372a07ac3b7100e 0x9642f886a307ce 0xce430982e305e2 0x97a12cc08f065e) (w 0x196c700885f0046 0x23c12c835f114a 0x9ec703880284b3 0x1f7c0da8259076e))) (q (q (w 0x7ac3a087790ffe 0xe0e1db81e50ebe 0x184c17885f11c19 0x184e047832f0672) (w 0x53401185ef1c15 0x67c12f83e7018a 0x229432d883710be 0x184e047861306be)) (q (w 0x1d7c07a83831ab2 0x37ec0f581e50e82 0x1de43fe87cf100e 0x116c0da87df0ffe) (w 0x4de1728137076e 0x4da172c29d1ad5 0x3fc1e541378962 0x1e9c38287bd0666))))))) (q (q (q (q (q (q (w 0xc3c4cf4383902a 0x16e43de445b8c32 0x2b3c18783ca933f 0x18642dc86390e22) (w 0x65460a80ff167a 0x355e2dc87b2959f 0xcd41c18c47159e 0x2b3e25987568707)) (q (w 0x2b3c6c4c4b31479 0x9726cdc1b50706 0xf2e13c83cb061e 0x1c343458a010e11) (w 0x263c31c867d0796 0x2cf430b86190b76 0x65460a85df01fe 0x1e9a6fdcb871b97))) (q (q (w 0x372e6318dfb1b96 0x366e6cd8335036a 0xedc6cd84b31959 0x12cc3b04dfb826e) (w 0xedc6cd8dfb1bff 0x20fc2694d9b826e 0xf3432d852889a7 0x127419e81a1106e)) (q (w 0x1f2439c80ff011e 0x1a22294c79d0eae 0x1a2c48588271b7e 0x263c31c867d105a) (w 0x1864137827b1062 0x22942dc85bb0c2e 0x177c07f808f167a 0x355c48d8a3d107f)))) (q (q (q (w 0x13dc44145298a52 0xb8c2f887c11c16 0x24ac4918207041a 0x81e3df87b70ee6) (w 0x355410689e90f81 0x1f0c103826f06ae 0x3fc1f3833907d6 0x20dc34c86170be6)) (q (w 0x285a103c08f167a 0x17c470584b90892 0x81c452827104ea 0x2cf41f388370d32) (w 0x1efc39c808f01fe 0x1e743ab87730f6e 0xc3c18686c6840f 0x263c2ef868a9107))) (q (q (w 0x186433e86390c2e 0x208250bc08f167a 0x37744144dfb97ea 0x9ec50b8dfb1402) (w 0x16ec44188a504de 0x1d9a50bc0ff011e 0x17326eec27b195e 0x280452687650976)) (q (w 0x16ec32d87690d5a 0x1cc41988ddd06be 0x2fd43d64a17942e 0xd7c6fdc26f04f6) (w 0x53c0cf88370cb6 0x1d5439b808f0662 0x6d42948207142e 0x38060f281eb076e))))) (q (q (q (q (w 0x1d0c50b8331107d 0x38043d387610f7a 0x7940f583b7036a 0x366e09b83351b36) (w 0xf2c38788831669 0x186441b86390cb6 0x65460a80ff167a 0xf2c5c387a68797)) (q (w 0xf2e19a81b518c6 0x318e2598d250de5 0x318a700c4b30ea9 0x366c09b83b70796) (w 0x113c17488aa8797 0x308c06786e098c7 0x9d442888cd0b4a 0x248c5df861704e2))) (q (q (w 0x23c22782e9167a 0x2d5a370c0ff0f8e 0x16e441b88330cb6 0x1b8448d808f167a) (w 0x381e5fa882a9847 0x9bc13d835d05d2 0x220c41b88a50cb6 0x1b84611808f167a)) (q (w 0x374c4a14c2381fe 0x1ef40478bbf1baa 0x250e07f8c2311d2 0x9c4611c5f11c15) (w 0xd741af84b905e2 0x67c41b865b0d32 0x23c198814f07ce 0x1e743d888e50e6e)))) (q (q (q (w 0x1ea43b887a10f4e 0x12e24a1c3351286 0x15e460b869f0bfe 0xd74461876d0cc6) (w 0xcc422782e913d6 0x1dac3b087550eae 0x7ac0f289430e62 0xedc0da8d9b0796)) (q (w 0x1f521e5c137066a 0x313a2ffca010d16 0x17fc3ec4c178796 0x30ec2dc85bb0fba) (w 0x18e430b898f0bbe 0x53c51586190cfa 0x1f5a2ffc7590f3e 0xe541f584f11b5a))) (q (q (w 0x124c24b86710d72 0x289425c83c90756 0x17fc3ed83f1089e 0x185c42887cb0fa6) (w 0x53c51588370d32 0x7943ac879f0e76 0x1f443da8c1703d6 0xcd41db81b50796)) (q (w 0x2cac3e243ab826e 0x4dc62343cb8b6e 0x144317823a87e3 0x18f430e8261033e) (w 0x3dc13886a3040a 0x2e0c25c82df01fa 0xf2c2238139098e 0xc040da849d067a)))))) (q (q (q (q (q (w 0xedc04787b70ee6 0x17fe22387928797 0x1a7c5408e0d0971 0x89c17a462f8bee) (w 0xd7c1b0825f0672 0x1f0217ac63b0cc6 0x3694274856f16ea 0x1ac62c28d3f0d62)) (q (w 0x30044b184f70981 0x81413082330d62 0x1e4c09c846d05be 0xbd4137827b0f86) (w 0x17fc317863b0d66 0x4c42ef83cb0f92 0xc042cd82c7036a 0x1ce43df87b70ee6))) (q (q (w 0x7943ab808f03d6 0x4dc19a83f1076e 0xc045b543cb8756 0x8d41998cd087e3) (w 0x65460a8301036a 0x2dd62dc87108d63 0x8d2358c6b104f2 0x8e260bc91b011e)) (q (w 0x226c3444d9b8996 0x20c46cd88271216 0x305c13d85b90b76 0x6d42ef86b103d6) (w 0xc22358c3b70602 0x8d42dd832f1bc2 0x32da6cdc195182a 0x261c1f885570b52)))) (q (q (q (w 0x7dc2548d9b04de 0x65418081b50bbe 0xeac1e586b1076e 0x11d42528de487e3) (w 0x24746f088ef0b0a 0x23c11a85bb065e 0xa8416e45a98602 0xc0441488ef0272)) (q (w 0x9bc13d85bb17ea 0x1ac41f881eb0b52 0xeac09b83b7036a 0x25a43b343f18796) (w 0x1da4254858507e6 0x16ec25981f70de6 0x1ac61e583f11b12 0x362435881e51bdd))) (q (q (w 0x20421e5c3cb07e2 0x8d42dd832f081a 0x6d438281f704f2 0x203a0fbc1950fca) (w 0x8d4137827b17ea 0x7dc0f587430662 0x6d404785b9102a 0x1ef41d58301076e)) (q (w 0xf2c6ff81370796 0x916296824483ef 0x254c32d83171ba1 0x187429343cb86be) (w 0x103643384b887e3 0xb7c705852781d6 0xb8c17882050be2 0xd7c1b0825f0672))))) (q (q (q (q (w 0x177c1ab89368673 0x113c047862f0db6 0xfc435146b184de 0x17c470583f18972) (w 0xce41388275173a 0x1ce431786630c76 0x23c1f38c4703d6 0x1dcc3db87bf089e)) (q (w 0x1b6e19a81b50f8e 0x116e22d8311033d 0x6d41e58195182a 0x1c4265bc195182a) (w 0x9e44c385b917ea 0x7dc36d8cb704de 0x261e09b83b70756 0xf2a65bc08f08b5))) (q (q (w 0x300265bccb7011e 0x23c188819f14f2 0xd5c3a68749089e 0x9ec137891b0662) (w 0x20cc68a855494f3 0x36262ef882b0b72 0x20dc34c8c230971 0x1d3c1f3814f033e)) (q (w 0x113c3fc881f0f06 0x366e5fa87489847 0x1a0c33883731599 0x16826e8cb99173a) (w 0xc62264c4c9098a 0x37440fe81ff029e 0xf9c6cd84970992 0x233434c84b90792)))) (q (q (q (w 0x185c41b865310a2 0x113c13d826f0c2a 0x67c0a78d9a8633 0x16e42dd8c230632) (w 0x9d453c808f1b12 0x32dc137827b04e2 0x6d436d898703d6 0xeac09b8335076e)) (q (w 0x221c538431983ee 0x1c14187831104ba 0x6d4198874303d6 0x23c0da83cb011e) (w 0x16e45fa88148c2b 0x1854137827b101e 0x4dc1db83190f7a 0x1d5c0f28c468633))) (q (q (w 0x2fc40ef8cac8c2b 0x2cc456346538632 0x21441f583e70ece 0x16ec32f849b092e) (w 0x16e41af88fb0eda 0x1d6c3b18331089e 0x7ac0f287310ed6 0xc6430a81b50ca6)) (q (w 0x7de09b833503ee 0x1db2329c4b30de5 0x7943b385b917ea 0x9bc13d82790ca6) (w 0x4dc1db861503ee 0x7de18c8dff0632 0x1f6418ccdeb11dd 0xc042dc85bb0fba)))))))) (q (q (q (q (q (q (q (w 0x7dc3da87cd0756 0x2cc43eb43ab826e 0x125c1f58ac70c2b 0x214434c84b90936) (w 0x16ec30b88370fba 0x1cec0a7819f0b72 0xf9c1f686fd03d6 0xeac3ed844f1876)) (q (w 0xcd41db81b5032a 0x1ed43e887cb0fa6 0x314a09bc13703ee 0x1f4409b875903ca) (w 0xb8c16f413783ee 0x7de12f8361040a 0x186441b86390cb6 0x4de25881368757))) (q (q (w 0x137a11ac1c90469 0xcfa26fc38106f6 0xf5c589465399b2 0x2ae40c681890b62) (w 0x1b6e0728307068e 0x3022443c06f0169 0x59c36d49878b92 0xf64299828c9573)) (q (w 0x23bc2368b13166e 0x14ce14e8a14851b 0x4f2563c1631b19 0xa746994b31856e) (w 0x59c00686da966f 0x1b7e1f686de97e3 0x2fc2604c6c7170d 0x4c36d4bf1826e)))) (q (q (q (w 0x1b6a36fc1670dbe 0x4dc5f886df0022 0xba45df46df82ce 0x2cf41748d0097e3) (w 0x113c1f686f90e22 0x322c0478c7d0392 0x1b7e6f883b70dbe 0x124c46d86c704ad)) (q (w 0x4400982930466 0xc9c194818d001a 0x177c1a380e50db6 0x1443054c238392) (w 0x3dc32d8837033e 0x254c452835f01fa 0x59c6114cd98392 0x308c3f086da9847))) (q (q (w 0x59c4a08167076e 0x4f422385268db7 0x502293c0e51996 0x11401f846f025e) (w 0xa8c24984a30a4e 0xd1c0728327031a 0x354a237c167032a 0x84c062860b00a6)) (q (w 0x19e4130819f0342 0x1a8c34c863d0c3a 0x2e646bf86290972 0x84e04781c9173a) (w 0x2e742db8d7f049d 0xba440e87811066 0x233432d824d06ba 0xf9c4528617106e))))) (q (q (q (q (w 0x23c0e480ff167a 0x1a8c0288876849f 0x35fc31684b90476 0x7245ce8b990426) (w 0x2242109c271011e 0x1032293c32714a2 0x2e741098d7f01fa 0x11ba109c08f0392)) (q (w 0x1b6c1db808f0392 0x59c4a081370dbe 0x8d60478234881b 0x10360b38b2f0819) (w 0x7241af833d19a5 0x127419e83cc88df 0x72437c86f101fe 0x1b6c13c846e8db7))) (q (q (w 0x3342237c8370cb6 0x11e40cf846f1646 0x1b6e0e4808f0292 0x7242378b3d170d) (w 0x30244a9446f811e 0x95a36fc08f0392 0x1b1c3c0cb230926 0x1b7c13c86f90e22)) (q (w 0xc9c19482930466 0x1b7e1db81c90bbe 0x7244a982331741 0xd24388481d865e) (w 0x1b6c36f881d04f2 0xc1c1db846f011e 0x602237c40d1916 0x16dc3a587af093a)))) (q (q (q (w 0x5242cd81c9168a 0x125c701825c8303 0xc942b082330936 0x2d1430683e71062) (w 0x1e0c40f88b301fe 0x2c8c3d9874f0ff2 0x5d424184790bbe 0x263c46685f302e6)) (q (w 0x1a6430c86390c2e 0x23c0a4819f106e 0x27bc2e545618392 0xd2418f87b301fe) (w 0x67c30b88cd0ac2 0x7241db808f0292 0x11bc20684830302 0x16dc24e874a8303))) (q (q (w 0x7242ef86c704ae 0xc9c1528db30526 0x115212bc3290466 0x93424e8499092a) (w 0x229430b88cd079a 0x72407f8b3d07ce 0xfc00a43cd811e 0x36841c0813d0486)) (q (w 0x2f0416182c1065a 0x1ebc26380eb056a 0xf3439b85b7093a 0x23c0e48257065e) (w 0x80c249805a84af 0x177c363878100b7 0x8cc19382930392 0x4446d42038652)))))) (q (q (q (q (q (w 0x1ecc6ef82a3001a 0x1eca101c3270406 0xd240e485df00b6 0x4dc0c082570406) (w 0xc1c237840d076e 0x16c399893e80b7 0x10341db81c9032a 0x1d3419e883280b7)) (q (w 0x6542ef820b049e 0x362c6f941818392 0xedc0c08df7138e 0x37dc4a841818392) (w 0x12e41058df50c26 0x1e8439b88e50f62 0x1a640c087a90ee2 0x177c0a4819f106e))) (q (q (w 0x6541db808f0392 0x271a101c05b081a 0x18ec6fb887d12a2 0x1ec4317820b0cc6) (w 0x1dc43d0873711ca 0x177c10181810f52 0x6541db808f0392 0x52a0c0c05b081a)) (q (w 0x65402d818101f6 0x16e20683b70392 0x29d416f802b1661 0x228c45940fb8222) (w 0x1a9c35f814b8b6e 0x17dc17a89d704f6 0x1b4432c86970986 0x120c0ba8485033e)))) (q (q (q (w 0x72409885df0292 0x370c0c0c931058e 0x4dc2cd830101f6 0x10341db808f0392) (w 0x3ec0c0420380b6 0x7240ca85df1756 0x1d344ef88328303 0x21840c082e30a8e)) (q (w 0x1a6432d81950bbe 0x7240a4819f106e 0x5cc2958df88303 0x23c09b818105f2) (w 0x7246e14181876e 0x16c1018181076e 0x60602d82f9081a 0x2022101c62f0cc5))) (q (q (w 0x5d46e1420b9566 0xc0449880fb1152 0x184c12c424f8392 0x93c4038d590392) (w 0x1f7c3ff87790e82 0x6043a0824f01ea 0xedc09b840d00b6 0x16e43e1405b8392)) (q (w 0x221c66640f5905a 0x16c20c0c015007e 0x333458980450b2a 0x93c25685d8849f) (w 0x95e183859306a6 0x1a9c12cc5bb1171 0x236c199883e879b 0x65400689c11166))))) (q (q (q (q (w 0x13f42d9440d8392 0x4f222acb130722 0x60400a803f005e 0x5940b0840d01ca) (w 0x16c19a81c90706 0x6061838137076e 0xe04008837d17d9 0x62a237c5df081b)) (q (w 0xfac07a418b81ca 0x93a24cc455092b 0x1262256c18b00de 0xc1c25684a70946) (w 0x72409b83830302 0x60602d846f076e 0x60412b81c91b95 0xcd41db813708de))) (q (q (w 0x11c0a3418180b6 0x2c4c22a838d01ce 0x11c0738d8e808f 0x11e1808b1308aa) (w 0x39e2ef828b0aa9 0x4f2127c301049d 0xb5c0a2438381ca 0xe4444d83bb142a)) (q (w 0x2c4c2d985b10b22 0xd4c02b44558602 0x4c1e6405781ca 0x6321e6c00d0022) (w 0x31ca237c0e506a6 0x16e437d4047808e 0x128e2dc88b28933 0x3400880131172)))) (q (q (q (w 0xb7c0158382895b 0x12b402344c78222 0xcbc072818c808f 0xf64073827d046a) (w 0xedc02384a70316 0xc0425684c7115a 0x1bc253818a808f 0x131c4568047049e)) (q (w 0x15a023c301095a 0x11c20684a904ae 0x16c09b85df0302 0xedc0ca8528808f) (w 0xbd202bc3350392 0x53c0cf85f71bf6 0x285c3d487710e6e 0x4c402b808f040e))) (q (q (w 0xcd40e483b7032a 0x15e023859b00b6 0xa84073c5b70f89 0x9bc2ab84f7142a) (w 0xcf41f582350f86 0xedc2ef87c90e72 0x27a411c41818602 0x16ec2dc882d1062)) (q (w 0x60460b83eb04de 0x60618081c9076e 0x62e6f484a516c1 0x1f0c0c5801119f5) (w 0x17fc31782f504f6 0x1edc3df8739011e 0x166c0e481310ee6 0x3742103c3b7058e))))))) (q (q (q (q (q (q (w 0x12e41f183e7092e 0x20dc22388cd0d32 0x1df40cf88ef0c2e 0x30c43a488291032) (w 0x93e13d81c9032a 0x16ec127840d0315 0x60410385a9011e 0x11c02b830101f6)) (q (w 0x7241db81370bbe 0x1e72023c05b066a 0x2d5a02bc1c90dc2 0x16e432d88331106) (w 0x7240478b3d106e 0xcd41db80571aae 0x62e6ec89708303 0x72404788831149))) (q (q (w 0x62c1ae420781fe 0x9ec70382e91baa 0x72407f820704de 0xfac56887ac8317) (w 0xedc02b84a90316 0xedc4a18181066a 0x25d41b040578392 0x187458781f68303)) (q (w 0x12e435186650c7a 0x7245c18cd90b92 0x12741f8418b811e 0x23c0e48213173a) (w 0x113c163818b04ea 0xce4329418b87ce 0x81e0e486650c7a 0xfac2ed852d0f85)))) (q (q (q (w 0x81c35184b90926 0x724197818105e2 0x23c3df87b70ee6 0x80c1af42078f92) (w 0xf9c227820719b2 0x1efc0c581c9011e 0xcfa101c7730f6e 0x1edc3b981c90d62)) (q (w 0x1f0c13a82710f7e 0x11ac2f6420784f6 0x3ac07e80f705be 0x18f430e819f0342) (w 0x13a420a85a08427 0x12e41f185570ce2 0x2e7410986a30dba 0xf9c22785df05c6))) (q (q (w 0x93e13781c9011e 0xd7432f8851126d 0x1f0c103824f849e 0x62c101826f04f6) (w 0x1edc3df87c7089e 0x62e0e485df0ee6 0x8d2101c1c908b5 0xedc047820305f2)) (q (w 0x16e47038832840f 0x81c1db827b04de 0xf2a103c3b70316 0x7241db808f0406) (w 0xf8c20a866a8407 0x16944b284b8846b 0x185c41b88510d32 0x1b2c2dd8311033e))))) (q (q (q (q (w 0x113c3c1881f0c42 0x15e442c819e84af 0x95c25485d90622 0xcbc53c833306ae) (w 0x9d4138844f0392 0x93c4164257811e 0x177c3c1881f0ff2 0x9ec137844f0392)) (q (w 0x10bc1ca84f0849f 0x382c24f8411082a 0x1a8c36e84b907c6 0x1a1410986b70d22) (w 0xb8c5ce861f0be2 0x9d4138827b089e 0x84e0e4808f07ce 0x1a7c31782350971))) (q (q (w 0x84c1ae88c30cc6 0x72404783e7089e 0x8d65fa877c8427 0x206217acbf50fd9) (w 0x8d417a821317ea 0x9ec12b85b9049e 0x62c103820304de 0x16c19a804700ae)) (q (w 0xae42d84047876e 0x15e234830119fe 0x361202dc3c70781 0xc5c0cf418b87ce) (w 0x11a101c3ab12a6 0x29d400a40478962 0x57c45b420791ee 0xbe450a421382c6)))) (q (q (q (w 0x143c2a84235853a 0x83440684f709c2 0x9ec168880f040a 0x204c45285f304de) (w 0x2cf45f886c70c2e 0xa4c04785df01fe 0x37c440a424f8466 0xca412787a7178e)) (q (w 0x59c3fe83b7064e 0x20344f488e8849f 0x196c407868b06ba 0x9ec4c786390cfa) (w 0x185c30c883704de 0x1e9c07f8b3d114a 0x93a12bc08f0bbe 0x203a127c047068e))) (q (q (w 0x2fc444282930c46 0xedc6f6881311d2 0x1e9c59e88370cb6 0x16dc3bf42f5808e) (w 0xbd400388150673 0xedc04781950f4e 0x359a003c0470e86 0x1c17c893101f6)) (q (w 0x2052003c047026e 0xd7447483390692 0x1e9c59e88370cb6 0x116207dc32f011e) (w 0x1d0c00380fb0692 0x11c3fe83b7049e 0x3ee4a282d0800f 0x59c1938df11555)))))) (q (q (q (q (q (w 0x1c0dd8743068e 0x177c6af4007808e 0x1e9c4418256849f 0xd6405281a284af) (w 0x179217ac311061e 0xd6c422865b0626 0x23bc6e38a408673 0xd5e3f282e311d2)) (q (w 0x9bc13d8b5b101d 0xbd41ab833906b3 0x95c0dd87430952 0x20442ef87a701fe) (w 0x23c2dc88150b76 0x9742968db484af 0x186425486390bb6 0xc3c198819f0e86))) (q (q (w 0x16e440a832f0622 0x3ac45242f5811e 0x177c1ac42038406 0x23c17a82028673) (w 0x80e2dc88150672 0xd4c25487910bb1 0x95c10181bb0e86 0x1c3de85b9102a)) (q (w 0x12c402383b70ffa 0x11e58889fc800f 0x80e259875d1571 0x196c35683071a5d) (w 0x2e0c19e844706be 0x834101873103aa 0x16dc69887690eca 0x12cc3ab87550eda)))) (q (q (q (w 0x1d9410689988407 0xca414982331a62 0x2e0c3988167064e 0x1d543b6876b089e) (w 0x80c259875f0eae 0x80e09b8007076e 0x60212bc10b1151 0x113c174873103aa)) (q (w 0x2d20c0c76b1be2 0x377c0c042f587ae 0x12cc700875f0eba 0x7743784181800e) (w 0xfac3e1433983aa 0x80c0c08ace86af 0x24641034181800e 0x12cc18089310eba))) (q (q (w 0x1cc40b38b2c8407 0x1db43b5844f1706 0x80e25982030ebe 0x35ac08881070d41) (w 0x81e59282ab0486 0xd6668e852d1425 0x1c25982030eba 0x12c40038181159e)) (q (w 0x80e18388f28303 0x1da21d5c5df1b4d 0x1d7458985b70406 0x1c1e5c76d0756) (w 0x83449a886c87b3 0x113c6988765072a 0xf641f8c76b05d2 0x1d543af85df0eda))))) (q (q (q (q (w 0x1c1db827b0ece 0x9bc3b38bf504de 0x1c1db818104f6 0x10361068cd687b3) (w 0x1166174844f0b4d 0x2e6222dc2a5064d 0x7544f5446b8cce 0x42c04a81a8893f)) (q (w 0xf62270c6bf098f 0x81c69543d98966 0x1c25987570eda 0x14b468e420787b2) (w 0x1d5c3ae87670a53 0xf6410384b304f6 0x12c400383b70302 0x2e0c1a387308303))) (q (q (w 0x1da41018447040f 0xf66003876d0b6e 0x1b34080804f0bd9 0xb3c6ad8d39018e) (w 0x3743b2820d112a 0x16944a7857f0ed2 0x196c32f88c110a2 0x1dac174844f06b6)) (q (w 0x1d4419783b707b2 0x1d7c3aa876d0eb6 0xf2c3b343d9800e 0x9bc00383b704f6) (w 0x9ec3b383f107b2 0x1d543b683d904de 0xedc2ef875f0eae 0x1d321e5c181000e)))) (q (q (q (w 0x12cc1e543d9979e 0xfc61f587488797 0x2b3a295c44f1155 0xf2c0c080070692) (w 0xd1c0c043cb8962 0x2e0c6b98b0a8a8f 0x1db43ae85470e62 0x151e00383cb0602)) (q (w 0x155c14e88bd05b5 0x151c137827b0ece 0x1c1db85df188a 0x151e25983cb0602) (w 0x1dac22782070ed9 0xb8c5d542078ebe 0x177c39881d513d6 0xd1c3b5844f0eda))) (q (q (w 0x1d7c10382790de6 0x1c1db85470966 0x6041a483cb0302 0x6062588007159e) (w 0x602103c159140d 0xf2e2598007147a 0xfac640852d0ecd 0x1cc22a3c5bb0ed2)) (q (w 0x176c24984a91562 0x113c1f587670a5a 0x9ec70287668aa3 0x151c3b5855104de) (w 0xc2c19a8007076e 0x151e25983cb0302 0x97c17180750519 0x1ad4332863d06b6))))))))) (q (q (q (q (q (q (q (q (w 0x12ec1068cad0b9a 0x1da406e8a4d0eca 0x1d7419787550b76 0x60418583350a8e) (w 0x1c1db83cb1bba 0xc643b440dd826e 0x1d7406e83010b76 0x37600381810796)) (q (w 0xd4c3988dcd1561 0xa3622783eb0ece 0x9bc13d8b5b0ecd 0x177c06e876b051a) (w 0xc2c19a8007076e 0x3761e585470302 0x3720c0c5df19e1 0x2fea06ec4b10966))) (q (q (w 0xa361c0801106fa 0x1e06e80071bfd 0x306427b85df008d 0x3765348c18808f) (w 0x1a2a1e5cd110c99 0x151e3ac85df1876 0x15462ef89631831 0x151a2b0c7cd1bd1)) (q (w 0x1a3431e867d10e6 0x27d42b045478d22 0xb8c6be45618bbe 0x13042e688ef0d6a) (w 0x113c3ed85610976 0x316c2a38433088e 0x10ac3ea820d0fa2 0x15863cf875901fe)))) (q (q (q (w 0x15842bfc4b10f9d 0x19f4439824e8ac3 0xb4407d864b0466 0x25fa127c0ff041a) (w 0x1134224824f019e 0x3fc62d8433086a 0x12c43e78c3b0a8e 0x1f4c2b087dd0b6e)) (q (w 0x12cc3ac87d10f96 0x1c3cf87d50f12 0x1f342588047019f 0x2ea023c0070fa2) (w 0x2ffc01582050206 0x1bf42ef821d09ce 0x1e241f0839307da 0x93e14982d08207))) (q (q (w 0xc92273c5890b5d 0x3743ee424f849e 0x11c25f87d90b6e 0x11e00380cf0fa2) (w 0xfac06ec6150b41 0x214446684310ab6 0x113c0de8b3d0c2e 0x37c43e7873b01fe)) (q (w 0x1f6c2dd87b50962 0xc2c1228c188a8f 0x1e2461d85470fb2 0x9163e8879f0eb2) (w 0x19f421983dd0205 0x185c30c88cd0c72 0x37c439d81bd1502 0x113c12287b50b7a))))) (q (q (q (q (w 0x12fc25887cf01fe 0x1dd42df85470fb2 0x1d643cf87d10f96 0x40e3ed87891876) (w 0x1f3465284f9152d 0x306425f8693097e 0x16dc2dc87d90f6a 0x4dc02381030fba)) (q (w 0x33c00384b30fa2 0x33e2598c3a808f 0x1f642dd82350f69 0x22d2081c007008e) (w 0x1ed468f8931169e 0xc6411ac7dd0b72 0x11c00383010f9a 0xf1445187d6848b))) (q (q (w 0x44408388b507d6 0x8cc2a843198bbe 0x3721eec63904c2 0xfd42b7857910c6) (w 0xf7436c868d085e 0xe5418c82df040a 0x1f5a06ec44f0faa 0x1a341f588731302)) (q (w 0xc663ea83950866 0x9bc1f58bf50fad 0x135435a863d04be 0xc6407582df040a) (w 0x1f541ca80dd0976 0x1f4417c8235089e 0x40c12280cf0fb6 0x15fc0038789008e)))) (q (q (q (w 0x6f439d40cf800e 0x40e1378d7681bb 0xc0406785891b49 0x115462b4235808e) (w 0xc046c385df13ea 0x14c415a85da848b 0x238c18082db1bd2 0x2c7a18cc7cd1136)) (q (w 0x15c122831909b2 0x327c3ee40578f9a 0x91411a8c18848b 0x4dc00387d100ae) (w 0x2a3202bc047019e 0x174c30b8aef119a 0x3ac0de85210342 0x1cec1e288f10486))) (q (q (w 0x24c46f888b51a42 0x16ec2db87b50fba 0x1f6406780471b0e 0x15c3ed87cf089e) (w 0x12cc61d87590fa2 0x1ed202bc0070f12 0xbe402b41378b76 0x22d202bc4b1008e)) (q (w 0x1ed449889f91936 0x361c31a87dd0b72 0x15c25f8047000e 0x16e43da4235819e) (w 0x18d43ee8d03048b 0x12fc0038047046a 0x22d2003c0cf00ae 0x6f439c404782c6)))))) (q (q (q (q (q (w 0x33e0a7819e80af 0x1bc211ac30315a9 0x287a18cc1bd038e 0x16e441943dd856a) (w 0x2e4c3b644558f8e 0x15461a08b4a8a8f 0xb262c682c90bb1 0x1bca2b0c1f10dd5)) (q (w 0x1d5a18cc3191796 0xfb45ba4591811e 0x8d42b08595988e 0x1c11a8c37000e) (w 0x16a656a80068b43 0x16862d485a10929 0x30da2e5c1bd13e1 0x13022d0c5a90b42))) (q (q (w 0x175c471858d12f6 0xa345fa83630bb6 0x16520c0c52d0302 0x1c2d0818103e2) (w 0x1c2d081f118e6 0x1ef40c08c34851b 0x16840f8828d1912 0x16e44184181800e)) (q (w 0x1f222d0c5bb051b 0x602073c5a101ce 0x15420c0c0070606 0x7b41b6455183e2) (w 0x146d841ed8686 0x16258834106d6 0x14b42eb82b91bcd 0x140038181068a)))) (q (q (q (w 0x1c0c085510bbe 0xa3a002c0070606 0xd041b5836903e2 0xc0c0028181000e) (w 0x6e43a14005800e 0x6066d487ba800f 0x8143288d770d41 0xb6c53a88f701d6)) (q (w 0x76c3eb41b985ba 0x70c38e45a98e52 0x76c38a45e58392 0x56c4a045ff8392) (w 0x70c0de87128c1b 0x1c540e787308c27 0xa240f946138c26 0x2ed230ac36b06d2))) (q (q (w 0x6046cb461f8d32 0x1f0c2dd88288303 0x6e2311c3eb0c43 0x9bc14e82dd19fa) (w 0xb2431181b986d2 0x954002834f0c2a 0x18be1ca88208c47 0x23c329c3eb107a)) (q (w 0x188e17b86228cb3 0x188a333c3eb108d 0x188e12a80050c26 0x97a342c45f0f8d) (w 0x1a2e31e861d150a 0xfb4387845f0ddd 0x34f46e686978972 0x1a8c12a8005051e))))) (q (q (q (q (w 0xd441b4836b03de 0x7bc1378c150d16 0xd4417b836b06d2 0xbdc1b5468b8c46) (w 0xd4434586b1836a 0x7bc656468b8c46 0x188c1a882f706d6 0x2e142bf46238d16)) (q (w 0x124c56887d68aff 0x1a6425c868b87d6 0x1c742f2857f106e 0x188c3ac8255000a) (w 0x1f6c17d8b6a8aff 0x1c742bf844708be 0x15fe12a80050c46 0x188e39181d90e05))) (q (q (w 0x351438981d90de1 0x15fe259857e8d6f 0x1b1e397845f1065 0x1db2342c6850e35) (w 0x24ca365c72f170a 0x6043af46d98962 0x365440441818962 0x18740c046db8962)) (q (w 0x60636d84b90d46 0x16e43ab8b850e35 0x604351861d0d96 0x1b2e12a80050db2) (w 0x126236dc49d0e99 0x33441b581ef07da 0x1b7e17b836b03de 0x1b8638d85bb0e55)))) (q (q (q (w 0xbdc36f86150929 0x6e230ac255000a 0x20220dcc61504aa 0x20ca30ac72f08a2) (w 0xbdc0dc46db8db6 0x1c0c68b875e8373 0x6e635881b88dbf 0x11c41c7853519e1)) (q (w 0x13646d284fb0876 0xb7450a8a770b5e 0x177c15a82c312f2 0xe3e0dc8255000a) (w 0x16843e4849d0e71 0x10ac09380d70ae6 0x1436c81810972 0xb7453a86cb04aa))) (q (q (w 0x6e41a682b50586 0xbdc0dc8341071e 0x6041a686128303 0x6060dc8255000a) (w 0x12e20dcc5b90f8d 0x76438a438f8cce 0x70c377443b838e 0x60221dc43b0de6)) (q (w 0x73c3a441818966 0x9143ee45a18e52 0x1b2e2bf81810d63 0x1cea36cc5b90fb9) (w 0x2e12375c49d1ae2 0x12c43e7845113a2 0x143ac85e50e3a 0x6043ee86eb04aa))))))) (q (q (q (q (q (q (w 0x60625986cb0afe 0x2d022bfc1ef1575 0x14544eb46cb86a2 0x244c0698b590dd7) (w 0xd540c08a388e67 0x1dfc52586588eff 0xd540c084510386 0x14dc2968cf08cb3)) (q (w 0x28e417b87868f03 0x20fe01789b2903b 0x292a422c08f1841 0x8e242cc3550302) (w 0xe45ee48779472 0xe3a43ec2df088a 0x524249819d10ca 0x15ca1c7c4910912))) (q (q (w 0x144c2444865857e 0xe6c2398af5174a 0x11142208bdd02ee 0x28e443282d31a9a) (w 0x219620185e11312 0x9541aa818110ed 0x307c17f886490ef 0xd540c0887710b2)) (q (w 0x1402432c6590262 0xbfc53b85af08ca 0x2e603680b89107 0x2192443ca390f0d) (w 0xd540c08255103a 0x28e452588829137 0x1a142dc86c69107 0x20b42db88289157)))) (q (q (q (w 0x216444d88bd87d6 0x23c62db88089137 0x11ca479c9cb0f85 0x11ce22084450766) (w 0x95450a82b91105 0x25ca441c3550302 0x124c50a8919869e 0x2d9441b86990972)) (q (w 0x33da49ac25501d6 0x97c2a485910b76 0x1a74479863d0d8a 0x9bc25c85250d46) (w 0xd3c66a84930bae 0x21f410282b91232 0x60449a82dd05be 0x307c17b888306aa))) (q (q (w 0x199c17f8b6a8d3b 0x70c098869d088e 0x219442c889b0cb2 0x7bc0c646598efe) (w 0x1a762dd882e8ccf 0xbdc432c2550a65 0x284a32cc6590efe 0x19641aa81811496)) (q (w 0x1c6c2dc872e8cb3 0x276244dc6591107 0x21646394919820e 0x24de2dc8610926b) (w 0x226c0f889471429 0x226e49a877f04aa 0x196444d82fd1105 0x196442c8ca69137))))) (q (q (q (q (w 0x31cc0f88ad4927f 0x216444d893f05fa 0x1a7634e87c690b3 0x954397881d1665) (w 0x216432c83550302 0xbf43bf8864903b 0x9723bfc859103a 0x524047881d912e)) (q (w 0xa7459d83270466 0x328c1b5826f036a 0xbdc3bf8859068a 0x21960f88adc8eff) (w 0x29fc299489785fa 0x1c5417e889710de 0x95432c88590efe 0x200a32cc3550302))) (q (q (w 0x1c423bfc72908a2 0x11443dd48599b3e 0x16e463448978e36 0x24fe0488bf29137) (w 0x6c24a1c11d1539 0x39a4a2cc770242 0x226c42c487790ee 0x226e0b78d4c90b3)) (q (w 0x342c2398a551749 0x5ac5b349478806 0x21de17b8876929f 0x342a4b1c0810e1d) (w 0x95413e49658962 0x25ce0868d3684fb 0x29ca4bac2c71549 0x14e46df497f8a76)))) (q (q (q (w 0x77e0ef8dae9303 0x36624ccc5df1925 0x12cc49f49c183c2 0x1a2629e8688927f) (w 0x9424e3c0d519f9 0x177c1cb42518a82 0x251625a8944872f 0x2aa2279c4c509e5)) (q (w 0x12d445349d992fa 0x27a60f189fa914f 0x300a4f5c53f1469 0x7a449a49f580c2) (w 0x45c00a49358cb2 0x27d400a49f9823a 0x6bc0d68b67005e 0x21dc49a817112fa))) (q (q (w 0x27f61aa81810cb2 0x27f2503c16d144d 0xd540c08255110e 0x2b92443c2f710ee) (w 0x21dc1aa8181126a 0x21de32c88870242 0x221e1a7828f19a9 0x24d44fec2f715a9)) (q (w 0x251c5ee493590ee 0x100c55749478806 0x287e0f48be0942f 0x1ef24fac00f13e9) (w 0x59c3574a358b76 0x28e417b8a148d5f 0x24d412a8815178e 0x29461ca8764947b)))))) (q (q (q (q (q (w 0x1d5a52ac3950f81 0x23c41e4a698b76 0x29de2dd86fa94e7 0x16ec38d4a798e1a) (w 0x2a3607889f0950b 0x22da552c37f0add 0xbdc56e4aa99382 0x1db40db874e9557)) (q (w 0xd9e1a68366955f 0x2042559c34101cd 0x9343ef4ab9946a 0x32743618862959f) (w 0x218e15480148d87 0x1eee3dd844f0f79 0x942572ccbf076d 0x2bbe10b8541123e))) (q (q (w 0xc6438280070ec1 0x1d1c0db8764800f 0x147629f851c8633 0xeda585c2851351) (w 0x113c4044b0f8a7e 0x16dc4164b11902a 0x2cbe0db8742965b 0xeda1f7c3ef0e11)) (q (w 0x122251eccbf147a 0x6dc3a54b318806 0xbdc5dd4b418e56 0x33541b2853296af) (w 0xd965558a3d068a 0x1afc299c3eb116d 0xd9665f8364947b 0xd941db89351571)))) (q (q (q (w 0x1c9211cc2f70472 0x16ec3e0436587d6 0x2d662dd87c29557 0x20ac401844f101d) (w 0x2dd62dd87c696c3 0x1a742278ddb0f75 0x1eec3e3469d9572 0x28e465f82389707)) (q (w 0x2e4e1548d268473 0x49c00980d31989 0xb6c1318324974b 0xf141c74263853a) (w 0x24c6c94bab8806 0x15cc2128472976b 0x101c5a882ad0236 0x2f2e179885296a3))) (q (q (w 0x1a9445a86bf134a 0x17942ff8758979f 0x2fc60ec86fc97c3 0x31c25f9c16916cd) (w 0x26925fdcc4b03ba 0x6bc0b68c5103b6 0x2fcc5f081b517f6 0x1c6a5f9c1b517c2)) (q (w 0x26ca5fdc7b503b6 0x281c0934bff8442 0xedc5ff8733179e 0x24cc11c85e10a7e) (w 0x2d9a399c495117a 0x76c45a4c0983c2 0x2ffc08b8a0712e6 0x31ca4b9cbe117e6))))) (q (q (q (q (w 0x268c2514a07927e 0x2fec5f081b5140e 0x8e439988bd12e6 0x2ff429a44a3997e) (w 0x5d41e282430a42 0x46c4d045358982 0x14d45e747338552 0x2ccc36348bd876e)) (q (w 0x8e439988bd08be 0x29b449248bd8946 0x22f40da8be10242 0x8e465f85e10e66) (w 0x2d3c5e747338946 0x117c5a789a4917b 0x14fc5a883b7117a 0x8e439985e112e6))) (q (q (w 0x246c58147338946 0x124c3ab87150eb2 0x2634244838f02ca 0x251c1e280eb0242) (w 0x2b842018b51179e 0xedc25180e70472 0x29ac492438f8e66 0x6d45f089a30242)) (q (w 0x32fc2518239071e 0x2ca21c7c7331156 0x14d45a344a38442 0x1cce08384a28a6b) (w 0x23b229ac38f0a6a 0x32fc29a48ab83ca 0x170c2e088fa8a6b 0x2d3c4c48014917b)))) (q (q (q (w 0x14d42f0853f0e66 0x2644fb4535871e 0x23b629a80e68e67 0x1b0c2e385c511f5) (w 0x17162dc88bd0f82 0x9ec2e289370f91 0x14d411c83b70d62 0x1d5c4588cec8b8b)) (q (w 0x33bc3b645c78e72 0x7242e385b90e9e 0x1ac42e281b503aa 0x32fc11c838f0a6a) (w 0x171e4e086be8b8b 0x3d205cc0930171 0x26f22e2c5350b8a 0x111c2278335022a))) (q (q (w 0xe3c29a88ed0b8a 0x1cec0af8046871f 0x11e6288759037a 0x254a29ac34b1b05) (w 0xc9c2e2c233065e 0x2cdc1c746c3865a 0x22c64318326871f 0x22f60b4815b0da1)) (q (w 0x1afa476cbf706bd 0xe3c492c17502e6 0x2fc438e438f87d6 0x113c2208334926f) (w 0x3743ac4947888e 0x196c41b8d9681bb 0x2eac370497386be 0x1b8607581150e2a)))))))) (q (q (q (q (q (q (w 0x12e434c88d314b9 0xcd45b083f50926 0xf144c68491091a 0xe3c3e185bb1052) (w 0x380a4d1c3eb1042 0x25cc25c83e3092e 0xcc440c87ed0efa 0x23c0cf88370d32)) (q (w 0x1b844798bdc92e7 0x2ad41f3897316c2 0x23c0cf88370cb6 0x5943b387490662) (w 0xedc4d1814902de 0xfac3e182390fae 0x144c2f046e1871e 0x10242bb849112e7))) (q (q (w 0x1f0c2dd8829055a 0x14342ed49a38d7e 0xcc443a88c293ef 0x5842b987490af2) (w 0x36c4a385bb1052 0x1afc4d180d901a6 0x1f0c11c87d70dc2 0x171a1c7c3eb071e)) (q (w 0x1d24385876719c6 0x6d40ea81dd0392 0x8e41f587d7071e 0x171e12089fe871f) (w 0x32fc1c746e18a7e 0xff61fe8572871f 0xcb243ac11b1651 0x1cc24a3c23f0552)))) (q (q (q (w 0x3744d1c1d50392 0x27fe254848a81bb 0x281e3ea81c90ec9 0x57c535c1c90d41) (w 0x22d2536c0dd008e 0x14fc5da4a6b94d6 0xe3e1c783de9667 0x2cde0b4816d0dad)) (q (w 0x8fc291837d0029 0x3c6014b47928e 0x25f437b88b100ce 0x22c65be88b080cf) (w 0x29525a8c2b91761 0x1cea52accdd0b72 0x1a8a5bec7dd093a 0x36c2bb48499092))) (q (q (w 0x124c2444bab81b2 0x292c1c74bb187ea 0x2fc6047839c979f 0x2fce0ee81db0ddd) (w 0x11c0b681d51179 0x3740b18a6c808f 0x29b60ea86d0917b 0x2fde3da85bb0fb1)) (q (w 0xce439d81d30df9 0x2e614380b897fb 0x19c37b805f1125 0x300e08d8d4c80cf) (w 0x1c5216cc2bb05b1 0xff260bc7671796 0xdec21f43fd8b16 0x46c5ef443f86fe))))) (q (q (q (q (w 0x221413d866097bf 0x308e13d8548983f 0x2f4a03cc97500f1 0x47c54e497582e2) (w 0x2f4e6998780953b 0x2d2573c16f15cd 0x5b435f4c4580e6 0x35b428f416982d2)) (q (w 0x4fc15e814498d3 0x262e4c5879e828b 0x30ec3ea8d490f3d 0xbc2214c718eb2) (w 0x334440a4c8b8066 0x1c940df87609927 0x184440a41bf8876 0x16a61f585a88877))) (q (q (w 0x1ef264dc11f17b5 0xbbc5e84c9d87d6 0x3594077883a993f 0x1c940eb8704994b) (w 0x76c45b41d797e6 0x32b600285e097e7 0x223266ac3eb1029 0x6ec3b04cd78736)) (q (w 0x336606e87d10e86 0x672677c28704d5 0xa1c4c04cf79196 0x14b42ef818e9303) (w 0x33ee102803a831f 0x2a4e1988a9313e1 0x24de0eb89370fa1 0xd82444c8890fad)))) (q (q (q (w 0xb9c3d64cfd939a 0x8645d34cff8e52 0x24f625a893c974f 0x24f2680c287188d) (w 0x243c44e493d82b6 0x34464e089a49a17 0x5264ecc9d0f85 0x2d9268bc16302be)) (q (w 0xcbc5e14d1d81de 0x26c25e1c35d04de 0x108c43549b185d2 0x8343d6441d883a) (w 0x164412e486b9042 0x63c0024d2784f6 0x232e4658b649a57 0x2f0c1b04d2f81de))) (q (q (w 0x1d240ea880e9787 0x204c0e4876a9a63 0x1e9c0e487549a6f 0x34be1068d2e9a73) (w 0x7a463981e91911 0x2cfc0318b249913 0x20e641c8d6280c7 0x52592c32f1149)) (q (w 0x35161708c270236 0x352614e8c5f05b9 0xb5c00a802f04d9 0x9a41db4d578552) (w 0x2a961c08aa49ab3 0x1e66a180790ea9 0x3ea372c6e5085d 0x233c21a4d5b841a)))))) (q (q (q (q (q (w 0x1d945df87aa9abf 0x22ec4be4d679002 0x31346e782689177 0x35b603f81a0989b) (w 0x19ca6bec3eb1021 0x2faa22bc45708ba 0x30f222ec14f04fe 0x12c45ef4beb87da)) (q (w 0x29605281a097bf 0x360e004800f024d 0x105e20b80c10cd1 0x144011822717c9) (w 0x67c12f825d018a 0x89e30e863d0342 0x17ba334c53913cd 0x974062802300a2))) (q (q (w 0x217c5b2819f04be 0x2f72011c08f106e 0x6b2028c00b1226 0x13ca4f3c15b03c2) (w 0x89c1af44f38462 0x672113c66506c2 0x30607681330182 0x3b6332863d03ed)) (q (w 0x2ebc0d681570d4d 0x24435341f7840e 0x7dc3864207812a 0x1cac0ea874b03ba) (w 0x6d40e4876903b6 0x42c4e086a697cb 0x1d2c3868be5020a 0x7540ee87690e56)))) (q (q (q (w 0xc225f2c1c903b6 0x4143534d859382 0x2aec2a24d898216 0xd0c1a880e69b17) (w 0x1cac0ec870d1b16 0x1f640da8d851b12 0xd3c1464d8597ca 0x6bc0b687c51696)) (q (w 0x1cac3868d890122 0x36143a581cf03a6 0xa365f287d9036a 0xb1421286cb0b31) (w 0x33340a381670562 0x1bc1a687f30606 0xa405a874b030a 0x594353802f0222))) (q (q (w 0x1c3439587d901a6 0xc0c1b340b58e96 0x35443282b0828f 0x108c2548599058a) (w 0x333466586590cce 0x2c43cb80e5069a 0x1bc18181470506 0x2da20a3c74b0fe6)) (q (w 0x1d2c0a3816581ca 0x6f4395870d016a 0xa343b481c3038e 0x2d65f287d9036a) (w 0x39409e80b106cd 0x1c343a5830302ca 0x6b43b481c7037a 0x2d45f287d9036a))))) (q (q (q (q (w 0x6f45ae874a828f 0xc220b2cbe50fb2 0x5ac103418583ee 0x6143a581d30e1a) (w 0x51c0b287690362 0x6c20a3c0b5036a 0x1d2c0d68157040e 0x7640e787690e1a)) (q (w 0x2d40a3872b0386 0x5b45c740b5836a 0x2d605a8810828f 0x20420b2cd7d1051) (w 0x259c4cd41858612 0x185c41b88510cb6 0x196c54c41f785e6 0x81e30b883710a2))) (q (q (w 0xa6a146c3c308c1 0x358a158c5830c8a 0x1e4c4174367867a 0x20442238bbd089e) (w 0xe5448b88228b07 0x234c0d0843300ea 0x166635186990c3a 0x191661c8d1b0e95)) (q (w 0x1cac5de80f10b32 0x191232cc23f1022 0x19162df80e7047e 0x20bc18089ef0b61) (w 0x201411f8447089e 0x13042e346678962 0x21fc4988be70d4e 0x277c3ec48658bbe)))) (q (w 0x1d2c43282e305fa 0x166433280eb1a36 0x196433386450d46 0x12cc11f88050ed2) (w 0xbf62df80e70962 0x322c23f18bd 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(2,14966702233),(3,86871888756769),(17,1022662087549966119252370128927),(18,117660227911766),(35,58035339139943329654644769),(37,26296534923593984359268377),(40,69521425950584441463292051),(43,6862891410292029530143),(45,22146539530),(49,1094478076094898315),(51,4908892826287560379854581924978822),(53,122406174417886809864421391),(59,1292624905967648790),(60,963870386419859479),(61,122610379088057),(82,14508844018487257410486286),(84,10552181672741024563231),(86,900817241850847366),(90,133055806062625),(92,8892118861434261217419),(94,7084342434813826048031),(96,708186330525489717430808944659),(102,34457485285851971472023562),(103,10551803340134145040398),(110,864778000343506977),(113,64383048328715367900954771),(115,16913416378),(118,1072111387911702669827462397966),(122,138554572750960),(125,16624574905800796888285198),(129,6530359092168536350742),(146,549710667370013839713662861458),(148,963870386419859607),(150,139103389196475),(155,105565599457344),(157,138549069242398),(162,972865490711134344),(163,102816283877515),(165,596759038360658491652330012787),(178,16242311282),(180,8855279415932480438384),(187,837756402579759239),(192,1004403328727646255),(194,16241524850),(195,1049458024551973016),(197,15053106169082507141186),(199,1139543211842592913),(205,255042247670697459528776204305),(220,136351925117048),(223,86871620321313),(235,83572547919905),(239,716158662683549838),(246,869297544232149145),(251,710654055225011278907630157849),(257,136905506881689),(259,710654055225011279457386168352),(261,138554707198038),(264,10846928735012546469894),(265,842259452384034912),(270,71939609680754869359984774),(275,71946493676246668789299004826024402958),(276,7302553858654636807934968194465862),(277,26296202859679909463449626),(282,139101174235289),(284,14899749047),(285,1342104577746755594),(290,105565599539264),(294,188022327369750),(295,93698687838172068329078806),(296,8523269561548874842287),(297,87971601760398),(299,64683398103131866398802006),(300,837749804301860979),(305,6936818046012461818031),(313,1121528264047132851),(315,16980476089),(318,1080969473349263407),(319,1445673074652561422),(320,16644964472),(326,1121515618656936130),(331,11437499272096421175318),(333,1378164162030886930),(335,101167352037523),(344,37481017459623293352304658),(356,1139544311354327223),(364,851280946833703062),(370,102816619372694),(378,8154384206473894936712),(382,599230383380864098267279663136),(388,133050571571297),(396,8486213928416270622745),(397,1589801458478759958),(410,14362820694),(411,7084252354570109820987),(412,702640713217089569),(415,307039355139028683867243692060),(427,131953878376506),(428,76471716269599640842412062),(434,10201473048),(435,96718677764131256539545629),(449,6789122481387425939592),(455,74962256289212361784475745),(459,67404772608979124358602918),(460,1040449725516693654),(462,138550948642846),(464,122606015725596),(465,122608969900166),(466,126457260597382),(467,126458200121478),(469,132506118103216),(475,1425454),(480,181424519471114),(485,1400667318371532822),(486,16241942714),(488,106115556950046),(489,133605160050886),(492,9150404801458388541468),(493,9187577548526832779416),(494,16309305533),(495,136355548954721),(498,15053052125886106107970),(503,126453501796454),(504,131951865110556),(508,1522279351851835410),(510,1139544310817661106),(517,1089988771796639890),(518,13208337187767973240879),(523,16617236399593237087901235419493253126),(526,69521425977623634031214786),(527,1121502422369714342),(531,1616840650576674838),(539,1121530463943147702),(540,9335174031209475530946),(541,16913399932),(543,122060287959235),(554,138555109621880),(555,123314123386405014953541657),(556,113643491624268673533354039),(557,133603280773274),(558,160950038533970314825782403086),(560,1121515618656944322),(561,977399330331181209),(565,13097638688033935319074),(567,9335043381186522202265),(569,74961592138866218084008086),(573,1139516821147566234),(586,138554572750945),(588,102264246083600),(591,4612122915974116999197),(592,139104530301141),(593,69520134534379144305860742),(598,16913031354),(606,23757471843),(608,16242229475),(609,124804368777350),(611,5903674260600472608903),(612,206716307021912),(617,31435871654537908059422734),(619,133606300901530),(623,130857454854339),(624,4868174493749455839422537333293168),(627,136905507012792),(631,117657945710681),(632,931039717331005828323848421448),(633,36271648864101102482980898),(634,2434166482744992868098160277864488),(641,9150670558927857172680),(643,102815746203675),(654,129757540114602),(656,133056746307754),(659,73449401725068866489630854),(660,1139543209896534199),(661,299610809352780439751368310816),(665,80273610948721),(666,76472749318795165126877341),(674,133057014022241),(675,1134993977985957921),(680,106115422691473),(687,93696068076206599713513494),(688,1085473625417654417),(693,1121529912039489715),(702,13872496542212319518776),(703,1085473625686122641),(704,279800745413397015364444094489),(705,1139543754282836055),(712,837756396002205711),(714,138550948528225),(716,480518914951351891980999444170935688749078),(720,8855139800492855271457),(724,1080969473886527521),(725,160949132097932079029763121166),(734,224308694499386),(738,57128054056024804384047118),(739,130857051742347),(741,10551974491763392094230),(742,13208332681419566800943),(743,103373709511025554413051926),(744,139104530219195),(753,14351864145614343323654),(754,864774697848676383),(755,14647012050793696149510),(756,1747451633954258978),(757,282280554242609088729612304402),(758,14942159955973048975366),(759,15089733908562725388294),(760,1842027226129039394),(761,3449143),(762,31435871654542306642878486),(763,3514655),(764,9335174029561080250551),(765,87421577379936),(766,3350793),(767,711652310518341665),(768,139104530219191),(769,3449113),(770,3514649),(771,3547417),(772,3186971),(773,163425615864559321056148537350),(774,102816753639581),(775,12550791322),(776,138554572243041),(777,711654513232846881),(778,9298122867041077305433),(781,1121530462063755417),(782,3547423),(783,1855604549021794336),(784,133057014612080),(785,7895891089862395871265),(786,219910647988282),(787,87971601784979),(788,3186983),(790,3186987),(791,1080990361923018823),(792,222109671243834),(793,750248187656341085507639566350),(794,139104530260151),(796,3481903),(798,3547439),(799,3186995),(802,12550873263),(803,819741997224288271),(804,2548015),(807,3547447),(808,783706608773414958),(809,4868347786614170321116286121353230),(810,13872496542762075086873),(811,12987052816778924843040),(814,1071953479478657070),(816,1445681871819423758),(818,3547457),(820,136905372786864),(821,307039356319737415769300418588),(822,3285347),(823,2908499),(824,14942313105852063088706),(825,15052993570294320398402),(828,3383631),(829,2941263),(830,3481935),(831,3514703),(833,3187027),(834,9150422813660022513722),(836,1094502268303753416),(837,1139516265351323712),(839,3514711),(841,16175087821),(842,80273610948675),(843,106394622395774242019573792),(846,1117025762857664601),(847,3514721),(848,711649014735487006),(850,1035908187906162790),(851,1089951383434608754),(852,1612380482799722566),(854,3383655),(855,106115422896285),(856,138551351525440),(859,702645114417979425),(862,277330306866276256178097160226),(863,1080944184179867760),(865,463043377573595008880301309966),(866,3481969),(867,9298275989428407902297),(869,1139516820946133137),(870,1819518576525467666),(871,102816619552907),(872,702641815480746012),(874,36574286124867380446691360),(875,1116972981198831736),(876,138551350526011),(877,9298275991627162722397),(879,708166385832406592823859871770),(880,15168037003),(881,3579060201952221806617),(882,31435871780660690543067206),(883,87971601793166),(884,12550619182),(885,8966194095595055407275),(886,138555110080632),(890,34456821090471478885957638),(891,103366643761311),(907,136905507012824),(921,8191142586083274047633),(922,95665095450673),(927,11806208973589243494429),(937,136349643120727),(951,106114684551321),(955,1085498366912733360),(959,8855401009271242760281),(960,1139543212044009646),(963,8966153550553824026798),(966,1121529914053034185),(968,134705141104736),(969,139104932790425),(970,16980516913),(972,9335147008512400974026),(989,963872582959571002),(1011,7896026202252887867535),(1038,14508844018487257410519054),(1050,129755929600175),(1051,3383583),(1052,10588940040805330313248),(1053,1445673074652561430),(1054,26599578080260235488075790),(1055,8965959893569615552647),(1056,1117019159009239136),(1057,1117019161626460249),(1058,31133086873872682381991961),(1059,1117024659184681049),(1060,1589867979603378208),(1061,2941215),(1062,1292568830941724704),(1063,102816283074587),(1064,3449209),(1065,299615645461891771489036132384),(1066,1445722008624889912),(1067,36574286156377732283760672),(1068,1135039059976126561),(1069,139101174431920),(1070,8781690611216795689130),(1071,3383599),(1072,871585959133831136440144814112),(1073,7158178974346951868550),(1074,4908895301865296815255828198244466),(1075,1589788262728384526),(1076,4464580488031405129753),(1077,8855473083357954695207),(1078,36573843430029008950460454),(1079,1080950781651984414),(1080,19647110820272602343530518),(1081,3481959),(1082,968376736504135827),(1083,1135013221251162159),(1084,102816082608270),(1085,11142297321521979711530),(1086,69521425950599285541626006),(1087,828762948495417479),(1088,102816351076506),(1089,138550948593688),(1090,11806425149669892284448),(1091,9335133471322756464784),(1092,8855301932278463569979),(1093,121510599155912),(1094,8191322754810400415879),(1095,105563720646689),(1096,8965991420966902775942),(1097,968374535870169230),(1098,11437526296992653131814),(1099,7896044216647773003834),(1100,139104060145821),(1101,1094492917622554763),(1102,10551974489564368805902),(1103,16980517096),(1104,1139547611231568050),(1105,1139543212849643722),(1106,19647258394216945615552526),(1107,968361891486441614),(1108,963850593868234838),(1109,8191196629278802469009),(1110,106663165255814),(1111,851266649558089786),(1112,58639839069354977142194310),(1113,1134987379708313724),(1114,864771402066083904),(1115,80273610948704),(1116,837749804301860922),(1117,999906332143501468),(1118,58035339135439730027274273),(1119,14899970243),(1120,3383607),(1121,36574286084320138514333728),(1122,279794095952431733781381193750),(1123,19647073926779507122053142),(1124,2810167),(1125,16926990828142991851642902),(1126,3449175),(1127,2810143),(1128,1292581477405999126),(1129,3383639),(1130,3088727),(1131,10588822942266880737311),(1132,1292563332980850710),(1133,819735405792378934),(1134,2810191),(1135,9150548936445525671993),(1136,1040432131183337622),(1137,139103053611202),(1138,1117010367546597430),(1139,2892119),(1140,1116998272918749241),(1141,14315123807345938333762),(1142,19647258394225192691089440),(1143,1139547611231617208),(1144,138552827338838),(1145,1080982122230399088),(1146,1139516821147631770),(1147,103366643826827),(1148,8191196639724632793227),(1149,29319845722916825407553568),(1150,999901932284985486),(1151,122060220686486),(1152,824246153117778006),(1153,1085473625686343855),(1154,133606502359210),(1155,19647258394225192422604814),(1156,118208238706835),(1157,9298280537558256320614),(1158,1139547611231748312),(1159,2744607),(1160,9187528005075795230806),(1161,1035943925054292115),(1162,1044962120432017583),(1163,1040432130981970062),(1164,101167351931027),(1165,1134992872366907451),(1166,8929061886975671803965),(1167,130857387450534),(1168,13208413754460270542886),(1169,19647110820264355939139598),(1170,1080966725309087856),(1171,7563885732483294199948),(1172,8781492448984833335435),(1173,14508844000472858901004302),(1174,8486340030308973068315),(1175,138550747488352),(1176,842274297670213779),(1177,136353804386393),(1178,106115153797167),(1179,105563317993505),(1180,11806208971939372072977),(1181,8191070527389791625366),(1182,968376734893449369),(1183,87971601719435),(1184,12550873242),(1185,8191178615430451437703),(1186,7932924198398517723281),(1187,842273747377537171),(1188,247607956756593337525648572422),(1189,1693488165703065656),(1190,13872496542762679066649),(1191,999899733328912531),(1192,132507124990001),(1193,19647258394225192691040270),(1194,1116976274834137143),(1195,12550750362),(1196,999920077649698975),(1197,13208332681418425950255),(1198,130857051480203),(1199,96718529974000387191210001),(1200,1589837195895308344),(1201,1116971880478531599),(1202,133605160050823),(1204,139104597450972),(1205,7084261359569871495198),(1206,9335052415876587913410),(1207,999917328333758611),(1208,19647258430258388293386262),(1209,15235530955),(1210,8191228170421394473119),(1211,16980476124),(1212,12685074598),(1213,132506990731465),(1214,14899765402),(1215,1085463728873529489),(1216,1085494517279613073),(1217,684599925757370391),(1218,1139544860908855483),(1219,37783396393906147640672288),(1220,1990851),(1221,9150449851754151936057),(1222,133605092835482),(1223,3449191),(1224,999917328870465671),(1225,8191349782456284315798),(1226,105562780868672),(1227,131954281414720),(1228,8228076619823022727303),(1229,13872496542762007986201),(1230,87421510402190),(1231,12483272800),(1232,8486326530506415587462),(1233,711654509541597217),(1234,684627416971264024),(1235,151046518514938761147261861910),(1236,12953452704),(1237,12953477280),(1238,133605830877331),(1239,8191075032088930558091),(1240,1042418959786412277015595376678),(1241,1094477526070509718),(1242,136905573728361),(1243,1094477526070542490),(1244,1139543211440177346),(1245,16107421726),(1246,1094496769738989718),(1247,139103120760986),(1248,999886538987937931),(1249,12986944727638752886809),(1250,999917328870744214),(1251,103366643605651),(1252,282270278373142358882592571398),(1253,1080982122229792827),(1254,1116992773347090489),(1255,26599578134303431016529942),(1256,1292586425544015904),(1257,122059885224090),(1258,10551929440923711389721),(1259,1094498968359362743),(1260,999910181373714586),(1261,134156727935186),(1262,16926990841650492131688462),(1263,11806479192865420607517),(1264,103366643826847),(1265,1022428728394137754),(1266,1022432576684834975),(1267,8191196629279070929041),(1268,106113543676046),(1269,842269348726972551),(1270,7626978365444732549724533231452185),(1271,16443203754),(1272,10551803340134145040406),(1273,4464634531228745654297),(1274,73148203404926927041061003),(1275,1139535515060101308),(1276,873798943695364234),(1277,87971601817742),(1278,139101174423712),(1279,1139532765609566362),(1280,139104933011687),(1281,999917878962176135),(1282,869297544769020057),(1283,8486367051903113371681),(1284,1544765462205054998),(1285,102815746965565),(1286,1396214294534086678),(1287,1292563883072307222),(1288,16926990841650492131721238),(1289,131951999328286),(1290,1035929081647349934),(1291,1094496769671291015),(1292,61057026490673648194666635),(1293,26599578134303431016497166),(1294,1121530463943065810),(1295,869283249439776864),(1296,9335174027360312295618),(1297,26599578080260235488083990),(1298,26599578080272879938953242),(1299,1094477526070411403),(1300,136905506832567),(1301,10551929453568162258970),(1302,12987052816778924392473),(1303,1094490721619607746),(1304,13208413754460270772294),(1305,9335137990867450216649),(1306,12483190880),(1307,1139516820946149533),(1308,1892574),(1309,136905506963639),(1310,131951194357894),(1311,74962256325246109491986630),(1312,1139547611231781084),(1313,122060556353741),(1314,134706483708114),(1315,16309305554),(1316,846779546028187787),(1317,1974494),(1318,139104933011682),(1319,869298093987979421),(1320,1035914781552861214),(1321,63475173277808086433841299),(1322,1135033562417520711),(1323,999914579554689163),(1324,11437373169657520209951),(1325,1117025214578606280),(1326,1540287703315832914),(1327,36573843362462369485094944),(1328,869297544366383261),(1329,130857722790027),(1330,116561857282242),(1331,16309346514),(1332,102265185525790),(1333,58034269170230913495998497),(1334,47153494035810483368894497),(1335,36574286084320138514137113),(1336,1288047087694594065),(1337,26599578080268481892442137),(1338,101167352135815),(1339,102264246001680),(1340,133053390389264),(1341,188571210792974),(1342,2730433392477196206094),(1343,16175128798),(1344,8296213655892576140887563882962958),(1345,1022417731398590602),(1346,102264782872600),(1347,596759038729228549665967243296),(1348,1094475876803010707),(1349,1139540462862344379),(1350,86441406101644783734988825),(1351,5132056291677862923232846442594336),(1352,26599578134303431016529945),(1353,19647221536757595215470614),(1354,71938244396500788295458962),(1355,8892375605650314936494),(1357,849303339624973870246088081440),(1358,8191322730618527293575),(1359,9298240007917234913482),(1360,7626953570371634206016490371997718),(1361,710650429111635222223405711385),(1362,16376553667),(1363,122060555247643),(1364,67101249760372774411485280),(1365,126456320385126),(1366,1134992877668802653),(1367,9297870667660967288857),(1368,29319845722916825340444701),(1369,138554707026109),(1370,11806461196059701379097),(1371,8892402627248079315142),(1372,16241868896),(1373,1085473625686147217),(1374,1085498367919333575),(1375,7933018794883762348185),(1376,1085498367650832529),(1377,8191029988944757440598),(1378,133606502359242),(1379,7896048723000072126550),(1380,1360122824748253201),(1381,7261830577983853547571568783458310),(1382,103375628089503363965288518),(1383,188030850195478),(1384,16980517084),(1385,124832142809185222264086550),(1386,139101174431904),(1387,7564079388915934544008),(1388,139104396042441),(1389,9003105614086855344295),(1390,106115422945440),(1391,16980345037),(1392,1949911),(1393,1094492920508293259),(1394,1818670),(1395,122060555935883),(1396,122060556165259),(1397,1139543212715466946),(1398,1094477526137757862),(1399,1040432681274704047),(1400,12618099930801560543254),(1401,103366643826845),(1402,121509458231453),(1403,9298240007917235052746),(1404,139104597409985),(1405,139104395952316),(1406,1139543211641413819),(1407,1974431),(1408,1139547061341593814),(1409,4464548965583463874585),(1410,1121502422705299632),(1411,139104395731089),(1412,139104396001450),(1413,132504104591520),(1414,9335119975917305544858),(1415,1957934),(1416,1135024762164027481),(1417,1121515617918664857),(1418,1121502421899804825),(1419,10588976087196683132960),(1420,11806479192865622130720),(1421,1094496770006950035),(1422,1139540462862344349),(1423,139104932921527),(1424,138548666589208),(1425,139104932823227),(1426,57124143269711187126960142),(1427,1139543761531543739),(1428,842273746773524627),(1429,136905506881719),(1430,138554572169328),(1431,702614320642777113),(1432,1094496770007425226),(1433,96768768483467),(1434,11806461178467179749408),(1435,9150427321111833264248),(1436,10551785325185745502233),(1437,1139516821147631786),(1438,10551929453568162258958),(1439,1094478076094898330),(1440,8928926776787827171359),(1441,1121502422705299616),(1442,136905506832571),(1443,589327769908555775917138460806),(1444,87421443268750),(1445,106115489857689),(1446,1139516821147484313),(1447,133603213631627),(1448,16980345011),(1449,1121529913046376658),(1450,1094496768799236243),(1451,106115154313373),(1452,131953878524016),(1453,139104396099760),(1454,12953297049),(1455,70428415494743934782554306),(1456,1117024663345430617),(1457,1042470036902331519248535846944),(1458,1288055334098952214),(1459,8191178615430451511443),(1461,139104932790456),(1462,139104530170044),(1463,139104530301116),(1464,8191178615430451503246),(1465,9003105600339402604630),(1466,136351925076083),(1467,116009685147786),(1468,8191322730068435910791),(1469,1071986467243679883),(1470,9298023790046486437952),(1471,16107618358),(1472,131953609941046),(1473,1117010367815032890),(1474,10551929449170115747865),(1475,100065222598710),(1476,102816284008602),(1477,873792346357121158),(1478,8781519470032237764750),(1480,102266796220470),(1481,968376736571383955),(1482,1445681871819456526),(1483,123615100291544634567647238),(1484,14315123796898765725730),(1485,8781672607813335302286),(1486,14905419607257471377442),(1487,999914579554689183),(1488,103916399575194),(1489,139100771664029),(1490,529895163227535145601818878086),(1491,8781690607368437637255),(1492,103366643802266),(1493,133605830647955),(1494,8966158070648139251906),(1495,999886538719502471),(1496,122059347435603),(1497,122060556288147),(1498,1071953480082661515),(1499,133603280773290),(1500,1094478076094660755),(1501,106115221422237),(1502,1089954680358510679),(1503,26296202859679909463449614),(1504,136905506963643),(1505,6490960391267036498490452380942368),(1506,1855536378965327904),(1507,100617327452256),(1508,8006855301971831169081),(1509,299615645461891771488432029721),(1510,9335052415876453646490),(1511,9150621010532305518689),(1512,4827785482278861670450123736801302),(1513,9335137993063990149274),(1514,999918428382363802),(1515,6899906535768877908119),(1516,7932816107058786025568),(1517,873796744135131270),(1518,8486502191235264069766),(1519,1035946124077326470),(1520,864778000075071521),(1521,16309305559),(1523,1040432681274695830),(1524,64684099083895969310842941),(1525,8929021365024386195520),(1526,8781668103664690380938),(1527,968376734960574611),(1528,1135009371282333711),(1529,5387070839943407607833),(1530,16980517040),(1531,133053793386560),(1532,1445686270402904102),(1533,7084387477404552478753),(1534,864776900026572833),(1535,73450729886136376067539078),(1536,139104396050608),(1537,1094492919233200275),(1538,963870386017198219),(1539,67102135213099909569921110),(1540,67102135213101559642742929),(1541,1089992620221554834),(1542,1035927976296177703),(1543,1121528814340243657),(1544,100954161410866409458188302),(1545,12885827648),(1546,86871082655759),(1547,39880044870635198900265773264640671774),(1548,131954281029696),(1549,1035927977437028391),(1550,138554706690072),(1551,34154552733070276633559054),(1552,31133086873864435977625614),(1553,13577312604388730609711),(1554,16107700288),(1555,968374537145409671),(1556,10604126238),(1557,14362222678),(1558,131956831207521),(1559,16108011622),(1560,8855274911783164182555),(1561,1135039063466459306),(1562,16912220219),(1563,16912957536),(1564,12987070831177165439005),(1565,864777994169081871),(1566,8929021365024385925136),(1567,102816283967647),(1568,8191142586633432514695),(1569,8191142586633432539271),(1570,61661120461090940959932552),(1571,102264245854266),(1572,133605830893746),(1573,7084337941660231131200),(1574,72846562317888475188551850),(1575,12886081600),(1576,7084391984856363483200),(1577,105562780737600),(1578,999910180568653971),(1579,8781690634858845749382),(1580,1094505566838505638),(1581,1035945574924869696),(1582,1094505566905884838),(1583,12550873258),(1584,16175055023),(1585,299610809352780439751368302624),(1586,136355548954641),(1587,716157561896435770),(1588,9298240007915624022157),(1589,1085498367650685073),(1590,8191322730618527391891),(1591,73450730043779953600913542),(1592,4665429632826924035383116312084502),(1593,16107307105),(1594,139101174423728),(1595,7932924197847889485967),(1596,127558852591782),(1597,968383331963191431),(1598,136349106503777),(1599,10200743953),(1600,1139547611231781052),(1601,16175136944),(1602,106115422830752),(1603,1071980969685639343),(1604,131954348662943),(1605,999917878961627271),(1606,1966224),(1607,626470506440229363530265460768),(1608,8523413698176957669511),(1609,16912613500),(1610,1071953480082710663),(1611,43221496398194943306489878),(1612,1121530463741853880),(1613,7932973748439779303562),(1614,16107651130),(1615,4827785482278861670450123669446678),(1616,65289410570967669760229521),(1617,1139516821147680944),(1618,19647258425742143007178777),(1619,131951596675096),(1620,7490215850328657715346),(1621,139104932954299),(1622,15973335193),(1623,1139547611096924190),(1624,1139544859566686396),(1625,999920077649698973),(1626,139104597450940),(1627,2398342468351690014751),(1628,133606166700233),(1629,136905574211810),(1630,1071953480082833547),(1631,1818799),(1632,127004197142558),(1633,103366643630227),(1634,58639839069350577686372486),(1635,122056126210131),(1636,16443203759),(1637,7969822190145430036616),(1638,75263159416379038799962248),(1639,119311374590104),(1640,138548129792097),(1641,85771571437596),(1642,16912449649),(1643,8191322754810601742471),(1644,105563720744993),(1645,126453501706337),(1646,1135033558256771143),(1647,138552827920470),(1648,101167351849095),(1649,8191178615430451536019),(1650,7084252339176946802713),(1651,9150666055327894225062),(1652,15435964518),(1653,1949855),(1654,8191178615430451511449),(1655,8892402596457726746766),(1656,1071986468854382766),(1657,106115221414045),(1658,136904768463032),(1659,16926990787607296603275286),(1660,130302598029450),(1661,7305586271207541497895),(1662,96723215973969593341706272),(1663,8855256894083166642233),(1664,8892168410377218695226),(1665,1094498966815842487),(1666,133057014268018),(1667,103366643826731),(1668,873801694353686703),(1669,12359755408787904864270),(1670,123615100178952994481725446),(1671,999920077112828061),(1672,549693438037000790127145959448),(1673,122059885076619),(1674,1139547061072363632),(1675,873801142584434822),(1676,1085463728873414798),(1678,10551785333982039891993),(1679,1094477526137757831),(1680,102816686727318),(1681,842274297670328455),(1682,10603446289),(1683,747772004608661836083826647082),(1684,1040432681274720431),(1685,1139543211842412689),(1686,71938244446040934288015515),(1687,31131906138136776894832665),(1688,1080949679992610849),(1689,139100771729562),(1690,133605092581515),(1691,1116979577060073505),(1692,819741997962543137),(1693,103916131205270),(1694,139104932995265),(1695,1139547611231748280),(1696,1139544861982597307),(1697,963870386016215063),(1698,64986920965243517535568010),(1699,7896044219949998620695),(1700,102816619511958),(1701,9150620988537844391975),(1702,133605092442262),(1703,133606300901577),(1704,1504242962169978911),(1705,12322888959833321889823),(1706,11437373169657520111647),(1707,4827693862928374670001550256169098),(1708,1071953479747092526),(1709,31131869222130632009891854),(1710,9150688575525725470932),(1711,1292580927314640918),(1712,8191075032088930541703),(1713,11806425149670160719904),(1714,11806208974138932191257),(1715,4665484102188652763256395961466894),(1716,11437247068317056942099),(1717,100617260572822),(1718,1288047087694561297),(1719,16980533405),(1720,12550856861),(1721,134703195054263),(1722,1099011913835569335),(1723,1771099121151472033814),(1724,74054860457265503704383520),(1725,8781523980780100255919),(1726,16241279089),(1727,122408351372412926619615298),(1728,139100771704989),(1729,963857191877664907),(1731,1040432681274515591),(1736,8191142586633432547473),(1742,8191228173170173534365),(1745,117570471175457090184601610),(1746,1121530463808970936),(1749,132507124736170),(1750,139104395952245),(1755,1071953480082833423),(1756,102816082411559),(1757,963876433397727260),(1758,136905506881729),(1760,136902151209120),(1762,1292558934397468686),(1764,14206428078128464511811598),(1766,16980516957),(1767,126456052375695),(1769,15237276345301798739990),(1771,139104530170013),(1776,1139547611231649980),(1777,139102986404025),(1784,16980074653),(1790,102816686727303),(1792,122607760752670),(1794,139104395976880),(1796,299601136580997818180438376462),(1797,123314123386407213708361757),(1798,15052993577442286780445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcbc3ec826f192d 0xca423d8251122e 0x3ac2e381750982 0x21fc49888650d4e) (w 0x8fc2ef87f30c8a 0x19c22e3c4b30ed2 0xf9c4e1849b092e 0x1cac5de80f10b32)) (q (w 0x20143b4874b0b8e 0x12c42598ba30c62 0xbf441887f11036 0x7b217ec23f0616) (w 0x1cac3a587d9187a 0x70c0de81c9038e 0x12cc3b4881105fa 0xbf6568854483db))) (q (q (w 0x39c2a2c4a91022 0x124c581459983da 0xaec395882f0bb2 0x171e17c82fb057e) (w 0x24641ca86e30e55 0x266412886a71046 0xfb43868bb50b8e 0x1fcc63a87d9123a)) (q (w 0x204425888050bbe 0x16643a5814f01ce 0x7b425987690f8a 0x1d2c5588bea84a3) (w 0xbf413784930952 0x201440882510b06 0x7b43e280e70962 0x946469843083db)))) (q (q (q (w 0xcb217ec09718a5 0x251a154c2a901a6 0x239c219458382e6 0x171e04a89948b33) (w 0x22d20c0c1810fa1 0x149a318c11f0232 0x357c0d145279a2e 0x8ae0a7822a8cb3)) (q (w 0x16c4333c2bb0bb1 0x32bc3b547f18b26 0x219613683b69037 0x1e7a48ec3b90b5d) (w 0x262a4a3c71d01e6 0x7045c24967939a 0x26660a48a7c9317 0x1d0a54cc4790bc1))) (q (q (w 0x2ac63e887bd0e7e 0x32c2568cc5f0b61 0x7046524b6989f6 0x114c0788430971f) (w 0x213c0e089d497cb 0x704332861d06ba 0xb0c15a8572909f 0xd04131836897d7)) (q (w 0x1c4c0788d6c84c7 0x22a45638cc298a7 0x270445588a8992f 0x1d7a652c005175e) (w 0x73c0e187410c1a 0xdac18187230ffa 0x183619a81b50682 0x18343e781d50ff9))))) (q (q (q (q (w 0x42c1a38cc4995f 0x32940ad80990352 0x76c0e487230ebe 0x1f3c65787410ffa) (w 0x6d43f0860d066a 0x1f3c0e98dba8c1b 0x1ff4311870303ba 0xd0c194460d8c1a)) (q (w 0x32be0b383348c47 0x92426c84d033d 0x20dc5b14cb182ce 0x95c0d44b638c2e) (w 0x329404c8a4903be 0x2ea0d4c1eb02b6 0x124c22384b91092 0x6240368c9683bf))) (q (q (w 0xd1c0f58caf01ca 0x32bc4a04257804a 0x237c0ef4849804a 0x21246658a050f9e) (w 0x6340c483d7199a 0xd1c3fe860d0fc2 0xfc0f58caf004a 0xa6a0efc0e504ae)) (q (w 0xcfc31f85bf11e2 0xb3c12582250bd2 0x237c1b0835d059a 0x29c1b68ccd0f9e) (w 0x6340c483d70156 0x2fc07085f30cb6 0x2b1c0978617106e 0x1f84075802f0342)))) (q (q (q (w 0x1e9430687790ffe 0x1d7c0f581790616 0x1d401283470352 0x170c19f412f83be) (w 0xd742d3824b045e 0x1a6c332885106c2 0x1f3c25c86d50d46 0xc0c22382e3100e)) (q (w 0x29c09f813d199a 0x6340c4849307ae 0x18343bc87ff0fc2 0x1ff40f581790616) (w 0x4bc0ef8025068e 0x1f92053ccb101ca 0xaec67a412f87d6 0x5e60538722827f))) (q (q (w 0x2e520d4c30509cd 0x77e13d8885011e 0xf7419384830aed 0x373c1334225854a) (w 0x120c2b9425784d2 0x8fc15289ef1712 0xb9c0bc433f804a 0x14fc5e141798e82)) (q (w 0xf0c41a43d7847e 0x27bc2eb44e78a62 0x8fc58448358692 0x8be11786bc9093) (w 0x277a2dacb130b69 0x18343e788df10aa 0x14b441a46bd8b36 0x9411f820b10ab)))))) (q (q (q (q (q (w 0x215a502cc2b1006 0x201c46f826f09d2 0x18342c985550a9e 0x14b42eb85790f9e) (w 0x941a48c2b1006 0x30ac40185370a9f 0x140d281f290af 0xa2469981831472)) (q (w 0x9dc1b58ca30572 0x215c1a28a8b1a82 0x200c50280250a5a 0x69610584c11856) (w 0xd7c1b0833d02f1 0x1b7a0bcc7a50c1a 0x1b7e306814902e2 0x350423f82b917a5))) (q (q (w 0x14b428d854f12ee 0x281461588030416 0x200a0d2c025034a 0x6960d28c2b0a6e) (w 0x15ca105c52d04ed 0x1634699898508fa 0x940d28857854a 0x30ac40185370a9e)) (q (w 0x12f433686408a9f 0xb3c26880c70536 0x2dcc320c20d0596 0x281635688c10ab2) (w 0x12fc4ed8693145d 0x190440044f989f2 0x13a42ac87e109f2 0x277c32d86ad1182)))) (q (q (q (w 0x1f3c404830b0c1a 0x1c8a27cc3470e82 0x1f3c27c82e7195a 0x200c2a781a50f4a) (w 0xd0412a80251856 0x30e43fe44f9804a 0x183446f85b1088e 0x3182517c54f1012)) (q (w 0x6946158803067e 0x200c29b84f9076e 0x30e219fc2c31856 0x1ff4499874112c2) (w 0x201c30681e703c6 0x214449985a689f3 0x25040a4819d0c2e 0x13e43af830300f2))) (q (q (w 0x18341b6836905c6 0x13a4012854f1012 0x196a27cc807067e 0x18344ef8961940a) (w 0x20240d2830b0f4a 0x1f3c27480250a9e 0x1c0c4b0895e940b 0x18345028741014e)) (q (w 0x940d2830b0f4a 0x1c0a4b0c7cf09d2 0x1d0433280a712be 0x18342d186bd0dba) (w 0x13a42a788090f4a 0x32c0aa40a78f9e 0x6740d082cd009a 0x168c36e861d0c9e))))) (q (q (q (q (w 0x277c5cc86090b86 0x1bd2065c35d19fa 0xb3c0aac04d0042 0x23040ce81a1059a) (w 0x350c065865b106e 0x18343ef87790ffe 0x6942ac830b0f4a 0x13a4012854f1012)) (q (w 0x32e46f87cf100e 0x1d0435e85791409 0x2024012832702b6 0xa9419f84e90a9e) (w 0x940d280cb0ebe 0x2582065c8df100e 0x32c0538579054a 0x237c4038025034a))) (q (q (w 0xedc29d8d7a814f 0x1f8427c80a70197 0xcfc0128c2b1006 0x19945cc836089f3) (w 0x190414d86b50c7e 0x83416782cb018e 0x11ae23584bc8b47 0x21cc32d84d106c2)) (q (w 0x1ffc2d1864b1182 0x834185860d0ef2 0x18261e18d0e8b47 0x2c4c00287410eee) (w 0x943f085b1145e 0x1a7c61588030a6e 0x10dc25d84d10d66 0x1c8c1aa820d04aa)))) (q (q (q (w 0x24442d182e305ce 0x6942ac84e909f2 0x168e01287a51856 0x168c3e7830506d1) (w 0x13e419f81a50b12 0x30ac40187e10196 0xc92065c33f004a 0x168e15284f9847e)) (q (w 0x8cc28f84870655 0x134435a863d04b6 0xa945e08b450976 0x24442d1878f041a) (w 0x13a401281a50f4a 0x152c2a6826f067e 0x121e61588030196 0x96c31d85f70dbd))) (q (q (w 0x12fc112454b841a 0x8cc2a5880114fe 0xa241528325064e 0x200c0d287a5014e) (w 0x9bc19f80251856 0xeda053c4870196 0x69419f80a70b46 0x29c43af40a7804a)) (q (w 0x2e240a4860d02e2 0xcbc1af865b106e 0x94152826f0c1a 0x1f3c1438703034a) (w 0x13e46158803050a 0x32e01281a5054a 0xcfe40084bf152d 0xc9419382330a96))))))) (q (q (q (q (q (q (w 0x1e941448341054a 0x946158803034a 0x32c3c7826f014e 0x30ac19f8802890f) (w 0xcfe06580a7034a 0x217c19f8d0710f5 0x1e9414581790cb6 0x9bc012854f1012)) (q (w 0x121c3e780cb0f1e 0x7c06389c889f3 0x1a7c51782cf0596 0x196c331804f1182) (w 0x1d040bc88ed120e 0xa2c19782c30576 0x1f7c3bc84f9068e 0x6942ac830b0c1a))) (q (q (w 0x9bc012854f1012 0xcfc10684870f9e 0xa94065878f0f4a 0x200a00fc025034a) (w 0x7c0538c2b1906 0x11242268672803f 0x196c36989ec804b 0x29e1f483e4809f)) (q (w 0x1e72065c22304d9 0x92c4a441798b76 0xd84060822d0032 0x122a0d2c1a1026a) (w 0xda2116c4891952 0x5d435f424b851e 0xcfe14e8d3a8517 0xcfc10a87ef1161)))) (q (q (q (w 0xb8219fc215124a 0xd7219fc33f053a 0x24c14841a5834a 0x2e921f2ccbd04da) (w 0xcfc0178875022e 0x8f402e832287d3 0x1fbc01783e9002a 0xaec19f82d305aa)) (q (w 0xbe419f82d510f2 0xb5641d835c85a7 0xa2a169c2d305b5 0xaa419682d3042a) (w 0x355a145c29d067e 0xb4e16b826d00ba 0x1afa145c23f0515 0x1ed216bc11b0246))) (q (q (w 0x1f42191c7c705d2 0x90c440433f8bca 0x9ec12d43e9828e 0x1bbc177870e889b) (w 0x98e17b8262890f 0x10cc21a840f07f1 0xd7c187887a881f 0x10d227cc6650c7a)) (q (w 0x53c3a5454b81fe 0x207418889528a9f 0x9fe13f835e8b47 0x20e2320c27b196d) (w 0x9ec2d1819f061e 0x1b7e15f836a8d7b 0x343a381c23f1a31 0x10c0a147778952))))) (q (q (q (q (w 0x1de60f58ca08087 0x1f0c3c7c3eb1571 0x15142dd88990a5a 0xb9c2d5454586a6) (w 0x1e964f785d88b57 0x20723ffc2b306d5 0xc940a488018466 0x20e40cf481d8d86)) (q (w 0x1b0c40e8149065e 0x2bc44cd46c384f6 0x2bf46bc8cb4903b 0x15742b289f29073) (w 0x21d627585f49077 0x32ac2c985310b69 0x198449c45b5860e 0x2cf203ec27900fa))) (q (q (w 0x24ba13cc0ff1abe 0x321a330c3b710ee 0x292c51e48778a7e 0x22662598b9e9103) (w 0x1d843fe8c210e49 0x70c53948b1901a 0x70c39348df872a 0xcfa483c765101a)) (q (w 0x1c943b089118382 0x3374539492f97c2 0x1db430a88090e5e 0x11443774949902a) (w 0x1d9c13d875892bf 0x2566259895892c3 0x1f723bfc77f101d 0x35424e4c82d04f6)))) (q (q (q (w 0x7ca487cb65121e 0x8fc28e49ed9be2 0x22dc49a86508a3b 0x29d416e88f7138e) (w 0xbdc1318341053a 0x194623a856e84c7 0x240c63a828318e5 0x148a47bc2f7069e)) (q (w 0x35aa481c38106fa 0x79c1b749ef8542 0x28161f5877e93e7 0x16e440a82c91571) (w 0x20541a782630f7a 0xb2613187bd0b72 0x2fac2408b7b16ed 0x23dc0734a2f8bbe))) (q (q (w 0xb2413182dd0542 0x16e44134a4985ee 0x23dc42c4a718f82 0xa0c14282c904c6) (w 0x100409c818690b3 0x28a459581a90962 0x337a09cc26301ce 0x68441b869910c2)) (q (w 0x2ddc1348bb500ea 0xf745f58a2f0a1e 0x98c2ef83d101ce 0xda41a689790592) (w 0x3ac0d3885918ea 0x4e417b81b51492 0x12c442c8c751492 0x4e442c836e8273)))))) (q (q (q (q (q (w 0x13646ae413985ee 0xae42cb84c105b6 0x34f43c08cb50b1a 0x98c09c82f7069e) (w 0xedc49a87bd186a 0x13ca0c3c13904c6 0x3cc21941a7875a 0x92a1b7c4510593)) (q (w 0xbdc1a68b5703de 0xe401b89b2875b 0x13ce018883e87a3 0x54261837f13ad) (w 0x1baa41fc9c70b2f 0x2cfa375c2a901ae 0x216615582dd0576 0x2eac29f84db17fd))) (q (q (w 0x2c37582e110b2 0x5d435344db8556 0x1bae04786c28d4f 0x2212353c1730d4d) (w 0x23c11348f797f2 0x275e14e82da92f3 0x2f32517c8d315e1 0xef2524c38d07f6)) (q (w 0x18c41f4a738736 0x10242018126907f 0x1dcc3db860a94eb 0xc44026801902f6) (w 0x68406081350266 0x199430e860706ba 0x7044e784310d22 0x10042b9417b81e2)))) (q (q (q (w 0x27fc66c4a8b8b16 0x2a9e55383e0952f 0x253a55cc34b15e5 0x12c4598494f8966) (w 0x2bc629e8c5c958f 0x1bb2488c1311221 0x6dc5464af39a2a 0x246617c8918951b)) (q (w 0x2f7a598c1571811 0x15045d34b578016 0x25d6259897496e7 0x128a5bdc5371b55) (w 0xe2c66b44a38016 0x16ae0e085aa972b 0x2d7a03ec1c500f9 0x14fc5a3443f887e))) (q (q (w 0xe361c6841c968f 0x117220ec53b1899 0x1314117445d8376 0xb4e19082d2845f) (w 0x2e2033c16d00cd 0x14fc13440b983d6 0x166c5e74b5f847e 0x29262588a489733)) (q (w 0x17e21c4c3890719 0x5d44fa438d85f6 0x19e25980668bf3 0x2592028c11b00a1) (w 0x13459e49f588d2 0x30c1584b9f8c16 0x195409982cd0832 0x181c22980f305de))))) (q (q (q (q (w 0x234c36986910c9e 0x12cc0ae893a8187 0x196c22382508563 0x106654d843084a3) (w 0x24ee10684eb10d1 0x5ea5d2c44f0da9 0x25ac3aa417b88a6 0x1d64295876092d7)) (q (w 0x35540aa8a588a57 0x18743278b3d1456 0x2e9e1378db682ab 0x30da5dac2ef0da9) (w 0x8e25e0c3b7126a 0x10f40934187830e 0x139414f82df006e 0x97c2748841040a))) (q (q (w 0x186436286390a92 0x14943b0808f019e 0x175c0f481b504de 0xd3c44389fd18ea) (w 0x1d0c00282f70bbe 0x1ef43c8880f075a 0x98c09c83b7126a 0x24d43de8c350472)) (q (w 0x8e41318139076e 0xd3c5b64239830e 0xbde040870a853f 0xeb611c83411609) (w 0x32fa3c8c38d0471 0xd3c5b441398272 0x1e4411c8593163e 0x4e41db89350fca)))) (q (q (q (w 0xbfc1398a148f23 0x2f1c20f42738472 0xedc49a88150472 0x1e44330441f8f22) (w 0x2d0c1a687428cc3 0x6de11c81b5036e 0x35dc13783ad133d 0x45c3928761036e)) (q (w 0x198416e80eb020e 0x107c102821b116e 0xedc49a881504e6 0x4e43c8823905fe) (w 0x4e400482208273 0x4e611c82ff13ae 0x323409c82830759 0x2c141618c988273))) (q (q (w 0x323411c82ff0506 0x4e63c881391782 0x2bbc0dbc2831919 0x4e411c82ff083e) (w 0x86c10b8bc08437 0x61c13187910272 0x1db40f487108273 0x133a0c3c08f0102)) (q (w 0x1ef210dc6ad14aa 0x2cbc392423997f6 0x28b43b542638c26 0xbcc3e342738ec2) (w 0x3c04f42ff8e36 0x34dc3ed43ad8016 0x19864b5876a883f 0x20aa191c3230f39)))))))) (q (q (q (q (q (q (q (w 0x1e463d687d705d2 0x221e3b28c170ed5 0x1d9a49ac08f0ec1 0xcf43e4496b811e) (w 0x25c219ec91b0e72 0x7844a1491b85d2 0x12346058490933f 0x6fc5ae800693fb)) (q (w 0x5bc0b588b4942b 0xf2e1e582d0945b 0xbe448c887f0029 0x1eac07f876495df) (w 0x14c42528976960b 0x15140734b2f81ce 0x2d0e2b284308a8b 0x2882310c78f0c41))) (q (q (w 0x188429b852d181e 0x18860738b2f079a 0xe1431089b91219 0x1eca1c5c4fd0716) (w 0x1624310478f9722 0x29c452a86e49443 0x161455288e28dcb 0x4fc5008500965f)) (q (w 0x2db6597862096d3 0x1cd25c8c2b31141 0x1dfc4a38549197e 0x1a3c360842f086a) (w 0xe5426786b30d5a 0xc1c52684bb185e 0xcd41fa8dbd05f6 0x13a46a784fb1722)))) (q (q (q (w 0x13ee310890d11de 0x2ac22d4c5a90971 0x1d0c3e88725039a 0x234c33286990b52) (w 0x3cc39345a98d22 0x16a452e84310f56 0x6a458f8b9107ea 0xb8c52584930c42)) (q (w 0x11941dc833507b6 0x13ec2238cb908da 0x2db431085851496 0x12a43108c810a4a) (w 0x1f440e8870489f7 0x9da0e8cbfd0e86 0x23ba27dc4fb0ba6 0x13ec69f83b98772))) (q (q (w 0x1c4227dc62116da 0x12dc21944998932 0x207c2dc87be896f 0x12fc2678a708b53) (w 0x76c36c46c18976 0x2b8a39ac8830472 0x125461b477f878a 0x13ee27d8a4b121b)) (q (w 0x1882115c2930455 0x30dc1ab878d8f1a 0x16662cc89c2928f 0x220c6a38a550386) (w 0x251c223846d1972 0x188425883350926 0x13ec61b84b3073a 0x3fc16f878e928f))))) (q (q (q (q (w 0x1354219820501d6 0x12ec5388a55060e 0x234c356851b158a 0x12e41c8869907aa) (w 0x124c223842308e2 0x188425883350bbe 0x2bd439c81bd08ee 0xe7461b87b9128e)) (q (w 0x1e3a1eac4fb0966 0x12c419a80ff1452 0x108e259839d0c42 0xf561ea8a210b61) (w 0xcd444188970b31 0x12c424983d5060e 0x251c57a8739037a 0x12cc1ce8c370f72))) (q (q (w 0xf5627d84750846 0x1a2425f84f715ed 0x11dc4a383d514aa 0x13ec25883350bbe) (w 0xe2c1ab43d58c42 0x18841ea8b2f0f7a 0xf565c888ee8717 0xf545898b9107b5)) (q (w 0x12942c28aa50962 0xf5631084fb08ea 0x15cc211c2b307b5 0x13ec31084b108ea) (w 0x151c10d8bc488ef 0x2c4c2d784a709d2 0x124c2238477060e 0x16e425684b1066a)))) (q (q (q (w 0x12ec61b84b30716 0x18844ed8a710ca2 0x11de1ea84fb08ea 0x185410d81c31789) (w 0x16b418384e91106 0x12ec53884770b62 0xcd4249865113b6 0xe2c2dc86210962)) (q (w 0x30dc259839d08ea 0x18842c483d509f6 0x42c01381b08437 0x26d4372410b836a) (w 0x295421386c08717 0x1e3c21b80ff097e 0x12fc37243d58c42 0x28a451d83f50976))) (q (q (w 0x16bc1ce84e907aa 0xf5631085890966 0x13a428086c10d25 0x1a3443985af084f) (w 0x16245388a5514ba 0xf5424483f50c42 0x15aa21bc21b0786 0x10dc25f85711476)) (q (w 0x1224310858908da 0x11a419a830707aa 0x12b458983c3088e 0x162465d43d58436) (w 0xf542158cce886f 0x8a42fe86ba88ef 0x4d41f383ed007a 0x6a4171873507d6)))))) (q (q (q (q (q (w 0x13a4104820f0b5e 0x181c43986c109aa 0x3cc1b786910d1a 0x220c22385a90b36) (w 0x2eb452a8a710b12 0x11dc61b83d50856 0x188421b84bb095a 0xbec1fa838a807b)) (q (w 0x12ec01e878f1452 0x2eb42c48447086e 0x12b4215862108ee 0xcd41468ac6807b) (w 0x12b410d8621007a 0x34c2618576807b 0xf14220848b17b6 0x12c456384031406))) (q (q (w 0x30dc3c684948353 0x8a61c8820f807a 0x1884256897316a6 0x1004114428d8786) (w 0xf0c2568621051a 0xa3627486a88453 0x83c1c885871439 0xf41e182290902)) (q (w 0xe42107c621095a 0x21cc27b8401084e 0x52434680f5091e 0x3c4371843307d6) (w 0x114410784b3073a 0x12b401e81a9066a 0x1252114c6210436 0x188420083910d26)))) (q (q (q (w 0x1a3443986c1095a 0x8a424483f5085e 0xcd461b8451041e 0x86c256803d0352) (w 0x83e27488830c42 0x30dc10784fd0929 0x1ce42dc874e841f 0x188401e87168453)) (q (w 0x12fc21b420f841e 0xf5610c80148717 0xcd4107838b14a9 0x86c256803d0352) (w 0x80c31041a98c42 0x2da201ec1a9007a 0x14b415d813f0772 0x86c01e8a411bc2))) (q (q (w 0xe54582403d8c42 0xf9209fc431085e 0x2d442b941a98482 0x62c25c420f8b1a) (w 0x1c54179876a8317 0xee668f8bfe8437 0x111c22789650669 0x1d40478d5887cb)) (q (w 0x114c02744018bbe 0x1d9c0dd8748809f 0x10de15f8666884f 0x31ba23bc1d51025) (w 0x37a240c00b0962 0x45e5448117057a 0x14fc1eb823f1205 0x13ee1828adc895b))))) (q (q (q (q (w 0x10c2280c0f91ad1 0x146e46988c10abe 0x1d843e8845d0f79 0xaec477445d8e86) (w 0x12fc5d5455f9bc2 0x1c940ea871c8b0f 0x7343a145998e26 0x1d46dc87b4839b)) (q (w 0x84026860a8b5f 0x67406082cf052e 0x1874303864f113a 0x15ec61c85a50dba) (w 0x1dd43e5889f0fba 0x17f6077891108be 0x227416782970b5d 0xa5e077861d0c9e))) (q (q (w 0x169c27485fd1831 0x117c14b86a30dba 0x1c744b3879f0fb6 0x16be44f8c18852f) (w 0x169c2bd84e90fba 0x15ee22f86dd129a 0x20c1d7c3af082d 0x4d409982cf0042)) (q (w 0x181c327889d033a 0x12e41e4857b0c3a 0x117c3ba87cb0fa6 0x1b32010c0ef1222) (w 0xb344a6857d00d6 0x193c428889d0182 0x1a8c34d861d0c0e 0x3bc14b83b70042)))) (q (q (q (w 0x117c3ba87cb1222 0x259c3cf87db0e3a 0x42408988b48043 0x310c0828b8a80d7) (w 0xa5e3998d9112fe 0x48442c8ba100cd 0x1f42033c8930062 0x12d452587d707e6)) (q (w 0x4845948c770dfa 0x17c03344179126 0x2e4a033c4171126 0xc403388b51282) (w 0x316a033c893082e 0xfac1f087d715b2 0x1f6c5a2803c882f 0x19e434c857b8cae))) (q (q (w 0x15da2bec42b082e 0x17322fec89113ca 0x105e3e784170cf6 0x1f5420b86311a99) (w 0x1e7c2bb84bb097e 0x1f7447182a7022e 0xefc2fe87b50b72 0x28b41db84090922)) (q (w 0x2540488099116a 0x12cc03a87cd189e 0x2bfc4cb41178fa2 0x292c4cb4417812a) (w 0x122c20488b5012a 0x188600484b3022e 0x1232318c53d18b1 0x199e2598061022e))))))) (q (q (q (q (q (q (w 0x22d420481170915 0x45e25986210cce 0x45e08b84171459 0x285a05ec26f0179) (w 0x124c2bd44178962 0x26cc01e457b8912 0x9e4227879f0fb6 0x142bd83f514ba)) (q (w 0x354c37183bf0e3a 0xfb437e8097076e 0x20dc466867d0d32 0x1d40cf86170c32) (w 0x1f3c08b8759005e 0x18c420b8c5b0faa 0x29722bdc0310066 0x19dc01283c114f6))) (q (q (w 0x1ed45cb815307c6 0x1f4c13c879f1366 0x12e2012c7750f96 0x187434c81a1085a) (w 0x124c1f086810cf2 0xfd4248848b077e 0x144f586fc885b 0x1f6c38e83ed007a)) (q (w 0x12310c44f08a2 0x188441e871d05fa 0x15ec0a48025085a 0x1d64017801700ea) (w 0x316c3ea87cf022e 0xc40198631082e 0x2a9c0d140258fa2 0x1a44346861d0cfa)))) (q (q (q (w 0x2c043ee42fd8866 0x1f442dc803d1832 0x3fc3cf89b30f6a 0x316c3e7844705fa) (w 0x29741fa820e85fb 0x157c3ed420f889e 0xfd42a5420f841e 0x1f3c2798cb30f3e)) (q (w 0x83c3ee8245082e 0x33643e887d50f9e 0x25c00282fd18b6 0x105c4978759111e) (w 0xbc01880330c62 0x83e012811700ea 0x12243cc8d0f0d61 0x19f41f08c19077e))) (q (q (w 0x33643e8820f0d1a 0x223c04b800518b6 0x18c420b8025125e 0x1d40188033022e) (w 0xf2c02986f4841f 0x3fc10683f50346 0x13cc0b3879f0922 0xf842dc83bf0f6a)) (q (w 0x1a44346861d0cfa 0x5c3e5855900ea 0x91217ec4170f9e 0x10b625487dd1366) (w 0x1e7c25bc0ff096d 0x12a43ee82fd085a 0x316c1db8005041e 0x223c66c892f012e))))) (q (q (q (q (w 0x105c3e780250fa2 0x18c43ea81170eb2 0x9601780310066 0xce02e81611169) (w 0x914107c8911711 0xbf601287cd0146 0x124403089ff0fba 0x10b60128033022e)) (q (w 0xedc10680bd04bd 0x1a4404980450c7a 0x9e421a888f125e 0x2f602a807501fe) (w 0x1e7c5e78a270079 0x1d640128c5b017a 0x27643e884cb0856 0xfd420488b500c2))) (q (q (w 0x45c0128033085a 0x53c02d8a7c8067 0x3f42f7867719b2 0x1f2c0a7865901ee) (w 0x16e39d87590eea 0x26dc3cf8cd904f1 0xfd462d805b0f6a 0x12402f80610922)) (q (w 0x10ac08b875900ea 0x15f202dc0330996 0x1f743e888e301ba 0x124424983bf05fa) (w 0x16c45a84090916 0x45c01287cd00ea 0x195c3ed405b8066 0x2ecc01e84930fa2)))) (q (q (q (w 0x29f441b83bf0d32 0x316c66c87b5019e 0x132c215875900ea 0x22d40b988b50e76) (w 0xcc02d814900ba 0x1b62019c117004a 0x5cc14387b517ea 0x22d4051809f1832)) (q (w 0x943e8811700ba 0xa1c5fa87dc80b7 0x306400286fd0b72 0x53c371871d07da) (w 0x10ac2658c5b0fa2 0x133c27485ae817b 0x19b430b84bd131e 0x1f742de86251502))) (q (q (w 0x132c62d87750f96 0x24c10740dd8856 0xfb438e86fd000a 0x1f3441b86991386) (w 0x216217ec7d1004a 0x2cf40d0879f01d6 0x37424e82fc885b 0x16c05e87b5085a)) (q (w 0x156403a873b19b2 0xcc3e881170eb2 0x1ed41a385268067 0x1f7205ec0250f9a) (w 0xcc05e85b91ade 0x102452289da8067 0x14f425f895d116a 0xce01280330faa)))))) (q (q (q (q (q (w 0x1f4422f8be10da9 0xf42bc87db12ce 0x83c601871d0ae6 0x28c45a806b17b6) (w 0x263424580610926 0x12c4201805b1a9a 0x1f3408b80330f9e 0xd0422d4025804a)) (q (w 0x16e1a08bb68067 0x5742598d6113f5 0x28e227842e80d7 0xe0a05ecbcb0e49) (w 0x13bc53740dd85f2 0xbf61c9836e822f 0x339a1c1c93f0da1 0x2e64111442d8432))) (q (q (w 0x170c1ae44f38056 0x6aa293c6a30cca 0x5660f081590122 0x78c2a5c4b518d9) (w 0x30cc02d84c083c7 0x8fc29f8b5f050a 0x1c9443488128af7 0x12c4525457d8f4e)) (q (w 0x8fc29f8c328b5f 0x19660e7874a8c43 0xacc12581e906d5 0x292125caff056a) (w 0x255c333c233011e 0x6d41b4826f0cef 0x1ebc3cb80ef06d6 0xacc15a824b0ed2)))) (q (q (q (w 0x113c61c467b8272 0x9bc07f86768d13 0x20a42d78369100a 0x1ebc0f8870d07e6) (w 0xdac05a87690272 0x19ec3958811000a 0xacc15a824b0f2e 0x2cc1c98cfa816b)) (q (w 0x1cac3718d77015e 0x4a440881f304de 0x6d400288051a86 0x1e5c64284b106d2) (w 0xacc15a824b0ed2 0x59c19081490272 0x208a059c0b50d4e 0x17cc168820d1472))) (q (q (w 0x1ebc0778b390c2e 0x7c40c241298272 0x1e5c1b581290e56 0xad412587690526) (w 0x59c3a581490566 0x283a059c0b3016a 0x2d60778b3905de 0x3412094c5af1009)) (q (w 0x154400285e10a6e 0x92e07f880483e7 0xc863b4834113c1 0x20421f9c6af1681) (w 0xfcc3b48a610cb2 0x154615e818887e7 0x4a21f9c3f30e55 0x2e141904129977a))))) (q (q (q (q (w 0x16bc35188050c3a 0x2bf441843218972 0x4a41908493093a 0xfcc0b2872b1022) (w 0x1d2c3cb80b303e6 0x1762059c0b30d5e 0x2c1c18441298dbe 0x2cc07383eb1052)) (q (w 0x7bc09440b39022 0x25a2094c4a906a2 0x261c418852d151e 0x32d441841ef8926) (w 0x2c0c2bc832f0b86 0xfac41481ef0daa 0x1cac0ed82f308be 0x19a20f7c0b30fb2))) (q (q (w 0x13dc63c82050206 0x237c41e88230726 0x1da422880f1011e 0x14dc57084b3100a) (w 0x1e5c1f588291496 0x1cac05987d903b6 0x2ce40881ef105e 0x2c2413782330149)) (q (w 0x113c219410397ea 0x1452541ef872a 0x2ce6be88290166 0x8c41d8859f09e9) (w 0x8c65d487c483e7 0x33ba190cbdb1711 0xd7c3ec43b18a76 0xfac143882887e7)))) (q (q (q (w 0xbc43c449d8612 0xbbc16744f5806a 0x9bc14283f289ef 0xb2622982c887e7) (w 0x6121f9c3f30165 0x20c40598bf5050e 0xc0416e41858b72 0x167e185803c88a7)) (q (w 0x7b4258824b0f5d 0x6140b2424b8166 0x2cc11f81658f8a 0x1966696860e830b) (w 0xcbc05987f307e6 0x2d446d2886087e7 0x3324143816708f2 0xfcc6848329064a))) (q (q (w 0x2cc3f983eb1052 0x153441443f38bbe 0x29f41f585b30802 0x20bc51283bf088e) (w 0x7bc1ca85230a3a 0x317c1f988230982 0x20dc466865b0d32 0x92c3d7819d0c2e)) (q (w 0x20442ef80b303da 0x12c44024185830a 0x1dba0b2c165030a 0x71c39587d9187a) (w 0x2cc0da81c30392 0xc545c487c4830b 0x1ebc2f982d10526 0x92c0d081ed0c2e))))))))) (q (q (q (q (q (q (q (q (w 0x9a41338075040a 0x5940a485df0166 0x20ba134c811030a 0x1f1401e8311166a) (w 0x20dc3d7823f0cb6 0x1d413281a1072e 0x6140b280b30fe6 0x246c41742659022)) (q (w 0x1f1401e8311062a 0x2cc0f68b5f0f5e 0x1dbc3ec826904ca 0x20440c2816503d6) (w 0x12a4073424b8496 0xaec0728941031a 0x5940f5824b0292 0x92e3868811030a))) (q (q (w 0x99c14980770341 0x2d7c11f8b8900ea 0x201457787af01fe 0x53c3e284b11252) (w 0x1fcc386824b0e96 0x5940a485df0166 0x20441f68811030a 0x204424e80b280ef)) (q (w 0x8c203bc0770497 0xcbc0a480b30622 0x33602680cc8463 0x20440c2823102c9) (w 0x2e2415a8d088463 0x52405987f301ce 0x92c408818502ca 0xd4c2a787c48497)))) (q (q (q (w 0x4a43ec42658692 0xc543a5804b0612 0x20145d487c5029e 0x2cc0f684b10f5e) (w 0x20440c281650292 0x8c412582650e56 0x1dc408818502ca 0x1de14289f28097)) (q (w 0x178402584b30ed1 0x85410b8b988097 0x2cc29f804a82cb 0x2ce1a082908097) (w 0x19a0c2c687081d 0x34a2033c13918a2 0x7b611f829d18be 0x2454630843d1b05))) (q (q (w 0x147c148854d05f2 0x85c13388e10272 0x18404985411a52 0x245c62588b5122e) (w 0x15cc5fb42318272 0x7b411880d7057e 0x8c64708d290272 0x1f4449788670cad)) (q (w 0x14643ed848f0926 0x34a42a08c5705f6 0x85c6a287cf01d6 0x22d408380d301ae) (w 0x1f3412089f90eb2 0x92e09c88e10462 0xa1c612426580ea 0x9ac125807f0dfa))))) (q (q (q (q (w 0x9044fc875904ca 0x150410b87cd0462 0x2fda118c8e10272 0x238411880370c62) (w 0xa840f682170272 0x4e43c481ed17ee 0x7b61508d28806f 0x4e4091811b1169)) (q (w 0x92e5cf819c8463 0x17fa132c6310095 0x2692134c7250966 0xc264e08a9d0a96) (w 0x34421cbcc0502b1 0x12a1f9c94319c6 0x17f4441440f949a 0x1cbc39085b70096))) (q (q (w 0x1ac4d280d713fe 0x6b40eb83f3072e 0x1c942ff815d036a 0xc241aa859904d2) (w 0x75c2ff859904d2 0x75e39281b506aa 0x75c38e81b50dbd 0x9a60eb871d069a)) (q (w 0xc2620189ab0ae5 0x75c38e81291839 0x1c740da82690612 0xfb4377426983ae) (w 0x9a639282690613 0x24fc54e89091349 0x12c413486130d6e 0x1c3a134c725036a)))) (q (q (q (w 0xdf443b439780fe 0xa140db43f38702 0x10f43228368887b 0x164c211443d868a) (w 0x10a406880e88847 0x34418282c481a3 0x108c1938dc10306 0x34659183450b26)) (q (w 0x1d9c3b5893b0ec9 0x93a074c7150eaa 0x372430b82330be6 0x2a620c1c20d0342) (w 0x317c4a089850a16 0xdac127c2bf04ee 0xfac43542c5868a 0x23c6bb88b10847))) (q (q (w 0x7a403c83b701d2 0x93c651826f051e 0x6d44998139003e 0x3a621e80d1058a) (w 0x203440784eb0af9 0x18ba127c813181a 0x3cc3d6442987d6 0x7a4184448f8e52)) (q (w 0xc26162813900f2 0x7c18480f3170d 0xb1409c807903d2 0xc244c187a68613) (w 0x10ca184c139003e 0xb3c326868f072a 0x20343d3872505de 0x24cc1db8813181a)))))) (q (q (q (q (q (w 0x10f409c801f01a2 0xbbc41c449d8612 0x206a28ec345104a 0x193c68e82cf05de) (w 0xe5421986910c3a 0xedc0da851d041a 0x34449982c501d2 0xc2421e8139003e)) (q (w 0xfb424340e9893a 0x10cc348864f059e 0xedc28ec20d072a 0x4e400f80d11266) (w 0x7a424e8309087a 0x7a466d82c501d2 0x3a624e82c501d2 0x127418481e90a39))) (q (q (w 0xb141db80e90e4e 0x4e400f80d11266 0x23c0c1451d887a 0x3a4393851d0e2a) (w 0xb141db81b5068a 0x1d52074c309087a 0x7c49983b711be 0x1c64068849d087a)) (q (w 0xc2609c80e90f56 0x3a418481e9170d 0x3a609c82c5093a 0xb160b88c5513f9) (w 0x1be409c83ed0f4d 0x82c1b443098272 0xfac3d6849d8512 0xd1409c83090f4e)))) (q (q (q (w 0x1c5434f82728613 0x9ce1678cf70c9a 0x124c139820519cd 0x9dc0a489850a1e) (w 0xb8c4a082bf18be 0x9ce29e81e9036a 0x199c19484790f49 0x9cc651826f1472)) (q (w 0x7a403c83b7068a 0x3440748309036a 0x7a44dd8139087a 0x9ce4f68345093a) (w 0x15e428d861f1309 0xae42888d40893b 0x278437b84b3058a 0x9ce1a2885704e6))) (q (q (w 0x13a425c85a71025 0x81427188510d32 0x33dc1c98617106e 0xb161318a251456) (w 0x1cc40e7849d0da9 0xb1438a876b0ec2 0x7c6f889e100f2 0xacc171830901d2)) (q (w 0x143c0a488570096 0x9dc62f89410a16 0x24cc15f89850926 0x9cc1b580d10272) (w 0x10f465640d1868a 0x7c464640e981a2 0x3441a2830306d6 0x12a068c0e90a6e))))) (q (q (q (q (w 0x12ec2b380e98aee 0x137c3f5427387ea 0xb16159836884ef 0x2daa184c8a10095) (w 0x32d4376443d88c2 0x183c18e8cc9054a 0x1b5c04b870f18ca 0xc76307805d01b2)) (q (w 0x7163ed81c504fd 0x1fdc1d680b31529 0xc74192860f0a7e 0x27459b40b3847e) (w 0x25c0b986d684ff 0x183c13f805d0166 0x1fdc1438d2c8167 0x2cc307823f0a7e))) (q (q (w 0x9bc14281c4893b 0x127438783ad152a 0x14fc3fb80750166 0xc74192832f0292) (w 0x183c13f876b047e 0x716240804a8167 0x9fe0458d0d1c19 0x3ac07889ef0e39)) (q (w 0x1ed218ec4b10f9e 0x53c37e8c190e06 0x9418e8a2307da 0x1f443e7873b18b6) (w 0xedc66c87590962 0x1f6a18ec181006e 0xc74223844f1656 0xc7625887d10f9e)))) (q (q (q (w 0x11443ed82030e39 0x1f441d6c447089e 0x1ed2240c4b10f9e 0x12760a4814f0c1e) (w 0x26044ed858f0721 0x1bf462d8c1907ea 0x12741f68a23139e 0x127625887cf0f9a)) (q (w 0x12e425f810316f9 0x1f5c46f86990faa 0x2d941f5871d106e 0x12741db80051876) (w 0xc743cf80ff0902 0x1cec3ac8cd90fa2 0x1f52081c4b10f9e 0x1f5c46f852f158a))) (q (q (w 0xedc00283eb0e3a 0x12c43e887cf0eb2 0x306414383aa863b 0xf0c18e83ed0dfa) (w 0x1f441d687d10206 0x1c72081c4b10f9e 0xa14646431d83ae 0xeb61418b148757)) (q (w 0x3ea240c5df10b9 0x3ee0fe81ff03f6 0x7fe3e18a310f81 0x12a24ec0931431) (w 0xd3c55944df920a 0x138e18281e906d6 0x24d2285c08f0eb9 0x13ec01e451b9426))))))) (q (q (q (q (q (q (w 0x344298843c8a3b 0xc1601e83051956 0x138c28dc08f0a35 0x16dc0c344e38512) (w 0x147412a828f1a7a 0x29e20c3c04b09c6 0x12cc0d781710102 0x32d2271cc1500ea)) (q (w 0x20e453c451d8af2 0x1bbc22f85b70e22 0x20437c8705090e 0xd8c0f3804b0272) (w 0xa3c4b184e3036a 0x61e0c38255182a 0x61c14481e90a35 0x79e201804a830f))) (q (q (w 0x12a150c2a10095 0xa9c02542a5854a 0xd8e2c4804a854f 0x12a201c58d0095) (w 0x15bc02544878ae2 0x146e2b9804a89c7 0x12a297c5750095 0x224402544bf897e)) (q (w 0x153e2b6804a8a9b 0x12a2b3c5690095 0x162c02545698b0a 0x102e2ac840a8adb) (w 0x12a204c4090095 0xaac0254407880e 0xabe157804a8557 0x12a156c2ad0095)))) (q (q (q (w 0x1564260456f931a 0x15c6523804a8983 0x12a2b9ca270095 0x2a2402545759366) (w 0x1286250804a8aef 0x12a1e9c3d30095 0x156459344398872 0x1616595804a8afb)) (q (w 0x12a2c4c7870095 0x2c6c025458b96aa 0x163e5f1804a8b1b 0x12a2cccbb90095) (w 0x340c02545b39892 0x17fe4b2804a8bfb 0x12a30fcd1f0095 0x2624025463195da))) (q (q (w 0x19de6ba804a8ccf 0x12a33dcb450095 0x135c02546879a6a 0x1a9e6a6804a89af) (w 0x14822e8c5d10095 0x18d402545218ab2 0x1806300804a8c6b 0x2bca354ca010095)) (q (w 0xf7402546bb8ab2 0x1b064ed804a87bb 0x12a073c55901cd 0x2b6c02546cd9136) (w 0x17e62ac85f88db3 0x12a36fcbff0095 0xff402546ed935a 0x1a762ac869c87fb))))) (q (q (q (q (w 0x12a37bcac70095 0x116c025406380c6 0x1bf64d8804a88b7 0x12a2b5c56b0095) (w 0x8940254703936e 0x1c36578804a844b 0x12a38bcb3f0095 0x1944025472b97d6)) (q (w 0x165e2cb804a8ca3 0x12a39ac8590095 0x27d4025474b907e 0x136e26d804a8ed3) (w 0x12a3b7ca8b0095 0xf44025478794ea 0x1e262ac89fc87a3 0x12a14fc29f0095))) (q (q (w 0x15642a2478d9bae 0xf961f2804a8a8b 0x12a3bfc77f0095 0x15641e643b98772) (w 0xce019804a879b 0x12a02dc05b0095 0x9402545878b0e 0x157e2af804a804b)) (q (w 0x12a107c20f0095 0x26f40254797969e 0x105e20b804a8f33 0x12a0f6c1ed0095) (w 0x80c02547a596de 0x1ebe4f7804a8407 0x12a081c1030095 0xe2c02547c594ce)))) (q (q (q (w 0x61e2ac81868097 0x249a1c5c8890f85 0x55c0e8455983d6 0x101c16080de8fb3) (w 0x37e08c82af0b32 0x2404d82410195 0xd94394409b8a7e 0xabe197851c8197)) (q (w 0x1522203c8d90345 0x2a7455441a7834e 0x15262588a388a3b 0x2ebc313893f11b5) (w 0x380438c86f90fd7 0x378c51b47f38eaa 0x7743d3480586a2 0xa0c4d448118f3e))) (q (q (w 0x1fae0da87ea9047 0x73c0e981bd0fe5 0x74e39b81b50f4e 0x1e7a3f9c1b51351) (w 0x74c3f58d3916ba 0x74c0da8bba8fd7 0x1be440888298606 0x72470047eb8fd6)) (q (w 0x1fac414879f0f4e 0x1d541a68a4e8fd7 0x74c0ed81c30f3e 0x622408c7eb0e32) (w 0xaf40ae89e90156 0x1be43aa834d19e6 0x7640e188110f3e 0x74c0da87a703b6)))))) (q (q (q (q (q (w 0x692055c7eb0e32 0x2c620e9c79f12ce 0x1fae055879f12ce 0x116a408c3c30ded) (w 0x11dc3a6445b8686 0x7543de44778fb6 0x2ada414c7b50e72 0xd3c65a482f957a)) (q (w 0x20c650a888e869f 0x340088a6b0fc9 0x20fe08988b69073 0x98a15ec2bd06d5) (w 0x215e2548263832a 0x152c4e08a9d1169 0x4645ec4859896a 0x7360ed81cc90bb))) (q (q (w 0xc740e68ce50fa1 0x1d82433c4a9039b 0x16ec39c48918c26 0x226e0e780d1112f) (w 0x226c54e89090da1 0x22440da893f0966 0x73c43388570952 0x219c0688a348da3)) (q (w 0x242445b489b8da2 0x228625a8a9d127e 0x22440da86d11136 0x2a12368c8570952) (w 0x219c368826901a2 0x1c940e587428da3 0x12a436886b70e0a 0x2d340de8a348da3)))) (q (q (q (w 0x6d45a68897036a 0x6d466c8b4d14d2 0x7543a348578da2 0x2652433c80d0faa) (w 0x171e2e388b50122 0x1a644dc8c390f65 0x2d941f588370f5a 0x2ac07584f50f0a)) (q (w 0x12c46598737088e 0x1e9c0f389590eaa 0x20462ff87a31022 0x21e43c2864714f9) (w 0x1d5440884450726 0x1bdc1df80ab12b2 0x264420b848b0292 0x1e3a408c4b103ce))) (q (q (w 0xf0c1f587ad1372 0x1e9c2ff86f70f46 0x109453248119022 0x11143cc851b0766) (w 0x204446d80d301b2 0x1e8c37b848b00ca 0x1e3a032c1e70962 0x6740758993094a)) (q (w 0x12c40a48aff0eaa 0x12e4351861d03ce 0x124c22380ab0f4e 0x1fac3d943b380ca) (w 0x1cdc37c84a91582 0x129605589f107da 0x118c2528ceb0ea9 0x1a9c4e980eb08c2))))) (q (q (q (q (w 0x12c43ce83b309ae 0x1a8c30e866503ce 0x2ac3d187a70972 0x14dc0328493088e) (w 0x2b040e943b396fe 0xfb40d0804d0df2 0x118c0758719033a 0xf3c26b86a708c2)) (q (w 0x1e843b887a908fe 0x1a8c303861d0cca 0x2ac3d187a70972 0x1d540328493088e) (w 0x74e5bf853719d6 0x1be43238cef0f09 0xfb40cf84171322 0x162c52b81490986))) (q (q (w 0x33ac3aa81d30ade 0x12c45bf85370766 0x1a8c30e858f03ce 0x111c05587a70972) (w 0x2dfa0e9c0650926 0x1e742dc87b3113e 0x17fc06988db1a26 0x163c25f843f0f32)) (q (w 0xece0f384b103a6 0x22c04285ef08ad 0x1a641f084b907c6 0xf3e30c88370cfa) (w 0x27c439b84a90f1d 0x2d943c2820f0f3a 0x1e843b887a9079e 0xe4c03284930156)))) (q (q (q (w 0x2fc1df83d301d6 0x4643aa81090e32 0x15bc1e2858f0986 0x12c43cc87a30766) (w 0x1963d381d30bfe 0x14b4250882f0721 0x1e120e9c4bf0d26 0xa24143879f196e)) (q (w 0xfb45fa86f904de 0x2ac1f587ad0f1e 0x9da107c7a70f3a 0x9de2ef83850a0a) (w 0x33444858c6b1059 0xf3e53688b48767 0x1c121e9c181006d 0xfcc68444a192be))) (q (q (w 0xcf419b87dc894b 0x135e25988fc866f 0x22da1b6c34306d9 0x23542d3450594d6) (w 0x1e160e487d68b17 0x1ed23f5cb111065 0x1c6a19bc337067a 0x121a19ec7570386)) (q (w 0xe4c26e83cb0526 0x16463443cb840a 0x496230812480b3 0x2a4a26ec0f309ed) (w 0x4d227bc1bb01fe 0xebe1e48133075e 0x21ba408c5791299 0x1a2425c876d1b9a)))))))) (q (q (q (q (q (q (w 0xbec6fe482f889e 0x225e161851a90df 0x70c3e58b5d0e3d 0xd342bf489b8392) (w 0x12922bfc3ed0dfe 0x12c456748b1868e 0x3bc6b2865b11a6 0xccc5fa87f891ab)) (q (w 0xa1c45887b711aa 0x15fc3e583ed0dfe 0xa1c1f686fe8667 0x235625887de9163) (w 0x23661bb837304f2 0x38457a81610319 0x8640f589810d2a 0x100413586ff0482))) (q (q (w 0x22c446c807500fe 0x1c7c44d853906e2 0x19a43fa426b8666 0x1bfc3328287166a) (w 0x9e4126807f0d22 0xcbc25887df01fe 0x226c2bf87cb04d6 0x9ae3f1837706e6)) (q (w 0xa1c4f88b5f0f6d 0x1fc34886ff0c3a 0x3fc13c824d00ea 0x6f446a837706e6) (w 0x9363f1826b0e7a 0x23c6a88d0b0e3d 0x1f8c126878b000a 0xd82126c37506e6)))) (q (q (q (w 0x292a135c2e90f2a 0xd04252424d849a 0x1d6c2598a7e84f3 0x16dc3fc424d849a) (w 0xa141b087ca8667 0x169c274855704de 0x1a4446986650da6 0xddc1b9844f085e)) (q (w 0x13a463586fe86e3 0x21cc1f084cf00fe 0x3fc567868d0cfa 0x1f7c1bc837506e6) (w 0x1fe2200c24d0fd2 0x21e444f87b70b72 0x133c102807509d2 0x21cc16783e1094b))) (q (q (w 0x1a44346864f0cfa 0xde41ba8373159e 0x135229cc24d0fd2 0x19f443983e1094a) (w 0xde41ba83730d1a 0x113c10187f4894b 0x129421784470fc6 0x3cc38f837306ee)) (q (w 0x9343f487df0a72 0x16ec29cc53715c2 0x1edc42483328aff 0x93429c84c10afe) (w 0x1fe43ca825a8667 0x96e3db85b90626 0x1d46a884d70eb5 0xdd41f0837506e6))))) (q (q (q (q (w 0xb3c07586b30cfe 0x18f432782cb04b6 0xdcc1bc84d50d6a 0x1fa4199878b041a) (w 0xfb43f1425b849a 0xb1c20e82870dfe 0x1d6a165c23f049a 0x1acc33f8d5119d6)) (q (w 0xb2c3c5820d09aa 0x1fa41bc837506e6 0x1fd2165c537049a 0x1d6a199c2e9007a) (w 0x2b8438f840100ee 0x1f2c01e87f505de 0x96c17185370666 0x2c1c37f40778596))) (q (q (w 0xdd41b983e10102 0xccc2dc87cb0ff2 0x83426a86b30cfe 0xb2c3db80770f16) (w 0x1fa41bc837304b6 0xfac3f14077849a 0x1de03b80818fda 0x28e1bb83730145)) (q (w 0x202126c3eb0fd9 0x5c439a425b8b5e 0xcce2598ae68597 0x2021bccaff0101) (w 0x3c448744019496 0xdcc3c580050e3e 0x129452e441d86ea 0x161402584470fd2)))) (q (q (q (w 0x1f7c03b87a106ee 0x100420e808104b6 0x1e8409c87cb0392 0xde43ad87e300ee) (w 0xdc2025c25b0fbe 0x12943f443718a76 0x2041b882e303da 0x96c3ef80a30392)) (q (w 0x1f2c3f183790eb6 0x20603b87a10272 0x19f40408d510f15 0xdd41b980a30d1a) (w 0xde43ad825b0fbe 0x12c3fa40818fc6 0x1d44fd404b8102 0x28e08682b08103))) (q (q (w 0x1fa425884a5159d 0x35220f6c7e3049a 0x1e842dd87b7047e 0x7b4075804b00ee) (w 0x12c420e87de83db 0x1f2c1bc875b0392 0x1f8c03b87a10272 0x1a520f6c1ed04b7)) (q (w 0x1e2c37084f50b06 0x3ac2dd87b7121e 0x1d6c0e4837506e6 0x1e8409c87cb06f2) (w 0x12c26087e300ee 0x1edc424824c86e3 0x12c2db87f90b76 0x3b413d87ec849b)))))) (q (q (q (q (q (w 0x35443408a4b06ef 0xdcc126878b011e 0xde43ad81c906ea 0x1dc3d081390f96) (w 0x7b402584c10fc6 0x2e9c0d041ed86e2 0x936332861d06c2 0x1d43f68cef0dfd)) (q (w 0xdcc1f083eb07da 0x141c1af437186ea 0x1d4137866514fa 0xdc443c82670d02) (w 0xdd41b98217047e 0x1f2c1bc875b0392 0x7b429e87e30272 0x1e8402585bb0f6e))) (q (q (w 0x3ac1bb404b80ee 0x243c0478a7f0d02 0x12c3c5825b1aa2 0xde43ad81c903da) (w 0x1f2c1ba83730fc6 0x12e03b87a10272 0xfcc5a381730029 0x28d203bc2150dc2)) (q (w 0x130403b81ed87d6 0x12c465f42158996 0x33644cc876084b7 0x25c04c8395168e) (w 0x1d41f58c8d0ffa 0x2b8443c8ba3077e 0x7b411f862110ee 0x150c29f86e1042a)))) (q (q (q (w 0x85609c84cb0982 0xdc640a80d10fa1 0x61210ec53d0439 0xd1c66141858bde) (w 0x109425585dc86e7 0xdde14587c286eb 0xb7c1af82d31415 0x20dc171865b05b6)) (q (w 0x1d4137819f109a 0xdc11f887904ce 0x14fc10b891f04aa 0x13d416c8324806f) (w 0x1b840ca809f053a 0x27e03b823f10f2 0x2d1c1bb81730a65 0x99c04f89eb050e))) (q (q (w 0x14fc2dd8077047e 0x8541bb409f8dc2 0x29f210acaab0b76 0xa1c1ca8a7700fe) (w 0xefc12d8555066a 0x2aac10a88a30a5a 0x14fc260809f01ce 0xb4e2968aea813f)) (q (w 0xb6629f8217123e 0x16ec16dc1ed06ed 0x27c01b80e705b2 0x18a43168000813f) (w 0x97c12482f10bd2 0x9ec69388851ac6 0x62c887bf0ee6 0xcbc4bd88e30bb5))))) (q (q (q (q (w 0x1f0c296895106be 0x20dc31c865b0002 0xf342c8819f0c32 0xf409b80e716ea) (w 0x4e416385bb032a 0x14f4265809f076e 0x27e66a8b2c8003 0x27a16fc1c31029)) (q (w 0xfc0a2409f8b6e 0x70417388ca828b 0xde62d7809e864b 0xf361218d230029) (w 0xe62200ca4b1391 0xe6602884050236 0xe261fd83890915 0x1b5425c855d0635))) (q (q (w 0xbbc07781c30637 0x10960b88b78883b 0x47c0d9c0950365 0x16dc64944a582e2) (w 0x51608981448957 0x141e08f81191165 0x7b625888fd03d9 0x23f40f68a4b0f85)) (q (w 0x7b603a84b10b76 0x96c2dd8591076d 0x20d229dc1ed0a73 0x12c42f085170a12) (w 0x7d2284c53b06f2 0x305462280b7030e 0x221a0c3c07300ea 0x8642604555811e)))) (q (w 0xfcc43c801510ee 0x22340fa8c448433 0xe441fd896c83eb 0x2e54020818687f7) (w 0x342be83fb182a 0x25bc10c83b703da 0x14ec284877700ea 0x1fdc4b106f2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69822329095762210667618330),(2,14966702233),(3,86871888756769),(15,14362787926),(16,614076294640189571752417296415),(17,1022662087549966119252370128927),(18,105562713768000),(25,106115422699634),(27,69822365989283343435554842),(30,2039994),(33,65289410679054060817121415),(35,58035339139943329654644769),(37,67),(39,1020135438932980290398430953497),(40,8486502191233452327059),(43,6862891410292029530143),(44,9298240007915623784587),(45,106115422830706),(49,846779546564911218),(50,118209714733110),(51,7932942225441410826304),(53,87971601817735),(59,1017916332405285031),(60,963870386419859479),(61,122610379088057),(62,2398328957002448101393),(64,87971601817615),(77,1035927981598695563),(79,16913399923),(81,100615985537177),(82,14508844018487257410486286),(83,1837530777085706306),(84,10552181672741024563231),(85,12214255649),(86,900817241850847366),(89,1116995523670302840),(90,36572035410387666330664985),(92,8892118859784725340299),(94,3083225875400515832252913238269984),(96,708186330525489717430808944659),(97,6957173539756478022558477596229657),(101,16107372568),(102,34457485285851971472023567),(103,10551803340134145040398),(104,139102583791803),(110,6752228993240006836360),(111,7932942212246935855218),(113,64383048328715367900954771),(115,16912957555),(116,124258908258418),(118,1072111387911702669827462397966),(122,138554572750960),(125,247723820377620494),(129,8228112634874803667008),(133,8191070525189627371553),(139,529884280459922632698105167897),(146,41376724596115210240353777746676220050),(148,139101174210705),(150,139103389196475),(151,1597553),(155,105565599457344),(156,1581239),(157,138549069242398),(159,103371643899066700337438802),(162,7969961801733610020999),(163,102816283877515),(165,596759038360658491652330012787),(170,8782565635006702168347319422156831),(172,8191070527389523124363),(178,8191178623677325320289),(180,8855279415932480438384),(187,837756402579759239),(188,102266796138550),(189,460550267830307604527801688089),(192,1004408282301333551),(193,3813556026193075980536481566605326),(194,56826809229922695329688857869463666694),(195,4138002795351070343392575988555791),(197,1010265462141132823407404531744),(199,1139543211842592913),(205,255042247670697459528776204305),(210,239478555724302879372056982676053456799775627191435274),(211,7464223873909382567510261006434338),(212,8855509117656760631435),(217,8191070525740255682695),(219,131954348794031),(220,136351925117048),(223,86871620321313),(226,1035946121862733938),(230,105563586494497),(232,105563586428961),(233,9335137999664616849522),(235,83567246057496),(239,34154552733070276901994527),(241,968380033428332691),(243,14430134386),(246,968361341126336527),(247,12618117938603604238358),(249,277330306792439746886575341625),(250,2475675393771781460822654431715435472330227847),(251,710654055225011278907630157849),(255,886437612163849164542370693178),(257,136903694426226),(259,710654055225011279457386168352),(261,16980517049),(263,102266795638815),(264,10846928735012546469894),(265,842259452384034912),(266,8855473085561743728755),(268,61057653761032549364220019),(269,9150296712868308394014),(270,8523413684433464967302),(274,124259780747378),(275,71946493676246668789299004826024402958),(276,138550948626460),(277,443208830377710789114013671453),(278,67103500501862538332569746),(279,33853797224871843596697634),(280,968374535333167168),(282,139101174235289),(284,864793393237540897),(285,1342104577746755594),(290,105565599539264),(293,3189124992620875076991142087282901425968005126),(294,8782872670736502354517274006904854),(295,614090803521047506708350033967),(296,1445774783236685846),(297,87971601760398),(299,8781686107067412504746),(300,837749804301860979),(301,1761455),(305,85772107784223),(306,127006881923186),(308,118207700803608),(309,96723400707105666021908512),(313,97863179329587),(315,1117024663950090342),(316,106115422879919),(318,1080969473349263407),(319,2028481148842748835565345238638607),(320,16644964472),(325,1080966727188471920),(326,1612416770911297606),(331,596754201476666822926271717521),(333,1378164162030886930),(335,139102986444914),(336,12282388594),(338,12550824050),(339,12013690994),(340,842273747041968275),(341,102816619585650),(342,100617327632498),(343,139104395108413),(344,87421711753366),(350,106115489857685),(354,106115490013360),(356,12618117929805699014681),(357,842273746303762546),(361,139104396042434),(362,19647258430245742634549270),(363,8855405529915917942896),(364,1139543212379529391),(365,8855274925528334622778),(367,1134975278033133593),(370,102816619372694),(378,8154384206473894936712),(379,1080943082922696719),(382,12618469216075332902937),(383,9150422813657874776121),(386,139104932610241),(388,1139547609016713330),(396,8486213928416270622745),(397,2454456317570733481672721473732630),(398,105563317084184),(400,58639802121807689665298566),(401,9150449853955188408377),(402,19647073922275907427573782),(409,14765252747),(410,14362820694),(411,1135012671697158205),(412,702640713217089569),(414,6862900447730471485473),(415,864774695634083871),(423,139104597450945),(427,131953878376506),(428,76471716269599640842412062),(433,16712114290),(434,10201473048),(435,96718677764131256539545629),(438,869297544232173725),(439,12618009843414642122777),(440,963873132916768832),(441,102814874550419),(442,9335115470120399896733),(443,1080964527627829306),(444,16913195123),(449,48362899551842422576168988),(452,1035949974516048026),(453,8855301948774091194429),(454,1139547611030405303),(455,74962256289212361784475745),(459,1116971880478400527),(460,8191322743263917719699),(462,138550948642846),(464,122606015725596),(465,122608969900166),(466,126457260597382),(467,126458200121478),(469,106114751783056),(470,9187347839653445312657),(471,25577393817150390941041997243886271631642970898438),(472,1085463728604979342),(473,623997044213541046413058424929),(475,1425454),(476,69520134538887693346193522),(480,181424519471114),(485,4949479931739378680936744920473622),(486,58639802162356030572650642),(487,58034195383254618657792033),(488,896319142465953906),(489,1040454122355482688),(490,8523269556599998529674),(491,96721223748140275230769184),(492,9150404801458388541468),(493,9187577548526832779416),(494,15168151666),(495,136355548954721),(498,6862796847897752903769),(500,102815008768139),(503,126453501796454),(504,131951865110556),(505,13087760559),(508,1522279351851835410),(509,7932775567514575724559),(510,1139528917520367730),(512,9298158917828328431663),(513,16980549746),(515,16624574865262352122691598),(516,14161174642),(517,963886882650996851),(518,13208337187767973240879),(519,139104932872306),(523,118207097659506),(524,42041297796418856933272514776873041942),(526,299616249703458676961934827545),(527,1116998271308333089),(529,8855473083356948062247),(530,8191322745461934243975),(531,8855148809891133005857),(532,1080990360916385863),(534,74962256325246109491781767),(539,16980345017),(540,9335174016915689980018),(541,16913399932),(542,9335174015815440154808),(543,8597218688323234226386),(550,11142342363015744405542),(553,1121496924475826326),(554,138555109621880),(555,123314123386405014953541657),(556,113643491624268673533354039),(557,869297542957056114),(558,475425195966071847431755145230),(560,1121515618656944322),(561,977399330331181209),(565,34458075653723773915750434),(567,9335043381186522202265),(569,74961592138866218084008086),(571,1116998271174115361),(573,1139516821147566234),(576,8523400165387843002538),(579,134155586650226),(583,8855256894083166822423),(586,138554572750945),(588,138550948528144),(590,61057211016662830317445259),(591,4612122915974116999197),(592,684626314170916880),(593,8486344547653704138899),(594,8191322745461934268551),(597,16912613491),(598,11806758476516061282336),(603,103366736637252748269854751),(606,23757471843),(607,15504007282),(608,15436898419),(609,124804368777350),(611,5903674260600472608903),(612,206716307021912),(617,31435871654537908059422734),(619,102815008735374),(621,1076463127560872050),(622,11437526309087280939033),(623,129757875617906),(624,4868174493749455839422537333293168),(625,134155586912370),(627,139101979762863),(631,117657945710681),(632,931039717331005828323848421448),(633,8486502164842085818465),(634,102816082485383),(635,26296534919090934823247901),(636,1072087206259336866963938205728),(637,136902151200928),(640,11437373171306787553299),(641,9150670558927857172680),(642,7084261373319203307553),(643,9298127374490807648380),(644,968385530382147599),(645,107212987293711),(653,134154512908402),(654,549710363109187390622621900896),(656,129755929460851),(659,13023964330318157512736),(660,1139543209896534199),(661,3894613869526935537662992150954014),(663,1099002567986659442),(665,80273610948721),(666,76472749318795165126877341),(668,968376185070182415),(669,968376184533311503),(674,12483534963),(675,1134993977985957921),(676,1892567),(677,968361891486474387),(678,7158178972145177116786),(679,124808731189362),(680,6936809025617322524812),(682,41210936217137444710276021427191939087),(684,61963241226527355190780044),(687,1139547609688113266),(688,1085473625417654417),(691,134705409843314),(692,139104933027954),(693,1121512317907263602),(694,139104664330354),(695,118211057238130),(696,15168323698),(697,842273745968128114),(698,842273746773524594),(699,828762947421626482),(701,9298194947179332100238),(702,1139532765274267763),(704,279800745413397015364444094489),(707,127003996086386),(708,8486344548204064129138),(709,1544801199621603384),(710,999920074092601458),(711,15168364658),(712,837756396002205711),(714,138550948528225),(715,6899906522572792053874),(716,846779544618819698),(719,2039867),(720,8855139800492855271457),(721,160950038534037874867708354574),(724,16912957541),(725,2398324453952106733582),(727,1974487),(729,124257230536818),(730,9335174025160617844889),(734,224308694499386),(738,57128054056024804384047118),(739,7084265876919166050368),(741,10551974491763392094230),(742,13208332681419566800943),(743,103373709511025554413051926),(744,139103389048946),(753,14351864145614343323654),(754,864774697848676383),(755,14647012050793696149510),(756,1747451633954258978),(757,282280554242609088729612304402),(758,14942159955973048975366),(759,15089733908562725388294),(760,1842027226129039394),(761,3449143),(762,31435871654542306642878486),(763,3514655),(764,8191318241861233107059),(765,87421577379936),(766,1017916332539568242),(767,118761685311602),(768,139103389016178),(769,3449113),(770,3514649),(771,3547417),(772,999920077314154653),(773,163425615864559321056148537350),(774,14362001441),(775,12550791322),(776,138554572243041),(777,711654513232846881),(778,9298122867041077305433),(781,1121530462063755417),(782,3547423),(783,842274297670066290),(784,1135039062660833455),(785,869297543829495962),(786,219910647988282),(787,87971601784979),(790,3186987),(791,1080990361923018823),(792,842274297670320242),(793,750248187656341085507639566350),(794,139103724560498),(796,3481903),(798,3547439),(799,3186995),(800,4169256927072885145631),(802,12550873263),(803,819741997224288271),(804,2548015),(807,3547447),(808,1099002568859426930),(809,4868347786614170321116286121353230),(810,13872496542762075086873),(811,12987052816778924843040),(812,8781523980229606236330),(814,1071953479478657070),(816,9150449851754554531870),(818,3547457),(819,1597554),(820,136905372786864),(821,307039356319737415769300418588),(822,3285347),(823,2908499),(824,14942313105852063088706),(825,15052993570294320398402),(827,1098993770350174322),(828,3383631),(829,136903292051570),(830,3481935),(833,3187027),(834,9150422813660022513722),(835,118208976740466),(836,106390084357094681826557981),(837,1139516265351323712),(839,3514711),(841,16175087821),(843,106394622395774242019573792),(846,1117010367815245913),(847,3514721),(848,711649014735487006),(850,1035908187906162790),(851,118207835979890),(852,139104932913266),(854,3383655),(855,106115422896285),(856,138551351525440),(859,702645114417979425),(861,1117023007769780336),(862,279794096099992167325771186190),(863,1080944184179867760),(864,134155922456690),(865,463043376060961994285355622414),(866,3481969),(867,9298275989428407902297),(869,1139516820946133137),(870,968361341126533234),(871,102816619552907),(872,1139532211961094177),(874,36574286124867380446691360),(875,1116972981198831736),(876,9003087595286742491250),(877,9298275991627162722397),(879,69520134534379144305754226),(880,15168037003),(881,3579060201952221806617),(882,623991299897116723389880000594),(883,87971601793166),(884,12550619182),(885,56523849616816649693036575),(886,124257096065138),(890,34456821090471478885957638),(891,120960709116018),(894,1042382087290659613793833115686),(897,842273747041992818),(902,127558852329586),(907,846779546565034098),(917,14094409842),(921,8191142586083274047633),(922,842273745968218226),(927,11806208973589243494429),(933,6936818045460558168178),(937,136349643120727),(948,1121514514984001650),(951,139102516559986),(955,1139532765072941213),(956,65289410557456870878118033),(959,118208037216370),(960,1139543212044009646),(962,8855301908088200896543),(963,7785237651419573567602),(964,8191318250108308570227),(966,139102986150002),(967,138550948839478),(968,9150666030035837517881),(969,139104932790425),(970,16980516913),(971,102816619257970),(972,999917878961684594),(978,139104060145778),(983,100615582826610),(989,963872582959571002),(994,15503868018),(1004,7084265881867237064737),(1011,7896026202252887867535),(1013,1135043459901522009),(1016,139104932823256),(1017,12953452577),(1023,106115490013344),(1024,51683349887643250088689678),(1026,1139531664957104285),(1032,13873054991865252077593),(1037,1139543207480066078),(1038,7627032798534148470356282938957846),(1041,106114617442449),(1044,864793393505976353),(1047,7139799413063596224485783335321629),(1048,10604380193),(1051,3383583),(1052,878307491057909793),(1053,4464630027627306311705),(1054,26599578080260235488075790),(1055,7932789085461021802592),(1056,1117019159009239136),(1057,1117019161626460249),(1058,31133086873872682381991961),(1059,1117024659184681049),(1060,1139543212044017839),(1061,2941215),(1062,19647110820264355939172366),(1063,1072112597870639041122626953241),(1064,3449209),(1065,299615645461891771489036132384),(1066,139104395681962),(1067,9335047883686570516513),(1068,64986847074673984699244608),(1069,139101174431920),(1070,968361341193633888),(1071,3383599),(1072,871585959133831136440144814112),(1073,7158178974346951868550),(1074,1071950180943773742),(1075,1035933477881298977),(1076,4464580488031405129753),(1077,8855473083357954695207),(1078,36573843430029008950460454),(1079,136901748514951),(1080,19647110820272602343530518),(1081,3481959),(1082,299615645461810701747874029590),(1083,124258371461295),(1084,102816082608270),(1085,11142297321521979711530),(1086,69521425950599285541626006),(1087,828762948495417479),(1088,122055589707910),(1089,138550948593688),(1090,11806425149669892284448),(1092,8855301932278463569979),(1093,121510599155912),(1095,105563720646689),(1096,711654513232322590),(1097,968374535870169230),(1098,11437526296992653131814),(1099,115461405950066),(1100,115462278439071),(1102,10551974489564368805902),(1103,16980517096),(1104,968361891486376032),(1105,1139543212849643722),(1106,19647258394216945615552526),(1107,968361891486441614),(1108,963850593868234838),(1109,8191196629278802469009),(1110,106663165255814),(1111,851266649558089786),(1113,1134987379708313724),(1114,864771402066083904),(1115,80273610948704),(1116,837749804301860922),(1117,999906332143501468),(1118,58035339135439730027274273),(1119,14899970243),(1120,3383607),(1121,36574286084320138514333728),(1122,279794095952431733781381193750),(1123,19647073926779507122053142),(1124,2810167),(1125,16926990828142991851642902),(1126,3449175),(1127,2810143),(1128,1292581477405999126),(1129,3383639),(1131,10588822942266880737311),(1133,819735405792378934),(1134,2810191),(1135,31133418919791600020480025),(1136,1040432131183337622),(1137,139103053611202),(1138,1117010367546597430),(1139,2892119),(1140,1116998272918749241),(1141,14315123807345938333762),(1142,19647258394225192691089440),(1144,138552827338838),(1145,1080982122230399088),(1146,1139516821147631770),(1147,279794095989347741577211330592),(1148,8191196639724632793227),(1149,29319845722916825407553568),(1151,122060220686486),(1152,824246153117778006),(1155,1035914785915191329),(1156,118208238706835),(1157,9298280537558256320614),(1158,16913399994),(1161,1035943925054292115),(1163,1040432130981970062),(1164,12282175635),(1166,1121530462198112440),(1168,13208413754460270542886),(1169,19647110820264355939139598),(1170,1080966725309087856),(1172,8781492448984833335435),(1173,14508844000472858901004302),(1174,8486340030308973068315),(1175,105563720712225),(1176,842274297670213779),(1177,136353804386393),(1178,86867861430287),(1179,105563317993505),(1180,11806208971939372072977),(1182,968376734893449369),(1183,87971601719435),(1184,12550873242),(1185,8191178615430451437703),(1186,7932924198398517723281),(1188,623991300930377615586722439200),(1189,1693488165703065656),(1191,100616052662419),(1192,132507124990001),(1193,19647258394225192691040270),(1194,1116976274834137143),(1195,12550750362),(1197,13208332681418425950255),(1200,8855301933373747224606),(1203,1116998272919207993),(1204,139104597450972),(1205,1080950779504091151),(1206,9335052415876587913410),(1207,999917328333758611),(1208,19647258430258388293386262),(1210,873801694353555615),(1211,16980476124),(1212,8782530966338704686193726175051807),(1214,14899765402),(1215,1085463728873529489),(1216,1085494517279613073),(1219,37783396393906147640672288),(1221,10551929459066727030809),(1223,3449191),(1224,999917328870465671),(1229,13872496542762007986201),(1230,87421510402190),(1231,8191178614880561406087),(1232,8486326530506415587462),(1233,711654509541597217),(1235,151046518514938761147261861910),(1236,12953452704),(1237,12953477280),(1239,8191075032088930558091),(1244,1139543211440177346),(1245,16107421726),(1247,139103120760986),(1248,999886538987937931),(1249,12986944727638752886809),(1250,999917328870744214),(1251,103366643605651),(1252,9298239982621621100591),(1253,1080982122229792827),(1254,1116992773347090489),(1255,26599578134303431016529942),(1256,1292586425544015904),(1257,122059885224090),(1258,10551929440923711389721),(1259,102816686727334),(1262,16926990841650492131688462),(1263,11806479192865420607517),(1264,103366643826847),(1265,1022428728394137754),(1266,1022432576684834975),(1267,8191196629279070929041),(1268,106113543676046),(1269,842269348726972551),(1272,10551803340134145040406),(1275,1139535515060101308),(1276,873798943695364234),(1279,1139532765609566362),(1282,1080981568514433113),(1283,8486367051903113371681),(1284,1544765462205054998),(1286,1396214294534086678),(1288,16926990841650492131721238),(1289,131951999328286),(1293,26599578134303431016497166),(1295,869283249439776864),(1297,26599578080260235488083990),(1298,26599578080272879938953242),(1301,10551929453568162258970),(1302,864778550032515136),(1303,15237537589268316872726),(1305,9335137990867450216649),(1306,12483190880),(1307,1139516820946149533),(1308,1892574),(1310,131951194357894),(1311,74962256325246109491986630),(1313,122060556353741),(1316,1139528917520498842),(1317,1974494),(1320,1035914781552861214),(1321,63475173277808086433841299),(1322,1135033562417520711),(1324,11437373169657520209951),(1325,1117025214578606280),(1326,1540287703315832914),(1327,36573843362462369485094944),(1329,130857722790027),(1332,102265185525790),(1336,138553901662310),(1337,8560262145931733958791),(1339,102264246001680),(1342,2730433392477196206094),(1344,8296213655892576140887563882962958),(1345,1022417731398590602),(1346,102264782872600),(1347,596759038729228549665967243296),(1350,10551929455767118389273),(1352,26599578134303431016529945),(1355,76472749390855507809615905),(1357,849303339624973870246088081440),(1358,8191322730618527293575),(1359,9298240007917234913482),(1360,7626953570371634206016490371997718),(1361,710650429111635222223405711385),(1365,126456320385126),(1366,1134992877668802653),(1367,9297870667660967288857),(1370,11806461196059701379097),(1372,139100771729565),(1373,1085473625686147217),(1375,7933018794883762348185),(1377,8191029988944757440598),(1380,1360122824748253201),(1381,7261830577983853547571568783458310),(1382,103375628089503363965288518),(1384,1121530462130888874),(1385,124832142809185222264086550),(1386,139101174431904),(1387,7564079388915934544008),(1390,106115422945440),(1391,16980345037),(1392,1949911),(1394,1818670),(1396,122060556165259),(1399,873798944769122442),(1402,121509458231453),(1404,139104597409985),(1405,139104395952316),(1406,1139543211641413819),(1409,4464548965583463874585),(1411,139104395731089),(1412,139104396001450),(1413,132504104591520),(1414,9335119975917305544858),(1415,1957934),(1416,1135024762164027481),(1417,1121515617918664857),(1419,10588976087196683132960),(1422,1139540462862344349),(1424,138548666589208),(1425,139104932823227),(1426,57124143269711187126960142),(1430,138554572169328),(1432,8191178614880561422481),(1433,96768768483467),(1434,11806461178467179749408),(1436,10551785325185745502233),(1437,1139516821147631786),(1438,10551929453568162258958),(1441,12618090908758831423510),(1444,87421443268750),(1445,106115489857689),(1448,16980345011),(1451,126458267099283),(1452,131953878524016),(1453,139104396099760),(1454,12953297049),(1455,102816149790862),(1456,1117024663345430617),(1457,86744892178370621763682336),(1458,1288055334098952214),(1459,8191178615430451511443),(1461,139104932790456),(1464,8191178615430451503246),(1465,1040428282691068039),(1466,136351925076083),(1467,116009685147786),(1469,16174915754),(1471,16107618358),(1472,131953609941046),(1473,1117010367815032890),(1474,10551929449170115747865),(1478,8781519470032237764750),(1479,2398346975798534291481),(1482,999917328266371207),(1483,123615100291544634567647238),(1484,8486502173637977514081),(1485,8781672607813335302286),(1486,14905419607257471377442),(1490,36574286124867380379582496),(1492,103366643802266),(1495,999886538719502471),(1496,122059347435603),(1498,299616551934913580619228512281),(1503,26296202859679909463449614),(1508,8006855301971831169081),(1510,9335052415876453646490),(1512,4827785482278861670450123736801302),(1514,999918428382363802),(1515,6899906535768877908119),(1517,873796744135131270),(1518,8486502191235264069766),(1522,12618117929806504124441),(1523,1040432681274695830),(1524,64684099083895969310842941),(1526,8781668103664690380938),(1527,968376734960574611),(1528,1135009371282333711),(1529,5387070839943407607833),(1530,16980517040),(1536,139104396050608),(1538,963870386017198219),(1539,67102135213099909569921110),(1542,1035927976296177703),(1544,100954161410866409458188302),(1545,12885827648),(1548,131954281029696),(1549,1035927977437028391),(1551,34154552733070276633559054),(1553,13577312604388730609711),(1554,16107700288),(1555,968374537145409671),(1556,10604126238),(1558,131956831207521),(1560,8855274911783164182555),(1563,16912957536),(1564,12987070831177165439005),(1565,864777994169081871),(1567,102816283967647),(1568,8191142586633432514695),(1569,8191142586633432539271),(1571,102264245854266),(1577,708148856186404516949664170001),(1581,1035945574924869696),(1583,12550873258),(1584,16175055023),(1585,299610809352780439751368302624),(1587,716157561896435770),(1592,4665429632826924035383116312084502),(1593,16107307105),(1597,968383331963191431),(1598,136349106503777),(1599,10200743953),(1604,131954348662943),(1605,999917878961627271),(1606,1966224),(1607,626470506440229363530265460768),(1608,8523413698176957669511),(1610,1071953480082710663),(1613,7932973748439779303562),(1614,16107651130),(1615,4827785482278861670450123669446678),(1619,131951596675096),(1621,139104932954299),(1626,139104597450940),(1630,1071953480082833547),(1631,1818799),(1632,127004197142558),(1634,58639839069350577686372486),(1635,122056126210131),(1636,16443203759),(1639,119311374590104),(1640,138548129792097),(1641,85771571437596),(1642,16912449649),(1644,105563720744993),(1646,1135033558256771143),(1648,101167351849095),(1652,15435964518),(1654,8191178615430451511449),(1656,1071986468854382766),(1659,16926990787607296603275286),(1660,130302598029450),(1662,96723215973969593341706272),(1663,8855256894083166642233),(1664,8892168410377218695226),(1670,123615100178952994481725446),(1673,122059885076619),(1674,1139547061072363632),(1680,102816686727318),(1682,10603446289),(1685,1139543211842412689),(1687,31131906138136776894832665),(1688,1080949679992610849),(1689,139100771729562),(1699,7896044219949998620695),(1700,102816619511958),(1701,9150620988537844391975),(1704,1504242962169978911),(1705,12322888959833321889823),(1709,31131869222130632009891854),(1715,4665484102188652763256395961466894),(1718,1288047087694561297),(1720,12550856861),(1721,134703195054263),(1723,1771099121151472033814),(1727,122408351372412926619615298),(1728,139100771704989),(1731,1040432681274515591),(1742,8191228173170173534365),(1745,117570471175457090184601610),(1746,1121530463808970936),(1750,139104395952245),(1762,1292558934397468686),(1764,14206428078128464511811598),(1766,16980516957),(1769,15237276345301798739990),(1784,16980074653),(1792,122607760752670),(1794,139104395976880),(1796,299601136580997818180438376462),(1797,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc1fd808f0d41 0x14ec284896f0432 0x86603a84b103da 0xfee0b8897d0029) (w 0x28d420ec45f0839 0x5e43ab8a850926 0x46c08c81090916 0x2dd445c840501a6)) (q (w 0x46e25885bb007a 0x25bc06a85170659 0xfec350445f82e6 0x14fc1db808f08be) (w 0x864258811b15c2 0x145c3bb81868237 0xedc089802912ae 0x86408d811f09ea))) (q (q (w 0xfee1bc84b10afa 0x15f41fd8167030d 0x44c01483790962 0x46c08f84f5076e) (w 0xf0c29040298432 0xa457041878a62 0x17bc14c80b48053 0x107214cc04b1a1a)) (q (w 0xa643de804b1c16 0x26fc04283910752 0x1d5c54287391492 0x1efc2a2817702f2) (w 0xa401e8b750ee6 0x5c091811f0226 0x16ec10c811b001a 0xc6a014c3790962)))) (q (q (q (w 0x5e41778a350d0a 0x3ac54284930da2 0x7b408783331126 0xf45ba853902de) (w 0xa403a83790b76 0x7b658685208237 0x46c121817515d2 0xde42588029078a)) (q (w 0x46e23f85da8053 0x2512071c3ff01c5 0x20e210cc1e10a96 0x77438042998026) (w 0x1e8a18dc7e50f9a 0x20521d4c75d167a 0x237416443fb83b6 0x28e41df8cdd07c2))) (q (q (w 0x20cc09580d70922 0x1d401e806b035a 0x1fec4f48d9d02ba 0x4ae4048131058e) (w 0x4ac098c2df0ed9 0x4ae1fd87dd036a 0x33743cd88751059 0xa0c14482ef104e)) (q (w 0xf44d488331472 0xd044ba428981e6 0x72c38882890ff6 0x1f74095874f155e) (w 0x4ae40481b507f6 0x22ca144c4b30261 0x27a40f184170122 0x76c3a787110fba))))) (q (q (q (q (w 0x4c440a81cf03b2 0x4ae144812b06f2 0x12fc386894b090d 0xb341678293040a) (w 0x1112098c5f310a2 0x766258839f03ce 0x12c04680870bc5 0x78e2238202811b)) (q (w 0x1413783ab08b9 0x12cc382876100fe 0xb7c7028c8c85bf 0x10242b842df986e) (w 0x10b413b86e1002a 0x9de2ef84cb097e 0x12621d5cc7d05bd 0x1c042ef8a7703a6))) (q (q (w 0x3ac53b87ae87f7 0xe545128a230df2 0x1bcc0a783fb0e12 0x113c66983ed0df6) (w 0x1c25883350756 0xb7e64682df0966 0xb7a1d5cdcd0cad 0x314c1d042df807a)) (q (w 0x35b40678d4687f7 0x1fe1fd8d2500fe 0x203461b8a3503a5 0x1ef43a1814f0336) (w 0x323419a80f10fca 0x1a5c6e68860819f 0x177c6928c8d019e 0x24cc2598007066a)))) (q (q (q (w 0x33e25882df007a 0xcd4351861d00fd 0x12c416f84b3000e 0x1fc0678c7e80ff) (w 0x36b4278407f85be 0xfac19a870f03de 0x19c435c803d07ce 0x12e42498aad092e)) (q (w 0xf8c42888cd0d32 0x185c41b8c8d07ce 0x1c1c37880f1151a 0x128437786fb0de6) (w 0x1c16f807f0e0a 0x12c25883350966 0x33e0f883ac80ff 0x28ac0cdc1490c1d))) (q (q (w 0x124c32b880e875b 0x5d41218bd687f7 0xe3c40743ff96b2 0x12c41ff8797007a) (w 0xb521ffc2d70246 0x1dfc179838b1862 0x1d9c0e0803d1056 0x52416a445d8fae)) (q (w 0x18c42b9832f05c6 0xb5c075845d00c6 0x1f5c09087670382 0x18e08a87290272) (w 0xf14574824303d9 0x4565968b5902ea 0x4540318a3907fd 0x2642031c2d70962)))))) (q (q (q (q (q (w 0xa2c2ba89a103ce 0x18c2a484b10556 0xe4415083fc83db 0x23cc4e2896d0786) (w 0x12c43f781ed01ea 0xa745ac41ed80c6 0x61c0fa42d783da 0x1f4130870b0466)) (q (w 0x135c3b384270c66 0x1f5c01580390062 0x12c408a80290272 0x2cb455c828b076e) (w 0xb7417182e1040a 0x18c0f68b5905ae 0x540b983988057 0x2d6408a828b0056))) (q (q (w 0xae25887ef03da 0xc92018c39f04c9 0xd4018406381de 0x9c4117403183b2) (w 0x45614187d680fb 0x2d620c3c62f0dc5 0xafc16e41d982e6 0x36c06c80d30a36)) (q (w 0x71206cc17316b2 0x22c0c240db81a6 0x185c466862f010a 0x36c40180ff1456) (w 0x1d9c0a4877d017e 0x76406c87ad02d6 0x7bc40741858096 0x71440141ed81fe)))) (q (q (q (w 0x233401e882b03da 0x5240c2819f0c2e 0x5ac3b3817301a6 0x76406c87ad1042) (w 0x1d9c0de880e81a7 0x5ac06980d98e92 0x5cc5ac858702c2 0xbbc0e186d481a7)) (q (w 0x111c232882b101e 0x211c36a416b8926 0xbbc249882b101e 0x203a0c2c7291056) (w 0x6120ecc7670386 0x146c2bc81d9007a 0x46408480d50e52 0x1024069848b0d4e))) (q (q (w 0x34c4ff80f4830b 0x2c5c4f841ed8812 0x203c0f6874901b2 0x1024069848b0926) (w 0x1d9c07f882b0f86 0x1ca20f6c1851006 0x30441b780751692 0x12441df8a390c5e)) (q (w 0x61440180d30812 0x195c34c88d30cf2 0x1024069848b0926 0x203c0f6882b1006) (w 0x61601e87ad030a 0x3d44ff85a1101d 0x7b420480d30c4e 0xf41638185036a))))) (q (q (q (q (w 0x12fc1c741858f5a 0x2c07a8309101e 0x10240c282ad0dda 0x15344f180e8830b) (w 0x12440c280130016 0x61600780d30812 0x2c2a688970b31 0x1024069800f0026)) (q (w 0x7b420180f483db 0x1ca45ae879083eb 0x172c32a85a50e92 0x1a44469861d0da6) (w 0x20ac16380ff03de 0x29642ce84ce845f 0x1a44346864f10e6 0x1eb407f822f03de))) (q (q (w 0xab425d88210c5e 0x146c27186c10526 0xf44158b6103ea 0x203c3b381ed0f86) (w 0x61425884b31006 0xa8c5ac81858812 0x61459680d31a66 0x1372069c18516b2)) (q (w 0x136c2f04185841a 0x7d602585e683db 0x17ba117c04b0bd9 0x12c33542658096) (w 0xab602586708517 0x19ca16bc04b11d5 0x12c5cb43098096 0xe660258d0c864b)))) (q (q (q (w 0x368a1cfc04b1afd 0x12c30543fd8096 0x109e02586f487ff 0x89a22ec04b1501) (w 0x12c22b42278096 0x8e025802288af 0x29a0d2c04b0349 0x12c0aa40a78096)) (q (w 0x117e025897882ab 0x7ca0c5c04b0315 0x12c12541f38096 0x9fe025827e8497) (w 0x1c0a025c04b075d 0x34c35f43af82ce 0x2494343832c88cb 0x1bda243c2a508ca))) (q (q (w 0x1c2c0f88ad705ea 0x1fbc231880f07da 0x111401685ff082e 0x11ca016c4b103ce) (w 0xd1421c85d90ada 0x30e425c882d0926 0x111c0f384b10fde 0x1a6440784870bfe)) (q (w 0xb43948b39106e 0xb624381390f5a 0x10e42ec88111055 0x12e44168493068a) (w 0x214434c880f1872 0x6743948617106e 0x111c01680eb0226 0x1fbc3a485ff01b2))))))) (q (q (q (q (q (q (w 0x52424381390f5a 0x1d9a016c167032a 0x2832016c02d02e2 0x15e4351851b0c9e) (w 0x764177816b0972 0x1ca43b3880f1056 0x47c249888b024a 0x274c22380eb0226)) (q (w 0x17fc24886a70916 0x121c005802d03ce 0x12c43f781390f5a 0x2274026819c805b) (w 0x199430e8607034a 0x1ca425c89550d46 0x44c24981250f5a 0x122c4e980eb0246))) (q (q (w 0x1fbc3be88190d4e 0x111c06981e70962 0x3660e481950bfe 0x1a64099817f0971) (w 0x2ce430b88370c06 0x72417380ef171e 0xaac09182e0824b 0x20b41e1896c8267)) (q (w 0x1da42318791093e 0x1d240928729172a 0x1fbc06c814902ce 0x111c407802d0fae) (w 0x264409987ad0bfe 0x1d9a016c4b103ce 0x12c420b802d084a 0x1afc3438956805b)))) (q (q (q (w 0xb6069802d124a 0x1e6206cc1390301 0x4e41e941258962 0x5ae13188908267) (w 0x7ca0bfc4b51539 0x11c45e4181898a 0x69622888de808f 0xe220ecc5410859)) (q (w 0x14fc0d441f38962 0x1984295876a8353 0x1db41b3873084c7 0x3ac3d742f58eb2) (w 0x1d3c0a785bb1446 0x12c419a84b30eda 0x2e457743458616 0x20543fd83eb01ea))) (q (q (w 0x2054668830b000a 0xbcc588872f068a 0x2e625881390fba 0x20cc5518ad3009d) (w 0x20b401e804f81e2 0x1f740e485df07d6 0xcd439786150272 0x1b3c00a40f58616)) (q (w 0x14180887f1262 0xd142cf87c8868b 0x33c3ee43458ff6 0x70c0e487110e5e) (w 0x8146bb40cf838e 0x242c33484e504de 0x25241c98395105a 0x18540e1883d07d6))))) (q (q (q (q (w 0xedc002808f0e5e 0x1ecc07f88150bbe 0xeca1b3c8090eda 0xe261f584cb0bbe) (w 0x1b8a1d9c3eb0765 0xe241e9ccdd0336 0xe263b688090e5e 0x10cc348861d0759)) (q (w 0xa1c12b442581fe 0x13042ef8621047e 0xfb4388842503c6 0x33e3d980cf19ba) (w 0xe2406784cb0765 0x20242ef803d06ce 0x2054259876d0962 0x85c17d89d6819f))) (q (q (w 0x36920f1c80907a6 0x20b44a482fb1ae6 0x1f240f183b707d6 0xd142f2872f01ea) (w 0x12c43fd80cf0272 0x33e40a84b30eda 0x1cbc1f5804f1059 0x1fac40485df000a)) (q (w 0xdda0f1c8150392 0x1cbc07a83eb009e 0x1f740e488090bbe 0xa8428d404f8272) (w 0x3d61fa85790ab6 0x2e416e829d0f91 0x33740e4883305c6 0x4e43ee88151012)))) (q (q (q (w 0x12c4259876d019e 0x11740428264868b 0x10441f383090516 0x3d41a28ba50792) (w 0x297407580fd01ee 0x207c41b88d303de 0x1f740e488330f06 0x205406787eb0272)) (q (w 0x202441384b30eda 0x24a400a40f58962 0xd1443f87c9020e 0x13a42d382e30172) (w 0x1b4c66882870aae 0x72441985df0ff6 0x4e43ee81e3009e 0x1db440a80cf0fd6))) (q (q (w 0x337466a882d0966 0x2e607a84b11012 0x3d647082b317cd 0x22cc65e828719a1) (w 0x85c07a81070222 0x13c66a882d0172 0x177c09c87dd03c6 0x1fac40a84b30eda)) (q (w 0x1b72027c4b1019e 0x2f4422c84d9049a 0x2dcc2ab83a309d2 0x177c66882871302) (w 0x12c440480ff0fd6 0x2054259876d0392 0x20cc02787b305d2 0xaec55d40b9819e)))))) (q (q (q (q (q (w 0x334407ac56103e2 0x2a41d841e3902a 0x21a436e82050c3a 0x33442ab84e90b4e) (w 0x78c39781c305de 0x177c05c87dd050a 0x2054259876d1012 0x12c406787eb1066)) (q (w 0x4c2054c04f0f66 0x185c50d8bbf0aca 0x1cbc44e81c305de 0x20541db8005011e) (w 0x2d743ee40b981fe 0x70c0e485470e5e 0x18420f1c8150eda 0x1db440480b90152))) (q (q (w 0x33c3f58833102a 0x12cc02787b30962 0xec414685568153 0x2cf41db8075050e) (w 0x1874439882d16ca 0x1a44346871107d6 0x209c66e81ef07da 0x1ecc07f81e30152)) (q (w 0x20540678833009e 0x12c425988090eda 0x79c245404f8bbe 0x2e6177804a8153) (w 0xf32067c03f15ad 0xebc3fd86311262 0x70466c872f05f2 0x70609c87dd032a)))) (q (q (q (w 0x2a442f084b11011 0x1cbc363851b07ea 0x317c17c82bf0a2a 0x5243e485fd0556) (w 0x1db210bc7c90e6a 0x85e3e482170596 0x1bac416804f1495 0x1f2409c87dd0556)) (q (w 0xa3432283b6851b 0x85c40a428d8f92 0xa343b681471506 0x85e3e482ab0bfa) (w 0xb0c36c804f0bc1 0x187c11082ab0c62 0xb72146c2bb0c62 0xaee155861f0e96))) (q (q (w 0xc2c10bc2fb042d 0xa3614682bb0597 0x196c1af826f16bd 0x22cc0ce805d106e) (w 0xcbc38182a90292 0xb7415d80eb047e 0x4e43ee82ab0c3e 0x85e1858217051a)) (q (w 0x8f41db840111d9 0xcbc0b6832d0466 0x187c15d82051166 0x13c16585770c62) (w 0x1f7415582170eda 0x23e4459416d8272 0xaac2bb861f009e 0x5b40e0876d036a))))) (q (q (q (q (w 0x75440a42179282 0x1db410b815b0e9e 0x4e43ee816d0382 0x7061748aa082db) (w 0xa4210bc0970761 0x12e211ec241093a 0x234c34f8431198e 0x92a146c65b0cc6)) (q (w 0x4d40608433003a 0x193430285f70d1e 0xffa00ec0ef14b2 0x13409a80c10032) (w 0x30625f85b28033 0x1d9a08ac2870229 0x7243ab424b8f0a 0x7243ee42918f6a))) (q (q (w 0xa1c60042a98eda 0x87611f821c8597 0x96612c86670029 0x34cc59184791471) (w 0x52c29e8a9f147e 0xdf42cb8387070a 0xdec29e8259053a 0x872184c0150986)) (q (w 0xc2400a84c306f6 0x177c440421d84b2 0xdf4261814a8613 0x52e00a8309147a) (w 0xd161ca84511079 0xd9e1ca84b70751 0x3a407582931ab5 0x141b388a911fe)))) (q (q (q (w 0x23342fb889d0e42 0x142c13086370c76 0x8341bf84c30d42 0x226445b83b711b6) (w 0x2fb42cb837f0466 0x130c00a837d0612 0x52e10e86a50296 0x87645f84a91175)) (q (w 0x52c00a83f304b1 0x1ca431782c88297 0xd9e1208a628613 0x28421bbc0130295) (w 0x1c6a1bdc2ef01de 0xdfe3e38685176a 0x20fa1c2c0eb1649 0x15c3ab43878212))) (q (q (w 0xe260b3845a80af 0x2aec50943a3873a 0xea60e181bf036a 0xea41a183510739) (w 0x130a1d4c1c30c26 0x1ac248858f00c2 0x79c258815d13d2 0x5fc1c140619212)) (q (w 0x6d448480610d6e 0xe0a030c3a9039e 0x1ae35b817f1212 0xea41bc86d11009) (w 0x6d41d4806b00c2 0xc2c2a24061839e 0xafc159851a80d7 0x18603082688567)))))))) (q (q (q (q (q (q (q (w 0x9a62a584b10a39 0x6bc42e80550aa1 0xd4451b84b1035a 0x1840da815d186e) (w 0x6bc42e805f0c46 0x6d4258815d035a 0x26bc45b405580c2 0x12c41858bef18ce)) (q (w 0x2284382405f82fe 0x6d402a87430396 0x326a02ac0610e4a 0x27dc2c741af92fa) (w 0x30dc1a884a90dee 0x1ef2035c30b00d6 0x1840da806b06da 0x1b415e81888397))) (q (q (w 0xdcc45b42bd869a 0xde2109c213057a 0xaf60b389410d96 0x21ec15fc649059d) (w 0xc44068c0d069b 0x84c15e805b0466 0x4e427d881305de 0xedc3b080ef04de)) (q (w 0x1ac3de40318e4a 0x2ac0da81cb0062 0x96c02a80610272 0x1540df805502d6) (w 0x1562db874e8063 0x163a030cb5d0061 0x6f41ce406b8a8a 0x6d456a8229186e)))) (q (q (q (w 0x2b74018830300c2 0x18601881b50606 0x2b20e5c4630249 0x50409e84670216) (w 0x12c44d4836b0582 0x18408781b5114e 0xac2018c0310606 0xc404a81d1023e)) (q (w 0x1c240ee880c80c3 0x1840d840ad8faa 0x18608f81b50962 0x1840188095126d) (w 0x47c0da84b10362 0x223c067846280c3 0xc40da86f7125e 0x105c2ff8061001a))) (q (q (w 0x2bd4233892e819f 0xc466c85ff019e 0x1512067c061001a 0xc466c80cf02ce) (w 0x3942ac40cf80c2 0x34231806f019e 0x184497888f19b2 0x24bc44781450062)) (q (w 0x1860308031036a 0x1ef2067ca071019 0x2a5c0f1410b8522 0x3364258840502c2) (w 0xaa440a413d8062 0x5741e785fa8283 0x23fc4e28390828b 0x25fc1db41618962))))) (q (q (q (q (w 0x1ce40dd87568363 0x84e125880e83c7 0x712125c031125d 0xa1c1db41c58212) (w 0x2ac254812a84b7 0x8642a285b90152 0x24dc0e6823902ba 0xc4258824b063a)) (q (w 0x1a9c36681448257 0x18401881b51212 0x20a2095c12b021e 0xc409585450b76) (w 0x16ec0f181368257 0x1dfc28241458a8a 0x336408585b9027a 0x184018812b028a))) (q (q (w 0x3941a381888257 0x4ac0da8163027b 0x58e0188cd9125e 0x58c282815f0279) (w 0x24bc0958061036a 0x38a09ec03119b2 0x3843bc83910546 0x1414231815f0212)) (q (w 0xa6409e806d00de 0xc44978cd9111e 0x1f5a036c12b00c2 0x11c0d640e38b8e) (w 0x7340e8810f00be 0x18401881b50962 0x2162023c12b00da 0xc7449b826903b6)))) (q (q (q (w 0x4ac0368047127a 0x30fa018c1b50062 0x56c023c4b1035e 0x47c0f08bef0296) (w 0x17e25889c113ce 0x2704030c4c300d5 0x784258817f0a96 0x19d41e0405f80be)) (q (w 0x464220406b83ea 0x170432a406d880a 0x4ae254829e8213 0x1f8417d8d730b61) (w 0x4f6258801f066a 0x12c430a85931265 0x13f4502415b8e4a 0x1fc42d6872111c6))) (q (q (w 0x24cc392861502b6 0x24ca0adc4470962 0x2c820afc4b1007a 0x16c20adc15b0b7e) (w 0x19ec1b184831282 0x56c0afc15f02c7 0x56e22384b11266 0x24cc0ad84510279)) (q (w 0x13a09ec4470962 0x1ec5b5415b8b6e 0x16dc22388150fe2 0x12c409e8933007a) (w 0x111c258893302be 0x8fc6648ad0827b 0xb44149827282bf 0xeda0bfc20d0b9a)))))) (q (q (q (q (q (w 0x2ea430e818996ca 0x2c0c25c832f0d46 0xeda0d7c49308f2 0x2d940ce819b8336) (w 0x1d7c19a81af040e 0x78e17984b30962 0xcd4690807b086d 0x1f3c40481e301d6)) (q (w 0x16dc25888070272 0x2e1203dc4b10ffa 0x183c35183b70c3a 0x1dac24984791386) (w 0x1aec4bb41e38966 0x66c4ea41f587d6 0x78c0fa419b970a 0x13c2dd88130f8e))) (q (q (w 0x5f414541e38b6e 0x156c08b86d50792 0xf9c000817b07ee 0x16dc51a8a690f7e) (w 0x173a000c2f30b76 0x13c0d781f71536 0x1a620fac2f30b6e 0x81e4e18ba5145e)) (q (w 0x45c1978afb1425 0x81c24984190ab6 0x12cc09e84b103ea 0x7d617985b7009e) (w 0x86642888cd1039 0x1d841eb8b85076d 0x197c25981f50fca 0x4f417982190c2e)))) (q (q (q (w 0x4cc0f1800103eb 0x625984b1027a 0x20940cd839511a1 0x2a6a0f1c76b0f8e) (w 0xbfc0f782070926 0x4f451a81371556 0x7d40f142198b76 0x8e609e84b30b76)) (q (w 0x3641db88491831 0x78c10c82390fa2 0x12cc09e80010982 0x16dc02785bb0272) (w 0x1d741ac87608003 0x13c00080f11a8e 0x12c403d85b70b76 0xb32000c4b3027a))) (q (q (w 0x259c2f988cd1686 0x1ec40cd80d10c2e 0x1e400f876b0f8e 0x9fc4ee407b8b76) (w 0x1074177801d06f6 0x29a43b987bf1076 0x762dd8a3502f2 0x7d43e880210eb1)) (q (w 0x13c03d801d01a2 0x400f80790b6e 0x625984b1027a 0xa24068833d1469) (w 0x449785b70b76 0x323a000c4b10966 0x12c25c401d8bbe 0x12e179801c8043))))) (q (q (q (q (w 0x266c2bc83f50ced 0x213c34886dd17ca 0xf7a03dc2f30556 0x7d63fb85df03a6) (w 0xedc1f5818f1055 0x20941a281a5072e 0x201c259876b03ea 0x86600081f58962)) (q (w 0x1f1c10c85b9009d 0x12e46b886da8433 0x1dac0cd88370d32 0x7d425888070966) (w 0x66e000813d0432 0x2fa408b85c11605 0x13c24f874102ce 0x4f41f588030096))) (q (q (w 0xbcc00083350556 0x66c25881390f9e 0xc440be80cc8097 0x104430e89d50342) (w 0x169408b86d50dba 0x5ec1fa86c10af2 0x3304066c0f105e6 0x45e09e84b10266)) (q (w 0x30c421984a91535 0xbcc259862f030e 0x12a43c6417b81e2 0x5ee1f5817a82fb) (w 0xbcc00e84b3022e 0x4f4000819b0096 0x4f4179801d1426 0x40a08bc4b30336)))) (q (q (q (w 0x12cc09c811702fa 0x170c5d241178002 0xbcc4c38b03030f 0x45c027824503eb) (w 0x12c0cd8139027a 0xfac6478766822f 0xbcc0fa807b02da 0x183a10cc4b30bbe)) (q (w 0x36408183b702ce 0x409e81170432 0x12c0cd84b30272 0x36625487428097) (w 0x10cc5118a9b029e 0x12cc3b084b10ffa 0xe5431a880c822f 0x1ec3de8c37022e))) (q (q (w 0x4f4259876101e2 0xbcc25887fd0002 0x4e402587d11026 0x12c259892e8097) (w 0xc54504404b8272 0x185c1c98a2b06de 0x177c25f8131193e 0xb3203dc2ef01e6)) (q (w 0x1b74369864f1ba6 0x3ce25f8bd081e3 0xb3c25c801b0171 0x181c3278699026a) (w 0x289434888d302a6 0x177c079401b86de 0x33400e817a8173 0x409e89cd0f1e))))))) (q (q (q (q (q (q (w 0x38043d884b1003e 0x2c1c3d640f38096 0x1e7c1f686f907d6 0x3ce025878f01e6) (w 0x16e43a6817d009d 0x12cc3e3876b09ee 0x12c4066817a826b 0x4f40fa804f003a)) (q (w 0x7d4027801d1426 0x409e89cd026a 0x12c25884b3003e 0x2c1c41540cd81e6) (w 0x13c1f6870f07d6 0x4d63ed87c70b72 0x1ec05c80c305f9 0x316c00d407b85de))) (q (q (w 0xbbc3ba87d30f6a 0x30c0f787c082f7 0x18bc3be801a8337 0x15e41a783eb05de) (w 0x66c07886550992 0xbbc258807b02f6 0x2c1c379401b8b7e 0x6c3ac83ed1426)) (q (w 0x181c00c401b8966 0x289441e86890d22 0xe4c30b869b06de 0x16e417780b90262) (w 0x181c34c80208033 0x1a4446980850116 0x29541b78a25107a 0x16a42dc87730032)))) (q (q (q (w 0xbbc00d804f073a 0x7c09e80cd026a 0x425884b300f2 0x2ea200cc0f30096) (w 0x262c0a483b70692 0x7d402781f713aa 0x1e400f813d035e 0x38043d884b10966)) (q (w 0x8625f82248037 0xedc1f5811516bd 0xd1442286f900ea 0x6c01087ab07da) (w 0x7c70080190002 0x6e09e84b10096 0xeb459e8555076d 0x30c00e830916c6))) (q (q (w 0x840f181f5009e 0x7c000813d139a 0x12c25884b300f2 0x1ee00d80190616) (w 0x8600c80010041 0x3440618c5b06dd 0x1ba2042c30b0b7e 0x40c3ea8167108a)) (q (w 0x17cc26e408b8966 0xeb41338617040a 0x3362ef823f050a 0x1a6435786890e8d) (w 0x6946b388370526 0x3ce00f808f170a 0x15ec06680750ca5 0x12cc04580f3076e))))) (q (q (q (q (w 0x7c042804f05de 0x1ec01081e30962 0x1e400f8001027a 0xc2c02584b10966) (w 0x12e2010c01b0032 0x30c34c86d30212 0x3304528836f11a6 0x409e80210ed6)) (q (w 0x12c25884b3003e 0x6600d80190616 0x1b0438683f50795 0xd3c3e8401b8172) (w 0x21041ca880f022e 0x15e4274801b101a 0x30dc07886550b4e 0xbbc25987610f7a))) (q (q (w 0xeb40c4401b9026 0xb24266880c8043 0x233409885a709ba 0x1ee17788510be6) (w 0x12cc3b080210035 0x1e9c409807b0c2e 0x4f425980790032 0x12c4025801f0002)) (q (w 0x6fc09483a28033 0x425983a1125e 0x6e00c81cf0386 0x5ac0958389186d) (w 0x6c00084b3125e 0x14a439440018032 0x4542872107d6 0x10c200cc0010e4a)))) (q (q (q (w 0x21442f988cd0382 0x2a1401086170037 0x1c6400c8b208097 0x12c4391813d0096) (w 0x40eb87150e5a 0x12e12d8bf48033 0xfac30e872916ca 0x7bc1f686910dde)) (q (w 0x2160e98ca680f7 0x177c045c07b0e4e 0x1cb425887230e42 0x19da05cc0010e4a) (w 0xaec16e87870586 0x7ba066c2ab0c3e 0x261c39384b911ce 0xaac06682e30182))) (q (q (w 0x4f405c804f1106 0x1c5425887230e5a 0x6400081d70e4a 0x22e390808a8173) (w 0x220c4c389d10041 0x1c644b3808b009e 0x4f42ef80190172 0x1c5425887230e5a)) (q (w 0x438e81d70e4a 0x1e40758d208033 0x82c394408b8962 0x2a14045872507d6) (w 0xb72045c0010032 0x1e407582e30542 0x22e04584b10032 0x75c396813d0039)))))) (q (q (q (q (q (w 0x329c04580010e3a 0x2c8200ec0010e4a 0x334441408b8002 0x12c403c808b05c6) (w 0x59c39a40b98002 0x2e424f87131106 0x1e400e804f0116 0x4f4392801901d6)) (q (w 0x12cc000871d0962 0x1c9c54280848033 0x12cc38a807900f6 0x1c8c39687210bbe) (w 0x6406887250272 0x6fa00ec0010962 0x74259816b0252 0x4590801d8032))) (q (q (w 0x1a241c4871280f7 0x220c01088370d32 0x1cbc09c87190e5a 0xe2444140218e2a) (w 0x1e403d802102d6 0x12c439184b30e4a 0x400e80190272 0xf6a00cc03d0003)) (q (w 0x2c8c2c984791282 0x56c00c80010962 0x11c44a0891c8033 0x58c33d841b0906) (w 0x6400084b106c6 0xb3a000c001007a 0xb5a00cc24d040a 0x2d8200ecacd0d06)))) (q (q (q (w 0x7c3fe82d907d6 0x1425885b70fd6 0x9bc59240218002 0x361c03a80eb198a) (w 0x245c6a484810292 0xfcc09980370c8a 0xde0008005047e 0x21e40b9817507a9)) (q (w 0x1ee1f980b30c1e 0x20dc32d88e90959 0xdc4728085875a 0x12c434e8001000a) (w 0x1ec22787610fa2 0x14258869d0042 0x1d7a010c4b30002 0x12c400f8335006e))) (q (q (w 0xdc16d408b8966 0x16ec000800505b2 0xd5a01bc5b7009e 0x4dc00d865f04d6) (w 0x2ce2dd817916ea 0xfac32b8dcd0f21 0x2e632d8699095a 0x8fc0ce814912ad)) (q (w 0x2e434586568183 0x1ec06088370d32 0x1ee2db804f0166 0x8fc2db8855009d) (w 0x1ec07f8b8102f2 0x3fc00d865e80f7 0x23a43d387bd095a 0xdc03d88130fa2))))) (q (q (q (q (w 0x16ec0108001000a 0xb6450940218116 0xde2db804f0966 0x20bc27482cb0ecd) (w 0x214434f845907d6 0x1d54256865f0cc6 0x36041d080370cc2 0x1dac3ac876114d2)) (q (w 0x16dc027808b0042 0x862598001000a 0x13c2738b1302bd 0x8401e85b707e6) (w 0x42a010c001000a 0x16dc2dd804f1b02 0x4002802119b2 0x196c13540218966))) (q (q (w 0x1ee5778000806f 0x22e43b84850c1d 0x148a059c4c1188e 0x2e6009837d0296) (w 0x1401085bb0165 0x22c3de40b38002 0x13042dd8001000a 0x39a059c0210166)) (q (w 0xfcc32c40c197ea 0x30414385df047e 0x2cc0008005050e 0x12144f583208183) (w 0xfcc43b807705ca 0x1410a86e10002 0xd5a03bc4c10002 0x130400080050116)))) (q (q (q (w 0x1e9a066c0210182 0x3343e887bd010a 0x142588077003e 0x30405980210002) (w 0x130404540778b76 0x40028077007a 0x12cc53440778042 0x4002808b00ee)) (q (w 0x3362010c0210982 0x12cc027810b1b02 0x400285b70b76 0x7ec13040218042) (w 0x3d4000407783fa 0x21413c82de810b 0x840008b5d050a 0xa0c0f889a8810b))) (q (q (w 0x84000808b85be 0x3065ae80008167 0x30405981b704f1 0x20c2010c021010a) (w 0x12042c1b51046 0x3692010c0010042 0x84000830706c6 0x177c32780188167)) (q (w 0x100c32885d88033 0x32d2066c02107ba 0x3242078c40306a6 0x102412c81d9050e) (w 0x8425f87c50dc2 0xb7c079c001000a 0x1c207ac03d0002 0x11d413b81910d26))))))))) (q (q (q (q (q (q (q (q (w 0x3cc1ee86e10906 0x1401084bf0f8a 0x1c607a800101ca 0x15640c984830e55) (w 0x2bd464681eb00de 0x80c059846d1626 0x199c07a80e500e2 0xd7a037c0210002)) (q (w 0x2c419783bd04a2 0x9bc03485d90722 0xfd424184750a62 0xd9c0498b330482) (w 0xe0428d83a7078a 0x21fc26180eb0ede 0x1ebc15086010806 0x12c42ef82f91232))) (q (q (w 0x13fc00080050042 0xb7c66c8103031e 0x12cc00080050042 0x5f403784b1066a) (w 0x2ccc03d40718042 0x2e0c511407b850e 0x16e40a4839d14aa 0x24c02c824100d2)) (q (w 0x1ebc57780eb078a 0x12c419a84b30bbe 0x84333807b009e 0xb7c66c8001000a) (w 0x1c403784b30002 0x1c42ca8c3680b3 0xf1411e8b3280d3 0xbe4577887f115a)))) (q (q (q (w 0x1a403d8001000a 0x199c000800500b2 0x5f403f40598042 0x3fc10740698042) (w 0x1ee695800080e3 0x130c20482a70a35 0x8420180cd0352 0x1fe1118001000a)) (q (w 0x111c47d83eb0715 0x9b413780350086 0x1e9415b850f04ae 0x238c39582b30a36) (w 0x100c2ef849308ea 0x1403f8097019a 0x12cc0818cd90002 0x164333806900f6))) (q (q (w 0x4fa049c06f0042 0xd7c223865b11a6 0xfd45bb826f0086 0xb0412b826d0722) (w 0x143c3b7851b065e 0x2b7c21b8b510bb2 0x400285df12ee 0x33401084030966)) (q (w 0x23a411540098012 0x1ef43b087430f4e 0x2423a80930a36 0xcd42598cd90206) (w 0x1fc04b84030962 0x164010866700f6 0x1a4000800500de 0x29c2004c02102fa))))) (q (q (q (q (w 0xba400c869103de 0xcd400080050372 0x1e3c122804f0962 0x1bc258833500e2) (w 0xe74004804f00b2 0x42a00cc0090966 0x13c25980190b72 0xf40048c370012)) (q (w 0x255c241851a8013 0x8fc01082a51992 0x2400cc001000a 0x8646b8b3c8013) (w 0x24000808b0009 0x406080088003 0x99435540018032 0x465f4005897a))) (q (q (w 0x660008a388013 0xf8c2f884570315 0x13e3dc82d28087 0x178202cc009076d) (w 0x195c1ef40698002 0x1ee353833480df 0x1fe0fd844d0ef9 0x2fd2045cc61076d)) (q (w 0x13043c087bd1a02 0xd5c2dd80190127 0x25e0738a350b76 0x1d0a058c00118c1) (w 0x2b92059c00113fe 0x48c5cc40c18c82 0x28cc1ab40cd8002 0x25f40f38bcd0f7a)))) (q (q (q (w 0x39600087c90292 0x1dcc39c83990b79 0x3ce0008b99002e 0xefc52e88dd1aa1) (w 0x12a44ff848d07ea 0xe540a4844f01e6 0xedc3e080e5066a 0x1ef400087c90162)) (q (w 0x327400c80970f8e 0x113c146826a81e7 0x1f1c3de800101fe 0x1b7207ac79d066a) (w 0x13ac3de845902aa 0x1e7419180f50f86 0x1f04072833501e6 0x25c00c87c70f92))) (q (q (w 0x159c67840e58292 0x14dc25489ff0baa 0x42a1874d1a2a 0x3d606686a681e7) (w 0xd7c4a981990519 0xcd43ca80010292 0x5245cc83e501ea 0x2c41db83170622)) (q (w 0x159c3c041038002 0x40c05980d912d2 0x53c0a480b101e6 0x4440f580dc81e7) (w 0x2bd458180410e5e 0x354c56540dd8926 0x1a34276867d10e6 0xfd41df8a5d0dca)))))) (q (q (q (q (q (w 0x12f406e848b091a 0x295424c86ab0c56 0xcd41f68325045e 0x2e6407a801707ca) (w 0x5440a9814912fa 0x1e0c41382c70622 0x2054000814f0e9e 0x84206ec0f31066)) (q (w 0xd746a984d505e2 0x12f4332867d10e6 0x1aac31586910d1a 0x18bc192822f14ba) (w 0x54c1f5877d1042 0x12341fa83bf02a2 0xcd41f884a913fe 0x2e6407a83e5002e))) (q (q (w 0x4163814f0292 0xedc320880e81e7 0xc4414080f30012 0x306060882c81e7) (w 0x25c00c80dd01e6 0x1ea06ec00101ca 0x25c403dc0eb01fe 0x40e1ec873701e7)) (q (w 0x20cc3c782e901e5 0xc4406e810302fa 0x524072814f062a 0x28cc52d40dd812e) (w 0x3ce1508c2681cb 0x292a081c3b50a05 0x40c44f41098002 0xa8417041038a5a)))) (q (q (q (w 0x2b92085c00102ca 0x269c16a4115811e 0x429680e4822f 0x99422580a681cb) (w 0x14341ba8160814f 0x25b4197822d0786 0x271406d8b3511c6 0x1942c786a7024a)) (q (w 0x36e000821d03ce 0x3274072c1e701c9 0x147c13788008253 0xefc296853717ea) (w 0x2c41db808f14fa 0x1f040948335072a 0x12f433686248263 0x67c30b898f03fe))) (q (q (w 0x4cc2c880588267 0x4a419a83950262 0x4a60ca87c70f82 0x1e542d1830f06bd) (w 0xedc0cf88370cb6 0x2c41db808f0162 0x6404b80dd0252 0x2432083b68263)) (q (w 0x1af457241338056 0x10ba09ac0011056 0xefc24483f516c2 0x19041fd862f1822) (w 0xcd409a8009076e 0x19f430b88cd0266 0x67c41b86990c32 0x408a41338002))))) (q (q (q (q (w 0x4c40948133022b 0x4a604b80dd0032 0xe4c37b83bf14f9 0x5dc4e2844515ea) (w 0x6545cc80f5019a 0x205407ac00103ce 0x195c5d88a5c8267 0x4d60008b9907ca)) (q (w 0xe5453e83bf102a 0x233434c8133066a 0x209c0cf8617106e 0x4cc5f8808a8267) (w 0x20cc0608001032a 0x6433381290f92 0x22e00080dd012e 0x1c4060c0e50669))) (q (q (w 0x3ac08b8c9c8253 0xa0417480db81b6 0x6540cf88370cb6 0x196c06d413380ca) (w 0x19603282e9032a 0x2f744b680391735 0x67407589c5088a 0x14fc1408065106e)) (q (w 0x4cc03a808f076e 0x65410e81e70b1e 0x4c414040658002 0x4ce0f78c2c81b7) (w 0x1ef43d388e9022d 0x185c46680db0266 0x19419a8071033a 0x25c04580dd0032)))) (q (q (q (w 0x199439f40658262 0x12e411486a300e3 0xf0c37b8493094e 0x4942238463102a) (w 0x3fc07783350e5e 0x1ecc174811701d6 0x1943e488330ff6 0x19604b80dd0116)) (q (w 0xe942c880f3076d 0x40f389c5088a 0x48c1e288b88117 0x36e353856f16ae) (w 0x1eba06ec10b076d 0xefc09a40f38222 0x233433e869907c2 0x42e30b8619106e))) (q (q (w 0x2e640fa80f31105 0xcd43e38c371706 0x42df814901b6 0xf1c029806a81b7) (w 0x22c07a405387c2 0x1f1c0ca8667019a 0x19406d85bf186e 0x67a035c019012e)) (q (w 0x2fc406e408b8216 0x2e0c51180eb0116 0x1f043e38195186e 0x36c035833514aa) (w 0x25c03285bf0032 0x14e07e805280d7 0x1ae03285b900d5 0x18608981c500c1))))))) (q (q (q (q (q (q (w 0x220c1bf85c31605 0x16fc3de84af00c2 0x7cc249879d0f8e 0x15bc05489d3078a) (w 0x19400c81e70d4e 0x40a4806b012e 0x1b542e18c6280c3 0x1ef45c1808b930e)) (q (w 0x184054c3350f8e 0x1ac191879d00ca 0x111c2ff801480c3 0x1dfc2f585a5017e) (w 0xcec2e1820910a2 0x33dc5088617066e 0x1942df819d05aa 0x1f1c3b987bf0f72))) (q (q (w 0x184191879d0f82 0x18600c806b012e 0x127c37b84a70e71 0x111c23187bd0786) (w 0x3ac07781250e36 0x1ee4032809700c2 0x2a403583230f3a 0x1ac032879d0646)) (q (w 0x2a1a030c0650b72 0x3c439d4065889e 0x42a035c7b5029e 0x3940cf833518b6) (w 0x1f6c05883b7011e 0x1f7403580190faa 0x25c03087b50b72 0x23340f780c08153)))) (q (q (q (w 0x2a4094819d0c2e 0x1ed42dc87dd00d6 0x25c00c87d50fb6 0x1f4460c80610fa2) (w 0x3643c6406180c2 0x51461b8cd90376 0x1ae03081c9032a 0x5142dc817d0281)) (q (w 0x1ac0ca8cd90f6a 0x1dc113406180c2 0x111c2af406b8c7a 0x2a601e8060812f) (w 0x15a421c843f0b59 0x290a05fc00103ce 0x13c1ab40c18002 0x1bba027c5bb01ce))) (q (q (w 0x12a442b40cd96ba 0x36e2dd8c9c81b3 0x101c0d183131b89 0x42e2548b1c81eb) (w 0x1208bcb5d0e5d 0x52403d40058402 0x23c6ad8c2c8247 0x16ec18b8123062a)) (q (w 0x203449a8d5a8253 0xc5418b81230252 0x1cba091c5bb032a 0x30428684630216) (w 0x42e0f38af50dee 0x2714085817717b9 0x1ec2c781e7024a 0x23fc0778019032a))))) (q (q (q (q (w 0x407f833501d6 0x3d203dc5b90b76 0xedc211810b811e 0x20c14a80048253) (w 0x3d416884d10112 0x20344078c0d1082 0x17cc4c781290b76 0x48c03d819d0c2e)) (q (w 0x6400483b70272 0x1609c8b7f007a 0x1fca003c0cd000d 0x71c0ca80070506) (w 0x11ba003c0050386 0x241c4968a710952 0x65400383b71ab6 0x183407f81b50032))) (q (q (w 0x52409c80ab0062 0xc5c18a8005032e 0x246ad83b6800f 0xc5418b8007101a) (w 0x183407f8019032e 0x4e400280ab0062 0x260ca8084800f 0x64538812b0e8d)) (q (w 0x1ec106810a80f7 0xc430680ff037a 0xedc00381390156 0x1ee00285bb0012) (w 0x1ec606893501e9 0x3fc0038009076e 0x14018860d0156 0x1600c81950272)))) (q (q (q (w 0x12003c1490d4d 0x109c16840058212 0x684026820d0112 0x2630e864f033a) (w 0x2d6a026c0051939 0x13040738781050a 0x2dec0e5407b8a6e 0x186431c82610466)) (q (w 0xedc1068591033e 0x1c6c03d800718c2 0x3ac07f80ef066a 0x643e087b9032a) (w 0x1402681390f3a 0x2c402640078002 0x8ec001829a8107 0x17cc316863f05a2))) (q (q (w 0x91c17686170bd2 0x35dc4658b651b92 0x20c1db820d0b22 0x1efc0ca800700f6) (w 0x1e7400c87c10ee6 0x1401e87c70272 0x2d7419e4003809a 0x1ef40ca800300ae)) (q (w 0x162c1644003800a 0x2e2003c2ef000b 0x1e02026c00d0022 0x130406d80e71616) (w 0x1ee04c8b8c80af 0x15a041c0031425 0x1e22027ca35009e 0x4007816f078a)))))) (q (q (q (q (q (w 0x292c00189ba80af 0x100c28d40858002 0x1c2a044c1e71356 0x310401a83ed00f6) (w 0x14fc1f580d30d7e 0xd600081390136 0x1ca4348864f0309 0x24fc35f8baf0612)) (q (w 0xfac0698821191a 0x22419a8035076e 0xf7c000804f010a 0x13bc0034035892a) (w 0xcd41ca82350e4a 0x203440988410112 0x13c01a880f186e 0x292c0008a39007a))) (q (q (w 0x42409c8b7f0002 0x1c6448082800f 0xc50f8760806b 0x292c0038035101e) (w 0x422140038002 0xd60008444800f 0x1242027c0010919 0x4244407b8002)) (q (w 0x21600081ac8107 0x2642044c0010355 0x44e940b98002 0x3d600089be819b) (w 0x2d9a085c00115d1 0x42c641238002 0x4ae0008c068253 0x25b2098c00117a9)))) (q (q (q (w 0x462141338002 0x4f60008bdc826f 0x2b0a0a2c001175d 0x4689414f8002) (w 0x54e000887c82a3 0x27020aac0010bf1 0x44a1415b8002 0x5860008b9882bf)) (q (w 0x33b20b1c001071d 0x44ff41658002 0x5de0008b3082d7 0x322a0bcc0011155) (w 0x4028417b8002 0x5f6000873280a3 0x267a0c4c0010f11 0x414b418f8002))) (q (q (w 0x56600081588323 0x2dc20c9c00109e5 0x429a41958002 0x6660008608832f) (w 0x27120cdc0010949 0x40d9419d8002 0x68e00081ec8343 0x1b20d4c0010519)) (q (w 0x13ac39440018002 0x13ac184406d830a 0x6ae12a821e830b 0x28204ec09d076d) (w 0x2641db40a184aa 0x6b612a82208133 0x16220d7c2551225 0x4dc1db41b384aa))))) (q (q (q (q (w 0x6de64a83b6826f 0x1b7a0dcc255051d 0x95425141bb84aa 0x70612a8780837f) (w 0x142058c0b1076d 0x5f41db405184aa 0x71e12a83b882fb 0xeda0c8c191076d)) (q (w 0x26c1db41cb8762 0x73e10b83b68137 0x74e006801106ed 0x1320ecc0310c19) (w 0x424646404d8702 0x7ae082808483c7 0x6d404287e70dcd 0x1844dd41ed8062))) (q (q (w 0x18453441f38006 0x3c44d141f78006 0x7a0ffc7590ec2 0x1d8402580e5105e) (w 0x1cc413586630d3e 0x7cc0fb81ff01e2 0x1843b58759058e 0x173400f404b8006)) (q (w 0x12c0e08ae10976 0x7fc135865b0d5a 0x7dc29b8759058e 0x1843b5876503e6) (w 0xc030839d0006 0x1861c989208097 0x6dc12981e118e5 0x6de32d836104de)))) (q (q (q (w 0x7de102826f0cb9 0x36a0ffc0031849 0x197a049c5bb0126 0xc8c3da88850dfa) (w 0x1f1c2758003058e 0x7dc1b04201841a 0xc34332864f112a 0x113c22c8a5f0dba)) (q (w 0xba41638ae1003e 0x2cc1988a5e83ef 0x17ec5a484091266 0x24cc00240b3802a) (w 0x2ca002c7fd0e4a 0x32340028099028a 0x210457087fd072a 0xba41f587bd101a))) (q (q (w 0xb1c04d804d03fe 0x2ce0258093161e 0x67443285190265 0x272c2c7811f0172) (w 0x2743e18b0f009a 0x6dc39f87488173 0x61434888d30cca 0x2e400f8c8d028a)) (q (w 0x208435f809d03ee 0x2cc3e1880f01a6 0x26c04981ff05d2 0x276587804b058e) (w 0x75c09b86270029 0x1f62059c1b503b6 0x22dc082808502fa 0x21041ca8005026e)))))))) (q (q (q (q (q (w 0xba4059880d101e 0x6d401881d903fe 0xb1c04d8003013a 0xa04587804d0096) (w 0x21ec18988f6800b 0x217c13d820d0402 0x1ad2026c8850cb6 0x5744ad874900e2)) (q (w 0x67425d81310726 0x163c2ff811f006a 0x34c35f87c31396 0x1b4464830880e3) (w 0x21b464681451042 0xf94038801f072a 0x208406982e90d7e 0x7a036c2c710d6))) (q (q (w 0x12a42b7888918c6 0x5bc19983c50926 0xc1f587c300da 0x1404981ff0096) (w 0x134407406d858e 0x7fc174806d101a 0x2252026c0050126 0xe54436406d861a)) (q (w 0x113c17484eb041a 0x4a426386a480e3 0x219c254815d0666 0x2760da8003015a) (w 0x12a40ae833309c1 0x1c40698d310e16 0x7740ed81d7013a 0x7640ff81b50096)))) (q (q (q (w 0x1c60498005009a 0x3e40808087014d 0xe542fa84d310da 0x203c606884104f6) (w 0x1c43bd880b101a 0x1340ec81ff05d2 0x161408005058e 0x55c0f5404d8162)) (q (w 0x64409b8339002a 0x1c60da81db03ae 0x195c046841105ad 0xf9c12f850114ba) (w 0x193c347869f07c6 0x113c35a86b30c7a 0x9bc072801f0b9a 0x1f6c3e8820d17ea))) (q (q (w 0x1ed43ba87d30faa 0x12ec04982c70006 0x29e002804d0382 0x2b61c980eb0069) (w 0x2c6002809301c9 0x7c03285cd1019 0xba432d86ad0162 0x14b429b82c704d6)) (q (w 0x1402681c10976 0x1ad42e640b1814e 0x394137801f09f2 0x2c43e3882517ea) (w 0x12ec04982c7014e 0x29e002804d0382 0x6ac51683bb0075 0x22444f810314b6))))) (q (q (q (q (w 0x1a3c0f780eb004a 0x1f6c3e885cd0d66 0x12c16380030faa 0x12ec29b852d0126) (w 0x6d4002804d0382 0x1692012c0a703b2 0x1994369835b055e 0x9bc2e686b50d5a)) (q (w 0x2745fa82e903b2 0x7640ed844f03ae 0xd6a044c1c10976 0x9bc332864f00da) (w 0x30342e68bf50d6a 0xba404487bd101a 0x12ec049804b058e 0x764002804d0382))) (q (q (w 0x11da012c025014e 0x14053802501e2 0x1ac2002c0030126 0x1448640258006) (w 0x960028024809b 0xb1c00f87bb0115 0x2b44ad406d85d2 0x83446086ad059e)) (q (w 0x1f242d7806c8113 0x1b60028025009a 0x4f401c81cf0b29 0x39c28381e7006a) (w 0x78467c85528073 0x21b405d80b709d2 0x2640e582050326 0xfb466e849904b6)))) (q (q (q (w 0x26c01c801f0fd6 0xe62dc8a710a6e 0x24e419b805f0931 0x12ec044865b166a) (w 0xba4001858f03ce 0x234c00e405f81ce 0x318c461865b082a 0x382200ec2e9166a)) (q (w 0xc3418781e10102 0xf8c1f3801d066e 0x1fac1f68cdd0932 0xe4106805f003e) (w 0x16a4538806d0b72 0x12c163800301ce 0x94174804d000a 0xc6a00ec005186e))) (q (w 0x26c03881d30362 0x17e2048a528073 0xa4c07581591166 0x5741748895059e) (w 0xdb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118761685508243),(1,1581242),(2,1139547060603142199),(3,118761685827734),(4,8782565639842110285384908540207126),(12,231),(13,1042382087327481035551121268758),(14,9150620990736934821920),(15,14362787926),(16,26296202859673312393682958),(17,124836680528061379620634655),(18,1117019163907850295),(20,14429347855),(21,131955825238128),(22,1080982120619196528),(24,1761313),(25,106115422699634),(26,118211594469526),(27,124528694558242137040150560),(28,4888630224933278519568443248066593),(30,2039994),(33,7139717695721933691194562373222425),(35,64986662652269243676156042),(37,1117019163908620343),(38,1117024664419778615),(39,14765605018),(40,1035946124077326383),(41,6774540230343949939245670583123982),(42,138548935024668),(43,117658415620211),(44,46),(45,106115422830706),(47,53802991944128608395747442),(48,13208765039629923311654),(49,2398324453402820730905),(50,4888650045269840319408095535497248),(51,7932942225441410826304),(52,238),(53,1072086299564922611997035716622),(54,28319404333626933463414081344780954501784982183974),(55,106394622792065170369339424),(59,166029410197518),(60,963870386419859479),(61,14094516378),(62,277330306866150151540575690786),(63,11142914320168420458531),(65,14765670602),(66,87971601793174),(70,1751926095852224527),(75,1139547609687277657),(79,16913399923),(80,648596970684858415),(81,100615985537177),(82,14508844018487257410486286),(84,12886425631),(85,12214255649),(90,36572035410387666330664985),(94,3083225875400515832252913238269984),(95,9335174024062515560562),(96,14765670605),(97,6957173539756478022558477596229657),(101,16107372568),(102,14094540954),(103,1035933478015516705),(104,139102583791803),(105,16107331696),(108,1139532212363747361),(109,16107651187),(110,6752183937449906151470),(111,7932942212246935855218),(113,8855301933930013384768),(114,9335169526511208947826),(115,16912957555),(116,124258908258418),(118,1072111387911702669827462397966),(121,100615582703730),(122,16980222106),(125,247723820377620494),(132,241),(133,14765482123),(138,253967),(139,1135013219506552856),(141,1139540461721452699),(145,824246703410593939),(146,118761685434482),(149,6752224487990373728342),(150,139103389196475),(151,1597553),(153,1139526168003281090),(154,3925396699438739902853580730893532985593356320),(156,1581239),(157,138549069242398),(159,103371643899066700337438802),(160,1135012669817847841),(162,87421443252359),(163,102816283877515),(165,94018043199622),(167,675620217716523094),(168,14094393483),(169,8486470663287348846742),(170,963873134192189555),(172,716158662482206859),(173,87421711687819),(175,824246703410520199),(176,1035928528602734689),(177,9150666050926625734753),(178,824246703410593945),(180,8855279415932480438384),(181,139102315061402),(182,1135009922716500082),(187,824246153520504977),(188,842260551761551505),(189,118761685377159),(191,886458763679773548573985464342),(192,4132543599405718667321),(193,3813556026193075980536481566605326),(195,309521583406471140555536924704),(196,963881381267652723),(197,123323420671525002857349152),(199,824246153520488583),(202,824246703410585742),(203,9334926302439818911901),(204,120960037904541),(205,968376734893351047),(208,716157013214765191),(209,102816619323506),(210,3800466176179932749849),(211,7464223873909382567510261006434338),(212,97021979058146242017361942),(213,126456052375599),(214,126455045472303),(215,1035943925054070831),(217,8486344548204063637551),(220,131953274781743),(221,69520134534365949092315183),(223,8486344547652093501487),(226,1035946122064060530),(227,69520134538887691735285807),(230,105563586494497),(232,105563586428961),(235,83567246057496),(236,704545),(239,34154552733070276901994527),(241,144),(243,14430134386),(246,6715330999843625779233),(247,12618117938603604238358),(249,136355549495454),(250,309521583406453126157295681561),(257,136903694426226),(259,20106906153539448682002546451022028822),(265,1080969474289303585),(269,9150296712868308394014),(276,138550948626460),(279,1823976541990764550),(280,968374535333167168),(282,139101174235289),(295,614090803521047506708350033967),(305,5030513005692654229136397750763550),(306,1841990940500246534),(318,1080969473349263407),(333,1378164162030886930),(336,12282388594),(338,12550824050),(339,12013690994),(342,1824012830304206920),(349,846779546632380530),(351,1364621477110136854),(354,106115490013360),(356,12618117929805699014681),(361,139104396042434),(363,1747451636638908488),(378,6490995052982603582574829605486622),(379,1080943082922696719),(386,139104932610241),(396,8486213928416270622745),(398,105563317084184),(410,14362820694),(415,864774695634083871),(418,31133418915257762749554702),(422,255032575083620988169172074518),(434,10201473048),(439,12618009843414642122777),(440,963873132916768832),(444,16913195123),(450,57127316186261854995341326),(451,968358042658750560),(454,1139547611030405303),(463,14942425704640249831496),(469,106394807264022701567303712),(471,842273747042017394),(488,896319142465953906),(500,102815008768139),(503,126453501796454),(508,1522279351851835410),(509,106394327558604793578184736),(510,14351814606019314769930),(515,16624574865262352122691598),(517,963886882650996851),(518,13208337187767973240879),(519,139104932872306),(527,1116998271308333089),(532,1080990360916385863),(541,16913399932),(542,9335174015815440154808),(550,11142342363015744405542),(553,1121496924475826326),(554,138555109621880),(556,113643491624268673533354039),(559,1072086299564922611997169942559),(560,1121515618656944322),(561,977399330331181209),(562,131950657454192),(565,34458075653723773915750434),(573,1139516821147566234),(583,8855256894083166822423),(588,138550948528144),(597,16912613491),(606,23757471843),(607,15504007282),(608,15436898419),(611,5903674260600472608903),(623,129757875617906),(656,129755929460851),(659,13023964330318157512736),(663,1099002567986659442),(665,80273610948721),(676,1892567),(679,124808731189362),(687,1139547609688113266),(692,139104933027954),(693,1121512317907263602),(704,279800745413397015364444094489),(711,15168364658),(715,6899906522572792053874),(725,2398324453952106733582),(727,1974487),(730,9335174025160617844889),(734,224308694499386),(738,57128054056024804384047118),(742,13208332681419566800943),(744,139103389048946),(756,1747451633954258978),(760,1842027226129039394),(761,3449143),(765,87421577379936),(781,1121530462063755417),(782,3547423),(791,1080990361923018823),(796,3481903),(803,819741997224288271),(810,13872496542762075086873),(811,12987052816778924843040),(816,9150449851754554531870),(818,3547457),(823,2908499),(828,3383631),(829,136903292051570),(839,3514711),(847,3514721),(851,118207835979890),(852,139104932913266),(855,106115422896285),(863,1080944184179867760),(865,463043376060961994285355622414),(866,3481969),(875,1116972981198831736),(883,87971601793166),(885,56523849616816649693036575),(894,1042382087290659613793833115686),(897,842273747041992818),(907,846779546565034098),(922,842273745968218226),(937,136349643120727),(968,9150666030035837517881),(969,139104932790425),(970,16980516913),(971,102816619257970),(983,100615582826610),(994,15503868018),(1023,106115490013344),(1037,1139543207480066078),(1051,3383583),(1056,1117019159009239136),(1057,1117019161626460249),(1061,2941215),(1062,19647110820264355939172366),(1064,3449209),(1065,299615645461891771489036132384),(1069,139101174431920),(1071,3383599),(1073,7158178974346951868550),(1077,8855473083357954695207),(1079,136901748514951),(1080,19647110820272602343530518),(1081,3481959),(1085,11142297321521979711530),(1090,11806425149669892284448),(1092,8855301932278463569979),(1098,11437526296992653131814),(1100,115462278439071),(1102,10551974489564368805902),(1104,968361891486376032),(1105,1139543212849643722),(1106,19647258394216945615552526),(1111,851266649558089786),(1114,864771402066083904),(1115,80273610948704),(1116,837749804301860922),(1120,3383607),(1122,279794095952431733781381193750),(1123,19647073926779507122053142),(1125,16926990828142991851642902),(1126,3449175),(1127,2810143),(1138,1117010367546597430),(1140,1116998272918749241),(1142,19647258394225192691089440),(1144,138552827338838),(1146,1139516821147631770),(1152,824246153117778006),(1156,118208238706835),(1169,19647110820264355939139598),(1173,14508844000472858901004302),(1175,105563720712225),(1177,136353804386393),(1178,86867861430287),(1179,105563317993505),(1184,12550873242),(1191,100616052662419),(1192,132507124990001),(1193,19647258394225192691040270),(1195,12550750362),(1197,13208332681418425950255),(1200,8855301933373747224606),(1203,1116998272919207993),(1205,1080950779504091151),(1210,873801694353555615),(1211,16980476124),(1219,37783396393906147640672288),(1223,3449191),(1230,87421510402190),(1236,12953452704),(1244,1139543211440177346),(1245,16107421726),(1251,103366643605651),(1252,9298239982621621100591),(1255,26599578134303431016529942),(1259,102816686727334),(1263,11806479192865420607517),(1264,103366643826847),(1266,1022432576684834975),(1276,873798943695364234),(1289,131951999328286),(1293,26599578134303431016497166),(1301,10551929453568162258970),(1310,131951194357894),(1316,1139528917520498842),(1320,1035914781552861214),(1322,1135033562417520711),(1326,1540287703315832914),(1336,138553901662310),(1337,8560262145931733958791),(1370,11806461196059701379097),(1375,7933018794883762348185),(1380,1360122824748253201),(1404,139104597409985),(1406,1139543211641413819),(1412,139104396001450),(1417,1121515617918664857),(1430,138554572169328),(1437,1139516821147631786),(1438,10551929453568162258958),(1444,87421443268750),(1445,106115489857689),(1448,16980345011),(1456,1117024663345430617),(1458,1288055334098952214),(1471,16107618358),(1474,10551929449170115747865),(1486,14905419607257471377442),(1490,36574286124867380379582496),(1508,8006855301971831169081),(1517,873796744135131270),(1529,5387070839943407607833),(1530,16980517040),(1538,963870386017198219),(1542,1035927976296177703),(1545,12885827648),(1549,1035927977437028391),(1551,34154552733070276633559054),(1553,13577312604388730609711),(1554,16107700288),(1556,10604126238),(1563,16912957536),(1565,864777994169081871),(1567,102816283967647),(1592,4665429632826924035383116312084502),(1597,968383331963191431),(1606,1966224),(1621,139104932954299),(1626,139104597450940),(1632,127004197142558),(1639,119311374590104),(1644,105563720744993),(1646,1135033558256771143),(1648,101167351849095),(1652,15435964518),(1662,96723215973969593341706272),(1663,8855256894083166642233),(1687,31131906138136776894832665),(1689,139100771729562),(1701,9150620988537844391975),(1705,12322888959833321889823),(1723,1771099121151472033814),(1764,14206428078128464511811598),(1784,16980074653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3e4209866f07f1 0x10cc21785a5097a 0x21cc34786d30b9a 0x1c6325864d1182) (w 0x16e40ac805f1171 0xb3c036829301d6 0x131c52a8071112a 0x8a424c820d02ba)) (q (w 0x75c01c80e714e2 0xba40ea81dd03b6 0xc163844f004a 0x6d402680050096) (w 0x1461b801d03b2 0x1601e800508aa 0x60200ec3f50105 0x6400240258892))) (q (q (w 0xe60f28c04800b 0x102a025c525034d 0x5ac0c6842101c2 0x24cc05e404d8952) (w 0x26ea02fc80f101a 0x3232036c0030152 0x2ad43944081828a 0x1f5c0c781451112)) (q (w 0x58c08e80dc8107 0x1eb406d882b0032 0xf4036800507d6 0x9f417b80ec8113) (w 0xc3eb86650106 0x143d6811d0f86 0xf8404682d68107 0xefc1e480c90822)))) (q (q (q (w 0x4d40f7806f085e 0xac19a8b610c5e 0x1a0434886a307ce 0x1b441081630106) (w 0x143d688190efa 0xfac415808901b6 0x214a037c03d0032 0x4940a9844705c6)) (q (w 0x17ec0b2408383ce 0x17c646814503ca 0x203c00187d10106 0x36c00287a700da) (w 0x1bc4098059101a 0x484086805e8107 0x1e9c03688130106 0xc03787d1000a))) (q (q (w 0x17e00c803d00b2 0x1b60bb815b0029 0x65402e894f0029 0x1b400181cd02ca) (w 0x2ac0f981b502be 0x24da02ec00500be 0x2ac00181d10146 0x1740f9800500be)) (q (w 0x4bc3f74003807a 0x58445b40038006 0xf61568b9c800b 0xc740af815b17e5) (w 0x62202ec1b5126e 0xa02fc07b035e 0x1b618580038212 0xa037c3eb11d1))))) (q (q (q (q (w 0xa7400140839be2 0x22e15180028113 0xa046c2a50005 0xd2400140938682) (w 0x26e12180028133 0xa04ec1750005 0x59c00140a382e6 0x2a60b88002814f)) (q (w 0xa056c3430005 0xcac00140b18652 0x2e619380028167 0xa05dc34b0005) (w 0x1b414d40bd865a 0x36e18f80028193 0xa06ec06d115d 0x42c00140e193ca))) (q (q (w 0x3b603685bc81cf 0xa078c1b30005 0x11ec00140f9825a 0x4164a080028207) (w 0xa085ccab0005 0x2bf4001412182a2 0x4b64e380028253 0xa097c67b0005)) (q (w 0x174400141319a66 0x4de59d8002826b 0xa09ec1550005 0x6fc00141518376) (w 0x5560bc800282a7 0xa0abc1690005 0x51c00141598e06 0x56e4ba8002828f)))) (q (q (q (w 0xa0aec7170005 0x2264001415f87d2 0x58e4eb800282c3 0xa0b3c5970005) (w 0x255c00141698e6a 0x5be2da800282d7 0xa0b8c9e10005 0x1b406141738d86)) (q (w 0x5d637580028187 0xa0bbc3d10005 0xcc0014179838e 0x16e02d80028067) (w 0xa0bec8f50005 0x1abc00141818f2e 0x3460688002830b 0xa033c0670005))) (q (q (w 0x30fc001418d832e 0x60e0c18002831f 0xa06fc0df0005 0x218c00141918332) (w 0x6561b880028327 0xa0cbc86f0005 0x66c0014199875e 0x6760d180028337)) (q (w 0xa0b6c16d0005 0xaec001402d805a 0xe02380028347 0x72004c06d0011) (w 0x1436b401d877e 0x11e06182c8800b 0x267202ec05d0399 0xad4162406d93f2)))))) (q (q (q (q (q (w 0x6be1748020834f 0xba460f820d19d1 0x8cc05e41b180b2 0x13605d804c8367) (w 0x5aa05dc5b70281 0x13a40b741418466 0x4c20b7cc230e4e 0x6de04c8cb50572)) (q (w 0x1ac2d586c902dd 0xc1408587d50a4a 0x1ae410881700b2 0x10407580af0075) (w 0x52c05281b90736 0x8cc04d83690722 0x414524808b0ffe 0x164068817d0206))) (q (q (w 0x1f5201dc0f50132 0x1ac412803b0362 0x6dc41080590356 0x216a020c765022a) (w 0x9ec3ea80af820a 0x1041378bf51042 0x35da020c059104e 0x1641bc88f101fe)) (q (w 0x16410681b70207 0x217c01b8758822b 0x8cc15c887b02fa 0x206c04c8b09196a) (w 0x16dc02c81150eda 0x1c03087da806f 0x1f5c38e84630f26 0x10f4037882a800f)))) (q (q (q (w 0x1c1b082e305d2 0x3fc4c7865b003e 0x18dc42f80eb01de 0x3d412f892b0076) (w 0x23c02c820d0206 0xdc4dd80590356 0x1e26085b70082 0x3fc02c81411b91)) (q (w 0xde047837911e2 0x309201dcbf500b2 0x60a030c26f015e 0xc1c30d801f01fe) (w 0x8342c980630e52 0x1afa037c09900b2 0x119c022804914e6 0x18c465872907fa))) (q (q (w 0x6bc00f8a490722 0x1bc27f882b0f22 0x1df440c80d30bd2 0x18413d827504e2) (w 0x9f407a8041041a 0x23c02c826f015e 0x104106803b006e 0x1c13780590b6e)) (q (w 0x2bc5fa8960806f 0x1c13780370eda 0x2dfa003c5b700b2 0x16dc00387b3036e) (w 0x24c082836a800f 0xde00381b50176 0x2d444bb85110165 0xdc06c804f0132))))) (q (q (q (q (w 0x5fc21a4007800e 0x159466e8434806f 0x185c2f988cd05a2 0x1ecc07f820d1456) (w 0xde447888270eda 0x1c0a480590b6e 0x1060f882348077 0x14dc451847f0251)) (q (w 0x15744218654808b 0xfbc0208727016a 0x8cc0d381368083 0x12612f826104de) (w 0x1d1c18280411a95 0x114024886b041a 0x185c30c88510c72 0x1640688029033e))) (q (q (w 0x10605381490982 0x14b445180db0235 0x2092022c5371612 0x1f5413d81b100d6) (w 0x11402080591042 0x12626080070076 0x83420385630b99 0x263c07f80590092)) (q (w 0x1c0a48a2b0c2e 0x2da027c059011e 0x1ca4231803f02f6 0x9bc3eb86bf00c6) (w 0x304a01fc05904fa 0x97c039803f04f6 0x186431c8049041a 0x13c00f8029033e)))) (q (q (q (w 0x274020804501f2 0x130402c80a70146 0xfe01d80070292 0x1c26080451375) (w 0x11201fc03f0076 0xec01f8b7f0982 0x1fc3ba4007800e 0x64003403b83fa)) (q (w 0xfe3ca8922800f 0x1061e2809b0a41 0x11600381391849 0xa4015808902e5) (w 0xae003804500b2 0x27402085d30161 0x1a020c09b01ce 0x16dc21d8019071a))) (q (q (w 0x1640448174808b 0x72024c139184a 0x1a8c6a98a5d07f6 0x117a00ec6810d22) (w 0x3dc0a6822f173a 0x7430e8b65033e 0x20843a48465002e 0x25ac415880316c2)) (q (w 0x309402488190efa 0x4e402c80830082 0x1140158019000e 0x1d845098007813e) (w 0x9d40214007800e 0x7634c801784e2 0x7ba003c109000d 0x14a015cb65119e))))))) (q (q (q (q (q (q (w 0x132022c0c5072a 0x336419f8049814e 0x13601881b501a2 0x1343ee811700a9) (w 0xc40ca81c3037a 0x1ffa026c5b7000e 0x24ba027c185015a 0xc40da8cd90092)) (q (w 0x2ec0034049800e 0x1341aa80498092 0x14e1808162809b 0x13402480d10275) (w 0x52003c0070062 0x7c0cd84610002 0x54c0a74001800e 0x16400089010342))) (q (q (w 0x282000c0070152 0x1263738085005e 0x2afc4ce8c7b0141 0x6b2026c059021e) (w 0xc04029812b19c2 0x1240fc804d003e 0x3d402080190002 0x1c02c80a90106)) (q (w 0x12608f81a08003 0x8cc026cc1b11d9 0x2f6c096818f065e 0x2e2029c05904f6) (w 0x1a202ac18f0b8a 0x22c02a40618a2e 0x9ec029899d00ea 0x16400a80d3184a)))) (q (q (q (w 0x14e003815f0032 0x42a026c27b0099 0x2c0b581890a22 0x2a4000842b00a6) (w 0x145c05e400b800e 0x164020805f0326 0x2c03480a9032e 0x1c000842b0032)) (q (w 0x267401c86e68003 0x4644ce400b8122 0x57c02c80a1002a 0x404f4039800e) (w 0x17e0d08c8c8003 0x73400581550029 0xbc018818d03a2 0x1c0da80850dce))) (q (q (w 0x63c030816080c7 0x4f400a8bdb01ae 0x214373802f0062 0x2a40008007036a) (w 0x57c00a4001800e 0x2845a44061800e 0x50a007c00f02aa 0x7e423182b7020a)) (q (w 0x20c07a8055004e 0xde4014899d010a 0x1c02c811f0092 0x3ac3a9801a804f) (w 0x1d4382899d028a 0x197c42f825d1592 0x23a43d388850cb6 0x9c00f83eb1026))))) (q (q (q (q (w 0x4612805904f6 0x1c029816b0466 0x12413e80268037 0x1c0298c2500b2) (w 0x125c01e8cfc804f 0xf9c10381a90936 0x1df440c848f0e52 0x20c3a480811056)) (q (w 0x9c00f8b61165a 0x16400d880f0f22 0x1c0008053184a 0x4c2000c0070152) (w 0x16dc3ee80570326 0x6e000800700ce 0xa4020819300a9 0x9e003805906f2))) (q (q (w 0x64c02a807500d9 0x1c02c802700ae 0x34c02086be804f 0x16dc013827b1392) (w 0x6e00d800100b2 0x1c00d811d00bd 0x600380a90002 0x7341f585b701b9)) (q (w 0x56c09e8015001e 0x1b9c017803100b2 0x40da80a9010a 0x2a40318b2d000e) (w 0x38a007c0070002 0x1b9c091816500ba 0x1c054800f036a 0xda000c1090002)))) (q (q (q (w 0x7a4484400f872a 0x6e03080070072 0x42400080d1013d 0x323200dc0010036) (w 0x9e003801b0092 0x14b40be82b915f1 0x9e000802706f2 0xa60f480950dcd)) (q (w 0xa401380d10955 0x2a400380010036 0x153c0594001800e 0x175c286850f00f6) (w 0x1e00080990ad2 0x273a00dc001025d 0x1c0a4847d012e 0x7c03c801b07ea))) (q (q (w 0x26ec354840f017e 0x542003c001125e 0x67405f8197024e 0x6e00080590032) (w 0x4bc287847d0165 0x157c04c85d7011a 0x26e2013c40f0ad2 0x2fc0138007199e)) (q (w 0x1e000801b0d52 0x407680231851 0x217c01d805904f6 0x16461288850cb6) (w 0x24bc00389670b7e 0x8200dc001005a 0x1d9c4b587ad10d6 0x24bc4b3824f07d6)))))) (q (q (q (q (q (w 0x8425f81348043 0x402c801b003e 0x4072401b800e 0x6943ea40218a92) (w 0x8e3ac87d10e3a 0xdba013c08f007d 0x1d54528876b0186 0x9c2df87150ec2)) (q (w 0x7c03c82d30046 0x164497801b0042 0x6e00389670002 0x1d643cf8d2f0fa9) (w 0x9ec43840218e3a 0x8cc0a481588047 0x30a404781df109a 0x9e02c827b0002))) (q (q (w 0x5e40d1808f0709 0x9ec01382e30436 0x2082013c00100b2 0x203c3948803068a) (w 0x9c016876712d6 0x402c892f184a 0x3ac0a48168804f 0x402c8b65033e)) (q (w 0x9a014c059011e 0x1c00d81090032 0x6e03c8022800f 0x2cf449188370039) (w 0x20643be882d0f5a 0x6c4b5880f0e52 0x137a00dc079003e 0x8cc12486c50096)))) (q (q (q (w 0x294452861903f6 0x40478b651aee 0x33fc02c827b0996 0x1c02c8c250036) (w 0x42a480791982 0x6e2cd8109125e 0x1f141fa808f1435 0x164497801b1266)) (q (w 0x152403c801f1982 0x306c60f401b8002 0x6c01089bb011e 0x4016892f00b2) (w 0x4609802c8047 0x16460d8d76804f 0x4941f58bc8805f 0x9ec000802f01d6))) (q (q (w 0xbe000802d00b2 0xe638a82e70ea9 0x6c0118027005e 0x91c0214023925e) (w 0x20dc6388dc90d32 0x227417580ef041a 0x1f7461d87d50042 0x1f4c3e8879f0e3a)) (q (w 0x8649787590eea 0x1c9c40b8017104d 0x248c4658c0d041a 0x2d9441b8699011e) (w 0x1c6400b87b2804f 0x1dc01387a90f4e 0x186441b86390d32 0x5e047892316ca))))) (q (q (q (q (w 0x231c16788c10039 0x8e0848022804f 0x9a00bc01700b1 0x1d543b2876d041a) (w 0x1d443b187150ec2 0x1c9a00bc059002e 0x17cc02c82e7001e 0x1eaa017c98f119a)) (q (w 0xbc3d38719034a 0xe402c8b650c2e 0x8c00f8079002e 0x1c02c892f0042) (w 0x5dc01a40178036 0x6040f38231116a 0x41a287cf00a2 0x1c7461d87d500b2))) (q (q (w 0x6402c87590fa2 0x7200dc92f002e 0x29c3a187130e8a 0xd741b0832f02ba) (w 0x1dc41b865b13be 0x23c01486190c72 0x3c200ec0590002 0x72010c0590002)) (q (w 0x40b6802105c6 0x4243b3401d8032 0x6c00e876107d6 0x1e0038017125e) (w 0x5a200bc1091849 0x51c00080a913f2 0xa00dc2a1000e 0x1a9c090811f0296)))) (q (q (q (w 0xe05481e701be 0x2e405e80750b89 0x1a00ec059133a 0x63a001c0010006) (w 0x1454054807b0ad6 0x86034840f0a26 0xc72011c04d00b1 0x5c011802983b6)) (q (w 0x5c4197818f0466 0xafc2264023800e 0x1c943d38c0d05ce 0x1640c782330046) (w 0x1e9a011c017000e 0x7b41f58725118a 0x5c011829301aa 0x3ac00380a900b2))) (q (q (w 0x9e17380268047 0x1df4435882d03da 0x1eb440787291032 0x164075802301a6) (w 0x8e00380a9002e 0xfac39285810f4d 0x16413d801d0526 0x2a404281b5003e)) (q (w 0x21ac013882c803b 0x1ca440c877d091e 0x6d400e87ad101e 0x5c02c8023010a) (w 0x6400380a9003e 0x400380030042 0x204c42086fc8007 0x1643d38c0d101a)))))))) (q (q (q (q (q (q (w 0x197c00c83eb0002 0x4018802d110a 0xc4b38059002e 0x18bc023882a800f) (w 0x41f587ad0e52 0x20aa00ec059049e 0x741f5872903ea 0x24cc00c824f0052)) (q (w 0x5c0018007003e 0x400d810900b2 0x1d84032876a8007 0x79c09740078a5a) (w 0xfac42040178002 0x3bc00486b509a2 0xd9402c820d0002 0x64674858f0976))) (q (q (w 0x5c0008109005a 0x4084802d1852 0xc09c810916fe 0x2334214836e8013) (w 0x203200bcb850c2e 0x23344c78017001e 0x1645c286170be6 0x32c0018139003e)) (q (w 0x1eac1a287a6801f 0x26ec00786470e32 0x1e400f80590212 0x6400181390012) (w 0x405480328013 0x1c9a004c0090006 0xb8c1a6400f8632 0x16c1b5826f0466)))) (q (q (q (w 0x6d400080931352 0x2ac106803100f2 0x16400181390012 0x240da804f001e) (w 0x3a2007c0030032 0x21415380d701c2 0x3c0da80a903da 0x400181390012)) (q (w 0x261f583868007 0x79c092802d0242 0x3e000800308d2 0x24d4407827b1255) (w 0x5e3b087d1181a 0x208459e884b12b5 0x6e3b3896b0c5e 0x206400d846b1255))) (q (q (w 0x1f5c4b5877d10d6 0x400b83eb0ece 0x3fc4dd401780b2 0x3c00bc01f002e) (w 0x642007cb7f0032 0x44400a401b894e 0xa842298181033a 0x3a00ec0010006)) (q (w 0x492007c01d0212 0x79c09080030012 0x12e449a40098002 0x187434f82f5033e) (w 0x256c35a86b30cca 0x12ec08980350726 0x124c0a4858f002a 0x6c06080cd0266))))) (q (q (q (q (w 0x111c23184670786 0x7140908ce90012 0xc00081e7005a 0x6400b801900b2) (w 0xac3ea400996fe 0x1f443840158fb6 0xf9c41282e908b2 0x185c428808f01f6)) (q (w 0x10ca00bc0ff16ca 0xe5420688cb004a 0x263c1f18017041a 0x1645b28617119a) (w 0x16400a801f01fe 0x16bc00f80ff0a86 0x5600c800f0012 0x544748c0d1195))) (q (q (w 0x16bc00f805901fe 0x5600c800f0012 0x1db44c3818704c5 0x1d843b58007089e) (w 0x14dc00a87590cc2 0x3c00485af003e 0x117c35183aa800f 0x14dc02c852d12a2)) (q (w 0x2e9200ac7a90ee2 0x5e4c384b90a4e 0x187433c8045033d 0x254a00ec6a30d32) (w 0x9942f88b9d046e 0x195c0c5839f0b92 0x5c178801d07ce 0x3dc07e80150f66)))) (q (q (q (w 0x23943d586470056 0x1ea43cf87a70f62 0x7c00387550ee2 0x3c00c80590b5e) (w 0x3cc00240078012 0x3c0038181033a 0x1600180010032 0x1e466898f006d)) (q (w 0x304c004c1090425 0x17cc003400f800a 0x24d41ca825f0c6e 0x3fc13d805903b2) (w 0x72460680ab03b2 0x1400c80cf001e 0x1e002800900b2 0xc00d8b130405))) (q (q (w 0x26002800119b2 0x16410681b304c1 0x12ec297400f8526 0x4fc2e6857907ea) (w 0x2144466898f0b4a 0x32200ac00100b2 0x5e000822f0c86 0x18dc00b8087001d)) (q (w 0xa4c0638101002a 0x29440388895059e 0x1d643a88cd9014e 0x46608765041a) (w 0x113c33080590156 0x140ec8009083e 0x59a003c0070ec2 0xc00081070222)))))) (q (q (q (w 0x40cc809b0f5e 0x1466c80070006 0x55c00586be800b 0x2282003c0d3028a) (w 0x794000802d07d6 0x14ca004c003000a 0x2400380a90016 0x14001814502aa)) (q (w 0x5a2003c109191a 0x14003810d0152 0x2d2a000c0030002 0xc00081f10126) (w 0xe006800183c6 0x2002c0110001 0xc0028a3d0026 0x212))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h40 h59 h61 h90 h95 h103 h109 h112 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2576197 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4118,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 (R u1 Z840 1) 18),(R u109 Z2096 109),Z3428⟩,⟨(R u39 Z310 39),Z1202,(R u109 Z2313 109),Z3688⟩,⟨Z532,Z1430,(R (R Z2696 u84 84) u114 114),Z3905⟩,⟨Z695,(R u98 (R u65 Z1695 65) 98),(R Z2989 u26 26),Z4013⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4154,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z966 u81 81) u84 84),(R u98 Z2152 98),Z3489⟩,⟨(R Z349 u103 103),(R u90 Z1265 90),(R u109 Z2361 109),Z3763⟩,⟨Z557,Z1490,(R (R u117 Z2751 117) u125 125),Z3927⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1793 u103 103),(R (R Z3092 u59 59) u64 64),Z4036⟩⟩,⟨⟨Z174,(R u117 Z1065 117),(R Z2219 u123 123),Z3559⟩,⟨(R u1 Z411 1),(R u90 (R u82 Z1331 82) 90),(R (R Z2538 u81 81) u114 114),Z3826⟩,⟨Z614,(R u90 Z1527 90),(R u127 Z2850 127),Z3950⟩,⟨Z783,(R (R Z1877 u45 45) u53 53),(R u61 Z3183 61),Z4059⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1155 u31 31) u55 55),Z2252,Z3617⟩,⟨Z486,(R (R Z1393 u95 95) u123 123),(R Z2642 u123 123),Z3868⟩,⟨(R u109 Z651 109),(R (R Z1631 u31 31) u64 64),(R u61 Z2929 61),(R Z3972 u112 112)⟩,⟨Z805,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4123,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,(R u109 Z2109 109),Z3441⟩,⟨Z317,Z1228,(R (R u109 Z2323 109) u125 125),Z3716⟩,⟨Z542,Z1439,(R u117 Z2729 117),Z3912⟩,⟨Z718,(R u98 Z1732 98),(R u90 Z2995 90),Z4019⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4162,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z974 18),(R u98 Z2161 98),Z3498⟩,⟨Z381,Z1273,(R u109 Z2365 109),Z3773⟩,⟨Z561,(R (R Z1497 u95 95) u125 125),Z2768,Z3936⟩,⟨(R Z771 u95 95),Z1799,Z3111,Z4042⟩⟩,⟨⟨Z194,(R u18 Z1081 18),Z2224,Z3575⟩,⟨(R u1 Z421 1),Z1344,(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨Z618,(R u90 Z1533 90),(R (R Z2881 u55 55) u64 64),Z3957⟩,⟨Z787,(R u40 (R u34 Z1916 34) 40),(R u61 Z3187 61),Z4064⟩⟩,⟨⟨Z244,(R Z1179 u95 95),Z2259,Z3632⟩,⟨(R Z507 u66 66),Z1401,Z2647,Z3874⟩,⟨Z656,(R (R Z1654 u95 95) u128 128),Z2946,Z3978⟩,⟨Z811,(R u40 (R u39 Z2017 39) 40),Z3323,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4138 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z938,(R u34 Z2122 34),Z3458⟩,⟨Z328,(R (R Z1234 u84 84) u86 86),(R (R u109 Z2328 109) u125 125),Z3724⟩,⟨Z546,(R u61 Z1457 61),(R u117 Z2736 117),Z3917⟩,⟨Z722,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3003,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4166,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),(R (R Z2193 u47 47) u59 59),Z3527⟩,⟨Z391,(R Z1287 u81 81),(R u127 (R u109 Z2420 109) 127),Z3789⟩,⟨Z565,Z1503,(R u117 Z2787 117),Z3940⟩,⟨(R Z775 u95 95),(R u34 Z1813 34),(R (R Z3120 u123 123) u128 128),Z4048⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1094 18),Z2230,Z3582⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z630,Z1542,(R Z2907 u128 128),Z3961⟩,⟨Z791,(R u98 Z1937 98),Z3222,(R Z4070 u112 112)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1184,(R Z2271 u112 112),Z3639⟩,⟨Z519,Z1412,Z2670,Z3896⟩,⟨(R u109 Z660 109),Z1659,(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨Z820,(R u40 Z2025 40),Z3328,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4145,(R u1 Z89 1),(R u1 Z89 1)⟩,Z962,(R u34 Z2137 34),Z3464⟩,⟨Z334,Z1251,Z2343,Z3758⟩,⟨Z551,(R Z1468 u31 31),(R u117 Z2745 117),Z3923⟩,⟨Z735,Z1780,(R Z3012 u114 114),Z4032⟩⟩,⟨⟨(R u65 Z130 65),Z1037,Z2198,Z3540⟩,⟨(R Z403 u104 104),(R u90 (R u82 Z1323 82) 90),(R (R Z2458 u47 47) u64 64),Z3799⟩,⟨Z598,Z1514,(R u127 Z2837 127),Z3945⟩,⟨Z779,(R u98 Z1839 98),(R u63 (R u61 Z3128 61) 63),Z4052⟩⟩,⟨⟨(R u65 Z226 65),(R Z1150 u31 31),Z2239,Z3613⟩,⟨(R u65 Z449 65),(R Z1388 u95 95),Z2624,Z3862⟩,⟨Z646,Z1620,Z2912,Z3966⟩,⟨Z795,(R u98 Z1950 98),(R (R Z3226 u125 125) u128 128),Z4076⟩⟩,⟨⟨Z303,Z1190,(R u109 Z2306 109),Z3680⟩,⟨Z528,(R u90 Z1423 90),Z2679,Z3901⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2965,Z3995⟩,⟨(R Z829 u112 112),(R Z2089 u45 45),Z3339,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4120,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R u18 (R Z900 u2 2) 18) u26 26),(R u109 Z2102 109),Z3434⟩,⟨Z314,Z1216,(R u109 Z2315 109),Z3697⟩,⟨Z534,(R u90 Z1432 90),(R (R Z2697 u84 84) u114 114),Z3907⟩,⟨Z701,(R u34 (R Z1729 u2 2) 34),(R Z2990 u26 26),Z4015⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z967 u81 81) u84 84),(R u98 Z2154 98),Z3493⟩,⟨(R Z352 u103 103),(R u90 Z1267 90),(R u109 Z2362 109),Z3764⟩,⟨Z558,(R Z1494 u95 95),(R (R u117 Z2752 117) u125 125),Z3929⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1794 u103 103),(R (R Z3093 u59 59) u64 64),Z4037⟩⟩,⟨⟨Z176,(R u117 Z1069 117),(R Z2221 u123 123),Z3560⟩,⟨(R u1 Z414 1),(R u90 (R u82 Z1332 82) 90),(R u34 (R u18 Z2551 18) 34),Z3828⟩,⟨Z615,Z1529,Z2859,(R Z3952 u112 112)⟩,⟨Z784,(R u117 (R u109 Z1886 109) 117),(R u61 Z3184 61),Z4061⟩⟩,⟨⟨(R u65 Z237 65),Z1156,Z2253,Z3618⟩,⟨Z489,Z1394,Z2643,Z3870⟩,⟨Z652,Z1646,(R u61 Z2930 61),Z3973⟩,⟨Z806,(R u40 (R u39 Z2013 39) 40),Z3317,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4133 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,Z2114,Z3445⟩,⟨(R u39 Z318 39),(R (R Z1229 u84 84) u86 86),(R (R u109 Z2325 109) u125 125),Z3719⟩,⟨Z543,Z1447,(R u117 Z2730 117),Z3914⟩,⟨Z719,(R u98 Z1735 98),Z2997,Z4020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),Z2170,Z3505⟩,⟨Z382,Z1274,Z2374,Z3774⟩,⟨Z562,(R Z1498 u125 125),(R Z2776 u53 53),Z3937⟩,⟨Z772,(R u40 (R u34 Z1800 34) 40),Z3117,Z4044⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1087 18),Z2226,Z3577⟩,⟨(R u1 Z423 1),(R (R Z1363 u31 31) u59 59),Z2594,Z3847⟩,⟨Z619,Z1536,Z2892,Z3958⟩,⟨Z788,(R u40 (R u34 Z1917 34) 40),Z3196,Z4065⟩⟩,⟨⟨Z247,(R Z1180 u95 95),Z2265,Z3633⟩,⟨Z512,Z1402,Z2652,Z3875⟩,⟨(R u109 Z657 109),(R (R Z1655 u95 95) u128 128),Z2948,Z3979⟩,⟨Z814,(R u40 (R u39 Z2019 39) 40),Z3324,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4139 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z941,(R u34 Z2125 34),Z3460⟩,⟨Z329,Z1235,Z2329,Z3745⟩,⟨Z547,(R u61 Z1465 61),(R u117 Z2738 117),Z3918⟩,⟨Z723,Z1746,(R u90 Z3004 90),Z4028⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R (R Z2195 u47 47) u59 59),Z3536⟩,⟨Z396,(R u90 (R u82 Z1316 82) 90),(R u127 (R u109 Z2424 109) 127),Z3791⟩,⟨Z588,Z1504,Z2793,Z3941⟩,⟨(R Z776 u95 95),(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),Z4049⟩⟩,⟨⟨(R u1 Z212 1),Z1100,Z2233,Z3591⟩,⟨(R u65 Z443 65),Z1370,(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z632,(R u90 Z1545 90),(R Z2908 u104 104),Z3963⟩,⟨Z792,(R u98 Z1938 98),Z3223,Z4071⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1186,(R Z2275 u112 112),Z3641⟩,⟨Z522,Z1413,Z2671,Z3897⟩,⟨(R u109 Z663 109),(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R Z825 u112 112),(R u40 Z2031 40),Z3333,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,Z963,(R u98 Z2145 98),Z3465⟩,⟨Z340,(R Z1260 u26 26),Z2344,Z3760⟩,⟨Z554,Z1478,(R (R u117 Z2747 117) u125 125),Z3924⟩,⟨(R Z746 u47 47),Z1781,Z3071,Z4033⟩⟩,⟨⟨Z139,(R Z1048 u53 53),Z2203,Z3542⟩,⟨(R Z404 u104 104),(R u90 (R u82 Z1325 82) 90),Z2488,Z3800⟩,⟨Z609,Z1515,(R u127 Z2841 127),Z3946⟩,⟨Z780,(R u98 Z1841 98),(R u63 (R u61 Z3137 61) 63),Z4054⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1151 u31 31) u55 55),Z2240,Z3614⟩,⟨(R u65 Z450 65),(R (R Z1389 u95 95) u123 123),Z2633,Z3863⟩,⟨Z647,(R (R Z1628 u31 31) u64 64),(R u61 Z2918 61),Z3967⟩,⟨Z796,(R Z1955 u104 104),(R (R Z3227 u125 125) u128 128),Z4077⟩⟩,⟨⟨Z305,Z1191,(R u109 Z2307 109),Z3683⟩,⟨Z529,(R u90 Z1424 90),Z2681,Z3902⟩,⟨Z677,(R u98 (R u65 Z1689 65) 98),Z2966,(R Z3999 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z2091 109),Z3341,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4121,(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,(R u109 Z2103 109),Z3437⟩,⟨(R u39 Z315 39),Z1217,(R u109 Z2317 109),Z3704⟩,⟨Z539,(R u90 Z1433 90),(R (R Z2699 u84 84) u114 114),(R Z3909 u112 112)⟩,⟨Z702,(R u98 Z1730 98),Z2992,Z4017⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),(R u98 Z2157 98),Z3495⟩,⟨(R u40 Z357 40),(R u90 Z1268 90),(R u109 Z2363 109),Z3765⟩,⟨Z559,(R (R Z1495 u95 95) u125 125),Z2753,(R Z3931 u112 112)⟩,⟨Z754,(R Z1795 u103 103),(R (R Z3094 u59 59) u64 64),Z4039⟩⟩,⟨⟨Z185,(R (R Z1070 u81 81) u86 86),(R Z2222 u123 123),Z3561⟩,⟨(R u1 Z417 1),(R u90 Z1337 90),(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨Z616,Z1530,(R u40 Z2875 40),Z3953⟩,⟨Z785,(R u117 (R u109 Z1898 109) 117),(R u61 Z3185 61),Z4062⟩⟩,⟨⟨(R u65 Z238 65),Z1167,Z2257,Z3619⟩,⟨(R u90 Z497 90),Z1399,(R Z2645 u123 123),Z3871⟩,⟨(R u109 Z653 109),Z1649,(R u61 Z2931 61),Z3975⟩,⟨Z808,(R u40 (R u39 Z2014 39) 40),Z3318,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4135 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z935,Z2117,Z3449⟩,⟨(R u39 Z319 39),(R (R Z1230 u84 84) u86 86),(R (R u109 Z2326 109) u125 125),Z3721⟩,⟨Z544,(R u61 Z1454 61),(R u117 Z2732 117),Z3915⟩,⟨Z720,(R u98 Z1736 98),(R u90 Z2998 90),Z4021⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z982 18),Z2174,Z3517⟩,⟨Z385,Z1277,Z2375,Z3784⟩,⟨Z563,(R (R Z1499 u95 95) u125 125),(R u117 Z2781 117),Z3938⟩,⟨(R Z773 u95 95),(R u40 (R u34 Z1811 34) 40),(R (R Z3118 u123 123) u128 128),Z4046⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1088 18),Z2228,Z3578⟩,⟨(R u1 Z424 1),(R (R Z1364 u31 31) u59 59),Z2604,Z3848⟩,⟨Z620,(R u90 Z1538 90),Z2898,Z3959⟩,⟨Z789,(R u40 (R u34 Z1918 34) 40),(R Z3203 u64 64),Z4066⟩⟩,⟨⟨Z275,(R Z1181 u95 95),Z2269,Z3635⟩,⟨Z513,Z1403,Z2656,Z3881⟩,⟨Z658,(R (R Z1656 u95 95) u128 128),Z2958,Z3980⟩,⟨Z815,(R u40 (R u39 Z2020 39) 40),Z3325,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4140 u112 112),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z960,(R u34 Z2134 34),Z3462⟩,⟨Z331,Z1247,Z2341,Z3747⟩,⟨Z548,(R u61 Z1466 61),(R u117 Z2739 117),Z3919⟩,⟨Z724,(R u39 Z1763 39),(R u90 Z3007 90),Z4030⟩⟩,⟨⟨(R u65 Z128 65),Z1025,(R (R Z2196 u47 47) u59 59),Z3538⟩,⟨(R Z401 u104 104),(R u90 (R u82 Z1319 82) 90),(R u127 Z2427 127),Z3792⟩,⟨Z590,Z1508,(R (R Z2805 u86 86) u114 114),Z3943⟩,⟨Z777,(R u98 Z1828 98),(R Z3123 u128 128),Z4050⟩⟩,⟨⟨(R u65 Z221 65),Z1129,Z2235,Z3596⟩,⟨(R u65 Z446 65),Z1375,(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨(R Z643 u45 45),Z1606,(R (R Z2909 u104 104) u128 128),Z3964⟩,⟨Z793,(R u98 Z1948 98),(R (R Z3224 u125 125) u128 128),Z4073⟩⟩,⟨⟨Z300,Z1187,(R u109 Z2303 109),Z3665⟩,⟨Z524,(R Z1418 u26 26),Z2673,Z3898⟩,⟨(R u109 Z664 109),(R u34 (R u1 Z1666 1) 34),(R Z2963 u125 125),Z3987⟩,⟨(R Z826 u112 112),Z2064,Z3335,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4149,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z964 u81 81) u84 84),(R u98 Z2148 98),Z3467⟩,⟨Z343,(R u90 Z1262 90),Z2345,Z3761⟩,⟨Z555,Z1479,(R (R u117 Z2748 117) u125 125),Z3925⟩,⟨(R (R Z747 u31 31) u47 47),Z1782,Z3086,Z4034⟩⟩,⟨⟨(R Z164 u2 2),Z1063,Z2214,Z3543⟩,⟨(R Z405 u104 104),(R u90 (R u82 Z1328 82) 90),(R Z2513 u53 53),Z3816⟩,⟨Z612,Z1516,(R u127 (R u117 Z2843 117) 127),Z3947⟩,⟨Z781,(R Z1850 u104 104),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1153 u31 31) u55 55),Z2241,Z3615⟩,⟨(R u65 Z452 65),(R (R Z1390 u95 95) u123 123),Z2636,Z3864⟩,⟨(R u109 Z648 109),(R (R Z1629 u31 31) u64 64),(R u61 Z2919 61),Z3968⟩,⟨Z797,(R u40 (R u39 Z1959 39) 40),(R Z3228 u125 125),Z4078⟩⟩,⟨⟨Z308,Z1192,(R u109 Z2309 109),Z3684⟩,⟨Z530,Z1426,Z2690,Z3903⟩,⟨Z681,(R u98 (R u65 Z1692 65) 98),Z2968,Z4009⟩,⟨(R u18 (R u1 Z836 1) 18),Z2093,Z3359,(R Z4115 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4122,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z922,Z2106,Z3439⟩,⟨(R u39 Z316 39),Z1218,(R u109 Z2320 109),Z3706⟩,⟨Z541,(R u90 Z1436 90),(R u117 Z2727 117),Z3910⟩,⟨Z713,(R u98 Z1731 98),Z2994,Z4018⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4157,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),(R u98 Z2160 98),Z3496⟩,⟨Z380,(R u90 Z1271 90),(R u109 Z2364 109),Z3771⟩,⟨Z560,(R (R Z1496 u95 95) u125 125),Z2767,Z3934⟩,⟨Z757,(R Z1798 u103 103),(R (R Z3096 u59 59) u64 64),(R Z4041 u112 112)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u18 Z1077 18),Z2223,Z3572⟩,⟨(R u1 Z420 1),Z1341,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z617,(R u90 Z1532 90),(R u40 Z2878 40),Z3955⟩,⟨Z786,(R u40 (R u34 Z1906 34) 40),(R u61 Z3186 61),Z4063⟩⟩,⟨⟨(R u65 Z239 65),(R Z1177 u95 95),Z2258,Z3620⟩,⟨Z498,Z1400,(R Z2646 u123 123),Z3872⟩,⟨(R u109 Z654 109),(R Z1653 u95 95),Z2932,Z3977⟩,⟨Z809,(R u40 (R u39 Z2016 39) 40),Z3321,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4137 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z937,(R u34 Z2119 34),Z3452⟩,⟨(R u39 Z320 39),(R (R Z1231 u84 84) u86 86),(R (R u109 Z2327 109) u125 125),Z3722⟩,⟨Z545,(R u61 Z1456 61),(R u117 Z2733 117),Z3916⟩,⟨Z721,(R u98 Z1739 98),(R u90 Z3001 90),Z4023⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4165,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),(R (R Z2191 u47 47) u59 59),Z3524⟩,⟨Z387,Z1280,(R Z2381 u112 112),Z3787⟩,⟨Z564,Z1500,(R u117 Z2782 117),Z3939⟩,⟨(R Z774 u95 95),(R u40 (R u34 Z1812 34) 40),(R (R Z3119 u123 123) u128 128),Z4047⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1089 18),Z2229,Z3579⟩,⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨Z621,(R u90 Z1539 90),(R (R Z2906 u104 104) u128 128),Z3960⟩,⟨Z790,(R u98 Z1936 98),Z3220,Z4068⟩⟩,⟨⟨Z288,Z1182,(R Z2270 u112 112),Z3637⟩,⟨Z518,Z1404,Z2665,Z3895⟩,⟨(R u109 Z659 109),(R (R Z1657 u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z3981⟩,⟨Z817,(R u40 (R u39 Z2021 39) 40),Z3327,Z4096⟩⟩⟩,⟨⟨⟨⟨Z88,Z4141,Z88,Z88⟩,Z961,(R u34 Z2135 34),Z3463⟩,⟨Z332,Z1248,Z2342,Z3756⟩,⟨Z550,(R u61 Z1467 61),(R u117 Z2742 117),Z3922⟩,⟨Z726,(R u39 Z1765 39),(R u90 Z3010 90),Z4031⟩⟩,⟨⟨(R u65 Z129 65),Z1026,Z2197,Z3539⟩,⟨(R Z402 u104 104),(R u90 (R u82 Z1322 82) 90),(R u40 Z2453 40),Z3794⟩,⟨Z592,Z1510,(R u127 (R u117 Z2834 117) 127),Z3944⟩,⟨Z778,(R u98 Z1829 98),(R u63 (R u61 Z3125 61) 63),Z4051⟩⟩,⟨⟨(R u65 Z225 65),Z1135,Z2236,Z3602⟩,⟨(R u65 Z447 65),Z1381,Z2623,Z3861⟩,⟨Z645,Z1617,(R (R Z2910 u104 104) u128 128),Z3965⟩,⟨Z794,(R u98 Z1949 98),(R (R Z3225 u125 125) u128 128),Z4075⟩⟩,⟨⟨Z302,Z1189,(R u109 Z2304 109),Z3670⟩,⟨Z525,(R u90 Z1421 90),Z2678,Z3900⟩,⟨Z665,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z3990⟩,⟨(R Z827 u112 112),Z2067,Z3337,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4151,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z965 u81 81) u84 84),(R u98 Z2151 98),Z3488⟩,⟨(R Z348 u103 103),(R u90 Z1264 90),(R Z2354 u45 45),Z3762⟩,⟨Z556,Z1481,(R (R u117 Z2750 117) u125 125),Z3926⟩,⟨(R (R Z748 u31 31) u47 47),Z1792,Z3091,Z4035⟩⟩,⟨⟨Z172,(R u117 Z1064 117),(R Z2217 u123 123),Z3553⟩,⟨Z406,(R u90 (R u82 Z1329 82) 90),(R u117 Z2525 117),Z3823⟩,⟨Z613,(R Z1525 u26 26),(R u127 (R u117 Z2847 117) 127),Z3948⟩,⟨Z782,Z1852,Z3177,Z4057⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1154 u31 31) u55 55),Z2242,Z3616⟩,⟨Z455,(R (R Z1392 u95 95) u123 123),(R Z2641 u123 123),Z3866⟩,⟨Z650,(R (R Z1630 u31 31) u64 64),Z2922,Z3970⟩,⟨Z804,(R u40 (R u39 Z1965 39) 40),(R u127 Z3260 127),Z4081⟩⟩,⟨⟨(R u39 Z309 39),Z1199,(R u109 Z2311 109),Z3686⟩,⟨Z531,Z1427,(R (R Z2695 u84 84) u114 114),Z3904⟩,⟨Z690,(R u98 (R u65 Z1694 65) 98),Z2977,Z4011⟩,⟨(R u18 (R u1 Z838 1) 18),Z2094,Z3422,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
