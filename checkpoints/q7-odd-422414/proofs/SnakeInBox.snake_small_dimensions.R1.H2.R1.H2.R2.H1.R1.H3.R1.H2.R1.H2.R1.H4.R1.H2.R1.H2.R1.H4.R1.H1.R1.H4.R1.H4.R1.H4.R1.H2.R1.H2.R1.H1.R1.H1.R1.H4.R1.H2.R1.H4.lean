import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030833297) (lf 127558852591782) (lf 119860592590926)) (node (lf 79724190736521) (lf 139100905971869) (lf 139104933028053) (lf 79724190736521)) (node (lf 7969714099905612644488) (lf 12322848423038629232654) (lf 3506497) (lf 7969714099905612644488)) (node (lf 2214846489) (lf 1117012018828214424) (lf 128652524994576) (lf 2214846489))) (node (node (lf 13356032135) (lf 133603213598867) (lf 24294285354) (lf 126458467762266)) (node (lf 12013723795) (lf 118211393167559) (lf 25502392380) (lf 12013723795)) (node (lf 87421711769739) (lf 120410819158163) (lf 3342685) (lf 87421711769739)) (node (lf 88521290481808) (lf 1810525) (lf 136349643374616) (lf 88521290481808))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 139104396091565) (lf 133056611369066)) (node (lf 47830836387863) (lf 14564270217) (lf 3514795) (lf 47830836387863)) (node (lf 8043618172539877081226) (lf 16443482325) (lf 3457387) (lf 8043618172539877081226)) (node (lf 15637749927) (lf 1135028616763637916) (lf 102265185058846) (lf 15637749927))) (node (node (lf 1171471) (lf 103916399648939) (lf 203417369329714) (lf 1171471)) (node (lf 118207768879239) (lf 1053962173398221003) (lf 3457327) (lf 118207768879239)) (node (lf 17044242358287) (lf 118761685926038) (lf 3383707) (lf 17044242358287)) (node (lf 12684992683) (lf 729121) (lf 126456051843126) (lf 12684992683)))) (node (node (node (lf 9799024774) (lf 131953275011216) (lf 132506789404841) (lf 131955220676686)) (node (lf 6493974569610265067656) (lf 1532087) (lf 1117027414004367540) (lf 6493974569610265067656)) (node (lf 972865490711117960) (lf 13893189774) (lf 3457359) (lf 972865490711117960)) (node (lf 2214830097) (lf 12765570287955625001034) (lf 85772107743256) (lf 2214830097))) (node (node (lf 92919001391241) (lf 1089973376486105234) (lf 129758144512202) (lf 138553095848026)) (node (lf 14161436819) (lf 118210990497927) (lf 139104664395965) (lf 14161436819)) (node (lf 120407060603027) (lf 133605361344659) (lf 3440993) (lf 120407060603027)) (node (lf 12081004712) (lf 8389369885) (lf 102265050841116) (lf 12081004712))) (node (node (lf 13624500363) (lf 450585) (lf 1135037413930401964) (lf 136355548954736)) (node (lf 47832446984211) (lf 58829979639883) (lf 3244315) (lf 47832446984211)) (node (lf 86322065875085) (lf 48934106587159) (lf 3359091) (lf 86322065875085)) (node (lf 1044931881915957384) (lf 778319) (lf 1294366) (lf 1044931881915957384))) (node (node (lf 2080497671) (lf 12550758555) (lf 134706483585203) (lf 2080497671)) (node (lf 118208171532423) (lf 1053962173398212746) (lf 3408183) (lf 118208171532423)) (node (lf 10551960965571011592206) (lf 8120901719) (lf 3506559) (lf 10551960965571011592206)) (node (lf 15906250925) (lf 16242229475) (lf 138550679928886) (lf 15906250925)))) (node (node (node (lf 10134560903) (lf 1378164161762451474) (lf 136905372803241) (lf 119861129461846)) (node (lf 792721505079361672) (lf 499745) (lf 25233924184) (lf 792721505079361672)) (node (lf 50031738724379) (lf 647185) (lf 3424599) (lf 50031738724379)) (node (lf 270361) (lf 121510733439179) (lf 113259898847256) (lf 270361))) (node (node (lf 1812062219) (lf 12685058197) (lf 129207784521898) (lf 1982578)) (node (lf 99516339626131) (lf 127008023044231) (lf 139104597278908) (lf 99516339626131)) (node (lf 120407194820755) (lf 1089990970819895442) (lf 3359079) (lf 120407194820755)) (node (lf 100616656707719) (lf 139103053766861) (lf 1277980) (lf 100616656707719))) (node (node (lf 112709673787531) (lf 1531963) (lf 16175169768) (lf 112709673787531)) (node (lf 47832446984199) (lf 113813212455051) (lf 3473695) (lf 47832446984199)) (node (lf 121508719730837) (lf 12617996333166656798742) (lf 3375481) (lf 121508719730837)) (node (lf 102815948431499) (lf 6376087583) (lf 133051511095326) (lf 102815948431499))) (node (node (lf 87420906365063) (lf 8389107771) (lf 134156727763122) (lf 87420906365063)) (node (lf 7895918115861830975622) (lf 15906611405) (lf 3391803) (lf 7895918115861830975622)) (node (lf 10671579287) (lf 119311441764505) (lf 86871082516496) (lf 10671579287)) (node (lf 3288686607) (lf 24025817126) (lf 1523770) (lf 3288686607)))) (node (node (node (lf 11208351879) (lf 133603213615283) (lf 1117020816129196200) (lf 133055269191766)) (node (lf 10403094675) (lf 1745101) (lf 16712106200) (lf 10403094675)) (node (lf 50031738740763) (lf 120410953392339) (lf 3391835) (lf 50031738740763)) (node (lf 88521357598865) (lf 990912328639266970) (lf 126454038577176) (lf 88521357598865))) (node (node (lf 10403029131) (lf 1499191) (lf 139104127639757) (lf 131956831289446)) (node (lf 954862087250813074) (lf 14564270279) (lf 3227907) (lf 954862087250813074)) (node (lf 6862900449933387776138) (lf 14295916693) (lf 3506535) (lf 6862900449933387776138)) (node (lf 100066833784966) (lf 139103053652125) (lf 133051376877596) (lf 100066833784966))) (node (node (lf 95118293082253) (lf 1414163272302936090) (lf 132506990739632) (lf 95118293082253)) (node (lf 118207768879251) (lf 129207314800843) (lf 3309867) (lf 118207768879251)) (node (lf 8117414157133615939724) (lf 119311441649815) (lf 3391869) (lf 8117414157133615939724)) (node (lf 102266125508746) (lf 778329) (lf 113261912113206) (lf 102266125508746))) (node (node (lf 113810124955783) (lf 139100906021045) (lf 136905641320629) (lf 113810124955783)) (node (lf 119307280507017) (lf 1695823) (lf 3350935) (lf 119307280507017)) (node (lf 1318945) (lf 136903762026649) (lf 117657408552976) (lf 1318945)) (node (lf 166029074677774) (lf 128108608413863) (lf 133053390143546) (lf 166029074677774))))) (node (node (node (node (lf 1138823) (lf 132503030800529) (lf 127008761233574) (lf 1687630)) (node (lf 97316511015053) (lf 139100905906333) (lf 139104933028021) (lf 97316511015053)) (node (lf 972865490711134356) (lf 113813078204559) (lf 3522881) (lf 972865490711134356)) (node (lf 2214846481) (lf 1794139) (lf 131951059927056) (lf 2214846481))) (node (node (lf 7305658333200028598407) (lf 837769598330101906) (lf 199018785882154) (lf 128657491050586)) (node (lf 14161207443) (lf 127007486189767) (lf 208915598639164) (lf 14161207443)) (node (lf 102815008792731) (lf 133605361377491) (lf 3318163) (lf 102815008792731)) (node (lf 1417385) (lf 8389369947) (lf 138548666662936) (lf 1417385))) (node (node (lf 13624270987) (lf 12282388631) (lf 132507057627309) (lf 136355146301546)) (node (lf 47832447000599) (lf 15638012041) (lf 3547567) (lf 47832447000599)) (node (lf 1286173) (lf 14832803989) (lf 3375473) (lf 1286173)) (node (lf 11879653513) (lf 1135028616360984732) (lf 113260301500446) (lf 11879653513))) (node (node (lf 2080514063) (lf 103916399648923) (lf 203417369329714) (lf 2080514063)) (node (lf 118209782161559) (lf 981897982156300426) (lf 3506479) (lf 118209782161559)) (node (lf 10551960966121102983190) (lf 118761685827734) (lf 3408255) (lf 10551960966121102983190)) (node (lf 15906218155) (lf 1585318752055656480) (lf 128655075131446) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 131953274978448) (lf 136904835915977) (lf 133054732320846)) (node (lf 720655664502898824) (lf 1532063) (lf 1135041812513849524) (lf 720655664502898824)) (node (lf 1269787) (lf 13893157006) (lf 3490127) (lf 1269787)) (node (lf 2214830097) (lf 12765570287955625000986) (lf 86871619387416) (lf 2214830097))) (node (node (lf 110511187435657) (lf 12685058227) (lf 129758144512170) (lf 1884262)) (node (lf 7748434236364146507923) (lf 127008023109831) (lf 139104127525053) (lf 7748434236364146507923)) (node (lf 102814874558603) (lf 1089990970954121427) (lf 3490145) (lf 102814874558603)) (node (lf 1368103) (lf 1567320846287716380) (lf 113260167282716) (lf 1368103))) (node (node (lf 7453250302387237781643) (lf 991287) (lf 1135039063399170220) (lf 138554572243056)) (node (lf 30238650327047) (lf 58829979607051) (lf 3359007) (lf 30238650327047)) (node (lf 121506572230805) (lf 47834326425623) (lf 3391859) (lf 121506572230805)) (node (lf 1400875) (lf 778271) (lf 126454441230366) (lf 1400875))) (node (node (lf 5301854223) (lf 846779546229620890) (lf 133605898215603) (lf 5301854223)) (node (lf 118209782210711) (lf 14832738507) (lf 3473719) (lf 118209782210711)) (node (lf 10805829787) (lf 5973401625) (lf 3539327) (lf 10805829787)) (node (lf 12684992653) (lf 16242262243) (lf 113262180548666) (lf 12684992653)))) (node (node (node (lf 11208302727) (lf 1378164162030886930) (lf 132506789159081) (lf 1753174)) (node (lf 3422740499) (lf 175925887369248) (lf 136905641238745) (lf 3422740499)) (node (lf 32437673615379) (lf 925713) (lf 3490135) (lf 32437673615379)) (node (lf 270353) (lf 121510733439131) (lf 117657945423896) (lf 270353))) (node (node (lf 2885902347) (lf 16443220149) (lf 139104396091627) (lf 2031736)) (node (lf 117108525670547) (lf 963883583378350214) (lf 139104060407996) (lf 117108525670547)) (node (lf 120407194820747) (lf 14564368595) (lf 3408231) (lf 120407194820747)) (node (lf 127005875314855) (lf 121510733389981) (lf 126454307012636) (lf 127005875314855))) (node (node (lf 95118293049483) (lf 33539064422427) (lf 132506990739632) (lf 95118293049483)) (node (lf 84023517546404981246148614) (lf 129207314784459) (lf 3490079) (lf 84023517546404981246148614)) (node (lf 6936696433977169445004) (lf 12617996332616565440534) (lf 3449251) (lf 6936696433977169445004)) (node (lf 129205167038635) (lf 6376054863) (lf 136350046027806) (lf 129205167038635))) (node (node (lf 113809185431687) (lf 68723570860061) (lf 133605831098546) (lf 113809185431687)) (node (lf 7896026205551422750854) (lf 14832738445) (lf 3473723) (lf 7896026205551422750854)) (node (lf 10671579279) (lf 136903762043081) (lf 100065222246416) (lf 10671579279)) (node (lf 166029477363750) (lf 196819494158374) (lf 126456320278586) (lf 166029477363750)))) (node (node (node (lf 13355835527) (lf 133602810945683) (lf 1117024664621220008) (lf 136353804124246)) (node (lf 12013707411) (lf 14228750536) (lf 16712007896) (lf 12013707411)) (node (lf 85231410240267290920763402) (lf 133605092925651) (lf 3473755) (lf 85231410240267290920763402)) (node (lf 88521223381137) (lf 120960977617050) (lf 128653061865496) (lf 88521223381137))) (node (node (lf 11476770955) (lf 3691405351) (lf 139104127639725) (lf 136354877866086)) (node (lf 954862087519248530) (lf 15638012103) (lf 3293443) (lf 954862087519248530)) (node (lf 8043618172539944263826) (lf 14832836821) (lf 3539303) (lf 8043618172539944263826)) (node (lf 126455112851590) (lf 1135028616763703500) (lf 136349911810076) (lf 126455112851590))) (node (node (lf 112710479126669) (lf 1414162721943142426) (lf 1990771) (lf 112710479126669)) (node (lf 87421443301511) (lf 120410416439435) (lf 3359023) (lf 87421443301511)) (node (lf 8117414155484147122316) (lf 118211661586583) (lf 3416479) (lf 8117414155484147122316)) (node (lf 128655344107691) (lf 761945) (lf 117659958689846) (lf 128655344107691))) (node (node (lf 711647915559436422) (lf 103916399599773) (lf 139104664576213) (lf 711647915559436422)) (node (lf 119307817394325) (lf 5302214727) (lf 3375425) (lf 119307817394325)) (node (lf 2214846493) (lf 136903761928345) (lf 119856431841296) (lf 2214846493)) (node (lf 1450033) (lf 127558852821190) (lf 136351925076026) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 97318323159184) (lf 136905372803303) (lf 126457662455886)) (node (lf 97316511015049) (lf 851282596235411612) (lf 139104664330421) (lf 97316511015049)) (node (lf 972861642219094152) (lf 13893189830) (lf 3547567) (lf 972861642219094152)) (node (lf 270367) (lf 51133398278171) (lf 136349106503696) (lf 270367))) (node (node (lf 84122371432583) (lf 1089973376620331187) (lf 199018785882154) (lf 131956025983066)) (node (lf 12013756563) (lf 113812943986823) (lf 208915598639164) (lf 12013756563)) (node (lf 120407194837147) (lf 120410953375891) (lf 3375457) (lf 120407194837147)) (node (lf 1482921) (lf 6241869853) (lf 86871887822876) (lf 1482921))) (node (node (lf 11476885643) (lf 12282290327) (lf 1135039063399415980) (lf 138554169589866)) (node (lf 30238650327059) (lf 1044953874296258696) (lf 3383707) (lf 30238650327059)) (node (lf 88521223397525) (lf 16443416725) (lf 3408241) (lf 88521223397525)) (node (lf 15637815465) (lf 778331) (lf 117658348077086) (lf 15637815465))) (node (node (lf 5301739535) (lf 12550824107) (lf 134706483716307) (lf 5301739535)) (node (lf 118208171532435) (lf 1053955576194228362) (lf 3522863) (lf 118208171532435)) (node (lf 10551960966121102983182) (lf 118211594469526) (lf 3441023) (lf 10551960966121102983182)) (node (lf 12685025453) (lf 133606435250403) (lf 131953610063926) (lf 12685025453)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 136904835915945) (lf 136353267253326)) (node (lf 792713258540826760) (lf 1499295) (lf 1135043461982617780) (lf 792713258540826760)) (node (lf 32437673631771) (lf 113813011087502) (lf 3359063) (lf 32437673631771)) (node (lf 270365) (lf 12765570287955624935450) (lf 100065759117336) (lf 270365))) (node (node (lf 900812294115631238) (lf 12148170901) (lf 129758144315562) (lf 1917034)) (node (lf 86321931657363) (lf 118211393151111) (lf 139104597410012) (lf 86321931657363)) (node (lf 120407060603019) (lf 981902380739747986) (lf 3514795) (lf 120407060603019)) (node (lf 6912663591) (lf 139103053766869) (lf 117658213859356) (lf 6912663591))) (node (node (lf 86321394720907) (lf 8120623129) (lf 1974385) (lf 138554706460786)) (node (lf 47830836371463) (lf 120410416455883) (lf 3408159) (lf 47830836371463)) (node (lf 121506572230797) (lf 12617996333166656897094) (lf 3424627) (lf 121506572230797)) (node (lf 7181131819) (lf 6376087639) (lf 128653464518686) (lf 7181131819))) (node (node (lf 87420906365067) (lf 1548349) (lf 134156727894226) (lf 87420906365067)) (node (lf 118209782145159) (lf 15906480331) (lf 3522871) (lf 118209782145159)) (node (lf 10805829783) (lf 8120901657) (lf 83572547584016) (lf 10805829783)) (node (lf 15906349229) (lf 1892455) (lf 117660227125306) (lf 15906349229)))) (node (node (node (lf 13355786375) (lf 133602945179827) (lf 136904835670185) (lf 128657222615126)) (node (lf 5570224147) (lf 1679561) (lf 136905574121688) (lf 5570224147)) (node (lf 50029859659795) (lf 1728595) (lf 3539287) (lf 50029859659795)) (node (lf 88521357631641) (lf 120410684874907) (lf 119856968712216) (lf 88521357631641))) (node (node (lf 5033517067) (lf 16443154581) (lf 132507057873101) (lf 2064508)) (node (lf 99516339658901) (lf 1035941177416278150) (lf 3129438) (lf 99516339658901)) (node (lf 120409073868947) (lf 14832804051) (lf 3424615) (lf 120409073868947)) (node (lf 127004935774343) (lf 139103053766813) (lf 128653330300956) (lf 127004935774343))) (node (node (lf 112710479093899) (lf 1414163272303001642) (lf 16175169712) (lf 112710479093899)) (node (lf 87421443301523) (lf 120410282221707) (lf 3522847) (lf 87421443301523)) (node (lf 8117288054694580748428) (lf 119311441748167) (lf 3219847) (lf 8117288054694580748428)) (node (lf 129204227498123) (lf 6376054815) (lf 138549069316126) (lf 129204227498123))) (node (node (lf 113810124972175) (lf 8389107741) (lf 139104933028083) (lf 113810124972175)) (node (lf 1253401) (lf 15906480269) (lf 3506491) (lf 1253401)) (node (lf 10671546511) (lf 119311441666201) (lf 102264245534736) (lf 10671546511)) (node (lf 166029477363726) (lf 196819494158374) (lf 128655343566906) (lf 166029477363726)))) (node (node (node (lf 11208417415) (lf 133603213631667) (lf 1925227) (lf 138552827412566)) (node (lf 14161191059) (lf 1630279) (lf 2072701) (lf 14161191059)) (node (lf 85232590957988797898440714) (lf 118211795902611) (lf 3490139) (lf 85232590957988797898440714)) (node (lf 88521290514584) (lf 120960977551514) (lf 131951596797976) (lf 88521290514584))) (node (node (lf 13624254603) (lf 3691405335) (lf 130307900154029) (lf 138553901154406)) (node (lf 1237015) (lf 13490512009) (lf 3326211) (lf 1237015)) (node (lf 8043618172539944263818) (lf 16443449557) (lf 3359083) (lf 8043618172539944263818)) (node (lf 11879653543) (lf 995415378645057692) (lf 138548935098396) (lf 11879653543))) (node (node (lf 112711552966797) (lf 12685107379) (lf 24831221842) (lf 112711552966797)) (node (lf 118208171548823) (lf 129206509461643) (lf 3408175) (lf 118208171548823)) (node (lf 8117414157133615890572) (lf 118761685926086) (lf 3539325) (lf 8117414157133615890572)) (node (lf 128654404575370) (lf 6241853473) (lf 119858981978166) (lf 128654404575370))) (node (node (lf 927820697673220230) (lf 139100906021037) (lf 139104664576181) (lf 927820697673220230)) (node (lf 119307280490633) (lf 5302214671) (lf 3408193) (lf 119307280490633)) (node (lf 2214846493) (lf 1117012018962530504) (lf 1179664) (lf 2214846493)) (node (lf 401425) (lf 127558852821158) (lf 138550948364346) (lf 401425))))) (node (node (node (node (lf 1204363) (lf 131953275011240) (lf 132506789404873) (lf 128656685744206)) (node (lf 97316510998665) (lf 1135011022429913260) (lf 1135043461982863540) (lf 97316510998665)) (node (lf 972865490711134344) (lf 113813011087502) (lf 3359055) (lf 972865490711134344)) (node (lf 2214830105) (lf 51133398212635) (lf 138548129792016) (lf 2214830105))) (node (node (lf 110511187370119) (lf 1089971177462849682) (lf 129207851638955) (lf 136354072559706)) (node (lf 14161240211) (lf 127008023060679) (lf 139104664527069) (lf 14161240211)) (node (lf 102814874558611) (lf 133605092909203) (lf 3408225) (lf 102814874558611)) (node (lf 1482925) (lf 68725718605853) (lf 100066027552796) (lf 1482925))) (node (node (lf 13624369291) (lf 100617260679318) (lf 1080994218401956012) (lf 133057014022256)) (node (lf 47830836371475) (lf 1663051) (lf 3211543) (lf 47830836371475)) (node (lf 121506840682651) (lf 1761367) (lf 3482023) (lf 121506840682651)) (node (lf 15637749897) (lf 778327) (lf 119857371365406) (lf 15637749897))) (node (node (lf 2080497675) (lf 12550824091) (lf 134706483716275) (lf 2080497675)) (node (lf 118209782145171) (lf 1053962173263995018) (lf 3309875) (lf 118209782145171)) (node (lf 10551960966121102950414) (lf 1777753) (lf 3473791) (lf 10551960966121102950414)) (node (lf 11879686285) (lf 15705358563) (lf 136351656640566) (lf 11879686285)))) (node (node (node (lf 9597689991) (lf 63225878470707) (lf 136905372803273) (lf 138552290541646)) (node (lf 792721505079378060) (lf 12483739806) (lf 2039929) (lf 792721505079378060)) (node (lf 50029859676187) (lf 925775) (lf 3408215) (lf 50029859676187)) (node (lf 2214797329) (lf 12765570287405265141786) (lf 102264782405656) (lf 2214797329))) (node (node (lf 900812294652502150) (lf 16443154611) (lf 1062978719843958954) (lf 1966192)) (node (lf 117108257235091) (lf 127007486173319) (lf 139104597409980) (lf 117108257235091)) (node (lf 120409073885339) (lf 1089988771796639890) (lf 3539297) (lf 120409073885339)) (node (lf 1324114369164140550) (lf 121510733455517) (lf 119857237147676) (lf 1324114369164140550))) (node (node (lf 95117487743115) (lf 991257) (lf 24696987696) (lf 138555109113976)) (node (lf 47832447049751) (lf 129206509478091) (lf 3440927) (lf 47832447049751)) (node (lf 121506840682645) (lf 12617996333166656897046) (lf 3252619) (lf 121506840682645)) (node (lf 1342130966965346314) (lf 6376087631) (lf 131951999451166) (lf 1342130966965346314))) (node (node (lf 113809185431691) (lf 4094124061) (lf 134156727894194) (lf 113809185431691)) (node (lf 6715326495144419672198) (lf 13758980237) (lf 3359035) (lf 6715326495144419672198)) (node (lf 10805829775) (lf 136903762043093) (lf 85771570872336) (lf 10805829775)) (node (lf 8707709976289488486540) (lf 24025817158) (lf 119859250413626) (lf 8707709976289488486540)))) (node (node (node (lf 10134610055) (lf 102816485367955) (lf 1080992019110232232) (lf 131955757547606)) (node (lf 3422773267) (lf 1745097) (lf 16712106216) (lf 3422773267)) (node (lf 32437673615371) (lf 63228026216531) (lf 3359067) (lf 32437673615371)) (node (lf 88521357631633) (lf 120960977617098) (lf 1245208) (lf 88521357631633))) (node (node (lf 9597722763) (lf 1098981675319574676) (lf 132507057873069) (lf 128658296356966)) (node (lf 117108525703317) (lf 1035945575462789254) (lf 3195139) (lf 117108525703317)) (node (lf 120409073868939) (lf 16443416787) (lf 3457383) (lf 120409073868939)) (node (lf 127005875298439) (lf 139103053717661) (lf 131951865233436) (lf 127005875298439))) (node (node (lf 112711552835723) (lf 1414163272303001626) (lf 16175136944) (lf 112711552835723)) (node (lf 100615582834835) (lf 129206375243915) (lf 3211559) (lf 100615582834835)) (node (lf 8117414157133615939732) (lf 119311441748119) (lf 3375485) (lf 8117414157133615939732)) (node (lf 129205167022219) (lf 6375989279) (lf 102266795671606) (lf 129205167022219))) (node (node (lf 113810124955787) (lf 103916399665309) (lf 136905641320661) (lf 113810124955787)) (node (lf 84122774184073) (lf 1062970472097464460) (lf 3522875) (lf 84122774184073)) (node (lf 720663361889681550) (lf 136903762043033) (lf 113259361976336) (lf 720663361889681550)) (node (lf 166029477330958) (lf 128108608643271) (lf 131953878499386) (lf 166029477330958)))) (node (node (node (lf 13355901063) (lf 133602945163411) (lf 24294285386) (lf 1785946)) (node (lf 10403111059) (lf 56630687948871) (lf 25502392412) (lf 10403111059)) (node (lf 87421711769747) (lf 133605361361107) (lf 3539291) (lf 87421711769747)) (node (lf 88521290514576) (lf 120410617757850) (lf 133051108442136) (lf 88521290514576))) (node (node (lf 10403045515) (lf 3691307031) (lf 139104396091597) (lf 131957099724906)) (node (lf 30238650343447) (lf 15638143177) (lf 3482023) (lf 30238650343447)) (node (lf 8043618171440365453450) (lf 14564368533) (lf 3391851) (lf 8043618171440365453450)) (node (lf 11342766217) (lf 1135028616763703452) (lf 100066161770526) (lf 11342766217))) (node (node (lf 918828891648401546) (lf 12685107371) (lf 24831221810) (lf 918828891648401546)) (node (lf 100615582834823) (lf 129207314768011) (lf 3440943) (lf 100615582834823)) (node (lf 1302559) (lf 972895731106496662) (lf 3359103) (lf 1302559)) (node (lf 11879686315) (lf 761889) (lf 1490998) (lf 11879686315))) (node (node (lf 927828394254614662) (lf 139100906021021) (lf 134706483601589) (lf 927828394254614662)) (node (lf 720660063086346376) (lf 5302181903) (lf 3473729) (lf 720660063086346376)) (node (lf 2214846489) (lf 977398781112287384) (lf 126453501706256) (lf 2214846489)) (node (lf 925745) (lf 1044962122311188646) (lf 117661569302606) (lf 925745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1832328c32306b9 0x14c2329c649061e 0x158426545318ac2 0x137a32ac4fb0997) (w 0xc2226fc5350aa6 0x158427d46578082 0x19241b6859c8cb3 0x197608c81628cb7)) (q (w 0x174c2fd83c5030a 0x130c281465f8c4e 0x198600b830a8a07 0xa6a331c3e507f5) (w 0x154c294466586ea 0x13142af84b48ccf 0x19a62b0855e898b 0x1542335c4b50a4a))) (q (q (w 0x19b624883ef0a62 0x15c2277c56109dd 0x14da337c5cf0626 0x154229bc3f5097e) (w 0x19a624884b50cd2 0xe5a26dc65909b5 0xaac182467185b2 0x19d60e0841a8ce7)) (q (w 0xc2233bc2f70535 0x19ee1ce8679807e 0x135233ec2cf0611 0x1cc185467f8986) (w 0x1a0e00c830a8d03 0x15aa2b4c5690969 0x135626a84b50986 0x1a16270854709a1)))) (q (q (q (w 0xd8a343c0750615 0xf1c308468981c2 0x4640b2468b878a 0x171a347c1850d1b) (w 0x7d2348c3c50796 0x1a562e08693839a 0x13ea34bc2210011 0x10cc228469989de)) (q (w 0x1a761bb849a8d37 0x59a34fc47508e1 0x149a350c2930caa 0x14aa293c5590ab6) (w 0x1a8e280852b8a5a 0x142a284c5470a11 0x138e271850b8a5a 0x13f62ac855b09f9))) (q (q (w 0x1a96094812d0011 0x149428bc5610a2d 0x1aa626084f48d4f 0x1334355c55b09e1) (w 0x1aa6354851c8d5b 0x22357c6a50bdd 0x1abc358c1270256 0x47c09080088d5f)) (q (w 0x15962b284b48d67 0x1ad61d882cd0739 0x1802332c3710cc9 0x138235bc00900ee) (w 0x13fc0fb84bf897e 0x4f4003813a89ff 0x4f61e286288277 0x133c35cc5530a21))))) (q (q (q (q (w 0x14362b0850c8d77 0x12d427085470acd 0x139235ec1f709c3 0x92c30d44e58986) (w 0xec414d461b8bb6 0x176c1b485e68d7f 0x143628685248d83 0x134a361c55b0ab1)) (q (w 0xddc24c44c18982 0x1b1623a849889a7 0x17b2351c6a30525 0xc941b046c7878e) (w 0x1b2e21f84508d93 0xa4a366c47508dd 0x158428344ff89fe 0x1462367c5250a0f))) (q (q (w 0x101432546d18ab6 0xaac18546d38c7a 0x1b5e150830a8dab 0x134236cc4750929) (w 0x10fc22a44d18a12 0xc14021807a8db7 0xb6c1cb46dd8616 0x1b8618b86208dbf)) (q (w 0x1b8e138826f0b79 0x12d414986590abd 0x16e413785f88abf 0xf1c1e585c48b73) (w 0x1b961e585ca8cb3 0x552116c22d0175 0x1a140b346e78766 0xa0c0ad46e983ee)))) (q (q (q (w 0xc741b046eb8772 0x70422b46ed86e2 0x13540b346ef837a 0x1bce15f84568de3) (w 0x1bd60f081ed0859 0x154429ec5610a79 0x1be6157830a8def 0x1bee13981cd04b1)) (q (w 0x15222a6c5530a99 0xab418545498ac2 0x1bf6189857a8ac3 0x1bfe20f853d0aad) (w 0x15d2380c01f0615 0x1c0e2f585c100ea 0x11522a5c55b0a95 0x7340fc470583f6))) (q (q (w 0x7d426d82928e0f 0x1c2e0fe82710e13 0x1372386c2db0611 0xf0a278c4f10ab6) (w 0x92c2d0470f866a 0x1a6412c47118492 0x182e1e4860a8d33 0x1832389c3c90bb1)) (q (w 0xf2430047158792 0xa741af4717878a 0x130e26184f686bf 0x13de1d482730945) (w 0xfd238cc2490b25 0x13bc2ab471b835a 0x11402384308e3b 0x1c8616c83088e3f)))))) (q (q (q (q (q (w 0x1c8e02080430861 0xb64392c3c70bfd 0x1822393c3c90d16 0x10cc21547298626) (w 0xf241e585c28e57 0x1cbe34882d90e5b 0x12b2398c26d0961 0xf2c2c547338866)) (q (w 0x1cde18985ce8e6b 0x1afa39cc3cb0b7d 0x1cee1cb86bf875a 0xc12392c3c90e49) (w 0xcf4244473d8542 0x1d0609a839a8e7f 0x15023a1c3cb0b99 0x1d1e27987458a8e))) (q (q (w 0x1d2625982330959 0x108a3a5c20f04ad 0x1d1c12c474d839a 0x156c29f474f8846) (w 0x9643a384208a7f 0x1d4619b832e8e8f 0x9523a9c1990af1 0x101c22847558986)) (q (w 0x1e41e286b68eaf 0x17ba35bc71705f2 0x7ec22b4759878a 0x1d761e286208eb7) (w 0x12ca3afc3c50c45 0x120425847618682 0x7fc0fe85828ec7 0x1d9e15083628ecb)))) (q (q (q (w 0x14d23b4c323073d 0x137c1f945358aa6 0x841b244df83e6 0xcec14d4553803a) (w 0x1db615c83608ed7 0x71420c476f856a 0xd923b8c45108aa 0xcec1cd4773855a)) (q (w 0xbac1cd47758536 0x1de619a829a8eef 0x82610581a30411 0x108a105c6ff0949) (w 0x5d418546ff8e8a 0x1dee00b83068e8b 0x12b23bec1cd0e8d 0xf24303477f867a))) (q (q (w 0x1e0e15c82b28f03 0xf02351c6a307c5 0xd821dfc3bf0532 0x199434443c18646) (w 0x1e161a0846c8d13 0xc123c3c31f0736 0x1db41b2478985b2 0x1e2e179808c8edb)) (q (w 0x58a3bbc777073d 0x11ca3c6c3d50182 0x156c266421d843a 0x19ae33583e28f1f) (w 0xe243c8c6d10ac5 0xf141d18793896a 0x1e5e1f2846c8f2b 0xb92356c6ad04b1))))) (q (q (q (q (w 0x1e661cd8397008e 0x1e6e11784690911 0xba3cec2f10891 0x115a3cfc015057a) (w 0x1e3c28c47a1880a 0xb24087838c8a33 0x11440f4879c8f1f 0x14b42b4479d88ae)) (q (w 0x151c28d47a38a3a 0xb2421283890a82 0x150608681628a37 0x244047800f005d) (w 0x151e1558364801f 0x1e9618580190db9 0xf8a33cc0470cf1 0x10e421447a78d4e))) (q (q (w 0xf8a3d5c2cf0f53 0xff2288c5110cce 0xf8a333c1b30812 0x13404547ad86da) (w 0x6ea3d8c06d0f5f 0x135432e47b3837a 0x1ede2b184b48f6b 0x19aa3dcc3a90cd5)) (q (w 0x156c2b147bb8746 0x127c2acc4b50ab2 0x158e01280fe8ab7 0xd823dec5570941) (w 0x13f425247bf8486 0x1f0e03783088f83 0x12d2289c52d0a25 0x130c2b545678ace)))) (q (q (q (w 0x1f1e25a825b0f8b 0xd82276c50509d9 0x19aa282c35d003e 0x6c18247c98322) (w 0xab43bd47cb8612 0xad41ae477b8ee6 0x1f2c15b47cd8a0a 0x1ae41a747cf860a)) (q (w 0x103424d45298a52 0x10340d983fc8fa3 0x11e410a846e8fa7 0xff401082b28fab) (w 0xabc20147d787f6 0xfec33a84028fb3 0x1f6e20284948ceb 0x10b23eec4750959))) (q (q (w 0xb3c3e747df8cae 0x11e410a84708fc3 0x1f9608c838c8fc7 0x11b4239822f0919) (w 0x1fa60ef84548fcf 0x14723f5c3790931 0x4dc1cf451d8a5a 0x1f163e284b48a5b)) (q (w 0x56a3f4c7e90859 0x1f1412b47ed80be 0x1fbe1d684ac8f8b 0x10ac214804905c5) (w 0x1f7e16e87de8fe3 0x1e4625a87910715 0xd723f9c1e103b1 0x1c7425147f58556))))))) (q (q (q (q (q (q (w 0x1fde20284508e3b 0x1a4204dc09b0459 0x364376422d8d6e 0x1bae02e86ea8d6f) (w 0x1a3a32ec3d10cb9 0xf143dd468f8796 0x12ee25d80008ddb 0x225ec4bd0001)) (q (w 0x12e400044b7896e 0x12d62b584b48003 0x225bc555096d 0x148c25d40018a9e) (w 0x12ee27c84bc8973 0x115a25ec3370f35 0x11240f481a30832 0xc2227cc7710833))) (q (q (w 0x2a4237452385d6 0xbc422a454f865a 0x15ae21f87708aab 0x95a3cdc4b909cd) (w 0xb541ce47bb84e2 0x1fee16687ce8ff3 0x11ca3c2c3350f09 0x5923fec46f066e)) (q (w 0xb9a3ffc30109a2 0xc2c18288018086 0x115c0f484489007 0x7b4223480588a2) (w 0xb1c18444478962 0x202623b87da900f 0xcb23e0c7c10525 0x13540b1480b8146)))) (q (q (q (w 0x83418a847089ab 0x1e76202879c901b 0x101422b81fb0f81 0x10240f282048f83) (w 0x10fc22884550966 0x20461588364901f 0x11822acc5590945 0xcdc2584813841a)) (q (w 0x205e13f84b0902b 0x107a225c1e30895 0x12b237bc4910dee 0x20662408447888e) (w 0xd8240dc4810959 0xe9c1c5481d862a 0x8cc25943a7821e 0x20861198488903f))) (q (q (w 0x5740ac80990171 0x209600d83649047 0x208625688210965 0x1a8a413c2eb0851) (w 0xb241c44829831a 0x1e4e16487929057 0xa6a416c0dd06c1 0x12ca417c3b70772)) (q (w 0x1dfa418c45503ca 0x28c198477f8676 0xa9c419c36306ba 0x20de20383fa906b) (w 0xa9c1fd4839854e 0x20f61f288389077 0xd8a41fc2bb08a1 0xa9c1b1484181ba))))) (q (q (q (q (w 0x21161f287e69087 0x11b2423c3e50851 0x6cc20048498636 0x212623d88489097) (w 0x1002426c0e306c5 0x11f4237484f854e 0x10d4169842890a3 0x2156177808a90a7)) (q (w 0x204242bc19b0115 0xa9c1ae481181da 0x128c29383e290b3 0x1db412284008a4f) (w 0x72242dc2a7080e 0xaec1fe41c98052 0x14a41f1485d8806 0x20a613788288a53))) (q (q (w 0x1fc242fc2330919 0x21861f2884705d6 0xd72431c2b106c5 0xafc34d4865907e) (w 0x2196219886510cf 0x21a623e821908dd 0x21ae3f88465095d 0x21b61ce80a7065d)) (q (w 0x157a437c2bf1009 0xa5c41a487184e2 0xa542038804906b 0x21d605e881c90e7) (w 0x208243bc2c70739 0xebc14d4821887e 0xbc422548798766 0x218a225c4290862)))) (q (q (q (w 0xaa41b1487b81d2 0x21fe01081b890fb 0x107a440c43f0959 0xfea441c39d058e) (w 0x10a243fc3fd10fe 0x103c14d4885886a 0xdcc1b7829a910f 0x222e20583fa9113)) (q (w 0x1f5a41dc40b1075 0xa6a446c3fb0572 0x126a447c37b06f2 0x103c24d4891880a) (w 0x21b643683969127 0xa4a44ac1290735 0x120c24b489784e2 0x1ea616987a89133))) (q (q (w 0x226e2b2854d08b9 0x122a44ec3151059 0xa0c259489f8466 0x228e208849a9143) (w 0x812452c029020d 0x11e424c48a783be 0x22ae19484729153 0x1162456c6bf0fb9)) (q (w 0x9c43e048af8402 0x22c60f684b08f83 0x22ce17882ed072d 0x222245ac3b10fb9) (w 0x11c245bc3231166 0x22d245cc4790432 0x22245ac889116e 0x1104257408980b2)))))) (q (q (q (q (q (w 0xa6c21f87dc916f 0x22f618f86bf1177 0xc122a7c54f08d9 0x71420b48bf859e) (w 0xde43fd829a9183 0xc1415c87ce9187 0x231619986708f9f 0xa6a463c2cd10d9)) (q (w 0x78c0ec48c9859e 0xab433083629197 0x233624084988cc3 0x1152467c06f0619) (w 0xb6c18248d18402 0x206640c829a91a7 0xa6a463c299118d 0xe7240dc6bf1036))) (q (q (w 0xa8441948d590f2 0x195c21848d7852e 0x231246dc2dd11b3 0xa8c18248c58676) (w 0x237e16c867291bb 0x2aa442c2cf1109 0xa5c1de40af815e 0x238e067816691c3)) (q (w 0xc2a472c29d07dd 0xbac3b548e780c2 0x23ae16e830891d3 0x23b619380e706c1) (w 0xc6c477c47708d9 0xca409a839e91e3 0x23d6176845091e7 0x201247bc4050ce6)))) (q (q (q (w 0xd8247cc29b081e 0xa543f048fb864e 0x23f618f846c8fc3 0x10cc433877f0535) (w 0x19cc400830a8eff 0xa641be48018556 0xa84401437d852a 0xbb420c48ff852a)) (q (w 0x240611582228833 0x1dc247ac8f51009 0x10cc22a44198832 0x1de617587789207) (w 0x10023ecc1b70fb1 0xca444a4905836e 0x6dc1578400912b 0x24261998330920f))) (q (q (w 0xaac1b180a30fe9 0x242e0de84008feb 0x2436053809f0a8d 0x243e1fd82bf0ce9) (w 0x222a410c2991041 0x91c147488b8546 0x244e37783fc9223 0x125a48ac1bd0371)) (q (w 0xa941854917881a 0x246e18b834e9233 0x5da420c6651081 0xc5c1a6491d823e) (w 0x1aa63548258923f 0xa5415c88671005 0x2486241849890cf 0x962491c2f1095d))))) (q (q (q (q (w 0xbc422849258986 0xcf424549278536 0xafc0e2841a8917 0x24ae088838a9253) (w 0x2233ac3e50ce9 0xd8a051c01d0146 0xc4c2b9492d855a 0x24c618785d8925f)) (q (w 0x179244ec89d0715 0xea43514933861e 0xc442b9493584ea 0x24e603a892e926f) (w 0xc941b28303073d 0x24f612785e69277 0x163249cc9391261 0x179c360836d01ba))) (q (q (w 0x25061f28430927f 0x1dcc15683950619 0x24c649885e4861b 0x225a497c92f0bc9) (w 0x20a24a1c2710d32 0xedc3b14829874a 0x245600c89148ec7 0x251619e833308d9)) (q (w 0xccc196494787ca 0xe7405383969293 0x253614084b09297 0xe22405c3331015) (w 0x55a4a7c3e30d4e 0x70c3cf4951824e 0x25424a9c08b011e 0x2640ae49518162)))) (q (q (q (w 0xb0c007409982b2 0x22007c091038e 0x255e039895580de 0x22344acc2bf0535) (w 0x11ba4adc3e5128e 0x17a4aec21908f2 0x17e0aa815703d6 0x257e08783d102c9)) (q (w 0x1ad44b0c2a30535 0x222412685d292c7 0xb34332873512cb 0xf2c32c86910e5a) (w 0x1cb4339865892cf 0x1ee03d830892d3 0x12624b5c09f0011 0xf64336496d8682))) (q (q (w 0x1bc4b543d98ba6 0x1cb43488309073e 0x19b632c850506c2 0xa6c336833b072d) (w 0xe5c348466d8d22 0x1704139877c92df 0x25c60858691026a 0x1704139871d0df5)) (q (w 0x1a444b88009026e 0x1c7412c49718216 0x2409a85c104e6 0x1d0c21686790396) (w 0x16941cf810b12e2 0x25bc1d0887905e2 0x1a4439d85d50cda 0x1cf432c872d0ef6)))))))) (q (q (q (q (q (q (q (w 0x1cb2336c72d0cb2 0x1cc183471d8f86 0xe7c3484307855a 0x13bc2ab84f692df) (w 0x13de21681cb04b2 0x196434883250cd9 0x19b438e80088cdb 0xc1e3968659060e)) (q (w 0xe6a336c2ad0d01 0x25941ae46818d7e 0x1cb418382cd0cb2 0x3b4004471d8d22) (w 0x25c632c896581ce 0x1cd44b8871d0e71 0xb6c1ae836506ea 0x1cb41508691060e))) (q (q (w 0x25c439c471d8cb2 0x25d6336800892e7 0xb6c32c871d064a 0x1c76183872d0d22) (w 0xd741b2896712e5 0x1cb434882db0cb2 0x14cc29f874c92e7 0x172a299c74307de)) (q (w 0x1d042e085330556 0x25cc14e82ad0012 0x1c7414d86bf0632 0xb3439782c70cb2) (w 0x1cb4348830705b6 0xd8444483d88a67 0x16921ecc325013e 0xe8443c820b04ea)))) (q (q (q (w 0x2419283d90736 0xaac15682a10dca 0xb341638659053a 0x1754396869105b6) (w 0xc1c39787430a66 0x222437b85d28417 0x14ce192835d06ce 0x1b962e9836d0ded)) (q (w 0xb1c32c853312e9 0x1cb434882db059a 0x82c183872f0e86 0xc1e43784188417) (w 0xc1432c835d1112 0x15c418985cf0e5a 0xc1220cc3ed0416 0x1cb420c8533859a))) (q (q (w 0x82c03d44198d22 0x1cb432c8419055a 0x1cb433c896e8def 0x126437246f78dee) (w 0xb1c3a1833b0682 0xb3414d86b70e6a 0x1bdc16d80090542 0x196420c82ad0d22)) (q (w 0xf641cd46e58e5a 0x24166829d0dca 0xab434886f705b6 0xf6639686590832) (w 0x7dc14481ad0e71 0xfbc29d84e50d2a 0x184178845503f6 0xb4433c8309073a))))) (q (q (q (q (w 0xab415080090536 0xc641928743053a 0x1cb432c869107b2 0x2418386608833) (w 0xc1416682db11f2 0x106439686910cb2 0xf6418c832507da 0x15c439b86590d22)) (q (w 0x236c00443078416 0x1e243968659055a 0xf66192832307d2 0x1066348872d0cb2) (w 0x9cc14d88b309ed 0x4d41b085c10676 0x169433c8009013e 0x42c3c482a110f2))) (q (q (w 0x1064338877b073e 0x19642ea83070e5e 0xc1e1f686910e5a 0xf643c482a10e75) (w 0x1a4439686590e5e 0x1066182872c87b3 0xa8400486bf0cf5 0xc1c3968419055a)) (q (w 0x10663488659064a 0x19841b9824f0ba5 0x2415086890e6a 0x106416682db0536) (w 0x1cb432c83250632 0x25ac1b044198d22 0xe6c4b98967055a 0x1cb432c86df072e)))) (q (q (q (w 0x5c36e44f78d22 0x14ee150876d0616 0x7342d2826f0e8d 0xa2400485c10252) (w 0x42c4b98739055a 0x1afc34082db09ee 0x1cb432c853b0e76 0xf643a186910416)) (q (w 0x82e20c83ed060e 0x222414d8839121d 0xaac39782cd07d6 0xc8c396820b0b96) (w 0xc1e34886590632 0xf661ae80a306c5 0x1cd44b8824d0e71 0x222433285470ba6))) (q (q (w 0x100c1ec8307049b 0x82c2e582ab07d6 0xb6c166872f0cb2 0x1942183c72d0d22) (w 0xb6c1838323049a 0x172c1558691059a 0x25a432c872d0416 0x82e1e5820b0b96)) (q (w 0xd8a126c6990525 0x28400443079212 0x13de11782228833 0xd9229dc47308da) (w 0xc8c23946598ede 0x19ee3bb87748ce3 0x1a4607480e50011 0xfec20181c10371)))))) (q (q (q (q (q (w 0x189c1bb85948d33 0xd8c372c24b0492 0xa342ee830b02ea 0x1dc417683088def) (w 0x1cb612586268e3b 0x1b9614686e50bb9 0x2405d812102ed 0xcdc04e8235045a)) (q (w 0x165406e882d0206 0xa342ee82490932 0x1a2c37286f7055a 0x92c313820b0e2e) (w 0x8b6105828d0bba 0xa4a278c4f104b1 0x40a0c4c26f0312 0xf1411646e5815a))) (q (q (w 0x1dcc1998362845b 0x1db433d46f7855a 0x232c214467b86c2 0x9bc384472f8862) (w 0x5cc1054735839a 0xa6c15f840082e7 0x10b421882f107d2 0x22243884737873a)) (q (w 0x1e0439b82d31082 0xc8c10581cb039a 0x152c23047398632 0x1ce40fa84dd08c3) (w 0xc54191860b041e 0x15dc1b2836303fa 0x8b403880190036 0x1c4c1e385ff00c2)))) (q (q (q (w 0x5cc14585eb051a 0x16aa26ec3c90416 0x1c24307826f076a 0xd8a39cc1fd0e16) (w 0xfa414d82a70e6e 0x1e04216843105e2 0xe740c98739039a 0x1b402180410aee)) (q (w 0x8b418c83250012 0x17ac1e385ff00c2 0xf2410581730516 0x1a742c8473789ba) (w 0x70412582490e2a 0xf241e385ff0372 0xc8c39b47398e26 0xa3426e867b0e72))) (q (q (w 0xf242ff822d0416 0x82c0ba8173078e 0x1376155840282e7 0x222ffc1750415) (w 0x82c39bc07700f2 0x82c39b81728e73 0x15262a484628e6f 0x1d060fe889709f6)) (q (w 0x1afc44782bd0201 0x186c3a0861d0d6a 0xca404e8619041e 0xc0c4a5839f062a) (w 0x1cd42d643038bb6 0xe4416c805f0c2a 0x2742bc81fd060a 0x9bc1da85ac80bf))))) (q (q (q (q (w 0x73438587090c3a 0xe7c1cd82d90c2a 0x14cc02f439183fa 0x64c1c885930606) (w 0xa2c49d85790d8e 0x8b439b8131051a 0x1d403b8061078e 0x17e2ff820b02e6)) (q (w 0x24ec181c7190bb5 0xf1c1168131051a 0x3d42ff820b02e6 0x17e0b9873900be) (w 0xddc1b18015020d 0x92412585910e2a 0xf24004830d0e26 0x8b40bb8133051a))) (q (q (w 0x41a0b9c20b00be 0xabc00a82a51186 0x1c9430d87190616 0x8b40bb81330012) (w 0x82c14683c70bb6 0xe4614e83f4861b 0x5ce02f81730619 0x24392805f0e01)) (q (w 0x17c11687250e1a 0x1c34004430d82e6 0x16422ffc0e90a67 0x3741e4861b8492) (w 0x8b402f85ff0e26 0x5cc105830d01d6 0xc36153829a82e7 0x5dc07280d50605)))) (q (q (q (w 0x17c0b98131051a 0x17e1e3822d0416 0x82a0b9c2ab0d31 0xef2116c05f02d6) (w 0xc0e25884af05e2 0x1c2e114822f092d 0x1c5602f816d0415 0x19ec19285610a65)) (q (w 0x210239ac5950a67 0xc24166829b0542 0x66437e867b0632 0x82c0b682490e6a) (w 0x1bf61e2822d00be 0xf142ee80e50bfd 0x14cc105828d0dfa 0xa341e286fd0bba))) (q (q (w 0x7ca2ffc20b045a 0xf142bd46fd89ca 0x1cde1e285948e6b 0x177239cc16d00bd) (w 0xd541854741878a 0x1d1e1e286248e87 0x1cda26dc4db03e5 0xa6c38e83770492)) (q (w 0x1d0436a85ff0e8e 0x82c3a1876d051a 0x9c4258813c8e3b 0xdbc388413d84da) (w 0xa343a0871d06e2 0x4f43ac471d8416 0x1cda09ec20b0516 0x7f412487350332))))))) (q (q (q (q (q (q (w 0x82c02f81790526 0x13ec29883f28e6b 0xcdc19a813d0e6a 0x7ec26f413d835a) (w 0xbb43af8455039a 0x4f414d8309059e 0xd841b1829d0542 0x1b543ae81ad0e3a)) (q (w 0xa343a0828b0eb2 0x4f62ff87470416 0x4f21f9c2c70849 0x4f6105805f02da) (w 0x14ca0b6c7670535 0x4f6116813d0e2a 0x8b615f82bb06c5 0x7f42bb81990c35))) (q (q (w 0x16440ca85aa8333 0x13ec149824904de 0x17ac10781990a92 0x1c4c14581790792) (w 0xc8c3058315051a 0x82c02f816b0cf6 0x82c39c813d0e2e 0x666254889e827b)) (q (w 0xf2600c801b0805 0x17c105816f0279 0x12a63938308827b 0x9bc38481cd0c2a) (w 0x4f4392805f02f2 0x12a439244df83fe 0xa2c2f644a9827a 0x1d40cb85ad09be)))) (q (q (q (w 0x17c10583130af2 0x137e1e3813d0e4a 0x1c62298c28b0415 0x176c13785ad032a) (w 0x14f42114533851a 0x14cc149854989f6 0x1c940bc8309058e 0x1842548615039a)) (q (w 0x7fc29886c709be 0x4f4105805f078e 0xcbe19a832e89bf 0x137c09e83c70c2d) (w 0x95437f84f289bf 0x2743f64255841e 0xe6c25987510882 0x16b40cb83b50962))) (q (q (w 0x9b4138826f0c3a 0x1fb212ac61904aa 0xcdc23e84410172 0x12c41cd84b3112a) (w 0x16b40ca8197076a 0x1c62279c26d04de 0x5e414981fd0ea6 0x82c14685db00be)) (q (w 0x18540e68549027a 0x5bc18482c70952 0x4f4392828b0d8e 0x1872298c20b00be) (w 0x954298827109e6 0xb3416d8615039a 0x176c18484a9058e 0x5bc146872509be))))) (q (q (q (q (w 0x17c0b5828b0d8e 0x17e09e868b0416 0x4f614d831f0d01 0xff202fc3c700bd) (w 0x36c004416b880a 0xa242ee416f81aa 0x95615d82b68417 0x11421e3c2b9056d)) (q (w 0x256424b44a9881e 0x13ce23a849909bf 0x8ac21782610445 0x10e425684af05d6) (w 0x12644a284f284c3 0x11bc23680a904c2 0x251426f426188ea 0x10ac1768430885f))) (q (q (w 0x1a641aa82b289bf 0x762279c00311b6 0x2a41328223034e 0xa5421a841709e6) (w 0x137c1328223034a 0xb5c0ec44f38152 0x69c24b84f30852 0x10bc26f82650446)) (q (w 0x10be237846d0152 0x196032806b0ae1 0x1942e180630aed 0x13ce03586f080cb) (w 0x170a298c0cf069d 0x4342d54533861e 0x16da2a4c5eb0b86 0x15e62fb85cf021a)))) (q (q (q (w 0x173a2d6c4370855 0x10bc24c45ff8a66 0x182e0ff844e885f 0xcc230ac7550969) (w 0x8a30cc393066a 0xf942014023855e 0x1a2e1f283fc8c3b 0x1222363c3350659)) (q (w 0x22c425646ff8ec2 0x10aa389c4bd0726 0x1bfc243443b8876 0x1bfe1888728890f) (w 0x1c561d183a50b79 0x189238bc3130ae9 0x1c763008719861e 0x1c962dd836d0b11))) (q (q (w 0x1c9e313836d0b29 0x1962394c3a50b51 0xc3c2c14735864e 0x1ce614e83008e6f) (w 0x18a23a0c30f0b21 0x1c5638a85af0752 0x17623a3c475095d 0x144448d4751853e)) (q (w 0x1bfc39b85768a23 0x1cde0f181a88dff 0x223a9c12d0739 0x104c489475580e6) (w 0x1d6610181a88827 0xac080475d8402 0x10cc40f87328ebf 0x114e20284528ec3)))))) (q (q (q (q (q (w 0x1f223b3c0470271 0xc442b8476f80be 0x1dee124858a8eeb 0x7343db853f0841) (w 0xb241c6478180be 0x143e361850e8fdb 0xad240fc12f0735 0x21be1988833000a)) (q (w 0x198a210c1cd0841 0x21fa44fc2bf0572 0x762458c1a30836 0x1419648c38092) (w 0xc9c00442b38566 0x243e16f80089197 0x10ba489c30f0b9d 0x174a49dc46f042a))) (q (q (w 0x16fa4acc5bf0496 0x11c0a049678496 0x916122836292d3 0x168229bc5370acd) (w 0x8a22d0c36906d6 0x25be11784690152 0x1f324b8c2c90c89 0x17124b9c35d0576)) (q (w 0x90c27b497581c6 0xc6c1b0846d0142 0x115a121c7fd128a 0xa342e044f78822) (w 0x64c2b849778512 0x1ac2ec4979830a 0x25f6151878892f7 0x202a242c4850535)))) (q (q (q (w 0xd040cc480b86ae 0x186605386188333 0x1f923f7c47b0fdd 0x9dc4a847e587a2) (w 0x14c61ea853092a3 0x1e3a48dc3cd1235 0xf441d3478f879e 0xf461e8868c874f)) (q (w 0x15a21eac3d511c5 0x63449a43cb8796 0x146e1e7851a8d1b 0x247a3fdc2950ff5) (w 0xdcc46b43cd879a 0x20a61e2882891c7 0x157a3c9c3cf0f25 0x1234237491f84de))) (q (q (w 0x5c412448d8ffa 0x24d61d0839a904b 0x25fe30783110b0d 0x106a4c0c2b506c5) (w 0x1fe24c1c3fd10ba 0x10a209ec13d0d7e 0x2462215c42b1186 0x8cc24b47f980f2)) (q (w 0x261614284b09187 0x20124c3c2c90849 0x1f2a4c4c45105ea 0x110422a498b85b2) (w 0x263e19b8360931b 0x162a4c8c2c3005d 0xc5c22e497592ea 0x110424388b69327))))) (q (q (q (q (w 0x2656191846c916f 0xe724cbc3230a09 0xb7c2964999825e 0x121e24384ae9337) (w 0x186625e86190961 0xd841b282b90ed5 0x24d618a8934933b 0x170a4cfc40908ad)) (q (w 0x122c24d49a1853e 0x1243b4448b892e 0x6b42ec49a3808a 0x4342d749a58c0a) (w 0x26a60b283d1134f 0x125a4d5c40510fd 0x7343a749ad88ea 0x269e08c89a68e9f))) (q (q (w 0x164e06780bf0b25 0x62e0c581870ad9 0x26be08881190b49 0x163c2e080c10bd9) (w 0x163406085da9363 0x1b443c745938b26 0x7d434283d08bb7 0x1bf425a49b380c6)) (q (w 0x18ea4dac1ad0dfb 0x19ea4dbc5e7035a 0xafc32849b98646 0xb6c4b949bb8576) (w 0x11c41fb80a10012 0xd043c289970ca2 0x1da44dd829b11d2 0xc8c1cd87771372)))) (q (q (q (w 0x1ffe1eb87fe937b 0x26fe14f806b0601 0x10ea20cc41906c1 0x72c0f9443b83a6) (w 0x27060ff829283e7 0xeea1d3c519074d 0x270e0ab815300b6 0x126c3fb8435111d)) (q (w 0x178c0d68636938b 0x88a4e3c1f70d26 0x70c10349c9800e 0x592103c08f0116) (w 0x26ca4e5c11900c6 0x49c00449b3839a 0x273e0268152939b 0x1be23e1c2db0f85))) (q (q (w 0xb644a549d180e6 0x2756202849693a7 0x10b2492c9250969 0x10b24ebc435059e) (w 0xcb24ecc43505a6 0x128a196c4730ffa 0x17c25a49db8d86 0x277e149850313bb)) (q (w 0x14643c749e183f6 0x27961d2892a93c7 0x279e115822f0961 0x5724f4c40f08ad) (w 0x11d4258433f867e 0x27b6035870893d7 0x236616c88d90e5d 0x115437982f10535))))))))) (q (q (q (q (q (q (q (q (w 0xfce1f9830893df 0x98230ac1cd0c29 0x1afc258426187ca 0x1a403384b893e3) (w 0x27d623d84b093e7 0x27ba4fbc5930b89 0xe8c4ed49ef8676 0x23f623b88fc93b7)) (q (w 0x27e60ef81e90859 0x115422b8443110d 0x27ee10081a8910f 0x157a4fec059011d) (w 0x17c43849ff83f6 0x26b415f88c09403 0xafc41748c18d8a 0xafe36289ad13d6))) (q (q (w 0x2142501c1c50d35 0x281e1f28a05842a 0x1fda504c1ff0abd 0xdec24d4a0b8882) (w 0x14fc2124a0d8816 0x1ac1e84a0f8f6e 0x22ae10f88aa9423 0x1a4a3a6c2c90e99)) (q (w 0x169a278c1cd09e2 0x1e6c1094a138496 0x193c1d186268427 0x9dc13d81a88f37) (w 0x4264811c942b 0x25e04b8212823b 0x56a109c1fd0e11 0xe8c2514a178076)))) (q (q (q (w 0x1a8603186a09433 0x16aa21ec43d0859 0xc3c31f4a1b84ea 0x287e14f871a943b) (w 0x10ba510c20309ed 0x114a511c46908d6 0x10f2229c1ed03ca 0x7f4350443d83a6)) (q (w 0xb6161802c8d43 0x183a512c3a30ab1 0x16fa513c64b061e 0x24f42c6497b92f6) (w 0x30c2c5493d8e22 0x16b2061c3470b26 0x1ac0b345ad83a6 0x28ae23a854e9453))) (q (q (w 0x28b628e83490715 0x2632464c8c90851 0x6b435e4a2f8402 0x28c614e83cc8d7b) (w 0x19ac2b48a2d09a9 0x144c1c2834e945b 0xe162b4866b09aa 0x28ce0d6829f0a6d)) (q (w 0x15ca51ac41108a1 0x192251bc5850496 0x1d5c4db4a39861e 0x26e1a2809a9477) (w 0xd162db82750c95 0x257a4f1c9e312bd 0x4645164a3d8cfe 0x28fe10687c4945b))))) (q (q (q (q (w 0x290630081110b55 0x249426081f107a1 0x464138856910e2 0x94e12981f490e3) (w 0x13d414981f104b1 0x33c2ee45018a02 0x8044fe46118c22 0x81e21f820693fb)) (q (w 0x37c03981b70045 0x1640ac4023804a 0x134037808a9487 0x291e014808a948b) (w 0x27fa524c1e5011d 0x10404549ff84da 0xc00281409497 0x250e4a1864a949b))) (q (q (w 0x552527c6ed0bd1 0xa0c5214a5180b6 0x294e0fd80909487 0x295617b809912d1) (w 0x295e1d780b702a9 0x26ca52cc0b501fd 0xa040ab49b383fa 0x131c0694a5b816a)) (q (w 0x131e101899e81a7 0x1f1252aca5502b1 0x132408d4a5d841e 0x64c2b740018002) (w 0xc3c2fb411b831a 0x284e50985ba8993 0x297e2ec824b0c19 0x17aa530c30f0b6d)))) (q (q (q (w 0xa040d44a638992 0x40a533c28314cb 0x29ae1bc8a69816e 0x247a536c18d0b55) (w 0xac3d74a6f831a 0x29ce100858494e3 0x29d632283a30c45 0x29de14381eb02a9)) (q (w 0x23a53cc1e51319 0x13e036804f0402 0x232253dc43f0fed 0x2712464c29b0872) (w 0xe943c74a7d880a 0x2a060ef81a894ff 0x6b41f84a83838a 0x5f451e851e950b))) (q (q (w 0x272c2c0451f94fe 0x260a51ec5f50b9a 0x43437d4a7f8372 0x17ec32785bb0ba6) (w 0x21e04382f68df7 0x2a1e2f586930c0d 0x2a262fb81cd0c7d 0x2a2e2fe83d10ba9)) (q (w 0x2a362f5806b0b81 0x188a0bec17d0a81 0x6442ce4a3d947a 0x6140c8858a951f) (w 0x163c508858a9523 0xe12549c5910b2a 0x18321c2c36b0182 0xc3c54ac59106da)))))) (q (q (q (q (q (w 0xdb42fd465b8cb6 0x16240c7856e952f 0x78c423418b8316 0x2a5c2c7418f9282) (w 0x16ac1d4860e83c7 0x17f44e585868adf 0x196e32d83e28b0f 0x2e24e5c4a50c1d)) (q (w 0xd0e0a981590686 0x1b144a2841506fd 0x10cc2154415935a 0x2a66175804a952f) (w 0x18a2545ca8b0c51 0x1c9254dc5fd0232 0x11520bec1e302fa 0x1bc1854a9d85da))) (q (q (w 0x1bee37d8642953f 0x1912550c2db0ce5 0x592551c5fd039a 0x130427281f90066) (w 0x19e0338569096a 0x1802552c1d70861 0x58c0358a8d0232 0xae41c04aa782ce)) (q (w 0x17ba554c36106ca 0x263c24447298e52 0xd643c144898e7e 0x43c2f7401f803e) (w 0x840dd43598b52 0x150432e85ae8e7f 0x6cc0e283fc8a83 0x16741b586168f07)))) (q (q (q (w 0x163c1b585ec8c2f 0x26460e38990931f 0x2792061c2390185 0xf4c4df49e5878a) (w 0x22de0d388b6937f 0x13ca350c1830d41 0xf1428843d787ae 0xf4e1e98a3289e7)) (q (w 0x221a1e7c3cf0fd9 0xf1451245118402 0x1fb614c8802878b 0xc1e412801b060d) (w 0x172a2a5c54b08b9 0x87c3b348879342 0x2686239839b072e 0x17b2512c4050eb5))) (q (q (w 0x1ee42d445ed86d2 0x20344954a338bfa 0x13be277851704ae 0x13c2406c323072d) (w 0x216414d44f180d6 0x20761b3881c90b3 0x16a42ba806312bd 0x1e143f34aab8bde)) (q (w 0x10824d0c3231342 0x1732556c4cd0a7e 0x15c17b46958d2a 0x17b62f685fa80af) (w 0x242555caab0b81 0x39c3644aaf80b2 0x2ac61468a908d93 0x113a559c1910b1d))))) (q (q (q (q (w 0x7fc262844f8a86 0x175255ac62f0a87 0x1bc4754ab7851a 0x2ae609688d491d7) (w 0x273a1e2c2710789 0x1ad414d49cf8336 0x136c1494abb8542 0x2af61b4866889b7)) (q (w 0xe7418a83a10a51 0x2af43094529873e 0x2b40cd80fe957b 0x290c5328156957f) (w 0x2b4014802b105e 0xda41b0861294cb 0xa342e44ac186ce 0x184a562c1851587))) (q (q (w 0x5f42c54ac7869e 0x1c9a0bec0bd01c6 0x38c2c581e30cba 0x13544ba465d817a) (w 0xc6c2384975817a 0x2b2e0cd81529593 0x2b360c681850b49 0xe6a567c1850b85)) (q (w 0x6142e54ad1876a 0x27364e68acc95a7 0x66c56ac02b0115 0x19ac40e838a95af) (w 0x2f440ec5690a3a 0xccc4c04ad989aa 0x195a4c0c331052e 0x108453a46578092)))) (q (q (q (w 0x1bb43db853f0bfa 0x4642c54adb8cd6 0x38c12789750b1e 0x170256ec34701d6) (w 0x226a56fc5cd0842 0x163c3328361062a 0x2a4c0e683f295c3 0xc2415a43f38b36)) (q (w 0xcc41c78297058e 0x19941b08363062a 0x4641e8806107e6 0xa341278adf15c2) (w 0x13040038add1042 0x1edc29f85690a3a 0x2ad456d866b0742 0x9b440a833087e7))) (q (q (w 0x464332825906c2 0x93c0e685d10b3e 0x17e43208821051a 0xe8456d8add07e6) (w 0x130c0038ab50cd6 0x3ac32e43f3896a 0xfbe29a83ee8b3f 0xd9c1b1829d0aca)) (q (w 0xfcc1b6859f0c56 0xa242b484c1157a 0x19064c0865887e7 0xfa400388db15ba) (w 0xfce14483f3157a 0x163a32ec24f0b15 0x38c32e87b5049e 0x1bb431a465d817a))))))) (q (q (q (q (q (q (w 0x1f1c1c38422902b 0xa6a211c20d039a 0xb2439c49818ad6 0xdd42f58a8d06c6) (w 0x93c2c7898111fe 0x28f239cc5f50bfa 0x6a410182470846 0x114422b84410f66)) (q (w 0x20545028981045a 0x1bb4335865d0e72 0x142c26083e7156a 0x108e3db853f0ad2) (w 0xe8c40e81190b91 0x170c47f89808cbb 0xf6c40e87930232 0xf44030808a8e73))) (q (q (w 0x2604026802b0336 0x16d42cd8a3d0b9a 0x279432e86350e72 0x167c56083150be2) (w 0xa34121842306da 0xf9c2b484c10a3a 0x2ad414483f3157a 0x207408c8ac287e7)) (q (w 0xe8c2b484c10b3e 0x1bb41b4861306da 0x183a32ec2890be2 0x1754508858711d6) (w 0x17c42b484c1051a 0x161e32e828907e6 0xd8c41f87df0569 0xda41b686130b3e)))) (q (q (q (w 0x15a433484c106ce 0xfcc55a85870866 0x1adc4c043f38512 0x152c2e845878b16) (w 0x18d41d1881d0232 0x161c004454b8f6e 0x222c3c81d0232 0xe84410829b063a)) (q (w 0x27408245878b0e 0x235c15e83311526 0x152c2c38363052e 0x167c5608315051a) (w 0xd9c1b4836d0c26 0x15a426085f10cd2 0x152e14483f3156a 0xda430988ed0011))) (q (q (w 0x152c1f9866906ce 0x1cac0f088b687e7 0xfcc30f454b952e 0x1cac0f08a9687e7) (w 0x9c422e85f88b0f 0x226c32645d18946 0xe7418a83a10ba2 0x15342628557073e)) (q (w 0x117431845d18aca 0x191222ec5650a9a 0x78a212caa3084a 0xe84071855904e2) (w 0x117418a839b1582 0x14fc2e882c7084a 0x10961b486130f6e 0x184c364890f073d))))) (q (q (q (q (w 0x127a2e8c36706d2 0x2b5c4bf45f98aae 0xc2414d85f90b46 0x1c8c01d83a10786) (w 0xdb43978431073a 0x2416f84c510a6 0x1b2421285d10632 0x19a41b383690c26)) (q (w 0x2ad41f9828907d2 0x17e6441859a884b 0x193605e80e3158d 0x8a232ec6ef0375) (w 0x91c05487b393ce 0x93c2fc864d0cba 0x19ac1d0839b062a 0x14fc2b4851307e6))) (q (q (w 0x10941f4854b0f6e 0x5f2054c289156a 0xdb41cd8ac1076a 0x1222326c3690c26) (w 0x9b42588105046a 0x115c15e81fb0526 0xa6c071822d06c6 0x91a244c8210bf2)) (q (w 0x8b435f45f99026 0x17e42dc481388ae 0x197440981fb0526 0xc6424483b502fa) (w 0x184c146864d062a 0x2a41b3836906da 0x13ec260854d0a7e 0x13142b485650f6e)))) (q (q (q (w 0xa241f48ab50a96 0x412054c3f3084a 0x2af2212c2b9057a 0xfcc054839b0646) (w 0xf9c1d787e68913 0xd842e880eb02fa 0xdb426086130646 0x19ac2b4836706d2)) (q (w 0xe841f980a90512 0x7ec44b417d8912 0xd84075864c8b73 0xd9c1b486130646) (w 0xe842b4866b0982 0x2a40be82890912 0x167c30940a987e6 0x5f61b4836d1582))) (q (q (w 0xcc414b829909f1 0x1304334817d014e 0x2a455a82890ad2 0x4d409b80088913) (w 0x2a8c3dc85b489f3 0x28cc3718925039a 0x17e6085812d0ba3 0x17e400481290ba1)) (q (w 0x117227cc4f90216 0x42c4ba8ac1062a 0x24099836906da 0xd9c1b486130d92) (w 0x1176054848909f2 0x11741f4871f0151 0x122632e824688bb 0x2ad427cc09f014a)))))) (q (q (q (q (q (w 0x1176054845d0012 0x42c4ba86790c81 0x5041b4861306da 0xa240548669051a) (w 0x29c56086688ba3 0x27e05485d1013e 0x25d215bc425056d 0x18641234425849e)) (q (w 0x115c0fd855f04da 0x208414d822d0cba 0x25d41b083930632 0xda41b68613051a) (w 0x2a4085866906ce 0x27e22e809f156a 0x117605280a708e5 0x2054424828d0845))) (q (q (w 0x2af404f82890c3e 0x215c51e442387ce 0x260439c8a93057a 0xfc31a86790be2) (w 0xa3409d81410072 0xc6c40e83630746 0x19fc0be859f062a 0x2a40858ab5096a)) (q (w 0xa2404f861f157a 0x1174211836d06ce 0xdb61f3809f0152 0x108e1b485f90011) (w 0x91c25e87131309 0xe5c18a834f017a 0x19740048047025a 0x159433586b90742)))) (q (q (q (w 0x108c1f38a0506d2 0x27c1b682890c26 0x1c92211cab50152 0x7ec33581e314de) (w 0x26744dd845901c6 0xe841d886bf094e 0x11c09683971342 0x2654146821d0012)) (q (w 0x117455a84230646 0x2a404f83e706da 0xcec39087cc83c7 0xc8c1cb83c3052e) (w 0x10b42198435157a 0x11c01f8045025a 0x78c55a80a90012 0x2ad427c83f3013e))) (q (q (w 0x6442b6409f8152 0x4ac4e640a98326 0x8b434d41e3959a 0x2b1404f421d9302) (w 0xdb63c283ba813f 0xb9a1f9c09f0c65 0xfaa211c3090ad6 0xb343e5445d8f12)) (q (w 0x1bdc1988772897b 0x1418344f9800a 0x157e16787ca860f 0x137626e846b048d) (w 0x11ca23dc47b1591 0xe5a2b6c21f064e 0xaec15a459f85aa 0x17e63fa80088ba3))))) (q (q (q (q (w 0x27da2cfc59f0f31 0x4c0dc40c38186 0x101c20082c50dde 0x19cc17588008c33) (w 0x19a6175844a8c9b 0x5da364c1ff03ed 0x92c2f2471380ee 0x1c9607288fa8e3f)) (q (w 0x962173c00305cd 0xc3432847399482 0x1ee6202888c861b 0x10141fe81bd09ed) (w 0xf9429d43fd9356 0x10cc3f844f78f9a 0xb8617582e08feb 0x204e00d801706c5))) (q (q (w 0x20563118a110c0d 0x171c2e187930b99 0x17c08c838a903b 0x1654393876e90af) (w 0x18dc03586bc9107 0x235e02f85cd0bc6 0x15ea476c1930aed 0x61448948fb8326)) (q (w 0x243e0c285c691ff 0x2b3a4bac1850b99 0x6442cd498591fe 0x26ae1878a8e9343) (w 0xf8a4e6c05f0cd5 0x17c2ac46cf8d9e 0x22508c27113ef 0xa5c1dd4a3380da)))) (q (q (q (w 0x14f43a64a8d852a 0x2af60c98a369527 0x17c13883a10ab1 0x2b0623c87da8ab3) (w 0x26d227bc72509ed 0x168a4dac1cb03f6 0x1e4c1248315105a 0xe84322828d0bd2)) (q (w 0x2b0e2ac860f0c52 0x10b422a89b50c79 0x1de41dd82f110c2 0xa342f484f7066a) (w 0x156454682511586 0x16e422a44f780be 0x2b0e28c83ce936b 0x27b60fd81cd13d9))) (q (q (w 0x17c0d684e103f1 0xf94178836c958b 0x10dc0d4436d90c2 0x115c22a8411158f) (w 0x1f9256bc75d1593 0x1aa442b42fd85fa 0x17c56c46a98232 0xbc43b84adb8232)) (q (w 0xbac4fc855495bb 0x2b8656e83ba95bf 0x19fc36882fd1515 0x18a412884b50f6e) (w 0xe840c2805f0baa 0x156427b85d50c1e 0x13de13884a485fb 0x1332571c8571039)))))))) (q (q (q (q (q (q (q (w 0xfdc23649db93b6 0x15645134ae5892a 0x92c2ee42fd85fa 0x1a8c487828d144f) (w 0xd9c1d089ef03f6 0x2872573c05f0c4e 0x20ac2e64ae98f26 0x2bae0fd89ee9057)) (q (w 0x19aa576c1ff0c49 0x6042e74aef9522 0x17c335830f0b3a 0x2bce164841e95e3) (w 0xa3457ac24b0bd1 0x1e9c3f24af78c9e 0x17523d3c05f030a 0x191416487a715ee))) (q (q (w 0x192a3d3c6290c1e 0x1e9c1b6830f0ee2 0x2a3430783670742 0xbf419d83bb05e2) (w 0x1f242d147a78ab2 0x1e9c1b383a106ee 0xbf602f855905fa 0x1e9e306824f0b21)) (q (w 0x17c3c9892b0b69 0xd84075853a95ef 0x1b4457b40eb8e4a 0x186257bc05f0f6e) (w 0x101c1538401048a 0xd8405e8540848b 0x2bdc1e783150b9a 0x13043db86d1135e)))) (q (q (q (w 0x1a222a0c05f0ad2 0x14744f246198552 0x20b412c831509ea 0x181c3d3826f039a) (w 0x9663008a410b56 0x16ba27ac05f0989 0x20b418a8af714de 0xe842aa81fb127a)) (q (w 0x20b449e468980be 0xa3434483bd066a 0x914417425984b2 0x190c3d6859a848b) (w 0x17c2b487930a56 0xbf412282588b37 0x1840fd8a868d13 0x374116817708ae))) (q (q (w 0x16423d6c251032a 0x29be54a87c98f92 0x13941c5810b0f5a 0x20bc3db84b50da2) (w 0x1eb602f83a10c02 0x26822cdc3a10b35 0xe84441859b0f26 0x5dc51985808b37)) (q (w 0x20bc08583110552 0x1edc3c986d10716 0x189a154c05f0742 0xa341548a27944e) (w 0x166c0ca80dd06c6 0xf9c07583150f5a 0x94417e82590d12 0x14ac32d42598e4a))))) (q (q (q (q (w 0x2bda344c05f0ad2 0x180c344882d062a 0x2982344c6030e32 0x1edc36883cf0222) (w 0x20b44d047ad80be 0x1eb657b87ad062a 0x1eb4543c18d0b5d 0x16aa344c6030d12)) (q (w 0x1a223d6c60113ca 0x29ba344c2590742 0xe8441782a71082 0x2ba24f2c05f0772) (w 0xedc42c83150742 0x220a4f2c9e50772 0x279441782a71082 0x1a241dc82590742))) (q (q (w 0x150c30449e585fa 0xaa41b1454380be 0x150c2cd819501ba 0x1a2412c872505fa) (w 0x27941f380eb062a 0x3ae12c871d04a2 0x26bc2e18acf15b1 0x2b342a0425980be)) (q (w 0xaa61d0825984b2 0x1b6c1de8a3f08f5 0x63413789a713da 0x18042d786230b8e) (w 0x3ac17e805f0552 0xaa412c871c8553 0x11ca12cc0eb0742 0xaa61b0853b0142)))) (q (q (q (w 0xaa405e817d0cbd 0xf9c571831506c2 0x1b44260866b048a 0x9441d087b70ad2) (w 0x17c17e825901d6 0xd8407182a882fb 0xf9c5718541862a 0x9441d08a91048a)) (q (w 0x1e8c075825905fa 0x17720bec05f02fa 0xac125810701c6 0x1c9c188857b0336) (w 0x20bc31383a10cd6 0x1804487859b80be 0x96407582fd02fa 0x38c1f382a882fb))) (q (q (w 0x2b8c18a836110b2 0x15a4368852b0cb6 0x197e02f82510f6e 0x1a2602f88571055) (w 0xedc1dc83a10cbd 0x1e8c344465f85fa 0xee41d08859062a 0x2a42344c05f076e)) (q (w 0x1edc3688ae30a82 0x1a241f3805f04a2 0xbf41d0865f159e 0x1c740be825901d6) (w 0x36408040eb82fa 0x22743d3417d815a 0x256212cc05f1482 0x2f43da85d3084a)))))) (q (q (q (q (q (w 0x1b441c5831506c2 0x17c4d783470f6e 0xbc442483bc884b 0x16da2a0c86107ca) (w 0x964495830f1302 0xc5419a87b70da2 0x96602f83a10f9a 0x1c6232fc29511c1)) (q (w 0x93c2ca80dd043a 0xcd412c86010c4e 0x3ac2a0865f0f9a 0x260438c421d85fa) (w 0xcd410e84250c02 0xe842a0865f0f9a 0x21aa10ec0eb05fa 0x10cc432890313fe))) (q (q (w 0xac083425980be 0x196c37f819501ba 0xe842b4852b04b2 0x3ac417805f0772) (w 0x17fa0cac2fd043a 0x180212cc25915b6 0xe8441782590b36 0x8740ca82fd0772)) (q (w 0x3b443e419581d6 0x2b7419a83bc843b 0x10cc430865f0f9a 0x24ac53087ac84b3) (w 0x2a1c02f85690a3a 0x150432f87cd062a 0x3ac0ca83a104b2 0x424054425985fa)))) (q (q (q (w 0xa0c0d481c30406 0x240c435828102a2 0x5e4219829b10ca 0x19220a8c3b70772) (w 0x150c18782838e3e 0x9640a8828d084b 0x261407582fd032a 0x3ac0ca825902a2)) (q (w 0x3ae17e86c505fa 0x10cc43588650535 0x124453981a882a3 0x10241fb846d08fa) (w 0xd9c4f7898108a2 0xc4418a83650676 0x19ac2a88a6d15ee 0xef41788367098a))) (q (q (w 0x197c1c080dd0742 0x17c07582fd0676 0x3ac1b3866b159a 0x2b720cac05f0742) (w 0x2b9a12cc65f0a82 0x9640ca85af04de 0xbf4075833b077a 0x261c3b78590832b)) (q (w 0x19ac33289a1039a 0x1edc29f83a106ce 0x3ac17e83b900be 0x19944414381832a) (w 0x6541dc877f0702 0x65607582fd0742 0x29b4187818d0b6d 0x20a21c0c05f0cd6))))) (q (q (q (q (w 0x13162da863f03fe 0x6541b383a10701 0xc3c3e4438181d6 0xd9c3358665151e) (w 0x65407583a100be 0x65617e83810772 0x8ac14281e513dd 0x9443fb83e70d9a)) (q (w 0xbc417e84750606 0x3ac0ca833b077a 0x130c5498738850b 0xe060e6852f0a4a) (w 0x17c1f189ab14d9 0x150c1c084c48a87 0x9b41bb8367050a 0x65423a833b0606))) (q (q (w 0xa161d082fd01d6 0x1a8a1c0c11109dd 0xd9c2d7818715d6 0xcec181826d0742) (w 0xddc2ca82fd08ea 0x2bb402f80eb032a 0xd9c1d084c58d46 0x11d419d830304da)) (q (w 0x16542d7818705fa 0x3ac0ca828506ee 0xdcc17e882f00be 0x1a8a142c0eb032a) (w 0x1b4022817702f2 0x1aa42e4820503b2 0x8ac23883151016 0x1bd40fd81a90396)))) (q (q (q (w 0x1a6c4818411085a 0x9b423a836704a2 0x17c1c044ef80be 0x7fc0c886a28703) (w 0x14941c085890b6e 0x11d41b384ef0a86 0xe0602f826d06ee 0x61c13683670989)) (q (w 0xe041bb85950b5e 0xc0c1de82f105d6 0xbf414284750676 0x17c07581950742) (w 0x3ac0ca8373105e 0x176c3db40eb85fa 0x65650d860e830f 0x16a42e083a71555))) (q (q (w 0x2702142c5ef0bfa 0x6b42b942fd89fa 0x17c27043818afe 0x5945618580874f) (w 0x17c2262c05f0622 0xc541af44e181d6 0x17c16487930602 0x142405e862d06bf)) (q (w 0x19ac2b383d706ce 0x1724277c05f00d6 0xe84270828b14be 0x150e3ce84e10512) (w 0x1e742f78289144d 0x175a2a1c0eb0a86 0x6142e0828d0496 0xa2c56745958bf6))))))) (q (q (q (q (q (q (w 0x176e0c289588b37 0x1a2607585950516 0x150c2ca82890a86 0x17d22a1c79d01d6) (w 0x1aa62f585958f26 0xc5440e84ef14bd 0xa2414583e70fce 0x1bd60c2881c89df)) (q (w 0xc5435484ef0516 0x1e1407583a10fce 0x1382277c54307ce 0x1e4c31646a98516) (w 0x19ac1b387cd062a 0x176238cc60300be 0xe8438c461b8c36 0x1bd238cc543151a))) (q (q (w 0x2a441bb87cd062a 0x13bc54683a10e32 0x472277c6a90a86 0xf5c0b280c50196) (w 0x171c487806b00ce 0x6b42b484c10516 0x82c02f85ef0286 0x13bc30085ef0c42)) (q (w 0x19e1df80eb0a86 0x18fa105c3d70b91 0x1ac284830f06be 0x82c2e48567017a) (w 0xe841458a5f0bb6 0x17c075806714c6 0xa2c2ed866a8417 0x298c1d0820b06ce)))) (q (q (q (w 0xa2402f80eb00ce 0x82e075806714c6 0x28721afc2c91439 0x13143ba44ef8a36) (w 0x11cc2828696898b 0xd741fb849a8a37 0xd7c18045438416 0x1ac489435f80be)) (q (w 0xf8c292850706be 0xd0c1b28179053a 0x17c1b3861b01de 0xd7c27181f481df) (w 0x1e2c14e876500ca 0x68c0dc802f0802 0x124c0e581dd03be 0x88403f847104d6))) (q (q (w 0xa2c35880ef000e 0x22e41d082890c36 0x3be44482f306ee 0x22c4bc80650989) (w 0x7761d0810b028e 0x14f45148af30b99 0xf8c29785250cfe 0x186c0ee834302f2)) (q (w 0xd9405e80e90022 0x141588289104a 0xddc44482f301de 0x2a3445c854306ce) (w 0x19c1df820b14c6 0x4602f83a101d6 0x145c2928a9107c5 0x17c08581230716))))) (q (q (q (q (w 0x9ac0e584ee81df 0xd9c1bb861b01de 0x11ac23282890932 0x82c5318011062a) (w 0xe840758067077e 0x3be1e78a1c8023 0x1574281859b1381 0x192a0eec6091396)) (q (w 0x14bc28185271382 0x9b41458a9107c6 0x1f4402f837706ce 0x4413d82770352) (w 0x3ac03383bf14c6 0x127a008c20b0742 0x182430585450d86 0xbf617e84a4879f))) (q (q (w 0xf3e1d083cf0c1d 0x159a252c8cb0a35 0x12c030835f0a12 0x1ac425281a903a2) (w 0xbcc34c87d1053a 0x17c53183cf12ba 0xac41ec8402879f 0x298c14483cf0006)) (q (w 0x167405f8a28879f 0x2fe02f85e50b9e 0xf8c297867f061e 0x184367835e8807) (w 0x1a5c1a1804b02f2 0x11cc110826704ca 0x186c34c829d06aa 0xddc1b3895d0512)))) (q (q (q (w 0x1a9c07744a580be 0x42c0918a9107c6 0x3be02f83670c36 0xd0c0bc828b0805) (w 0x14144861b01de 0x257417983a1094a 0x3be02f837706ce 0x140c33f89c1017d)) (q (w 0xa2c54883e30a5e 0x17c0ee837706ce 0xf3c077826d0512 0x443c283bb14c6) (w 0xefc07583a10416 0x19c38e806705c2 0x235c0ff863e8023 0x7fc35e85dc817f))) (q (q (w 0xa2c2e3828900d6 0x17bc02f86210c4a 0x19c075820b0c02 0xddc57840ef8022) (w 0xc543e6812386ce 0x180c14580bf0f26 0x3ac0778a630742 0xa240338011151a)) (q (w 0x2fe075806714c6 0xa2c35e806b0b8d 0x7fc02f82890bba 0x188407585ef0c02) (w 0x19c00880bf0c4a 0x19e12585fa8023 0x2fe07585d701d6 0x3be19a833b0f99)))))) (q (q (q (q (q (w 0x441b68a8d15c2 0x7762708289084a 0x155421681fb03e5 0x6b426482eb05e2) (w 0x12d427285f30bd6 0x3bc1dd80eb0bae 0x17c546801106da 0xd9c1bb8aee83e7)) (q (w 0x6a423c805f0932 0x114421e828b0822 0xeec17582f10742 0x26940ff86fc8417) (w 0x1792170c05f0c12 0x12621a1c639035a 0xb8409187cd08ca 0xa2c214842d0396))) (q (q (w 0xbc40ee820b0742 0x3bc1dd81f305d6 0x48e0088a8d06da 0x22a4001880b0911) (w 0x6a40ec82150fc6 0x114421689f90822 0xeec17882eb0aaa 0xdb454681dd01de)) (q (w 0x3ac53180110246 0x163a008c1230512 0x175c36283770492 0x2fe00880eb017e) (w 0x174a075c05f0ac9 0x17c2dd8643030e 0x2fc14583a10496 0x2fa091c72d0c06)))) (q (q (q (w 0x1ac28f41878516 0x17742d3828b0b7e 0x2fc09185d90bc6 0x7762a080108247) (w 0x297c187824b0c91 0xef412c842483e7 0x48c0ee801101de 0x92c31941238cbe)) (q (w 0x9141ba893c8417 0x82c2ec8933105e 0x1162122c0110246 0x11b44b984a70eba) (w 0xc4418a83670b0a 0x189c32187930cd6 0x21a41d08a5f0496 0x2fc008824507ce))) (q (q (w 0x7ce2ef81f300be 0xee40f981510849 0x48c05f827f076e 0x6142e941238022) (w 0x7ce0c285be82a3 0x1e42091c6890245 0xcec4b6424580be 0xb8620689ac84b3)) (q (w 0xdb613e82790351 0xb841f3825d0d99 0x2fc12c830306da 0x966008812308ea) (w 0xd9c3b2818b0d45 0x23044d6800f00be 0xddc0c3819d146a 0x9f417981a90932))))) (q (q (q (q (w 0xef413684ab04f2 0xe8432f80ef0606 0x9640ee8475017e 0xafa007c0110246) (w 0x2fc091800f04fe 0xa24270400f8022 0x17c0b1400f801e 0x2fe02f81668023)) (q (w 0xf8a091c05f0699 0x17c0b2416380be 0x59e02f816882cb 0xe2a0b4c05f0719) (w 0x17c1c4418780be 0x77602f83508317 0xd3a12cc05f06a5 0x17c1c7425d80be))) (q (q (w 0xafe02f830084f3 0x1ba2170c05f0de1 0x17c351430180be 0xd3602f87b68607) (w 0x159a1a7c05f0ad1 0x17c3e3435180be 0xe2602f84d486a7 0x14da1c5c05f0d19)) (q (w 0x17c44d438d80be 0xefe02f891e871f 0x26a21e7c05f0ab5 0x17c3e243e380be) (w 0x122602f86148807 0x1bf2252c05f141d 0x17c51644a780be 0x12d602f86bc8957)))) (q (q (q (w 0x1a82262c05f1249 0x17c32d44c980be 0x138602f887089ab 0x28221c2c05f0709) (w 0x17c52e44e380be 0x141e02f8a3c89df 0x27a28bc05f154d 0x17c55a409f80be)) (q (w 0x147e02f87b48a37 0x14a2293c05f1451 0x17c4a7452980be 0x17e02f83f28a6f) (w 0x16fa1f9c51303b9 0x192061c5930186 0x1fa229ec0610616 0x1aec12c4437886e))) (q (q (w 0x17d44f185a88a83 0x2fa2a1c5ef0bd6 0x5c183454580c6 0x156e0268154860f) (w 0x6242aec65502c9 0x3b44964189821a 0x15e22180568acb 0x1264123828912dd)) (q (w 0x159e08681648887 0x7222b4c3250a8d 0x1e820e4c1b30812 0x4022c9c7f703d2) (w 0x1c4519459b8de6 0x5360a6808a8c17 0x24230ac4c1069d 0x186e02d815501fa)))))))))) (q (q (q (q (w 0x1956026812102a9 0xd4a32dc1a50835 0xae43c4466b839a 0x7ae0f580908573) (w 0x9e2344c6d104f1 0x7940f5468d862e 0x146628c827883d7 0x1f82350c2eb05c5)) (q (w 0x1a8e254829b0fee 0x1f3a353c6bb04b9 0x200c44483c705ce 0x1f603e817685cf) (w 0x1f6c354c9730929 0x1aee00382e28d63 0x12a2195c86f0655 0x10143eb46bd8882))) (q (q (w 0x1ba622088a08d9f 0x146608c851907a1 0x1f44378c5930351 0x6a2241c7db0906) (w 0x1bd624d84110882 0x126c37ec4110351 0xb44466829a8e33 0x141a38fc0770612)) (q (w 0x130425f8aab0d26 0x1841a7835104d6 0x141e16886b50096 0xbdc41789790cf2) (w 0x1264240829b05a2 0x79c10081fb044e 0x77c3a383e90e56 0x1c6453c871f08aa)))) (q (q (q (w 0x1c9624d840f0dea 0x19e414482290a0d 0xb4417b882f12f2 0x141e3a384810536) (w 0x1262393c06302c9 0x8040fd87250a0e 0x1d1c1f4872b03ce 0x2438f845503be)) (q (w 0x103c37a871914f2 0xbac03d41e78936 0x120414d828d00f7 0x1c20784af0966) (w 0x17cc25a85d68a0f 0x148c14d471f938e 0x18425784b30902 0x103c1a884bf0e3e))) (w 0x8040f3850703f6 0x1d1c1f4872b0936 0x115438c81df14f2 0x4bf8dea))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17530531315172179787726854),(7,1094496220117393614),(8,1288047087694594070),(15,119310837670039),(17,8523328107792261324935),(22,1049431081818857606),(39,8892109854235140694155),(43,8892321548159524642955),(47,136354878382214),(50,113260302041103),(51,136351924568119),(61,66800789409079572351238278),(62,510079659085119510680716787846),(67,71334740848004539675189385),(68,53199119357155448965939336),(75,4206118885623523786758),(76,8117414157133615882380),(77,134702188167317),(79,1117019163707097209),(81,116009685147786),(84,10201727009),(87,64383048328715367900954771),(95,1288047087694561294),(97,963870386419859479),(105,118477903405421912725274630),(117,420),(119,8486497687635838484680),(141,10470162465),(142,27202970889757340920266758),(145,1540279456911474758),(157,981886983952629915),(158,9335146996416430424203),(166,66799055198962212339302536),(168,136350046027809),(177,193520221224992),(178,1288047087694594062),(179,1288046537603203086),(180,1558296054712582170),(181,1121528813870399654),(182,7969961830324536705174),(183,87421443301514),(185,8523413693780991590534),(190,65289927079803932852248712),(195,1558296054712647706),(196,17833426870879088896253966),(197,1558296054712647754),(199,1094503917571096749),(202,1135020366264647741),(204,134706416558269),(228,72846303851798961763590289),(238,1540279456911376406),(241,842260002139848737),(243,5132066196709703843582199555309702),(245,851275448067432584),(249,100066161770529),(259,626469296297154363205044256908),(260,16107577488),(261,2031671),(265,270239069534035982),(270,972895730502393991),(278,128107534688406),(289,1094498968695120058),(290,50583642456090),(294,2213875027614258954266),(297,11142108172536653242382),(298,1049465171377447046),(300,1540278906820018198),(302,1540279456911474710),(304,9335174031210683621558),(316,1558295504352788506),(321,136355549462640),(322,5111707018198229858482824394784800),(340,73450582442805770187129014),(345,65894353330339971014918343),(347,69521130730605173787492486),(348,1058466323519627465),(351,1504245711217672206),(368,17594266599438),(371,75264266383184937822576844),(382,563012082002788384),(384,1771058585456223633422),(385,414379548256632864),(387,1089990971020664967),(390,73450766923757856256327884),(405,599232500292505204447992463560),(406,8966135553199758000274),(407,1089992620221554834),(415,66498926925102680015872140),(417,1080990366620844071),(418,1135039057962598461),(422,416),(423,428),(424,424),(425,32438948806682),(428,8043618171433854951451),(431,100954161428869262558674958),(438,139100906021032),(446,136354006221005),(448,1035927979517337616),(450,409875396994261017),(452,17594266632214),(453,68725382709277),(454,6912786470),(455,942162),(456,196825936879654),(467,303),(479,32438814507037),(480,1094495120471548054),(482,8389353531),(483,1035947225669755014),(484,127008760782983),(485,3506207),(486,12618090910408166268998),(487,1024092),(488,10551947470165694996494),(489,56630687948855),(490,10551929453568162258958),(491,43432857034774),(492,972895730300936330),(497,86446239585456102966550542),(503,28253675590),(505,1932092624492609558),(510,1121528813870399670),(513,32989308665882),(521,1085494518957547689),(522,76473745663672971284521112),(524,7969961829223145488518),(528,24294285371),(529,42041866001037499677332957945819938954),(530,136355549659318),(533,1062978719843827884),(535,9187577560622870315190),(539,132506923385005),(541,1139539913509134509),(542,1058458625931436205),(545,9187451442237627744406),(547,9335151511563212128460),(549,9298240006267967611082),(551,27649777712),(553,1121528813870096557),(558,1089995919091949766),(560,229255892582450),(573,1139544310817661106),(577,1139547611097522392),(578,1139545409590984885),(579,9335169527061367193780),(580,58827899101234),(581,1135044011537268916),(582,9298276039463032750258),(594,7181254698),(595,3221569574),(596,136905372827849),(597,3394610784961363705887),(602,56628540211214),(603,216055242899462),(604,222652312666118),(605,224851335921670),(606,120410416455815),(607,5132066196709703843582199958241414),(608,3514655),(609,3547451),(610,32989308600346),(611,132506654679185),(612,32987429388305),(613,3383583),(616,2744607),(617,136905573982361),(618,106394622792125097779626016),(621,270242368740180000),(622,601708682491827883464031781014),(623,129207784546474),(624,562999985160060959),(625,7583793184),(626,3547439),(630,3547447),(631,517946946456313882),(632,32341680530503392989274138),(633,34760011924706101771370518),(634,413),(635,208915598639163),(636,8929206034605582499975),(638,3121473),(639,270242368471695374),(640,15790683175510759129103),(641,3547457),(642,118761685926023),(644,3481935),(645,3514703),(646,2892119),(647,3121495),(648,1121528812594897041),(649,3514711),(651,708167596529302829294913052694),(652,27506087995559712257204238),(653,240),(654,3514715),(655,409860003831472150),(659,1288072926284996630),(660,66196141802109452939427862),(661,3514721),(662,986403780672577675),(664,12617969311018801094687),(665,113260301787166),(666,3449191),(667,3394610785512663367712),(669,8966135548799832473746),(670,108862255529999),(671,3416427),(672,1292580927314640918),(673,38884340952089902338576044580126580750),(674,1288047087694561297),(675,1040449725517127830),(676,7600896314770914394139),(677,76473708765689471985008826),(678,3449203),(679,9003105606939157643476),(681,118211594215559),(682,132505983885488),(684,14832083003),(685,66496823744058005491163275),(686,1445673074652561422),(687,129206509478023),(688,118211392684167),(689,5903647236803349586055),(690,972895730905047175),(691,10551803340134145040398),(692,8523382168583599734931),(693,9335169526511208865992),(694,1094498968694874259),(695,1135020366264770638),(700,8855274911783164182555),(707,9335137998015013822650),(713,136905372786861),(714,70729023050632425674235962),(717,596747853951963501626255376520),(719,8634067138824709456011),(720,136349643120727),(726,1085496717980688557),(732,1441249195926708256),(744,1049465170840576134),(749,136351656951841),(758,1117010367815032890),(764,8523368657784717525126),(767,131955221053470),(773,87420973490319),(776,8043744286519219970071),(778,287),(779,1080981568514555993),(780,968386083560824967),(781,4462667440744359578133654846775441),(782,1094503917571063974),(800,599232500292500697545736077446),(806,8634116679520659103951),(808,1094495120471548102),(809,136355549659256),(810,66496823753066854013345931),(811,13892935819),(812,8486470663288824971398),(813,1117024664621220021),(814,132506587553926),(815,121510666248348),(816,118761685901447),(817,1094503917638443206),(818,119311441690777),(819,1085494518957400233),(820,9298240006267967611085),(821,58827831918618),(822,118211392708743),(823,131951999713310),(824,1094498968963571890),(825,127008023109834),(826,74962367014719950362837190),(827,8707854111270720045196),(828,13892804747),(829,986406529988247702),(830,129206509478030),(831,3547423),(832,1139531116342476954),(833,113812742398087),(834,2482463),(835,113812742332561),(836,1878051077896093722),(837,1094503917638443174),(838,12765664862997775466522),(839,1288079525166702606),(840,118208171532426),(841,1360145915297792014),(842,91282533294887394091450382),(843,1094477525801844870),(844,1040455772025569414),(845,139104396075240),(846,136904768675993),(847,1139547611231568050),(848,995415378242396298),(849,75264524664632913168072911),(850,120407060603014),(851,1292581477406097430),(852,75264635318065312367788238),(853,3416379),(854,1292566082363932698),(855,707150362641645626),(856,75264635367604908268863694),(857,87421711769734),(858,1139531116141191322),(859,118211795427475),(860,3449175),(861,981897982156300435),(862,1139547611097276589),(863,139103053766856),(864,1117010367546597430),(865,3416445),(866,139104933011672),(867,995415378779332754),(868,166033839407118),(869,139104396050637),(870,1139547611231699122),(871,75264524642109967228846280),(872,3416411),(873,9298280537558256320614),(874,127008023109774),(875,118211393167502),(876,1139547611231748312),(877,139104395829424),(878,932353985121222790),(879,990912328639307915),(880,8486484121853924925523),(881,138548934582331),(882,7969714102104837243027),(883,66196252509633430609363084),(884,1139543211641249949),(885,9334975834338937225364),(886,68725584363552),(887,16174620839),(888,1121528813870022824),(889,132505715417264),(890,9335174030111306088628),(891,968391031765778567),(892,127007485706375),(893,777502516148493539412584661112),(894,1121528814004240556),(895,16107815056),(896,113809588076679),(897,6862832853051513225232),(898,16175169585),(899,1360145915297710094),(900,270242368740130830),(901,9187568547373012902034),(902,120410415939723),(903,1135028616293875868),(904,16644243511),(905,7637672709877644050571),(906,138553096110173),(907,102264245985338),(908,1121528812863389868),(909,196819494158391),(910,131956026753114),(911,91282533493061179851276302),(912,129207314800782),(913,129207784038539),(915,1288047087694594065),(916,981886983817895994),(917,1139543212648317098),(919,1058470170803519626),(920,139104597278781),(921,1139544862318485724),(922,73450730012249808406995078),(923,130304208887976),(925,1139531116342493384),(926,118211393175753),(927,126457193234599),(928,113259899133976),(929,977399330801049742),(930,113812742332567),(931,1139547611231781052),(932,139104060407989),(933,11585073225236054728730),(934,1630361895087759419),(935,481925846085885978),(936,7600878270131204579382),(937,990912328102027403),(938,932325396946477194),(939,132506990731465),(940,1085466478122467473),(941,16175136817),(942,132503232192657),(943,65289410570967669760229521),(944,1139543212648267957),(945,1139547609218121885),(946,16107307057),(947,7490215850328657715346),(948,1094495120404332698),(949,121510599164104),(950,118211594494102),(951,6174736409),(952,1117025214578606280),(953,968389382498336903),(955,120410617782426),(956,121510196502728),(957,86871619592222),(958,58827899101210),(959,1139543212648243404),(960,876603),(961,1040455771018895529),(963,1094498968963555482),(964,129207314800838),(966,10551929440923711389721),(967,104576031414278396255133725),(969,481935743771099215),(970,68725584314442),(971,1099011915513651410),(972,8634067138824709456076),(973,1135043460169924701),(974,9298280541963685781725),(975,109412682498185),(976,136905372786864),(978,932353985725317264),(980,1139539913509396685),(981,1139539913509298381),(983,5903665248452677296264),(984,5903674262249203130504),(985,9335142493365619548306),(988,75264524642109967430238414),(989,1414199006430904346),(990,27649876028),(991,972895731106373811),(992,75264524642054433703157792),(993,120410415964299),(997,13893189767),(998,8486475169637500305608),(1000,136904701575337),(1001,1121523315976364201),(1002,1121529913046130869),(1003,8560329705974331457736),(1004,1040455772629557383),(1006,1139547611231781084),(1007,129758144356491),(1009,1121529911972389045),(1010,12765561280205473407007),(1013,136905573965977),(1014,1053962173868007622),(1015,1139544312226996437),(1016,8707921672962785788108),(1017,103916332474506),(1018,76473450479738995181469900),(1019,136905372827879),(1020,113812943659143),(1021,1035948325181448397),(1022,133605831123122),(1023,23879015370781403396653070),(1024,8634116677871190270156),(1025,1053962173465329862),(1026,1135039612953886924),(1027,13892698187),(1028,9187573055923462799573),(1030,1094495670428688586),(1031,9335137995815588044944),(1032,1040449725516931207),(1033,118761685377159),(1034,708172432675393188987698151455),(1035,1139544860908806301),(1036,76473745650166570851860680),(1037,9335174027361318961352),(1039,990912328639144093),(1040,9335169527061703000269),(1041,544757697290793403921059741836),(1042,118211594018951),(1043,1062978719844114637),(1046,972895731106177177),(1047,139103053611165),(1048,1139543212715376813),(1049,8929206035155875692742),(1050,8929264583050610270409),(1051,1085494518957547718),(1052,1085494518957662409),(1053,1121523315976626377),(1054,8966203116541158547657),(1055,132506990485703),(1056,968386083359547545),(1057,1040450275608436886),(1058,76171477315286115515269330),(1059,1094504467595583690),(1060,1139544311555875029),(1061,1044962120432017577),(1062,972895730301067417),(1063,1044962121573015718),(1064,1139544311555596466),(1065,1085496717980950733),(1066,7564079388915934544008),(1069,8892371093253520957623),(1070,127008761258150),(1071,1135043461982617789),(1073,1040450275608019079),(1074,9335137998014275797193),(1075,9335137988668561154249),(1076,1139544311555645621),(1078,8929215044004330766538),(1081,1135039612953878729),(1082,118761684885527),(1083,120960977158219),(1084,121510733349021),(1085,1040450275608092807),(1087,1044962122311057576),(1088,1139544862318362829),(1090,1085496717980852429),(1091,8486430102296889712670),(1092,136903762043084),(1093,1121523315976560841),(1094,8560329705974532849870),(1095,136903761952921),(1096,136905372786904),(1097,136905372664009),(1098,1094495670428213395),(1099,1441220604195110944),(1100,139104932921525),(1103,1094503917571219657),(1105,136905372663977),(1106,7969754636150751019153),(1107,97318256050320),(1108,136905506881717),(1109,1094498968963309715),(1110,9335174031210750632136),(1111,1085497268139040913),(1112,74962256293718161576345773),(1113,130306826453197),(1114,9335174031209609765079),(1115,9335169527061702738093),(1117,76473745663681218024734920),(1118,76473745663681217957617864),(1119,129206509478086),(1121,136904768463029),(1122,1058466323519676623),(1123,8929215044004330725581),(1124,9335110971468507898056),(1127,932356186828841099),(1128,132506990256273),(1129,120410416398475),(1130,986399382491603098),(1132,1058470171944542394),(1133,129207784562827),(1134,127007486197961),(1135,1058472920723677391),(1137,9187568539678377894089),(1138,24026603623),(1139,13893156879),(1140,121510599155912),(1141,129206508986507),(1142,113259361976353),(1143,1121529913046376658),(1144,1121529913046393045),(1145,1094495119531794579),(1146,1135039612953886923),(1147,9187564043225576104141),(1148,9298280541963685626060),(1149,119856431841313),(1150,1121529913046425813),(1151,131951999180833),(1152,851282596369686674),(1153,139104396075184),(1154,1044962120432017543),(1155,1044962121035997319),(1156,1089990971155439762),(1157,1044962120431968425),(1158,1040449725315375251),(1159,119857371365409),(1160,837767398367150230),(1162,100067437764751),(1163,136905574113449),(1164,113812943519879),(1165,12618090910408166268950),(1166,5903674262249538740366),(1168,139104932790453),(1169,1139544860976062652),(1171,1085495068377907400),(1172,1117024664621359281),(1175,131953610326070),(1176,131955221250102),(1178,120406858768467),(1179,100065222451254),(1180,819742552953331766),(1181,9187577560622870315189),(1182,16644489368),(1183,9150404803113427607606),(1184,1094503917571096746),(1185,623994319481344947579693301786),(1186,133605831155925),(1187,1094503917571219669),(1188,981904030141407378),(1189,120960977551507),(1190,1139544860908757149),(1192,8117409665079062012051),(1193,7342524800849396482188),(1194,932325396946477190),(1195,113809252556943),(1196,136351656951838),(1197,73450914551754191149842636),(1198,1121529913046163637),(1199,10551947455322220896270),(1200,1040448076048335047),(1201,76473081472792229632860314),(1202,118209782145162),(1203,100066162319390),(1204,8043694749126906568850),(1205,85222285721734),(1208,9298212923638247186507),(1209,8597218685024632193230),(1210,128653464518689),(1211,12281397278),(1212,10604380193),(1213,927841589400092687),(1214,1058472920723611849),(1215,138552290705532),(1216,9335169526511208923336),(1217,9150666051479267508390),(1220,1135039612953886861),(1221,129207314800775),(1222,139104395591853),(1223,963872585039945786),(1224,128103306305670),(1225,203417369403479),(1226,1099011914909573335),(1227,1094495120471548039),(1228,990912328102273181),(1229,1058466323049701515),(1230,995413729243398294),(1231,132506654736553),(1233,1094495120404078731),(1234,1035941176207327271),(1235,981870484633411611),(1238,139104933011688),(1239,711654509138894875),(1240,7896044219949998620695),(1241,3948013091777675517969),(1242,11807001704435070492704),(1243,1117019163639873575),(1244,1094495120403939478),(1245,1094502817254269129),(1246,1094502817254269082),(1247,12322888959833657655327),(1248,175929444237344),(1249,5111707026057354508643886771110033),(1250,9187564045425740406937),(1252,837769598330101899),(1254,6174736416),(1255,56825306493165181198278795),(1256,127007485730951),(1257,1058466873409659027),(1258,136905574195431),(1259,1085496716705767594),(1260,1085496717511073962),(1261,157788307939388),(1262,432),(1263,4026925088),(1264,11878760480),(1267,139102986346675),(1268,136905372541104),(1269,1139547611231649980),(1272,1139544860841803964),(1273,222653185146895),(1274,1139544311153205436),(1275,8389361724),(1277,1085466478122434705),(1278,8892109854235006476430),(1280,68723436552224),(1281,1139543212647915689),(1282,1139544311555612853),(1283,9335147005214604058805),(1285,1139547611097522349),(1286,136904701452441),(1288,8389361723),(1289,136351656935452),(1290,103916399558813),(1291,66497856824778177679360139),(1292,208915598630972),(1295,1612345297286586423),(1296,136905372278929),(1297,9187573052623585460403),(1298,136905372786737),(1299,136354073067610),(1301,76473745663672971553325268),(1303,139104395567249),(1304,12618469225971206258775),(1305,716152614832693382),(1306,136905372827817),(1307,136351656837136),(1308,136355548954703),(1309,74962293209710562028486695),(1313,76472675437228434505547921),(1314,7637672708777528352904),(1315,6235720156976579199116),(1316,6973648470568407777420),(1317,6309507128873035325576),(1318,981886983952621703),(1319,9297978718315480530976),(1320,66498483964537087903039633),(1321,720655664368648241),(1322,39216688545571643131650155491791970444),(1323,66196547657538609962229900),(1324,6678442016945168629896),(1325,76472675473257231524511897),(1327,136353267761230),(1329,131955221282874),(1330,626446022704158281875865084041),(1331,139100905865373),(1332,7969952794534623781014),(1333,9187437903399454187670),(1336,60754426100887966954143883),(1338,1135035763588415581),(1339,5111711970866114490478215791067284),(1340,139104395698349),(1341,1139547611097522381),(1342,1121528814138876057),(1343,74962256293718160368271494),(1344,98967926169768),(1345,128105185681579),(1346,24025817143),(1348,1080992565912535083),(1349,708177872841491411418101317646),(1352,10604445729),(1354,1117005967486820430),(1355,9335137998015013798060),(1356,66800715464475091397607563),(1357,9298140900131283918875),(1358,132504910127280),(1359,113812742217867),(1360,1040451924875927691),(1361,1135035761441079339),(1362,1058470170803527819),(1364,9150553451042148909206),(1366,19261120571),(1367,6494033124652764766344),(1368,12282167329),(1369,102264782405665),(1371,138550747037726),(1372,986399382491603083),(1373,76472638732920062094139546),(1374,136351656837153),(1375,5792966772361025167496),(1376,9187573055923462799541),(1378,56628540162062),(1379,1085497818096238760),(1380,1121528814138458288),(1381,56825306493165181198278796),(1382,10604478497),(1383,113260301500449),(1384,1139531116342124698),(1385,126454441230369),(1386,7416311777693990502540),(1387,1121528814138458257),(1391,1085496717645291693),(1394,75264635376620353927921863),(1401,199018786021455),(1402,138550679928953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1204145807b0535 0x1c25f84af0966 0x80424d840f03ce 0x1bd438c8a7908aa) (w 0x79e17587ca80f7 0x12bc25984810536 0x29e403d849b081e 0x120c49086f50e32)) (q (w 0x2b7c0f084b280f7 0x17aa0f0c4410e56 0x78430382890f02 0x6a424d840f0536) (w 0xfa424088a31242 0x1ec241849908ea 0x18144d283f0897f 0x12fc24180eb0a6a))) (q (q (w 0x5fc3c6448380f6 0x12fe289825882ff 0x142c0b3834b057d 0xd2e230834c82cf) (w 0xa6a230c0ad02a9 0x1ca42a1450795aa 0x150e27a87bc8a47 0x126237ac88f0d89)) (q (w 0xa5c2408819118a 0x5a21d6c3ad0532 0x14d40754725874a 0x1292396ca850e53) (w 0xb4c4cc47398592 0x1ca639483f08eeb 0xc123c2c2c904f1 0xc8c113478b85d6)))) (q (q (q (w 0x444392478d864a 0xfce1f9834e8e4b 0x1d9e1cb87670735 0xf340ee86110b8d) (w 0x16bc3f285a8879b 0x4642fb45af8b4a 0x1dfc24146118c4a 0x1a8e21a86a28f23)) (q (w 0x1cac54b81df1205 0x1e9e30a83d08f47 0xe723d6c61502c9 0x157414947b5953a) (w 0x1ede01381048abb 0x240a3afc19b0ebd 0xa5430c47bd9406 0x40c160876a8c33))) (q (q (w 0x49c0a9476b81fe 0x51e0a3814c8f8b 0xc020a6c06b057d 0x60c2a247c780c6) (w 0x33c2a083d48307 0xe74387839e87ab 0x7a425482088a83 0xa4c27e8a188413)) (q (w 0x273449a825c89fb 0x3c22a2c0eb0d72 0xf3a078c889111e 0xcdc19843db87b6) (w 0xd161a282928e1f 0x1c3e484870f0931 0x134629384d10299 0x183c30081ff09f9))))) (q (q (q (q (w 0x4ac2ad44fd8c12 0x1f260bc8acd12f2 0x17f42de85670ba9 0x46455681648f9f) (w 0x1f8623c89d48fb7 0x1a0a052c0a50011 0x18a20ddc1bb0e7e 0x95c0b485af04e6)) (q (w 0xf8c26686ab0da2 0x39c1b24273934e 0x1eda2d7c2ab064e 0xec44104683911e) (w 0xa5c24089f08e7f 0x1f961b481628f6f 0x1a0614b83190d01 0x87614d88890439))) (q (q (w 0x6723f3c88900f5 0x676047808d004a 0x1b723f4c0731231 0x2b4456646dd953e) (w 0x207622088309017 0x722410c47508d9 0x65c32a41c98406 0x167e36f859e8cab)) (q (w 0x3ba28bc15f0a2d 0x5ec0c440ef852e 0x62600186dc82f7 0x186a0c0c1810709) (w 0xd1c1e643858336 0x137626e8546879b 0x1a0a04fc48f013d 0x7f42ae448f81be)))) (q (q (q (w 0xddc4cb455d80c6 0x2ee0a280ba8c37 0x5160b983c90da9 0x1a3a341c47715c9) (w 0x1142347c27113b6 0x137c21a84551506 0x4ec01c815c8dbb 0x29dc0ab40398282)) (q (w 0x180408c85ea8277 0x4643c245c38b86 0x189434785f68dbf 0x27240ec464b8c96) (w 0xf8c1ac81648d1f 0xc9c110847286b3 0xb16162867687c7 0x146233bc03f0281))) (q (q (w 0x18a42fe86450592 0x18a228cc60f0baa 0x564566478592e2 0x19c2eb482982f2) (w 0x215e36e87f49057 0x1f7242cc08d0dfd 0x173a430c9eb03da 0x36455f486b8c96)) (q (w 0x5f6332817c90df 0x1822438c3a30c1d 0x2aa304c5cf00d6 0x9d42fe487d81b2) (w 0x2532371c6e30b52 0xe40ab488388fa 0x21c643886008073 0xe7a44dc1fd0af5)))))) (q (q (q (q (q (w 0x10c2197c39d065e 0x2ae2218c4290e6e 0x66c3cf473785b6 0x172a3cfc08f011a) (w 0x10b244ec5e1019e 0xcec49347f38fe6 0x143628681229143 0x24ea45cc4351469)) (q (w 0x25ac1cd48c188f2 0xc8c28282df06c2 0x2ec083480d901a 0x9e24780df004e) (w 0x227205dc8c10861 0x97409185310ea2 0x184a12ec123110e 0x14c61b38369132e))) (q (q (w 0x84a3a8c0ad0f89 0x255c2b88979039a 0xf9c239421380c2 0x1f1610f83270b5e) (w 0x1f142e086e30425 0x2242109c5cd0512 0x110a3e2c4051142 0x38c1b1836107f2)) (q (w 0x43c4d785a887f3 0x1d5a443c9a70bde 0x9bc2d5489d8882 0x59e26081669197) (w 0x1a22466c04305ed 0xb241a6834f02ce 0x614270416780d6 0xc2c02185f88d13)))) (q (q (q (w 0x3a2fcc6610ce6 0x64c2c248d78ed2 0x1cd6002873491c3 0xa6a351c2990d45) (w 0xdc41b0491393d2 0xf6442e491f8636 0xf661f282a7113e 0xc6c3fe89450831)) (q (w 0xede1db89f48833 0xec41758673001d 0x3a492c43f0966 0x216c0dc49279002) (w 0x12c449383230aa6 0x100437781a908fa 0x1dfc1538407113a 0xa6a200c9250536))) (q (q (w 0xafa15cc8c50572 0x13640e742bf8a16 0x136622b8764839f 0x154e21988270fe9) (w 0xa6a016c1c70059 0x5da413c947113e 0x147a44ec07101b6 0xccc08048c58182)) (q (w 0x18f413a85b2924b 0x18c44c98612924f 0x5c380492b8c3e 0x66c04d8498925b) (w 0x223a499c107020a 0x8bc11589e71246 0xbb43e549219242 0x1bd423a81e7095a))))) (q (q (q (q (w 0x12b600289210452 0x21ac2bec3130af9 0xfdc01189d50a7a 0xa3424b854f07ce) (w 0xa2406f8247095a 0x8e16782cd0532 0x18a42ea811906a5 0x17f21a9ca011546)) (q (w 0x14f61a985ef0dda 0x1d9403983850339 0x7ac143419d83f6 0x5e44bc8829004a) (w 0x124c228819d0a7a 0xbb41778a4d0046 0xa343e582cd059e 0x85414484ad041a))) (q (q (w 0x8e1b380df048e 0x14f20cec2cf0e5d 0x20a404d819b0eca 0x71c1438105020e) (w 0x7ae10684170346 0x7ec3ae89790a79 0x7ae10681eb08aa 0x1d744bc83530be1)) (q (w 0x153e106845503f6 0x1d941a983db0bf9 0x41c414809b0336 0x68c0e38287020a) (w 0x29340f5854f082e 0x83416682ed05de 0x1f640ce87cb052a 0x8c24d849908ce)))) (q (q (q (w 0x12b4001828d042a 0x8e14480df048e 0x115441481fb0a79 0x105c3e582ed05de) (w 0x293414a83eb0fb2 0x12641b3855f0512 0x694117822b092e 0x140118229118e)) (q (w 0x91c256820d051a 0x15c2011c28901be 0x2a2c2bd85750d12 0x21ac1a784c10626) (w 0x24cc1cd806102f2 0x103c013830b020e 0x11dc14d82a50586 0x1264221822f0452))) (q (q (w 0x14011888f0936 0x37c12384ad051a 0x53c08340238512 0xa6c1e182c3091e) (w 0x12641a0888f01be 0x8c0f3888f0936 0x37c1448247095a 0x6c40db81ba8047)) (q (w 0x3044bb40238046 0x9e185829d03ba 0x263c189857500e6 0x8c30985f70b1e) (w 0x26e144834f0a26 0x173c308817f0b39 0x4161b5859681bf 0x840a7c7b3048d))))))) (q (q (q (q (q (q (w 0x27341d0830b13d6 0x53a0bfc701000a 0x5fc4f580170032 0x9b408289cd0742) (w 0x8c1448613000a 0x53e271862e820b 0x53c13881050c69 0x1014483409b8136)) (q (w 0xf2c2898026820b 0x26c42e080bf00c2 0xa24309858f131e 0x2a244a140278046) (w 0xe6c085857d0bee 0x12641bc833b1522 0xa6c18f8477075a 0x1cc25e87650512))) (q (q (w 0x1874082840b0df2 0x241c14682af036e 0x53e3ec82af08ba 0xc4b284dd09f1) (w 0x1fb41bf417f836e 0x241c20582af0046 0x6dc30e814f02fe 0x119c123419d855e)) (q (w 0x6dc37c8499002e 0x113a0cec19d0fb2 0x1a9a0d8c1ff09ea 0x167406f83170182) (w 0x185c32386250b9e 0x67414680230362 0x53c0bf82890c26 0x105438540df820a)))) (q (q (q (w 0x1e9400b8205048e 0x103c48c87e90412 0x23e414d8913054a 0x1fec0118289000a) (w 0x37c3e582d907ce 0x125c14086fc802f 0x120453c83330ece 0x143db807b0d7e)) (q (w 0x41600b82970512 0x53e55184a50c89 0x140c22489b5004d 0xd3c4ee81a70982) (w 0xa24002814f0452 0xb1c3fd80231562 0x41406f87cb05b2 0x24b41f3824711fa))) (q (q (w 0x23d420881bb002e 0x37c3e582d9020a 0x23142d14017851a 0xb9a013c6290baa) (w 0x219c1bf82990f22 0x17ba082c2f900f6 0x53e2c785c10302 0x9c0bfc2710a85)) (q (w 0x5c1468105029e 0xa2430980231562 0x9cc109401781be 0x5541068715050a) (w 0x1f5452680b9048e 0x24241f387dd0512 0x22fc17682ef1562 0x640d082c7059a))))) (q (q (q (q (w 0xc543bc806100f2 0x1f2c444837706e6 0x1dcc37b85610cda 0x5c2b280ed055a) (w 0x192a00bc0df000a 0x1de417687dd0afa 0xdcc18580611112 0xa24146866f0646)) (q (w 0x15940768773055a 0x9e00b809b0f96 0x9c27c82cd0535 0xdcc07686f70f96) (w 0x9e00b809b0aca 0x9c33680170135 0x8c1bb8564802f 0x56200bc0171562))) (q (q (w 0x8e02e81ef05e2 0x1dca013c3391249 0x195c025405d81da 0x1bc33c82d100a2) (w 0xa7403083d480a3 0xb0c0e3841a80f3 0x48403681768137 0x1a641ad853a8173)) (q (w 0x193444f88e881bf 0x3c15583050bf2 0x53e1bb882c820b 0x60614d84770931) (w 0x275c167843703b1 0xdbc18d87cc833b 0x65c05c41bb852e 0xd741fb82a883bb)))) (q (q (q (w 0xfdc050836483cf 0xf8a050c46d08e2 0x124c1ae81e707ee 0x85419641e78142) (w 0xe2404a827883d7 0x2561a7851d022a 0xa1a08ac1c51215 0xaac2fc41ef88a6)) (q (w 0xf94429895a8413 0x8a630e86308427 0x8be1ee8349030d 0x602139c3df02d1) (w 0xa8434341819112 0x19c431842858536 0xaa6413880c854b 0xab61a183130701))) (q (q (w 0x18c2161c4730c61 0x3c3ee42e78d3e 0xd2639a86308687 0xd4e2c98ac10351) (w 0x17aa1b5c06b0f59 0xdac307860109c2 0xdfe18b838e86f3 0x1e5a1d6c1190f75)) (q (w 0x23021e5c84508fe 0xc8c31843db87ca 0x85610a86308647 0x18c210cc2190c61) (w 0x11e4318421b8436 0x105e23e8630882b 0x18c220dc46f0c61 0x11c4318444988da)))))) (q (q (q (q (q (w 0xf961f28630889f 0xfaa22ec6970c61 0x119c31843eb88b6 0x11ae235863088cf) (w 0x89a232c4650c61 0x116c198422788b6 0x11b623a86308663 0x18c218dc31b0c61)) (q (w 0xca4318431f863e 0xc9e19386308653 0x892234c4690c61 0x11dc318422588b6) (w 0x886110863088df 0x18c210fc21f0c61 0x116c1f444718ed2 0x11ce3c3863087d3))) (q (q (w 0x18c223ac7dd0c61 0x211431844778fc6 0x11f622d883288f3 0x18c223fc8090c61) (w 0x20f431844819092 0x12b63318630891f 0x18c225ec7fd0c61 0x23c431844dd8fde)) (q (w 0x14f6423863089f3 0x18c22a7c45b1069 0x22d4318455f8ca2 0x15ee22d886c8acb) (w 0x18c22bec8bd0c61 0x23cc318459d9152 0x17e633a86308b47 0x238a308c9450c61)))) (q (q (q (w 0x251c318461788b6 0x189644a86308c3b 0x18c2217c42f0c61 0x116c0cc464792ba) (w 0x192e36686308333 0x18c2246c48d0c61 0x2654318464d932e 0x4f609e86308ca3)) (q (w 0x18c2331c45b116d 0x90c318466f8e8e 0x19c642886308487 0x18c2243c45b090d) (w 0x14ec3184675935a 0x1a1e4d186308a77 0x18c234bc8ad0c61 0x26e4318469f937a))) (q (q (w 0x1b3643486308d4f 0x18c237ac9bb0c61 0x1b1431846f793d6 0x1be650386308d8b) (w 0x18c237eca050c61 0xcb431847018faa 0x9861308630865b 0x18c2385c9410c61)) (q (w 0x1e5c318418f831e 0x15b62b686308e6b 0x18c23a3c8ab0c61 0x116c2a5447b88f6) (w 0x1cfe22d873e8a97 0x1902183c45b060d 0x3c318464188b6 0xc361868630801f))))) (q (q (q (q (w 0xcaa3b3ca230c61 0x28ac318432b88b6 0x1dce41086308ed3 0x18c236cc6d90c61) (w 0x1a2c31847799176 0x1e1e3f086308d17 0x1c3a245c45b0915 0x116c484470f88b6)) (q (w 0x186e30d86308f2f 0x18c22d7c5af0c61 0x23bc31846838d06 0xcbe22d832e8f4b) (w 0x18c23d6c8610c61 0x235c31847b3901a 0x1eee44186308f6f 0x18c23eac8c10c61))) (q (q (w 0xf8c31845318a62 0x2ee05d863087c7 0x18c2082c1050c61 0xedc31844018802) (w 0xf661ec8630876f 0x18c20f5c1eb0c61 0x209c31840a18142 0x116e22d892a8fbb)) (q (w 0x18c206fc0df0c61 0xf0431844198832 0x1f8648f86308783 0x18c20ddc1bb0c61) (w 0x84c31841e783ce 0x6060c086308427 0x18c2154c2a90c61 0xd4c31843438686)))) (q (q (q (w 0xf2e1e5863086a7 0x1b9a1edc3db0c61 0xfe434e46318336 0x1b9e0228a1687f3) (w 0x12cc258843f0909 0x128613884a0890b 0x562258c38d0be5 0x165a04cc0990282)) (q (w 0xe844e641418322 0x22a3f4c3670fc7 0x6143f440fd81fa 0x6442c647e98b7e) (w 0x1d7c05680088b1b 0x1ec40b740b98172 0x2e6417802b0172 0x227406d814b0ebd))) (q (q (w 0x51a05cc82f0172 0x5ba0a3c89d00e2 0x52e0bb808b009a 0x178c37981fb0d25) (w 0x18449c85e50efe 0x13940a386b30296 0xa2c2eb80b913ba 0x7cc417802b0772)) (q (w 0x6342d381930ae6 0x3fa05cc1790b1a 0x52c026814902de 0x2afc00441478116) (w 0x51c036807102de 0x290c52d81a8828f 0x51c01280290d66 0x2e605c817903e6)))))))) (q (q (q (q (q (q (q (w 0x2e40a3c18d0b4d 0x64c2b940b98b1a 0x7ca05cc0b90ae7 0x3fe0bc80ff02de) (w 0x3fc0a4814b03e5 0x51c0bc808b009a 0xfc3f481548293 0x42407f806d009a)) (q (w 0x3fe0a4814702f2 0x3fc056860b03e5 0xa1a07fc1470292 0xb5417b410983ca) (w 0x2b40f6829b0012 0x5540ac85dd016e 0x17a40bc83a10746 0x27da0a4c1470172))) (q (q (w 0x52e05c85e904da 0xa6c00480410045 0x5e40a980b7015a 0x8e0a4814b028e) (w 0x2b2c0aa83a10295 0x5e401181a9016a 0x1acc0f94023828e 0x9401581470046)) (q (w 0x3fc04080850052 0x8cc52481a88047 0x246a0a4c901089e 0x126449f84a30a1e) (w 0x177436381490332 0x195402683a110f2 0x3740b780d50c26 0x5dc05e80f901ee)))) (q (q (q (w 0x9b450a81f30d66 0x51c05c85e902f2 0x3fc01480250056 0x273c0b740b98046) (w 0x5e4359817701ee 0x8c07f8025028e 0x16342b981f30172 0x27341b486328047)) (q (w 0x1bd422840b98236 0x3fe1888a3681f3 0x174c0678a3b0f8d 0x16141df85fb0516) (w 0x80408d824b0b76 0xed4220823903f6 0x1afc220861308aa 0x20c422086bf01f2))) (q (q (w 0x103c22c40f98882 0x19bc1d881e51036 0x3e622080f90f5a 0x51e40e86bd0d7d) (w 0x51c0a4ca790cc5 0x9f424340f981f2 0x18425a4147834e 0x8b441f87448297)) (q (w 0x8043b8897908a2 0x12cc22a800f020a 0xf9a0b7c4410cc6 0x1d5c331832d085a) (w 0x5dc41780410086 0x484029822302b2 0x14e22081a70516 0x14c0ccca2f0235))))) (q (q (q (q (w 0x5e407c816f0012 0x1dac0ab40538472 0x46c056811f0dd6 0x5be0bc8711145e) (w 0x20bc3fc831111d9 0x8e451b811b0dd2 0x224145813e83e7 0x80444e8071004a)) (q (w 0x5bc029800303e6 0x14e0bc871101f2 0x354004804f1579 0x5e4388805301b6) (w 0x23444bc404f8472 0x13e53c804f0882 0x1ba2029c40f115d 0x14e2208053105e))) (q (q (w 0xc5418b882d0c25 0x1ba41dc888f0696 0x6442cb8575041e 0xa2c220866f0326) (w 0x29e402988fb12f2 0x13e02780f90332 0x14e37486bd105d 0x82a044c83f106d)) (q (w 0x26dc394405380a6 0x8ec1f840db8c76 0x3ac2a6853508be 0x1fd417c8790827f) (w 0x12a4450416f83c2 0x20aa0c8c4830926 0x184a0a3c441028e 0xc5437085cb029e)))) (q (q (q (w 0x64431087930f1e 0x12bc1d082490b32 0x18dc2d9827d0966 0x51c0b7813f0be6) (w 0x110411c834d0da2 0x4fe1f480f900a6 0x9bc3a581110c3d 0x3e409f89dd0986)) (q (w 0x522088c0530b62 0x1552088c1111416 0x2e4309413f93c2 0x13c4ef40b9820a) (w 0xef2027c98d03f6 0x197c25783410ad6 0x19bc02984b301f2 0x444220804f04da))) (q (q (w 0x115410083a10172 0x19bc02984b301f2 0x444220804f04da 0x17743d385be809f) (w 0x80455740538bae 0x3e614680228173 0x22c4a982c106b9 0x51e0c685b28223)) (q (w 0x10cc26e80890535 0x22044c3e510a6 0x22fc1f541499296 0x646115822482df) (w 0x224a0ccc025020d 0xd2a0f9c6cf0f72 0x8ee1078225862e 0xb8213ec95512f1)))))) (q (q (q (q (q (w 0x6142e480bd11ce 0x11c0aa42c18b92 0x12fc1a74047807a 0xee60cd855a8763) (w 0x184c18a829d0761 0xb041dec35b017a 0x1c5444381868583 0x110628e827887e3)) (q (w 0x2b321c7c315071d 0x141a023c179008e 0x1bc46782d1007a 0x11660e68ac4807b) (w 0xb040ba83bd0615 0x3a160c35d02eb 0x2a640ac43bd8662 0x104434e405580aa))) (q (q (w 0xa641d983bc8823 0xa64169857a890f 0x19447a83088953 0x25f443c44af80c2) (w 0x130e1aa83c6897f 0x137647b88890411 0x143e1f288850fb9 0x194414d83410551)) (q (w 0xaa61f2848f10a6 0x6a21a0c1b50451 0x10dc247c8a30b3a 0x22442878212886f) (w 0x1cac54089028427 0x156e1f286670df2 0x22222b5c4050ce9 0x15ce23686c51102)))) (q (q (q (w 0xaca2bdc8dd11a9 0x85443f42b386aa 0x88a2c6c3e5034a 0x1a2c2c684310366) (w 0x3c2b941b387ca 0x16ee169829a8b1b 0xa6a305c3250cf5 0x252c09c46518632)) (q (w 0xc6439d4139873a 0xa841a446558536 0x2ba32fc32706ca 0xcd44ce40af863a) (w 0x19444ce46638776 0x19ee35680108ca3 0x19ea356c40d0d15 0x18443b4467b8232))) (q (q (w 0x15a607385688d67 0xf941e087a90fb9 0xa6c3ee88428783 0xe8c57a879a8d7b) (w 0x115229bca270a6e 0x14dc0bc8855114e 0x17e421a853d058e 0x10ba29bc3e509be)) (q (w 0x97c2c3442f8926 0x17e429b84330966 0xc5419183bd085e 0x137c0db8013036a) (w 0x1b54256822906ca 0xf641b3861d0fba 0x1443182b10792 0x22c2009c3e50006))))) (q (q (q (q (w 0x15b4215829503c2 0xb5c1a1800907c6 0x1af421c853d059e 0x4c1f284810782) (w 0xc9c20c847883c3 0x6ca167c3e5000e 0x29fa111c2230cb6 0xbb4111848d034a)) (q (w 0x14ec18d86bd052a 0x88e00982cf07ca 0x1af41a1c31b06c1 0x2a9411143bd8fba) (w 0xf9421a800905da 0x88e00982cf077a 0x6cc3c181c710b1 0xf94391848d0352))) (q (q (w 0x7e434283588367 0x1b9c37184fd00d6 0x6ac42f82351052 0x69410a89830836) (w 0x88c14685c90366 0x236c01d87b7086a 0x1240ea81d70a7a 0x4c1678009008a)) (q (w 0xef426f81cb0532 0x6fc42c404987ca 0x1c8c0d486ad037a 0x10a421a87d507ca) (w 0xec16b81d50daa 0xf941de84df0e46 0x1a3a01dc1e10092 0x1a2c10d81b90346)))) (q (q (q (w 0xf8c2b681e70586 0x12401d8009064e 0xf941de84df0026 0x294152403b83c2) (w 0x137c01d86870d4e 0xee1f28013077a 0x1d82024c1971239 0x105c39a40a58aa6)) (q (w 0x29442b41a38796 0x696116884e814b 0x4c00e82b10451 0x760c285ce8027) (w 0xfca0d9c05b1595 0x1e43c441b985fe 0xe9c34940798e42 0x3644ce41c78c7e))) (q (q (w 0x78618a846283ab 0xd820f3c3a10955 0xc9c43e41f981b2 0x88e14e84d08437) (w 0x221a16bc39106b9 0x5bc33242ed82be 0xbfe01f870c82df 0x1aac09183690df5)) (q (w 0x184c075834d0d72 0x258c3ce82a30e6e 0xe7414682890e16 0xa7432b831508e2) (w 0xb6c1cf831f060a 0x17c430a85668723 0x7f41df43a78b62 0xe9c2b885c10b4a))))))) (q (q (q (q (q (q (w 0x7f450043a7959a 0xef62b885c10baa 0x1612129c2530525 0x7ec0fe8913013e) (w 0x94c0b243bf8006 0x2774260850309ca 0xefc2f88253869e 0xed413e8289077a)) (q (w 0x1841c887fb074e 0x1c00187c30612 0xc7c238828d0512 0xe4616d839d073e) (w 0x25e4548827d14e1 0xc0bc8acd0e6e 0x77c0ed43bd800e 0x13415e804b011a))) (q (q (w 0xb6c03788eb119e 0x18bc1298716811b 0x1843b282890b92 0xe44144808d0e1a) (w 0xe9a046c28d077a 0x1c34037828900c2 0x2a8a046c28d011a 0x1d943848a8905fa)) (q (w 0xe741d0806100de 0xbc43ef830905b6 0x4f439b829b0dc6 0xef41c88289011a) (w 0xb6c1ce839f063e 0x1602046c2ff051a 0xcba09ec5cd0aba 0x1c1a381db8cf2)))) (q (q (q (w 0x1a520efc08d05b6 0x194217ec57103fa 0x1cdc1ce86e3027e 0xbf44bc80bf017a) (w 0xd3c4ee84c109ca 0x1f0c030803f00ee 0xb6c0ef86130e7a 0x1cf439b403f8e1a)) (q (w 0xa2401f413f85b6 0xfa455081da807f 0xb6c003803f11b6 0xa34566403f811a) (w 0x1b8c27185ce83b7 0x16dc0bd858283bf 0x1d940ef84e30bee 0xfc030806f00ee))) (q (q (w 0xfe38686e303b6 0xb6c003813f065d 0xa2401f812d011a 0x1a0455d8304807f) (w 0x23416d8007065e 0x40a01fc679007e 0x18ba046c3330672 0x33c2e941038626)) (q (w 0x96424a86c106d2 0x184c14e82550246 0xc003827c8247 0x1b22096c70d00ee) (w 0x1d9408183450702 0x1844ee84e50a06 0xfc096870d00de 0x1c7c0fd85548207))))) (q (q (q (q (w 0x9aa09fc9dd09ca 0x8140d381e50f1a 0x4fc3b885551146 0x1cdc14d82f10206) (w 0x234c55d82a10986 0xe7433983e911b6 0x1bc030803f0006 0xb6c238870d0082)) (q (w 0x40e16d839f0632 0x41c06185a10a51 0x9541e382bd0db2 0x3cc309812d12c6) (w 0x1c3403b803f0006 0xcd40818007065e 0xb6c1ce86bf073e 0x33c15683008187))) (q (q (w 0x3ce497876500c2 0xed40cf80c30609 0xe74386807700de 0x1b044e640c385b6) (w 0x1fec14e88f907aa 0x1bc03080f3060a 0x40c309812d0e1a 0xe7419a83a1062a)) (q (w 0xfc16d839f0186 0x1b043fb892e8187 0xf5414d82f1139a 0x30c182829d0546) (w 0x4b4386806f00c2 0xc54081803f0c26 0xe7c1ce83350742 0x1c3403b85c905b6)))) (q (q (q (w 0x14e4289812280df 0x6b4182829d07ea 0x1f92061c5bf0b96 0x12542f386c10a1a) (w 0xc1403c829d04aa 0xbc415c80c30c26 0x10b438588db08ca 0xe741d0806f0082)) (q (w 0x1c197839f062a 0x1c3403b812d0206 0xbfc00182db007e 0xfc4e98008807f) (w 0x1de191839a80df 0x110a03cc1850ba9 0xc8c28c40c386aa 0x2a6c3ff40f3862a))) (q (q (w 0xac448241038f0a 0x4b631e86d30247 0x3cc08188b308a1 0xa342ea807900d6) (w 0x6ec10e860f0512 0x5c226812d07da 0x124c224413f853a 0x1e403580f306c2)) (q (w 0x5c307828d0baa 0xf9c144813f01da 0x3ce226812d07da 0x147431486df156d) (w 0xd941a783150646 0x183c076864501e6 0x3ce14485fd002e 0xd941b583231535)))))) (q (q (q (q (q (w 0x175414480170c1e 0x4fe076828d00f2 0x25fc28888b90351 0x4fc01080c308ee) (w 0xfb40dd821d01da 0x3cc00b844d025a 0x10d43ef819c8043 0x3ce0dc82e08187)) (q (w 0x4b6201823d0711 0x170209fc98b00dd 0x166c14d417b830a 0x13ca06ac0d5015a) (w 0xafc1a7419d8746 0x20bc242419f853e 0xd7c38e41b98502 0x34e25b80d283b7))) (q (q (w 0x21fa0efc4350535 0x3842b1421d87ca 0xa061bb86c4847b 0x204a156c0270661) (w 0xa3455e42bf86ee 0xd9215fc071057e 0x3fa16dc3630f2e 0xab417ec50506ee)) (q (w 0xa3400282db002a 0x46c092856111da 0x5e407482bf02ee 0xbf617e88ec855b) (w 0x5417e82b3020d 0x5630c87e102f2 0x15fa159c0ff11d9 0xddc15942fd8326)))) (q (q (q (w 0x494156801506c6 0x15840bb828d0236 0x6640bc80e9057e 0x8a00ac17901d2) (w 0xa3400a83770416 0x186443c40158282 0xab600a8a91159a 0x741018a590351)) (q (w 0xbdc0f480e1061e 0x1cc5678825072a 0x16c04882ad0116 0x940bc8acd0cca) (w 0xace00a89791522 0x7940d4820311fd 0xacc3188159016a 0x22c0488073159e))) (q (q (w 0xab40bc866500b6 0x2a444bc8025159a 0x3840128107002a 0x540bc8a9112f2) (w 0xace00a8a90855b 0xacc070819912f1 0x8f20ccc01502f2 0x2e410181a9016a)) (q (w 0x16c0bc80250122 0x6644bc8acd0cca 0x12240bd40b9802a 0x83423584df12ea) (w 0x9b40f2824703b2 0x6400182890132 0x16c0bc808b0122 0x5ea04cc979159a))))) (q (q (q (q (w 0x7a42228693102e 0x277423282f709ca 0xec1ff897505d2 0x264011814b15a6) (w 0xc1c24380b91252 0xab40028003104a 0x64030837701c2 0x1cc04881fb0036)) (q (w 0x16c0bc80250116 0x6644bc8acd0cca 0x5600a8a91002a 0x6619281290731) (w 0x5400c87530011 0x101c4274019959a 0x7ec48a84b515a6 0x5e4045809100c2))) (q (q (w 0x2b3400a8009009a 0x8e44bc8a910056 0x41a00dcacf11fe 0x5e400d802301c6) (w 0x21e401583b30cca 0x6401f89791522 0x6e56680150012 0x2b443c86650ebd)) (q (w 0x641d9801b01b2 0x664bc8acd1522 0xc94094880b00f1 0x2dc283401b959a) (w 0x134023804305aa 0x6c03c8009076a 0x2b34548801502f2 0x42200dc01912f2)))) (q (q (q (w 0x1341dc8159016a 0xb5452b85068133 0x2a440bc804d0086 0x5f205cc979159a) (w 0x4a61d988790056 0x4a40ab822b0275 0x24056832510fa 0x2a4400a81790172)) (q (w 0x1a9424e8979159a 0x5456680190036 0x394098860a8033 0x6c00a80088037) (w 0xaf408340b98032 0x23541d983751082 0x3740bb8043073a 0x9242cb412982f2))) (q (q (w 0x4a414680230263 0x5da05cc0190172 0x50408d80dd1466 0x5e400d80150172) (w 0x4cc00440b98032 0x5400c801b0172 0x139452981f68033 0x6342d840b993ba)) (q (w 0x4a614884ee8237 0x1a440bc837114d1 0x502099c11b0282 0x4cc0ee819981ba) (w 0x12400441338236 0x76603a801503ba 0x76434880510509 0x23c0e1802e83b3))))))))) (q (q (q (q (q (q (q (q (w 0x47c230402f8116 0x7960e687388387 0x540bc81c30011 0x18b211ec05b03ba) (w 0x17ba142c20f0912 0x1fcc14285eb0b2a 0x9b40c8887d062a 0x2408f80ad1596)) (q (w 0xe84350800f05e2 0x8c00a8141047a 0x7640cc81dd051a 0x46c02d80190266) (w 0x240e18ab2847b 0x83c1a5428582f2 0xa6c3b68315064e 0xa6a156c28d0046))) (q (q (w 0x6419882b38eda 0x541568008857f 0x2040be42ad83ba 0x2455982850092) (w 0x77400a8179055a 0x8f408d81330332 0x47c532817c8103 0x3c1dd8141057e)) (q (w 0x7640cc823d0102 0x4cc08d801902f2 0x4ce09087128103 0x824155816f064d) (w 0x12d417e854702e6 0x5be05480150472 0x115c2aa802d01a9 0x1840b781fb0eca)))) (q (q (q (w 0x2408f81770d6e 0x5e4099828d0046 0xb605480dd002a 0x540bc811f00f9) (w 0x2a406e80150012 0x1bfc3fb80fe80fb 0xa9c417866305e2 0x1c146864105b6)) (q (w 0xb400788ed00fa 0xb605480dd002a 0xa741a7850b03b5 0x92c47040d585b6) (w 0x10e421f80d50502 0x23b400381ed050e 0x8c4030828d0046 0x5dc01b815502b2))) (q (q (w 0x6401680a901ba 0x5e4040807d0242 0xdc02182f70236 0xb405480dd02ee) (w 0x20403e81210032 0x136206ac11b02f2 0xa9c17e84b503f6 0x35414d8841045a)) (q (w 0x18401b8155016e 0x48414681770046 0x2a406e817900fa 0x6408d8081005a) (w 0xa84046829a806f 0x3740bc884106c2 0x11543b2407d8cca 0x52c184408d83f6))))) (q (q (q (q (w 0xbd433982fd011a 0x1f400481c305de 0xdc099828d0046 0x20405480dd005a) (w 0x6400a81790236 0x5404f828e805b 0xc9c1b04037805a 0xb401b815080fb)) (q (w 0x2061878ace806f 0x52a046c0d90691 0x3dc048808b03f6 0xf3c03c40a9809a) (w 0x5e4522802b105e 0xe844bc8acd1522 0x1f606c807c81ab 0x5400780d50012))) (q (q (w 0x1b9207fca9106ee 0x2208dc37701b2 0x2b3400a811b01aa 0x126a06ac1791522) (w 0x354077847d0ba2 0x2a441bb801501fe 0x1c3c4b9869c81ab 0x1d7c19540ef86ee)) (q (w 0x36405686b70cb2 0x25e4566801501de 0x2942077ca9106ee 0x1adc1b0829b014e) (w 0xd8a053c0d9015a 0x299c08440ff91ca 0x3dc26980390466 0xa4075853501fe)))) (q (q (q (w 0x9f40268a45011e 0x3bc30b80a70012 0x2b4c4bc8acd002a 0x5e406a8a9106ee) (w 0x3be00c802d006e 0x7a405b80870535 0x2640d4815d12d2 0x23c014802b0212)) (q (w 0x2413e804d148a 0x25e45668a9102f2 0x36432f80a6810f 0x42433b808e814f) (w 0x3fe02680390772 0x5e407180a90045 0x22c33b80988153 0xad415e811b8122))) (q (q (w 0x13407f80a906c6 0x16740538009010e 0x5406a80ef0d8a 0x2b4c4bc8acd0032) (w 0xb40bc8a9106ee 0x13408d4037806e 0x29e5088078810f 0xe84016882f02f6)) (q (w 0x3561ba875e8153 0xb241a6853f083d 0x1fc103807881df 0x7b41a686c30942) (w 0x9ca03fc01502f2 0xbdc163834f0a3a 0x24340bd890f00fe 0x16c0aa815d0216)))))) (q (q (q (q (q (w 0x5e406a829b0152 0x364003802d0032 0x25e405680370d6e 0x1fe0168acd005a) (w 0x20bc03c855902f5 0x64104800f0a9e 0x2a60168acd006e 0xcc404380f706c1)) (q (w 0xee40ac80b714ce 0xfe401181290216 0x5ec00c81790fa2 0x5403f8009009a) (w 0xdc0548979159a 0x29a419840d5805a 0x640bc80e306c2 0x3fe016807f159a))) (q (q (w 0x3fc01680d50bb5 0x25d4164874e81ab 0x42c022826d0e16 0x5e40aa80470072) (w 0x2b3c00c890f02f6 0x2402680370412 0x25e4566801500fe 0xe606a80a9005a)) (q (w 0x1c2c101830f038d 0x184021804114ce 0x244045808703f6 0x640bd817901ee) (w 0x13401b8209159e 0x25e400a807f0012 0x2b3401c80d50152 0x23340474045805a)))) (q (q (q (w 0x299c0d4810903da 0xd8c153829b114a 0x13401b8179008a 0x25e400a807f0012) (w 0xe405b80b50152 0x295201bc02d159a 0xac0d4829b03d2 0x19dc045808f0052)) (q (w 0x2d405b80371052 0x2402680a90072 0x540bc8acd12f2 0xde03f802d0032) (w 0x20a40ae867701f9 0xe64bc8acd02f2 0xe41d0882f014d 0x13400c817b06ea))) (q (q (w 0x2b3400a807f0012 0xe6016803712f2 0xe8441784a300f1 0x1d344ba4045959a) (w 0xbdc1c280990872 0xd3429f86c3008a 0x2b34026817b02f2 0x10c33b8acf12f2)) (q (w 0xa6c00c890f04fa 0x1fc004837106ea 0x9b40168037002a 0x5fc03c40198072) (w 0x64045802914ce 0x5ec004804d0072 0x5e403f8acd12f2 0xb4548802d002a))))) (q (q (q (q (w 0xac02187ae8033 0x1ddc0ea88790012 0x4bc191807708e2 0x2b34548801502f2) (w 0x562016c01912f2 0x4ac475804d001e 0x86a01bc01902f2 0x2422e8127015a)) (q (w 0x2b345488019002a 0x2b4c0d680b88073 0x5e4025870b00c2 0x1164bc8acd009a) (w 0xa402280430115 0xdc13d82770352 0x1340168a9102f2 0xa2401181d712f2))) (q (q (w 0x6456680390256 0xb141538ad2806f 0x714332829b096a 0x5e404882f703f6) (w 0x2dc03082890046 0x9dc0d480290f92 0x9f4007882904f6 0xb400380150096)) (q (w 0x2b3401c804d0256 0x11144bc8a910032 0x20a413f827b006e 0x54025827d001e) (w 0x134095802d000e 0x2b3400c89790072 0xdc1018090806f 0x9ec13b81a90052)))) (q (q (q (w 0x12c13e800f1052 0xb4548801502f2 0x13400c812b000e 0xde4bc8acd0072) (w 0x11605a827702a5 0x7440208a470351 0x4ac4bc804d008a 0x645488acd0072)) (q (w 0xa8414d404182f2 0x15400780b7007a 0x6a413d815902a6 0x10401b8043148e) (w 0xe4095804d008a 0x2a4400c8179005a 0x9aa016c979159a 0x74401bc289044e))) (q (q (w 0x9ec3a880090256 0x540bc81a700b2 0x25e45668a910032 0x11401b4039805a) (w 0x1e201bc1790032 0xdc136827f0a86 0x2b34095802d000e 0xa452580191522)) (q (w 0x5e409580450352 0x25e45668a910032 0xa4437402d8072 0x2409380450352) (w 0x6400a8179005a 0xe44bc8acd1522 0x6a410b80ae805b 0x2b43af80290536))))))) (q (q (q (q (q (q (w 0x19940be812701b2 0xb4026805b0012 0x2a4456689790072 0xa2c00c801502f2) (w 0x1cb42ef40158032 0x1bdc52f4019851a 0xb243be887104da 0x131c0d44029801e)) (q (w 0x1eec31f89fd005b 0xa43038a75061e 0x42c146818704f2 0x1584007834f0a3a) (w 0x1c40cb8177024a 0x3a41588365062a 0x9c420086288053 0x188c3be871d04da))) (q (q (w 0xb6c1b2831b0052 0x42c2b0887b0562 0x65c0748177024a 0x79431b402980e2) (w 0x49401486050c42 0x1c42b0819702ee 0xb6c01d402981d2 0x64014862b0562)) (q (w 0x1c40cb8177024a 0x11d200cc00901d2 0xb2422040298872 0x4c18a85f5069e) (w 0x3a415882db06ca 0x1bcc4c040378bde 0x1eec2fb875d0ae6 0xccc37685fd061e)))) (q (q (q (w 0x541b1836506ce 0xe414e838c8073 0x17cc0d685ef001e 0x4942b085eb006e) (w 0x65c07481770216 0xe614685d700e2 0xe416d829d0961 0x17ac01b85f3035a)) (q (w 0x42c09280190bae 0x1c4074856102ee 0xa2c14681970012 0xb8c3508a508033) (w 0x16c1788154806f 0x115422b822d0536 0x1060ff862e8073 0x1cbc38f81fb0072))) (q (q (w 0x2744ee84e5006e 0xd2432c83e9063a 0x65c00d8005051a 0x12403a8061023e) (w 0x694417403781ca 0x9b40d581571386 0x13940ff84e303ee 0x6c00a862f13ba)) (q (w 0x124030811f032e 0x10e04e831d01ca 0x5543e2886f1279 0x21448a8083034a) (w 0xc7404e80430072 0x12408f8197051a 0xa2c00c803701ca 0x1d7411581528087))))) (q (q (q (q (w 0xe6159803900b6 0x2aa43d085110eb1 0x11605680b10166 0x64404180a108ad) (w 0xcec19e815702aa 0x65c02280ab0072 0x47c024828b051a 0x4ea01cc0e506c2)) (q (w 0x644115803b088e 0xa6419d833d02ae 0x54c0c8800e808b 0x114159805b02aa) (w 0x1d02022c3610156 0x11405689310492 0xdc02180390c5e 0x65c00d828b051a))) (q (q (w 0x3940248075023e 0x44401740198032 0x22c4c8849a8037 0xa3406e893c805f) (w 0x6a01bc01903ba 0x1b4001819706ae 0x6e0ee80dd009a 0xc0cb802f006d)) (q (w 0x77406e804d00da 0xd9200cc0190036 0x91200dc3630e86 0x1512017c38910ea) (w 0x5d416b40378216 0x10e17d87248073 0x292022c67f0a4d 0xc7c3d2404787ca)))) (q (q (q (w 0x17bc0ce85fc8093 0x11fc19d833e8097 0x15602c851108a6 0x177a02cc30f0c5d) (w 0x1f94306406d819e 0x10e434b4071861e 0x18ca03ac37b111e 0x1084316407f8922)) (q (w 0xd64266853f0a46 0x10c2041c15f159a 0xc5433382c70346 0x1c541f880df02d2) (w 0xec0098047059e 0x1b44176808307ca 0x57c5668359099a 0x216579862c8107))) (q (q (w 0xd3c26083d10be1 0xdfc309408780d6 0x6ba047c087002a 0x2c25b84d70496) (w 0x23e047861e8017 0xbe4023816712e9 0x2460af80150c26 0xcb438584df0d75)) (q (w 0xeb4262820d0396 0x59c4ba83e504e2 0xd34355809100f2 0x54309817b0232) (w 0x23c17c815f010e 0x4641b540878c3e 0x2460438602811f 0x1b5430988070d19)))))) (q (q (q (q (q (w 0xd343d386d100c2 0x2442f880998232 0x27651883048123 0x11ea050c4e10c89) (w 0x19ea053c31b0f7e 0xd7405e84650e62 0x1b2c14d40a986c6 0x2a605482a707ee)) (q (w 0x6a414d82010db5 0x2a437e86671072 0x14ac0b140a7814e 0x16ac46583a50a02) (w 0x170c2f580910106 0xb2041c08702be 0x3c04186e90f76 0x11c30389b30aee))) (q (q (w 0xd9c04380910bd6 0x15dc0e6800f014e 0x11c30385eb1366 0x139a016c0870122) (w 0x29e108808393e6 0x147c3d3866b018e 0x17ac11c802d0c26 0x11c303815f0b86)) (q (w 0x21c52f80870122 0x2a6204884a805b 0x6241858755101d 0x41428782ab1002) (w 0x200a055c2090b5e 0x79c30940af8f16 0x11543a489fa8163 0x2a4401843f101e)))) (q (q (q (w 0x16d40e684a48153 0x18418482c7074a 0x156c30987a70956 0xb40af85f10156) (w 0x73409e40b38122 0xa6c1db826d049a 0x131c4cf880f03f6 0x2cc0dc86e90352)) (q (w 0x46405880a90546 0x156c0af85f10156 0xa3a016c091005a 0xb601680a982be) (w 0x21c2f584e10c1d 0x63c0d44087805a 0xf9400382dd03d6 0xa8c20384ac800f))) (q (q (w 0x2410f84bd0536 0x22143ee8209000e 0x1e1f286670fb2 0x4643358095014d) (w 0x1f6c0308309058e 0x1c2f880a10472 0x2a4048802d010e 0x57c56740078c3e)) (q (w 0x1e0c28006805b 0x1c74043c08f0c05 0x246003808f94c6 0x154404ac36900fd) (w 0x184c31980a189ea 0x2ae0508612814f 0x7fc12980610daa 0x1c31785f10c66))))) (q (q (q (q (w 0x92c2ef40078122 0x1e0c280068123 0x16a437183a913ed 0x7c426240b18bfa) (w 0xe6c4ef810b02ca 0x1ccc259833704da 0x10cc3ab86bf0536 0x2ce4ee867f0e7e)) (q (w 0x13d42ab84a10c69 0x2e60358602816f 0x1c2f880b3016d 0x2ce301830f0c5e) (w 0x16142a0804d0f3d 0x7ec0fe82df0e46 0x6ac0db84ff0012 0xa6c203885d095a))) (q (q (w 0x199c3a3885308e6 0xdaa026c08907ca 0x9c4035804d0216 0x17c405080890c9e) (w 0x2cc00382a90c26 0x18cc1b480f2809b 0xaa4309804d00da 0xc32026c0b3000e)) (q (w 0x1ea43ee80ab0902 0x11e2036c00707ca 0x2ac1f283230486 0x2cc0038a3900da) (w 0x4fa026c603009a 0x1f8c09c406d90f2 0x237c309836900da 0xb6446e803f02be)))) (q (q (q (w 0x13602680070c66 0x132036c36b0c1d 0x94013404d830a 0x1afc41c85ec804f) (w 0xe841f580b1139a 0x277c03588ca8113 0x101c22b81fb04a6 0x1ac3e740a18d7e)) (q (w 0xd3c26089f70c1e 0x22405086e302be 0x2261d0804d000e 0x57c1b5830f0af1) (w 0x17ea044c0890c06 0x1ac38340a18fca 0x2843f2860d0c86 0x13d44ee852509ca))) (q (q (w 0x20e442e86130356 0x2132050c04d07d6 0x2c615384d506ea 0x184c3f280710c91) (w 0x109427a85250162 0x1c04488790142 0x1e62038c1850742 0x134003873f071e)) (q (w 0x2e00587068113 0x1c42f88089016d 0x7fc005863e80e3 0xf5c12981170226) (w 0x13941f6806b06d6 0x194c531860313ba 0x2e0c28071009a 0x1f6401f85690011)))))))) (q (q (q (q (q (q (q (w 0x1341f5800b014e 0x2e3198091000e 0xfc19189650a8d 0x434137812c80e3) (w 0x58c022852e8113 0x2862cf8008808b 0xd9c02240a78c4a 0xecc3b6830d017a)) (q (w 0x29c1d08879075e 0x1622022c3231022 0x43412786a701c6 0x2c003836b0216) (w 0x1df2053c5f10c66 0x181c2a480b19196 0x17c4026815f014e 0xe8454a8162814f))) (q (q (w 0x1a9c03b852501c6 0x29c02286a509ea 0x1c1918811009a 0x61431980ab0016) (w 0xdc1c440458152 0x1c03880aa806f 0x2a40058633008a 0x2e1b580b0800f)) (q (w 0x17bc2f58af30be9 0xd3c2608814808b 0x1c1f480a50f02 0x2941a6853f008a) (w 0x152a022c00707d2 0x16c2026c00707d2 0x2a038c36b021a 0x1c40af86070a92)))) (q (q (q (w 0x17a005c04d0be2 0x42c1ce82e50006 0x1e04303405f86d6 0x17c400583b500be) (w 0x1c022873f009a 0x1ac22c400b8bbe 0x297c04286210c46 0xd3429f823900ce)) (q (w 0x8e45094045800e 0x7843cc405f8112 0x17a038c0eb0a9a 0x19c1078071076a) (w 0x2c02680450e7e 0x11639e86548017 0x18429f8807083d 0x190c3d3805f869a))) (q (q (w 0x246421140678c4e 0x226c12940038006 0xc030807307a2 0x19c04f834f0982) (w 0x17c4026800b000e 0x178c02f80528007 0x134005815f0006 0x2c12580668007)) (q (w 0xe2f88003009a 0x184a029c561013d 0x107c316405f812a 0xe843e5814880cf) (w 0xb1c02286130fca 0x149401f873f00ce 0x18cc1a6853f09ea 0xe005804d0006))))) (q (q (q (q (w 0x146a005c36b0c05 0x2dc2f840038006 0x46430f40038006 0x14c403f40458be2) (w 0x24427a8551013e 0x1143198003000e 0x11636b829a8007 0xa6a026c8650ee1)) (q (w 0xaec3b840678cfa 0x184219869b0616 0x2e001800a80e3 0x13040b2806100a5) (w 0x13d42a8805f069e 0xc00386330016 0xc04886328007 0x1e219804c8007))) (q (q (w 0xfc191805d0011 0xc8c003400b8e8e 0x14e270861e809b 0x59202ec7e100cd) (w 0xba02fc2110106 0x19e1d186ed06ce 0x6a2039c2230abd 0xa8402e40778f7a)) (q (w 0x1fe332816c80bb 0xa00dc05d0035 0x9c0044003830a 0x10d44448890804f) (w 0x28042c7405d8fee 0x126c54d80c1111e 0x10d430983790a2e 0x1e843fb805d03f6)))) (q (q (q (w 0xd3c26084050d36 0x1bbc102405d8006 0xfac0b585930f42 0x6a2041c00300ba) (w 0x10142c984c71132 0x1c543718302810b 0x183c03581028113 0x188c13884f0812b)) (q (w 0x25437685ef0c02 0x8d4044815b0216 0x230c24d836713aa 0x262426381a903f6) (w 0xfec14e85930f42 0x7cc41d87c5080a 0x1741f58083010a 0x1f44563405d8006))) (q (q (w 0xf9436e87dd0fe2 0x228c1a9408387b6 0x27e20a8496812b 0x27c0f788230111) (w 0x7ec4c4879d0342 0x20c40282990f42 0x2541b384050ad6 0x1b3c23389108113)) (q (w 0x4540de89d5003e 0x2241bb809f0352 0x164c43987a1012a 0x15ac041840502be) (w 0x6a200fc05d0006 0x1742c984c70f0e 0x7e047801f0006 0x21c2f580ef0be9)))))) (q (q (q (q (q (w 0x1b202ec3e9014a 0x17c41e285f10232 0xfbc075405d80ba 0x17cc2f5806d853e) (w 0x1ccc1f386b2810f 0x21c25583a10d8a 0x21e236858d0c26 0x11dc10a8357048d)) (q (w 0x123c44488b90352 0x25fc28880210cba 0x21c1bc40218376 0x7c02e85f10232) (w 0x103c0c0401f8006 0x17622a8457086a 0x39c1a4408783f6 0x23c00f861e8113))) (q (q (w 0xa444486c4803f 0x23e06789308053 0x2963e283731121 0xe7444882d31111) (w 0x23d41cb40a5814a 0x1a6c1f581f2814f 0x289412940ab880a 0x2c600185f100d6)) (q (w 0x2ce2418a7b1111 0x101405281230d49 0x73451284da814b 0xfac303816b0356) (w 0x9c43e0856f014a 0x225a052c0b30c1e 0x2ac27d860f144a 0x7c05880a509ea)))) (q (q (q (w 0x29602c85f10006 0x180a055c44b0739 0x22cc3fb40a5814a 0x216c059c1810163) (w 0xdcc18640c18646 0x162063c295052e 0x1a0a060c0030182 0x8a442e829b063e)) (q (w 0xb7c3ee8009036e 0x1d1c380843105a6 0x275206ac3e50fa6 0x1e7405387d708ca) (w 0x21cc06a84050ad6 0xc02c80d50ad6 0x180c00f80a50182 0x29e449829a814b))) (q (q (w 0x1afc060c3731125 0xeac3b740d58006 0x12ec06983670a42 0x53414e800d06c6) (w 0x44c05e839d058e 0x142c085810d022e 0x3541a7836b07ae 0x17c411c8383068e)) (q (w 0xed42d8400d893a 0x18dc0d7870681a7 0x34c1ce82c7033e 0x44c06684b709ae) (w 0x1394085810d022e 0x184c4ee836b07ae 0x8e403587a3001a 0x1f32006c5f107d2))))) (q (q (q (q (w 0x1ed2066c31906de 0x94c08581fb0aaa 0x33414d806b06d6 0x2942f880030182) (w 0x13dc31a40c1803e 0x67a066c4f50aae 0x18ac1d080d590ee 0xdac08580cd819a)) (q (w 0x34060861300d6 0x36052801f0be2 0x298c035804104a5 0x1ac2006c603001a) (w 0x306191846d0aca 0x2f407680f100e5 0xe7c3538777058e 0x82039c32302be))) (q (q (w 0x2a8a010c05d0b72 0x83412b825b04e2 0x30401083e70586 0x1aac27d80590646) (w 0x42c0b284cd0996 0x17c4035808900e6 0x18ac06980d48043 0xdac085810d019a)) (q (w 0x1ac2f880210c26 0x7c00680a50006 0x11b42b286a8801b 0x34301401f8646) (w 0x865128a00801b 0x2ca02cc00d0151 0x6a2039c0c70646 0x11bc3f54089836a)))) (q (q (q (w 0x101c209821c814b 0x2ce1be87dc8153 0x237c35182b91121 0xdec45084a88183) (w 0x153422f40c7911e 0x2a2066c20f01d6 0x19c31e40a987ca 0x24c02f40d38c42)) (q (w 0xd3c33583890982 0x115420781de80bf 0x902049c0a508ae 0xc40d68069012e) (w 0xcc25c81ce8063 0x3140658161158a 0x1994160807e8067 0x2fa034c29b0542))) (q (q (w 0x19fc27680110062 0xc618b87948023 0x7e203fc3690dd9 0x543094097864a) (w 0x35600c897e817f 0x7e014801f001d 0xb644c5844b00dd 0x1be06685f08053)) (q (w 0x36605f823b121d 0x37631e83d30c1d 0x5fc06e40df8942 0xbe43d5879081bb) (w 0x30c3c8863481c7 0x396105851b05f2 0x244c052872d0b31 0x3941248a0103f6))))))) (q (q (w 0x146c03780c30be2 0x29405340e58416 0x3640bd40a7911e 0x17f401885ee81b3) (w 0xb1c38183088063 0x2fc17c80310326 0x236406c815f019a 0x146c07283e901c6)) (w 0x318416 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17530531315172179787726854),(1,16644522015),(3,76473708761182573487120594),(5,8338914727846504489074),(6,927843790100889631),(7,995415378846400626),(8,1072090532207288853195393327126),(9,1058472920454586482),(10,1761313),(11,136903090692231),(12,118208171581585),(13,71032324934640404693893234),(14,131951999451169),(15,76473745627646373356224626),(16,9187564043219535093792),(17,12214255649),(19,527426233476203905599208038538),(20,9298240006267967594703),(22,113254932422687),(23,65289926773522866186215450),(24,8671005656369721139255),(25,32040334510305874335195159),(27,8080070268882895757334),(28,108206830817336883134914598),(29,1058472920454709362),(30,64080706283422559432220811),(31,14698537099),(32,1966129),(33,12765556770008574943261),(34,968390482010407054),(35,76473450479741743960539250),(36,1121520566727778418),(37,5111707018196643132216373019934742),(38,626472622171607642006760382578),(39,139104395567159),(40,113813211979915),(41,981853442203189279),(42,616566985867926131068355354738),(43,8892321548159524642955),(44,113262180171807),(46,9187564045424599105650),(47,34458333727990772299718682),(50,113260302041103),(51,7932662951678455308314),(52,968390482010407065),(54,6912925775),(55,12483190839),(56,76473708761182573487054863),(57,9187564043225844605042),(58,76473745627640326176055410),(59,1139543212647940268),(60,138549069316129),(61,1139547611097399503),(62,972895727280873586),(63,563016479982411808),(64,113260301787169),(65,75264524660127114785833074),(66,1139547611097522321),(67,9187564045424598597681),(68,1040430481513177223),(70,8486470661086244921458),(71,8855364996965219950615),(72,1491065),(73,9187564045421981671538),(74,1121528813870317682),(75,986407080079597715),(76,69823103552755339480006687),(77,136355549880457),(78,103370795438887662946811991),(79,136904768397426),(80,8634067138824708964486),(81,116009685147786),(82,136903493099634),(83,1121528812057862258),(84,8892389116447519326322),(85,76171182131347190535766170),(87,1053963823470993606),(88,9187564043225844564173),(89,9150643533480527052914),(91,2064443),(92,13824679951),(93,9187537018878160076914),(95,704545),(96,9187564045425673199823),(97,1085496716705767610),(99,5050916749441153666872661962334323),(105,623991301078208245861194129434),(106,9298127400329867927676),(109,136354878374008),(110,9298194954319445844023),(111,114857251058344091042930743),(113,9335174030111171952847),(114,8671005656369720647712),(117,420),(124,10670751777),(142,27202970889757340920266758),(152,1245239),(160,1245217),(162,1040455773166624950),(163,126454307012641),(166,1504245711217672223),(167,1121514518809403545),(178,1288047087694594062),(181,1121528813870399654),(186,14161666199),(189,102265185058849),(193,157232243326993),(197,1558296054712647754),(202,1135020366264647741),(207,463918595677175822),(209,9150643533480057020530),(216,113),(217,61964384938171274156474513),(221,9187514494833447780466),(228,8892371075658583056529),(241,842260002139848737),(249,9187564043226314358990),(261,2031671),(265,75264524660127114853007474),(268,102816485367922),(270,8671014676762847412338),(271,100617327632498),(272,102816350888050),(274,63228026216498),(276,1058472919313989746),(278,128107534688406),(279,104575441104955036557066263),(298,1049465171377447046),(300,1540278906820018198),(302,846820507706706249576388157522),(304,9335174026812368273522),(320,1139547609352052850),(321,136355549462640),(338,1017933926738837618),(340,8892389116448727556210),(345,968390482211733654),(347,69521130730605173787492486),(348,1058466323519627468),(353,124258908258418),(368,17594266599438),(371,1139547609016713330),(384,1771058585456223633422),(390,69823546729544850863652978),(401,120410953375858),(404,120410684416114),(406,8338910223695174844530),(407,8080637785666051260531),(416,8671010155020405497970),(417,972895731307430002),(422,416),(423,428),(424,424),(437,43432857034778),(438,139100906021032),(452,17594266632214),(453,68725382709277),(455,1728627),(472,47834259308566),(475,1139527816330846322),(482,8389353531),(483,1035947225669755014),(486,846816880043695580120248672326),(487,1024092),(489,56630687948855),(491,43432857034774),(493,1121525515335147634),(497,1017931725836279922),(498,129208120270962),(500,15436898419),(501,15705333875),(510,1121528813870399670),(520,1121528812796190873),(528,24294285371),(539,9187564045424666427506),(541,1139539913509134509),(542,1058458625931436205),(551,134154512908402),(557,203424282624115),(558,842271545871089778),(564,134704335839346),(566,139104933027954),(567,136905641074802),(569,1017933926604423282),(570,1139547610761887858),(572,76171477279255118197964914),(581,1135044010865754227),(592,25502392379),(595,3221569574),(598,1058473471284658290),(599,76171219020335032768266255),(606,124259109585010),(607,8671010167668145250461),(608,3514655),(609,1035947225468428422),(612,32987429388305),(622,1121528813870309583),(626,3547439),(634,413),(636,1121520566459342962),(639,270242368471695374),(644,3481935),(645,3514703),(647,8892389116448593272946),(648,1121528812594897041),(649,3514711),(653,240),(654,3514715),(659,1288072926284996630),(662,986403780672577675),(665,113260301787166),(666,3449191),(671,3416427),(675,1040449725517127830),(678,3449203),(687,986407080079966322),(693,1139547611097522290),(701,8523382164185217736858),(702,76473745654661923538010226),(713,136905372786861),(718,136903694655602),(721,986399381619105906),(726,1085496717980688557),(733,1058466323184050376),(767,131955221053470),(772,1080977170870697999),(776,124259378307186),(781,9187464955233519591538),(803,1121520564580032626),(805,1139547610090455154),(806,986407080079450226),(816,118761685901447),(820,9298240006267967611085),(822,118211392708743),(823,1139547610761625714),(824,1139534962686836850),(826,139104932921458),(831,3547423),(836,68725584125983),(837,1058473471284396146),(844,1040455772025569414),(845,139104396075240),(847,1049459124130234482),(849,9187564045424532250829),(851,986406526230118514),(855,707150362641645626),(858,1139531116141191322),(863,139103053766856),(864,1117010367546597430),(865,3416445),(866,139104932790386),(870,1139534963089514610),(874,127008023109774),(878,1085496717980836020),(881,138550948626493),(888,1121528813870022824),(891,1139547609687883890),(895,16107815056),(898,16175169585),(906,138553096110173),(908,1121528812863389868),(909,196819494158391),(912,129207314800782),(915,1288047087694594065),(918,843831),(919,1058470170803519626),(940,1085466478122467473),(941,16175136817),(944,1139543212648267957),(945,1139547609218121885),(947,9187537010630480781426),(948,76473745587107379573063794),(952,1117025214578606280),(953,1139547610090717298),(954,8670960626971792859293),(955,120410617782426),(956,76473745654662473360932978),(957,86871619592222),(960,876603),(962,9298212975317508284491),(963,1121528813870030962),(968,9335174030111171772494),(970,68725584314442),(976,136905372786864),(977,1139543212648317114),(985,8670960626972531286130),(990,139104396075177),(994,1121528813870358728),(1000,136904701575337),(1001,1121523315976364201),(1006,1058472920589369458),(1011,9335174030109829619916),(1019,136905372827879),(1021,1035948325181448397),(1026,1135039612953886924),(1036,76473745650166570851860680),(1038,139104395952301),(1039,990912328639144093),(1047,139103053611165),(1065,1085496717980950733),(1070,127008761258150),(1075,9335137988668561154249),(1080,1135026966689980494),(1084,121510733349021),(1087,1044962122311057576),(1090,1085496717980852429),(1092,136903762043084),(1093,1121523315976560841),(1094,8560329705974532849870),(1095,136903761952921),(1096,136905372786904),(1097,136905372664009),(1100,139104932921525),(1104,1085495068377948360),(1107,97318256050320),(1119,129206509478086),(1121,136904768463029),(1124,9335110971468507898056),(1132,1058470171944542394),(1133,129207784562827),(1141,129206508986507),(1148,9298280541963685626060),(1159,119857371365409),(1163,136905574113449),(1171,1135033560404377661),(1176,131955221250102),(1179,100065222451254),(1188,981904030141407378),(1192,8117409665079062012051),(1196,136351656951838),(1199,10551947455322220896270),(1200,1040448076048335047),(1203,100066162319390),(1210,128653464518689),(1212,10604380193),(1213,927841589400092687),(1221,129207314800775),(1223,963872585039945786),(1225,203417369403479),(1229,1058466323049701515),(1240,7896044219949998620695),(1243,1117019163639873575),(1247,12322888959833657655327),(1248,175929444237344),(1250,9187564045425740406937),(1254,6174736416),(1256,127007485730951),(1257,1058466873409659027),(1258,136905574195431),(1259,1085496716705767594),(1260,1085496717511073962),(1262,432),(1263,4026925088),(1275,8389361724),(1280,68723436552224),(1286,136904701452441),(1295,1612345297286586423),(1296,136905372278929),(1298,136905372786737),(1306,136905372827817),(1319,9297978718315480530976),(1327,136353267761230),(1330,626446022704158281875865084041),(1331,139100905865373),(1333,9187437903399454187670),(1342,1121528814138876057),(1344,98967926169768),(1349,708177872841491411418101317646),(1352,10604445729),(1357,9298140900131283918875),(1361,1135035761441079339),(1362,1058470170803527819),(1372,986399382491603083),(1375,5792966772361025167496),(1378,56628540162062),(1380,1121528814138458288),(1382,10604478497),(1383,113260301500449),(1385,126454441230369),(1387,1121528814138458257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xc406180a70281 0xc6105851b01ca 0xd9444481710eed 0xc8c38d829d0abe) (w 0x8e414780eb0a6a 0x9240a78598819b 0x8e41478323019a 0x643718292819b)) (q (w 0xc4402e857503f6 0x6627a84fb0bd6 0x1c6c02180d50b79 0x1474307863d0c52) (w 0x7c0758535069e 0x10c0438a008087 0x7c066828f0032 0xc4037851b0472))) (q (q (w 0x24c2c840198416 0x155c06f85f0803f 0x64309803109ea 0x9b438289de8033) (w 0x146c00c84330cde 0x17aa00cc06f0416 0x20ba021c5f3143e 0x1760a3869b081e)) (q (w 0x11d402e83d30c05 0x2fc105851b0866 0x176018806f0032 0x2fc07585350085) (w 0x17406e80310032 0x660188019017e 0xcba018c4bf13a5 0x6fc43f404385b2)))) (q (q (q (w 0x1761f2809b0d16 0x21e206888d0fa1 0x2242049c88f1121 0xd9c448409b86ee) (w 0x17da06ac9cd019b 0x82c13080b70362 0x2de03782390032 0xf6c36e87dd0129)) (q (w 0x82c03783e5016e 0xddc04b40198032 0x1afc35a881880df 0xf7c14889f6812f) (w 0x20bc2058674816f 0x11b448b8a670dee 0x3763c0862c81b3 0x23e200cc5f10032))) (q (q (w 0xf1431140df8ff6 0x39e02480de81cb 0x1722074c0190bbd 0x3a414680038006) (w 0x3be00c80f881db 0x11644483430089 0xac15b88bf0535 0x35c55f80ad14d6)) (q (w 0x5e400b88eb0012 0x2a444bc8acd002a 0x35e4a486c48057 0x2410f832905cd) (w 0x17a078c017007e 0x38c31a40f39536 0x14c07683e90a36 0x38e1f488d90be2))))) (q (q (q (q (w 0x37607180dd0be1 0x1e42071c0e50c89 0x1bc2072c2f90d46 0x226407283eb0fa6) (w 0x129a072c4dd080a 0x6ac0108aa30eb6 0x10142f883eb02d6 0x39406080f781da)) (q (w 0x3b4147851b01ba 0x26c44c7804a8183 0x14c314404b8c26 0x30453e804b0132) (w 0x37426e828f01ca 0x39407b80ed0a36 0x146c14780ed01ba 0xbe406187908097))) (q (q (w 0x1de2029c0ed0a36 0x1dcc30884c3015e 0x3c4433805307ce 0x3b4147801700f6) (w 0xb6421b40538a36 0x1ee28d80ed0572 0xc2c12a83c70935 0xe2403080bd008a)) (q (w 0xa3c00b8a9b1516 0x3b41a784c100a6 0x17c41a686c30942 0x12c28d80c300f6) (w 0xf9c00580e6808b 0x128400c80f28017 0x2c1a680e30d86 0x146c0258053008a)))) (q (q (q (w 0x2e2f880ed051e 0x23e2022c50f1121 0xca4227846f0162 0xfc004856b043e) (w 0x17c3224017802e 0x17c401080191536 0x11414780170ad6 0x12c076851b0016)) (q (w 0x14440d4400b8b92 0xac3c08974802f 0x16c461815c8043 0x228404981a9046a) (w 0x164c506889113aa 0x5ec5108021080a 0xa3c5488acd12f2 0x2c0bc80ed0a36))) (q (q (w 0x8614680e88017 0x1642df400b8016 0x17fa015c00b0032 0x36005802b001a) (w 0xa3400580191261 0x2c040400d801a 0x3bc006801d001a 0x2c02c400d801a)) (q (w 0x10844ba401d8b92 0x224c55c402b82f6 0xc429872f111e 0x1a24487404b801a) (w 0xac3d180790096 0x5ec56989bf058e 0x142c1f48a91159a 0x2fc1a6853f069e)))))) (q (q (q (q (q (w 0x2c006801d005a 0x16c0ae402b8b92 0x1f1444788c3016a 0x2b3450688910916) (w 0x101400e81791522 0xc006802b010a 0x1540e481a88057 0x1b4567402d8f0e)) (q (w 0x2a440168ad30016 0xac56680190046 0x340bc800312f2 0xe010801d017e) (w 0x1dca005c6c1149d 0x944001400d81ae 0x7610c80028033 0xa010c1d30005))) (q (q (w 0x1174001402b83ae 0x12e09b8002805b 0xa029c1350005 0x98c0014059825e) (w 0x17e093800280b7 0xa036c26b0005 0xa24001407b84fe 0x21614580028103)) (q (w 0xa04cc2650005 0x9a400140af84ce 0x2d612f80028163 0xa060c2210005) (w 0x6435740c384f6 0x3762d1800281af 0xa071c9510005 0x191c00140e58a5a)))) (q (q (q (w 0x3a640f800281cf 0xa076c99b0005 0x10f400140ef8d9a 0x3ce00c811c81e3) (w 0xa000c0190001 0x2a9400140f783c6 0x3f61b6800281f3 0xa07fc43b0005)) (q (w 0xf8c00141038b5a 0xe3ba8002820b 0x42019c0190065 0xe4c37b40118032) (w 0x66325877300b6 0x12e029804b0011 0x592029c1b10505 0x15fa02dc2e10066))) (q (q (w 0x1cb431541099442 0x130402d410d8bbe 0x18c084405b869e 0x4260fd8ac880c7) (w 0x34a088cad700c9 0x18142bf866d0096 0xd3c260872706d6 0xff4105404b8216)) (q (w 0x1040fb40d387d6 0xb8411f89dd09ca 0x42e11f81f68083 0x173a089c3fd12b1) (w 0xf5c52f41158362 0x46602085c8822f 0xb842728a250215 0x464086820b13ba))))) (q (q (q (q (w 0x43404d877a8217 0x162c06388908137 0x171a063c4050492 0x3ac2a680c71326) (w 0x46404dc09b0b8a 0x42c4ac810b021a 0x26c08640b98172 0x2e44ac80b90bfe)) (q (w 0x1040d886088137 0x10604d810d01a6 0xfac0868113022a 0x1b54020c0410136) (w 0x151a04dc061021a 0x2f40678613071e 0x2e6086804105c2 0x1534390809b08b5))) (q (q (w 0x2e4030804101d6 0x26e4c580088083 0x43402080d30a35 0x10604085df0b92) (w 0x43c2de40b9830a 0x27141f540c78c52 0x15ea069c40503e6 0x5d4013410b80b2)) (q (w 0x21e414d80e90642 0x2b344bc803f02f2 0x20408640279522 0x54018804281d3) (w 0x1b2018c0590082 0x1a6402f83eb084e 0xf44e883050012 0x1ec1128763041a)))) (q (q (q (w 0x2a44566897902f2 0x2fc18b83b1053a 0x30c036403d8082 0x38c00440218042) (w 0x24c0d4805105e2 0x274451087f70b26 0x14605c85fe8087 0xb341f5888b004d)) (q (w 0x104566810b0062 0x6cc4478100804f 0x3dc00480ad14ca 0xf405e88eb13a2) (w 0x2b344bc817900f6 0x9c2e380411522 0xf8404e40318172 0xc42ea8795058e))) (q (q (w 0x171c18b834f0a26 0x10405f80b9004e 0x4165818a8063 0x32406883dd045e) (w 0x1a6414e8259079a 0xc41f585cd13a2 0x144c0c689790046 0x171c18b834f0a3a)) (q (w 0x10405f80b9004e 0x2e44ac40018102 0x43402880010102 0x2044b340018102) (w 0x8e00a80d30ba6 0x2a44011804312b1 0x5e40008979159a 0x3a404080b90082))))))) (q (q (q (q (q (q (w 0x207403b4001810a 0x4026800f0ec2 0x2ec20585ba801f 0x1722011c087043a) (w 0x444ee4027822e 0xacc05889d88063 0x3f201ec3230d4e 0x22434c40418f7a)) (q (w 0x3fc46482a310ba 0x2041f28671097a 0xabc1a040438002 0x236c07f802d0352) (w 0x41f2804301de 0x19bc05a89d68087 0x13600084330fce 0x1a6c00381750459))) (q (q (w 0x10c02684330ee2 0x20409885de800f 0xa61f28028809b 0x14616c80dd0135) (w 0x14202fc03f0002 0xcc033403f807e 0x18c00b857e8067 0x417080110306)) (q (w 0x2582028c9dd0cfe 0x2040168699097a 0x7040d440638002 0xcb42568229003a) (w 0x160318005055e 0x27741eb80110c09 0x1ac02d40118002 0x18e2348498803b)))) (q (q (q (w 0xc32018c0010061 0xddc3d982a90cd2 0x41f28049009a 0x84c014802280cf) (w 0x204130804900ce 0xb2011c00107ca 0xc8c152801301da 0x12f2033c00107ca)) (q (w 0x9a036c473015e 0x184c2e48043011e 0x7fc1c5407780ce 0x169c2f486c10bca) (w 0x1dc0148027019e 0x19c30980010b92 0x214c054829a804f 0x21e00083e500da))) (q (q (w 0x28c083819b0dfd 0xb7c169829b10ba 0xa423c80590156 0x21c02e8077004e) (w 0x8c03380b300da 0x134000808107ca 0x1d400086c48047 0x22013c04d0002)) (q (w 0x186c191806f01da 0x17fa014c001009a 0x8c008405d819e 0xa4309805d0a66) (w 0xe1d9800280bb 0xfc498805d0c5d 0x287c315403f8002 0x33c29384cf0a6a))))) (q (q (q (q (w 0x80c54089d880bb 0x13242bb801f014e 0x3d4000805d032a 0x184c067805f009a) (w 0xc053401f8052 0x7c02680010007 0x44408484fe803f 0x176000859d04ea)) (q (w 0x6b402e80030b49 0x167400f85d50b96 0x17c013804d0002 0xe0118081007e) (w 0x22c272806103e9 0x8dc12e80fb0a2a 0x124c18a82f3004a 0xe740d481fb114e))) (q (q (w 0x28d422a84510eee 0x26405880b50012 0x3c406e81cb0056 0x223c21a82d313b2) (w 0x17c000804d06ce 0x7e04080290c26 0x9600080a50099 0x9449b85110e31)) (q (w 0xc2ec80010b3a 0x20401f805f003e 0x7e02980038046 0x193407083710079) (w 0xc8c04680ed0012 0x42012c04d0002 0xa63098027819e 0x2564011801f004a)))) (q (q (q (w 0x20402f85df0006 0x7e018862a8007 0xc2005c00b0bb9 0x18ec313864f0066) (w 0x10433740238496 0x11a012c4330002 0x36a015c0010086 0x67a019c02b004a)) (q (w 0x1b044e6836b070e 0x17742f085d912f6 0x3c30980330496 0xc02007c0250056) (w 0x26dc067870500e2 0x184c04884330bce 0xc015800f000e 0x944ac851b004a))) (q (q (w 0x11404140078a36 0x74310400f8002 0x842d9401d8c02 0x16c4af81a90096) (w 0x861a784c1083a 0x74010801700c9 0x14405e83610ece 0xddc20881bb0b3a)) (q (w 0x146c0078001009a 0xa420e8003000e 0x177c001851b001e 0xe4030801a802f) (w 0x14d431581ad00b6 0xddc007841d01d6 0xc28d8001009a 0x3c35180a6801f)))))) (q (q (q (q (q (w 0x428d8017009a 0x127a007c5c90bbe 0x1b0c0a6860f10e2 0x90427584e90a12) (w 0x834204868b0356 0x68c16182c70352 0x2414e835b01f2 0x4c08280bd0d32)) (q (w 0x41f281030076 0x183c03f860c8027 0x184c06783d70c02 0x1c28d80030026) (w 0x12009c5df001e 0x4c0a2888511b6 0xc00083e50206 0x107401140058a36))) (q (q (w 0x1400380030bbe 0x1fc31e4013801e 0x33c018863b0c42 0x1400986130016) (w 0x256400780070006 0x132001c081001e 0xa002c00100fa 0x1ca001c5c9030a)) (q (w 0xdec2be40078002 0x402687730d8a 0x33c35386128017 0x33401b400f817a) (w 0x146c0038613019e 0x25c1bd8062800f 0x3c0088001009a 0x432587730032)))) (q (q (q (w 0xbac1e1401387ce 0xa9401680a101ca 0x13430d832300de 0x270200bc0010092) (w 0xc427d8639124e 0x5c30980cf09ea 0x4e003801307ce 0x4c02c800f003d)) (q (w 0x2012007c0070002 0x5c06b87770d3e 0xe0c026861b0646 0x9a009c00107ce) (w 0x2c009861301be 0x1c1f38049001e 0x1d62003c0030002 0x27c3d0819b00aa))) (q (q (w 0x2e0268001080a 0x3e03d83b50ded 0x6a2003c0070bbd 0x27c236804f122e) (w 0x252009c001080a 0x5e000804d06ee 0x146c009871501a9 0x12bc1704019800e)) (q (w 0x184c06780190016 0x146c2028013002e 0xa04006400b8006 0x134000864b0182) (w 0x18a4063802e801b 0x340268377079e 0xf9c006871507ce 0x183c3c2814c8027))))) (q (q (q (w 0x3cc01a8ac4802f 0x1ac1b5814d0c42 0x5c1e788710746 0x3140658363053a) (w 0x1341bb8011017a 0x15a008c3510a12 0xe840d4800905a2 0x1a43308635079e)) (q (w 0x1400680e70022 0x13e4026841106ee 0x4c0a183e70002 0x1c00580030a36) (w 0x33c0528050800b 0x39c28d80050c26 0xc026800b07ce 0x82c2e485df0002))) (q (w 0x1da2002c0810bbe 0x1ec1db80d907ce 0x6140024007801e 0x2b3400a80068013) (w 0x600180050002 0x1400080b700f1 0x400489588003 0x850102))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h28 h32 h40 h48 h50 h55 h59 h61 h95 h97 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u20 := (R u50 (R u18 Z893 18) 50)
  have u22 := (R u50 (R u18 Z896 18) 50)
  have u26 := (R u50 (R u18 Z898 18) 50)
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u38 := (R u50 (R u34 Z1724 34) 50)
  have u42 := (R u50 (R u34 Z1726 34) 50)
  have u104 := (R u40 Z2011 40)
  have u114 := (R u50 Z2541 50)
  have u49 := (R u50 (R u34 (R u18 Z2551 18) 34) 50)
  have u52 := (R u50 (R u34 (R u18 Z2557 18) 34) 50)
  have u54 := (R u50 (R u34 (R u18 Z2560 18) 34) 50)
  have u58 := (R u50 (R u34 (R u18 Z2561 18) 34) 50)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u50 Z4001 50)
  have u81 := (R u50 Z4003 50)
  have u33 := (R u50 Z4087 50)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1224,(R (R Z2645 u119 119) u123 123),Z4104⟩,⟨Z380,Z1545,Z3003,Z380⟩,⟨Z613,(R Z1984 u55 55),Z3618,Z613⟩,⟨(R u48 Z784 48),(R Z2275 u112 112),Z3913,(R u48 Z784 48)⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R (R (R (R Z2722 u49 49) u54 54) u55 55) u61 61),Z4127⟩,⟨(R u65 Z446 65),Z1777,(R (R (R (R Z3199 u54 54) u58 58) u61 61) u64 64),(R u65 Z446 65)⟩,⟨Z646,Z2097,Z3749,Z646⟩,⟨(R (R Z828 u96 96) u112 112),Z2329,Z3938,(R (R Z828 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1367 u31 31) u59 59),Z2794,Z4159⟩,⟨Z519,(R u98 Z1840 98),Z3337,Z519⟩,⟨Z670,(R u98 Z2160 98),Z3806,Z670⟩,⟨(R u82 Z1000 82),(R Z2379 u112 112),Z3965,(R u82 Z1000 82)⟩⟩,⟨⟨Z300,Z1478,(R (R (R Z2935 u58 58) u59 59) u61 61),Z300⟩,⟨Z547,(R Z1899 u97 97),Z3540,Z547⟩,⟨Z735,(R (R Z2219 u111 111) u123 123),Z3881,Z735⟩,⟨(R u82 Z1107 82),(R u48 (R u40 Z2453 40) 48),Z4044,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1232 u87 87) u96 96),Z2680,Z4110⟩,⟨Z400,(R u127 (R u95 Z1592 95) 127),(R Z3015 u114 114),Z400⟩,⟨(R Z617 u92 92),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3684,(R Z617 u92 92)⟩,⟨(R u32 Z791 32),(R Z2297 u61 61),Z3918,(R u32 Z791 32)⟩⟩,⟨⟨Z184,(R Z1286 u81 81),(R (R Z2747 u119 119) u125 125),Z4132⟩,⟨(R u65 Z452 65),Z1781,Z3222,(R u65 Z452 65)⟩,⟨Z651,Z2109,Z3760,Z651⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2345 48),Z3945,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 (R u28 Z1400 28) 32),(R Z2804 u114 114),Z4163⟩,⟨Z528,Z1866,Z3445,Z528⟩,⟨Z702,Z2174,Z3833,Z702⟩,⟨(R Z1021 u92 92),(R u63 (R u48 Z2390 48) 63),(R u50 Z3973 50),(R Z1021 u92 92)⟩⟩,⟨⟨(R u23 Z317 23),(R u95 Z1487 95),Z2948,(R u23 Z317 23)⟩,⟨Z556,(R Z1904 u97 97),Z3574,Z556⟩,⟨(R Z750 u31 31),(R u48 Z2229 48),Z3885,(R Z750 u31 31)⟩,⟨(R u82 Z1115 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4049,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1259 u17 17) u26 26),Z2691,Z4114⟩,⟨(R Z405 u104 104),(R u32 (R u28 Z1618 28) 32),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z405 u104 104)⟩,⟨Z628,(R u48 (R u40 Z2020 40) 48),Z3719,Z628⟩,⟨(R u48 (R u32 Z796 32) 48),Z2307,Z3928,(R u48 (R u32 Z796 32) 48)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1331 82),(R (R Z2752 u119 119) u125 125),(R u50 Z4147 50)⟩,⟨Z491,Z1792,(R (R Z3226 u125 125) u128 128),Z491⟩,⟨Z657,(R Z2115 u97 97),Z3784,Z657⟩,⟨Z951,Z2363,(R u50 Z3953 50),Z951⟩⟩,⟨⟨Z277,Z1447,(R (R (R Z2906 u104 104) u119 119) u128 128),Z277⟩,⟨Z532,Z1882,Z3464,Z532⟩,⟨Z716,(R Z2195 u59 59),Z3858,Z716⟩,⟨Z1057,(R u63 Z2398 63),Z3978,Z1057⟩⟩,⟨⟨Z331,(R u32 Z1504 32),(R (R Z2961 u123 123) u125 125),Z331⟩,⟨Z560,(R u98 Z1948 98),Z3591,Z560⟩,⟨(R u95 Z762 95),Z2253,Z3897,(R u95 Z762 95)⟩,⟨(R u23 Z1132 23),(R (R (R (R Z2616 u49 49) u52 52) u55 55) u59 59),(R u50 Z4057 50),(R u23 Z1132 23)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1268,(R Z2697 u114 114),Z4121⟩,⟨(R u65 Z437 65),(R u98 Z1739 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u65 Z437 65)⟩,⟨Z634,Z2091,Z3735,Z634⟩,⟨Z808,(R Z2324 u111 111),Z3934,Z808⟩⟩,⟨⟨(R u65 Z225 65),Z1341,Z2787,Z4154⟩,⟨(R Z509 u66 66),(R u98 Z1827 98),Z3321,(R Z509 u66 66)⟩,⟨Z665,(R u98 Z2152 98),Z3791,Z665⟩,⟨(R (R Z964 u81 81) u87 87),Z2375,Z3958,(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨Z287,(R (R Z1471 u31 31) u61 61),(R (R Z2911 u104 104) u128 128),Z287⟩,⟨Z542,Z1892,Z3524,Z542⟩,⟨Z721,Z2205,Z3874,Z721⟩,⟨(R (R Z1070 u81 81) u87 87),(R u48 (R u40 Z2440 40) 48),Z4038,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨Z344,Z1533,Z2995,Z344⟩,⟨Z600,Z1958,Z3613,Z600⟩,⟨Z777,Z2265,Z3907,Z777⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2630,Z4062,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1227,(R (R Z2646 u119 119) u123 123),(R u50 Z4106 50)⟩,⟨Z382,Z1546,Z3004,Z382⟩,⟨(R Z614 u92 92),Z1997,Z3619,(R Z614 u92 92)⟩,⟨(R u32 Z785 32),Z2276,Z3914,(R u32 Z785 32)⟩⟩,⟨⟨Z139,(R Z1282 u81 81),(R (R (R Z2724 u54 54) u55 55) u61 61),Z4128⟩,⟨(R u65 Z447 65),Z1778,(R (R (R Z3200 u58 58) u61 61) u64 64),(R u65 Z447 65)⟩,⟨Z647,Z2102,Z3756,Z647⟩,⟨(R u82 Z906 82),(R u48 Z2332 48),Z3939,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1379 95),Z2795,Z4160⟩,⟨Z522,(R u98 Z1841 98),Z3339,Z522⟩,⟨Z671,(R u98 Z2161 98),Z3826,Z671⟩,⟨(R u82 Z1008 82),(R Z2381 u112 112),Z3969,(R u82 Z1008 82)⟩⟩,⟨⟨(R u23 Z308 23),Z1479,(R (R (R Z2938 u49 49) u59 59) u61 61),(R u23 Z308 23)⟩,⟨Z548,(R Z1900 u97 97),Z3542,Z548⟩,⟨(R Z747 u31 31),(R (R Z2221 u111 111) u123 123),Z3882,(R Z747 u31 31)⟩,⟨(R u82 Z1109 82),(R (R u48 Z2458 48) u64 64),Z4045,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1233 u87 87) u96 96),Z2681,Z4111⟩,⟨(R Z401 u104 104),(R u127 (R u95 Z1595 95) 127),(R Z3016 u114 114),(R Z401 u104 104)⟩,⟨Z618,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3686,Z618⟩,⟨(R u48 Z792 48),(R Z2299 u61 61),Z3919,(R u48 Z792 48)⟩⟩,⟨⟨Z185,(R u82 Z1319 82),(R (R Z2748 u119 119) u125 125),(R u50 Z4141 50)⟩,⟨Z455,Z1789,Z3223,Z455⟩,⟨Z652,(R Z2111 u97 97),Z3762,Z652⟩,⟨Z917,(R (R Z2354 u38 38) u42 42),Z3949,Z917⟩⟩,⟨⟨Z244,(R u32 (R u28 Z1401 28) 32),(R Z2805 u114 114),Z4164⟩,⟨Z529,Z1872,Z3460,Z529⟩,⟨Z704,Z2185,Z3835,Z704⟩,⟨Z1023,(R u63 (R u48 Z2392 48) 63),Z3975,Z1023⟩⟩,⟨⟨(R u23 Z320 23),(R Z1498 u125 125),Z2958,(R u23 Z320 23)⟩,⟨Z557,(R u98 Z1936 98),Z3577,Z557⟩,⟨(R u95 Z753 95),(R u48 Z2230 48),Z3886,(R u95 Z753 95)⟩,⟨(R u82 Z1119 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4053,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1260 u17 17) u26 26),Z2692,(R u50 Z4116 50)⟩,⟨(R u1 Z420 1),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3111,(R u1 Z420 1)⟩,⟨Z630,(R u48 (R u40 Z2031 40) 48),Z3722,Z630⟩,⟨(R u48 (R u32 Z797 32) 48),Z2309,Z3929,(R u48 (R u32 Z797 32) 48)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),Z2781,(R u50 Z4149 50)⟩,⟨Z492,(R Z1794 u97 97),(R (R Z3227 u125 125) u128 128),Z492⟩,⟨Z659,(R u98 Z2145 98),Z3786,Z659⟩,⟨Z952,Z2364,Z3955,Z952⟩⟩,⟨⟨Z281,Z1455,(R (R Z2907 u119 119) u128 128),Z281⟩,⟨Z536,Z1886,Z3465,Z536⟩,⟨Z718,(R Z2196 u59 59),Z3861,Z718⟩,⟨Z1058,(R u63 Z2399 63),Z3979,Z1058⟩⟩,⟨⟨Z333,Z1510,(R (R Z2964 u123 123) u125 125),Z333⟩,⟨Z564,(R u98 Z1949 98),Z3594,Z564⟩,⟨(R u95 Z764 95),Z2257,Z3901,(R u95 Z764 95)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R Z2619 u52 52) u55 55) u59 59),Z4059,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1271,(R Z2699 u114 114),Z4122⟩,⟨(R u65 Z440 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u65 Z440 65)⟩,⟨Z639,Z2093,Z3738,Z639⟩,⟨Z814,(R (R Z2325 u111 111) u125 125),Z3935,Z814⟩⟩,⟨⟨(R u65 Z226 65),(R u28 Z1343 28),Z2788,Z4156⟩,⟨(R Z510 u66 66),(R u98 Z1828 98),Z3325,(R Z510 u66 66)⟩,⟨Z667,(R u98 Z2154 98),Z3792,Z667⟩,⟨(R (R Z966 u81 81) u87 87),(R Z2376 u112 112),Z3959,(R (R Z966 u81 81) u87 87)⟩⟩,⟨⟨Z288,(R (R Z1473 u31 31) u61 61),Z2912,Z288⟩,⟨Z543,Z1893,Z3536,Z543⟩,⟨Z722,Z2211,Z3875,Z722⟩,⟨(R (R Z1071 u81 81) u87 87),(R u48 (R u40 Z2446 40) 48),Z4039,(R (R Z1071 u81 81) u87 87)⟩⟩,⟨⟨(R Z347 u87 87),Z1534,Z2997,(R Z347 u87 87)⟩,⟨Z604,(R u40 Z1959 40),Z3614,Z604⟩,⟨(R u32 Z780 32),Z2269,Z3908,(R u32 Z780 32)⟩,⟨Z1182,(R (R Z2641 u119 119) u123 123),Z4063,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1229 u87 87) u96 96),Z2678,Z4108⟩,⟨Z385,(R Z1547 u96 96),Z3010,Z385⟩,⟨(R Z615 u92 92),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3620,(R Z615 u92 92)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2283,Z3916,(R u48 (R u32 Z787 32) 48)⟩⟩,⟨⟨Z172,(R Z1283 u81 81),(R (R (R Z2726 u49 49) u55 55) u61 61),Z4129⟩,⟨(R u65 Z449 65),Z1779,(R (R (R Z3201 u54 54) u61 61) u64 64),(R u65 Z449 65)⟩,⟨Z648,Z2103,Z3758,Z648⟩,⟨(R u82 Z907 82),(R u48 Z2333 48),Z3940,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1384 95),(R Z2801 u114 114),Z4161⟩,⟨Z524,(R Z1850 u104 104),Z3341,Z524⟩,⟨Z698,(R u98 Z2163 98),Z3827,Z698⟩,⟨(R u82 Z1009 82),(R u63 (R u48 Z2385 48) 63),Z3970,(R u82 Z1009 82)⟩⟩,⟨⟨(R u23 Z310 23),(R u95 Z1484 95),Z2946,(R u23 Z310 23)⟩,⟨Z551,(R Z1901 u97 97),Z3543,Z551⟩,⟨(R Z748 u31 31),(R (R Z2222 u111 111) u123 123),Z3883,(R Z748 u31 31)⟩,⟨(R u82 Z1113 82),Z2525,Z4046,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,Z2682,Z4112⟩,⟨(R Z402 u104 104),(R u127 (R u95 Z1598 95) 127),(R Z3017 u114 114),(R Z402 u104 104)⟩,⟨Z621,(R (R Z2010 u111 111) u119 119),Z3716,Z621⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z2300 u61 61),Z3923,(R u48 (R u32 Z793 32) 48)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1322 82),(R (R Z2750 u119 119) u125 125),(R u50 Z4143 50)⟩,⟨Z486,Z1790,(R (R Z3224 u125 125) u128 128),Z486⟩,⟨Z653,(R Z2112 u97 97),Z3763,Z653⟩,⟨(R u23 Z935 23),Z2361,Z3950,(R u23 Z935 23)⟩⟩,⟨⟨Z275,(R u28 Z1404 28),Z2859,Z4166⟩,⟨Z530,Z1880,Z3462,Z530⟩,⟨Z706,(R Z2191 u59 59),Z3837,Z706⟩,⟨(R u23 Z1038 23),(R u63 Z2394 63),Z3976,(R u23 Z1038 23)⟩⟩,⟨⟨Z328,Z1500,(R (R Z2959 u123 123) u125 125),Z328⟩,⟨Z558,(R u98 Z1937 98),Z3579,Z558⟩,⟨(R u95 Z756 95),(R u48 Z2242 48),Z3895,(R u95 Z756 95)⟩,⟨(R u82 Z1120 82),Z2594,Z4054,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1265,Z2693,Z4119⟩,⟨(R u1 Z421 1),(R u98 Z1735 98),(R (R Z3118 u123 123) u128 128),(R u1 Z421 1)⟩,⟨Z631,Z2064,Z3724,Z631⟩,⟨Z804,Z2320,Z3930,Z804⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1334 82),Z2782,(R u50 Z4151 50)⟩,⟨Z497,(R Z1795 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z497⟩,⟨Z663,(R u98 Z2148 98),Z3787,Z663⟩,⟨Z953,Z2365,Z3956,Z953⟩⟩,⟨⟨Z282,(R (R Z1469 u31 31) u61 61),(R (R (R Z2909 u104 104) u119 119) u128 128),Z282⟩,⟨Z539,Z1887,Z3467,Z539⟩,⟨Z719,Z2198,Z3868,Z719⟩,⟨Z1059,(R u63 Z2401 63),Z3980,Z1059⟩⟩,⟨⟨Z335,(R u32 Z1516 32),Z2992,Z335⟩,⟨Z565,(R u98 Z1950 98),Z3595,Z565⟩,⟨(R u95 Z767 95),Z2258,Z3902,(R u95 Z767 95)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R Z2620 u49 49) u55 55) u59 59),Z4060,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1274,Z2700,Z4123⟩,⟨(R u65 Z441 65),Z1746,Z3177,(R u65 Z441 65)⟩,⟨Z643,Z2094,Z3739,Z643⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z2326 u111 111) u125 125),Z3936,(R (R Z826 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R u28 Z1344 28),Z2789,Z4157⟩,⟨Z512,(R u98 Z1829 98),Z3327,Z512⟩,⟨Z668,(R u98 Z2157 98),Z3801,Z668⟩,⟨(R u82 Z997 82),(R Z2377 u112 112),Z3960,(R u82 Z997 82)⟩⟩,⟨⟨Z293,(R u95 Z1474 95),(R (R (R (R Z2933 u49 49) u58 58) u59 59) u61 61),Z293⟩,⟨Z545,Z1894,Z3538,Z545⟩,⟨Z723,(R (R Z2217 u111 111) u123 123),Z3879,Z723⟩,⟨(R (R Z1072 u81 81) u87 87),(R u48 Z2448 48),Z4040,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨(R Z349 u87 87),Z1535,Z2998,(R Z349 u87 87)⟩,⟨Z606,(R u40 Z1962 40),Z3615,Z606⟩,⟨(R u48 Z781 48),(R Z2270 u112 112),(R u50 Z3910 50),(R u48 Z781 48)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R Z2642 u119 119) u123 123),Z4064,(R u32 (R u23 Z1190 23) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1230 u87 87) u96 96),Z2679,Z4109⟩,⟨Z391,(R Z1548 u96 96),(R Z3013 u114 114),Z391⟩,⟨(R Z616 u92 92),(R (R Z2006 u104 104) u111 111),Z3680,(R Z616 u92 92)⟩,⟨(R u48 Z790 48),Z2285,Z3917,(R u48 Z790 48)⟩⟩,⟨⟨Z176,(R Z1285 u81 81),Z2745,Z4131⟩,⟨(R u65 Z450 65),Z1780,Z3220,(R u65 Z450 65)⟩,⟨Z650,Z2106,Z3759,Z650⟩,⟨(R u82 Z910 82),Z2339,Z3944,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1391 u92 92) u123 123),(R Z2802 u114 114),Z4162⟩,⟨Z525,Z1852,Z3424,Z525⟩,⟨Z701,Z2170,Z3830,Z701⟩,⟨(R u82 Z1012 82),(R u63 (R u48 Z2388 48) 63),Z3971,(R u82 Z1012 82)⟩⟩,⟨⟨(R u23 Z314 23),(R u95 Z1485 95),Z2947,(R u23 Z314 23)⟩,⟨Z554,(R Z1903 u97 97),Z3560,Z554⟩,⟨(R Z749 u31 31),Z2223,Z3884,(R Z749 u31 31)⟩,⟨(R u82 Z1114 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4048,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1248,Z2690,Z4113⟩,⟨(R Z403 u104 104),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z3071,(R Z403 u104 104)⟩,⟨Z622,(R u48 (R u40 Z2019 40) 48),Z3718,Z622⟩,⟨(R u48 Z795 48),(R Z2302 u61 61),Z3924,(R u48 Z795 48)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1323 82),(R Z2751 u125 125),(R u50 Z4145 50)⟩,⟨Z489,Z1791,(R (R Z3225 u125 125) u128 128),Z489⟩,⟨Z654,(R Z2114 u97 97),Z3764,Z654⟩,⟨(R (R Z941 u17 17) u20 20),Z2362,Z3951,(R (R Z941 u17 17) u20 20)⟩⟩,⟨⟨Z276,(R u32 (R u28 Z1413 28) 32),(R (R (R (R Z2881 u52 52) u54 54) u55 55) u64 64),Z4167⟩,⟨Z531,Z1881,Z3463,Z531⟩,⟨Z710,(R Z2193 u59 59),Z3854,Z710⟩,⟨(R (R Z1048 u17 17) u22 22),(R u63 Z2396 63),Z3977,(R (R Z1048 u17 17) u22 22)⟩⟩,⟨⟨Z330,(R u32 Z1503 32),(R (R Z2960 u123 123) u125 125),Z330⟩,⟨Z559,(R u98 Z1938 98),Z3589,Z559⟩,⟨(R u95 Z758 95),Z2252,Z3896,(R u95 Z758 95)⟩,⟨Z1126,(R (R (R (R Z2615 u49 49) u52 52) u55 55) u59 59),Z4055,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1267,(R Z2696 u114 114),Z4120⟩,⟨(R u1 Z423 1),(R u98 Z1736 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u1 Z423 1)⟩,⟨Z632,Z2076,Z3733,Z632⟩,⟨Z805,(R (R Z2323 u111 111) u125 125),(R u50 Z3932 50),Z805⟩⟩,⟨⟨(R u65 Z221 65),(R Z1337 u92 92),Z2783,Z4153⟩,⟨Z498,(R Z1796 u97 97),Z3319,Z498⟩,⟨Z664,(R u98 Z2151 98),Z3789,Z664⟩,⟨Z963,Z2374,Z3957,Z963⟩⟩,⟨⟨Z283,(R (R Z1470 u31 31) u61 61),(R (R (R Z2910 u104 104) u119 119) u128 128),Z283⟩,⟨Z541,Z1888,Z3500,Z541⟩,⟨Z720,Z2200,Z3873,Z720⟩,⟨Z1069,(R u63 Z2402 63),Z4034,Z1069⟩⟩,⟨⟨Z341,Z1532,Z2994,Z341⟩,⟨Z593,(R Z1955 u104 104),Z3596,Z593⟩,⟨(R Z772 u111 111),Z2259,Z3906,(R Z772 u111 111)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2623,Z4061,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1277,(R (R (R (R Z2721 u49 49) u54 54) u55 55) u61 61),(R u50 Z4125 50)⟩,⟨(R u65 Z443 65),Z1763,(R (R (R (R Z3198 u54 54) u58 58) u61 61) u64 64),(R u65 Z443 65)⟩,⟨Z645,Z2096,Z3741,Z645⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z2328 u111 111) u125 125),Z3937,(R (R Z827 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R u28 Z1349 28),Z2793,Z4158⟩,⟨Z518,(R u98 Z1839 98),Z3335,Z518⟩,⟨Z669,(R u98 Z2158 98),Z3803,Z669⟩,⟨(R u82 Z999 82),(R Z2378 u112 112),Z3964,(R u82 Z999 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1475 95),(R (R (R (R Z2934 u49 49) u58 58) u59 59) u61 61),(R Z296 u66 66)⟩,⟨Z546,Z1898,Z3539,Z546⟩,⟨Z724,(R Z2218 u111 111),Z3880,Z724⟩,⟨(R u82 Z1103 82),(R u48 (R u40 Z2450 40) 48),(R u50 Z4042 50),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z352 u87 87),Z1536,Z3001,(R Z352 u87 87)⟩,⟨(R Z612 u92 92),(R u40 Z1965 40),Z3617,(R Z612 u92 92)⟩,⟨(R u32 Z783 32),(R Z2271 u112 112),Z3912,(R u32 Z783 32)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z2644 u123 123),Z4103,(R u32 (R u23 Z1191 23) 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
