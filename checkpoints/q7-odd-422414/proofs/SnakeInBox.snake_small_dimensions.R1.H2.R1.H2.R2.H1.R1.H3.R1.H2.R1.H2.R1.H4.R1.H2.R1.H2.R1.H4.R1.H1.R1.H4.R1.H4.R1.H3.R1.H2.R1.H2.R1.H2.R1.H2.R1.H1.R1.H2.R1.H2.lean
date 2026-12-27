import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 90119) (lf 1417261) (lf 14564368595) (lf 3309861)) (node (lf 113810124955787) (lf 16443154611) (lf 119860996178076) (lf 86871887822876)) (node (lf 101715094462601) (lf 576496490189815840) (lf 4501501008774590709802) (lf 119859250413626)) (node (lf 4362346525) (lf 1679563) (lf 134156727894194) (lf 4362346525))) (node (node (lf 11208351879) (lf 15906218125) (lf 119311441649815) (lf 3162467)) (node (lf 7674566190327676371080) (lf 35737953558553) (lf 576512435256164384) (lf 102265185058846)) (node (lf 120407060603027) (lf 127007486189767) (lf 132507057873069) (lf 13825065027)) (node (lf 1400995) (lf 114912858267791) (lf 576527280542384216) (lf 1400995))) (node (node (lf 1138699) (lf 7583703057) (lf 5973286937) (lf 3187075)) (node (lf 14161436819) (lf 67624059232299) (lf 495453140528185382) (lf 1335360)) (node (lf 88521223397525) (lf 7047159881) (lf 909391) (lf 119861129461846)) (node (lf 126455112851618) (lf 132505178595533) (lf 8255266907) (lf 126455112851618))) (node (node (lf 112710479126669) (lf 102816485367955) (lf 549490837693284426) (lf 136349106503696)) (node (lf 47832447049751) (lf 35738221912093) (lf 136904835915977) (lf 12482723894)) (node (lf 10671579279) (lf 129206509478091) (lf 1085497268139327664) (lf 16643981413)) (node (lf 15637881001) (lf 118211795902611) (lf 8658034801) (lf 15637881001)))) (node (node (node (lf 1204359) (lf 4094042157) (lf 1777877) (lf 3244331)) (node (lf 927828394321764490) (lf 16443220149) (lf 778271) (lf 10469507100)) (node (lf 7969822186296669536392) (lf 811075) (lf 129207851638955) (lf 133053390143546)) (node (lf 4362346513) (lf 15906513101) (lf 13724904574675183108148) (lf 4362346513))) (node (node (lf 13356032135) (lf 7449485351) (lf 118761685926038) (lf 3228009)) (node (lf 7674638256168252833928) (lf 66524279136281) (lf 106994141370980030466244642) (lf 117658348077086)) (node (lf 102815008776339) (lf 127007083520135) (lf 16175177901) (lf 15704342595)) (node (lf 1384611) (lf 114363102478478) (lf 136905641238745) (lf 1384611))) (node (node (lf 13624254603) (lf 132503030833297) (lf 136903762043081) (lf 86871082516496)) (node (lf 117108257235091) (lf 12685107379) (lf 127558852821158) (lf 14362632278)) (node (lf 103914386186381) (lf 13490512009) (lf 62129454063665) (lf 131955757547606)) (node (lf 3825541159) (lf 132505178595473) (lf 2007277) (lf 3825541159))) (node (node (lf 1140973575) (lf 1089973376486105250) (lf 14698569931) (lf 10200989720)) (node (lf 118208171548823) (lf 103916399599773) (lf 136905372803241) (lf 14362001462)) (node (lf 18144022470681) (lf 120410416439435) (lf 64329148424243) (lf 136354877866086)) (node (lf 3959791659) (lf 133605361377491) (lf 8657969217) (lf 3959791659)))) (node (node (node (lf 1335443) (lf 12684992683) (lf 16443416725) (lf 3277117)) (node (lf 97316511015053) (lf 30790016974870) (lf 6376054863) (lf 126454307012636)) (node (lf 50029859676187) (lf 1745097) (lf 129758144315562) (lf 14362001472)) (node (lf 88521223381137) (lf 15906480269) (lf 16443662549) (lf 88521223381137))) (node (node (lf 92919001325703) (lf 60476361064462) (lf 1777753) (lf 3244397)) (node (lf 10403094675) (lf 136901614280857) (lf 133056612294818) (lf 128653464518686)) (node (lf 120409073901723) (lf 127008023044231) (lf 7584211047) (lf 117661569302606)) (node (lf 1482921) (lf 5436465229) (lf 136905574121656) (lf 1482921))) (node (node (lf 11476885643) (lf 131953275011216) (lf 136903761928345) (lf 9664200720)) (node (lf 1237015) (lf 12550824107) (lf 1908841) (lf 15704342563)) (node (lf 12684861589) (lf 15638143177) (lf 4722875450107657584688) (lf 126458467762266)) (node (lf 11879653543) (lf 941365585509941392) (lf 16376496316) (lf 11879653543))) (node (node (lf 2080497675) (lf 4094074931) (lf 120410617757850) (lf 113259898847256)) (node (lf 711652314142883974) (lf 12684992669) (lf 1080992019110232232) (lf 15704342582)) (node (lf 2214846489) (lf 981897982156300426) (lf 549502933931933778) (lf 133057014022256)) (node (lf 90068884532266470469812234) (lf 1089990970954121427) (lf 3285391) (lf 90068884532266470469812234)))) (node (node (node (lf 10134560903) (lf 11879686285) (lf 423386749323493398) (lf 3342661)) (node (lf 114909770817679) (lf 35737953558581) (lf 70375053131856) (lf 136349911810076)) (node (lf 87421711769747) (lf 47834058006599) (lf 13429720636300764741676) (lf 15704342592)) (node (lf 352291) (lf 4058707078566841466894) (lf 16443416757) (lf 352291))) (node (node (lf 110512261177481) (lf 7583703085) (lf 5973401625) (lf 3277173)) (node (lf 12013723795) (lf 136351858458776) (lf 958565) (lf 442403)) (node (lf 8043492070650799079562) (lf 1646665) (lf 7449960527) (lf 128656685744206)) (node (lf 6912663591) (lf 62127843434513) (lf 1121530463204868280) (lf 6912663591))) (node (node (lf 86321394720907) (lf 63225878470707) (lf 1117012018962432152) (lf 126453501706256)) (node (lf 30238650327059) (lf 1548349) (lf 108807751488355205353373736) (lf 16241279011)) (node (lf 10805829787) (lf 1663051) (lf 132506990739664) (lf 136354072559706)) (node (lf 12416589993) (lf 63228026183699) (lf 1007727) (lf 12416589993))) (node (node (lf 113809185431691) (lf 7852236853) (lf 14698520733) (lf 128653061865496)) (node (lf 48932092911641) (lf 35738222010417) (lf 67627280851019) (lf 12482773050)) (node (lf 35736342732825) (lf 5436448843) (lf 134706483716307) (lf 35736342732825)) (node (lf 129205167022219) (lf 1089990970954113170) (lf 3178789) (lf 129205167022219))))) (node (node (node (node (lf 155659) (lf 3288703019) (lf 1745107) (lf 3326245)) (node (lf 113810124955783) (lf 12685090997) (lf 778331) (lf 10940022812)) (node (lf 6789122479188201341064) (lf 581699) (lf 130307900334283) (lf 126456320278586)) (node (lf 35736342700049) (lf 15906480331) (lf 134156727763122) (lf 35736342700049))) (node (node (lf 13355835527) (lf 8707709976289488486540) (lf 118211661586583) (lf 3228003)) (node (lf 7674638247921714299016) (lf 66524816023607) (lf 70374650413088) (lf 10603724830)) (node (lf 102814874558603) (lf 113812943986823) (lf 15906726093) (lf 14362001475)) (node (lf 1466531) (lf 113813078204559) (lf 576527280542384184) (lf 1466531))) (node (node (lf 2885804043) (lf 35737416572945) (lf 8120901657) (lf 3219847)) (node (lf 7748434236364146507923) (lf 549472143847866394) (lf 495452590436827174) (lf 13825064995)) (node (lf 10805813403) (lf 14027399367) (lf 1974385) (lf 14362124374)) (node (lf 126455045701766) (lf 114912858316945) (lf 8255266875) (lf 126455045701766))) (node (node (lf 918828892453707914) (lf 133603213615283) (lf 549490837693284378) (lf 85772107743256)) (node (lf 87421443301523) (lf 11658617006051033448476) (lf 136904835915945) (lf 524342)) (node (lf 10671546511) (lf 113813212455051) (lf 1990771) (lf 128658296356966)) (node (lf 15637749897) (lf 133605361361107) (lf 1056889) (lf 15637749897)))) (node (node (node (lf 1335431) (lf 3288702989) (lf 16443449557) (lf 3309867)) (node (lf 927828394321764486) (lf 16443154581) (lf 6376087639) (lf 113260167282716)) (node (lf 7969822190145161576584) (lf 696393) (lf 129758144512202) (lf 136351925076026)) (node (lf 88521357631641) (lf 14027432077) (lf 16712114419) (lf 88521357631641))) (node (node (lf 7305658333200028598407) (lf 7449436199) (lf 972895731106496662) (lf 3309929)) (node (lf 1204243) (lf 66524816023605) (lf 133606435250403) (lf 119857371365406)) (node (lf 120407194820755) (lf 127008023109831) (lf 132507057627309) (lf 16107044931)) (node (lf 1417379) (lf 114363102445710) (lf 136905641238713) (lf 1417379))) (node (node (lf 10403045515) (lf 132503030800529) (lf 119311441666201) (lf 10939924496)) (node (lf 99516339658901) (lf 12685107371) (lf 1044962122311188646) (lf 14630469667)) (node (lf 10537361549) (lf 14564335817) (lf 4722875450107926216784) (lf 133055269191766)) (node (lf 3825606697) (lf 132505178579089) (lf 16443613373) (lf 3825606697))) (node (node (lf 2080514063) (lf 1089970077883973778) (lf 14698569883) (lf 102264782405656)) (node (lf 118207768879239) (lf 12685107373) (lf 132506789159081) (lf 14630469686)) (node (lf 35736342749213) (lf 129206509461643) (lf 67627683438643) (lf 131957099724906)) (node (lf 58827831877675) (lf 120410953375891) (lf 1056833) (lf 58827831877675)))) (node (node (node (lf 89070240874630) (lf 11611234445) (lf 1761367) (lf 3350935)) (node (lf 88520417992841) (lf 30790016876566) (lf 6376054815) (lf 128653330300956)) (node (lf 50031738724379) (lf 1745101) (lf 1062978719843958954) (lf 14630469696)) (node (lf 88521290514584) (lf 1695823) (lf 16443662517) (lf 88521290514584))) (node (node (lf 110511187370119) (lf 60475958411278) (lf 5973401685) (lf 3342701)) (node (lf 12013707411) (lf 136901614182553) (lf 827491) (lf 131951999451166)) (node (lf 120409073868947) (lf 963883583378350214) (lf 7584211023) (lf 119860592590926)) (node (lf 1482925) (lf 5436465225) (lf 136905573990584) (lf 1482925))) (node (node (lf 13624369291) (lf 131953274978448) (lf 1117012018962530504) (lf 113259361976336)) (node (lf 30238650343447) (lf 12550824091) (lf 66528037642343) (lf 15704809578)) (node (lf 12684861581) (lf 14564270217) (lf 132507057856721) (lf 128657491050586)) (node (lf 12416524455) (lf 1080978823225868432) (lf 1056891) (lf 12416524455))) (node (node (lf 2080497671) (lf 7852171315) (lf 1794261) (lf 117657945423896)) (node (lf 963853893275631750) (lf 851282596235411612) (lf 1117020816129196200) (lf 16107044918)) (node (lf 35736342749201) (lf 1053955576194228362) (lf 549502933931933746) (lf 136355548954736)) (node (lf 102815948431499) (lf 981902380739747986) (lf 3293443) (lf 102815948431499)))) (node (node (node (lf 11208302727) (lf 15906250925) (lf 423386199232135190) (lf 3342667)) (node (lf 97317584773257) (lf 31339772813337) (lf 51682952740896) (lf 10603487262)) (node (lf 87421711769739) (lf 56630687948871) (lf 13429734148748914294828) (lf 16107044928)) (node (lf 417827) (lf 4058707078016750108686) (lf 1117027414004367540) (lf 417827))) (node (node (lf 110512261243017) (lf 4362477609) (lf 66526426882121) (lf 3342709)) (node (lf 14161207443) (lf 136351858360472) (lf 1892455) (lf 1335350)) (node (lf 1286173) (lf 7047028807) (lf 909419) (lf 131955220676686)) (node (lf 88859811120682653817520134) (lf 7583965261) (lf 8255332459) (lf 88859811120682653817520134))) (node (node (lf 112709673787531) (lf 63225610002451) (lf 1117012018828214424) (lf 128652524994576)) (node (lf 47830836371475) (lf 35738222026797) (lf 136905372803303) (lf 16241680498)) (node (lf 10805829783) (lf 58829979639883) (lf 132506990739632) (lf 15704342629)) (node (lf 11879653513) (lf 102158438002440724053245970) (lf 1007711) (lf 11879653513))) (node (node (lf 87420906365063) (lf 12416622771) (lf 1794205) (lf 131951596797976)) (node (lf 84122774184073) (lf 576496490458316848) (lf 67627280850987) (lf 12482797626)) (node (lf 2214830105) (lf 7315529805) (lf 134706483716275) (lf 2214830105)) (node (lf 837764100167843978) (lf 5973385299) (lf 3195173) (lf 837764100167843978))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094009387) (lf 16443416787) (lf 3162407)) (node (lf 711647915559436422) (lf 12416622741) (lf 778327) (lf 10469425180)) (node (lf 7969714099905612644488) (lf 614467) (lf 130307900334251) (lf 128655343566906)) (node (lf 2214797329) (lf 13758980237) (lf 133605831098546) (lf 2214797329))) (node (node (lf 11208417415) (lf 7449485355) (lf 118761685926086) (lf 3342691)) (node (lf 7674638256168252850316) (lf 31339772715033) (lf 1859683) (lf 10603749406)) (node (lf 120407060603019) (lf 127008023060679) (lf 15906726061) (lf 14630469699)) (node (lf 1859747) (lf 114363102478534) (lf 576527280542253112) (lf 1859747))) (node (node (lf 9597722763) (lf 62126769446953) (lf 136903762043093) (lf 83572547584016)) (node (lf 86321931657363) (lf 549472143847800858) (lf 128108608643271) (lf 13825761358)) (node (lf 86322065875085) (lf 14564270279) (lf 62129856913489) (lf 126458199326806)) (node (lf 1384489) (lf 132505178595529) (lf 8255135803) (lf 1384489))) (node (node (lf 1171471) (lf 133603213598867) (lf 549490837693218842) (lf 86871619387416)) (node (lf 118207768879251) (lf 103916399665309) (lf 128108608430249) (lf 548918)) (node (lf 720663361889681550) (lf 129207314784459) (lf 67627817787443) (lf 131956831289446)) (node (lf 8560118009301034123400) (lf 120410819158163) (lf 8658034753) (lf 8560118009301034123400)))) (node (node (node (lf 1204363) (lf 7315365933) (lf 2007253) (lf 3162419)) (node (lf 927828394254614662) (lf 9002857885867424759956) (lf 6376087631) (lf 117658213859356)) (node (lf 7969822190145161560200) (lf 11953940565911115726914) (lf 129758144512170) (lf 548928)) (node (lf 88521357631633) (lf 1941709) (lf 136905641320661) (lf 88521357631633))) (node (node (lf 84122371432583) (lf 60476361097254) (lf 118761685827734) (lf 3342697)) (node (lf 3422740499) (lf 66524816023593) (lf 128658297348258) (lf 10604027934)) (node (lf 102815008776331) (lf 118211393151111) (lf 1080994218401956012) (lf 16241279043)) (node (lf 1482915) (lf 113813011087502) (lf 136905641107641) (lf 1482915))) (node (node (lf 11476787339) (lf 97318323159184) (lf 136903762043033) (lf 9664118800)) (node (lf 117108525703317) (lf 12685107355) (lf 127558852591782) (lf 14631067738)) (node (lf 12684894365) (lf 15638077641) (lf 4722875450107926216752) (lf 136353804124246)) (node (lf 7046832169) (lf 132505178546321) (lf 2007229) (lf 7046832169))) (node (node (lf 43432789811215) (lf 1482805) (lf 14698504347) (lf 10201071640)) (node (lf 118208171532435) (lf 12685107357) (lf 136904835670185) (lf 827446)) (node (lf 2214846493) (lf 129207314768011) (lf 67627683307571) (lf 133056611369066)) (node (lf 7181131819) (lf 133605092909203) (lf 3162371) (lf 7181131819)))) (node (node (node (lf 1543626759) (lf 15906218155) (lf 423386749323591750) (lf 3178821)) (node (lf 97316511015049) (lf 30239925518358) (lf 6375989279) (lf 131951865233436)) (node (lf 50029859659795) (lf 14228750536) (lf 129207784521898) (lf 827456)) (node (lf 88521290514576) (lf 4058707078566841499718) (lf 16712114389) (lf 88521290514576))) (node (node (lf 92919001391241) (lf 1450033) (lf 5973401673) (lf 3285391)) (node (lf 14161191059) (lf 101716906541208) (lf 860261) (lf 133051511095326)) (node (lf 120409073868939) (lf 1035941177416278150) (lf 925807) (lf 13825253454)) (node (lf 98967590600866) (lf 7583965263) (lf 1121530463204868280) (lf 98967590600866))) (node (node (lf 13624500363) (lf 1466419) (lf 977398781112287384) (lf 117657408552976)) (node (lf 47830836387863) (lf 12550758555) (lf 108807456308923179341512744) (lf 16107044899)) (node (lf 6936696433977169445004) (lf 15638012041) (lf 132507057856689) (lf 131956025983066)) (node (lf 11342766217) (lf 1728595) (lf 1056879) (lf 11342766217))) (node (node (lf 5301854223) (lf 4094107701) (lf 14698586269) (lf 119856968712216)) (node (lf 963857191810515078) (lf 1532063) (lf 1117024664621220008) (lf 16241279030)) (node (lf 2214846481) (lf 1053962173263995018) (lf 549502933931802674) (lf 136355683172466)) (node (lf 129205167038635) (lf 1089988771796639890) (lf 3326211) (lf 129205167038635)))) (node (node (node (lf 13355786375) (lf 12684992653) (lf 119311441748167) (lf 3162451)) (node (lf 114910844690577) (lf 66524279136309) (lf 70375053131808) (lf 10940039198)) (node (lf 120407194837147) (lf 56630151012359) (lf 16175177963) (lf 16241279040)) (node (lf 811043) (lf 114912858300615) (lf 2039929) (lf 811043))) (node (node (lf 900812294115631238) (lf 4362477585) (lf 66526426882073) (lf 3252619)) (node (lf 12013756563) (lf 1531963) (lf 495453140528414790) (lf 12483584058)) (node (lf 270233571774644244) (lf 5973352521) (lf 7449927759) (lf 133054732320846)) (node (lf 127004935774343) (lf 5436448785) (lf 8255332443) (lf 127004935774343))) (node (node (lf 112710479093899) (lf 63225878437907) (lf 1794139) (lf 131951059927056)) (node (lf 30238650327047) (lf 35738222026781) (lf 132506789404873) (lf 16643981347)) (node (lf 10805829775) (lf 99740291233316286277107722) (lf 132506990543024) (lf 16107044965)) (node (lf 15637815465) (lf 120410953392339) (lf 909407) (lf 15637815465))) (node (node (lf 113809185431687) (lf 12685058227) (lf 1745053) (lf 133051108442136)) (node (lf 101715094462613) (lf 576496490458316832) (lf 4501501009324950700106) (lf 113262180548666)) (node (lf 35736342732817) (lf 5436448781) (lf 133605898215603) (lf 35736342732817)) (node (lf 1053944578930204834) (lf 7852466261) (lf 3227941) (lf 1053944578930204834))))) (node (node (node (node (lf 1138823) (lf 7315234859) (lf 14295916693) (lf 3162411)) (node (lf 927820697673220230) (lf 16443187381) (lf 778319) (lf 102265050841116)) (node (lf 7969822190145161576596) (lf 680003) (lf 130307900137643) (lf 131953878499386)) (node (lf 4362346521) (lf 1712333) (lf 2007157) (lf 4362346521))) (node (node (lf 13355901063) (lf 3288653839) (lf 972895731106496662) (lf 3211625)) (node (lf 7674638256168252850312) (lf 66524279136297) (lf 63229100089443) (lf 113260301500446)) (node (lf 120409073885339) (lf 118210990497927) (lf 16175177933) (lf 15435874371)) (node (lf 10773348927599370633250) (lf 936862535504150670) (lf 576527279736946744) (lf 10773348927599370633250))) (node (node (lf 11476770955) (lf 62126769446929) (lf 119311441764505) (lf 85771570872336)) (node (lf 99516071190675) (lf 549471593488007194) (lf 127558852821190) (lf 14362001443)) (node (lf 10537361557) (lf 15638012103) (lf 62129856716849) (lf 128657222615126)) (node (lf 3288670247) (lf 114912858284177) (lf 13946292525157864652858) (lf 3288670247))) (node (node (lf 1140973579) (lf 837768498751226002) (lf 4501428942383386017818) (lf 10939990040)) (node (lf 87421443301511) (lf 12685107381) (lf 136905372803273) (lf 13825065014)) (node (lf 1318945) (lf 129207314800843) (lf 64329148555315) (lf 133056342933606)) (node (lf 1400875) (lf 133604958691475) (lf 1056881) (lf 1400875)))) (node (node (node (lf 1335435) (lf 11879686315) (lf 1745045) (lf 3277107)) (node (lf 79724190736521) (lf 30790016974886) (lf 6376087583) (lf 119857237147676)) (node (lf 1269787) (lf 1679561) (lf 1062978719843958954) (lf 13825065024)) (node (lf 88521357598865) (lf 1679501) (lf 136905641320629) (lf 88521357598865))) (node (node (lf 110510650499207) (lf 60476361097230) (lf 118211594469526) (lf 3178861)) (node (lf 10134659219) (lf 66524816023577) (lf 133056343859362) (lf 126454441230366)) (node (lf 120407194820747) (lf 127007486173319) (lf 7584211051) (lf 16643981379)) (node (lf 1417385) (lf 1712209) (lf 136905574121688) (lf 1417385))) (node (node (lf 13624270987) (lf 131953275011240) (lf 136903762026649) (lf 102264245534736)) (node (lf 954862087519248530) (lf 103916399648939) (lf 127008761233574) (lf 15436374118)) (node (lf 10537312397) (lf 14027399305) (lf 4722875450107926020144) (lf 14630559834)) (node (lf 7046897705) (lf 1080978823360118984) (lf 1941693) (lf 7046897705))) (node (node (lf 5301739535) (lf 3825639475) (lf 120410684874907) (lf 10201096216)) (node (lf 118208171532423) (lf 12685058205) (lf 1117024664621465768) (lf 15435874358)) (node (lf 35736342749209) (lf 1053962173398221003) (lf 63228563054643) (lf 136355146301546)) (node (lf 58827831861259) (lf 133605361344659) (lf 3187075) (lf 58827831861259)))) (node (node (node (lf 9597689991) (lf 12685025453) (lf 423386749323591702) (lf 3293509)) (node (lf 97317584773263) (lf 1515577) (lf 6376005665) (lf 133051376877596)) (node (lf 50031738740763) (lf 1630279) (lf 1941613) (lf 15435874368)) (node (lf 319523) (lf 4058707078566841499662) (lf 16712114357) (lf 319523))) (node (node (lf 110511187435657) (lf 4362477613) (lf 8120901719) (lf 3178869)) (node (lf 10403111059) (lf 136351858458792) (lf 893029) (lf 136350046027806)) (node (lf 6862900449933387776138) (lf 1035945575462789254) (lf 7449960551) (lf 126457662455886)) (node (lf 1368103) (lf 5436465169) (lf 136904768684216) (lf 1368103))) (node (node (lf 7453250302387237781643) (lf 63225610018867) (lf 1117012018962530456) (lf 119856431841296)) (node (lf 47832447000599) (lf 846779546229620890) (lf 108807751456828358694338600) (lf 16107462768)) (node (lf 1302559) (lf 8560262142083443769480) (lf 132506789224625) (lf 133055537627226)) (node (lf 15637749927) (lf 63228026216531) (lf 1056863) (lf 15637749927))) (node (node (lf 87420906365067) (lf 3825639445) (lf 1794253) (lf 126454038577176)) (node (lf 1253401) (lf 1523870) (lf 1925227) (lf 16643981366)) (node (lf 4362346527) (lf 1679437) (lf 549502383035138098) (lf 4362346527)) (node (lf 129204227498123) (lf 1089990970819895442) (lf 3350935) (lf 129204227498123)))) (node (node (node (lf 10134610055) (lf 15906349229) (lf 119311441748119) (lf 3318163)) (node (lf 6493974569610265067656) (lf 35737953558569) (lf 70375053066272) (lf 10603642910)) (node (lf 102814874558611) (lf 118211393167559) (lf 132507057873101) (lf 16643981376)) (node (lf 1368227) (lf 114912858300559) (lf 66527500640313) (lf 1368227))) (node (node (lf 900812294652502150) (lf 7583834161) (lf 5973385241) (lf 3162491)) (node (lf 14161240211) (lf 67624059232307) (lf 495453140528414758) (lf 524323)) (node (lf 270233571774644236) (lf 7047094345) (lf 909415) (lf 136353267253326)) (node (lf 92370185240710) (lf 7583965201) (lf 8255332411) (lf 92370185240710))) (node (node (lf 95118293082253) (lf 92487031319405306755432466) (lf 67626072694859) (lf 133050571571216)) (node (lf 47830836371463) (lf 35738221977629) (lf 132506789404841) (lf 16644333688)) (node (lf 10671579287) (lf 120410416455883) (lf 132506722107568) (lf 16241279077)) (node (lf 12416524425) (lf 133605092925651) (lf 70376932360286) (lf 12416524425))) (node (node (lf 113810124972175) (lf 12148170901) (lf 1679517) (lf 136349643374616)) (node (lf 101715631349911) (lf 576496490458251296) (lf 4501501009324950700074) (lf 117660227125306)) (node (lf 2214830097) (lf 14027432139) (lf 134156727894226) (lf 2214830097)) (node (lf 1053936882281627786) (lf 5973385237) (lf 3260709) (lf 1053936882281627786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19423bbc3e90849 0xe523bcc241047e 0xe561da8533090e 0x1dee29885330e6d) (w 0x1df60cb819d097d 0xea23bfc34b0629 0x15423c0c3ad0686 0x14d43b247838ef2)) (q (w 0x1ac11747858a7e 0x1e2611e83008f0f 0xbfa3c5c1b90985 0x110c33d478d85ba) (w 0x134042478f8ee6 0x1e4e1e183a88f23 0x116a3cac2a30b45 0x12ac26347978696))) (q (q (w 0x1e6e22583148f33 0x5dc3cec4890941 0x1e862e285de8f3f 0x1e8e35983bf0c91) (w 0x13d23d2c2a3051d 0x7c1d547a783ae 0x1eae1bf877e8f53 0xd8c00947ad8756)) (q (w 0x1ebe18f832d062a 0x1ec61e183c70629 0x18c23d9c3630629 0x146628c85fd0c7a) (w 0xc02318c1b90459 0xb7434a47b5847e 0x1ee63d883a48f6f 0x1c023ddc0eb0859)))) (q (q (q (w 0x1d923dec5c10b86 0x1d023dfc52f0a6e 0xeb23e0c483090a 0x134c3c147ad8f5a) (w 0x120c24486aa8f07 0x1f160f6822e8f87 0x167c2a847c78d42 0x4a3e4c3010942)) (q (w 0x1d423e5c1a304ca 0x18323e6c7410656 0x8fc116460d8c82 0xd0c1a5842c8f9f) (w 0x1f4e26984c08fa3 0xc523eac4d30b4d 0x1f5e1a183350782 0x17423ecc27b04cd))) (q (q (w 0x15623edc211042a 0x147428847dd8a3a 0x1f8620087aa8fbf 0x160a3f1c44d0b6d) (w 0x147428547e58b16 0x1fa636480128fcf 0x127a3f5c5eb0d45 0x122c35547ed8912)) (q (w 0x48409280128fdf 0x1fce2f586f88fe3 0x1c023fac5eb0e25 0x4a3f8c6bd0fe2) (w 0x47c09186cd8d9a 0x4a3f8c7f1024e 0x1af400947f78d82 0x1fe619583a48d7b))))) (q (q (q (q (w 0x1e6a3fdc3690e1d 0x204399479b888e 0x20400947fd8d9a 0x121c24286c90e62) (w 0x200624287108fff 0x200e095812f0025 0x1d3235dc6bb0025 0x201638886e90546)) (q (w 0x1bda403c4770629 0x16ca404c6e9086e 0x17c4307480b889a 0x6d22f8c5ff04be) (w 0x1854186460f8d92 0x1acc29986a68d93 0x69c2fb8602901b 0xc3413b86190bef))) (q (q (w 0x180e2c585b284ef 0x1bfa407c4230759 0x2043fb4811890a 0x205629385589027) (w 0x69a409c8130e1d 0x162c2c045198a32 0x2066255850c902f 0x118a40dc485093d)) (q (w 0x162c2d7481d87ae 0x17842f4871e903f 0x1d2426d87449043 0x2096293855c9047) (w 0x209e2f585e30e3d 0xeac1d2804f0109 0x1c142e287529053 0x1fbc35447bd8f7a)))) (q (q (q (w 0x124c24787408fdf 0xf5c3a8448f8fde 0xb7438447ef8ece 0x1504387482b8d2e) (w 0x103c0a380ce905b 0x1b14009482f8162 0x121424486a88d8b 0x1ad425386b09063)) (q (w 0x20d613f80ce9067 0x10a241bc4890d39 0x157a41cc44707c2 0x13ca41dc1d103ae) (w 0x20f62ae855b069a 0x20fe29b85310ed5 0x21061a583510abd 0x210e29a853b0ed5))) (q (q (w 0x211602985110961 0x211e1e284dd06ad 0x2126108821f0a21 0x212e188831307a5) (w 0xeaa426c0d70525 0x6c415c484f865e 0x175c3c442b98576 0x214621e85a48577)) (q (w 0x27a429c2590585 0xada42ac047009a 0x93242bc1af0366 0x74c0e0485983b2) (w 0x2176196802a90b7 0x1c4c03f82bb0cad 0x217e24384830e66 0x218637581b90ea1)))))) (q (q (q (q (q (w 0x15c2431c1890575 0x110c2d2486587aa 0x21a612c857290cf 0xd5a435c32d0759) (w 0x9042a7486d83c2 0x3b4009486f877e 0xebc1d5487181de 0x21d60f3823290e7)) (q (w 0x142fc86410bd9 0x34c1494877834e 0x21ee1a9803c90f3 0x21f63b782a30e31) (w 0x21fe2ee823d045d 0x17b62f785ed0009 0x153a2f7c343066d 0xaa44334881877e))) (q (q (w 0x220e01383aa90cf 0xea2442c2a10525 0xa422f7c3ad0bde 0xb6417e488784aa) (w 0x222e11a83009113 0x223615082a30cfd 0x1cf20e0c19f0381 0x121c373488f890e)) (q (w 0x224e243873e9123 0x225624184870e65 0x169244bc1b90525 0xf1418a48998552) (w 0x22760dc82329137 0x227e40082a10ce5 0x1452257c1a5095d 0xeb2450c05100a6)))) (q (q (q (w 0x13c28a48a386ce 0x121439848a5809a 0x22a61518300914f 0x1432455c2a310c5) (w 0x122435348ad8a3a 0x1f0c1b388af890e 0x22ce16e82fc9163 0x96414748b58bae)) (q (w 0x134c11f8550916f 0x22ee24486649173 0x8ba45ec2a30d45 0x122434f48bf80ca) (w 0x230e12c85769183 0x8ba462c5170a9d 0x11cc40348c78482 0x229e24388a69193))) (q (q (w 0x232e09983eb08e1 0x166a41bc8370025 0x6e411848cd8816 0x23460698290919f) (w 0xa4a469c2590521 0xc7c46448d581a2 0x236624486b091af 0x1b1246dc4a70f15)) (q (w 0xf141d548dd890e 0x23860c7865491bf 0x128a471c4dd0ab1 0xb6417f48e5877e) (w 0x20c24187fc91cf 0x1c023fec8950726 0x120c3a848e98906 0x23b6241875291d7))))) (q (q (q (q (w 0x1872477c4870e6d 0x169230ac6150c82 0xd9c238461d8b0e 0x8fc11e865c91e3) (w 0x23d60f6822c91e7 0xeaa47bc2a90e3d 0xc7c21648f98642 0x23f6201831491f7)) (q (w 0xeb247fc3e908e1 0x12c1d449018656 0x241618f83149207 0x241e0128029085d) (w 0x10a4484c4090629 0x11c2485c3870fa2 0x1c4c35189071006 0x200436084830912))) (q (q (w 0x243e18f83a4921b 0x204e38780831025 0xea41d683871209 0x1a8c1f583dd1026) (w 0x121c24487130e1e 0x2436400890d0906 0x70a488c4890d45 0xa440086c10656)) (q (w 0x2456243870e9227 0xd1421449139226 0x244248cc335122f 0x1c4c1f5842f01da) (w 0x4c48988010906 0x246e24187129223 0x1c4a488c6c11221 0x1fee24184870ff6)))) (q (q (q (w 0x10b2488c90d1222 0x200448387e18fc2 0x24440128913121a 0x244401089130756) (w 0x774279490d922a 0xbca488c5590aba 0xcb42174913842e 0x247e1c08374923b)) (q (w 0x1fdc216835310b9 0xf741f587af062a 0x1ebe1af83690d82 0x10bc21483451211) (w 0xd7c48687af10bb 0xc523d7c4870e1e 0x1ebc400490d868a 0xfac40947af9236))) (q (q (w 0x120c24487130d46 0xe8c400842f1243 0x1ebe48a87af0726 0xe1c21787d111f9) (w 0x121c3d7870f074a 0x5741d449159002 0x94c0d782509247 0x94e037822e84a3)) (q (w 0xc7c1c388fd1215 0xea449084709217 0x1a8c19688031216 0x1c4c3d786c10912) (w 0x2454243870f0906 0x20440747af9002 0x1a8c36088710ff6 0x1ebc243870f0912))))))) (q (q (q (q (q (q (w 0x21c43fd812f08e2 0x1ebc36084890d46 0x1ebe0dc84be8d83 0x15323fdc4d10981) (w 0x9ec15a480389a6 0x16cc0f084f0901f 0x175c2a848718b5e 0x10342d749158bba)) (q (w 0x1b06360891a9243 0x200248dc1630755 0x199c00946c18d82 0x6a60d480128ccf) (w 0x8c2400c34d0629 0x6e414a49258482 0x24a62eb8300924f 0x1ce201cc0390629))) (q (q (w 0xefc250492b890e 0x59402983ac925b 0xfa4214492f8102 0x24ce3cd87ba9263) (w 0xf8c49ac40d0afd 0x24e62e982fc926f 0x127249dc3670749 0x176c2e9893d8872)) (q (w 0x13b422485ae927f 0x16bc0f085b29283 0x245e48b842e9287 0x69a4a2c06b0c99) (w 0x9cc2b285f18be2 0xe1c1c780a284e7 0x25262ed8416928f 0x20724a5c38108e1)))) (q (q (q (w 0xd0c266481d8b8a 0x12ac2bf494d869a 0x25462f282fc929f 0xe5a4a9c5e90bbd) (w 0xfa4aac533076a 0x77c4abc01d0692 0x256e26d855e92b3 0x169c11a84d10abd)) (q (w 0x11924aec2af0602 0x257e2e0835b0222 0x169a4b0c35b0a01 0x10624b1c4d30886) (w 0xdc24b2c0d50872 0xfa4b3c31507ba 0x25a605480a5002e 0x20a24b5c32b085d))) (q (q (w 0x240a4b6c3ab0042 0x15042ef490380a6 0x25c6291850a92df 0x1fc1d5497386c2) (w 0x25de1da854a92eb 0xe5a4bcc0d70831 0x12724bdc06d076e 0xc6c20c497d8886)) (q (w 0x186630c830c92ff 0x16ba4c0c3af093d 0x7e43e549838aa6 0xb0e08982c2930b) (w 0x261e21280270851 0x26261d480230749 0x22624c5c1810939 0xcd42124899887a))))) (q (q (q (q (w 0x262419b498d930e 0xed42a7498f874a 0x264e218849c9323 0xc524cac0d50831) (w 0x45c23149978a46 0x25de2f389769333 0xc524cdc31b0829 0xee42a5499d871a)) (q (w 0x268621e8414933f 0x138c26481d30b6d 0x132401483329347 0x1e9c26749a5898e) (w 0x136c2d747a7898e 0x26a601680a0934f 0xc324d5c361131d 0x5e417e46178c2e))) (q (q (w 0x134c2f085a0935b 0x1b60368398935f 0xa42186c6150619 0x4d4238461581c2) (w 0x26ce18d84bc9363 0x1434285805506e1 0x26de268855a936b 0x26e6167821103f5)) (q (w 0x15624ddc32b0849 0xa8418049bd89b6 0x20d60598834937f 0x6fa256c1a50959) (w 0x67c0e141bf833e 0x12c60d284b08387 0x7ea135c1a304d5 0x6840fe41fb8342)))) (q (q (q (w 0x7fe0d081fe83fb 0x99a134c1a304d1 0x68c3ec42678346 0x1ff63fe87c28fb3) (w 0x26e242dc19f10b5 0x12d426a49b98346 0x162625c858889ab 0xd723cfc5eb0f3d)) (q (w 0x6640f8435d860a 0x135e25a84d683e3 0x97a26cc4b509b1 0x12dc28d425f8336) (w 0xf6e18383da8a37 0x12a20ddc1970375 0x1ffc418419d833a 0x1ffe07288388953))) (q (q (w 0x219a41cc321108d 0x179c49648478bc6 0x9ce25c827290cf 0x21123c1c5310f05) (w 0x217c3e14845834a 0x1066242841890bf 0x2592496c5eb0939 0x120c23149658912)) (q (w 0x1b624a806c9383 0x25e24b1c5e312c5 0x17943e449798872 0x23962f388e48f93) (w 0x122f9c5f30009 0x17e40d340058bea 0x17e62fd81a68beb 0x69a2fdc5fd034d)))))) (q (q (q (q (q (w 0x18040d345fd8bfe 0x171e31f85c6834f 0x18122ffc6410c41 0x190430346018c82) (w 0x171e32085c68c0b 0x188a2fcc6430bf1 0x18f431446078c7a 0x17ee31e85fa8c43)) (q (w 0x17ca2fec6350bf9 0x187c30b45f38c3e 0x1630980048c2f 0x4a0cfc19f0025) (w 0x69400941ad835a 0x6860d08012834b 0x4a0d1c1a30025 0x1a7400941ab8356))) (q (q (w 0x187e36780128c27 0x4a311c6db0025 0x1a0c00946298dae 0x18f636f80128c6b) (w 0x4a31fc6d30025 0x2c0da40138c96 0x3e00781b48017 0x672008c0110369)) (q (w 0x25520cec4b30612 0x66c13941b5890e 0x12ce2f0878284e7 0x2112320c5350f9d) (w 0x122c40e464380a2 0x1a0e18b83a48c97 0x68a34ec38111f9 0xea2367c00f0016)))) (q (q (q (w 0x17042ef46d38702 0x1b6e1ad84608daf 0x1b7e1f980c10b01 0x119a3c1c5271221) (w 0x35c20b481d86b6 0x25561af898e908b 0x24d24e1c58b0afd 0x10142c249c58806)) (q (w 0x14e436b49c78b02 0x272e02783749393 0xbf24e6c3ab074a 0x16344d349cf855e) (w 0x274e1ef89ba93a3 0xfca4eac96d0999 0x1340ff49d78176 0x276e445855c93b3))) (q (q (w 0x25424eec5c30bbd 0x16f42ef49df85b2 0x118e089846293c3 0x13c00383370755) (w 0x27964c7837513c7 0x67a4f3c5330bbd 0xabc3ea49e98042 0x15c62c3857093d7)) (q (w 0x26d230bc6170c55 0x189c26a462b8a3a 0xf5c4cd44d58bf2 0x189e25384fc8bf3) (w 0x11824cdc2970601 0x8c21749ed8b7a 0x27c60c0892c93df 0x1322186c30d07b5))))) (q (q (q (q (w 0xd6c31343db836e 0x27d6074842893e7 0x27de23e847f0629 0x18ca4fcc4a50aed) (w 0x2ec1fb46338bee 0xc944fdc42d084a 0x27fe26e84c693fb 0x59c24f4a01864a)) (q (w 0x281625285729407 0x10b2503c325098d 0x12ac5004a09864a 0xd1c1a185589417) (w 0x15741a6855a941b 0x2846074842c941f 0x1eea509c28b0211 0x149c18a47bb8662))) (q (q (w 0x285e255850a942b 0x28662c883df0afd 0x160250dc3250999 0xd942854a1d8b26) (w 0x17dc3164a1f8a3e 0x1f7426e88c88c5b 0x288e19284249443 0x2322512c21103f5)) (q (w 0x49447f4a27864a 0x133c1a384c8824b 0x28ae1da84a09453 0x26d2516c5c90afd) (w 0x28be2558a170702 0x9aa518c3310859 0x28342124a3384fa 0xd2c1a887dc946b)))) (q (q (q (w 0x28e62b28290946f 0x28d628e8a371469 0x28ee2c982630b01 0x28f64da85790ba1) (w 0x28fe1b8800d07e5 0x2906188834313f5 0x12ba4fec31113f9 0x14743ee89b509ba)) (q (w 0x43405780ce9487 0x11d418a40af8216 0x3bc5184a4588f2 0x29261da849e948f) (w 0x13242638029037d 0x1562526c9a31497 0x142a527c51f0796 0x139c18a4a518a3e))) (q (q (w 0x1124222831494a7 0x295e27084c694ab 0x2692503c4e1140d 0xc5252cc4c7068a) (w 0x1dfa52dc451089e 0x6fa3bfc409070e 0x136c5264a5d83a6 0x25c61b28970949b)) (q (w 0x156c52fc1d90b6d 0x932530c51d09d2 0xfbc2c24a63841e 0x299e0c3892c94cb) (w 0x2952534c2490ac1 0xe1c18a4a6b88ee 0x29be27088c894db 0x29c62c782630b05)))))))) (q (q (q (q (q (q (q (w 0x162c2e882ed0901 0x29d629485d094e7 0x3c236fc6df0afd 0xd643414a77800e) (w 0x29e60ee84f08d07 0x263a53dc32b098d 0x232253ec3a5068a 0xd8418a4a7f88a2)) (q (w 0x2a0e10a81fa9503 0x10b2542c4a70979 0x21c23d4c32d0f52 0xc52543c3110b2a) (w 0x165418a4a89880a 0x211621c88449517 0x16ba546c02114b9 0xc7c4fd4a8f8b92))) (q (q (w 0x1341d44a918622 0x2a561b585151527 0x2a5e51b840908a5 0x1f9a54cc8d70749) (w 0xd845284a9b895e 0x2a7601081be94a3 0x30a54fc007037d 0xc4424040c98192)) (q (w 0x2a8e1c089089543 0xea2552c3470749 0x16342bf4aa786d6 0xfbc09984709553) (w 0x1e4e1b087929557 0x136c3fc83830ab1 0xd841d24aad8782 0x226e1e0889a955f)))) (q (q (q (w 0x10a2487c3c5121d 0xc3c4d54ab187da 0x2ace51b89089357 0x174255ac1d90abd) (w 0xeaa55bc55d042e 0x272e19587f91396 0x2ae6187831308a5 0x2aee187831f1399)) (q (w 0x283a55ec27d04cd 0xc5c4394abf8a3a 0x2b0620083f690e7 0xcac21680bb1375) (w 0x2b160e884cc9587 0x2b1e26383510f4d 0x138c564c2b30b6d 0x295e1908a569597))) (q (q (w 0x2522566c3890629 0xc8c1d54acf81c2 0x2b4e1eb841695a3 0x592508c79b1421) (w 0xfb42124ad58232 0x11a42124ad7863e 0xfa418f842495b3 0xd1451b89cc95b7)) (q (w 0x2a3c2ac4add861e 0x16ca570c4e715bf 0x103418a4ae38b2e 0x16c2572c3870ba2) (w 0x1dfc2d74ae78b2e 0x192e089864a95d3 0xc52575c5930ba1 0x3441484815902a))))) (q (q (q (q (w 0x2196432842495db 0x12fa577c3c51191 0x12ac3d34af1894a 0x9405d819e95e7) (w 0x2bde2e086f095eb 0x82c1be83ff04ed 0x4f609f813d0396 0x8ba09fc1190d75)) (q (w 0xe8c238420b83ce 0x1bda13bc3eb085e 0xed43e4437d855e 0x1f26255851487ff) (w 0x2be61d683c306e9 0x2474196846f0759 0x10b420087ac95f7 0x4fa48ec91d065a))) (q (q (w 0x1214250413f8236 0x1d41174afd8872 0x25f64be866895ff 0xbfa580c53b0bbd) (w 0x8ec2fa4b03847e 0x78c2db4b05846e 0x1aea4acc95712b2 0x1bc2583c011001e)) (q (w 0xd443ee8b098a76 0x5d44334b0b8696 0x2c3629a86f290cf 0x2c5834b0b9616) (w 0x2c3e2a086e6960f 0x2c245598381074a 0x102c200857e9623 0x14cc55786e69627)))) (q (q (q (w 0x2c2458886f31212 0x2c4a584c77f1616 0x10041f94b118956 0x2c5e29f86ee962b) (w 0xf0428f84c50ab1 0x2c2458b8b0d14a2 0x114a586cb0b1212 0x1dfc18a838d137a)) (q (w 0x14bc3798b0b0812 0x1bc429b86ef0656 0x114e5878b09161a 0xdd24ebc40113ad) (w 0xc4422c4b0986fe 0x14d42ef445788ae 0x177a585c5e708b3 0x76c4ab4b0d8bd6))) (q (q (w 0x25a258bc0a1014a 0x25a605481e306aa 0x2c6603e80790d75 0x299258dc3510629) (w 0x1602532c6bb0f96 0x157258ec2630b1e 0xd6c2324b1f842e 0x2dc48186ba9643)) (q (w 0x11dc19083149647 0x142c3e88acc964b 0x5fc3404b279276 0x10b43bf89889653) (w 0x2cae4578831065a 0x1092596c8c90f85 0xf1c5964b2f8efe 0x7b427f4b2d915e)))))) (q (q (q (q (q (w 0x22bc54c87c289ff 0xeaa54cc831165a 0xeaa598c32d00fa 0x20c44578b2d11ae) (w 0x173c16b4b338f86 0x156417b81ff166b 0x232442083510492 0x109421780b70172)) (q (w 0x20dc1f58b330746 0x22c459688311662 0x22bc3e18a9906d2 0x2cde0db82309667) (w 0x1acc2eb87b50d81 0x11ec340817b1666 0x109452a86b70552 0x22bc54c835f1062))) (q (q (w 0x112c45d88c10f86 0x20c4457831f084a 0xfac59888369177 0xda459688311176) (w 0x232454c88af0f86 0x10c425148bb8f86 0x23061e283a48947 0x2a5254cc01f1655)) (q (w 0xc7c41b83150712 0x22bc2858831065a 0x2cbc49d4a959162 0x13441b4b2b91ae) (w 0x2a5459383ad003e 0xfa41ee84af0a2a 0x20c44588b2b07d6 0x1ada54ac7c3115e)))) (q (q (q (w 0x12ce1d784b315d2 0xb5c593c28104d5 0x1f1c25985cd1657 0xf141a686b30482) (w 0x1340258477062a 0xeb40328a99106e 0x192445785dd074a 0xf741f588d91176)) (q (w 0x2a5441887c307d2 0x15c42d744b38976 0x22bc46b84b28ae3 0x1f0c23487c31062) (w 0xeac00f88288967 0x232418f83c5122e 0x1f0c45d88af1062 0x5fc25147c78966))) (q (q (w 0x11ec18f8681084a 0x1f1c35983bf1192 0x1f0c45788310bae 0x12ce25988bb0c92) (w 0x23243bf835113a9 0x1abc19588bb1376 0x1f0c41888af0966 0xc545008ac68f8f)) (q (w 0x22c41af84b114aa 0x22bc25986af0656 0x1f0c41883dd07d2 0x235e3bf87f8906f) (w 0x1abc4578831106e 0x1aca41bc7c70966 0x253448781b7124a 0xeb40328477062a))))) (q (q (q (q (w 0x22ec32485dd0ff2 0x22bc25986af0656 0x1f0c41887c707ba 0xc5457a8a289177) (w 0x22c41af83690962 0xf7441b842d1176 0xcac3e187c707d2 0x20c445784b30d5e)) (q (w 0x109457a842c8967 0x122624484b28f87 0xbf2259c1ed0a01 0xb742eb87c78542) (w 0x20de15082909063 0x68a457cac10859 0x100c53648b18172 0xa0413348bb88e2))) (q (q (w 0xeaa46cc5850afe 0x1f841d54a959612 0x2c2644286c09533 0xcd23e3c2dd0f8d) (w 0x24642174b2d868a 0x2cbe1f485849233 0xfa42bf82810b09 0x21de10288768503)) (q (w 0xfa414082670b09 0x4bc09588dc9667 0x242246ec8950912 0x6dc14a4b399296) (w 0x3bc07686cc9677 0x133c0eb81be967b 0x9644fc8b3f898e 0x1ff404183ed0eae)))) (q (q (q (w 0x10b41ea84010f5a 0xcac24485db12d6 0x2d0637587c1112a 0xd641b584b30ea5) (w 0x58c59f83ad094a 0x1c045a080ef167a 0x176c2ee832b05ea 0x176e3e088950912)) (q (w 0x8f43aa83c90cad 0x61c4df4b41847e 0xdfc5a08a110cea 0x19d25a1c3ad0756) (w 0x22ac1508759089a 0x10b432b81890576 0x175c5a1816300fe 0x195a5a1c6eb0d82))) (q (q (w 0xea25a2c07f1156 0x2d1e3eb89110706 0x8fc3da84971229 0x2d145a3875509a6) (w 0x111c22687590546 0xc7c19685d70f36 0x13cc0f180a6892f 0x2d045a2c55f0cae)) (q (w 0x1d544948235047a 0xa842eb875913d6 0xea41c28b1693d7 0xc0411e8b410cae) (w 0xa8442f89eb14aa 0x10c424b8675030e 0xc7c37586c10bae 0x1ffc36649eb9686))))))) (q (q (q (q (q (q (w 0xe0c0248959062a 0xea42ae80a5014e 0x8f45a087550cae 0x217c4948235047e) (w 0x2d1e18f832d0d82 0x33c5a4c11b02c9 0x2d414587fd0d9a 0x3a44fa8107080a)) (q (w 0xa5c15085b30cea 0x2d0c19686c10dd6 0x1f042ed88eb13d6 0x1b323fec489112a) (w 0x27d40b280bf0236 0x19d4347807f01d2 0x6240c381810cae 0x2d045a287549697))) (q (q (w 0x24a411a823f047a 0xc7c3608b4710be 0xa8c3fe875890bf 0xcb44f58b4b10be) (w 0x122437586c11686 0x176c47587c1112a 0x1ff60c386748bb7 0x41a0bec17d0f19)) (q (w 0x176a3c6c9f5080e 0xd6428045db8906 0x2256041884e90bf 0x27ae21489171671) (w 0xc9459f4b4187d6 0x1454541850a968b 0x2d1e0b084889507 0xc545a5c3510999)))) (q (q (q (w 0x144428a838d095e 0x295444682ba969b 0x24ac5a683651422 0xfa424481e703da) (w 0x62411e822f07ba 0x8c329842f085a 0x176c2ee807b0042 0x2244242873100ca)) (q (w 0x122417a86fd0d82 0x2d342164b4f890e 0xe342578315064a 0x7b449585110a2a) (w 0x13c026865310fe 0xf741f586c500ee 0x121439880650bb6 0x122417a86fd0d82))) (q (q (w 0x19c243fcb4f090e 0x22ac15088930fc6 0x6fc0e981d710c6 0x224424384850e62) (w 0x22ac1f4887e9157 0xfac36280770ca6 0x12243608b4f13d6 0x121424387310bb6)) (q (w 0x21fe2448163168e 0x22ae33980ed0ccd 0x4a495c32b099d 0x20c03f80810576) (w 0x58c24442bb8912 0x42c18f803c968f 0xa8c31e844d085a 0x4c0c482bb052e))))) (q (q (q (q (w 0x20c25481a900fe 0x1aec36084890102 0x122443f80830102 0x20c0408667168e) (w 0xc02254c48910fe 0x8f42eb8b4d900a 0xd240824b4f8d82 0x2d3c23b88c914b6)) (q (w 0x2d3e1d18471016a 0xd3c5a8c77f0209 0x1f143a34b53874a 0xc545a98b5586ce) (w 0x2d432a823d0bba 0x22ec1d24b5387ca 0x1a325abc30f06be 0x2d542384b5988f6))) (q (q (w 0x2d4a5aac23d0bba 0x2d543398b4f16ae 0x9dc32a88110312 0x12a409582f50d82) (w 0x1fc03284850bb6 0x12a65a3848910fe 0x1ba4360889f10c5 0x176c09582770caa)) (q (w 0x122443f807f090a 0x218e25480f7168e 0x1aec36082a10575 0x61424480830102) (w 0x20c25488630026 0x122443f808100fe 0x41c1ee80ce8577 0x199c31e844d13ea)))) (q (q (q (w 0x12a614b82a10546 0x6b425481811169 0x12a635d86bd0c6a 0x1134216801d0215) (w 0xa8415186711126 0x1a2c0c088b5052e 0x12a457d88910dfa 0x4bc08e82f5090e)) (q (w 0xaec36085db02ca 0x13c42d844a98912 0x25540d8828b0782 0x40c2278a5b019e) (w 0xcbc00e83230216 0x104414580ce90c7 0xdfc52d81070b66 0x227c43183ab075a))) (q (q (w 0x229c08e8297100a 0x176c0b2812f0fd2 0x218e24484850dd2 0x22d243fc3170985) (w 0x2044346818110c6 0xbd408e86c10952 0x12142ed848902ca 0x20c440844a98576)) (q (w 0x1b040bd848905ea 0x224e242889e90c7 0x29144a688970e89 0x224c431868d0756) (w 0x39c01280270ce6 0x34415d85db0912 0x22ea431c485114e 0x224e1d683a90686)))))) (q (q (q (q (q (w 0x1ba245ac369025e 0x229c45a87e910c6 0xaec24285db0912 0x6e458448638952) (w 0x694267861f0d76 0x18d2453c8b5033e 0x1af40c38831148a 0x229c18f82f50d82)) (q (w 0x121407488ab01a2 0x229e07788b50d76 0x6dc0dc84cd11dd 0x102418a83510526) (w 0x237406884251296 0x19c436082a101de 0x229c44880e9090e 0x122443185db0576))) (q (q (w 0xc9418a48b58952 0xdb4256840d11df 0x2ccc2c1894b116a 0x96444783e911fe) (w 0x1b0437e883704aa 0x2374448867105ea 0x3a407788a70d8a 0x122425480d110c6)) (q (w 0x12a615d84870bb6 0x2d6241bc1b71299 0x1ba433981871062 0x3b407186c11022) (w 0x12a4095816505ea 0x12142ed84890576 0x12a61958b3e8577 0x8b22edc3670a29)))) (q (q (q (w 0x129426148318482 0xaec0ac848890c7 0x17441c68480911f 0x22d6120864e914f) (w 0x237615d815b0911 0xaec0b389290d81 0xea448583ac9253 0x247433383691217)) (q (w 0x255633a89eb07d6 0xd7c18a831f1421 0x2bee4f583dd1216 0x2452584c6050be9) (w 0x26fa48ac5b709a2 0x134425f4b47847e 0xfac1b486ba969f 0x56c4f5891d1216))) (q (q (w 0x223c15d84830dd6 0x120c32b4b538912 0x2d5e241867496ab 0x2bec4aa8167137d) (w 0x175c5a3495588ba 0x2bee36082bb02ce 0xa8c24b89150eb1 0x24a45a183bf052e)) (q (w 0x2d5c0c78b550906 0x175c11f895515f6 0x1b045a984bb0576 0x125e244888f11ba) (w 0xc5430f819f1451 0xd9c1af83690962 0x242c1f483dd07d6 0xaec0ad891d13d6))))) (q (q (q (q (w 0x245624b8489111e 0x25aa494c4830dd5 0x24041d588dd0fc2 0x125c48a88eb0656) (w 0x240454c896a892f 0x10743d647e18656 0x120c3aa49158802 0x7b411a822c92ab)) (q (w 0xd841c188ed0aba 0x1f5e18a87d70752 0x247424b89550bba 0x23ac0dc82f511d2) (w 0x245c21789290fc2 0x23b62048489122a 0x10b418f84030fad 0x23ac0dc88ed0852))) (q (q (w 0xbd448e88e90fc2 0x255424489290bba 0x6e42604497892e 0x6e425384be8983) (w 0xaec0ad84968bbb 0x23ec18a44978912 0x27ac1ee89150faf 0x23a41af890a91d3)) (q (w 0xd7e447849711ba 0x10b224bc7d11175 0x1a2a447c351068e 0x63c0c686710f8e) (w 0x1f1e0b3823d0ca6 0xb74338818b0d15 0x1f1c18082ff0542 0x59c2eb84870dfa)))) (q (q (q (w 0xaec360889105ea 0x2d021afc35f0912 0x8c59647c78256 0x133a448c42f0852) (w 0x2ce246ec0210046 0x23a62178429064a 0x1442475c23f045d 0xe8c54148ed8416)) (q (w 0x12240ae835e91f7 0x100c1fa415d8576 0x3ca485c9b106bf 0x2d6248ac007001a) (w 0x238444f492985ba 0x175c17f82fd047a 0x1ba436082bb02ce 0x237a15dc15d0912))) (q (q (w 0x24a415d45d78646 0x122417a88110d82 0x576242815d0f82 0x2d2a15dc4db0991) (w 0x8f417f44898642 0x1f061a383368d83 0xcda408c40d0b65 0x129c2b94337868a)) (q (w 0x237e2738558913f 0xb4428685250d9d 0x16cc4a187d904f6 0x11a452a86de91c3) (w 0x15fc2c082d10a2a 0x2c6c2d842d18b16 0x30447082d10fb2 0xb462c585810afe))))))))) (q (q (q (q (q (q (q (q (w 0x9f428982cf04cd 0x144e29185d10702 0x1b3c29282eb0ba1 0x16cc4a187d904f6) (w 0x238458982d091c3 0x16042bf80c10a26 0xe0c28a42d18b16 0x1d432445138a1a)) (q (w 0x1ac32948e180de 0x28aa470c8e10d4e 0x8fc11849298bce 0x38420b49558372) (w 0x1a8c0ba86509457 0x25de29989769533 0x2a6257dc5210a19 0x2c6e0b380a902ee))) (q (q (w 0xed4596c23f0e1d 0x16d22a5c54b0a9a 0x1a8a2dac34b069a 0x188a59cc70f00ea) (w 0x1af25a0c00f0016 0x2d0e008800f0016 0x2d4e235840307ed 0x44005800f0c25)) (q (w 0x166e206859a96ab 0x443fb4b578ba2 0x127a5acc00b001e 0x9ec15b4b5b876e) (w 0x28a41994b5d83a6 0x2d8625584ce96bf 0x2d8e38b831b0e21 0x2d5a5b2c4ab0991)))) (q (q (q (w 0xfca5b3c2eb0a4a 0x14942864b698806 0x2db61ea89c096d7 0x2dbe1db83bf0e75) (w 0x19d25b8c9630e35 0x156a5b9c7590886 0xfb448c4b758a3a 0x11c44a5837296ef)) (q (w 0x2de62c585d086e7 0x18a5bdc31b0dcd 0xe2e04f80a70716 0x10625bec38d0a59) (w 0x2df42e84b7f8872 0x10a44c380f096fb 0xd342a983ce9703 0x14d42a84b838712))) (q (q (w 0x2e1e18983d0970b 0x184a5c4c1d90ab5 0x200a5c5c07900fa 0x20ea5c6c53f047e) (w 0x13ac26484c70686 0x9241258b54971f 0x2e4e01b81049723 0x2e5635a85bd0d55)) (q (w 0x156a5cbc5eb0601 0x14a458f4b9989b6 0x6242f5849e9737 0x19240ae83af0d46) (w 0xe1c1e84b9d879a 0x2e7e0c0849e87a3 0x1a04351815d0bd6 0xebc5ce8ae505e2))))) (q (q (q (q (w 0x17142314b9d8a52 0x165c17385d088c7 0x57458686a29743 0x269c35786b10a6e) (w 0x11742e084810812 0x23244fb86ab0d62 0xe342cb855f09ce 0x2ba25d1cba10a3a)) (q (w 0x5745334ba58aa6 0x199453386a2974f 0x16bc2188a5b1753 0x2e8c2aa859702ba) (w 0x165c5d0838d174a 0x17240ec85b89747 0x2e9627485590abe 0x2e225d5c1d90ac1))) (q (q (w 0x13a44a185b70b92 0x5741598ba8975b 0x17242ac4ba98862 0x2eb43bf8ba90b62) (w 0x10e45d34ba989d2 0x20ce4198572975b 0x2e8c5d4cba916a9 0x1abc12c88329747)) (q (w 0x12c40e984c90d3e 0x161c2748a610b6e 0x1a842c586b50b7e 0x250a419c9431746) (w 0x165c2d74baf8b2a 0x27dc45986809763 0x1a8c33285eb030e 0x2ece27382970562)))) (q (q (q (w 0x16ca5dac51d0ba1 0x2d542cb8bb11766 0x20ce5d186a11066 0x15da5d1c9f10d45) (w 0x2e8c3404bb387ae 0x10c4273815d13ee 0x10c45d34ba39066 0x16c415886650d46)) (q (w 0x2e8c4198ba90b2e 0x2e8e0c3893e9067 0xcd25d4c3cd0629 0x2ede1fb89fb0012) (w 0xb425dcca551629 0x1544dc4bbb8956 0x1e624dcc819142e 0x285a5dec351068a))) (q (q (w 0x11625dfc3610a46 0x147422cc6b30bc2 0x14544c286a10b8a 0x123c309836b142e) (w 0x271c1f183e70d56 0x2efc18a89350956 0xcbc1908bbb0d6e 0x7ea49ac4ab0656)) (q (w 0x23a4517498580aa 0x6bc52583470666 0x30405e80b9130a 0x141c49a84ab0012) (w 0x24d42838a2e91d3 0x2f0649b8314977f 0xca45df8bc386ca 0x15425588e90c26)))))) (q (q (q (q (q (w 0x28bc2558bc291d3 0x24d447487cb0652 0xfca474c0550a0e 0x184a5dfc3330012) (w 0x2efa5e1c33107da 0x184a5dfc31506ca 0xc3c19489b507de 0x16144e38bc3177e)) (q (w 0x12ac283805511d2 0xdb430948e9926a 0xca45168a3f07de 0x143449a8311064a) (w 0x28fe25588e90a26 0x12ac47485131782 0x1c50c8332977f 0x28fc18a8bbf06e2))) (q (q (w 0x24d425588e90a26 0x265c2558a1891d3 0x199251fc8e9142e 0xf5420381091342) (w 0x164427a857f03c2 0x9c4cb8b110a3a 0x1aa44d28333003a 0x12ac355848d147e)) (q (w 0x1adc49a86a7062e 0x1922203c8e9142e 0x17840ee80a3133e 0xe24359880d09ea) (w 0x24dc18a8a1f0722 0xccc26888dd003a 0x1adc49a86a7134a 0x12ac4748a170a2e)))) (q (q (q (w 0x28a203ca3f080e 0x8cc11688e1046a 0x1a9c45280470a82 0xd0c474851503ce) (w 0x28a40db89350692 0x28b2023c4ab080e 0x2264332480d87de 0x161457a80b50212)) (q (w 0x74c34f8a8304ca 0x164c3598b550bc2 0x145450b82150a3a 0x203436f85870956) (w 0x28a435480470c26 0xd1419283290692 0x23a450b84070622 0x11e5dd84ab0d6e))) (q (q (w 0x11c2558007167d 0x160413181fa880f 0x8545aa880d8b26 0x1e6425584cf03ae) (w 0x203244cc407008e 0x203620384ab0366 0x23a61338009167d 0xfb424784590d6d)) (q (w 0x1aac2e285810b16 0x1a84474858507de 0x75c4068b5503ea 0x11c3cc84ab099e) (w 0x123e5ce855c88b3 0x237405188310c91 0x14d41a683550c26 0x123c35984f508b2))))) (q (q (q (q (w 0x7d447485810b16 0x20345aa820f0426 0x6dc0f384071132 0x1e6425584cf03ae) (w 0xaa41474407808e 0x2cfc01281090cca 0x9fc34f84cf036e 0x164c2c0825504f6)) (q (w 0x13d45638b5506aa 0x2eec28e85250d6e 0x11c3cc84cf03ae 0x11e25584070a1a) (w 0xea2203c4e10629 0x10f4335445986ce 0xd3427a448f8e16 0x10dc21c867e901b))) (q (q (w 0x1d3422186729063 0xd1c4c648999062 0x10e433c48e9884a 0x265e21c867c926b) (w 0x153a4cfc0470d69 0x16da4d0c5e9048e 0xf2516c425068e 0x6243244a3f8692)) (q (w 0xd145514b9d82ee 0x1b9a5dfc3ab0752 0x2e125e0c6f3076a 0xe242884b858bce) (w 0x32c0864bc386fe 0x2f1e03a86e6978b 0x1f125e4c3211275 0x60417f47c58a76)))) (q (q (q (w 0xac45e24bcb85ba 0x39c35d4bcd94b6 0xd540864bcf81c6 0x11525e8c4f306a2) (w 0x275a5e9c30f0626 0x2fc5a949d7883e 0x2a665ce8a9896a7 0x1b3a5c5c07f1715)) (q (w 0xf1446f46cf8022 0x28ae2498a2a973b 0x257a569c48b15a5 0xd2c520495f891a) (w 0x17e624685f89483 0x292256ec34b15b9 0x6cc5b34a498bce 0x13fe2e184fe96cf))) (q (q (w 0x28b25c6c5e11719 0x12144bc4a2d8892 0xc36183830c92f3 0x279a58dc1571635) (w 0x178c4e749e78bce 0x119e2458466939f 0x26522a5c5e70a95 0x124420a44938926)) (q (w 0x2f562f184a0932b 0x276a4bfc49112fd 0x17944ae4bd78bca 0x2f66241849c92bb) (w 0x22604480070115 0x2a42045c4851089 0x121c52444858892 0x13fe29d84fe908b))))))) (q (q (q (q (q (q (w 0x2d1a494c4871251 0x121c4f34a498bd2 0x272624689c8890f 0x273a4f3c30f1485) (w 0x14d42a549cf830e 0x290e2f487b48a97 0x27ba296c2150a59 0x2409b49ef803e)) (q (w 0xd9c4494137800e 0x2d1e1bf83709523 0x10b24cac31b1329 0x5ec3444bdb866a) (w 0x132451484f497bb 0x14344c2850a97bf 0x15410781fa930b 0x135a5f0c819142e))) (q (q (w 0xa242d844d78c5a 0x119e1eb84668513 0x2c00780110c79 0x2d7e5af84ce8c5b) (w 0x2f8e003836b0bdd 0x2f96258857d08e1 0xfa5f3c0b70271 0xe44031403f86aa)) (q (w 0x2fa62cd8a748723 0x2c00780110349 0x2fb6008819e97d7 0x16e2308c5fd0c21) (w 0xd345524bef89a2 0xfa42bf4aa589e2 0x2fce1f4898697e3 0x1aca4d8c36d1361)))) (q (q (q (w 0x10242d94bf5908a 0xd2c2db4bf78b2a 0x145c2a64bf9869a 0x2ff618d86a697f7) (w 0x2ffe35a80470d61 0x16ca426c2a91099 0x3bc4554c01856a 0x4433348ab8826)) (q (w 0x18fa601c00b001e 0x3016008800f0016 0x301e008800b0341 0x44007800b0d89) (w 0x1cdc0dc86e69813 0x303629d85dc9817 0x303e29f853b0ec5 0x292a27fc4a709fd))) (q (q (w 0x1ac1184c1189b6 0x30562c585b09827 0x214a30bc61709b1 0x16ac2e848538b7e) (w 0x30660dc88b6982f 0x306e2df85bb0e09 0x307607080d30ce5 0x307e37081ed0de1)) (q (w 0x1912610c5e30bbd 0x1ba2611c17f02f6 0x35660e866901aa 0x3c008800b0c3d) (w 0x2d060088b40983b 0x1c0c350806b119d 0x6e43b44c258c9e 0x5742ef4c278dee))))) (q (q (q (q (w 0x30ae1e4855e9853 0x1dda616c3e913d5 0x1dda617c34706a2 0xe6a618c3430696) (w 0x1d41cd4c33892a 0xa4a61ac53f0636 0x10c43b4c3781c2 0xbea43bc231045a)) (q (w 0x7d45b54c39847e 0x30f60dc884c9877 0x30fe150816f05f9 0x310607280eb0341) (w 0x3400382b101e1 0x31162cb88269887 0x311e2a080750461 0x1f72624c38f02a9))) (q (q (w 0x295c18a4c4b9136 0xc6c1ad8762989b 0x1c6a627c399072e 0x1d8a3bcc8f30ef2) (w 0x8c43e286f10372 0x150429d873898a3 0x31560ec824e98a7 0x315e2f485e50ee5)) (q (w 0x29405081db049d 0xac41598c0898b3 0x317605c842898b7 0x317e18d853d0731) (w 0x1aa2630c5c508c9 0x10c0f84c6380d6 0x8b2632c22d0462 0xa742fb41e983d2)))) (q (q (q (w 0x47c3f4429d854e 0x319e5148314854f 0x213a634c2d905f5 0x7445254c6b80fa) (w 0x31be1b48af498db 0xea2638c3671311 0x16c2639c07906d2 0xd842884c7589b6)) (q (w 0x144263cc51f18ef 0x31f628f8c7b86ca 0xfca63fc35b09f9 0x17b2640c585138e) (w 0x137c5ba40dd81ba 0x32162f288a89907 0x2322643c8450e61 0x11444fb4c89941e))) (q (q (w 0x2db608b8b6c9917 0x2f2a646c5e90601 0xefc4d04bcb8bd6 0x323e0ae849c9343) (w 0x170c3a34c918862 0x21045478a0e9927 0x16fc3a54c9589ce 0x130c19d84d8992f)) (q (w 0x21044ce433b897e 0x1d2a26cc55d0987 0x1554525499d916e 0x326e11488b69933) (w 0x12fa06ec0d901b9 0x14fc5864c9d833a 0x327e28e8c88961b 0xbec11a823f0e92)))))) (q (q (q (q (q (w 0x17143a387410bd6 0x20145868ca18b86 0x30a2651c71102ba 0x329e29f8ca58bd6) (w 0x2dd4654c4e71191 0x32ae11a823f0e92 0xa843018a7f0ce5 0x1d2c65582fb052e)) (q (w 0x17142df87470e82 0x1bfc6518ca70b86 0x328e38885eb0dd2 0x226c57289b9138d) (w 0x12ac5f0855d141e 0x1d243a387310a3a 0x177c29a853b0a82 0x1bfc4ce85eb02ba))) (q (q (w 0x8a417d499d8dd2 0x17ac0ae899d0bbe 0x20146518ca10e8a 0x226a17dc6ff0e22) (w 0x26f4574899d8b2a 0x1d2441187310a3a 0x208e3a285350a82 0x57458087470bbe)) (q (w 0x2eec3a549b98bd6 0x26e42e185bf0e8e 0x1bfc651874505f6 0x137462542fb8e22) (w 0x1d1c398847d13ee 0x14d429d85410e92 0x57458687450bbe 0xbec16e868d0bd6)))) (q (q (q (w 0x1d024dcc7110dfe 0x1a344dc85c508f6 0x1c4437f82fb05ba 0x14ec411874685f7) (w 0x26e64a688e29047 0xa7614e86251939 0x17ca312c15d1615 0x99a585c07300e2)) (q (w 0x14742ae4b0d8182 0x12ac2c88c669897 0x327606a86a898cf 0x231a26cc40909b1) (w 0x12ac5af48c780d6 0x229402888929943 0xd9c5418ca38a2a 0x83c10d8510994f))) (q (q (w 0x157c2958a529957 0xf2c5d4452b8aba 0x183a295c52b14a7 0x2925d4c24b0492) (w 0xa0c2e84cad80be 0xd4453c4caf850e 0x27da53cc603182a 0x32c63018c1506a2)) (q (w 0x238a659c9f705e5 0x145c5c64cb5879a 0x319e2918c66996f 0x157a319c6330a35) (w 0x2df265cc4dd079a 0x32d44fb4cbb8b2e 0xffe11f83fe997b 0x1d8a411c53f1045))))) (q (q (q (q (w 0xbf23dfc7bf107e 0x9543d2483f8546 0x330611e88a8997f 0x222a661c0d115a5) (w 0x137c6154cc5852e 0xc0c183841a998f 0x10cc1de86189993 0x90c18043bd886a)) (q (w 0x18441714243853e 0x184611e878685c7 0x1daa3c3c8450de5 0xc6c3c54ccb908a) (w 0x333e12a8614999b 0xc54668c4ed0b6d 0x87c10b8b9899a7 0xc6421a8418843f))) (q (q (w 0x14e4297873a8633 0x335e1aa803c99ab 0x2dbc32983b50cb9 0x150429f873696df) (w 0x10241a8845499b3 0x157a66dc5b30b62 0xf242748cdd8496 0x3386030831499bf)) (q (w 0x338e37389290de5 0x19a25e3cbc70d3d 0x19b21bec88d06fa 0x199247bc88d11ee) (w 0x339620980d501ae 0x301a57dc1f515f5 0xac42d94c07801e 0x148c63b4ce78b2e)))) (q (q (q (w 0xd4159810898ef 0x16f42e0876c99d3 0x33b6540850a99d7 0x233a677c5290ab9) (w 0xa8c30a4cf18a7e 0x92412586ce99e7 0x1c6c28e871899eb 0x1ac267bc5350a76)) (q (w 0x14d429d86b30a3a 0x33ee15187b499f3 0x33f639c85bb0e79 0x1d524c8c23f1321) (w 0x170439c4cff8a9e 0x8f41294d018e66 0x150429a873a84a7 0x1984151864c9a07))) (q (q (w 0xffe1ff86f29a0b 0x1e7a683c4eb0abd 0x1bc3284d09875e 0x92c6414d0b8e1e) (w 0x343e4e486b09a1b 0x34460588411019d 0x1d52689c8450e35 0x18ba68ac6950222)) (q (w 0x814171462f8bda 0x34664e486929a2f 0x1c4268dc2df0bed 0x8ac1634d1d8bd6) (w 0x8ae0708259052a 0x1764162822505fd 0xb1618d84c0844b 0x16825ffcbff0d5d)))))))) (q (q (q (q (q (q (q (w 0x16da2d0c4b9096a 0x3843754d1f89b6 0x17dc1de4d218e82 0x32b61248cac877b) (w 0x2e5a691c4e106ad 0xa7c68b4d2582ee 0x8a41494d178532 0x1d4c2dd87569a4f)) (q (w 0x48c1534d2999d6 0x1e142558842854f 0x34b62df873c9a57 0x311a697c0cb0205) (w 0x137c2af4d318372 0x34d66138c469a67 0x2de269bc2dd0c8d 0x33ea69cc52505e2))) (q (q (w 0x92c6634cfb8bca 0x92c2758c2a998f 0x34ee02c80a09857 0x89269ec5e91605) (w 0x6e43d242258baa 0x1ad26a0c6af1a7f 0x6243234d438b76 0x163c2d94d458302)) (q (w 0x10dc2d34d478562 0x1d526a4c5eb0546 0x2c126a5c76b0b82 0xb9430745ff8bfe) (w 0x1b9c151873e9a9b 0x2c1c151862c9a9f 0xacc27185b09aa3 0x2c00886289aa7)))) (q (q (q (w 0x6043454d55801e 0x2ece12c8bb29aaf 0x27a6acc9c90ed5 0xc5c59f421b8436) (w 0xc542918cec9ab7 0x334e5438cd299db 0x1c4a6aec2eb0d9d 0x12944344d5f95a6)) (q (w 0x358e0b686889ac3 0x301a6b2c5bf0df1 0x170c3b64d67841e 0x1d1a60dcc1b0e12) (w 0x1ce26b4c74b0b76 0x10626b5c6fd0b86 0x1dba6b6c31b086e 0x1a826b7c70b0b86))) (q (q (w 0x191a6b8c6b10b86 0x1d626b9c16d02ea 0x4126bac76f0b82 0x17043a84d77804a) (w 0x32026bdc7631af3 0x170c3784d7d8d9e 0x2ca43244d7f8dc2 0x1d43504b299ae6)) (q (w 0x22d43834d738dfa 0x36062df86b4916b 0x360e35085c50d55 0x6a26c2cc210e7d) (w 0x61c38d4d8786da 0x17143844d898cf6 0x5c43364d8b8b7a 0x16fc3ab4d8d82ee))))) (q (q (q (q (w 0x19926c5cd8b0e02 0x19aa6c7c177030e 0x19f26c8c6750b8a 0x1b826c9c6750b7a) (w 0x35f26cac6eb0b8a 0x1b326bec01117d6 0x365e008800f0016 0x1cfa6ccc31b0ec9)) (q (w 0x1ac26cdc6710886 0x17045904d439a86 0x3676221870a9643 0x308c33181850c8d) (w 0x308e6ce866a8c8f 0x1e3a6cec8450ea9 0x127424f8d9b076a 0x19ec0bd86949b37))) (q (q (w 0x36861b38a829b3f 0x1c1a6d1c6cf102d 0x124a6d2c76b0b86 0x14744c244938636) (w 0x1c0c2e187629b4f 0x36ae1c080569b53 0x197a6d6cac70859 0x36b26d7c73d076e)) (q (w 0x31bc3fc4dad8656 0x1e9c40689bb13fa 0x2f7c1958a7b158e 0x203642287708f4f) (w 0x1452637c32b0859 0x324c37f4db183f2 0x3c0058bec9927 0x180c4eb857e97db)))) (q (q (q (w 0x17143994db38b16 0xd1422d4db58dfa 0x1eb222dc429085e 0xd5c18a4db78656) (w 0x325e64b86fe9b73 0x36ee33d84390e91 0x30b249ac9350e8d 0x1bc39f4dbd825e)) (q (w 0x78c01f4dbf8cc2 0xe461108390807f 0x22aa688c28b1a21 0x124462f48ab81d2) (w 0x3706241846298bf 0x200a248c4911869 0x14f466648038bc2 0x135e25a84d6986b))) (q (q (w 0x2c025f4c1b317d1 0x15044c84b018b86 0x94e2a082529323 0x1e22666c1730d81) (w 0x14f41624dc382e6 0x2ece2de8bb2858b 0x169225bc4b70c65 0x150411746338bc6)) (q (w 0x122e2458c4e9b8b 0x127a24ac49512dd 0x120c4f0496f8906 0x200e29888028907) (w 0x2642246c48d1641 0x179466049918bd2 0x2c866078c5093c3 0x25ba295c2490a55)))))) (q (q (q (q (q (w 0xc445c34c4f82da 0x31461af8372970f 0x22be4f78023115d 0x7fa660c215180d) (w 0x2ff43574dc7841e 0x197c2df864e97fb 0x372e2df866a9b93 0x170c3354dcd8cfa)) (q (w 0x171432b4dcf8cf2 0x1ac4924dd18c9e 0x123e24786fe9ba7 0x19e26eaccc90e45) (w 0x1d426ebc747087a 0x1bfa6ecc6910226 0x14f439d46ff886e 0x26ba3bdc77b0eca))) (q (q (w 0x14dc38149af886e 0x14dc3494ddb8e0a 0x75c3d34ddd8d22 0x1e9e53d892b1b5a) (w 0x1cda511ca230629 0x17143a84a7b8a72 0x36043504dad8e06 0x2d0c2df8b409b03)) (q (w 0x1d9c2df87029687 0x37862df87069bbf 0x10dc3a44de38ee2 0x16fc3854de58ee6) (w 0x1bfe37f870a9bcf 0x123c6b785c31bad 0x1dcc2988768891f 0x37a61da8c5e9baf)))) (q (q (q (w 0x1a8a157c2af1485 0x64a6f5cd8d1b1e 0x37b605380a300b2 0x19aa0c2c1850ca1) (w 0x187a6f7c6f9030e 0x1c4a6f8c6290a62 0xc7c4034df38b82 0x1cf42de8732900f)) (q (w 0x37de03c8aa69beb 0x1bf26fcc03713ed 0x6143364d2d9a5a 0x1af42e286cc9bf7) (w 0x3140c881029bfb 0x358e6b186a29bff 0x552700c3df0b05 0x16ec38e4e038322))) (q (q (w 0x17143894e058e32 0x5dc3404e078df2 0x1a9a6b1cd630302 0x1aba704c70f02ee) (w 0x1c3a705c71702ee 0x207638c8713103a 0x21ee083887b0205 0x38363fb81770c25)) (q (w 0x1d52707c1771c0d 0x282708c7070b8a 0x1e044fb4e13806e 0x385e422873e9c2b) (w 0x10a421783451191 0xc442008bda9c33 0x14dc38c4bdb87ee 0x1545494e1b8e2e))))) (q (q (q (q (w 0x187c29b863e9527 0x24665ed89189c3b 0x2aec5edc7830629 0x8445f44abb9136) (w 0x12bc70fcda7115a 0x6940d088ac9c43 0xc3c1c189109c47 0x381a1c1c9cd074a)) (q (w 0x8446d34e25925a 0x24b43894e27915a 0x32262e78c889c53 0x38ae1a283490211) (w 0x1d8a716cb630e1d 0x28341d24a7b94f6 0x14744648367078a 0x19e42dd867c9c5f))) (q (q (w 0x1d9c2dd87629c63 0x38d644d83a49c67 0x29ec29b853d0e71 0x1be427f871c8a6f) (w 0x142a53dc7190e2e 0x161271bc51d08da 0xdc271cc0bd017e 0x61c3224e3b873e)) (q (w 0x383c6c14e3d8312 0x38fe1e48df69c1f 0x194231ac1810c69 0x5fe6a2868902fe) (w 0x12ba639c3c918e5 0xd9c4518a83065e 0xabc3324e41800e 0x244574e438d66)))) (q (q (q (w 0x38062c88e00915f 0x193a722c04f0755 0x344854d379a6e 0x34de69b82fc9217) (w 0x24aa553c081154d 0xcac56187c3034a 0x391e1b4890a9587 0x32725f7c29717dd)) (q (w 0xdac5614c9d99ca 0x6fa672c7a90ff2 0x13341ab883b0036 0xe044e54e4989ba) (w 0x2a4c0fd4e4b8ff2 0x393e2938bd69c9b 0x1d92728c08102c9 0x2ac2729c6f31a7e))) (q (q (w 0x60c33d4ab181da 0xbd417d41838cba 0x12b444a81a49cab 0x67c0d48bde9caf) (w 0x29c10c8062833f 0xdf418042198142 0x396e47787769cb3 0x160272ec2a10f11)) (q (w 0x397e2d98943101e 0x14342ac81dd14c5 0x4b43144e618aba 0xd0c21241298252) (w 0x398e17a8706825b 0x27d2732c32f1145 0xa140674e678806 0x1b8a734c1050216))))))) (q (q (q (q (q (q (w 0x14cc3b54e6b91ee 0x233c3714e6d99aa 0x10b2737cb390e2e 0x1a9a738c023003e) (w 0x2662687c6ab1a1e 0x57436d499982ba 0x39ce0bb87188db7 0x194a73ac1770e25)) (q (w 0x1c4a73bc70f0312 0x196a73cc6570312 0x57424f4e7b8312 0x39d673a86aa893f) (w 0x1a3a73ece730d61 0x1a8a73fc6ab02d6 0x5a6344866d02d2 0x1c4a740c16f0cc5))) (q (q (w 0x61c33c47fd8ffa 0x5dc4224e838e32 0x195c0f682529d0b 0x5745ad42538e26) (w 0x92c1248d9696b7 0x20961c388249d0f 0x3a26387853d0e2d 0x20923c1c3870f05)) (q (w 0x288a745c3811956 0x39b439c4a2396da 0xecc1864b6d99aa 0x1f62186c3fb0762) (w 0x13142bf43b38172 0x5c442243fb8b5e 0x39b64cc86a699ab 0x26a21fdc3fb0849)))) (q (q (q (w 0x57450149a99ce2 0x3a060b58e809407 0x33c2746c9110ef5 0xc947244e8f80de) (w 0x39b673687329d23 0x1c6a231c4630d11 0x24ca410c82118ae 0x1ef46144c57864e)) (q (w 0x3a4e62982bd104e 0x3a560ae8b730939 0x1a3a533ca670ce1 0x30a274bc7130302) (w 0x1ff474a4e99904e 0x3a761c385589d37 0x27da6cdc15d1b35 0x14e46144e919d22))) (q (q (w 0x31407281048a73 0x3a8602c86cc9d3f 0x2864751cb450629 0x28bc2558a47071a) (w 0x171451180469d4b 0x288e0ae87a0808f 0x12ac1c68a19008d 0x28642404047945e)) (q (w 0x3a9e51784ab071a 0x1a3c16e883f0dd5 0xe3474685de907f 0x26342018481070e) (w 0x3a360ae85c5104e 0x1c4a550c30f1541 0x209c7468759107e 0x20fe7498ea71542))))) (q (q (q (q (w 0x53c42b8c550151 0x2dcc7124e8d8216 0x57428e8a0d1422 0x3a642e28db51b3a) (w 0xaf475289f719b2 0x2dce41f847f1d26 0x1474712cd9d0e65 0x1aca023ca2f008e)) (q (w 0x239a74cc6a7076a 0x28d455f8a3d046a 0x1ccc3898d9d0a3a 0x209c4fb8cd91446) (w 0x20fc5b9804708fe 0x21143b940479d26 0x33645118e96907f 0x3a4c02388271d4e))) (q (q (w 0x367671e8dfa96e7 0x7640ed824b021a 0xbbc0a882f117d6 0xc5451a8abf147a) (w 0x11fc0b3851d136a 0xdc5e2415188fa 0x1e640eb8b5d0d9e 0x17242c08a991bd6)) (q (w 0x3a9419284cf0a4a 0x75e0b38a2f0956 0x1dec3d0c8270f41 0x2dcc0a889f703ae) (w 0x28be0ae8e93008e 0xdc3e88e8d0209 0x1ff473c8e7501d2 0x2dcc0a889f7145e)))) (q (q (q (w 0x11e02381671d26 0x10b414180e90569 0x205c70084c5114e 0x250c2d786030fb2) (w 0x1602517cab10b16 0x2ac451784ad0fb2 0x2fd2517c6030b16 0x1fd43f64b5d9332)) (q (w 0x2a45b78b5d0d56 0x10b408080ff1cda 0xad43ec8817098a 0xe3c14182f3042e) (w 0x100c24088a7070e 0x136c1fd83d507da 0x16bc30187bd1286 0xaf40238a2f0b16))) (q (q (w 0x16041f687d896bb 0x2d74256898d16e7 0x11c550858b0c06 0xaf45178d63057a) (w 0x2dcc4744a2f808e 0x28bc4fb84e1095a 0x162c2d78603057a 0x21241794a2f808e)) (q (w 0x2a84453869d0506 0x100c301858b057a 0x179c2f5871a96bb 0x177c1808e0696e7) (w 0x5743bd82bd16e6 0x55402c87791b3a 0x69417782850236 0x3bc0ad82d1056a)))))) (q (q (q (q (q (w 0xfb45dd82971422 0x26645fa8e6c82b7 0x2faa5face250b8a 0x37ac15882d11a72) (w 0xd1c447815b17ea 0x2d7423f89f709ce 0x28bc5dd88e907aa 0x162c2d789430c06)) (q (w 0x9459f4047808e 0x12ac1928a29085a 0x28f451a831482b7 0xa8c5eb4a2f8a3a) (w 0x2d766ab870e947b 0x1e860ae8c530f41 0x1e0e5508ea70f05 0x1e84389898b0d1d))) (q (q (w 0x10c441384810f06 0x262e0ae80470812 0x1e845fac79b1d35 0x262c23f88271566) (w 0x60434a47a1808e 0x121c6abc71b1317 0x37ee0ae849d16ba 0x37ea3dbc7b70e35)) (q (w 0x11c3d088210862 0x27c43474e258b8a 0x11c2188e250e26 0x299c3874e2582ba) (w 0x12743cd8d89090e 0x2084023815d0862 0x1714712847f0f42 0x2084712847f17ea)))) (q (q (q (w 0x1362243c0470f42 0x205c13e82f3042e 0x229c15e89bd095a 0x12041c683870b16) (w 0x1e8602384870812 0x2d74410c3b51b11 0x5745b9849d0932 0x113421887a114cf)) (q (w 0x38a23d0c047090e 0x19d4218868f02f6 0x5740238487089a 0x11244fb87a082f7) (w 0x118a3d0c047090e 0x1440b28167125a 0x20cc12681fb00ee 0x160c1ea89d71332))) (q (q (w 0x14444248beb04fa 0x1f7462584e90a16 0x17142c58431057a 0x11342188a6702ba) (w 0xe341c0817b00a3 0x10244538481070e 0x11c24387a10b16 0x11c243844913ee)) (q (w 0x1a244af86a2808f 0x1a020bdc70f0e32 0x5a4740866502f2 0x5e63bc822e82d3) (w 0x1932231c9c90edd 0x2e02243c6590372 0x5744bd47a198ba 0x1bf44e4870492f7))))) (q (q (q (q (w 0xc54201885c9333 0x25f60ae897c93af 0x11841cb830d0939 0x456246811502ba) (w 0xb5a186c15d08c1 0x692230c2d903ce 0xa5c5214bf5823e 0x36262db8e0918bb)) (q (w 0x2922712c1ff05ad 0x1cec3738671030e 0x48c5fa4e298e1e 0x39b65b7849e97eb) (w 0x2632740c4a51505 0x1bca746c4030812 0x2112749c7650372 0x250c6004e9b830e))) (q (q (w 0x3006201840d14e2 0x2662752c8450e0d 0x6044c949998fe6 0x1c024c9c15d0d0e) (w 0x3a924ccc0471332 0x1a1c0c086fd0f06 0x3a342404ea9808e 0x26645508ea71d52)) (q (w 0x3a92754c0470df2 0x1bf45de8a0b03ae 0x24b20ebc04713ee 0x28340a88a111846) (w 0x27dc23f86f90a3a 0x22e2505c15d008e 0x1bf45058707076a 0x336437c870b0bc6)))) (q (q (q (w 0x75e02381d70e06 0x10c43cd8def0939 0x1c2c2f182f703ae 0x11c4cc8ea908fe) (w 0x2ef40ad41d782ba 0x282e07e8154893b 0xa5c28e888916f1 0x264c0c0860310e2)) (q (w 0x1be42c58aa10d0e 0x37bc75248898fe6 0x180c2d782b109ce 0x34e452a894117d6) (w 0x162c444847f13ee 0x26640eb8bbb05a2 0x1c620ebc0470dfa 0x257c35b48899392))) (q (q (w 0x1d624c9c6990ede 0x2224389446388c6 0x30860ae8c209333 0x3082727c3871c9d) (w 0x340439f8ea598a6 0x3aae1518e4e9d53 0x137c2af83af189d 0xbf416c8a75180a)) (q (w 0x1ac45ad865b19ea 0x103470082631392 0xa8c17a8eab0902 0x5ec17a89931a32) (w 0x75c17a8d63104e 0x26042af417b9d52 0xb6453a8d9709be 0x98c18082fd046a)))))))))) (q (q (q (q (q (q (w 0x393c240840d1c02 0x5ec3ac87130546 0x209c0eb82f51ac6 0x34046c2417b82ba) (w 0x332a4c0c15d16da 0x1a4a4c9c8271392 0x209c4c989c90302 0x34666ba85de9327)) (q (w 0xed45cf4d8582ba 0x209c4c9868f0eaa 0x264e413899902ba 0x1cfa0bdc17b1302) (w 0x1b5a4c0cd011842 0x257c34f46d782ba 0x1bc4375868505ea 0x5ee0eb817b0dce))) (q (q (w 0x2f6a4afc9c90de1 0x286424083871542 0x26024ccc17b095a 0x5ec29b89991326) (w 0x353c521873a82f7 0x7473889469303 0x169200ec42d066a 0x742188dfb04e6)) (q (w 0x394c14980d1015a 0x8d43bc823b046e 0x1d9415181b91152 0x11c42288270ee6) (w 0x26043c389811542 0x3a9c74684810f06 0x358a00ecaa102f6 0x75c00e827385ea)))) (q (q (q (w 0x12043c18d12803b 0x9cc3878aa11d1a 0x5ec75381d7003a 0x210446a842c803b) (w 0x6dc15188a9046a 0x5ee19284dd099a 0x1adc1ad80750229 0x1d843ac876f1aea)) (q (w 0x158c20982f502f6 0x4567548c53104e 0x21140bdcd590ea9 0x27dc4138ea9022a) (w 0x25f208ac1d7003a 0x27dc1e68e910896 0xffc5ad864d0dee 0x314c08a86e70dee))) (q (q (w 0x4560ae801d104e 0x57429b8d010bbd 0x1f44447855e87ff 0x22a4149823501a2) (w 0x177e15187630372 0xfb462b8ea10151 0x217433a8191006e 0x34406986570fa2)) (q (w 0x22a41498235047a 0x27243a886ab0372 0x11fc15182f50bbe 0xffc23189f7104e) (w 0x75c08a801d104e 0x346467d817a87ff 0x14dc41383ff1302 0x1b9a08ac15d022a))))) (q (q (q (q (w 0x209c08a86eb12be 0xb5c12a8e52822b 0x315c31481f90246 0x34c42e867b07da) (w 0x1acc0dc829301a2 0x1e1c1518cfb0eca 0x12744c082f5107e 0x11f423f8115145e)) (q (w 0x740eb82ed13ee 0x5ee0bb8d0e822b 0x1a7a1ffc1770d6d 0x209c0bd446382ee) (w 0x5ee08a81d705ea 0x382c74c88b90d65 0x28bc24e8cd902ee 0x45417a83ff02f6))) (q (q (w 0xbb423e847f13ee 0x45600e882703ae 0x344a0bdc8890e1d 0xbb423e847f145e) (w 0x209c0eb817b0e1e 0x5ee00e81150e26 0x22920adc15b1111 0x8c411a809f15e2)) (q (w 0x1c640a8871b09a6 0x56c38b81b91392 0x20b43fb8b3900b2 0x112c62b80371d3e) (w 0x59c17a8a991bd6 0x1c7c37189f702f6 0x11fc08a87130e1e 0x7600e882703ae)))) (q (q (q (w 0x1d8c33c81b910f1 0x170433a41158d62 0x2bdc37541518cf2 0x1474572891082b7) (w 0x12760ec8a7882f7 0x39b22efc4091801 0x75a3c1cb730c8e 0x2eac60a483f85ea)) (q (w 0x12b440b86cf09d2 0x2a43c14889937a 0x138c60a8c5503be 0x3a6c60147838326) (w 0xb9c5ac8d551812 0xb2440b48b985d6 0x222445c8783095a 0xbac1c3838f107e))) (q (q (w 0x229c24085cf05ce 0x742c581d70bbe 0x205c6ae88a68bbf 0x162c0eb84ad1d1a) (w 0x368a3c1caa1003a 0x229c175883f97d6 0xac43c183fb0806 0x177c22686031286)) (q (w 0xfee00e858b03ae 0x113453384e90ab1 0xe1c5f589430862 0x12042e782e705d6) (w 0x75c5508e8d114e 0xfec1688ea70b16 0x48c0aa43fb803a 0x315c07e80ff0346)))))) (q (q (q (q (w 0x205c72f8265111e 0x32c45be84ad0442 0x29542d784e109ce 0x1aca07fc58b05da) (w 0x17ac5b78a430fda 0x25a454c87791cde 0xb5c17a81430296 0x2fac13182b118aa)) (q (w 0x3fc16885250a0a 0x2e0c65882971282 0x16bc27384e10ef6 0x27dc2c5847f14aa) (w 0x11fc23e8a7305da 0x760eb801d07f6 0x1c1a07fc1811089 0x3a345db41439486))) (q (q (w 0x10520ebc01d131a 0x574250422182ba 0x10560ae846487f7 0x1262232c15d0935) (w 0x57420d449982ba 0x105e0ae84168837 0xe621cbc15d072d 0x5741cd439982ba)) (q (w 0x126e0ae892c8737 0x2f52250c15d13d9 0x5744ee45df82ba 0x22260ae89f08f07) (w 0x2c0245cc15d18c1 0x574664492d82ba 0x24f60ae893c9283 0x37524a3c15d12a5)))) (w 0x57440e495382ba 0x5760ae8866903b 0x35606a8c9d0d3d 0x433cc250dc1))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(14,133605294268622),(28,954875282531164297),(31,128103306305670),(35,1094494570648551483),(40,186346119927966949401405503673639281874356349598130235),(54,4058644027621698166801),(68,113260302041231),(69,47834259185689),(87,534854176828936409132123234440),(100,64383048328715367900954771),(106,117658348617751),(110,117570471175457090184601610),(127,62127709102109),(138,70730646661382024236302391),(146,8966104026352293486731),(148,8855279415932480438384),(150,972895731106586825),(155,837756402579759239),(158,1115158413909048965409736184528169674993803290),(159,716158662817660982),(161,8855274860649296363552),(168,1053962169773678616),(173,128657491189814),(174,62128312803345),(180,86871888822305),(188,1080943082788438030),(189,9150670557278186832060),(190,4722659249284238778385),(191,10470162465),(193,8855121781696299016225),(194,79169132437529),(206,194621209395299),(207,74962256293718157952106630),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(218,62127709175822),(221,10847144912192706764806),(223,11275657350),(224,15436415143),(225,15436406918),(235,8486484177386846404808),(244,495428397825368102),(248,10994736881380184383498),(253,102266125508746),(254,128655344107691),(255,128654404575370),(261,94015626543118),(268,515044717463179285298995609736),(269,71635238106271946609098888),(271,1121528813870096557),(272,48384350765126),(274,4095469951328608059418),(277,302092130298515737634545066010),(289,4722659247084745785361),(296,16107577488),(297,8043428993313618387003),(303,11289920815357093109778),(307,102266662445202),(308,133053390684339),(309,133052988022930),(313,12550635553),(315,66196621656182437750923407),(320,1094498968963571893),(324,1121523863249158325),(334,1349350271549453782985492284628224285367124002),(339,7896048723000072126550),(343,544997681681137689),(348,16644513944),(349,1121528813870399654),(353,4501415414540529975325),(354,468430991934480439),(360,136905507037410),(369,247606446115881701997610811420),(381,14362820694),(390,67076316872778),(396,47834058006550),(411,1035947225669755014),(413,891353100192628361903986769958),(430,12175328519691929477130),(431,133055269986450),(441,8634062630277010899082),(446,136349642924089),(449,614091105900292572028834799814),(453,435806883542358030672054009992),(456,130302598029450),(458,62127709175878),(459,495439944778072078),(460,495439944778039310),(461,495439394686681102),(473,102266997989527),(478,16617155297192223428673112734328700945),(488,114912791167120),(493,127558852821031),(509,70374650413088),(511,1116979577060073505),(515,1121524415823773900),(522,67076316807194),(523,48384350765078),(524,48384350666774),(525,47834259308566),(553,14563532854),(555,136354006220952),(556,1058466322915647630),(557,9150553451042148909206),(560,842270997188419627),(561,86865781112865),(562,5906235424),(563,4501523517975896342554),(577,70376462598235),(578,9187568539678377894089),(579,126453501190160),(580,1040450824827379878),(581,579425455678879381446652977166),(582,58829979639834),(583,74962034856206089942163545),(584,463918595677175839),(585,3800425643785433899033),(586,70376932106271),(587,8080642293117190619286),(588,8590655568),(589,5906112544),(590,9187573055373639557289),(591,8590589984),(592,63228026175562),(593,119305602203680),(596,1040455773166624902),(598,15705358563),(599,16242229475),(600,16242262243),(601,4501501008774590709819),(603,33853944681719847509622818),(608,495453140528185399),(609,1085497816888541360),(618,2271889873848535090615370251567138),(619,297137347494716228791800496162),(620,132505715474608),(639,517973337956999227),(649,129207784546474),(652,269902968788123804504984715298),(653,1639371844329504812),(661,1121528812594897041),(662,1080994218401956011),(667,128658297176175),(668,70376932335695),(677,113257281847400),(696,75264192533105464797053010),(708,1675403390463148084),(717,136355885498548),(720,70376865177688),(730,1121530461661241528),(739,14352120894779474788410),(747,1085481323139809415),(749,1058470171944542378),(750,4243246591743059877943),(751,66526359715872),(758,14351864145614343323654),(759,8486466158039661658246),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,14315123789751604543522),(763,15089887040847405711394),(764,4243215057748501389391),(765,14647165183078376472610),(766,14794739135668052885538),(767,13097638688034136662050),(768,3186983),(769,136905506881720),(770,3186987),(771,3252579),(774,3186995),(775,963869287847886934),(776,495431695957483537),(777,711649014735487006),(778,391843957598208031),(779,2434166482744992868098160277864488),(780,15052993570294320398402),(782,1103452285570842680),(783,1035908187906162790),(784,3252585),(785,1089951383434608754),(786,999537),(787,36876480744838482845556810),(788,1080944184179867760),(789,8892389113699881304268),(790,1116991675178483832),(791,13466420430076284846086),(792,495452587550965802),(793,66528238829624),(794,5756041752418271633441),(798,1116972981198831736),(799,1053922586415644778),(800,62126769389606),(801,1090000867430719627),(803,85772108693537),(805,517963990765625373),(819,684627416971264024),(833,114363101438023),(846,14161633480),(861,80273610948662),(862,837749804301860922),(864,576496490458120209),(866,927821796849270862),(868,14315123807345938333762),(870,981864992377716826),(871,98968060395688),(873,114363102503054),(875,70376127029339),(877,549497984518864975),(879,9003105606939157643476),(895,1117010367815032890),(955,1094495120471548102),(956,16107307057),(957,131956832059503),(958,60480119693347),(959,1777873),(960,113813011112078),(961,70376127029307),(962,16108011631),(963,131946697375776),(964,576496490189684753),(965,495452590436827191),(966,534855084593230290777869066390),(967,1117024659184681049),(968,770202407363797126),(969,1058459725644046478),(970,4722911482203211309111),(971,1117012018828288152),(972,1094503917638443206),(973,119311441690777),(974,576509136184016927),(975,48383880863775),(976,7969961829223145652376),(977,1080950781651853342),(978,544971292731129894),(979,74962330121229603585056975),(980,972895730972352647),(981,119311240405195),(982,977397681265098894),(983,495453140528414775),(984,116562259992721),(985,954876934080757899),(986,576522879072927776),(987,1080949679992578107),(988,954876934013632657),(989,1040450275608043655),(990,128657491705979),(991,131957100691567),(992,1049465171377447046),(993,972895730300936330),(994,58827831902222),(995,986406526565662867),(996,1094503917571096746),(997,1094477525801844870),(998,8043712770668483002454),(999,508967235394813990),(1000,118211527385238),(1001,4464621033075656671270),(1002,4722911480553876947000),(1003,7969961830324536705174),(1004,102266997989522),(1005,16375980203),(1006,132506923630800),(1007,132506923385002),(1008,1040449725315334286),(1009,1121523864993988761),(1010,136905506832562),(1011,132506923581642),(1012,963850593868234838),(1013,10604257310),(1014,70374113148959),(1015,8929260079443331440723),(1016,707150362641645626),(1017,12483305530),(1018,14630789210),(1019,80273610948672),(1020,1040449725382910154),(1021,1049399193229639718),(1022,119856968712225),(1023,118211795427475),(1024,128107333427404),(1025,544997684567400496),(1026,136353803845689),(1027,986406530122899655),(1028,136353803870262),(1029,1121530462063755417),(1030,1090003058870050848),(1031,101716839432344),(1032,136903694917816),(1033,716152614697943104),(1034,1085495067773894856),(1035,136905506963634),(1036,1094504467595583658),(1037,70374583304224),(1038,70730204155680543035883546),(1039,136905507012824),(1040,1080947478889095201),(1041,136903559864406),(1042,16174915760),(1043,2031745),(1044,7674777888648294695046),(1045,8929061886975671803965),(1046,13825335360),(1047,12080865429),(1048,136349643120727),(1049,1121528809910419486),(1050,116560246309013),(1051,127007620407335),(1052,8892371093803075444872),(1053,132505111175335),(1054,9150670557827942449320),(1055,1121529909959033000),(1056,132505715417264),(1057,16108044399),(1058,7583948832),(1059,66528238559257),(1060,129206173802669),(1061,131955691233424),(1062,544983387358937113),(1063,1040445877024571527),(1064,4722911482202070384665),(1065,517946946456313882),(1066,6494024117452704669832),(1067,16644513965),(1068,101716705247376),(1069,15436554407),(1070,118211594518678),(1071,7489927593560938135594),(1072,126458467663911),(1073,1022377595465416742),(1074,65289927250921474755551330),(1075,69520097528284510842994736),(1076,4501528034770401321015),(1077,968387732895285383),(1078,65289669010057027776749704),(1079,576522882093252625),(1080,9187577558973267247304),(1081,113808983597127),(1082,94015626461198),(1083,149740858133950313615905911818421281112070),(1084,252231818252902425),(1085,455612715245090992391564951686),(1086,1117021357562339383),(1087,896276805899272230),(1088,4722875450107925757969),(1089,936862532081139847),(1090,292764214899187734),(1091,98410049232918),(1092,5906112541),(1093,797207507151290400),(1094,1116976274834137143),(1095,128107534688406),(1096,8486470663288824971407),(1097,986402131404865678),(1098,1040445877024710791),(1099,56628607377430),(1100,136353804386393),(1101,132505379938511),(1102,495452587550916622),(1103,4501528034771005661234),(1104,129207784136843),(1105,1058466322848465038),(1106,129207784038539),(1107,1098998170074448028),(1108,4722911454162376327200),(1109,968361341193633816),(1110,132506923581610),(1111,8929206034601757237383),(1112,98416425255046),(1113,4722659249284775673885),(1114,1080966174814453809),(1115,517946396499173414),(1116,50032745603098),(1117,986403230916870298),(1118,711635265403674654),(1119,78622463754282),(1120,1085481323207401670),(1121,4501523521823851372599),(1122,8744333213820420489264),(1123,508967233851219985),(1124,1794248),(1125,986406529451647123),(1126,1117027414004408500),(1127,495452587550965774),(1128,252231819058208793),(1129,517946396499173398),(1130,83016886444070),(1131,1040450825364299978),(1132,1094498968359354514),(1133,4243246591742992498743),(1134,127008760782983),(1135,1121528814205796553),(1136,113260302041103),(1137,1085497268072218825),(1138,62128312811537),(1139,851250702679670816),(1140,8597218685024632193230),(1141,508967235394813966),(1142,8707921659761397202958),(1143,1040449725651321031),(1144,1058466323049865370),(1145,131951059542065),(1146,495454786842656806),(1147,136349642858551),(1148,1040445877025054862),(1149,71032730763035317487394954),(1150,14161641672),(1151,1094495120404332698),(1152,1040449725315760270),(1153,114363102093451),(1154,968390482010407111),(1155,118211594215559),(1156,14564294856),(1157,8929210537655118815371),(1158,119311240364231),(1159,1085485721589465289),(1160,9150670557827942711496),(1161,851282596235452572),(1162,117657945956491),(1163,118211594494102),(1164,599232500292500697545736077446),(1165,936862535235395735),(1166,968387729405624455),(1167,128657491845258),(1168,136904768684245),(1169,936862535503847583),(1170,508967233582669838),(1171,56628540227606),(1172,62128313196576),(1173,1040455773166624934),(1174,8590811195),(1175,7637843847213575487627),(1176,1094495120471548054),(1177,968386083359498375),(1178,1053959970750283865),(1179,133605831172309),(1180,553978492321464352),(1181,1058466322915647686),(1182,70374582911001),(1183,67625803841561),(1184,5839020054),(1185,136905573990569),(1186,79168461332495),(1187,67077793497153),(1188,553991138517336086),(1189,120410617782426),(1190,127007620407462),(1191,1099011915513651410),(1192,544971293066723360),(1193,14361845782),(1194,4169459613246580776974),(1195,109412682498185),(1196,1121515067826962569),(1197,1121528813870252208),(1198,72845455022300008735309849),(1200,36876296263881448235851818),(1201,544997684231471129),(1202,47833453682713),(1203,64987548258139110620332170),(1205,1040449725517127830),(1206,7674777888648898789520),(1207,70374851739680),(1208,129207784661197),(1209,129207784562893),(1210,936862535235395729),(1211,62129655578703),(1212,47833453879321),(1213,495439394686361617),(1215,463919145969901590),(1216,9150666037725439205408),(1217,9187577559523492823249),(1218,1062978719843827884),(1219,118761685926023),(1220,114363102478471),(1221,1080949679992610849),(1222,8486475169637500305608),(1223,8486466158589753508040),(1224,62129655373889),(1226,463919145969926223),(1227,1089954680358510679),(1229,833236304170188832),(1230,1121531013564604623),(1231,1058472916629209118),(1232,508967238280683537),(1233,1121523315976634537),(1234,8560329705974331457736),(1235,1121530463808970968),(1236,534855084408654759800486330503),(1237,8671005660219488985293),(1238,4722659249834531463193),(1239,544999334170386519),(1240,1058466323049701515),(1241,4058752127208774099023),(1242,8707921672962785788108),(1243,132506990280809),(1244,1085497268072161446),(1245,1040450275608510671),(1246,1121528814205984976),(1247,4722659247085215547417),(1248,67076316872730),(1249,136905506963666),(1250,16309305557),(1251,133605831123122),(1252,70375925571663),(1253,70730683825120790760251596),(1254,8634058125577939419334),(1255,66524816048153),(1256,9187573055923462799573),(1257,8966158070098450620623),(1258,70126220870273081181192336),(1259,118211191832726),(1260,128654404575375),(1261,72846488431803294284185632),(1263,851246854389039136),(1264,544971292730982417),(1265,69521130771167260804972683),(1266,579425459663930110651060027592),(1267,73148904475794366233428169),(1268,91819019985034),(1269,986406529988247702),(1271,118211594018951),(1273,302092130261716851470801526863),(1274,972895731106177177),(1275,1638557),(1276,1022384193340588082),(1277,8929206035155875692742),(1278,8929264583050610270409),(1279,1085494518957547718),(1280,1085494518957662409),(1281,10805575760),(1282,1022384193407967282),(1283,1121523315976626377),(1284,1040450275608436886),(1285,465521373494125413362618785932),(1286,132506990485703),(1287,132506990485680),(1288,968386083359547545),(1289,74054676273597726984421512),(1290,132507057684680),(1291,1094504467595583690),(1292,133605831139541),(1293,1044962121573015718),(1294,133605830860978),(1295,1085496717980950733),(1296,1085496718316495056),(1297,70376126898235),(1298,103916332474506),(1299,127008291610823),(1300,127008761258150),(1301,396364601467789343),(1302,1121514518809747640),(1304,1040450275608019079),(1305,133053592002706),(1306,1085496717242679497),(1307,132506923507913),(1308,4538426026514629189654),(1309,133605830910133),(1310,72846488431799445993480224),(1311,896308694488260742),(1312,1089990971021205705),(1313,62126769504288),(1314,14698479773),(1315,1040450275608092807),(1316,508942495712018457),(1317,127558852821160),(1318,1121528813870399704),(1319,1085496718383489169),(1320,1085496717980852429),(1321,132505379938449),(1322,136903762043084),(1323,1121523315976560841),(1324,8560329705974532849870),(1325,136903761952921),(1326,12416508038),(1327,1121523865061040297),(1328,1121528814138753193),(1329,97318256050320),(1330,73450582456301171074187318),(1332,8892393620597372199057),(1333,136903896277207),(1334,14228791496),(1335,136904835915995),(1336,1121529911972421813),(1338,134156593365165),(1339,711652314142883979),(1341,8929278100444548005952),(1342,8486479672687237652682),(1343,136903896277145),(1344,1058462474557808840),(1345,1058470170803519626),(1346,4243246591743059877958),(1347,1121528264047395029),(1348,134704336044232),(1349,136905641001160),(1350,12416508047),(1351,136905104359640),(1352,1058466322848104590),(1353,114363102224523),(1354,70730204160228680669446282),(1355,1117025214511390934),(1356,10604380193),(1357,1090003616747274442),(1358,11275657359),(1359,11275657355),(1360,14631379100),(1361,14564286664),(1362,8855486620551492485288),(1363,1058460275534192779),(1364,1121529913046376658),(1365,1094495119531794579),(1366,9187564043225576104141),(1367,1058460275534569670),(1368,1094493471136538771),(1369,132506923507916),(1370,1085495067505270953),(1371,1099010816068944045),(1372,136354006221005),(1373,614091105900292572029304602831),(1374,103916332540050),(1375,132506923376816),(1376,1089990971155439762),(1377,8523368657784717525126),(1378,1044962120431968425),(1379,9150666051479267909830),(1380,1121523865060974745),(1381,1121523315305160857),(1382,130306356682952),(1383,4538295406734017486879),(1384,936862535436583047),(1385,517963990832963606),(1386,5903674262249538740366),(1387,8966090515553747280019),(1388,986407080080007366),(1389,8966104026902922125513),(1390,1085487371528036553),(1391,1121528813937426640),(1392,1121528812863619273),(1393,136903694680245),(1394,129756399468732),(1395,136904768422069),(1396,136905574121681),(1397,133606502006965),(1398,83016886444082),(1399,132505849700559),(1400,1022377595532795942),(1401,74962367014719950362837190),(1402,116009685147786),(1404,579421832554398342737652990090),(1405,1085496717980688557),(1406,576508586428203033),(1407,495439392941621279),(1409,576522879072960544),(1410,14315123796898967068706),(1411,98967590600758),(1412,11031603344631304355874),(1413,14942159955973921456143),(1414,116010960453811),(1415,13825335350),(1416,1094503917571219669),(1417,133605831155925),(1418,981904030141407378),(1419,62871485144761566481203340),(1420,932325396946477110),(1421,7674638245172531699743),(1422,1121529913046163637),(1423,1085497266528559277),(1424,1053968760601706510),(1425,7674777865008324853814),(1426,1040451924674601159),(1427,134706416214162),(1428,86871888756769),(1429,74055635522307258066354322),(1430,113257281601585),(1431,1094498968963571890),(1432,968388282986668167),(1433,8966135553749580988562),(1434,1067455927970775194),(1435,91816603287566),(1436,113260301385743),(1437,91812912316438),(1438,8043748777478558138458),(1439,127008761233542),(1440,1089970077414260850),(1441,8929061900173704495227),(1442,1040455773166575750),(1443,981899631557959818),(1444,5903674262249538699403),(1445,1040450824424702118),(1446,74961296599078592185761824),(1447,1049399193229869094),(1448,7711459682873678921864),(1449,16242073755),(1450,810742502202261534),(1451,1117025764334076084),(1452,98967590600768),(1453,70374046040081),(1454,113260167282721),(1455,8523413693231168536710),(1456,1094503917571063974),(1457,1035945567341568064),(1458,1094503917638443174),(1459,1117025764266959021),(1460,119861130453138),(1461,129207784284330),(1462,131957100494959),(1463,131955220938833),(1464,8854982147564640862233),(1465,1966209),(1466,132506923630768),(1467,73450730012249808406995078),(1468,136905507045564),(1469,927798153926205494),(1470,1099010266178748588),(1471,47833453633558),(1472,7969961829221736317074),(1474,62129386946608),(1475,117112015798416),(1476,1085497268139139241),(1477,932325396946477086),(1478,544997684567400513),(1479,1085494518957547689),(1480,8892141388778314014750),(1481,65289410570967669760229521),(1482,1089990967195295774),(1483,35737886392352),(1484,1121528814205984944),(1485,132505111339181),(1486,1121528814205788361),(1488,136905036882101),(1489,67625804111897),(1490,1121528812863619241),(1491,5906112537),(1492,8892294512816187121750),(1494,5839003673),(1495,136903694917801),(1496,136904768684213),(1497,4243192539750297198647),(1498,134156593750204),(1499,4908912642396202648349303235002568),(1500,9187460452737296728210),(1501,136905507037415),(1502,1094503917571219657),(1503,119310971953294),(1504,131955220422710),(1505,129206643695786),(1506,65288783476248604570755208),(1507,113260301303823),(1508,8671010166567895425225),(1509,35738087718941),(1510,75263159357832243644145800),(1511,716156463526002742),(1512,614088687900872197106937569428),(1513,119311374590104),(1515,72846488431799445993488416),(1516,70374851805216),(1517,9150670554528199868616),(1518,85766202204185),(1519,9150666051479267508390),(1520,8966180598543021457585),(1521,8671005660219421343883),(1522,8634098664021563957402),(1523,8043492070650799120522),(1524,1117025764669620397),(1525,124806650757288),(1526,98967590600871),(1527,1121530462130217017),(1528,1099011914909573335),(1529,1094495120471548039),(1530,1022419930287661190),(1531,16711852216),(1532,136903225057464),(1533,8744333213820420685872),(1534,8486430102296889712670),(1535,711631420401696798),(1538,1053941280395296874),(1539,98967590625448),(1540,927840490828922958),(1541,126457662259239),(1542,517972787999858743),(1543,15705358447),(1544,1121528813870399656),(1545,495422349840211985),(1546,136905507012792),(1547,1121526065225236665),(1548,517970585956319287),(1549,133056611958907),(1550,1035926881885814886),(1551,128655343140907),(1552,8188272750),(1553,1116994972370542650),(1555,136354877866023),(1556,8590934126),(1557,1085481323140030609),(1558,1094495120403939478),(1559,1094502817254269129),(1560,1094495120404390089),(1561,4058639521273291726862),(1562,463924643528040503),(1563,391843957598109727),(1564,576522879072960568),(1565,129207784399021),(1566,544992185599582233),(1567,4722659249834464370713),(1568,968367938397724810),(1569,9187311814154826997899),(1570,16443154561),(1571,43433930833951),(1572,7564011834922329391252),(1573,132506923434160),(1574,9187519004480322003148),(1575,576510785451450397),(1576,599233709255209296722970951818),(1577,15705161839),(1578,131953811923116),(1579,968386083560824967),(1580,72543223797119520225738892),(1581,9187406391946964574286),(1582,101712409403424),(1583,463918595744325646),(1585,963857187447382031),(1586,90069032322399539177029670),(1587,9039999101135031689382),(1588,851250702679736368),(1589,1040445877024596103),(1590,1044962122311016615),(1591,1040450275608486038),(1592,1058466322915647623),(1593,1085487920612253835),(1594,1121530463808970936),(1595,129206509478058),(1596,1085496716705767594),(1597,1062978719374221482),(1598,1085496717511073962),(1599,36876296268389996135407695),(1600,8966135553199758000274),(1601,1085496718316142761),(1602,544971292731113504),(1603,963883577538953248),(1604,132505849536688),(1605,136903761567897),(1606,508942495779258400),(1607,8590655520),(1608,14563672096),(1609,1053959973032124502),(1610,136905372541104),(1611,1089988770051088470),(1612,8892398123648451748008),(1613,4243251068951186563121),(1615,132506923524272),(1616,73450914551752541345202310),(1617,8670987648569691422859),(1618,8188182593),(1619,1058470171944542394),(1620,136905372803291),(1621,129206173704365),(1622,72845455256526777952116878),(1623,15839207605),(1624,136905506619549),(1625,900823841806647468),(1626,1085497268072161425),(1627,1067419639724433473),(1628,1085494517279621265),(1629,9187559541273404022956),(1630,1085497268071800977),(1631,806210858115325990),(1632,130304208887976),(1633,680106771759169623),(1634,833263246433067040),(1635,1085494517682217105),(1637,1080992560543555616),(1638,576496490458112017),(1639,806192165813674015),(1640,1121515067961442473),(1641,75264487744112721952964777),(1642,62127708823577),(1643,1049431081818857606),(1644,15436726383),(1645,1121530461996646552),(1646,1085495067505139857),(1647,1121528812259319953),(1648,954873082702602381),(1649,1080977166172602400),(1650,8671010164919097753807),(1651,136903694655641),(1652,75263602025642968384438417),(1653,133056611442779),(1654,1058470171474780360),(1655,132505111232685),(1656,56628540211214),(1657,4464503914743112024095),(1658,1085466478256726161),(1659,15905710144),(1660,130302732001310),(1661,544997681681326112),(1662,1089999766509543502),(1663,594277110037013467449925435440),(1664,1053962173397557326),(1665,16107815023),(1666,1116971876787626000),(1667,1085481872895901865),(1668,114904871215135),(1669,113259361861647),(1670,1085496718316085393),(1671,8634058124475138834462),(1672,134700644655253),(1674,8855419025868774957083),(1675,2028401911008532970001525452849180),(1677,1012665177679282903948303024157),(1678,14362353750),(1679,1121528813870317752),(1680,981902372550991895),(1681,75264155639664602150125704),(1682,35737886392351),(1683,499930348655091734),(1684,133056612221051),(1685,133606770761839),(1686,1089984372004577358),(1687,55617266144289887205113992),(1688,463914196019839007),(1689,1085494517749383337),(1690,9150620954450232475679),(1691,460560848034365222518828302352),(1692,1121529913650028701),(1693,62870046285209169762017416),(1694,62126769537056),(1695,544992184123187250),(1696,69519064343939762495045662),(1697,1089999763288317982),(1698,85771571175457),(1699,1121529912375025817),(1700,544992735355478071),(1701,1080992568060108912),(1702,64684505060910222651138134),(1703,1117005962520567865),(1704,9150395803062139101241),(1705,1121530463137374361),(1706,1080962878159519856),(1707,131951865233441),(1709,127008760709191),(1711,8043298378478862729238),(1712,8375371312398068047927),(1713,10604478497),(1714,102262836715584),(1715,98967926169768),(1716,1089999767046414422),(1717,1053955574985613390),(1718,544992185599778838),(1719,1117021362931589240),(1720,1053944577990287390),(1721,927843788423381007),(1722,1117021365079072888),(1723,65288156192370657376403591),(1724,1035947769317908582),(1725,1053968771272630374),(1726,8966099522201434030248),(1727,128655343706166),(1728,1089973375009251358),(1729,981886983952359454),(1730,9150639022728100642926),(1731,8670956114573656211590),(1732,616564265231578293626663977025),(1733,133055538217083),(1734,10200817695),(1735,86871619674145),(1736,981886983549706264),(1737,1089990966792642584),(1738,119859250683958),(1739,981883686357368922),(1740,8855473044873370263623),(1741,9150666037730405777440),(1742,10201727009),(1743,1080949682677350433),(1744,8670987648569691291786),(1746,1080992565912625264),(1747,1085496717980680364),(1748,1053968769125146726),(1749,7563930766829495091339),(1750,1035947773545898086),(1751,1089984369185931345),(1752,1058470170803527819),(1753,9187573047676252913815),(1754,981897980947685454),(1755,8523373161384681005198),(1756,70125667485965818562920584),(1757,1080981568514555993),(1758,8966104026349407748235),(1759,1117005966950203407),(1760,50033282474013),(1761,576496490189676561),(1762,43433930866702),(1763,128654740119690),(1764,1089973374069727248),(1765,837753101829955608),(1766,1089973374606598168),(1767,1053944577587634200),(1768,981886983012835344),(1769,508967233582784529),(1771,1117024664419237999),(1772,8486484144393913065499),(1773,1053968769125048378),(1774,1053968767111782428),(1775,1089997566144110694),(1776,1080966173405634672),(1777,1090003063702249584),(1778,1117024663345430617),(1779,1116994970424639603),(1780,508963388580814862),(1781,10604445729),(1782,515036254908636992201424986248),(1783,102264782405665),(1784,8855473063568490938479),(1785,119855022694464),(1786,1089990970416521294),(1787,1058460275534078091),(1788,86321931624585),(1790,8043618165941666365563),(1791,55616380669045303061651592),(1792,133605092925618),(1793,56825306493165181198278796),(1794,133056611442752),(1795,119859250683968),(1796,113260301500449),(1797,126454441230369),(1798,711649014735487009),(1799,981886983952359457),(1800,1080983769819603056),(1801,62871558931738411075223692),(1802,113813010751630),(1803,1117005965339533344),(1804,120410953367702),(1805,128658296397888),(1806,8634112134683976319087),(1807,9150675064176684843194),(1808,9150675064176684875962),(1809,1085496712611577990),(1810,70729097265498519908860042),(1811,1085496717980704954),(1812,131955221004366),(1813,7416487435122425118868),(1814,1035945575864393792),(1815,132506923524303),(1816,1089999762885664792),(1817,1089999768120156262),(1818,1085484072322023622),(1819,1085496717980950683),(1820,133605830647955),(1821,8043721780623295242378),(1822,83572547919905),(1823,1085496716705276043),(1824,73148683042801838890008711),(1825,72541379032618710876815390),(1826,936862535571259531),(1827,8929210537655454359691),(1828,8892371093803142553798),(1829,8634116677871190278351),(1830,936862534430195883),(1832,7637672709877644050571),(1834,14362599510),(1835,70730536206127803474788490),(1836,9150269678076404564000),(1837,73450766923757856256327884),(1838,4722659247084141748241),(1839,9187577560622266253464),(1840,8892393622247847886992),(1841,131952066560058),(1842,8671010166567827783815),(1843,972895731307503769),(1844,534854175943384603354314457224),(1845,136349642915897),(1848,118761685377159),(1849,128649974259743),(1850,119857371365409),(1851,113259361976353),(1852,119856431841313),(1853,1053921484755968033),(1854,128653464518689),(1855,8043492070646436339745),(1856,1058456975589851235),(1857,128653061865505),(1858,62127709102111),(1859,8892312527214696603738),(1860,126457662529600),(1861,132506923409581),(1863,463914196019838993),(1865,131956831289383),(1866,9150566928850178752544),(1867,119857237147681),(1870,132506990739661),(1871,65289927079803932852248712),(1873,8523413693781327315078),(1874,128656685875321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105a4afc3170831 0x35420c496987aa 0x1484655855c92fb 0x16cc40785828a43) (w 0x106a4c9c58d0806 0x5c1ab49998636 0x185435349dd8046 0x1bba4f6c7310dce)) (q (w 0x27c63a286af0c2a 0xe5a517c8250629 0x4444e04a6786b2 0xd6c24587469383) (w 0xc361ac830c8917 0x135a539cc630ca9 0x29e62a8854f041a 0xf0c03c8a551585))) (q (q (w 0x22ba57bc9010ff2 0x39c456148af803e 0x2e0e1da849e9603 0x269a5cfc2d91605) (w 0xa1c15a4bab8b2a 0x300629489bc97ab 0xc52601c0790755 0x139c54448119022)) (q (w 0xe62544c5b70b66 0xebc24f4c2580ea 0x2f2e5e5869698c3 0xfea631c88f09e1) (w 0xfac4b54c9d875e 0x344e52d8ce69993 0x135a68cca550b6d 0x11ec6c544d7839e)))) (q (q (q (w 0x150417a8c291ab3 0x4126aec07f0e7a 0x35740b24da39082 0x62432f85eb0232) (w 0x1ad40b381810d2e 0x1dc3114d5d82ee 0x1dfc0504dd580f6 0x37ee0a58147020a)) (q (w 0x37ea727ca530141 0x59408d8623005a 0x62432f8d5d1baa 0x61c33e81810d2e) (w 0x35760b381770d6a 0x1dc46fdc5351949 0x3ec0668e4e9ca7 0x27dc5298e129c9f))) (q (q (w 0x13441624e6d88fa 0x35647368e529cdf 0x3754311805905ea 0x197c6ae80e301ce) (w 0x62435a867d0d2e 0x59c0bb81870302 0x35763bf810c9ab3 0x3756082877f0151)) (q (w 0x30a26accd590e39 0x3a3639e8e538a82 0x30ca748c2a30de9 0x23b43b64e9980ea) (w 0x125428b835909f2 0x13e629983970a9e 0x1cf221ec43d12b9 0x23b66ac893b108a))))) (q (q (q (q (w 0xaf42e3c5c70d91 0x1d2c2578da10866 0x197c18f83211bee 0xebc1df83bb11da) (w 0x1d7c6148c8f093e 0x117429a8d590e5a 0x211439e84f70672 0x38ea19cc8c91ab2)) (q (w 0x34a461446c986fe 0x38ee52486f491db 0x26d45a08c83095d 0x2b941e482e705d6) (w 0x14746258abf0796 0x8f411f865f0ee2 0x3a6e6c58d29046a 0x17c26682f512d9))) (q (q (w 0xc54240832109c2 0x149417585d10b2a 0x3a86672874a92db 0x2d9a753c431086e) (w 0x1434257837112da 0x7d42888049070a 0x88c69485251b16 0x362c0fa82eb0a4a)) (q (w 0x356464742239a52 0x2aca1c2c5e70862 0x25b628e89bd0782 0xe164b683850ee1) (w 0x25b61a583451275 0x3aae23b8ea99212 0x1dc2756c5e71279 0x10c45598c8f0bce)))) (q (q (q (w 0x231e29a88c69d5f 0x6dc0dc8a290ecd 0x1bd438e823f045a 0x14fc1174eb18a6a) (w 0x238c1d5876700ca 0x283c44d8a0d046a 0x3ac43b84eb38a3a 0x27dc23e81e71d66)) (q (w 0xebc2f3849e9d63 0xc8446083a50ee2 0x356475884af0a12 0x2a541d64eb193ee) (w 0x4cc05d83729d67 0xee61dc83989d6b 0x1fda75bc3af0bbd 0x258a75cc0ef01da))) (q (q (w 0x180a75dc71f1cd6 0x12da6d9cdb314d6 0x232214dc29b054a 0x32bc2d942a5879a) (w 0x85c10e80a8896f 0x2a16542871c843b 0x146a75ec8330d6d 0xe041b8451b8c5e)) (q (w 0x1b62ea806c8c5f 0xea405180490721 0xe0449181948723 0x17ac5ac492388fe) (w 0x11dc1fb8b809d7f 0x1b4e04286d29d83 0x3b063d48ec1001a 0x1fcc60c829b09fd)))))) (q (q (q (q (q (w 0x1c7433682f50dc6 0x150c35f87170e32 0x12bc456820106ee 0x11fc0578ec10bd6) (w 0xf475f820f1246 0x13a462287a9062a 0x347c2d9889b09ce 0x3afa01ec6030b6e)) (q (w 0xa6e29485af188a 0x1c6227fcb9d09ce 0x3afa491c717150a 0x13fc18a8527195e) (w 0x2adc413803d03b2 0xc5429385590b56 0xf444d81d909fe 0x139c50a403d904e))) (q (q (w 0x226c01e855f0aba 0x212201ecb73104e 0x3afc2128b9b073a 0x147465784030ba2) (w 0x209c2ca85b31286 0x30643714a1596e6 0x2a162f587170e3a 0xc5c2f585d51245)) (q (w 0x12b450c8403084a 0x2eac2d784d1142a 0xf45b988270b2a 0xea40328b20807b) (w 0x2ab42ae82350702 0x111452a889b0a4e 0x3afa491c03d16e6 0x28565d085d105d6)))) (q (q (q (w 0x1fcc4918e8b0499 0x15642d484e9142a 0x295444d85270aba 0x209c01e844516e6) (w 0x155c490889a807b 0x83c54981fe9243 0x248c49082509247 0x8446034921904e)) (q (w 0x248e2d982831286 0x17ac344864b0e39 0x84450a8b790fe6 0x192e2ca81af0a52) (w 0x156c55bc4e91429 0x192c0fe89831643 0xf468e83c513ee 0x248444d85950fea))) (q (q (w 0x1c5a325c82716e6 0xdd44c74c198bd6 0x157c549852709ce 0x301a760c95b0aba) (w 0x2dca761c5b30506 0xf4490864b1d82 0xac4603464b904e 0x250c76149218566)) (q (w 0x3b0e3ed85d11d83 0x226c18a89bd1355 0x16547614ec5973a 0x147401e88271d8a) (w 0x16ba325c64b16e6 0x17ac38c45578aae 0x2a1614b8a849d87 0x1fcc2568bf7138a))))) (q (q (q (q (w 0x155c5d585951642 0xf141e083150b2a 0xc542ca8983104e 0x155e41383c50782) (w 0x17ac2e982c30d11 0xb6450a82550fe6 0x27dc2018a610b06 0x22b428e84af15ca)) (q (w 0xc542ca8bab0aae 0x209c1e283c10fea 0x13a455a42c38c96 0x149c27389e48aaf) (w 0x312c2ae895b0abe 0x2e6c1418ebe93cb 0x27942aa8c16942b 0x2c8414d85589643))) (q (q (w 0xb0c2ab803d142a 0x139c547429b904e 0x17ac3714bf7973a 0x3b1e2aa85b6982f) (w 0x12bc4f188ad123d 0x3b1c5ce89bd131e 0xb0c4f2829b0c06 0x2dcc3258827007a)) (q (w 0xb0e5fb88c88537 0xac42dc464b96e6 0x3b1e2f5871c97ef 0xa6a4eec9dd0bad) (w 0x306214dc8270c96 0x12c47638a570c4e 0xd6428b85d50ba6 0x209c1a2893b1d86)))) (q (q (q (w 0xd445b9834b0ab2 0x155c40746278536 0x17243138c150b06 0xd2c1a8855908d2) (w 0xa6c413845116e6 0xd145b98e3515ba 0x2422313c29b0622 0x209c4c789bd0a4e)) (q (w 0x1dfc01e829b0c4e 0xa6c5518b730536 0xf245b9403d8c4e 0xb0c413429b807a) (w 0x15542d7462796e6 0x27941248ebf188a 0xf466f829b0c4e 0x22b2325c82716e6))) (q (q (w 0xe04257837503f6 0x2e844c7860313c6 0x269c3258b9d195e 0x27941248ebf188a) (w 0x2dcc66f829b0c4e 0x12da313c827007a 0x15741248ebf188a 0xf45b98cdf0536)) (q (w 0xb5c17b44b7904e 0x1e403f89d917ce 0x155413d83910852 0x16cc67389590806) (w 0x3afc4e683150b5e 0x149c28e85cf0b92 0xb0c4fb84b70a52 0x337c14d862709fe))))))) (q (q (q (q (q (q (w 0x12de413803d16e6 0x1f143f9826105ad 0x19403e89d9035a 0x38d43d68c0308da) (w 0xc54761834515ba 0x8d4293851d0b9e 0x337c204852b1d7e 0xa6c25b84d9104e)) (q (w 0xbda27fcb73007a 0x2e8455183a900fe 0x14ac75f84ff173a 0x2dcc66f84b70812) (w 0xf614d803d104e 0xa6e01e85eb0e1d 0x12de25385d50979 0x174c1ec825d0aed))) (q (q (w 0x7bc0f5851a84bb 0x17542e9825d12c2 0x12dc181831d0efa 0xa6c5b985430baa) (w 0x156426884fd094e 0x347452a83770a4e 0x17542e984a70bf2 0xd6c4138b730862)) (q (w 0x11c36f41eb8536 0x7ac763858b1626 0x11e413803d0fea 0x3043ec83510b61) (w 0x162c40b857f1192 0x7be2f5868883d7 0x11c0f58a850b61 0xaf42568c191d86)))) (q (q (q (w 0xd4446f85c9104e 0x3b0c25680471192 0x11e60c8b73104e 0x160c00680511629) (w 0x1fd413e81fb095e 0x174417985110a16 0x11fc1c088c91d16 0x2acc28e87dd0b52)) (q (w 0xf415e8047146e 0x2ada023cb73104e 0x2dcc41385590b52 0x347417a897c80a3) (w 0x7fc02a890a83d7 0x347418d81ea84bb 0x1442938a5b14aa 0x10c460c80470fe6))) (q (q (w 0x11e14d8b73104e 0x11ac16b88f50fe5 0x1c00481ff162a 0xd1426681b7037e) (w 0x9ec2048583062a 0x30540ec8a151d7e 0x295452c84b10b16 0x1f7411a85271d86)) (q (w 0x136c4ad89bd1802 0x209c01e85d5008e 0x174c63f404796e6 0x21a2028c4a70baa) (w 0x17ac68541eb8ba6 0x1dfc023431d807a 0x19b406b86e2808f 0xdf61be8e6a87b3))))) (q (q (q (q (w 0x2fe225bc2dd10a5 0xd341a184cd14ba 0x146e067810489ff 0x12c452688db0e2d) (w 0xc5c2b185d50e32 0xad22d4c047084a 0x26344d38d1f0b2e 0x209c2d48a3514c2)) (q (w 0x17ac38889f50dc6 0xf545b98047007a 0x16542dc45a987ae 0x189e47485ae8bf3) (w 0x16ac1ab464b934e 0x144400683708efb 0x1f6c17a87d91d16 0x12b413d86cf0a3a))) (q (q (w 0x15fc27484db0b06 0x3b1c301881f0b16 0x209c407c047007a 0x2dcc1ea845d0b52) (w 0x311465785b88b53 0x11c52f4869808e 0x7aa46dcb7309ce 0x3b0c5268c19094e)) (q (w 0x7ae76380470962 0x161c0f58a051159 0x3afc10b820f0ba2 0x283c60b825911b6) (w 0x207c76385d30fe6 0x23242738869008e 0x2dcc2d488270fea 0x23242738a8f05ea)))) (q (q (q (w 0x11c2d488270fea 0x161c6b041eb96e6 0x83c2e887f3115a 0x236c75f821705ea) (w 0x147455f8869182e 0x139c40f8ec70ba6 0x209c0238b731192 0x8d418e8dc48b53)) (q (w 0x7b446f8a0f079a 0x2dcc41388c90fe6 0x2a3c17a85a91d86 0x2dcc02388c909ce) (w 0x11c2d741ed904e 0x15645068ae4863b 0x16bc4fd85cd0b53 0x11c40f840307e2))) (q (q (w 0x1fce0f68b73104e 0x2de2434cbb707e1 0xe1c4348603142a 0x13a426d8403062a) (w 0x11c01e87f309ce 0x1fce0f6882716e6 0x209c5b984e711f9 0x207c0288ec690d3)) (q (w 0xfc2028c827008e 0x2eac2638315064a 0x207c25880511832 0x149c28e8ec310d2) (w 0x2dcc02387f30a2e 0x1460f687f5104e 0x14743f9c4b11499 0x203c2b187f290d3)))))) (q (q (q (q (q (w 0x11c41381ed00a2 0x1c27f47f396e6 0x1fcc2888ae50c5e 0x76475f820f042e) (w 0x16dc43489bd1732 0xf44d384db0b2e 0x1444078563008e 0x13fe5b981ed104e)) (q (w 0x18ae28583810c55 0x1b6c76147f3807a 0x1fd40f585d30fe6 0x203c2b184ff095e) (w 0x2dcc0f6882700a2 0x14744f98ec283d7 0x13fc60c81eb0a2e 0x7b43fa8051101e))) (q (q (w 0x2dcc2ea85d3104e 0x7ae2f5865080a3 0x7b602880750fd5 0xc520fec25d03f9) (w 0x2dcc23b847315c2 0x1b212ec827008e 0x1f4468e406d8636 0x6e414980d101c2)) (q (w 0x2fe414b80510fd6 0x219468e44ff904e 0x3b0c60c84a700da 0x1fac2e98abf1732) (w 0xd0c40f8ec700a2 0xf340f585af0b0e 0x209c5b984e7075e 0x20dc623406d808e)))) (q (q (q (w 0x1443f584ff1832 0x17240368235182e 0xc54273825d0b5e 0x2dcc023847708e6) (w 0x2984258406d904e 0x7ae274881f1346 0x75c2db8a411569 0x75e0f584e9103e)) (q (w 0xebc1cb848b0fe9 0x16dc2e481d90ac2 0x7b42ea8a611286 0x1b40eb81eb09d2) (w 0xf40238b73104e 0x1fd408881ee807b 0xf5c4fd8d1c8223 0x7b618e882683af))) (q (q (w 0xd6428888491d81 0x3b0c28e84150ba2 0x139c4fb8111091a 0x2dcc02385d303da) (w 0x1fd402887eb104e 0x123476141ed80da 0x27dc18a81111d16 0x1fd402887eb16e6)) (q (w 0x165c75f859500da 0x14601e882703da 0x32ac1ac81d70941 0x1fd40238b75141a) (w 0x3afc2e4859500da 0x162c763803d0b2e 0x209c02884e703da 0x16a44fd403d96e6))))) (q (q (q (q (w 0x11c25083d71a3a 0x3b1c2e685c90b2a 0x162c5b9805109ce 0x3b0c1ad882703da) (w 0xa6c03687f5007a 0x194c73b8788807b 0xf43878c090a56 0x269c2cb81eb1756)) (q (w 0x3132023cd1f052e 0x30044de8beb0a4e 0x7ac2cb80471136 0x13f2023c9a71756) (w 0x16ec25384bd0d06 0x307470e88171682 0x3c00586cf180a 0x14a428e8beb0022))) (q (q (w 0x2b7c27484d10a2e 0x1b601e8c2880a3 0x1b3c40b8b410b76 0x22b470e863f17d6) (w 0x44007800b180e 0x44656f84e917d6 0x16542d98e670569 0xea44f18363062a)) (q (w 0x2a6418041d78102 0x23b20f6c03d052e 0x16cc2ca831508ee 0x92411a803d03da) (w 0x2de425788ad181e 0x2e6c0eb855d041e 0x139c27480510222 0x7b608881ab15be)))) (q (q (q (w 0x129c25e83171051 0x7b438c87170e3a 0x13440d58c0f03ae 0x92456f84e909ce) (w 0x2e6c5bc84af115a 0x1442ae8111041e 0x306c6078c2883af 0x2de40f6c4af115a)) (q (w 0x1574088820f1736 0xc520f7c03d00a2 0x17442ca82f50da6 0x139c0eb800d03de) (w 0x2e6c2ae824915be 0x30a20ebc0510222 0xb0c48f41ef9836 0x12bc45680071312))) (q (q (w 0x15741078b9b16f2 0x146028811103ae 0xbd46218be71c49 0x229c20189e510ba) (w 0x27dc293851d0aaa 0x2b7c2738ba10586 0x16cc141827b0366 0x386a088c0510b2e)) (q (w 0x30a46ed8ddd1166 0x34da0ebc03d02d2 0xe4453d8e3d0f12 0x279442e81d702c6) (w 0xf416189f70806 0x145c2cb85b3052e 0x139c29383150aaa 0xfc088851d1836)))))))) (q (q (q (q (q (q (q (w 0x32bc56f805119ce 0xa0c4648b210f52 0x139c02885970b66 0x27dc453403f95be) (w 0xa0c464803f1326 0x1442cb8ce70b66 0x11c56f84e709d2 0x14670e8c28807f)) (q (w 0xebc088c03d093d 0xfc1e48a9903af 0xa6e14185b284bb 0xb0e2748b890b71) (w 0x205c4568ceb00a1 0x1b3c60388c90d9a 0x2fac005800f0022 0xb0c1e2829b007a))) (q (q (w 0x592028c5cf0b9a 0xecc288839f1406 0x160c2568267017a 0x180c44d8403138a) (w 0x8440d985cf007a 0xebc2e6805105d6 0x144175821103da 0x14745724051807a)) (q (w 0x26744c18ae483db 0xfc12e83c500a2 0xdfc4da4051808e 0x32a42d742118a16) (w 0x16f446487328537 0xbac13342c38e7a 0x339c62d80c114ea 0x162c72f857f0b02)))) (q (q (q (w 0x1b218ec0510c06 0x11c028839199b2 0x8d4605822c882b 0x22b416181e7157e) (w 0x36d2116c5d905a2 0x32bc14d8beb05d6 0x2984301858b16f2 0x14428e822d095e)) (q (w 0x33f2116c415008e 0x105411684ad063a 0x290a023c04700a2 0x180c14b82f51c12) (w 0x1cec3878cfd1ad6 0x302c3e7429b808e 0x1c3c28685d903ce 0xb0e14d80470e76))) (q (q (w 0x30220b7c16f137d 0x19c46738c5b19a2 0x1b9c18a823f02de 0x1cec17a86a7150e) (w 0x1ccc2df86fd12e2 0x1494168873d0b7a 0xb0c3878047007a 0x2fbc2a6429b8536)) (q (w 0x2fea161c5d90602 0x31a45bc431d8bb2 0x1c3c01e823f063a 0x207c2688297095e) (w 0x1cec14d84af0c06 0x29bc40f429b808e 0x105667e8d01063b 0xbd446484e11b11))))) (q (q (q (q (w 0x1ccc023873b0e1e 0x1cf42df86fd0b7a 0xa6e14d84151776 0x10564d28343098d) (w 0x1442245c2a3186d 0x353c387448d8b9e 0x129e1e4855c8943 0xbd43548177093d)) (q (w 0x1e2225ec5eb075e 0xbd435444fd807a 0x13fe388817705f6 0x2d32295ce530e61) (w 0x324408645d594b6 0xf427f82a70062 0xb8a2f5c14705f6 0xc04148820904e2))) (q (q (w 0xf4388827185fa 0x1d0c06885eb052e 0xaf409d84ff0d8e 0x17ae0e282fb0dd2) (w 0x1a0e38884ff09f9 0x2a45298a430e91 0x3340a286830caa 0x9e42d28431020a)) (q (w 0xbf4180820905c6 0xa5c0ec82b30e9a 0x4ec27f86c70e86 0xa9c01881c5057a) (w 0xbec388803d0bd6 0x1d245d480a88d07 0x1b6e0a381028da7 0xa9c01885eb0d06)))) (q (q (q (w 0x86c307403185f6 0xada10dc0cb028a 0x323a2f5c5ad050e 0x1a0e218803d09fe) (w 0x5143e7c01f0209 0x1fae01680a9014e 0x1faa3f9c23f0e91 0xf427f823518c2)) (q (w 0x43400f821a8fd7 0x1fac18082970216 0xb401884ff0d06 0x1c4401e82fb054e) (w 0x51c4cd810c8437 0x1fae153802d09fe 0x1c4401e84ff1335 0xebc0a580a08feb))) (q (q (w 0x1aa427f801f0f3a 0xbec153802d1caa 0x1b6c407c431007a 0xa9c01687eb0fea) (w 0x1b6e388803d05f6 0x5140548a530fe5 0x8d4153802d019a 0x40c2f585d0828b)) (q (w 0x514153802d101e 0xc4388821b0db6 0x27a018c2fb059a 0xc4082801f0296) (w 0x1c4436d8235028a 0xc617d82a7005a 0x35320a2ccfb0e91 0x644018414b85d2)))))) (q (q (q (q (q (w 0xa5c06882708437 0x1b1c3a1810d020a 0x4ec15e86e909fe 0xbec388803d038a) (w 0x5165298144838b 0xacc0ec80a90e9a 0x3d40d4810b00b2 0x33438886e909fe)) (q (w 0x64401a81c5018a 0x2a41ab8ce084e3 0x7640f0874d028a 0x7c011810b0566) (w 0x13fc0e280cd04e2 0x1c4401a81910dd2 0xc042a483fa828b 0x1a0c0a241c58b4e))) (q (q (w 0x28403085d4828b 0x64427f83fb075e 0x514388803d006a 0x16dc4024271846a) (w 0xb3638884ff1486 0x9c60ec81dd04e2 0x9c42a4cd09014d 0x1aa438880350322)) (q (w 0x2ea42a44271828a 0x6c40c882710e92 0x5143548711006a 0x76463080a684e3) (w 0xd40c884ff021a 0x9c42188145007a 0xc541a1802a8a93 0x27c02c80610352)))) (q (q (q (w 0x64407e81d903a6 0x3f606280cd006a 0x27c0f280611001 0xd0c0ee82cc8687) (w 0x3f408580f5004a 0xd40c88a530e92 0x3341388431028a 0xd5a07ec549018a)) (q (w 0x42c0d48315004e 0x7640ee805900c2 0x31407e80a70142 0x9c42188549019a) (w 0x395401a8191028a 0x5166488bc481fb 0x9c63d88c870e91 0xdc166c0a114a6))) (q (q (w 0x7cc02b8381062a 0x55406680c50fd2 0x3f40a584ff00be 0xd0e0c8803105f6) (w 0xc0411a84bd014d 0xe3c27f8bcd100a 0x32c0aa8711007a 0x52c0c880310c1e)) (q (w 0x12f61a182fb01fa 0x100c14681010185 0x12f401b8315081a 0xe3c02c87e904c2) (w 0xd0c30780cb02aa 0xc417d80fd0296 0x222c05341018322 0xa5c388849f075e))))) (q (q (q (q (w 0x2f343a685e309fe 0x404016805f0c1e 0x6440188155071e 0x51417d80fd0296) (w 0x183c5e6874d0bc6 0x13fc0aa838f00be 0xc417d80fd0296 0x516080802d0322)) (q (w 0x17c0508e4f04e1 0x51406680cb0c1e 0xb40c880fd09fe 0x17c16641458202) (w 0x13fc06680cb0c1e 0x178c64842718322 0x4141c78a5b0e9a 0xb40a2827102aa))) (q (q (w 0x3f40a584ff0202 0xc60c8803105f6 0xa4c10481c705c5 0x1c44402830105fa) (w 0x183c1368bcd007a 0x5541c7805f011e 0x7c15380f5018a 0x13fc363874301a2)) (q (w 0x64409d82bd0dd2 0xbec07e814b1caa 0xf464741018062 0x414104c431028b) (w 0x64427f8155011e 0xc417d80fd0296 0xed436941018202 0x1cc424f814b875e)))) (q (q (q (w 0x9c627f802d00fa 0x28ba146c4ff093d 0x52c3a48095006e 0x1e4398828d076a) (w 0x17c01e82710fd2 0x33406280cb0c1e 0x3f4018821b0202 0xd2c28d40318322)) (q (w 0xa0c14440fd8622 0x52e26285ae8203 0xebc52984a313a1 0x8d411e895b0caa) (w 0x6cc127421b89fe 0xefc24f42718362 0x16bc5ea85b68513 0x153c27d88c6851b))) (q (q (w 0x906120852f1852 0x5ba153c6d70e81 0x13fc4b742cd847e 0xd0e52d860285c7) (w 0xd0c251c8051485 0x17043a587470f26 0xb343398dfb0b7a 0x19437484ff0e22)) (q (w 0x1d43988a730bce 0xc0225ece550d52 0x146e11f85e709fe 0xd9c2a4c7811191) (w 0x178e6b48c288bab 0x17ae29a85630baa 0x2c2c0d382e11605 0x175425646838bce))))))) (q (q (q (q (q (q (w 0x36414a8255102e 0xa642f5874b0d06 0x1a3428d8805053e 0x1c4416686730062) (w 0x13fc39186c70e86 0x19437481b90976 0x1d43988a730bce 0x12f43a08e550d52)) (q (w 0x12f64df86728063 0x1ba4388823f19e1 0x14d449240318062 0x128e5dd84a28bab) (w 0x201415083430ce5 0x1c4452187110dd2 0x1d1a2f5c47709fe 0x17ac3a085c10946))) (q (q (w 0x1d1429a84ff1852 0x128e388803d0062 0x11cc3d88bc90629 0x1a0e27f88448bd7) (w 0x12f637484ff0979 0x11dc2f586830e61 0x30a46b485bd0e82 0x1d1429a84a30e96)) (q (w 0x9aa018c03d0062 0xa2432a44a38182 0xc601e84ff0062 0x1c4401882970a35) (w 0x146e0d98cba8063 0x13522f5ccaf16ad 0x296c2dc44d5839a 0x1a3620484548d07)))) (q (q (q (w 0x133418a839d170d 0x7443ee8ba9129a 0xbac30784df1906 0x14742e8838105ce) (w 0xccc01381088d8f 0xe7455984bd0822 0x2534266837f062a 0x76c0ec87dd046a)) (q (w 0x1b1c26f8c8303a2 0x104617d80310e92 0x8b465a897b0ca9 0xbac5b38ae51046) (w 0x1b4e258851d095e 0x2b94529824d157d 0x183c17385990daf 0x14741bf8ab30da6))) (q (q (w 0x222a2ccc3590962 0x16644de855d100a 0xf438886c70822 0x13fc28882f50d52) (w 0x12c428e82fb095e 0x276a208c0310e92 0x183c2cb88050dae 0x1034388803d09fe)) (q (w 0xc43a4851d0ba2 0x7442d484cc8b33 0xb2c2cc84df1906 0x7d401887490a3a) (w 0x1dfc0f545a985f6 0x1f740d8851d16ae 0x1aa625884af09be 0xbec30782e70b31))))) (q (q (q (q (w 0x12c42d484108b33 0xaa43194411895e 0x1b1e15189508b53 0x1d02369c9e10ca9) (w 0x14ac1d7836705c6 0x1f9c614853b0e8e 0x1d24614853b0e8e 0x1952171c4110062)) (q (w 0x1cc42398a5316b6 0x1d0428e850b06ce 0x13fc17185bd1ad2 0x10443a580310e92) (w 0x7d40ee859885c7 0x1d244568c4b0fba 0x104617d84110062 0x1554341452b85c6))) (q (q (w 0x16662cb8ba1071a 0x1cc42a0852b0bc5 0xfc52d86728a57 0x3214180874d0542) (w 0x1ba427f85270e22 0x8d42ac852b0726 0xb8c01887490abe 0x14ae27f89da807f)) (q (w 0x14ec46484830e81 0x14ac3a5851d0e8e 0x13741718711100a 0xc43a4803f09b6) (w 0x14ae29d8c288907 0x14fc3a585dd0e8d 0x134424187450822 0xf437482e3007e)))) (q (q (q (w 0xd3c0ca80fc807f 0x276c52986d281fb 0x294c2af42e389fe 0x27841808655046a) (w 0xc54275841189fe 0x20142748c148907 0xfc0188749052e 0x1d3440282e28bbb)) (q (w 0x14a453a8b790b22 0xc43a486e905d6 0xbec388803d007e 0xb8c29384828bc7) (w 0x1644307874d100a 0x1d2437485930b16 0x1c4401e803f0062 0x2fc1f942e38bc6))) (q (q (w 0x12f2241c40308d6 0x1d2460a89210436 0x1c4401e803f0062 0x2014208421b8bc6) (w 0x120c16b821b0e9a 0x12b4201831509ba 0xf437485810b06 0x147401f838d0e22)) (q (w 0x1d2417d82e30ba2 0xc44208421b8062 0x1d24388803d0dd2 0x98c30785dd0062) (w 0x178c01f82fb0436 0xa9e46482a68823 0xf415384eb0821 0x174428e87470a76)))))) (q (q (q (q (q (w 0x183c018874905c6 0xfc17d821b04c6 0x1dfc26c42a78bc6 0x305440f81d905c7) (w 0x183c153874d09d2 0xc43a4821b04c6 0xc62f182fb007e 0x76420084c30ab5)) (q (w 0x13a460a881f0b06 0x177417e403f8b16 0xc416c82e70c1e 0x13fc01e87110bc6) (w 0x14fc318403185f6 0xe92153c1e70437 0xfbc4f444118702 0x12f645d8471129a))) (q (q (w 0x2142c1840d0f61 0x2cfc0d2812b017a 0xe941d684bd08d6 0x103416985828987) (w 0x25345228315026e 0x11ac26180830042 0xe941c383ad097a 0x6dc3bc8230826f)) (q (w 0x22ec1e2894d1a56 0x1c03c804b167e 0xeb403283a5026e 0x1c742de8712826f) (w 0x10cc21a8618897b 0xfac1f4826a8987 0x17763e2876a89b3 0x178e17382eb1aa9)))) (q (q (q (w 0x183e08f81230c51 0x186638582a30df1 0x1bd438e8cfb0ee9 0x6bc294883c8c63) (w 0x8b6559822c8cab 0x306a1e9c34b07a5 0x3b12339cd8b08b2 0x18c43b846d38a3e)) (q (w 0x1a5a36bc59d1ab2 0x1c246ac847d1166 0x1bd4151803d05ea 0x3a7418a46db8e3a) (w 0x273a374ca0d098a 0x3a423d867d1056 0x1ba438e842d13f6 0x167470f84af0db6))) (q (q (w 0x1b6e36b851d05ea 0x1d2c374c437191d 0x1b6e01e8d590db6 0x1b6c3b68c1b0a55) (w 0x3a9a36dc03d05ea 0x356424f8c8f075e 0x134475b855e8e63 0x356464285a7046a)) (q (w 0x1c7437a82a3007a 0x1b5e36d84310dae 0x11c3b383850ed9 0x150429f853b0e7a) (w 0xf417a81ee870b 0x1b6e36b8775070a 0x136c36d8c9d0fb9 0x1b5c3ba803d1ab2))))) (q (q (q (q (w 0x3a2c6d346db8862 0x12bc0f782f51566 0xe1401e82f50db6 0xdc236dc6d70eea) (w 0x1541078e8b193e 0x14744568da70a16 0xf417a84af03de 0x1b6c0238393070a)) (q (w 0x156a0f7c6d70eea 0x136c68f8869198a 0xf46ac86db03de 0x7be36b87750e3a) (w 0x2f2a1c2c1bf0999 0x251c3848d8b08f6 0x1dc411f855b8a6a 0x7be38e82f503de))) (q (q (w 0x1b5e01e8d59093d 0x151e2ad8ca50a8e 0x32f22adc03d0a55 0x1d9c3b6882b0a3a) (w 0x30a429f853b044a 0x7bc35a8d59022e 0x151c3b8803d0e12 0x12bc26287dc822f)) (q (w 0x31cc1e48da11276 0x1b6e2ad876c844b 0x1dc408b8757044a 0x238c71041178a8e) (w 0x14744fb83c5173a 0x1c2411e817d0d2e 0x45c32f86db007a 0x106a08bc5470ee2)))) (q (q (q (w 0xf4729454781c2 0x45e08b873d0d2f 0x1c7236dc3211181 0x26243c84117822e) (w 0x14441128aef0ce6 0x14746c581ef06ce 0x8ba112c1171836 0xb0417f46738bb2)) (q (w 0xb062e980750ce6 0x362c60d83390ee1 0xb0219cc1170ba6 0x36043848d59046a) (w 0x1cf438e811703de 0x306c6c58c9f044a 0x23142854117822e 0x28c01b8192844b))) (q (q (w 0x11ec4648063014a 0xb060698884814b 0xce2384c3671945 0x174c5c14117822e) (w 0x1d0e17a86b48673 0x1ad23a2c4371251 0xcc084474783de 0x1f160c88b928e9b)) (q (w 0x1f9e62581dd0fb9 0x4223f4c4d11a91 0x1f8c1fa80bb016a 0xc3c01d8a5b0566) (w 0x1e0201dc4ed0622 0xc3c62b43f586ce 0x1fce2e982fe8fd7 0x1fd65a085bd1b2d))))))))) (q (q (q (q (q (q (q (q (w 0x36bc400c5d3093d 0x3a444ed48058b7a 0x9245a08ba10eea 0x201463087e71896) (w 0x14742de8d8b0ba6 0x16f440684bd1a52 0x356471d48059bea 0x174c03a84f8901b)) (q (w 0x203e17a8d8a89f3 0xea2411ce9b0979 0x20041d78827917e 0x141c3b889911bea) (w 0x34a42ec85170a3a 0x209a415c1e71046 0x2a842408ae50702 0x34a42ec88051d62))) (q (q (w 0x10340f388230eae 0x20ae41588278ba2 0xbfc25e4837897a 0x208c2e9883705b2) (w 0x20f62e988e6906f 0x12bc19084e506ad 0x103428683150072 0x31dc75789430b92)) (q (w 0x37d431880399a52 0x2d041df83b50cbe 0xebc62582230ee2 0x174c24f88371a52) (w 0x21965d086308447 0x145c2e48a5b0585 0x203443286310cfa 0x31dc6c588230ba6)))) (q (q (q (w 0x88c40083b51bea 0x7b2161c8371a52 0x20de625880d957e 0x88c17382c30ee2) (w 0x88e25e8d291b16 0x12f4411883d104d 0x1dd2161cd290a3a 0x20141c980510e62)) (q (w 0x22b425787570ba6 0x147428883811566 0xe12161c2c31a52 0x12bc270832118d6) (w 0xc5440287b10a1a 0x1744288840d0702 0xbac0fa8b670a4a 0x1d5c6948d8b035e))) (q (q (w 0xe1611182c304a2 0x201401c877f0b6d 0x77462a82510eae 0xb0c1c2824f1056) (w 0x16e201cc4bd0446 0xe42e6849b0862 0xe1412781dd18aa 0x18c411184bd0586)) (q (w 0xe66ac82c30ee2 0x362c17382eb0fe9 0xb0e150828e8447 0x12ba1c2c0650ce5) (w 0x18bc1d1850d099a 0x14942e885110b56 0x88c3fa82b703ea 0x290a2d5cd291b16))))) (q (q (q (q (w 0xe42de84bd1cea 0x2dd43aa82f50ce7 0x342d581d903c2 0x16f46948d8b04d6) (w 0x2a3413d82970072 0x1cc652187548b57 0x5760c8815d0cad 0x10c40ae8409114d)) (q (w 0x26fc6c981030212 0x16f437585ab0ba6 0x2c9c5198b950072 0x5c00f826b04fe) (w 0x23420aec4bd047e 0xd4c48447f58542 0x1d02402c103020e 0x133430a8e2b13ae))) (q (q (w 0x22943ac84af0546 0x6fc2a684d10b62 0x20140b3815d0d9a 0x364c2d585d90ba6) (w 0x9543758b950fea 0x1d5411f827f0362 0x12f401c85bd176a 0x1744291851704d6)) (q (w 0x5766948a33164e 0x16cc3ac82a30521 0x34400f80f50f36 0x34a42e8852302ba) (w 0x2e543fa8d930b56 0x95401c85bd0dd6 0x5765938a33097a 0x24e0848093020d)))) (q (q (q (w 0x1d543ac82a30ce5 0x31dc0498ab314b6 0x2e40598085011a 0x364c0ae8009001a) (w 0x12f46948b950fea 0x16f437585ab04aa 0x5766c582f50072 0x6845da807b02f1)) (q (w 0x79c03285d9164e 0x5741678d2903f2 0x176447541799b16 0x5740f384bd00ca) (w 0x2d5c4ce82108ce7 0x147435487e7176a 0x98400886730eaa 0x7d401c85bd02f2))) (q (q (w 0x362c0ae82cf1a52 0x19ce475875482f3 0xd408180990fce 0x2e405980110f22) (w 0x16ac2ec800904c2 0x362c0ae81f503ce 0x2e543fa8d931a52 0xe42de86eb02f2)) (q (w 0x5e603284bd04aa 0x5e45938bb50ce5 0x17640ae81e7059e 0xe42de8d291b16) (w 0x39d20aec4bd00ca 0xbfa0bcc0390b7a 0x1d3c09d83011a2e 0x12c09c86eb0d96)))))) (q (q (q (q (q (w 0x4e61c281e705ae 0x16f46c582bd0ba6 0x12f411f815d0072 0x174c0bc8b9f02f2) (w 0x13c364413b897a 0xe1611a8c82859f 0x142c0f384af045e 0x88c3f382cf0a22)) (q (w 0x34a428e80650bb2 0x294c44d8088859f 0x312c11a81388113 0xb3c5da840d0112) (w 0x12f46c582bd0ba6 0x16f409d875502ba 0x2260bc8d290072 0x1baa09cc11f02a9))) (q (q (w 0x4e473f89db0546 0x2e845da87590516 0x24474380970446 0x147425383c90496) (w 0xe42de8d8b0ba6 0x340468085097a 0x25e69480890012 0x16f404b87b50ea9)) (q (w 0x4ee2e984bd0072 0x2c405b8a5b0125 0x8bc0f382d718ee 0x364c3ac87f305b2) (w 0x4ec4df82970546 0x362c2ec85d30dd6 0x2140ae80651a52 0x224004800d011a)))) (q (q (q (w 0x16f404b8755047e 0x16f473a84bd0072 0x2266c582f50072 0x144428b851d19fd) (w 0x17642e9839706b2 0x25e01c85bd1a52 0x3a52058c5d30f69 0x130209dc5d302e2)) (q (w 0xa8c4ed415d89a6 0xea20bccba10eb2 0x1414284832115ca 0x1d446fa84c9099a) (w 0x1764117821b00ea 0x22401c85bd1a52 0xa2e0f3880f172a 0x1dfc52d838f18b1))) (q (q (w 0xa8c6c987590b6e 0x2242e983011492 0x1d544078e75097a 0x16da167c0390b7a) (w 0x13062d88595121a 0x140c5c684c90ea1 0x13043ac8b570a2e 0x16ae63b83a90756)) (q (w 0x2e5403a83b5012d 0x2741674097901e 0x34a404b8df50b56 0xa2c13884bd0112) (w 0x16f43aa825118aa 0x93c0ee81d10072 0x1ec447c4097846a 0x343218b2a813b))))) (q (q (q (q (w 0x12bc18a809d0c5e 0x1744286840d0702 0x25c0fa85251956 0x2246948d8b04a2) (w 0x25e01c85bd0dd6 0x174c7438a5302f1 0x934745831482f3 0x174c63087e713ce)) (q (w 0x1314257424f9a52 0x226c3ee8e610756 0x2ed42068179049e 0x362c73a80970a3a) (w 0x12f440780891a52 0x25e01c85bd0dd6 0xb641768e7f05fd 0x362c2e98235012e))) (q (q (w 0xe42de84bd101e 0xd46098656812f 0x365a0bcc2b303ca 0x2c2c0d3820115ce) (w 0xa5414c829f04b6 0x1d046908c370462 0x1c943a785d90fc6 0xac42de86eb0d96)) (q (w 0x93e61d85bd1b2e 0x2e842cb85230d05 0x12bc12742718562 0xb346c9823f0976) (w 0x2e5404b8b750eaa 0x12f42e981b9101e 0x34a401c85bd0dd6 0x296c2fc424f9b16)))) (q (q (q (w 0x195c1d587930f62 0x30d46fa823100d6 0x1d0469082950ad6 0x364c12782b30fc6) (w 0x2dd43aa823f059a 0x22469485d90ba6 0x25c25e880f172a 0xe42de86eb0372)) (q (w 0xa542b584be849f 0x10b2145c1b90bb2 0xa2c0688d21089a 0x93c26882c11b26) (w 0x6e425e880f172a 0x93e01c85bd0dd6 0x26d2145c5d30f11 0x147462583cb094e))) (q (q (w 0xa8c14586570e62 0x12bc12787591cea 0x12f44078d290976 0x25c01c85bd0dd6) (w 0x203c73a8800849f 0x37d2167c0390b7a 0x2241d783b50756 0x203c73a4089859e)) (q (w 0x2b92167c0390b7a 0x312c55f8c830446 0x1d4404487550a3a 0xe42de8d29049e) (w 0xe742854089812e 0x88c64184af0422 0x14746258abf15ca 0x84604480971a52))))))) (q (q (q (q (q (q (w 0xb641768e7f1605 0x8443aa880f1b16 0xe42de84bd0ba6 0x1d6465b8b568447) (w 0x33b42278a86849f 0x1d442578755049e 0x1fec0bc439d8362 0xe7419a8029049e)) (q (w 0x25c69485d90362 0x364c11f8089062e 0x203c5ca81b9059a 0x12f42e982110eaa) (w 0x16f43a882230dd6 0x30ec6cb40298072 0xc5c2ec87d28447 0x8443aa81b90112))) (q (q (w 0x93e01c85bd0dd6 0x9c40e181790445 0x362c2ec83470646 0x12bc04480971a52) (w 0x1d642e982cd1b26 0x6e46238df5049e 0x1d5411f86eb0ea2 0x12f401c85bd0422)) (q (w 0x88a04bc80f172a 0x362c01484f104e2 0xb346c984af1a52 0x8443aa880f172a) (w 0x1d6437584bd0ba6 0xe42de8751049e 0x174c1804029812e 0x8440588754812f)))) (q (q (q (w 0x2c625e80390b7a 0x2e542ec83b51849 0x1d540448317101e 0x5e601c85bd0422) (w 0x2b2c2db84c50445 0x10c420c41c399ce 0xcac3e68d210386 0x364c3ac81791bea)) (q (w 0x2c414b82a10546 0xc5c01484bb059e 0x34a46c586eb0112 0x203c5ca80390b7a) (w 0x10e43224029897a 0x2260148c288073 0x1a8a058cd5f0e21 0x1d4a0bcc6b3047e))) (q (q (w 0x15d41eb8757113e 0x10141fb41c38052 0x88e596873a8423 0x84656082110b65) (w 0x12c2127c0750d5d 0xb3e495890106d6 0x115219ac33f09ad 0x31d468f840b1082)) (q (w 0xeb41bf83aa867f 0xabe157873e873b 0x102e6ac85d318c1 0x344070888f0061) (w 0xa8c71981b90526 0x102c2af8e0509ba 0x34a446487750dea 0x157a227cc1b0e86))))) (q (q (q (q (w 0x113c46484e70816 0x26fc702440b9a52 0x8d46ac85d30dea 0x29fc023444f8816) (w 0x11dc69444bd9a52 0x29346988e328ad7 0x12c425e856b14b6 0x113c33e840b046a)) (q (w 0x174c454444f8dea 0x1bd420582351ab2 0x1d0c38e844f0eea 0x4d4311440b9836) (w 0x12f60c980a8889f 0x1764118823f0e39 0x132c27086308ad7 0x356420587710962))) (q (q (w 0x6dc0dc8e330652 0xca620587710ad6 0x197c19187b10755 0x19403a806b19fa) (w 0x1742194c3110652 0x132e2f58b571426 0x306c3a183290de9 0x113a194cd291192)) (q (w 0x384493444f8266 0x27ac52b8d691c66 0x30445888c906e6 0x34a422784b104aa) (w 0xbd46a183290c46 0x2c2c105456b9836 0x80417581a705ae 0x16ae14c829f0bb2)))) (q (q (q (w 0x16ac0ff883d05ad 0x35643af872d0db2 0x8fc6948c1b089e 0x2ac37a840b0ee2) (w 0x356452183290c46 0x350c2b5840b0ee2 0x15ae60d86f505ea 0x16ae17581f305ad)) (q (w 0x339c00784ed1591 0x350c166867d08a2 0x23243b885d305ea 0x34a460d840b0ad6) (w 0x9ac2d545bd8dea 0x15ac00685bd0366 0x34a460d8329089e 0x356420587710c62))) (q (q (w 0x16ec66543298e3a 0x337432d440b8652 0x13a440d83af076e 0x102c19485bb0ba6) (w 0x102e19485bb180a 0x332a2b5c3111191 0x92432d45bd94ea 0xebc1db84e70ac2)) (q (w 0x1724422881b0ed6 0x174c17585bd1192 0xca42dd8c1b1a52 0x19e42188bf68b7b) (w 0x2324273893f191e 0x102c17385970a36 0x306c69485d30b7a 0x1ba2205c3290b76)))))) (q (q (q (q (q (w 0x16ec205876f0ba6 0xa844d6440b8652 0x1a4c70282d90ba6 0x16ec3788c1b05da) (w 0x6044a845bd8652 0x381416c876f0546 0x1bc460d82ed0d26 0x16c22f5c3290b76)) (q (w 0x301415984e90b9a 0x19e460d82e705d6 0x17ac19485bb0b7a 0x13a4581876a89d3) (w 0x381416c85d30302 0x16ec60d82ed0d26 0x22a43b744e98652 0xe4c52a80508b7b))) (q (q (w 0x1ce403e87808bd7 0x4cc09a863f108a 0x350c093869302d6 0x11b44648c1b0262) (w 0x17e619485bb1a52 0xd5a318c07d0bad 0x323c0188431064e 0xbc2e985550816)) (q (w 0x13441628d688c87 0x323c2188357084e 0x32e4011801f1c66 0x18c467e8643014a) (w 0x17e43b58a7514a6 0x1bc427485d3005e 0x5ac09981350c7e 0x4c46a181270d26)))) (q (q (q (w 0x11cc46484771836 0xca42dd8d2916a6 0x91c44045f98b92 0x1ce41918e350ed6) (w 0x145c2fc865b16b6 0x4d431f85d90ba6 0x49c349816b0266 0x232460d81311a86)) (q (w 0x16ec694846d08e6 0x1df408442478652 0x109c49a80330996 0x1dba213c4310ba2) (w 0xed43b584e70f2a 0xd5c1d584d119fa 0x1bc42138019003e 0x91c2e88d110b0e))) (q (q (w 0x10c43f683af09d2 0x18fc4648b53191e 0x1a4c0b58133026a 0x306c0988d43024e) (w 0x174c19485bb1a52 0x35a42058cfc848f 0x232412383270646 0x350c349863f02d6)) (q (w 0x4cc0988127026a 0xca42dd8c1b1a52 0xc9c1918c508263 0x23242168009000e) (w 0xdf417a811482d7 0x28040b58a550f36 0x306c25883b50ed6 0x16ec46484770de2))))) (q (q (q (q (w 0x246288cfd0652 0x127c00381311a52 0x11ec34981810ba6 0x5ae69483290b76) (w 0x1bc42588a010229 0xa8466583290b76 0xbd40b580eb1c62 0x1bc460d8cfd18a2)) (q (w 0x1a4c0c088c90262 0xca42dd8d2908f6 0x201208ac009000e 0xa5c33c82d7106a) (w 0x8bc6e189bf03ce 0x350c32d8195047a 0x19400f808300fa 0x13a460d85d90ba6))) (q (q (w 0x11ec349818108ee 0x5ae19485bb1a52 0x4540b58c6115a1 0x4c423986f10ba6) (w 0x11ec34981811192 0x45619485bb1a52 0x301427684c106ad 0x69c01b87b10402)) (q (w 0x8c40358b0b0cb6 0x146c719823f0372 0x14452b8d430ed6 0x19e43b782f514b6) (w 0xa8414f82990546 0x1d6c25885d9052e 0x11cc37887290da2 0xe4c464847709d2)))) (q (q (q (w 0x306c723863f0156 0xca42dd81151a52 0x1a4c0c0809682d7 0xca42dd8d2908f6) (w 0x1dac29484a6834f 0x69c11a823f014a 0x350c6e1865b0f62 0x391c23b84730ba6)) (q (w 0xca42dd8d291836 0x29660d82f502d6 0xc7c3c087ad15b1 0x34a44648473014a) (w 0x2e443a82d6814b 0x5ae2748c1b0bb2 0x1e471a88f30461 0x6e40b5863f06d2))) (q (q (w 0x12c42ec84a91c66 0x45409884730de2 0x232418f80a500ca 0x5ae19485bb1a52) (w 0x38d432d85d50ed5 0x34a4239836900f2 0x1bc40dc80a500ca 0x18fa0d3c3290b76)) (q (w 0x12a471981a704ee 0x29408a81310962 0x16ec69488c9063e 0x38ca0b5c16b0652) (w 0x14452b876b12aa 0x323c21884370ede 0x294032816b1ad2 0x12c42ec85d30726)))))))) (q (q (q (q (q (w 0x1a4c0c088c90de2 0xca42dd8d2908f6 0x7fc10a8a0e80a3 0x211416b876b1b8e) (w 0x232400683730182 0x33f423d86930302 0x16ec274813100a2 0x2966948c1b0652)) (q (w 0x1dac500889d1c65 0x7f46a1884500ea 0xb5c2d582f503ce 0x232437884b10bb2) (w 0x33f423d86930302 0x306c274813100a2 0x454052863f1a52 0x1dba028c3290b76))) (q (q (w 0x9ec2cc81318f4a 0x6e40d98b2716fa 0x23242588a291c66 0x29413581b1037e) (w 0x95437887f50cf2 0x45417a8d4300a2 0x16ec6948c1b09d2 0x3254098416b8652)) (q (w 0x28a471981b902d6 0x95446486f10962 0x6fc0d98b2716fa 0x294028826b0362) (w 0xca42dd84e9022a 0xca42dd87191a52 0x29652186b280a3 0x1c6208ac4370c65)))) (q (q (q (w 0xbea098c6f90b86 0x289c256416b886e 0x7f65978777034f 0x8562c184310c39) (w 0x358a123ca7f0c05 0x170c32d427788f6 0x26e446443298c9e 0x109e2e98c8e8817)) (q (w 0x132e34385c30d25 0x132a274c1810261 0x1ef427485d588f6 0x17e423d82728bf3) (w 0x39d42e08e7c84e7 0x9cc2fcc5f905ea 0x187607b8d8c84e7 0x3a62144c5e70511))) (q (q (w 0x14cc1dc46318a82 0x190e0068eb48773 0x22720b9c1730515 0x12d426a428b8a7e) (w 0xb362f482cc89ab 0x24f204ec3110139 0x64472745e982e2 0x6460c88e6c8ce7)) (q (w 0x4ea0e2c5e50389 0x1794614413b81ee 0xbfe01e82fe8bcb 0x3ab22f0c5e10fa9) (w 0xac42cc468382e2 0x179e2f3886e8b33 0x118617f8461045d 0xbf4364cdf30e31))))) (q (q (q (q (w 0x1b46374871e8d97 0xca236cc5c10ec5 0x5ac213432993c2 0xbd420982731ade) (w 0x232422889a68e63 0xa5c12347398b16 0x1ce46d282731486 0x1443de8817095a)) (q (w 0xc76218831c848f 0x91e17a82470e61 0xf546bf808b1b9d 0x91c028858b0b06) (w 0x174c428473185ea 0x25a42c147398542 0x35bc24787390b0e 0x91c6e780d70e62))) (q (q (w 0xbd46bf841300a2 0x123e21b8948848f 0x1cc639485c30df5 0x91e17a82470261) (w 0x10dc213c273084d 0x3841ea848e8e73 0x123e6bf82471ae2 0x161c2d2841302d5)) (q (w 0x174c151848f0b06 0x5ae6bf813100a2 0x12b41ea831d159d 0x35bc40b858b0b06) (w 0x35fc3de8d7102d6 0x2faa0b5c24700a2 0xb5a18ec2eb05ce 0x2de4241838d0a5a)))) (w 0x250c25684db063a 0x14440b858b103e 0x247c16b0826 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725388294),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(14,133605294268622),(20,16242131067),(24,1753174),(28,684626314170916880),(29,9187568535829147361433),(30,129),(31,1121529914052722857),(35,136905372663886),(40,16242262139),(54,999534),(68,133055537741934),(69,47834259185689),(73,65288783350142316842197135),(75,553978492052963360),(78,1040445326866129038),(82,8855148759859595575326),(87,534854176828936409132123234440),(88,8043744249685446492182),(100,64383048328715367900954771),(106,117658348617751),(110,117570471175457090184601610),(126,4239521313466483597906754623651984),(127,62127709102109),(128,136904768463029),(136,655392),(138,66528238821432),(139,16241868914),(146,8966104026352293486731),(148,8855279415932480438384),(150,972895731106586825),(152,128655343706176),(155,8966158071747181101254),(156,56826413324833400558870668),(157,9150566912904709529625),(158,1115158413909048965409736184528169674993803290),(159,716158662817660982),(161,8855274860649296363552),(162,720928),(165,9187577554025263595719),(168,1053962169773678616),(173,128657491189814),(174,4464621033075656671287),(180,86871888822305),(181,1053944579332464727),(183,4722659247085215539225),(185,553978492052824081),(188,131951998935070),(189,9150670557278186832060),(190,4722659249284238778385),(191,10470162465),(193,8855121781696299016225),(194,79169132437529),(200,8892037792791872520332),(206,194621209395299),(207,74962256293718157952106630),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,1053967122073051335),(212,92918531571846),(213,95117554827398),(214,99515601338502),(218,62127709175822),(221,10847144912192706764806),(223,11275657350),(224,15436415143),(225,599233709217874405780867440690),(226,4464621020978478514208),(235,1712160),(244,495428397825368102),(245,1121528813870317737),(246,1085496716839944380),(247,16241647730),(248,10994736881380184383498),(253,102266125508746),(254,8966171582546667298994),(255,128654404575370),(260,1777696),(261,94015626543118),(264,9187568539678109270162),(266,73450250374370499182403640),(268,515044717463179285298995609736),(269,56628540211242),(270,7674696810111240904840),(271,1121528813870096557),(272,48384350765126),(273,131955220398129),(274,581900130225998084411711160368),(277,302092130298515737634545066010),(278,1121528814138654798),(288,4722875448456779128849),(289,4722659247084745785361),(291,1053940180010885207),(295,1035914782559559695),(296,16107577488),(297,8043428993313618387003),(302,9187564034978701623374),(303,11289920815357093109778),(307,102266662445202),(308,133053390684339),(309,133052988022930),(312,9187537022175688433817),(313,15704481825),(315,14698135585),(320,1094498968963571893),(324,7583563793),(325,56628540162062),(326,1121523865060966552),(333,1121515068296486990),(334,1349350271549453782985492284628224285367124002),(338,132505849700497),(339,94015156838448),(343,74961001383615020375736345),(348,16644513944),(349,1121528813870399654),(352,292764214899236889),(353,292764215704600601),(354,468430991934480439),(358,508942495712010265),(359,73148535450834849361936523),(360,136905507037410),(369,16175014064),(381,14362820694),(383,35738154827808),(390,111608618246226),(396,47834058006550),(398,124807254859944),(404,579412158749386351416747417632),(410,297137347494756763937762803746),(411,1035947225669755014),(412,67627549057056),(413,891353100192628361903986769958),(415,75264524642103368145567896),(417,1121529911569744025),(430,12175328519691929477130),(431,133055269986450),(441,8634062630277010899082),(446,16644243513),(449,614091105900292572028834799814),(450,1085496718316085297),(453,435806883542358030672054009992),(456,15436726394),(458,62127709175878),(459,495439944778072078),(460,495439944778039310),(461,495439394686681102),(462,113813212414094),(473,102266997989527),(476,508950193299922958),(478,16617155297192223428673112734328700945),(488,114912791167120),(489,1080983221607956624),(492,83568722706455),(493,127558852821031),(506,1058466322848489614),(509,70374650413088),(511,1116979577060073505),(515,1121524415823773900),(517,1085497268072308902),(520,114363102503110),(522,8560329705974331482318),(523,48384350765078),(524,48384350666774),(525,47834259308566),(531,15704481880),(542,72845455022299458979495961),(551,8929210522808557289586),(553,14563532854),(555,136354006220952),(556,1058466322915647630),(557,9150553451042148909206),(560,463043377573797680209448927246),(561,86865781112865),(562,5906235424),(563,4501523517975896342554),(577,14363025563),(578,9187568539678377894089),(579,126453501190160),(580,1040450824827379878),(581,4464503914743111925791),(582,129206173802666),(583,75264266320130692130758743),(584,463918595677175839),(585,3800425643785433899033),(586,70376932106271),(587,8080642293117190619286),(588,8590655568),(589,5906112544),(590,9187573055373639557289),(591,8590589984),(592,136353266909241),(593,133055068405939),(595,1085497266461343889),(596,1040455773166624902),(598,15705358563),(599,16242229475),(600,16242262243),(601,4501501008774590709819),(603,4243043903368260198426),(606,515036254908655010448426500232),(608,1121523864255914168),(609,15052993573043837698114),(613,1053944577856069660),(618,277330306866150144393750085666),(619,297137347494716231541116469282),(620,986406530055569587),(628,1053944575640739869),(636,599200157689443802447736078367),(638,35737886261265),(639,14362001441),(649,129207784546474),(652,269902968788123804504984715298),(653,1121528264315601077),(656,1085496716772851885),(661,8590934123),(662,1080994218401956011),(667,128658297176175),(668,70376932335695),(675,391858252256043039),(676,120410416431246),(677,113257281847400),(683,1121528812326559913),(685,999531),(693,1794261),(696,75264192533105464797053010),(708,1675403390463148084),(716,9187564019034038345881),(717,136355885498548),(720,70376865177688),(724,544999332492271641),(725,842270998464249995),(730,1121530461661241528),(734,614088986368839972324651696160),(739,20439192892361412631107624969131540538),(746,1053962721811193884),(747,1085481323139809415),(749,1058470171944542378),(750,8855491059270000443406),(751,66526359715872),(752,544997684231733304),(753,1080967826968477808),(754,67078330368065),(755,62129789829137),(756,70374582902809),(757,1121528812796502220),(758,14351864145614343323654),(759,8486466158039661658246),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,14315123789751604543522),(763,15089887040847405711394),(764,128657491189793),(765,14647165183078376472610),(766,14794739135668052885538),(767,13097638688034136662050),(768,3186983),(769,136905506881720),(770,3186987),(771,3252579),(774,3186995),(775,8855279414832968810608),(776,495431695957483537),(777,711649014735487006),(778,391843957598208031),(779,2434166482744992868098160277864488),(780,1116994966062047287),(782,2214846489),(783,1035908187906162790),(784,3252585),(785,1089951383434608754),(786,999537),(787,75264635318065312367788238),(788,1080944184179867760),(789,8892393622247847968974),(790,1116991675178483832),(791,119860593516682),(792,43435675926559),(793,66528238829624),(794,5756041752418271633441),(798,1116972981198831736),(799,1053922586415644778),(800,62126769389606),(801,8634062628076712550547),(803,85772108693537),(805,75264635367604908268863694),(810,1117025214175510701),(819,684627416971264024),(825,596734554919356978718689050764),(833,62128245694489),(838,119311374549144),(843,999503),(846,14161633480),(852,1090003616210059433),(861,80273610948662),(862,837749804301860922),(864,576496490458120209),(866,927821796849270862),(867,544971293066715168),(868,128657491189824),(869,70730203804400320380338208),(870,981864992377716826),(871,98968060395688),(872,1116963082171056160),(873,75264524660117768534352077),(875,16241279056),(876,1053968764897116251),(877,1085494517682487497),(879,9003105606939157643476),(884,70376865062944),(895,1117010367815032890),(900,1058470171944542347),(920,128655343706179),(924,128651115831383),(930,544997683157917728),(931,16241279006),(934,65289410679054060817121415),(955,1094495120471548102),(956,16107307057),(957,131956832059503),(959,1777873),(960,113813011112078),(961,70376127029307),(962,16108011631),(963,131946697375776),(965,495452590436827191),(966,534855084593230290777869066390),(967,1117024659184681049),(968,770202407363797126),(969,1058459725644046478),(971,1117012018828288152),(972,1094503917638443206),(973,119311441690777),(974,576509136184016927),(975,48383880863775),(976,7969961829223145652376),(977,1080950781651853342),(978,544971292731129894),(979,74962330121229603585056975),(980,972895730972352647),(981,119311240405195),(982,977397681265098894),(983,495453140528414775),(984,116562259992721),(985,954876934080757899),(986,576522879072927776),(987,1080949679992578107),(988,954876934013632657),(989,1040450275608043655),(990,128657491705979),(991,131957100691567),(992,1049465171377447046),(993,972895730300936330),(994,65289410557456870878118033),(995,986406526565662867),(996,1094503917571096746),(997,1094477525801844870),(999,65287897906425678936473735),(1000,118211527385238),(1003,7969961830324536705174),(1004,102266997989522),(1005,16375980203),(1006,132506923630800),(1007,132506923385002),(1008,1040449725315334286),(1009,1121523864993988761),(1010,136905506832562),(1011,132506923434153),(1012,1049405239469809719),(1013,118210990121095),(1014,70374113148959),(1015,8929260079443331440723),(1016,707150362641645626),(1018,292764215704543257),(1019,80273610948672),(1020,1040449725382910154),(1022,119856968712225),(1023,118211795427475),(1025,544997684567400496),(1026,7527100332376132337812),(1027,986406530122899655),(1028,136353803870262),(1029,1121530462063755417),(1030,1085496716839846064),(1032,1121515068162900152),(1033,716152614697943104),(1034,1085495067773894856),(1035,136905506963634),(1036,1094504467595583658),(1038,70730204155680543035883546),(1039,136905507012824),(1040,1080947478889095201),(1042,16174915760),(1044,7674777888648294695046),(1046,13825335360),(1047,12080865429),(1048,136349643120727),(1049,1121528809910419486),(1050,116560246309013),(1051,132506923270320),(1052,8892371093803075444872),(1053,132505111175335),(1055,1121529909959033000),(1057,16108044399),(1058,7583948832),(1059,66528238559257),(1060,129206173802669),(1061,131955691233424),(1062,544983387358937113),(1063,1040445877024571527),(1065,517946946456313882),(1066,6494024117452704669832),(1067,16644513965),(1068,101716705247376),(1069,15436554407),(1070,118211594518678),(1071,7489927593560938135594),(1072,126458467663911),(1073,1022377595465416742),(1075,69520097528284510842994736),(1077,968387732895285383),(1078,65289669010057027776749704),(1080,9187577558973267247304),(1081,113808983597127),(1083,149740858133950313615905911818421281112070),(1084,252231818252902425),(1085,455612715245090992391564951686),(1086,1117021357562339383),(1087,896276805899272230),(1089,936862532081139847),(1090,292764214899187734),(1091,98410049232918),(1092,5906112541),(1093,797207507151290400),(1094,1116976274834137143),(1095,128107534688406),(1096,8486470663288824971407),(1097,986402131404865678),(1098,1040445877024710791),(1099,56628607377430),(1100,136353804386393),(1101,132505379938511),(1104,129207784136843),(1105,1058466322848465038),(1106,129207784038539),(1107,1098998170074448028),(1108,4722911454162376327200),(1109,968361341193633816),(1110,132506923581610),(1111,1089990971020664967),(1112,98416425255046),(1113,4722659249284775673885),(1114,1080966174814453809),(1115,517946396499173414),(1116,50032745603098),(1118,711635265403674654),(1120,1085481323207401670),(1121,4501523521823851372599),(1124,1794248),(1125,986406529451647123),(1126,1117027414004408500),(1127,495452587550965774),(1128,252231819058208793),(1129,517946396499173398),(1130,83016886444070),(1131,1040450825364299978),(1132,1094498968359354514),(1134,127008760782983),(1135,1121528814205796553),(1136,113260302041103),(1137,1085497268072218825),(1138,62128312811537),(1140,8597218685024632193230),(1141,508967235394813966),(1143,1040449725651321031),(1144,1058466323049865370),(1145,131951059542065),(1147,136349642858551),(1149,71032730763035317487394954),(1150,14161641672),(1151,1094495120404332698),(1152,1040449725315760270),(1153,114363102093451),(1154,968390482010407111),(1155,118211594215559),(1159,1085485721589465289),(1160,9150670557827942711496),(1161,851282596235452572),(1162,117657945956491),(1163,118211594494102),(1164,599232500292500697545736077446),(1165,936862535235395735),(1166,968387729405624455),(1169,1121530462130905259),(1172,62128313196576),(1173,1040455773166624934),(1174,8590811195),(1175,7637843847213575487627),(1176,1094495120471548054),(1177,968386083359498375),(1179,133605831172309),(1180,553978492321464352),(1181,1058466322915647686),(1183,67625803841561),(1184,5839020054),(1185,136905573990569),(1186,79168461332495),(1188,553991138517336086),(1189,120410617782426),(1190,127007620407462),(1191,1099011915513651410),(1192,544971293066723360),(1193,14361845782),(1195,109412682498185),(1197,1121528813870252208),(1198,72845455022300008735309849),(1199,109407313256470),(1201,544997684231471129),(1202,47833453682713),(1203,64987548258139110620332170),(1204,116004383023126),(1205,1040449725517127830),(1206,1058466323519627465),(1208,129207784661197),(1209,129207784562893),(1210,936862535235395729),(1211,62129655578703),(1212,47833453879321),(1213,495439394686361617),(1215,463919145969901590),(1216,9150666037725439205408),(1218,1062978719843827884),(1219,118761685926023),(1220,114363102478471),(1221,1080949679992610849),(1222,8486475169637500305608),(1223,8486466158589753508040),(1224,62129655373889),(1226,463919145969926223),(1227,1089954680358510679),(1228,463918595878543382),(1231,1058472916629209118),(1232,508967238280683537),(1235,1121530463808970968),(1236,534855084408654759800486330503),(1237,8671005660219488985293),(1239,544999334170386519),(1240,1058466323049701515),(1241,4058752127208774099023),(1243,132506990280809),(1244,1085497268072161446),(1245,1040450275608510671),(1246,1121528814205984976),(1247,4722659247085215547417),(1248,549489187821445149),(1249,136905506963666),(1250,16309305557),(1251,133605831123122),(1252,70375925571663),(1253,70730683825120790760251596),(1254,8634058125577939419334),(1257,8966158070098450620623),(1258,70126220870273081181192336),(1260,128654404575375),(1262,72846340893923491622494343),(1263,851246854389039136),(1269,986406529988247702),(1270,7896134291937579958322),(1271,118211594018951),(1272,8486466131094915186738),(1274,972895731106177177),(1275,1638557),(1276,1022384193340588082),(1277,8929206035155875692742),(1278,8929264583050610270409),(1279,1085494518957547718),(1283,1121523315976626377),(1284,1040450275608436886),(1285,465521373494125413362618785932),(1286,132506990485703),(1287,132506990485680),(1288,968386083359547545),(1291,1094504467595583690),(1292,133605831139541),(1293,1044962121573015718),(1294,133605830860978),(1295,1085496717980950733),(1296,1085496718316495056),(1297,70376126898235),(1298,103916332474506),(1300,127008761258150),(1301,396364601467789343),(1302,1121514518809747640),(1304,1040450275608019079),(1306,1085496717242679497),(1307,132506923507913),(1308,4538426026514629189654),(1309,133605830910133),(1310,72846488431799445993480224),(1311,896308694488260742),(1312,1089990971021205705),(1313,62126769504288),(1314,14698479773),(1315,1040450275608092807),(1316,508942495712018457),(1317,127558852821160),(1319,1085496718383489169),(1320,1085496717980852429),(1321,132505379938449),(1322,136903762043084),(1325,136903761952921),(1328,1121528814138753193),(1329,97318256050320),(1330,73450582456301171074187318),(1331,914291202865094670),(1332,8892393620597372199057),(1333,136903896277207),(1334,14228791496),(1335,136904835915995),(1336,1121529911972421813),(1338,134156593365165),(1339,711652314142883979),(1340,1427411047019658689603035964989734754109947938),(1342,8486479672687237652682),(1343,136903896277145),(1344,1058462474557808840),(1345,1058470170803519626),(1347,1121528264047395029),(1348,9187564034978970435768),(1349,136905641001160),(1352,1058466322848104590),(1353,114363102224523),(1354,70730204160228680669446282),(1355,1117025214511390934),(1356,10604380193),(1357,1090003616747274442),(1358,11275657359),(1359,11275657355),(1360,14631379100),(1361,14564286664),(1362,8855486620551492485288),(1363,1058460275534192779),(1364,1121529913046376658),(1365,1094495119531794579),(1366,9187564043225576104141),(1367,1058460275534569670),(1368,1094493471136538771),(1369,132506923507916),(1372,136354006221005),(1373,614091105900292572029304602831),(1374,103916332540050),(1375,132506923376816),(1377,8523368657784717525126),(1378,1044962120431968425),(1379,9150666051479267909830),(1381,1121523315305160857),(1382,130306356682952),(1385,517963990832963606),(1386,5903674262249538740366),(1387,8966090515553747280019),(1389,8966104026902922125513),(1390,1085487371528036553),(1393,136903694680245),(1394,129756399468732),(1396,136905574121681),(1397,133606502006965),(1398,83016886444082),(1399,132505849700559),(1400,1022377595532795942),(1401,74962367014719950362837190),(1402,116009685147786),(1403,75264155635160452833616006),(1404,579421832554398342737652990090),(1405,1085496717980688557),(1406,576508586428203033),(1407,495439392941621279),(1408,8523368657784717566090),(1410,14315123796898967068706),(1411,98967590600758),(1412,11031603344631304355874),(1414,116010960453811),(1415,13825335350),(1416,1094503917571219669),(1417,133605831155925),(1418,981904030141407378),(1419,62871485144761566481203340),(1420,932325396946477110),(1421,7674638245172531699743),(1422,1121529913046163637),(1423,1085497266528559277),(1425,7674777865008324853814),(1426,1040451924674601159),(1427,134706416214162),(1428,86871888756769),(1431,1094498968963571890),(1432,968388282986668167),(1433,8966135553749580988562),(1434,1067455927970775194),(1435,91816603287566),(1436,113260301385743),(1437,91812912316438),(1438,8043748777478558138458),(1439,127008761233542),(1440,1089970077414260850),(1441,8929061900173704495227),(1442,1040455773166575750),(1443,981899631557959818),(1444,5903674262249538699403),(1445,1040450824424702118),(1447,1049399193229869094),(1448,7711459682873678921864),(1449,16242073755),(1450,810742502202261534),(1451,1117025764334076084),(1452,98967590600768),(1453,70374046040081),(1454,113260167282721),(1455,8523413693231168536710),(1456,1094503917571063974),(1457,1035945567341568064),(1458,1094503917638443174),(1459,1117025764266959021),(1460,119861130453138),(1461,129207784284330),(1462,131957100494959),(1463,131955220938833),(1464,8854982147564640862233),(1466,132506923630768),(1467,73450730012249808406995078),(1468,136905507045564),(1469,927798153926205494),(1471,47833453633558),(1472,7969961829221736317074),(1474,62129386946608),(1477,932325396946477086),(1479,1085494518957547689),(1480,8892141388778314014750),(1483,35737886392352),(1484,1121528814205984944),(1485,132505111339181),(1486,1121528814205788361),(1488,136905036882101),(1489,67625804111897),(1490,1121528812863619241),(1491,5906112537),(1493,1121528813870317781),(1494,5839003673),(1495,136903694917801),(1496,136904768684213),(1497,4243192539750297198647),(1498,134156593750204),(1500,9187460452737296728210),(1501,136905507037415),(1502,1094503917571219657),(1503,119310971953294),(1504,131955220422710),(1505,129206643695786),(1506,65288783476248604570755208),(1507,113260301303823),(1510,75263159357832243644145800),(1511,716156463526002742),(1512,614088687900872197106937569428),(1513,119311374590104),(1515,72846488431799445993488416),(1516,70374851805216),(1517,9150670554528199868616),(1518,85766202204185),(1519,9150666051479267508390),(1520,8966180598543021457585),(1521,8671005660219421343883),(1522,8634098664021563957402),(1524,1117025764669620397),(1525,124806650757288),(1526,98967590600871),(1528,1099011914909573335),(1529,1094495120471548039),(1530,1022419930287661190),(1532,136903225057464),(1534,8486430102296889712670),(1535,711631420401696798),(1536,1121528813870252205),(1537,936862535235281035),(1539,98967590625448),(1540,927840490828922958),(1541,126457662259239),(1542,517972787999858743),(1543,15705358447),(1544,1121528813870399656),(1545,495422349840211985),(1546,136905507012792),(1551,128655343140907),(1552,8188272750),(1553,1116994972370542650),(1555,136354877866023),(1556,8590934126),(1557,1085481323140030609),(1558,1094495120403939478),(1559,1094502817254269129),(1560,1094495120404390089),(1561,4058639521273291726862),(1562,463924643528040503),(1563,391843957598109727),(1564,576522879072960568),(1565,129207784399021),(1566,544992185599582233),(1567,4722659249834464370713),(1568,968367938397724810),(1571,43433930833951),(1572,7564011834922329391252),(1573,132506923434160),(1575,576510785451450397),(1577,15705161839),(1578,131953811923116),(1580,72543223797119520225738892),(1581,9187406391946964574286),(1582,101712409403424),(1583,463918595744325646),(1584,14026801184),(1585,8855486620552029077654),(1586,90069032322399539177029670),(1587,9039999101135031689382),(1589,1040445877024596103),(1590,1044962122311016615),(1591,1040450275608486038),(1592,1058466322915647623),(1593,1085487920612253835),(1594,1121530463808970936),(1595,129206509478058),(1596,1085496716705767594),(1597,1062978719374221482),(1598,1085496717511073962),(1600,8966135553199758000274),(1601,1085496718316142761),(1602,544971292731113504),(1604,132505849536688),(1605,136903761567897),(1606,508942495779258400),(1607,8590655520),(1609,1053959973032124502),(1611,1089988770051088470),(1612,8892398123648451748008),(1613,4243251068951186563121),(1615,132506923524272),(1616,73450914551752541345202310),(1618,8188182593),(1619,1058470171944542394),(1621,129206173704365),(1622,72845455256526777952116878),(1623,15839207605),(1624,136905506619549),(1625,900823841806647468),(1626,1085497268072161425),(1628,1085494517279621265),(1630,1085497268071800977),(1631,806210858115325990),(1632,130304208887976),(1633,680106771759169623),(1635,1085494517682217105),(1636,8523382168583599734931),(1638,576496490458112017),(1639,806192165813674015),(1641,75264487744112721952964777),(1642,62127708823577),(1643,1049431081818857606),(1644,15436726383),(1645,1121530461996646552),(1647,1121528812259319953),(1649,1080977166172602400),(1650,8671010164919097753807),(1651,136903694655641),(1652,75263602025642968384438417),(1654,1058470171474780360),(1655,132505111232685),(1656,56628540211214),(1657,4464503914743112024095),(1658,1085466478256726161),(1659,15905710144),(1660,130302732001310),(1661,544997681681326112),(1665,16107815023),(1666,1116971876787626000),(1667,1085481872895901865),(1669,113259361861647),(1670,1085496718316085393),(1671,8634058124475138834462),(1673,136902889349273),(1674,8855419025868774957083),(1676,1121523864994152632),(1677,1012665177679282903948303024157),(1679,1121528813870317752),(1681,75264155639664602150125704),(1682,35737886392351),(1683,499930348655091734),(1685,133606770761839),(1686,1089984372004577358),(1687,55617266144289887205113992),(1689,1085494517749383337),(1690,9150620954450232475679),(1692,1121529913650028701),(1693,62870046285209169762017416),(1694,62126769537056),(1695,544992184123187250),(1696,69519064343939762495045662),(1698,85771571175457),(1699,1121529912375025817),(1700,544992735355478071),(1701,1080992568060108912),(1703,1117005962520567865),(1704,9150395803062139101241),(1705,1121530463137374361),(1706,1080962878159519856),(1707,131951865233441),(1708,16241279009),(1709,127008760709191),(1710,7711567773113227837576),(1713,10604478497),(1714,102262836715584),(1715,98967926169768),(1718,544992185599778838),(1719,1117021362931589240),(1721,927843788423381007),(1722,1117021365079072888),(1723,65288156192370657376403591),(1724,1035947769317908582),(1725,1053968771272630374),(1726,8966099522201434030248),(1727,128655343706166),(1728,1089973375009251358),(1729,981886983952359454),(1730,9150639022728100642926),(1731,8670956114573656211590),(1735,86871619674145),(1736,981886983549706264),(1738,119859250683958),(1740,8855473044873370263623),(1741,9150666037730405777440),(1742,10201727009),(1743,1080949682677350433),(1744,8670987648569691291786),(1745,596747853951963501626255376520),(1747,1085496717980680364),(1748,1053968769125146726),(1749,7563930766829495091339),(1750,1035947773545898086),(1751,1089984369185931345),(1752,1058470170803527819),(1753,9187573047676051587223),(1754,981897980947685454),(1755,8523373161384681005198),(1756,70125667485965818562920584),(1757,1080981568514555993),(1758,8966104026349407748235),(1759,1117005966950203407),(1760,50033282474013),(1761,576496490189676561),(1762,43433930866702),(1764,1089973374069727248),(1765,837753101829955608),(1766,1089973374606598168),(1767,1053944577587634200),(1768,981886983012835344),(1769,508967233582784529),(1770,435803256506617749804300730504),(1771,1117024664419237999),(1772,8486484144393913065499),(1775,1089997566144110694),(1776,1080966173405634672),(1777,1090003063702249584),(1778,1117024663345430617),(1779,1116994970424639603),(1780,508963388580814862),(1781,10604445729),(1782,515036254908636992201424986248),(1783,102264782405665),(1784,8855473063568490938479),(1787,1058460275534078091),(1788,86321931624585),(1789,8188207169),(1790,8043618165941666365563),(1791,55616380669045303061651592),(1792,133605092925618),(1793,56825306493165181198278796),(1795,119859250683968),(1796,113260301500449),(1797,126454441230369),(1798,711649014735487009),(1799,981886983952359457),(1800,1080983769819603056),(1801,62871558931738411075223692),(1802,113813010751630),(1803,1117005965339533344),(1804,120410953367702),(1806,8634112134683976319087),(1807,9150675064176684843194),(1809,1085496712611577990),(1811,1085496717980704954),(1812,131955221004366),(1814,1035945575864393792),(1815,132506923524303),(1818,1085484072322023622),(1819,1085496717980950683),(1820,133605830647955),(1822,83572547919905),(1823,1085496716705276043),(1824,73148683042801838890008711),(1825,72541379032618710876815390),(1826,936862535571259531),(1828,8892371093803142553798),(1829,8634116677871190278351),(1830,936862534430195883),(1832,7637672709877644050571),(1835,70730536206127803474788490),(1836,9150269678076404564000),(1837,73450766923757856256327884),(1838,4722659247084141748241),(1841,131952066560058),(1842,8671010166567827783815),(1844,534854175943384603354314457224),(1847,1049395343865274423),(1848,118761685377159),(1849,128649974259743),(1850,119857371365409),(1851,113259361976353),(1852,119856431841313),(1853,1053921484755968033),(1854,128653464518689),(1856,1058456975589851235),(1857,128653061865505),(1858,62127709102111),(1860,126457662529600),(1861,132506923409581),(1862,1089984368112255090),(1863,463914196019838993),(1865,131956831289383),(1867,119857237147681),(1868,495439394686681119),(1871,65289927079803932852248712),(1872,599234011929395066451616743510),(1873,8523413693781327315078),(1874,128656685875321),(1876,1058466323519627468),(1877,129207314882767),(1881,8634058125027579117706),(1884,968361341193633856),(1885,9150269669832617623577),(1886,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e403a823508c1 0x18443c086610e7e 0x79c3ed852d13b2 0x11ac23488c905ae) (w 0x9cc2ec85d108ee 0x19444946119aea 0x211411f84610e7e 0x1d0465a8de48e83)) (q (w 0x11a44648ccd0cc2 0x184416c85cf08d6 0x17642e98581095a 0x5ac209827300a2) (w 0x91c35b8d750e3e 0xb5a308c431091e 0xda444985cd009a 0x9043304741826a))) (q (q (w 0xebc44d87b10ee6 0x11a44c442418ba6 0x1dbc3a0863d0482 0x35d430883e307de) (w 0x10c424782470d6e 0x33a3a0c05102d6 0x42408582d70282 0xadc44681e705d6)) (q (w 0x6c149823317da 0x1d40db81bd15ea 0x1da42678b3f000e 0x17642a383170636) (w 0x1bdc070871f07aa 0x5043a0873e8283 0xf8c30885930af2 0x123c35b8d7507de)))) (q (q (q (w 0x5ac12380510862 0x1adc51586f68283 0x18460a083d5048e 0xc543a0c38d16f1) (w 0x1d0e27184e1063a 0x7fc01f8a9f0999 0xc543ed852d068a 0x2de4241838d05ae)) (q (w 0x10043a1858b0826 0x5ac40b84ad091e 0x3544a4452d80a2 0x3054296831d0566) (w 0x123c25684010e86 0xf540a08611102e 0x5ac123841300a2 0x123e2e685828283))) (q (q (w 0x35d2213c431084d 0x1440a087e51192 0x1adc74287728a5b 0x5043f2871f048e) (w 0x8d459b461180a2 0x172450789b900ea 0x91c35b85d90c22 0x161425687e50b06)) (q (w 0x184629680510282 0x1dcc032823f08c1 0x90423688e30756 0x1cfc19085c9026e) (w 0x1614256852d0c22 0x1c7c0b582730bb2 0x91c35b876f1aea 0x5043f285830b22))))) (q (q (q (q (w 0x22f434f414180a2 0x90611b84d482d7 0x1aaa0a0c7390281 0x1352123c6b10b82) (w 0x12ec18584619486 0x160431d84ad0b12 0x16940e685870bee 0xc0402885630b4e)) (q (w 0x35e2185c5d304e6 0x1442568763165e 0xc2a296c1410062 0x174c17e82df05c2) (w 0xc2e2e985a104e6 0x1440a081fd0061 0xb7c170846083fb 0x168c17e83010682))) (q (q (w 0x1e9406c825e88c3 0x18342fe81c70526 0xff42c486370c72 0xb7c17084610972) (w 0x174c25d82fd0602 0x56c13980510ac6 0x10c40fe87bd057a 0x17c469f41c78616)) (q (w 0xb7c17084b5039a 0x174c17e83010b46 0xaf40ad82730ac6 0xc2c21881fd0f7a) (w 0x12b42c085870a5a 0x56c06c8051038e 0x225c185843103fa 0x7f40ad81c70a5a)))) (q (q (q (w 0x1ae20e3c30b0862 0x71c0cd81970f4a 0x73622588c8838f 0xdf4151815b03fa) (w 0x97e2ce81410062 0x174c1f4821503f9 0x97c02881410062 0x291c1988ac6842b)) (q (w 0x1ef417a82468603 0x71e12f81c7042a 0xc2e34985c10d1d 0x17521fec2f50f79) (w 0x721fec3fd05ea 0x69402a804d1202 0x27dc24489ba88c3 0x7fc0d781bf003a))) (q (q (w 0x2fd416b8461001a 0x5040188585095a 0x7fe3de805105da 0x154230ce150039) (w 0x48c2d582d713b2 0xc40ff83ed0c7e 0x1ef417680510282 0x14b63d88b308973)) (q (w 0x38d422181c51a95 0xcb43f5837502a2 0x1c00e89f708fe 0x380413985c10972) (w 0x97c02881410062 0x97e0e382150616 0x27dc3f5813b02a1 0x91c12f830b0b3a)))))) (q (q (q (q (q (w 0xc410a81c707fa 0x134230413b8282 0xb5c1f686cd00aa 0x97c09d87f103fe) (w 0x1ef415e830b05da 0x50401881c7042a 0x18ca02ac6c900a2 0x11dc3cd813b86fa)) (q (w 0x161c0fe84310b3a 0xc402a83e90b06 0x7f202ac0510282 0xb6436541c7884e) (w 0x229a0fec2970ba6 0x305452a81fd08fe 0x162c2568743103e 0x71c3de8d75102e))) (q (q (w 0xc4700827300aa 0x1f0a02ac0510282 0x237419580071b6e 0x13320e3c4a91256) (w 0x7fe26f81fd9076 0x1fba10ac37f06dd 0x1cca0e1c5750386 0x1612129c75304a6)) (q (w 0x1c3a12fc3ed04ca 0xffc38f4273908a 0xdbe0b586b68617 0x1dca1bfc6190dc1) (w 0xff6379871b0546 0x19b21ffce071851 0x109e38b871f16e2 0x1ada230c78f0c65)))) (q (q (q (w 0x3946ff44b99c86 0x16863cd8e9e8b13 0x1696351836f1919 0x19c21ffc03d07fd) (w 0x1692157c73b055e 0x16ae35985a5847e 0x19c22eac5171321 0x1d439d45f79492)) (q (w 0x39406145fd8d66 0xfbc13285828c1b 0x6e44958d7a8c23 0x1b644304619836e) (w 0x15f44dd46378372 0xa8c3644639895a 0xa3c14b86031aea 0xa402a815b04aa))) (q (q (w 0x56c00e86390c32 0x35d230cc02900aa 0x56a31ccd4b19f6 0x11340a846378c6e) (w 0x290c15182a11aea 0x18640ad86c90bf2 0x1b2e00e80288c77 0x1fe4453858b17b5)) (q (w 0x2b742048aa313ee 0x1dfc31d8d4b0d96 0x1ef402a86190592 0xd7c23846198052) (w 0x14fc0dc886286bf 0x142c66085148c77 0x4bc09587f68d9b 0x1c6c29887168db3))))) (q (q (q (q (w 0x1ce66cc873a8e67 0x1d0e37780e10d5d 0x1b8637085bf0de9 0x24a23a7c4770051) (w 0x2acc52d87071bde 0x16fc21880510e9e 0x11ec0144753822e 0x1d6e51285108eaf)) (q (w 0x10244b6874f0629 0x14401487531a5a 0x34b44bb8de28ea7 0x145c1a683471276) (w 0x32bc26888c9176a 0xa457185af0506 0x1df62cb875300a2 0x2d0a3c4c8c90051))) (q (q (w 0x1e56257805116d6 0x6ac66a80ef1b01 0x318c62083eb1b9a 0x34b46f1802911d2) (w 0x37223e6c05103ee 0x317c032806f0146 0x359c10987cd192e 0x2d0c69683b50f2a)) (q (w 0xd542768ddf1276 0x1e24270834d068e 0x1df43a980510052 0x3fc37c406f9bc6) (w 0x1d5c08b85bf0d0e 0x1332109cd2d1bc6 0x36842578321153a 0x7dc10983670f02)))) (q (q (q (w 0x1df45a188c900de 0x84a0fbc02900a2 0x14940fb851106ce 0xa4028877d1686) (w 0x1be42df871c83ef 0x37340c380968427 0x1df60c9838a812f 0x378c109823f012d)) (q (w 0x16dc0fb82b3052e 0x127a037c75300de 0x237c1d78a531a8a 0x147410988c90622) (w 0xa4028875700de 0x2e8c649406f8ba6 0x114422481311b9e 0xc3c037881f1566))) (q (q (w 0x1dfc40a409789ce 0x393463c41f78812 0x2ed410b85eb0efe 0x162c464801d05c6) (w 0x743de8393008e 0x84e03780971192 0x1a7400687d90fc9 0x248c1c985110c5e)) (q (w 0x2ed428e80470c06 0x3458a47538b16 0x144413e858303f6 0x85c4fb8aa31226) (w 0x14745da875305c6 0x1bc2c580970f7a 0x25e04b88c90426 0x6c40808bbb09e1))))))) (q (q (q (q (q (q (w 0x23243de8cb30203 0x2222109c06f012e 0x206470388710862 0x1a3c10984f18fb6) (w 0x27dc3de80970b8a 0x173c037858b1192 0x1bc2c584f08427 0x84c34382f30f7a)) (q (w 0x1ef404b85cf0202 0x40603788c913ee 0x1024201894f150d 0x1ef44fb8101114e) (w 0x1bc2c580971192 0x36d44d982fa8203 0x12942818aa5003a 0x134404b85d905a2))) (q (q (w 0x1ef408084e11b5a 0x84e40f894300de 0x26ca204caa10201 0x3fc34844f18bb2) (w 0x129427887650e2e 0xbec49d829b05a2 0x30bc270834d068e 0x3fe037881f09a2)) (q (w 0x13c62e98b5d191d 0x1d4e64788210931 0x105c37780d70ced 0x13c61ea84f1132a) (w 0x1f9423880bd0fb1 0x336c168850309e2 0x1144224896d05f6 0x25c07f8431177a)))) (q (q (q (w 0x1024080806f0b16 0xbec1f4885c81ff 0xc3c02a83b3127e 0x102426584e90202) (w 0xece0378b7901fe 0x162c60a8c2f19b5 0x10240808dcf0766 0xece0378b7901fe)) (q (w 0x13841f784ad1385 0xecc228881f04ce 0x102407f80550a36 0x1bc5bc8101012e) (w 0x339c159883e81ff 0x162c10942b388a2 0x1bc5bc80ff08f6 0x36d406b897e8427))) (q (q (w 0x1b7c28183a51b2a 0xd2c1a2844905f6 0xacc6c882130862 0x1ef45dd85251b5a) (w 0x2de407f847b1962 0x404188806f0b16 0x2a471e893881ff 0x11ec0a681531c0e)) (q (w 0x1bc41f81d905e6 0x173c657829705b2 0x112449f82fa829b 0x59c10e864682a7) (w 0x54c17e866c8427 0xd4c0a682f10426 0x4042e984510696 0x53607f829705b2))))) (q (q (q (q (w 0x4c449d88450535 0x54e2e982fd0e36 0x54c0b3821d02fd 0xd3414b82d9012e) (w 0xbc440f8355068e 0x162c0a68943107e 0x1bc08085cf195e 0x20fc1788aa101fe)) (q (w 0x162c657814d1286 0x3fc2e7810100de 0x30541a88602812f 0x1be0378101012e) (w 0x25e38d83b50e1d 0x41207fc36d0249 0x1f92080c02d031e 0x364205fc0bf017a))) (q (q (w 0x1d0a092ce07030e 0x105c1108a2b16f6 0x1d620a6c22117fa 0x54e037870b0b8a) (w 0x243a09ec33d0279 0x84e18f889b1c8a 0x30a209cc0c50271 0x14bc382421d80a2)) (q (w 0x16f437842b38e0e 0xa1408242f38e32 0x162c4a142858216 0xd46364806c867b) (w 0xece33a82a10e25 0x106a204c33d107d 0x38b2265c63108be 0x2b0a274c31715e6)))) (q (q (q (w 0x1ea43fc83ab009e 0x2a1c18f8a8089e3 0x11c67283ab0752 0x624330452f8726) (w 0x174e0048b768b7b 0xa7c58281e90be9 0x98c02a41e98532 0xc4c369464780a2)) (q (w 0x1b7e2558e388da7 0x1d0e1ef84470851 0xc945de87c31451 0x1fe400e47818956) (w 0x723c4c4770702 0x241c0df47959396 0x133441d879507d2 0xc54559832509ba))) (q (q (w 0x2f723c4c77f0f12 0x6043364795974e 0x1e563ca86638cc6 0x23423e1c4771565) (w 0x1c6c2a28c290aca 0x211c2d384d10fba 0xfec1d78443007a 0x19b430e8443007a)) (q (w 0x15161be86e30e3e 0x1e6c22383611c69 0x2aba30ecc6f0656 0x3ac3fb47cd8782) (w 0x14fc3c547d381ca 0x18ee31d86e28fab 0x1fbe62587e70499 0x33c411a8e6f0abd)))))) (q (q (q (q (q (w 0xee41cc871b075e 0x1c7a1dcc31b0a82 0x323c37484310c06 0x358c01e8615052e) (w 0xf45ad47f18d46 0x19440bf88130fe7 0x1c4423d87f100ee 0x1b2412a88ff0dc6)) (q (w 0x12c027800d00aa 0xfbc09588f08fe3 0x32d23fdc70f1026 0xe6c38d8e2d0a3a) (w 0x5fa400c393036a 0xf43288b5b08f6 0x200475c8c2c901f 0xfbc23883591192))) (q (q (w 0x1ec03b87f70db2 0x1b6603285d9101e 0x1b21cdcb630735 0x1fec1c98801905a) (w 0x203c36c87fa901f 0xee61dc86508db3 0x1fee04186d90039 0x1fec38883b90dc5)) (q (w 0x24032807b1026 0x840118b610e2e 0x181400181f08773 0x72c10185f50be2) (w 0xa54149823104de 0x1b8c07081b90516 0x13dc2b180650b8a 0xee435186bf0e2a)))) (q (q (q (w 0x1c5c29f87110e26 0x30a4010802316c2 0x2d8438b803d0a7e 0x1c5a001c0210046) (w 0x7400141cb8a7e 0x2abc559871a8407 0x2a641fd83af077e 0x10c4101807d0ca2)) (q (w 0x7c01e8003085a 0x24ea001c0230772 0x8c101c03d18c2 0x1ddc388426f8006) (w 0xf41fd8c5f0862 0x17c61f489ee8517 0x14844178ce90015 0x1c7c218806f14e2))) (q (q (w 0xf423886e9191e 0x203e2a386e28ff7 0xd6433687fb07aa 0x1944248896500da) (w 0xa2c1d78097076e 0xee4351801f00ca 0x1c3c38b87110396 0x2d8400185f11c5a)) (q (w 0x8e13780210046 0x8a137c3590735 0x8e1dc800304ee 0xa2e02581210fed) (w 0x1c3c74480650735 0xa2c238835911e2 0x38b4407428b8046 0x12ec20983b98d46))))) (q (q (q (q (w 0x80c18b880e8ff7 0x1fec03c8a990407 0xa2c1ea83ef0fee 0x104c36c86a30046) (w 0x2ca4101428b8976 0xa2c36c86a300f2 0x80e027847107aa 0x30cc1ae837918bd)) (q (w 0x36c06f80050c36 0x117435f870d0836 0x1c3c7448e2d0d46 0x13c23883d50406) (w 0x1b6427b80650082 0x9ba002c4bb0826 0x23c4238870f1d12 0x19400287f707de))) (q (q (w 0x1625d84130046 0x30a406dc06f0da1 0x12ec7448d63007a 0x36e01e80da81bf) (w 0x1ba421880470e3d 0x30a4399803d191e 0x37c1c98d6301b6 0x1402587f70266)) (q (w 0x1b64011803d0516 0x38459d40058976 0x16143718b5f04aa 0x1fdc1f786df11e2) (w 0x1438b84ab114a 0x1b6435180230826 0x2e436f8c2c800b 0x12ac4528b2f0fee)))) (q (q (q (w 0x36e00287110046 0x2dc4988eab1121 0xfa4011804b0fee 0x36e06d80050e22) (w 0x23fc478804f0119 0x1438883e901b6 0x1c7a002c0230db2 0x161c33688470b16)) (q (w 0x1f4c45885830dc6 0x36e01187f707da 0x1c5c29f878b0dc5 0xe8c18b8a83094a) (w 0xfb406d8891085e 0x97a06fc0230fee 0x10bc18b80df0c76 0x8c3fb83ed01b6))) (q (q (w 0x179c38d40db8e2e 0x147432887170a7e 0x1e4402785110a2e 0x36a011c023010a) (w 0xe6a011c02300f2 0x3a24389871906b6 0x147431540db8726 0x2e640e88c1081bf)) (q (w 0x134c60641d18576 0x162c1a18cda8407 0xa2e0f18cd684df 0xd765888bbd0629) (w 0xf421bcc1ed0fb9 0xd6c45c439b9862 0xf460168d7686b7 0x3a433684430bbd)))))))) (q (q (q (q (q (q (q (w 0x39c0b2461b8e3e 0x10dc2ef462b80f6 0x88621b82208c77 0x1aca0e1c0290385) (w 0x1b2035c65d00d6 0x7c44146d18f0a 0xe0e44d83828db3 0x18fa388c23f1709)) (q (w 0x69435e85c30bb6 0x2a4c28847fb9bfa 0x2dc478481586d6 0xd8c71a481b8176) (w 0x20862128a89080a 0xd8c02d8a9300ad 0x1b202dc0791206 0xc5c4bc48239a06))) (q (q (w 0x20ae18b8546904f 0x78626481e117bd 0x78e1aa81e309e9 0x35221aac5c50d1d) (w 0x10dc2f0468f89a6 0x123e55e848e907b 0x210608d807702c9 0x1dba423c07f0fc1)) (q (w 0x23621adc70b06b6 0xaea428cb3f0846 0x132215dcbed17d6 0x79c163486398da) (w 0x21961ce8314858f 0x13c47258bbd1545 0x21a600e832b074a 0x21a444d877f13a5)))) (q (q (q (w 0x14840fd4869803a 0x21be1e08c7906c2 0x2102438c12d1319 0xcac4324875831a) (w 0x22064dd83df10cb 0xa20a5c14b0849 0x25ea441c05111e2 0x14ac3b6489186b2)) (q (w 0x1e4311452b80a2 0x39407584b11146 0x1d2c3d3832b18de 0x1e9e3ba8431086e) (w 0x110c44ecba70e39 0x225c3b3489f8cfa 0x1ad415084db01a6 0x2e940f786f5051a))) (q (q (w 0x171a0f7c67d0e3a 0xebc0f787710776 0x10c421f8441093e 0x1bc27b82bd113a) (w 0xf43af872d00a2 0x117438e867d030e 0x1c720f7c89f0eea 0x252c2f543bb9bf6)) (q (w 0x2cc4311844f07d6 0xf474683c918e6 0x7bc1dd87710eea 0x2eb43a541ef913e) (w 0x45c38e867d03de 0x7be01e852a822f 0xeee08b802900d9 0x323c21889971d41))))) (q (q (q (q (w 0x14ec29f876d0ece 0x1a5c39e83c90776 0xf415087b50ee2 0xa438e867d030e) (w 0x1f7208bc6f5022e 0x61c72e43bb89b6 0x197c37a803d0e3a 0x312a08bc67d022e)) (q (w 0xed427c443f846a 0x75a220c71d047e 0x151c3a5449f9ab2 0xc5c44183eb07aa) (w 0x24ec6fb844f0c46 0xa4028849f18e2 0x113e220873d0dea 0x12bc15187a70389))) (q (q (w 0x45c0378ca70eea 0x1442a1871d1ab2 0x110439e86f50052 0xf429a8c29089e) (w 0x1106072861c838b 0x150439e83c9087d 0x7143b8853b0eda 0x296c5d88b40887f)) (q (w 0x337c3698c0109b6 0xf2463586230882 0x1d9c2a0873d1c7e 0x45c29d876d0a7e) (w 0x42404d8106889f 0x2f5c5a08297018e 0x1f9c54b851d0492 0x1dd438e8d591896)))) (q (q (q (w 0xf2463586230882 0x1bd204dc1171c7e 0x10fc22787751152 0x1dc438e8d59007a) (w 0x167404d40c7838a 0x38fc63886231036 0x14401481c50ee2 0xd9c54d80c700da)) (q (w 0x31c03680510052 0x82a04dc1c50ee2 0x12bc62588ad046a 0x1dc4063806d00a2) (w 0x26c39e8075038a 0x42647188c88137 0x1440148a210135 0x7143b880c700da))) (q (q (w 0x10fe53384708137 0x7143b882a50135 0x26e063806d0052 0x1f9c12485991681) (w 0x1dd403782a51896 0x1b402880290136 0x45c0e28771018e 0x31c43c887de8137)) (q (w 0x1b5c6d7845906ce 0x55c6ac82890ee2 0x127c0f7809b0cbe 0x1fbc5cd8be8818f) (w 0x1dc429f87670776 0xa461481ef0a6a 0x45e01e809b018e 0xf140f682d90d81)))))) (q (q (q (q (q (w 0x15043b8873d022e 0x31c0148c290a6a 0xf404d865f03de 0x185a04dc71d1ab2) (w 0x31e0e783410b3e 0x146204dc09b0e8d 0x128c478411786f6 0xfea0e2c02900a2)) (q (w 0x2b120e7c41910e6 0xf461f41dd83ba 0xa9667b806c83df 0x84a1bdc1130d11) (w 0xcac27842138622 0x156428184c88777 0x13142aa850c87f7 0xbd405381fb07f6))) (q (q (w 0x32b46638957037e 0x38fc635807f0752 0x19e41fdc3c912ea 0x14ec33d86770ce2) (w 0x110629a853f0a82 0x22da227cb610135 0xbd409241e983d2 0x1d0404d449f9b1e)) (q (w 0x7600e809a8947 0x117424f84411949 0x59c71e8d8f0cc6 0xc5418f89748883) (w 0xb4404d445d8f62 0x110423d867485a3 0x2cbc04d449f8cc6 0x146614b861489f3)))) (q (q (q (w 0x14ae33d80d70de5 0xc22aacad30eb1 0x317c3b4459987ae 0xc22cfc73f1b7e) (w 0x317c01845c78c2a 0x16162c2809a8c2f 0x13cc18883470705 0x15745078ae48707)) (q (w 0x12942b7858489e7 0x22d4433456f87aa 0x188e3f2809a8c3b 0x2b8a32fca5519a5) (w 0xf46c2466394aa 0x19f601e89c88ceb 0x2402a87cb00a1 0xf429c4689801a))) (q (q (w 0x174e2e9809a8a73 0x1ad606b849f07b1 0x4a360c49f0cd9 0x30e236bc7f70312) (w 0x65c14a46f5807a 0xf424a419b8336 0x1c7640c809a892b 0x26a1f4c3e90135)) (q (w 0x163c04d426384c6 0x164e2c9809a8b1f 0x26a2c0c5810135 0x160c04d457f8afe) (w 0x12ae255809a8b07 0x12c2396c7cb0135 0x15ec04d44b18ac6 0x15f62be809a8af7))))) (q (q (q (q (w 0x9aa2bcc5790135 0x158c1fb426b8ac6 0x162e2c5809a87ef 0x169a2c8c5910135) (w 0xf42d145a7807a 0xf7e1ef809a8b47 0x26a1f1c3e30135 0x158c1f843e787ce)) (q (w 0xfe62b183f887e3 0x26a1f7c3ef0135 0xf42a743ed87da 0x153601e854c8a9f) (w 0x9a224cc03d0931 0x163404d42698ac6 0x996132809a8b1b 0x154217ec03d05f9))) (q (q (w 0xf43f64551807a 0x1d0647f809a8e7b 0x2332257c563095d 0x24dc04d47478ac6) (w 0x1d7e01e879c8e97 0x26a3b3c56313f5 0x1e6404d476d9432 0x1dd64e2809a8ee3)) (q (w 0x26a3ccc9c70135 0x158c4fe479d942e 0x1dde3bb809a8f4f 0x26a3dac5631481) (w 0x2c4c04d47cb9556 0x1f9656b809a8fbf 0x12123f6cadb0135 0x2c4404d44858ac6)))) (q (q (q (w 0x206601e8bd88fdf 0x26a433cb330135 0xf44df42818502 0x225e58e809a90e7) (w 0x26a0bec03d02f9 0x158c2cd489d94ca 0x227e2b18b528b37 0x2d9a454c03d1445)) (q (w 0x205c04d48b58ac6 0x1e0e01e8782902f 0x26a45ccbf30135 0x158c5f448bb97e2) (w 0x22fe5bc809a917b 0x2d5a462ca1d0135 0x305404d48c78ac6 0x2346538809a919b))) (q (q (w 0x26a46cc8d90135 0x30b404d48db9862 0x239e51d809a91bf 0x24b2476cc2f0135) (w 0x180c04d48f5807a 0x23e65f0809a8c07 0x26a47fcc810135 0x1f2404d49039776)) (q (w 0x241e633809a8f93 0x26a121c03d0485 0xf46e149099a56 0x243601e8d9a9217) (w 0x313a2f4c03d0bd1 0x253c04d490f807a 0x247e6de809a9227 0x387a490ce010135))))))) (q (q (q (q (q (q (w 0x158c45749238ac6 0x24662b18918915f 0x3902492c5631b01 0x38e404d49278ac6) (w 0x24d601e8e58925b 0x26a49bcd390135 0xf468749399cb6 0x24fe558809a927b)) (q (w 0x29e224ec49d0135 0x35f404d4947807a 0x5be01e816e9293 0x26a4a7c9c30135) (w 0x36cc04d481f903e 0x255e2b18b2692ab 0x26a1a1c3430135 0xf4459403f807e))) (q (q (w 0x25665b2809a9167 0x26a4b0c03d15f9 0x158c3544137826e 0xee2b1803a8d53) (w 0x842374c03d0dd1 0x158c01442118ac6 0x1462b180508053 0x26a167c563059d)) (q (w 0x158c1af49659552 0x1d3e2b1874e86bf 0x1d4a05fc0bf0135 0x20fc04d4753807a) (w 0x1026204809a907f 0x26a370c5630dc1 0x158c3ab433d867a 0xf42b180888eaf)))) (q (q (q (w 0x3fe07f809a8113 0x26a12fc25f0135 0x13a404d46118c22 0xbce01e82f289d3) (w 0x26a434c8690135 0xf444547898f12 0x1e063c0809a9117 0x26a137c26f0135)) (q (w 0xd7404d46df8dbe 0x16002809a86bb 0x26a247c48f0135 0xc04d47f18fe2) (w 0x70e2b181c28007 0x26a428c8510135 0x24c404d48819102 0x1d0e3a1809a9263))) (q (q (w 0x26a112c03d0449 0x158c441439b8736 0x8e011809a9107 0x7122f8c5f10135) (w 0xf40e741c58ac6 0x25be650809a839f 0xf62b1803d0439 0x26a10ecaeb0135)) (q (w 0x3414328409b9a8e 0x25de103821a8ac7 0x6124bcc7b70e0d 0xfa41b94185830e) (w 0x25fe29b806c92fb 0x1b24c1ce8900d9 0xcd42a6498d98a6 0x1efc03643358a9e))))) (q (q (q (q (w 0x11060c384409327 0x1b24cac84300d9 0x2acc67149978dc2 0x10c444486e29337) (w 0x5dc371499d8d0a 0x268e34f83af0222 0x269633481870dc5 0x1b8a4d6c1810dc5)) (q (w 0x31435d49b38312 0x282a420c8410f8a 0x1bdc2d78bf90b9a 0x1bcc1a685351842) (w 0x1dc02c81910142 0xdc09f8841179e 0x11ec17a8d9513ee 0x39c0a387c4827f))) (q (q (w 0x4fe4fb813f0c56 0x114c2288c210ded 0x11ec17a8d95027e 0x118c371413f93ee) (w 0x1a144d9864d027e 0x4fe0b389a5135a 0x20120a3cd9500d9 0xada0c8c313081e)) (q (w 0x14f4036440f8506 0x14f616c883688c7 0x346a420c23505fa 0x198426182ff0486) (w 0x1d8436e86990e3e 0x5fc0a284370e5e 0x1b2451e8d748987 0x27dc1bb84c2934b)))) (q (q (q (w 0x8d412488e3062a 0x21a4279889b0062 0x162c2e682010b22 0x26ce10b8c88935b) (w 0x26fe29489b5917e 0x23b647688db0ab1 0x177c25083b70ac5 0x167a2b1c437022a)) (q (w 0x158c330873f076e 0x283447184ad1276 0x12ac0a0806c9387 0x167e39f859f0a82) (w 0x2bc21f81590329 0x23dc2508d0b105a 0xd3c2cf81150546 0x270c1d7889b0efe))) (q (q (w 0x15e42bd88ed0062 0xadc0bf85d10b0e 0x6cc5078249042e 0x11ec2948473035e) (w 0x26e461340af9192 0xbd435b8c13036e 0x1dbc29d87830e16 0x5fc45686e90cc2)) (q (w 0x6cc11a82491ace 0x283c23d8529035e 0x2bc46485290062 0x2be29488c911da) (w 0x2ba0acc2170ca9 0x3a3a057c529136a 0xf345344655846a 0x14457d806e8f07)))))) (q (q (q (q (q (w 0x23b605784af00da 0xbd44dac06f00d9 0x2401280fd1387 0x26e43bf828d037e) (w 0x6bc0d988ed137a 0x14a446484e70f06 0x150402340fd88f6 0x139c07e85590efe)) (q (w 0x22f207ec5291192 0x2be05780fd1366 0x1b207ec5870b45 0x60434c428d981e) (w 0xbc445e48ed8e3e 0x271626885a69367 0x271e0d982eb118d 0x5fc253869716b9))) (q (q (w 0x22f417882171393 0x272e29480af0052 0x1c7a4e7c8990f29 0x6246e845bd8b7a) (w 0x238c0e549d19c0e 0x62418a889b00da 0x19624e9c5d10b22 0x226c03688e30a7e)) (q (w 0x1a5c73b89d3062a 0x272c29485d10b22 0x11fc17a80af13a2 0x275e29484f293a7) (w 0x274e0bf89d31531 0x274e4e9824913ad 0x160c05c8191139d 0x294c2c88403091e)))) (q (q (q (w 0xbc415b817f163e 0x6cc4e589d305d6 0x6460b38529035e 0x123e36084430f29) (w 0x3a40b3879b0f19 0xf2c476848f14a6 0x14a40bf8d63163e 0x6bc0d982b705e2)) (q (w 0x223c506891a8797 0x226c4888a990ab2 0x7443485910492 0x14a445e85d109e6) (w 0x64605781910796 0x1a1a1e5c53f00d9 0x2722247c6f90302 0x1bc10b82f10a52))) (q (q (w 0x358a343c19105d6 0x129c5cc85371386 0x1a1c0bf8249106e 0x1e0a29bc5290322) (w 0x1e0e29489f709ce 0x15840e187b50061 0x139c45f8b99106e 0x27d401841c38b0e)) (q (w 0x161c2ba83d507ae 0x96423f8a5b0ba2 0x6240c386c10c9e 0xbd429488bf0052) (w 0x1a1c3c18e791532 0x15860c880af0a6e 0x1c5c2ba87a70b31 0x17442c381c30caa))))) (q (q (q (q (w 0x11fc4fb8a5b008e 0x1b043288e790052 0x158437c8259030a 0x14dc3c18a9905ea) (w 0x14a434388bf015e 0x6bc60841918322 0x12bc06f897e8387 0x22fc0148c010a6f)) (q (w 0xe4c05782f10a52 0xa429b4561808e 0xe4c1788529117e 0x1c5a34537808e) (w 0x12c44dc8cab037e 0x14dc5cc81c313ee 0x6bc02383930ac2 0xbc429488bf015e))) (q (q (w 0x27fa29bc1910412 0x14dc4d94561941a 0xc415181148aeb 0x1b408ac6190d92) (w 0xbc429485d10b0e 0x303c33a8c0f015e 0x167a2ccc537015e 0xc41d7889b0af6)) (q (w 0x21a465e88e30ac2 0x14a42e8847d13ee 0x226c4c6459f85e2 0x167c08a89f711c6) (w 0x11f429b80af0b32 0xbc42ba85d10b0e 0x32144c141158a52 0x32143d787168b33)))) (q (q (q (w 0x14fc51e87168b3f 0x226c2ac84d10b3e 0xc2eb45998b32 0xb5c3f98bf50e1e) (w 0x16646428e070ca2 0x1562001c4a50e3a 0x1fcc39f889b169e 0x1da43308c270a7e)) (q (w 0x1c74252857b0006 0x9246b389f7115a 0x6cc08a8837046a 0x14dc0c880af035e) (w 0xbc42ba85d108fa 0x10c423240038a52 0x14de6118144822b 0x303a2bac0af0111))) (q (q (w 0x15d429f87031876 0x12dc38b4575895e 0xc29f8dd90d22 0x2bc0448575015e) (w 0xdee1bd8712896f 0x87c2588aa106f1 0x1d620e1c1c309b6 0x75c5cd41138226)) (q (w 0x2bc00181c3117a 0x1cfa0e1c191096e 0x168a1bcc4a10b46 0x44c34c44b78546) (w 0x118c0234113896e 0x75a231c06f05c6 0x14a42bac55d0322 0x94c2b1835a8af7))))))))) (q (q (q (q (q (q (q (q (w 0x156426882bd06f2 0x3a2c1248191135a 0xe1c48888690062 0x12040e18aa1117e) (w 0x85c05785d1081a 0x94e00185290af6 0x1344129811306f5 0xe1c0e188bf0ab2)) (q (w 0x2bc2e8840d0902 0x14a42bd82170006 0x12dc44589b68227 0x1dba129c70b06fe) (w 0x1b4268853b096e 0x12041c389a50ab2 0x94c17585d1081a 0xc0c880af0a52))) (q (q (w 0x244c0ac41918226 0x12042c88403176a 0xc05781911d16 0x130c01841598386) (w 0x1204488837710d2 0x103411a824915ca 0xbac2e884f31542 0x14a410081590df2)) (q (w 0x44c0e18003015e 0x85c23187028007 0xc45f821f05d6 0xe0e185290226) (w 0x14a453a82170ae9 0x330a001c0030b0e 0x2f146ff84ff0862 0x59c657821d0b12)))) (q (q (q (w 0x39ca057c2ef006e 0x1474704893d0cfa 0x27dc23d8e75015e 0x157a057cdeb1532) (w 0x5542f783830122 0x2b741428839016e 0x173c1ba8011179a 0x34004851d0a52)) (q (w 0x31423e8a5308f6 0x30ac23f80370b42 0x32bc008411393ee 0x15645ce824917a2) (w 0x30ac0898cb5094e 0x2a6452989f702ce 0x2bc6f580c508fa 0x92402f80a8815f))) (q (q (w 0x441258d068227 0x294c01b80af0226 0x59c54c8deb13ee 0x36a057cd6308fa) (w 0x7c70487c50896 0x1640328e0d00fa 0x2afc58d80a7029e 0x11ec05781671972)) (q (w 0x2a646f580371ac6 0x1b2475240db82ee 0x5660bb8a3715ba 0x32bc5da80550549) (w 0x564086828704f6 0xbbc0658bcd0616 0x5dc06d824b16b2 0xdc089847b08fe))))) (q (q (q (q (w 0x59c6b18a991bd6 0x11f454c831514a6 0x156a06dcd6308fe 0x11ec51b86b1048e) (w 0x358c23e847f062a 0x1f3c046411381b6 0x29c0a780591716 0x33e4036414f8152)) (q (w 0x9ec6578bb500aa 0x2e441778bc5050e 0x294c01b8113029e 0x2bc0b38a991bd6) (w 0x11f423f80db062a 0x91c03640af9ac6 0x44e0038ea281b7 0x2b4a0a7c3451695))) (q (q (w 0x1ad446983b301f2 0x1b046f7813f09fe 0xbd46f540f988f6 0x3a0438c40f981f2) (w 0x245c1ea867d0aee 0x1c3c389862f1d72 0xd4c21241598052 0x1641fb80a1162e)) (q (w 0x9640ac800d00ee 0x37bc22e87b5027e 0x1b0418a818505ea 0x11ec23e81671bd6) (w 0x1b040c380f908fe 0x1b040c38bdc81f3 0x1aca0c2c0f902b3 0x70e49281918c4a)))) (q (q (q (w 0x80638b81810d21 0x237a10bc13f0289 0x219c27c892d0172 0x295409d86f6843b) (w 0x22ec2c384310f36 0x4ee1f4894b095a 0x1bcc3268cf50145 0x4fc08883b5076e)) (q (w 0xd24373804f0092 0x22e43bb87ed0d76 0x252c18a88db0276 0xa041f4874b0e82) (w 0x12b410e84f904ca 0x4ee10488b88147 0x87409f8135113a 0x85e218821684a7))) (q (q (w 0x44c05142819172 0x252c14086bb1362 0x87427c826507d2 0x1a7a051c2530eea) (w 0x2c8c09783af0e7a 0x12b4478881b0d76 0x28c1f4813f1376 0x44e10b89311172)) (q (w 0x1b9c09f87dd0f0d 0x28c255887111d2 0x44e1f482170226 0x85c3bb81a70145) (w 0x158418a40a38226 0x12ac50f851d08e6 0x69e1d784648227 0xa210bc45300d9)))))) (q (q (q (q (q (w 0x266c129c0511d52 0x4fc218821700a2 0x85c23f899c842f 0xa062d68746842f) (w 0x9a2152c40107e1 0x4fc671434584fa 0xdd620183f086b7 0x1a521bbc6350fed)) (q (w 0x1c6a1bcc7071b82 0x1af20dac70f036a 0x7c21bdc12b025e 0x1e47064383840e) (w 0x1e8c08843b39532 0x118e11f854c88a7 0x38d2240c0bb16d1 0xe9a109c2130f66))) (q (q (w 0x187a1d3c0790f62 0x12de29f8c0f06d6 0xb3e167894d1101 0xbfa261c899082d) (w 0x14ec31f44f391e6 0x35bc03645599522 0x9c23483ac8ac3 0x158e05d80f5003e)) (q (w 0x196c3b181b91ba5 0x30da2bac76b0de2 0x16663b2857b8372 0x158c5b4459f87fa) (w 0x20fc27745638176 0xc5401b8357115a 0x6a40d281ab035a 0x300c55780f10342)))) (q (q (q (w 0x2ec3d8852d0776 0x158c1ef8423083e 0x13bc1cf8db88357 0x69471185150a26) (w 0x374a0d4c1a10352 0x1aac32b875510c2 0x8c42a78e92873f 0xebc28b877900ca)) (q (w 0x1341d285111212 0x6a41b588a50426 0x12ac59f41a987be 0xd3c56685108a9f) (w 0x214414879106d6 0x6ac1ef80bb0352 0x107c21180eb0a9e 0x2e5c01141a98ac6))) (q (q (w 0x16d414b8a990ef2 0x14442bc8389062a 0x1e441b588a50426 0x153c1ef80851052) (w 0x3ac0d584230352 0x145c2f341a98ac6 0x4c3148df10a1a 0xdac44d81a1034a)) (q (w 0x153c0d483ad0756 0xf7c21180bb01d6 0xe7a0d4c1ab0ac6 0x2a1a7c61d1152) (w 0x94415c81e51876 0x1e14168834f11ce 0x79418e85d08713 0x15e428182510572))))) (q (q (q (q (w 0x1e1440f8389069e 0x9422780190356 0xc541a6889b075a 0xf7c211801f073a) (w 0x2ec0d480f10f52 0x1d9a0d4c563083e 0x108c0d481ab8806 0x4420d4c563083e)) (q (w 0x24ec1d7847b1652 0x6840d2851483cb 0x24ec3d881e484a3 0x158c21181a907ba) (w 0x2bd449589928353 0x38d44ca41e580a2 0xfa402883dd0846 0x79215cc1a90ac6))) (q (q (w 0x6a425882b906d2 0x1b20f2c56307d2 0x226c36c834f9c3a 0x1441ee80bb03ca) (w 0xae41b48af51256 0x158c1f481a90962 0x2c044a6886483cb 0x108c20f84f115ea)) (q (w 0x107c21181aa8573 0x1b20d5c1e50ac6 0x253453643898c32 0x84c4218388873f) (w 0x6ac0d481e507be 0xc52109c5630846 0xe9c1b180491c26 0x1b62024c7b100f2)))) (q (q (q (w 0x7c75943a79136 0x186421180bb069e 0x84c15c81a903ca 0x6a62b181ab07be) (w 0x1acc0d5c5a50d45 0x367401c846483cb 0x105a01cc3af0792 0x11a45b442139062)) (q (w 0x34426180308573 0x100c44d434f87aa 0x13c27e80128987 0x130c278c3ab12ea) (w 0xd3c21180ef0176 0x12dc036434f8352 0x13c444d8405134e 0x2ec077841f0846))) (q (q (w 0xe21a7c34f0352 0xc407986d909fa 0x15201cc0bb069e 0x34401c834f910e) (w 0xf2427e864c8073 0x108c35d80810756 0x12de0d480bb01de 0x3cc21c81a70db1)) (q (w 0xe433484b70062 0x100454440398176 0x20c01383a7073a 0x3ce0d480bb01e6) (w 0x208435d82a10ccd 0x3bc20f84230b66 0xe414b837d01e6 0x186a01cc1a90176))))))) (q (q (q (q (q (q (w 0x108c1d583af008e 0x2ec1c98813083e 0xc2079c0390352 0x19b437180f30116) (w 0xae201cc3d50072 0x3bc71140f38176 0x2ec01c836b01e6 0x292435d40398352)) (q (w 0x2ec3148eb91156 0x2552079c1a901de 0xa5c1be80bb0422 0xe9e06882930423) (w 0x3a4c33b8a490e2d 0x290a1d3c3a70372 0xe9c37186f30422 0x24d430d4211895a))) (q (q (w 0x6fc3bc81d30b6a 0x15e41ef888108ba 0xb3c1d784a90962 0x107c07782110776) (w 0xd8c0d480f30102 0xe4079836906d6 0xae201cc0bb0572 0x2ec0d4803901d2)) (q (w 0x57c0b188928073 0x1fec03640f38352 0xb3e01c80f28423 0xb3c05d842316d1) (w 0xb3c0b183ac859f 0x84201cc1a90072 0x2ec29f81a105ea 0xfe447f42118352)))) (q (q (q (w 0x156403642cf834a 0x57c0b187fb059e 0x84430f84a905ea 0x6840d288b10352) (w 0xae41d6415f8176 0x57c041802701de 0x1a720afc1a90176 0xeb41d58d9d078e)) (q (w 0x20401c89150846 0x120201cc1a902be 0xe60d4803901d2 0x57c01c836901e5) (w 0x108422387ac8073 0x57e01c842481e7 0x36aa0b1c3f70039 0x1d5c036405d80ba))) (q (q (w 0x84652a8b808353 0xae6189847902c5 0xb3e0288a1f0051 0xd8e29d853f17fd) (w 0xe9e39180e112a5 0xc24182853b0965 0xeee37d84f70e62 0x31ba1fbc0e11281)) (q (w 0x1c821fcc9bb0072 0x18c435244018a72 0x1cc417a83050606 0x100627b87210802) (w 0x11cc44d8b2503f9 0x1c9400186cf09be 0x1cc402a85c10c8e 0xfe2200c40109ee))))) (q (q (q (q (w 0x1086556841f94aa 0x100629d840100d9 0x1b1c211c2350a79 0xd72240c2a3172e) (w 0x230a259c4ab14a2 0x12de18383090b7e 0x13c618283030c61 0xcac1fc87cd1565)) (q (w 0x1ca41fb87230a73 0x13c439043f78802 0xbd435243f787ee 0x26122a7c3f70a7b) (w 0x1ca42a784ab0006 0x1004394851d0802 0xbd437d4401896e 0xfde1fb86a50802))) (q (q (w 0x88618383030441 0x3f2183c4b70df5 0xc0c3ea40fd89a2 0x100639383098612) (w 0x8fc69243f787ee 0xa8c29e83f70e56 0x37ac52444b78e5e 0x1c9c1fc844d0cde)) (q (w 0x13c439083a70612 0x1c341fb872b0d4a 0x12de38684b705ea 0x113a278c4d10a99) (w 0xc0c1ca453d837a 0xfdc3958721060a 0x12dc18343038726 0xc1e2558ca6860b)))) (q (q (q (w 0xc1418489030e4d 0xc2625b83bb0e52 0x100425583010951 0xc2439782210e46) (w 0xfdc1dd83050e52 0x8861818721096e 0x12ac1fc87df038d 0x23244b687ec838f)) (q (w 0xe9c0e384008603 0x1a941dd83050e52 0x12dc18187210442 0xc0e16e82fe8443) (w 0x1b92182c8d707f1 0x6dc20542218442 0x8d464f43098462 0xe9e51c85a2872b))) (q (q (w 0xeee4c387eb12cd 0xc520b8c1710289 0xfde3f5898707ba 0x35943ee8a431bc1) (w 0x59c1bf87d1111e 0x15ac23b8165062a 0xbd42df806f00a2 0x12ba200c02900ca)) (q (w 0xa449187c31462 0x290a205c06f00a2 0x35942df84b7891e 0x1bc1bf840b1bc2) (w 0xbd4200837b0eae 0x21721bdc0290b7e 0x2404257440188d2 0xa46b98367194e)))))) (q (q (q (q (q (w 0x102e03285bf00a2 0x1fac6e58c2302e1 0x232442e83eb0d7a 0x1d3c03785bf0052) (w 0x15361bd85bf0d42 0x14401483650801 0x15660c982188a9f 0x302a2b1c06511c2)) (q (w 0x1d425c424f849e 0x1e5c2ac44b9855e 0xbc2b145ad9266 0x15ac18a87d10fd6) (w 0xdec43588e108f6 0xa423b80650a9e 0x15342a788cb04a2 0x9422a6c0510052))) (q (q (w 0x1d436242519196 0x1dfc096454f8c26 0x18c51a819318b2 0x3941f580651876) (w 0x4b647088c908f6 0x10943d583530431 0x4b425783250326 0x15ac23d88c911c2)) (q (w 0xd9c2a783eb01ca 0x144014825106ca 0x4b617a854d00ca 0x1a846e5844302e1) (w 0x1af407680e502e3 0x4b42df806f1bce 0x16dc25c412d8a9a 0x27c1a6834b18aa)))) (q (q (q (w 0x1942b18193079e 0x5a459c806311c2 0xa42918c7a82d3 0x16b45c0421980a2) (w 0x864239889f0422 0x238407580190012 0x4b401388a301de 0x49c03280510a9a)) (q (w 0x5a2108c2d50052 0x3ac00c855914a6 0x9c45180ef11c2 0x11dc2b580650a9a) (w 0xbb4096802900a2 0x14740b4434d85d6 0x3ac00c80ef0a4a 0x153403280271146))) (q (q (w 0x11ec096805108ee 0x7d416b43658052 0x1744529895702d2 0x64004834d0ab2) (w 0x228c07788e101d6 0x15ac032854d004e 0x4b4028821108ee 0x661b2802908f6)) (q (w 0x6403781711bcd 0x153409680ef01d6 0x61429b40198b7e 0x1bc205837b01d2) (w 0x128452140278b7e 0x2ce433185fd1322 0xb5c6b1826b04f6 0x145c28e85cf05ea))))) (q (q (q (q (w 0x11ec10c85111522 0xdb401381f9026a 0xa40328019001a 0x3464250401980a2) (w 0x145c2a584d1052e 0x1764105402788ee 0x28b4250412d8032 0x15ac18a829708d2)) (q (w 0x144288802908ee 0xa411f8027025a 0x8b425040278e1e 0x9c39d412d88ee) (w 0x9e0148051025a 0x10fc51683b507f9 0x6b46a8412d852e 0x5a61b68d870fee))) (q (q (w 0xb5a0b8cdb104a1 0x29542d9850d0b96 0xdb40b481a10346 0x11dc14b8c3b02e2) (w 0x198c42283fc82e3 0x14442e782d704d6 0x5c40d2836d03f2 0xc5409683eb052e)) (q (w 0x6402884770ad6 0x30ea096c0290bb2 0x13b4270800b095e 0xdf452a85b70cc6) (w 0x1442105c2970fd6 0x271c0b481a503f2 0x28d41f58a8902e2 0x82c096851d1566)))) (q (q (q (w 0x11dc5488315004e 0xa5c02880290ad6 0xfdc0b48250804f 0xa445a837d0f36) (w 0x942096c74f00a2 0xc541058a2d08de 0xa5c028812d0ad6 0x1d3c01481350266)) (q (w 0xbc3be4027804e 0x64c62c412d8fd6 0x100421f8c41075e 0x4b40d0825107d6) (w 0x642ec847b00c6 0x15ac18a81f503f2 0x1cec014805108ee 0x4b602880291522))) (q (q (w 0x148c282876d0629 0x5c62fe823282d3 0x3a4c105c1e70bb2 0x84418f87b88423) (w 0xc44014879d0ef2 0x10a41f681a08423 0xc3c3cd8c410fd6 0x10bc18f85d284a3)) (q (w 0x8440b7434d87da 0x1c6c1a680ed0d66 0x97c28485050de6 0xa4128867b0f02) (w 0x1eb45c0421183f2 0x7c749820b0072 0x9443c0831101de 0x8440d083270052)))))))) (q (q (q (q (q (q (w 0x19448e425183f2 0x79c2ec820b0466 0x3a4c10881a104a2 0x82e0fc80290f02) (w 0x82a108c0831239 0x3104214420b85ea 0x33b4218878f0af2 0x7e42c385910c66)) (q (w 0x22fc1fe85d10ee6 0x82c36582cb02d2 0xd9c3a041698052 0x3261f080c88417) (w 0x12ac4ac80fd0b01 0xa4c12a81b700aa 0xfa470c40fd8522 0xd7450442518c32))) (q (q (w 0xe043ce4365862a 0x12ac3b683650a46 0x58a128c25106cb 0x1fbc6db842f07d2) (w 0x24518833111ba 0x69c55741638956 0x31bc19584310f36 0x34c070867b0062)) (q (w 0x2e5a1bdc6f301a2 0x210c1bd83cf9a4e 0x1b441fe86f3194a 0x6360c68ad486f7) (w 0xfde2098dbb0289 0x1442205c88f1435 0x4b416b443f966a 0x7bc32e823505b2)))) (q (q (q (w 0x25ec01381b5172e 0x1acc6b1808d0cf6 0x100439d80ed01ca 0x11dc23d888306b2) (w 0x26c431481331196 0x6401486f30bb2 0x4d41b6843e804f 0x9c1f5862903f2)) (q (w 0x1ec46fb40278052 0xbf409e8144825b 0x1a5468a890f05fe 0xb5c16c82ed1ac6) (w 0x1acc3aa875d0daa 0x4f6110871b05ea 0x67419d82df0d8d 0x182430386210bf6))) (q (q (w 0x8cc11d823703e2 0x1aa0dac5d90462 0x3a4c0da85fd025a 0x1a546b187c90eca) (w 0x1c6c09e860f00a6 0x18a40b4804105ea 0x1b541f683df07d2 0xaf427b86f30eba)) (q (w 0x197409685fc80a7 0x358c7498173036a 0xff438d860f0d2a 0x1acc4908623027a) (w 0x10417a81f91362 0x13dc379875d0daa 0x1ae3b28053057a 0x39416b8deb13bd))))) (q (q (q (q (w 0x31dc18a8917016e 0x1dcc1fe871b05ea 0x18a40b489210c46 0x14c2c284ab00d6) (w 0x4cc105413d804e 0x12ac0358629027a 0x4f601380530b0a 0x19ec74988850e35)) (q (w 0x4f42e980d101ca 0x1614255806b0c52 0x9e379802700a6 0x21ca029c331089d) (w 0x23cc499867b0306 0x2484196852d18ee 0x1ae38d86f3004e 0x31dc49982c30cf5))) (q (q (w 0x1bcc19681c71d26 0xf4a09ec2550e36 0xeb41d2842500f2 0x12942be8e9310fe) (w 0x1f246d8876518ee 0x99409e81a306d6 0x5a401485d900d6 0x1ae014801d1a96)) (q (w 0x14e0b1802500a5 0x7c00e8a951201 0x4f602980070662 0x1c6a0b1c3930039) (w 0x5a632e817506f6 0x19ec38d877902dd 0x20c3598169089a 0x58c39d87e10a5a)))) (q (q (q (w 0x4f4518842f07be 0x4f603583310de6 0x5a611b827909a9 0x5d609981350c51) (w 0x14520c1cde100d9 0x1efc3bd8367058e 0x1c1c12c8de1021e 0x1b425786f30266)) (q (w 0x23220dac1331bc2 0x1dcc3748749069a 0x4cc05b806d00de 0x5b435941b5836a) (w 0x1e140da416d8d2a 0x486090812b02da 0x6d609086df1085 0x3324379822b0e91))) (q (q (w 0x1acc05b810f1a06 0x48409987070256 0x1b405bc1b50bb2 0x2f409086df00aa) (w 0x2de05b81330306 0x10c422485a90ee5 0xaa42308772817b 0x1dec4da867b0ee6)) (q (w 0xc5405e87e51272 0x19ec2c18587081a 0x252c46f80e50172 0x210a05cc3ef016e) (w 0x1bc0368d0311e2 0x1d2205ec3ef016e 0x2e4090c7730dd2 0x11ec4c580bd0de6)))))) (q (q (q (q (q (w 0x173416b40b98e36 0x1cb42c286110a12 0xfbc23880b90012 0x140205ec00d016e) (w 0x129416b81e71212 0x6d617a86b28257 0x1a242c185cd0255 0x1cb42c280bd0ed6)) (q (w 0x2423883590172 0x2e61f780b7001a 0x2f605c8de11045 0x27aa095cdbb0ea5) (w 0x2dc004800d1162 0x23d438341ef8182 0x2f4478820b8ed6 0x1aca05ec0c1016e))) (q (q (w 0x7144ca422b82ee 0x2f413080b911e2 0x33a20e2c0b70182 0x355433d83fd14b6) (w 0x1acc29287f50c2a 0x197417a82c90ba2 0x1a5438d81810fe6 0xdcc0f7874908f6)) (q (w 0x252c37981c50e76 0x22c406080bd04c2 0x3400482550166 0xdc69140b3816e) (w 0x1ba4095877314b6 0x3a641d783170e72 0x197417a86b30222 0x2f63a4873b0fe6)))) (q (q (q (w 0xd6446484770bb2 0x2e405b888308e2 0x1a2400480270257 0x12bc36641c58166) (w 0x339c2d7803b09c2 0xfdc0a284311bca 0xf9418a84690e92 0x1a2423b81c507d6)) (q (w 0x11ec0b641c58172 0x36820b6c1c505ea 0x2e46f0800d13f2 0x2dc10588f107aa) (w 0x71605c870704b2 0x2a440f7c0551329 0x2dc0068009010a 0x24ea105c2f50182))) (q (q (w 0xf540f782799056 0x1ec417a86b30182 0x1bcc1f5874907ca 0x71437941ef8416) (w 0x39442e41c583de 0x220c478899483df 0x71605c80b7038a 0xd6411580bd0629)) (q (w 0x252c238871b081a 0x22c405b82f513d6 0x2cc0608009001a 0x208a059c1c51a06) (w 0xbd40e2822b0256 0x13846f240bd8e36 0xc5c23b84cd062a 0x105c2a381b71d26))))) (q (q (q (q (w 0x2f41ea83e50466 0x1504379874901c2 0x1acc03a82d703ce 0x1cec05b80b305ea) (w 0x9c24a40bd838a 0x1acc05e83eb06e6 0x3400480b305ea 0x9e0e2873b016e)) (q (w 0x5b2059c1c51045 0x60c01380b30b9a 0x71468140278172 0x312452d40b3804e) (w 0x3140618107068a 0x2e647d8b3e816f 0x177467887650956 0x34004807f11e6))) (q (q (w 0x2f603287070de6 0x3060c7807f02c9 0xa5c1fe8375016d 0x5f434a818909fa) (w 0xbd40b28707017a 0x304479865d0166 0xef205bc0e30e36 0x514088829905c2)) (q (w 0x1b5427e84f30486 0x1a54110865d0eba 0x30405b81670316 0x1d2437980e30e36) (w 0xbd4708806c816f 0x2cc05b8d03017b 0x340c05980bc816f 0x17b40f48706817b)))) (q (q (w 0x33c4033806905ea 0x31bc3b287851d26 0x1d7436a80ab127e 0x19e11086f301c6) (w 0x11341fe818909f9 0x30432e88f300ce 0x38c38d80b7017a 0x1a61eb837880cf)) (w 0x5142188853127d 0x4a4383810f12f2 0x19c08c8d570012 0x55c6f30e92)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16174653495),(2,1058466318552809536),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(12,118205755318287),(14,119861197521010),(17,581901339631788854069122973760),(19,1080984316958081134),(20,14630740083),(24,1753174),(28,14161666199),(29,9187428918740993122419),(30,15704416366),(31,1121528810313162866),(35,136905372663886),(36,64080706283422559432220811),(40,15704481907),(41,1058472920454586482),(42,15704932475),(45,936862535705043083),(46,7563930768479567855755),(51,8855153312394000883824),(52,72542412068297941740904535),(53,8855419058309401895024),(54,999534),(55,16711630971),(68,14630674542),(69,47834259185689),(73,65288783350142316842197135),(75,131955220422720),(77,1121515066619011186),(78,1040445326866129038),(81,120410952581174),(82,8855148759859595575326),(85,8855153311843842130006),(87,16174530593),(88,8043744249685446492182),(89,131956093378672),(92,581901642269072142741189771398),(95,136899600736370),(96,7637668203529170501777),(99,277330306792439746886575341625),(100,64987621918987124745617555),(106,117658348617751),(109,1053962170176225310),(110,117570471175457090184601610),(111,1085496717980942542),(121,8006855315719552426126),(124,86321864269857),(126,69820004526785198222139414),(127,8670956121169920614514),(128,65287861012938631364616327),(132,1085497268072308944),(136,655392),(137,1085496718316494962),(138,14563278880),(139,269902968788146322503121567778),(144,1117024663345430560),(146,981886983549706273),(148,8855279415932480438384),(150,1058462474557333643),(152,128655343706176),(155,8523382164185218072690),(156,56826413324833400894414988),(157,986406524954755104),(158,594281042366814069657065898096),(159,442401),(160,128654806835287),(161,8855274860649296363552),(162,720928),(163,119859250577462),(165,75264635322574959376261330),(166,8486430102296956952658),(167,127008157278374),(168,1053962169773678616),(169,119859250684024),(172,10470228001),(173,128657491189814),(174,4464621033075656671287),(175,972895730905170071),(177,119861196767311),(180,2373319253934111589753369781477410),(181,86869539233822),(183,292764215570325529),(184,72543149947066439975649318),(185,553978492052824081),(186,8855423546513719083120),(188,131951998935070),(189,9150670557278186832060),(191,10470162465),(194,10201489441),(198,5866771763054372855950),(200,131951999533086),(205,3691274262),(206,194621209395299),(207,74962256293718157952106630),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,14026473504),(212,10537033838),(213,1116979576590041118),(214,99515601338502),(218,131953945608222),(221,10847144912192706764806),(223,11275657350),(224,15436415143),(225,1080966175754444830),(227,1058472920455176306),(229,15435948096),(230,120411087626393),(231,7637591606047191334934),(232,1121528814205984994),(235,1712160),(238,127006882013353),(240,9150666051479267647654),(241,136355549880457),(242,1117024659586678814),(245,1121528813870317737),(246,1085496716839944380),(247,968389382297034899),(248,10994736881380184383498),(251,132506722181320),(253,102266125508746),(254,8892375605649107108009),(255,1085494517749563561),(256,126454307012641),(257,4464630041924447559735),(260,1777696),(264,968387730009669767),(265,1116976276310736918),(266,1053962173599563979),(267,14563565622),(268,112711351361651),(269,56628540211242),(270,1017933926738903154),(271,1121528813870096557),(272,67),(273,131955220398129),(274,71032730740470035249758256),(277,1080950779504238625),(278,1121528814138654798),(288,277330306866150151540777033762),(291,1053962170176331806),(295,8486430102297896083471),(296,1040449721489907826),(297,977394932284088435),(302,9187564034978701623374),(303,1017931725836279922),(305,102816485367922),(306,102816350888050),(307,102266662445202),(308,102266662445171),(309,98968060182643),(311,1121513968651141234),(312,9187537022175688433817),(313,113257281486880),(315,14698135585),(316,581898014827530457770201899039),(320,1103501218133999731),(322,7969808679346279465096),(324,7583563793),(325,128102769434758),(326,15705358458),(333,1121515068296486990),(334,1349350271549453782985492284628224285367124002),(338,981904030141407347),(339,94015156838448),(343,74962256181087480773615648),(345,1080992565912526906),(348,7933050324479938633874),(349,9187564043223227007144),(352,292764214899236889),(354,468430991934480439),(358,508942495712010265),(359,1085491768768553075),(360,136904970092658),(369,16175014064),(377,1117021357562265632),(381,14362820694),(382,35738154893344),(383,35738154827808),(384,1058466323385409650),(385,292766414593589277),(386,127008023109834),(387,8671010166567828144242),(388,72846488535436116512604174),(389,136350046027809),(390,111608618246226),(396,47834058006550),(398,124807254859944),(404,579412158749386351416747417632),(410,19940712121438404135620792215157440546),(411,1035947225669755014),(412,67627549057056),(414,136903694557298),(415,75264524642103368145567896),(417,1121508469750571122),(418,103916332540019),(423,1053909936528351254),(424,128657491083328),(426,981870488928608284),(429,131955220480054),(430,1058472920589369458),(431,8080637785666051260531),(433,86869069914142),(434,1058472920454709362),(439,136350045511710),(443,702641815480746017),(445,614090802672227041347755048991),(446,16644243513),(447,136351924568121),(449,10994750418568285085706),(450,1085496718316085297),(452,128657491943534),(453,435806883542358030672054009992),(456,15436726394),(458,132506923524145),(459,495439944778072078),(460,495439944778039310),(461,8080642293117458972786),(462,113813212414094),(463,127007821799590),(467,37178933583186820344504342),(473,7637663695530825400353),(476,69521130762133115729756224),(477,534855084335065969377579974791),(485,999527),(487,4095469949129316368406),(488,65288156192370657376477319),(492,83568722706455),(493,127558852821031),(495,118211795902578),(497,120410819158130),(499,117112149532786),(500,120410953375858),(502,118211661160562),(504,981902380739747955),(506,1058466322848489614),(508,127008090284239),(509,4888642616121620456355202832990353),(510,136355548889145),(511,119859250577472),(515,1121524415823773900),(516,1121515066552057970),(517,1040449724912812182),(519,136352126935208),(520,114363102503110),(522,8560329705974331482318),(523,48384350765078),(524,48384350666774),(525,47834259308566),(527,1121523315238363340),(528,1121528813870309583),(529,132506922229809),(531,9150666050924544786488),(542,72845455022299458979495961),(544,83568991150113),(551,1058472919313989746),(553,1080950781651451934),(555,136354006220952),(556,1058466322915647630),(557,9150553451042148909206),(558,7933054828629254725777),(561,508967238281003073),(562,5906235424),(563,4501523517975896342554),(576,8892389055965251952672),(577,14363025563),(578,9187460451637516640371),(579,126453501190160),(580,1040450824827379878),(581,4464503914743111925791),(582,129206173802666),(583,102265050841121),(584,463918595677175839),(585,3800425643785433899033),(586,8187928607),(587,8080642293117190619286),(588,720976),(589,5906112544),(590,9187559539073642471538),(591,83567246057496),(592,136353266909241),(593,136902956515442),(595,1085497266461343889),(596,1040455773166624902),(597,129208120270962),(598,15705358563),(599,15436898419),(600,15705333875),(601,8892389116448593272946),(603,6862891419088592519224),(606,515036254908655010448426500232),(608,1121523864255914168),(609,132505312829647),(613,37177826652427865249013782),(619,297137347494716231541116469282),(620,986406530055569587),(628,5030631863956759284345363652730944),(632,1049400842967154736),(636,1017933926738837618),(639,14362001441),(649,129207784546474),(652,833213763510747167),(653,1121528264315601077),(656,1085496716772851885),(661,1080947480969535511),(662,968390482009923719),(663,75264303213621040587071630),(668,1085496718316462287),(670,8671010155020405497970),(674,9150643490042971422751),(676,120410416431246),(677,113257281847400),(680,508967238012370992),(682,74961444137018329305636886),(683,1121528812326559913),(685,999531),(688,1117021362931564654),(693,1794261),(695,97863179329587),(696,75264192533105464797053010),(698,72544183289011333067784223),(700,134705409843314),(701,463918594133516319),(702,124808731189362),(703,134155586912370),(704,134155586650226),(705,134154512908402),(706,124258908258418),(708,64986551913254707258335368),(709,16712114290),(710,136905641074802),(711,136905640812658),(712,16443416690),(713,16443154546),(716,72544035183602647655964703),(717,136355884990579),(719,74962256289151882201849887),(720,64987289796530653948436616),(721,66528238960696),(722,9150296691427831447582),(723,66527433523256),(725,9150666011336287453214),(734,136349106503713),(739,963801110274261023),(745,8486470661086043594866),(746,130299711840321),(747,1085481323139809415),(749,1058470171944542378),(751,66526359715872),(752,544997684231733304),(753,1080967826968477808),(754,67078330368065),(756,5838725145),(757,1121528812796502220),(760,986406525491798130),(761,14942159955973048975366),(762,14315123789751604543522),(763,62265288029301453409935392),(764,128657491189793),(766,1080977170870697999),(767,13097638688034136662050),(768,3186983),(769,136903694680178),(770,3186987),(774,64987511238522682488291475),(776,1098998718152204402),(777,711649014735487006),(778,391843957598208031),(779,963826950475472910),(780,128657491943547),(783,1035908187906162790),(785,136903291977842),(786,999537),(787,75264635318065312367788238),(788,1080944184179867760),(789,5903674260600472608903),(790,1116991675178483832),(791,119860593516682),(792,43435675926559),(793,66528238829624),(795,1053968771272630311),(796,614090803668783572939612545056),(797,66526292607008),(798,1116972981198831736),(799,1053922586415644778),(800,62126769389606),(801,8634062628076712550547),(803,128655411290235),(805,75264635367604908268863694),(815,75264487744112172197150889),(817,1121514518406955189),(825,596734554919356978718689050764),(833,62128245694489),(836,128655411011707),(838,119311374549144),(839,4464621029226292191287),(843,999503),(852,1085492317383893107),(861,80273610948662),(862,837749804301860922),(864,10200817688),(866,927821796849270862),(867,544971293066715168),(868,128657491189824),(870,1058470170803470504),(871,98968060395688),(872,16108011642),(873,9187564045424532250829),(875,657604719695413281),(877,1085494517682487497),(879,1058472916428152946),(880,102262836715574),(884,8120885280),(890,62126769537080),(895,1117010367815032890),(900,1058470171944542347),(904,62129386946625),(910,1062978720179241074),(918,842271545871089778),(921,131956831281216),(924,8855473096552094556231),(926,5368971295),(928,986406529451376754),(929,968391028141899890),(930,544997683157917728),(933,124259512524914),(934,65289410679054060817121415),(935,13758324851),(939,10537099379),(941,8707921659766699933834),(943,48383880593439),(947,8043753311868605218931),(950,124259244089458),(952,1058473471284658290),(954,15168348274),(956,16107307057),(957,131956832059503),(959,1777873),(962,16108011631),(964,8892371094353368219762),(965,495452590436827191),(968,770202407363797126),(969,1058459725644046478),(972,124259109585010),(973,119311441690777),(975,48383880863775),(976,7969961829223145652376),(978,544971292731129894),(979,8523377665534265466995),(984,116562259992721),(987,1080949679992578107),(989,1040450275608043655),(990,128657491705979),(992,1049465171377447046),(994,65289410557456870878118033),(995,986406526565662867),(996,1058472919582457970),(997,986399381619105906),(1001,968358042658750528),(1003,7969961830324536705174),(1004,102266997989522),(1005,16375980203),(1006,132506923630800),(1007,124259378307186),(1008,1040449725315334286),(1009,1121523864993988761),(1011,132506923434153),(1012,1049405239469809719),(1013,118210990121095),(1016,8633720317667097591872),(1018,292764215704543257),(1019,80273610948672),(1020,1040449725382910154),(1022,119856968712225),(1023,118211795427475),(1024,13825425472),(1025,544997684567400496),(1026,7527100332376132337812),(1027,986406530122899655),(1028,136353803870262),(1029,1121530462063755417),(1030,1085496716839846064),(1031,391858252256116767),(1032,1121515068162900152),(1033,716152614697943104),(1034,1062978718636040331),(1035,136904365719666),(1036,6107627552),(1038,70730204155680543035883546),(1039,136904768684146),(1041,16107815034),(1042,16174915760),(1043,109407245885465),(1046,13825335360),(1047,12080865429),(1049,1121528809910419486),(1050,116560246309013),(1051,132506923270320),(1053,132505111175335),(1054,544997684231725112),(1055,1121495274805854322),(1056,8892389025178322346016),(1057,16108044399),(1058,7583948832),(1059,8523364149783822516369),(1060,129206173802669),(1061,131955691233424),(1062,544983387358937113),(1063,1040445877024571527),(1064,571996610391591617800491286642),(1066,6494024117452704669832),(1067,16644513965),(1068,101716705247376),(1069,15436554407),(1070,118211594518678),(1071,7489927593560938135594),(1073,127558852821169),(1074,8523364152535823220878),(1076,1085494518420791410),(1078,65289669010057027776749704),(1079,8892389103253648261258),(1082,716158662482206859),(1083,149740858133950313615905911818421281112070),(1084,252231818252902425),(1085,455612715245090992391564951686),(1086,1117021357562339383),(1087,896276805899272230),(1089,945869731537051763),(1090,292764214899187734),(1091,98410049232918),(1092,5906112541),(1093,97311141593120),(1094,1116976274834137143),(1095,128107534688406),(1096,914291202797592593),(1097,986402131404865678),(1098,1040445877024710791),(1099,1121520564580032626),(1100,136353804386393),(1101,132505379938511),(1102,68312389324379838768627766),(1103,14161240179),(1104,129207784136843),(1105,1058466322848465038),(1107,1098998170074448028),(1109,968361341193633816),(1110,132506923581610),(1111,981902925864427635),(1113,292766415130460189),(1115,517946396499173414),(1116,986407080079450226),(1117,1099002568590942322),(1118,1117025211356913779),(1119,136905036890226),(1120,1085481323207401670),(1122,124256962101362),(1123,1117022462577901683),(1124,1794248),(1125,986406529451647123),(1126,136904768422002),(1127,495452587550965774),(1128,1121511768487010418),(1129,517946396499173398),(1130,83016886444070),(1132,1017928976990093426),(1133,986406529921523826),(1134,127008760782983),(1135,986406526230118514),(1136,113260302041103),(1138,62128312811537),(1139,124257364779122),(1141,508967235394813966),(1142,136349911810081),(1143,1040449725651321031),(1144,1058466323049865370),(1146,876603),(1147,136349642858551),(1148,8707921675709417136242),(1150,14161641672),(1151,8338910223695174844530),(1152,1040449725315760270),(1153,136904970133618),(1154,968390482010407111),(1155,9039972078437486870642),(1156,131956629979247),(1157,35737886253073),(1158,1117024662808887328),(1159,50033148026909),(1160,9150670557827942711496),(1163,118211594494102),(1164,569518312461471699435135221875),(1166,968387729405624455),(1167,8080642265625910141042),(1168,118211795632242),(1169,9150670557277918281843),(1171,71032472508611135775236211),(1172,62128313196576),(1175,7637843847213575487627),(1177,968386083359498375),(1178,1116976274834063392),(1179,1121525511442636914),(1180,69823546729544850863652978),(1181,1058466322915647686),(1185,136905573990569),(1186,79168461332495),(1187,163354313698808544749995540239617727201314),(1188,8043744285425212391538),(1189,120410617782426),(1190,127007620407462),(1191,136904365981810),(1192,544971293066723360),(1196,1058473471284396146),(1197,1121528813870252208),(1198,72845455022300008735309849),(1199,109407313256470),(1200,47834124779545),(1201,544997684231471129),(1202,1121520566325100658),(1204,116004383023126),(1205,1040449725517127830),(1207,71032915262005098922950770),(1208,129207784661197),(1209,129207784562893),(1210,936862535235395729),(1211,490948987923595309),(1214,70730241089747271422132338),(1216,9150666037725439205408),(1218,1062978719843827884),(1219,118761685926023),(1220,114363102478471),(1221,1080949679992610849),(1222,15705161850),(1223,8486466158589753508040),(1224,62129655373889),(1226,16108044410),(1227,102262299803702),(1228,463918595878543382),(1231,1058472916629209118),(1232,508967238280683537),(1233,14027046966),(1236,534855084408654759800486330503),(1237,8671005660219488985293),(1239,544999334170386519),(1240,1058466323049701515),(1242,16711630958),(1246,1121528814205984976),(1247,1121528813064659058),(1248,549489187821445149),(1250,128101225529400),(1254,8634058125577939419334),(1256,981886983012835361),(1258,70126220870273081181192336),(1262,72846340893923491622494343),(1270,7896134291937579958322),(1271,118211594018951),(1272,8486466131094915186738),(1274,972895731106177177),(1275,1638557),(1276,1022384193340588082),(1283,1121523315976626377),(1286,132506990485703),(1288,968386083359547545),(1300,127008761258150),(1301,396364601467789343),(1306,1085496717242679497),(1311,896308694488260742),(1313,62126769504288),(1314,14698479773),(1316,508942495712018457),(1317,127558852821160),(1319,1085496718383489169),(1321,132505379938449),(1322,136903762043084),(1325,136903761952921),(1328,1121528814138753193),(1329,97318256050320),(1333,136903896277207),(1335,136904835915995),(1339,711652314142883979),(1342,8486479672687237652682),(1343,136903896277145),(1349,136905641001160),(1352,1058466322848104590),(1356,10604380193),(1358,11275657359),(1361,14564286664),(1363,1058460275534192779),(1367,1058460275534569670),(1369,132506923507916),(1372,136354006221005),(1373,614091105900292572029304602831),(1374,103916332540050),(1375,132506923376816),(1381,1121523315305160857),(1385,517963990832963606),(1390,1085487371528036553),(1393,136903694680245),(1396,136905574121681),(1398,83016886444082),(1399,132505849700559),(1400,1022377595532795942),(1403,75264155635160452833616006),(1404,579421832554398342737652990090),(1405,1085496717980688557),(1407,495439392941621279),(1410,14315123796898967068706),(1411,98967590600758),(1412,11031603344631304355874),(1414,116010960453811),(1415,13825335350),(1418,981904030141407378),(1420,932325396946477110),(1426,1040451924674601159),(1428,86871888756769),(1436,113260301385743),(1438,8043748777478558138458),(1439,127008761233542),(1442,1040455773166575750),(1444,5903674262249538699403),(1448,7711459682873678921864),(1450,810742502202261534),(1452,98967590600768),(1454,113260167282721),(1457,1035945567341568064),(1460,119861130453138),(1462,131957100494959),(1463,131955220938833),(1466,132506923630768),(1471,47833453633558),(1472,7969961829221736317074),(1474,62129386946608),(1479,1085494518957547689),(1483,35737886392352),(1484,1121528814205984944),(1488,136905036882101),(1493,1121528813870317781),(1495,136903694917801),(1497,4243192539750297198647),(1498,134156593750204),(1500,9187460452737296728210),(1503,119310971953294),(1504,131955220422710),(1505,129206643695786),(1507,113260301303823),(1513,119311374590104),(1515,72846488431799445993488416),(1517,9150670554528199868616),(1519,9150666051479267508390),(1521,8671005660219421343883),(1522,8634098664021563957402),(1525,124806650757288),(1526,98967590600871),(1530,1022419930287661190),(1532,136903225057464),(1536,1121528813870252205),(1539,98967590625448),(1540,927840490828922958),(1541,126457662259239),(1543,15705358447),(1544,1121528813870399656),(1545,495422349840211985),(1551,128655343140907),(1552,8188272750),(1555,136354877866023),(1557,1085481323140030609),(1562,463924643528040503),(1563,391843957598109727),(1565,129207784399021),(1566,544992185599582233),(1571,43433930833951),(1573,132506923434160),(1577,15705161839),(1581,9187406391946964574286),(1582,101712409403424),(1585,8855486620552029077654),(1586,90069032322399539177029670),(1589,1040445877024596103),(1592,1058466322915647623),(1594,1121530463808970936),(1595,129206509478058),(1596,1085496716705767594),(1598,1085496717511073962),(1601,1085496718316142761),(1602,544971292731113504),(1605,136903761567897),(1612,8892398123648451748008),(1613,4243251068951186563121),(1618,8188182593),(1619,1058470171944542394),(1623,15839207605),(1625,900823841806647468),(1626,1085497268072161425),(1628,1085494517279621265),(1630,1085497268071800977),(1631,806210858115325990),(1639,806192165813674015),(1644,15436726383),(1645,1121530461996646552),(1651,136903694655641),(1654,1058470171474780360),(1655,132505111232685),(1656,56628540211214),(1657,4464503914743112024095),(1658,1085466478256726161),(1661,544997681681326112),(1665,16107815023),(1669,113259361861647),(1670,1085496718316085393),(1673,136902889349273),(1679,1121528813870317752),(1682,35737886392351),(1683,499930348655091734),(1687,55617266144289887205113992),(1689,1085494517749383337),(1690,9150620954450232475679),(1693,62870046285209169762017416),(1694,62126769537056),(1695,544992184123187250),(1696,69519064343939762495045662),(1700,544992735355478071),(1703,1117005962520567865),(1705,1121530463137374361),(1706,1080962878159519856),(1707,131951865233441),(1709,127008760709191),(1710,7711567773113227837576),(1713,10604478497),(1714,102262836715584),(1715,98967926169768),(1718,544992185599778838),(1722,1117021365079072888),(1727,128655343706166),(1729,981886983952359454),(1731,8670956114573656211590),(1738,119859250683958),(1742,10201727009),(1743,1080949682677350433),(1745,596747853951963501626255376520),(1747,1085496717980680364),(1748,1053968769125146726),(1750,1035947773545898086),(1752,1058470170803527819),(1757,1080981568514555993),(1762,43433930866702),(1770,435803256506617749804300730504),(1771,1117024664419237999),(1778,1117024663345430617),(1779,1116994970424639603),(1780,508963388580814862),(1781,10604445729),(1782,515036254908636992201424986248),(1783,102264782405665),(1788,86321931624585),(1789,8188207169),(1790,8043618165941666365563),(1793,56825306493165181198278796),(1795,119859250683968),(1796,113260301500449),(1797,126454441230369),(1798,711649014735487009),(1799,981886983952359457),(1800,1080983769819603056),(1803,1117005965339533344),(1804,120410953367702),(1809,1085496712611577990),(1811,1085496717980704954),(1812,131955221004366),(1814,1035945575864393792),(1815,132506923524303),(1818,1085484072322023622),(1819,1085496717980950683),(1823,1085496716705276043),(1828,8892371093803142553798),(1832,7637672709877644050571),(1835,70730536206127803474788490),(1841,131952066560058),(1842,8671010166567827783815),(1844,534854175943384603354314457224),(1848,118761685377159),(1850,119857371365409),(1851,113259361976353),(1852,119856431841313),(1853,1053921484755968033),(1854,128653464518689),(1857,128653061865505),(1865,131956831289383),(1867,119857237147681),(1868,495439394686681119),(1876,1058466323519627468),(1884,968361341193633856),(1885,9150269669832617623577),(1886,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c03480bf0241 0x4a43aa8d570156 0x19c08c80b30012 0x1a6076836480cf) (w 0x2cfa055cd9f0289 0x1a43a486f3104e 0x243c288431212 0x1bca05bc0670cf6)) (q (w 0xf5c033867b0116 0x2cc3aa80b70e92 0x12a41ea89f880cf 0x9642ec878512d6) (w 0x1bcc68182f50e0e 0x2405b806701da 0x22e6dd80aa80cf 0x1d542e2806700d9))) (q (q (w 0x512055ce630166 0x384205bc71b02ee 0x394214406b80d6 0x2fe1f6860c817b) (w 0x21da090c2210be5 0x88406e41298442 0x31e11080c681bb 0x4ea095c17511bd)) (q (w 0x4ee0da871b02ee 0x1e6c21283171d31 0x1cec17a86b301e2 0x26c41ac836916da) (w 0x4ac31484711296 0x2cc1f4813b02ea 0x4ac03586d08257 0x1ac09e86d08277)))) (q (q (q (w 0x2424036413d8256 0x4f4095806b0952 0x4ac0b1406b8276 0xa02035c06b0e76) (w 0x12d4063412b850e 0x4ee298815c818f 0x124a09ec5330731 0x1c1dd415d8872)) (q (w 0x5b61b4889282c7 0x19320bac3690a91 0x2ca20bec6f30512 0x5b4040807908f6) (w 0x62e607803c8307 0x1d0418284af0e12 0x354109418f86d2 0xcdc1a4881f1cd2))) (q (q (w 0x3d40188b250f82 0xd7c0b68081000e 0x100c1ea818f001a 0xda423d88c908e2) (w 0x121c4d08e9281eb 0x1b411884fb0fe2 0x1de40328575045e 0x38d409b878508a6)) (q (w 0x1e423d819501ea 0xd7c0c1816d0102 0x11c4201818f001a 0x21fc71a40f586d2) (w 0xd8c35784530372 0x1ba437b41378d3e 0x9e43e085af036b 0x4dc018889b1c6a))))) (q (q (q (q (w 0x12942bc838d1d52 0x13428887c90e12 0x11c41ea840301ea 0x60c0c7800d06be) (w 0xda40b680790102 0x75c13c41c5800e 0xc40e2817d03d3 0x1f2438484a5026e)) (q (w 0xf5420180f5009a 0x63c006835f08e2 0x5b403c80810306 0x96c14a407986d2) (w 0x1e4025817481eb 0x1e645081648097 0xf0428f881510dd 0x18cc2b48290826f))) (q (q (w 0x1dfc557416d8546 0x5f6460898e82eb 0x1c6a0c1cd6500d9 0xcf4631418f8456) (w 0x3dc6f541c5903e 0x3a0c1fd87168417 0x59c41681590e36 0x14d429d818701ee)) (q (w 0x3dc6ce820b0a7e 0x12ac64c88f881ef 0x84e29a871a8417 0x84c0c485350cb9) (w 0x2cfc0ef8a3e8443 0x12cc2558107020a 0x2e617a80b88457 0x131429088590abd)))) (q (q (q (w 0xb8a121c3a10746 0xa2c42b810510b2 0x21ec12184cd09b6 0xc84724425b837e) (w 0xc5441d814f04f3 0x30c63c84031136 0x6c40d7826903f6 0x59411580b904b6)) (q (w 0x4c0718119018a 0x2ecc255414f85ea 0xf6c14a41fb894a 0x236428582590aa6) (w 0xe427f822b83f6 0x39e40b2890101a2 0x20408d8aa706d6 0x5fc0b3800d0096))) (q (q (w 0x14fc32c853b0cb6 0x194c17a864f027e 0xa0654c82210a82 0x154c08188571309) (w 0x133c263801b09b6 0x39e427f81fb0037 0x226c4518933019a 0x225419780e70782)) (q (w 0x193c140814f0106 0x194c32c82f5027e 0x14ec2a0853f0cb6 0x2a6407b86c102ce) (w 0x1c4a0a7c22102fe 0x249c27f82819766 0x84637c80830422 0x9a469984c30185)))))) (q (q (q (q (q (w 0x59412d81b103ba 0x8440d28119018a 0x24bc09f84ab094a 0xbd40bf8a9902ce) (w 0x34ca0eeca99105a 0x90c1d0810303b6 0x464062816504b6 0xcbc0b38a9902fe)) (q (w 0x1fdc4098b4883b7 0xe4c0ee832f03b6 0x5fc54c8167105a 0x1e6040807883b7) (w 0x1fdc08c80b902c9 0x1e60b3832f00f2 0xbd444d80cd0035 0x20b403c8b3f112a))) (q (q (w 0x5fc54c816703b6 0x1e629d87188037 0x1c4c17a822b0df1 0xe40258aa706d6) (w 0x1fdc27f882d01a2 0x39c07180e9027e 0x6240e580790036 0x1b0454c8221029e)) (q (w 0x2e3c199401b81ee 0x1a44b78b3f153a 0x2542c440798956 0x136c701855d081e) (w 0xc5452780610a3e 0x31420587ff14a6 0x380c1a280c2812b 0xc4c0308a4507e2)))) (q (q (q (w 0x103a05cc0c5061e 0x53e7018805045a 0x9ec52282a50185 0x4465c8103020a) (w 0x53c02f8091011e 0x3140df80950172 0xd45a88d32811f 0x63403c808f0496)) (q (w 0xbd43458119018a 0x1b1203cc0e30a82 0x1284469408f8a82 0x31d410f8c5a8123) (w 0x20ea048c5cd0122 0x25bc3ba81bf14a6 0x3a437e80910956 0x19cc0aa82f501a2))) (q (q (w 0x1a2c08d805910ea 0x1dc0b3813f0a82 0x1b040b38079011e 0x4ac1418bb480f3) (w 0x2c06582850206 0xb412582490416 0x29c0a481ec811f 0x1a2c047809f1972)) (q (w 0xb431582f50a82 0x60403c807b01ce 0x6c07b86c1105a 0x12ac46c407982ce) (w 0x1e603c8d02811f 0xd72048c47d0259 0x13fc3aa835908ce 0xeb408780cd07a2))))) (q (q (q (q (w 0x1ec40158a111146 0xcbc073802d0c56 0x2ac048862918d6 0x1fc3c985d90a6a) (w 0x14d44c5409182ce 0x3dc36082130122 0x119a048c0790036 0x30408786df0bb2)) (q (w 0x38fc74b837701c6 0x116444a80f70d82 0x13fc03f83a906b2 0x2441e489750656) (w 0x63204ac0790036 0x25471180a781c6 0x24471f83c9112a 0x1b0400d807900fe))) (q (q (w 0x5dc350401b81ee 0x368c18a40798df2 0x8ca048c0e3018a 0x1a5c362409580ca) (w 0x9d41a084d68157 0x2e617f8b971252 0x34ca061c3af12b9 0xb414241038496)) (q (w 0x3dc036412b81d6 0x5262df806c81ef 0x1e6a0a7c4ab1495 0x113467341bf88fe) (w 0x1f8407983f88397 0x21c2f8801c81e7 0x76e4e8806c810f 0x237a0eece770a82)))) (q (q (q (w 0x5fc2a081dd0352 0x20c0b082f51cee 0x99a0eec0ef00f6 0x39da105c7d91a5e) (w 0x62432c42118d2e 0x4740ed42138e2e 0xbd473b817f0a82 0x3bc0ee891d02ca)) (q (w 0x20bc080421f82ce 0x77410f81650256 0x282080c16701de 0x4043cd8387071e) (w 0x59c0ee821f005a 0x59c44f81648203 0x77403d8d9c83bb 0x3bc198842f0202))) (q (q (w 0x87e2518a5483bb 0x247436081871039 0xf54080810f02c2 0xcc421783e906ca) (w 0x21a087c1dd01de 0x43c0b2807b0106 0x3bc003816703ba 0x16fc17a8dee810f)) (q (w 0x404077808704a2 0x474092806c810f 0xbd40b2810102b2 0x3bc03d891d19b2) (w 0x4046ce808702ce 0x2c193886c810f 0x3be030805f062a 0x21c54c81671351))))))) (q (q (q (q (q (q (w 0x37aa080c0871bd6 0x334077410f810e 0xb4095810b020a 0x40408780eb1532) (w 0x21c6b1808702ce 0x2415c89ee81df 0x59c01680a100fa 0x2a646b1879b00c2)) (q (w 0x21c6f5808701de 0x4060438a9881df 0x21c080802d1bd5 0x261c15c83148203) (w 0x3343d880090fd6 0x4040b380eb020a 0x21c54c8d631bd6 0x1dfc077408781de))) (q (q (w 0x3b43e34087810e 0x22ac06080aa81db 0x6240c380130d82 0x9dc07680870fee) (w 0x3a443a82108027 0xd4c05040ef8096 0x291425688db1272 0x87407f847508f2)) (q (w 0x367403b805901f2 0x9dc0b3801301de 0x59403b83768027 0x4c0ac817f01d2) (w 0x9dc0b380ed010e 0x3be08e83768027 0x9dc0768013025e 0x211c1004013810e)))) (q (q (q (w 0x5fc2a0853f16ba 0x3e6036815901d2 0x3a459e84411d71 0x13442a5862881ff) (w 0x145c48c85af1822 0x6840d6850f056e 0xd41f08405034a 0x334082810713ea)) (q (w 0x21c0b38743088e 0x40607f831306e2 0x11043fb83e110b9 0x3fc4c681010ffa) (w 0xc4c07c8013010e 0x3de07b86c08203 0x40443a810781d2 0xf2c30f410181f2))) (q (q (w 0x43e43a8847031a 0x21c080807f020e 0x21c087410181f2 0x16c22e410780fe) (w 0x4c08380ff0f62 0x3a40c2801c80b7 0x143c47a863e81ff 0x41e0d281a10d7a)) (q (w 0x314701875b1319 0x18bc1c681070232 0x3fc43a808701ee 0x184009810100b6) (w 0x245c18a40f781f2 0x2ae04380aa820f 0x6140558df90b41 0x3fc43a80f7003a))))) (q (q (q (q (w 0x3e4009816700b6 0x46c728405b8202 0x12c40ba879a8157 0x12a41fc832b07da) (w 0x21c678821312d6 0xa2c04840f79b3a 0x1de444d855f104a 0x1ffc03280f7046a)) (q (w 0x4fc36b811902ca 0x3a404381670156 0x3e402d82111b3a 0x2461ef842480b7) (w 0x382a055c58d0b05 0x3e602d80f78796 0x27da07fc0e50ba5 0x4c6b1801d0f4e))) (q (q (w 0x4e02d80f907f2 0x16c00981bf1ac5 0x562009c05b1bd6 0x16e009812508f6) (w 0x3b446f891f01dd 0x1e4c22e40ed810e 0xd5424740ef80fe 0x3bc07f8dfd10ea)) (q (w 0x1864703818113a2 0x21c3a1825101da 0x16e02d80e90026 0x16c3ab85bf091d) (w 0x9dc707405b8026 0x34ea009c01300b6 0x383401b88db009e 0x1d044a581ef148a)))) (q (q (q (w 0x21c0b3812707d2 0x4c54c8d631bd6 0x3a6096801c80b7 0x1cb408f80c5017d) (w 0x37ac00980871c1a 0x16c07440bf9ac6 0x358c23e80bf1532 0x15c1d9801c81d3)) (q (w 0x48c02d800d010e 0x4c54c80bf00b2 0xb940aa40579ac6 0x1ec400e40cb8196) (w 0x2840ec8d5d019a 0x134007803510aa 0x164065805b03e6 0x358c05f81231532))) (q (q (w 0x1360b380131bd6 0x7643d880cd1ab9 0xd4050809f042a 0x3344828048813f) (w 0xba40aa805d003a 0x15c027809f001e 0x16407480cb009a 0x59c02d80bf0246)) (q (w 0x2a646b18deb0026 0x12613582d6801f 0x4e4706812303e6 0x59c0d9805f05d2) (w 0x358c6f58013010e 0x122026c00f1532 0xbb40b380130196 0x358c091800d001e)))))) (q (q (q (q (q (w 0x156a027c0131bd6 0x7e473e805780a2 0x3e0078013009e 0xd42c481d91ba9) (w 0x39406280cb0022 0x59c0078e0d023e 0x358c6f58013010e 0x322007c04d1532)) (q (w 0xd418a801104c2 0x47c07280c50f8a 0x184706879b0b42 0x2a64026800f00b2) (w 0x21c0b38deb1ac6 0x3e00982f50026 0x17e2008c47b0f79 0x604349801388f6))) (q (q (w 0x1364c680358e32 0x395c027c32f15f1 0x1c47f84ad009a 0x47417a820b00f6) (w 0x1a4c0b3800f0c56 0x1c6473d802d0302 0xb67418e7d01ce 0x13e003804f18d5)) (q (w 0xa340278c530351 0x1ec315811d005a 0x1c6473d81810d26 0x39f40b380351d06) (w 0x303c04e89f6805b 0x99c13f8e02809f 0x1ec4050405b957a 0x160a02ec0cd01f6)))) (q (q (q (w 0x17470185cd0352 0x1dc0268039009e 0x46c02c805b10ea 0x59c17a802d0c7e) (w 0x39ec0c086931cfa 0x2632016ce830e32 0xb407181190182 0x3a0c73d81810d26)) (q (w 0xb601a87191cfa 0xd3a01ac20907f1 0x29bc40f404d8552 0xa5412a856e809f) (w 0x1a8a02cc1b9186a 0xb6c17f405b8a8a 0x17e0a9806c80bb 0x1dca030c4ab01bd))) (q (q (w 0x290c37940779486 0xaa41a7806c80f7 0x2760b68416810f 0x256a04fc3e312c9) (w 0x1baa050c3af046a 0x2742aa40bf9032 0x8ca04ec0e10162 0x2ed2058c199032e)) (q (w 0x1cfa060c59305de 0x18ea062c8450dd2 0x6c412640c9876e 0x20dc5da8cbd0b36) (w 0x18b2065c51d117a 0xbbc17882ff070a 0x18c2065c0cb05b2 0x120437340df862e))))) (q (q (q (q (w 0x2062072c70f0e7e 0x202440c40e98dfe 0x226c56e827881db 0x2732077c47d13ee) (w 0x55c17b40f98822 0x4060ab8e0881f7 0xbea087c55b0e31 0x466218843707f2)) (q (w 0x2e61da80b90aa1 0x2da08dc3b50e79 0x48430540b79bca 0x48629980b8823f) (w 0x10c40d3405d80ba 0x48e1b383f90ff2 0x1d2a092c3d503d1 0xf1c1d2412b8956))) (q (q (w 0x4e6522812d8642 0x31637480c50ee5 0x39220aac85f0db5 0x11cc19288db0f12) (w 0x22cc34941579192 0x65c32086d482b3 0xc841e28e4882c3 0x5b604b811082cb)) (q (w 0x1c2a0bac07511d5 0x12bc491417f8902 0x6163c280888303 0x45a0c4cde700d9) (w 0xbe44018551041a 0x45e26982ab055a 0x1cfa0c6c3590c61 0x18ea0d3c0e11332)))) (q (q (q (w 0x45c17f41ad9782 0x2aea0dfc23f172e 0x24420eec4ad0eda 0x7a628e87dd068e) (w 0x7be28e8a351221 0x68c2c885d717b5 0x7ba0f9c5850afe 0x34470c420b8736)) (q (w 0xbf42118b96841b 0x82e1f4820a8423 0x23245778a0d02f9 0x5f61b383010a3a) (w 0x1c5a10ac79b0fad 0x1654529421d9ada 0x3042110c7dd15d2 0x11145d5422b8206))) (q (q (w 0x136c1158a53082a 0x163c15885b08457 0xa7c1228b968487 0x92652d8670848b) (w 0x20da12dca071191 0x389c4568da7041e 0x162c535864a841f 0x29ac313426187d2)) (q (w 0x8aa134c3e90b16 0x8ae26d82210962 0x15c213cc529160d 0x1384192842507aa) (w 0x10b41ee88ee84ff 0x32e446442838852 0xa260de8bec850f 0xa2e1fc844510c9)))))))) (q (q (q (q (q (q (q (w 0x512152cc6b0c99 0x356c20c42a98872 0xade3cd8282855b 0xe7a15ccab906b9) (w 0x31c403e80211096 0xb1e421803c8587 0x23c216dc53b0059 0xf2c3774125824a)) (q (w 0xb8e16d806c85bf 0xc7c3cd815f0429 0x57e4b9876d062a 0x34097836d06bd) (w 0x2f61f580bc825f 0x253a10ac4850515 0x1602145c817161a 0x1ce43c542e584ce))) (q (q (w 0xbbe3bd806c85d3 0x13fa0cfc1a5033d 0x2045f142f1801e 0xbe627088108103) (w 0x1a0217dc5311841 0xbc436382dd08f6 0xbec6c185e1086e 0x1abc35b86a10d66)) (q (w 0xb7607d836f0d46 0x1adc16e80af0901 0xc216ec0fb0d46 0x12bc65342fd8dd2) (w 0x1dec0c14305830a 0xbec3ab84b68627 0xc4c15187030e0e 0x624182877b0292)))) (q (q (q (w 0x6060c083050ef6 0x1be20c4c30105f9 0xbc217dc37f1486 0x1be426982fb1a92) (w 0xbee38187070e16 0x381c1b380050a91 0x160c0873300da 0x1b4467d81891c21)) (q (w 0x802182c0050302 0x36b2189c47b0bc2 0xc4e15183130bc2 0xc7e708847b1315) (w 0xbc421b86d10626 0x1a62182c005060a 0x1b40a9847b0606 0x17a181c773047e))) (q (q (w 0x29c31e862b023a 0x61c040807f093e 0x59c00785bd11da 0x141828dd70606) (w 0x1b1a002c2dd05f6 0x1c1c708847b0f6e 0x5b436882a31486 0x38b409d4081800a)) (q (w 0x36b2053c7170e36 0xc7a08ec20108f6 0x29c177811d0d1e 0x14040800f05e2) (w 0x29e70b87728103 0x23b4036847b02a5 0x143bd8081014e 0x14fc0be83fe800b))))) (q (q (q (q (w 0x24452940818e2e 0x33c42ef8d0b0862 0x2dd43ee8235075e 0x12fc18b8e2d09a2) (w 0x1c5c0dc853f0f16 0xfa452981ee8123 0x30d401840a78416 0x1c7c04080908277)) (q (w 0x1410784a50302 0x24623980a68103 0x20604084810009 0x4ea02fc17d00bd) (w 0x1cfc1e581530122 0x2043b4853f00be 0x1410784a50302 0x5f47038c2080bf))) (q (q (w 0x20461a870e8103 0x60438b871f0a7e 0xbc4002820f094a 0x7a41d5408180be) (w 0x1fe1e4807f014f 0x1fc109853f03b5 0x17c0c082dd02fa 0x92c604413b800a)) (q (w 0x30d45ae8e770182 0x2dd2060c2f10006 0x10dc08e80c1138a 0x129417882a30722) (w 0x140c0813b041e 0x1cfa040c08100be 0x1da42de807f186a 0x129402f82f10102)))) (q (q (q (w 0x1616e8005041e 0x2d6202fca431c21 0x26c204407f8cbe 0x9a400e4081926e) (w 0x4761c389aa8183 0x1b42040cc8b0101 0x1d9209dc00500de 0x2b408f418185d2)) (q (w 0x540cc820503e2 0x22dc14782930086 0x1bd40dc8cf10436 0x25cc1164015847e) (w 0x4dc11640438726 0xe4c002813b015b 0x31e21980c6823f 0x14037811f0721))) (q (q (w 0x1c6c3a2870e800b 0x120435b411f8e3e 0x1be467d8706826f 0x189438d413b8e16) (w 0x1b20edc13b0b7e 0xa8c2df8b971936 0x1dca0f4c1db0276 0x16fc0ed81e91bf6)) (q (w 0x14d40d441db8276 0x7a60ed8707091e 0x70c0f4801b0291 0x70e0ed800501f6) (w 0x83c2528e2f0501 0x20b429c80310df2 0x60e00281c30306 0x60c0e1814902fd)))))) (q (q (q (q (q (w 0x38bc074870082ff 0x1d62074c6fd0a72 0x14e471780311766 0x83c25284810e7e) (w 0x5fc2a080e90306 0x249a074c0050386 0x6c0d440838106 0x2ba03cc079091e)) (q (w 0x3a403c81490036 0x50a03cc0050386 0x12ac10786f906fe 0x2142074c00500f2) (w 0x12ac029836500d2 0x12ac65383fe80d3 0xc4255820f023e 0x1e407d899f00d2))) (q (q (w 0x39c156411f800a 0xafc4a840e781a2 0x28a40db806d0f4a 0x12ac0958971062a) (w 0xa8c074800500f2 0x17c03640e9823e 0x83c08f82a301d2 0x17e00280790956)) (q (w 0xc440d884f5029d 0x23c47f83f304ce 0x14d46818067194e 0x3ec4cf80690956) (w 0x12ac107807680d3 0x3a638f800500f2 0x54c183805d0941 0x1dcc11f80e900da)))) (q (q (q (w 0x17c385871f0dba 0x12ac10780690976 0x126202ec00500f2 0x12ac1078307012e) (w 0xbc421b8079000a 0x754525405f80ba 0x25e25581e312b2 0x1a438f805f07fd)) (q (w 0x1e400284ab041e 0x215c0e98bec80bf 0x39c034c10b050a 0x39c3f4895881cf) (w 0x12ac0c384370d82 0x39e04b82f102ce 0x59c0db88d500d1 0x12ac107809700ba))) (q (q (w 0xb92034c00500f2 0x42c4c280e3120e 0x2f7c0f081b1035e 0x59c07d899f00d2) (w 0x12ac107809700ba 0x267a034c00500f2 0x12ac10780fb01ce 0x1402e800f0572)) (q (w 0xfca073c05f00f2 0x38c066808f08f6 0x1a414b810b021a 0x39c47681870d82) (w 0x3ec4cf82b900be 0x25c02e800f02ce 0x1403c84ab041e 0x1654262876680bb))))) (q (q (q (q (w 0x17e226880b0fc6 0x2322034c973083d 0x1740378a5504fe 0x26d402e4079800a) (w 0x1e9c47e814a811f 0x52a04bc59714aa 0x1e9c18a85950806 0x2ebc18a40cd94aa)) (q (w 0xbe42db40e394aa 0xc3428840e794b6 0x96c252807881d3 0x18a203cc00500ba) (w 0x14d468180670106 0x11dc03c812f011e 0x1a4411406785ee 0x74c260406980de))) (q (q (w 0x1e627184c9098e 0x344c6dd852b15a5 0x23c29a8d550eaa 0x1744c2852300f2) (w 0x1f6a03cc031000a 0x14341c084e11516 0x6bc29286cd1496 0x1403480790366)) (q (w 0x52a034c06700ba 0xc41ea85870412 0x9640fd85770ae6 0x1bc00286f90e26) (w 0x2b8a03cc4a500ba 0x25c2918caf0412 0x29543d380e28107 0xa5c02f866a812f)))) (q (q (q (w 0x143838a431492 0x32cc2e8405f80ba 0x17c12c85730b0e 0x2fac04b830f0a46) (w 0x1402e806f0106 0x2a8c4244083894a 0xf542c3814b0ba2 0xc3c12c85770ae6)) (q (w 0x20c29280cd00be 0x129402e800500de 0x1c1c5d9875480bf 0xc4252808f0a6a) (w 0x19c034807900be 0x216408a8d1e80bf 0x2dd43ee8221075e 0x17402f84db0006))) (q (q (w 0x6c047405f800a 0x6e02f800505ee 0xaea02fc00906bd 0x296c68f8acb0562) (w 0x1a628b833480cf 0x6c002890300b9 0x6e22680bc800b 0x1763b5823f05e5)) (q (w 0x1e6195839d083d 0x20e0378dfb0df1 0x34f416c85d5117d 0x1c1c041813a811f) (w 0x1b400280128107 0x20c00282b3091e 0x20e00289948027 0x4c42e1802d00b9))))))) (q (q (q (q (q (q (w 0x26d400980050106 0x1a9a009c0051086 0x17635186b3011e 0x1438c81310ab5) (w 0x25e23d80ee8107 0x36a2008c0050021 0x15412a80831a7e 0xa1c3de40cd800a)) (q (w 0x20c44580050026 0x33404182a30652 0x142b0806d000a 0x21f404b8158819b) (w 0x303c29d8c530e0a 0x20c0098005019a 0x442e1848e8107 0xb6c0368005005a))) (q (q (w 0x26d4008c0050106 0x128c331826e805b 0x205c145827b04fa 0x39c52a833e8107) (w 0x218c29381eb03a6 0x136c26481d11822 0x11940508b96812f 0x336130801c8143)) (q (w 0xa5c05040e38842 0x1460740a18862 0x12c404b40ef805a 0x3ee0098011000a) (w 0x233414b8229172d 0xac441f410d89b6 0x35c12a8679007e 0xa5c0018293051e)))) (q (q (q (w 0xc429d8719021a 0x136c07d88cd01c6 0x4c002802d01de 0xc3c0fb40138022) (w 0x1bc1718012805b 0x14ba002c0050022 0xe40e24011977e 0xfe369822c8027)) (q (w 0x265a055c3e70155 0x4fc0c440d7800a 0x1b46ca80050dee 0x35e3c2800501ae) (w 0x1e140028d7f00d9 0x1416f40d781ae 0x35fc370817c81df 0x35c07780051b2a))) (q (q (w 0x3be2ad86b081af 0x1437186e11bf5 0x3ec183814681f7 0x143798535000a) (w 0x38bc05f40fb81ae 0x1437b80d70232 0x156c37840bf81f6 0x4fc05f80051afe)) (q (w 0x14d44da80bf800a 0x29f206bc0050de6 0x4b404240fb8a06 0x12c1b388c907ea) (w 0x31dc57b8790821b 0x43420f821506c2 0x6940d18580822b 0xfe1c9803e8233))))) (q (q (q (q (w 0x2b208fcadd03ed 0x7da056c0bf0726 0x1294256815509b6 0xe4c02382170106) (w 0x14ec60f80bf00de 0x35c05680050de2 0x1b9c4048928808f 0x207c3bf8c0080df)) (q (w 0x1a5a041c4db1066 0x11c00286e70dc2 0x2fe0028146815b 0x202444440d788f6) (w 0x1b8c06b86850146 0x2b605f80ad000a 0x160028047161d 0x144da4047815a))) (q (q (w 0x2da44a74005808e 0x2b615e8004808f 0x1205fc2630009 0x7d400240d785ce) (w 0x4b60fc80048257 0x12097c72d0009 0x4cc0024131826a 0x49e09380048267)) (q (w 0x1209ac2d70009 0x2b40f8413b85da 0x51e17a80048287 0x120a4c2d30009) (w 0xb24002414f85aa 0x556165800482a7 0x120acc2650009 0x1f2c002416785d6)))) (q (q (q (w 0x5fe44b800482fb 0x120c1c89d0009 0x26c400241879742 0x68e0568c648313) (w 0x120d4c8d10009 0x2fd400241af91ce 0x70e6d880048367 0x120e8c6430009)) (q (w 0x30ec00241d5863a 0x78657d800483b7 0x120f1c2710009 0x97c00241e98c8e) (w 0x7d6308800483e3 0xe0a0fbc6890009 0x232c00240ad815a 0x7ee2f1800483f3))) (q (q (w 0x12035c06b0009 0x1bc37940058092 0x1adc1b7883c8093 0x1da2100c6b30d5e) (w 0x202421b86b7034e 0x2d620a6c031029a 0xa8c2e341a781ae 0x22640a2420b84aa)) (q (w 0x1fac0d0414583f2 0x2644157420f86be 0x684107852d00b6 0x1a8a0fcc12d03f2) (w 0xa5c18b8a43101e 0x3aa43d880931276 0xee401840939522 0x51404980c48427)))))) (q (q (q (q (q (w 0xc41af80b50176 0x11c413b83d503f2 0x231c18a85170a0e 0x24e0aa847708e6) (w 0x83c1af852d1219 0x231c0c783150a0e 0x24c013862908e6 0x4b43c2847702aa)) (q (w 0x1b8c21b809c8127 0x61204ec0310e3e 0x167c35940938126 0x2ee02886d0816b) (w 0x39c402f40938126 0x17e5488253010a 0x141c02f8b6f0449 0x1de43c284af118e))) (q (q (w 0x55423b812d0126 0x1c6c1fe817280bf 0x24c02f86b30cba 0x1b4401480510da2) (w 0x8bc10d824e80bf 0xdea042c23f0c82 0x2f1c11740938c4a 0xc5c1da813c818b)) (q (w 0xc4068879b085a 0x21e416282930cda 0x4f626986e30372 0x1b4401485db04e5) (w 0x1cfa0a2c4af00be 0x176c67d8c27188e 0x1b44014823f095e 0x2e120b9c14500be)))) (q (q (q (w 0x1bbc37b84d31782 0x1b4401485db02e6 0x51411f84af00be 0x361a0a2c1450b4a) (w 0xc428a879b02c6 0x14245867b03f6 0x9c3b9871b0582 0x51435986f31d26)) (q (w 0x1b4401482190bb6 0x2ec02f8785095e 0x12fc2b389ae80bf 0x3840dc84d3052a) (w 0x1e1435187170e3e 0x1adc0b580148177 0xbc405d81770d5e 0x80c35b4015827e))) (q (q (w 0x5405d81770d5e 0x17c178813f016a 0x81458481a2802b 0xa404a8a9080bf) (w 0x2ce4119409580a2 0x6e43c281e7012a 0x2d6204ac6e30e2e 0x1418a81670076)) (q (w 0x296c00d856b0852 0x34c070866d0062 0x1b8c014847701a2 0x84c0b3807e8037) (w 0xa5412a856d026a 0x176c00d8293052e 0x1c5c37181b9012a 0x11dc00a84af0d46))))) (q (q (q (q (w 0x86a00dc0510052 0xec33b407f847e 0xa4441816f1192 0x4ac603807f010a) (w 0x14400a878503ce 0xee368801b047e 0x8c403a82490535 0x8fc0148477059a)) (q (w 0xbfc10280b880ff 0x65c60581b902ea 0x12bc01d85db00fe 0xa400a859d0f0a) (w 0x1b4400d823f00a2 0x142c2e489428077 0x314028802906ce 0x12bc0f3812b160e))) (q (q (w 0x8fc02880150f0a 0xec10b86d10036 0x2560ed8b0680ff 0x2d60188c5d0cbd) (w 0x1b9c5e380951bd2 0xec377807f0bb6 0xa423b8015095e 0xee368801b00a2)) (q (w 0x1b4400d823f054d 0x1fe01d869f0d5e 0x296c28685c90b65 0x290c14b82a10cca) (w 0x2b204ac69f08ee 0x252056c2071612 0x14400d803b00fe 0x5425786d10052)))) (q (q (q (w 0xe424b835e8037 0xa4441836718e2 0x79c09681a102e2 0x1b4401480271d26) (w 0x250a01dc01b0f0a 0x143433d85cb14b6 0xec09a81fb0582 0xa423b802704d6)) (q (w 0x543c284af0da2 0x1c6c74986f30d66 0x156c3b540158036 0x5600d801500a2) (w 0x6e12b8299051d 0x1b4401dc2770051 0x243c3a84015802a 0x14fc71786af0d22))) (q (q (w 0x4ec1d7806d19b2 0x147460388c70fce 0x5425781e1115a 0x10c1c8407f851a) (w 0x54257807f051a 0x2c1406e82928087 0x1cd4361801b190a 0x1c403a8b390942)) (q (w 0x14740aa88c680e3 0x144257807f915a 0x2afc11a8dc4812b 0x22b411688c903ce) (w 0x2ee02882cf0052 0x25405d80750459 0x2562578051059e 0x78404a883300fd))))))))) (q (q (q (q (q (q (q (q (w 0x12bc00a804300a2 0x19dc26881e2802b 0x13c42dc404388c6 0x1bdc0c385970a2e) (w 0xa5c37686b9022e 0x5428e818680ff 0xf345eb40958da2 0x147441b817b14c6)) (q (w 0x1da415180d7115a 0x6c42578717012a 0x3d204ac6d1002a 0xf2c04a40bb81b2) (w 0x1cda04ac28d05be 0x22b471781e715fe 0x5bc02140d98d5e 0x1d940c387170a2e))) (q (q (w 0x1da467d87168087 0x1abc06c87650086 0x1d9411f87168087 0x35c0218235106e) (w 0x14415388ac8087 0x6e42ec823081b3 0x128452d829a81eb 0x1c3c16686711a4a)) (q (w 0x19403a8a910e76 0x144014847701ea 0xdbc2ea818681eb 0x2a4435386a31486) (w 0x3d435988cf00ca 0xa4028804301b2 0x12bc00a80950bb2 0x14406b883681b3)))) (q (q (q (w 0x24ec403803081eb 0x15ac13981250f62 0x19ea092c7790e36 0x11dc0dc82c11a26) (w 0xac04c8356828b 0xa140208629064e 0x34406e844b006e 0xc5416082930cf6)) (q (w 0xff424580310ad6 0x17d40a284ef0ee6 0x8dc36a875d004e 0x9b4092823f0476) (w 0x10c0dc81b10382 0x14407a877908ee 0x5404a85d90052 0x9e06c8235095e))) (q (q (w 0x9c06b883702f1 0x14400a80d9046a 0x8d40624027812a 0x22b441b8e2f03ce) (w 0x290a01bc0d70bb2 0x10e37982ff00fe 0x85c2dd85d90dc6 0x1fc11f86e280ff)) (q (w 0x9c37780370de6 0x12bc04a802900a2 0x9e0578015802a 0x5401d80f70029) (w 0xa84693816e802b 0x16420d403781a6 0x12bc0a788ac8077 0x1fe00a86d100b3))))) (q (q (q (q (w 0x12bc014814f0bb5 0xb84034850c812b 0x8fc0f38cfb0532 0x1a440428a431a7a) (w 0x1ce2042c7650e2e 0x15b4109841b047e 0x2140dc82950462 0x25409385d90336)) (q (w 0x12bc03f80291c6e 0x26600a803101c2 0x91400d80bb0251 0x1cd43618d3d047e) (w 0x1cc2fe8b391816 0x2542ec809900ea 0x5403f80291c6e 0x37c2124073895e))) (q (q (w 0x10aa04cca550536 0xa4c33d80d10f36 0x2ee38d83fd0582 0x1fdc09e893311ed) (w 0xc5c05d823f0e3e 0x11bc04c82230c62 0x8cc0f3851506b2 0x2c404281b90462)) (q (w 0x17644b880730032 0x2540988133024e 0x5403f80291c6e 0x17c69e4019895e) (w 0x17e11f82450c82 0x784039c4811d79 0x13dc00d805f0d66 0x17a00dc6ad0d36)))) (q (q (q (w 0x6c351405f8532 0x64357853f0372 0x124405a4019895e 0x145437b8b0706b2) (w 0x34f4373811703b6 0x2e5c0f382190bb6 0x13dc257822f0086 0x14fc10b86ed0d72)) (q (w 0x1bcc11f80290dde 0x11642b587b08037 0x6c0328bc7128a 0x16403f80290dc6) (w 0x6600a80190d3e 0x6e0cc81610d7d 0x321200cc0190315 0x1c3c39f8071044e))) (q (q (w 0x2374254404380ea 0x38433c803101e6 0x1c6443e83cf01a6 0x25c01e853b18a6) (w 0x3bc2588019058e 0x15c378403d80a2 0xc039403d807a 0x16ac028c03d0d46)) (q (w 0x39c33240578d46 0x11dc52182970542 0x1acc312802900ae 0x14600c86a300a2) (w 0x39202bce650219 0x35c3164059892a 0x1c66418c4b101a 0x120403882350611)))))) (q (q (q (q (q (w 0x1442038c51d0006 0x2032039c36d025a 0x1fe6418c4b034e 0xd641cb83af0211) (w 0x8d411781e70a22 0xa4038870f00fe 0x14400c80590bb2 0x16601e851d0006)) (q (w 0x1c628e81ed17ad 0x1c406b8d0d1811 0x238439f84a1196a 0x6402c80751672) (w 0xf428e800300a2 0xc540aa8bc280b3 0x21642ca86a917f2 0x136c1158ae9049a))) (q (q (w 0x16404b8b99137a 0x6401e80030a3a 0x19ec23b82b680b3 0x3440698a430052) (w 0x18cc1a0824080e3 0x8fc2b28257074e 0x1c40cd8b970522 0xcd2038c0770976)) (q (w 0xbfc0208205015a 0x1eec05e819f045e 0x1b743b0874f0f36 0xa7c14c888d047e) (w 0x12ec03883fd0546 0x208c0148d0309ee 0x6401e805100b2 0x168c21d82408083)))) (q (q (q (w 0x159412b87730c66 0x1c630a8b971486 0x34f411782050241 0xa8c03fc23f00ef) (w 0x66c0388d4f07fa 0x208c020803101c2 0x340c02880190976 0x1640b6404180b2)) (q (w 0x10602880430082 0x3554314852500e5 0x2cc0e58acb0f76 0xf7420384cc8087) (w 0x3c45c08331004a 0x295414180b30086 0xa0c068819b00fe 0xa43a78a550536))) (q (q (w 0x340c01e84bb00da 0x10400c859d00b2 0x142368510804b 0x7ec6aa812b0a4a) (w 0x2cc52d8d131596 0x15b46dd8a2a800b 0x8fc002867b0fea 0x10e01484770062)) (q (w 0x39c33880b90cf5 0xbfc1178297040a 0x11dc021816f172e 0x384036819b0052) (w 0xf425d80250062 0x167402c8d0300a2 0x1640b680190082 0x11dc52d85f6804b))))) (q (q (q (q (w 0x17f441180290536 0x10401280751672 0x22ba012c05100b2 0x1e420f811508ee) (w 0x43416180568083 0x1c6c29a806d0052 0x2322021c041007e 0x15c6388021129a)) (q (w 0x12010c029021a 0x1494074400588ee 0x339c5658d550256 0x1d541eb8ad30862) (w 0x14d401b867b000a 0x8401880e100da 0xf4020803f0086 0x1601280510032))) (q (q (w 0x31dc55783c30f21 0x3cc3cd8123115e 0xcac01e800500b6 0xde012801907f2) (w 0xdc09180290125 0x14400c803d0a72 0x1c7a01bc005004a 0xdc01880050dd2)) (q (w 0x94c0ca810a8083 0x11ec00f807d002e 0x15c23b8297111a 0x12ec0148071021a) (w 0x6c0208005004a 0xf401b803100a2 0x1401280930032 0x1a6200bc04100a2)))) (q (q (q (w 0x1d6406583d71382 0x5c71780290902 0x1401b80310082 0x6401e8051004a) (w 0x167425d8076800b 0x1b8c2a086b9047e 0x6e62e80e6802f 0x144200bc0170dcd)) (q (w 0x61c6b3864d1122 0x14745cc822b14c2 0x2f1c2a080170de6 0x1a7c10b803d0dce) (w 0x1bca00bc019000a 0xe4c010825d0c4a 0xf40028217002e 0x40a140178032))) (q (q (w 0x17d430086050376 0x8bc0e482ab040a 0x15046238b9705fe 0x12ec379823f0003) (w 0x1b8c37686b909ee 0xa200fc6e70dee 0x13dc24a8001072a 0x1b9c5e3801f0976)) (q (w 0x1b8c37686b90d3e 0x5c37b8019007a 0x268c6384001800a 0xf43128029021a) (w 0x7e00280190002 0x1bcc71780ed0dd5 0xfe400b803d003e 0x1410b80190002))))))) (q (q (q (q (q (q (w 0x1628281348003 0x14ec38c887d079d 0x146a00bc0e100da 0xdac0e1401981ae) (w 0x8613b8000803f 0x408085410112 0xde5228d62804b 0xf1c63584b1167d)) (q (w 0x4e41b380370642 0x46b18a99004a 0x358c0938015006f 0x18940c740158002) (w 0x5600a80290002 0x26f4600838d00cd 0x5dc04e403d8792 0x2a646f5803d001e))) (q (q (w 0x400a8037004a 0x9c0938088804b 0x94705853f1ac6 0xa200ac0150002) (w 0x2bc00a81910042 0xf645bf40018002 0x562098e2d0cda 0x19c2010c23f1269)) (q (w 0xea012cc0b110a 0x51c00040278636 0x15f424681348003 0x694096818906da) (w 0xd4c1c5402983ea 0x754204849d08aa 0x162c45380d702ce 0x4ec00285d0806f)))) (q (q (q (w 0x4bc04680ab006e 0xa448180c10232 0x16000858b05a2 0x1dfc6f680450151) (w 0xad424e833d03be 0x345b481a919b6 0xa448180c1000a 0x16000858b05a2)) (q (w 0xa444f6808f0de5 0xa5c282813504aa 0x64c09d8cdb0ba2 0x5406a82d10b16) (w 0x240c0608deb0062 0x336a002c0050002 0x1de45cb800d852e 0xa60008deb0b16))) (q (q (w 0x6cc045800d1485 0xa4168858b000a 0x3046f58031002a 0x4d2002c0011206) (w 0x140c28284710afa 0x12f2006c58b0ba2 0x1024031849d0696 0x35c0b3813b03aa)) (q (w 0x11dc464802f001a 0x19a2003c0070002 0x3614889f102ba 0x162c66d82971c52) (w 0x37ac01880d500ba 0x304000862304aa 0x1a017c0011206 0x240178b6908d6))))) (q (q (q (q (w 0xc400a8029000a 0x448182d10182 0x14142418134800b 0xad42e880bf0352) (w 0x162c301833d03aa 0x2f4c559400785a2 0x240c0608007000a 0x12ac5a240058002)) (q (w 0x7c407840098002 0x109a00ac4ab06ca 0x1ac00a80299486 0x37ac002837d0002) (w 0xbc0298028805f 0x1ac6f5800506fa 0x12ac15640298002 0x1bca017c0310002))) (q (q (w 0x109c52186b30b32 0x113a01bcdeb06fa 0x76c00581bd12be 0xdc255802f035e) (w 0xa401880d51132 0x72005c0050002 0x52014c0010122 0x56000802900a6)) (q (w 0x1c3c336815d0e2d 0x44c03040378d46 0x84401b403d8002 0x2c00a8031007a) (w 0x16002837d1bd6 0x81413a80690e39 0x8bc17f819703ce 0x12ec0008075188e)))) (q (q (q (w 0xa84373400b847e 0x3f440040158ce2 0xde00086e30e3e 0x8fc3b980fd0de5) (w 0x1060008495172e 0x44cf80371302 0x41c0a78c7c806f 0x19da021c3e911be)) (q (w 0x1bba013c2a1004e 0x9e013866902ba 0xdf2022ca4300d5 0x13641488b8114d6) (w 0x7a430c81f704aa 0x14028c49500aa 0x1c3c37186a301a6 0xaa401840578cda))) (q (q (w 0x15e6f5866d00ae 0x4066808f00d5 0x95457680a280b3 0x1b402a861904a2) (w 0x4629805906fa 0x13602685e480b7 0x290c39d80cd0e7e 0x19c4373801501a6)) (q (w 0x16e629800100b6 0x336a031c61500f5 0x1dfc69940678b16 0xad403181eb03b2) (w 0xc40008067052e 0x19a406186f680c7 0x226402086150f3e 0x7a412a806306fa)))))) (q (q (q (q (q (w 0x18e01884950282 0x35403185e90ce1 0x37ac002805b0062 0x74453b405b80ae) (w 0xe22031c8df12fa 0x144068845b07d2 0x16c256876d18a6 0x15c02c8001000a)) (q (w 0x28c1c440519bd6 0x14629800100a2 0x302c00a887880a3 0x15c02886710dce) (w 0x954006401580b6 0xc424a80270282 0x94373400d81aa 0x16c00a80d5001a))) (q (q (w 0x18a006c057000a 0x179402a86190292 0x314c00080830d6e 0x37ac0028001008a) (w 0x199402b869f0542 0x22143324015801a 0x1364134845a804b 0x6bc3b680550c32)) (q (w 0x3440368001095a 0x5435781b9004a 0x15c34f800518a6 0x13475e4015801a) (w 0x35452186b30006 0x199434f82a1002a 0x314c6f58057001a 0x19b2002c147000a)))) (q (q (q (w 0x75c008400d92c2 0x564b1871e8023 0x8c38b80111d75 0x1400081c70cda) (w 0x10745578bb88023 0xe41f681c50efe 0x8e0008301038e 0x188c0a9821f0f41)) (q (w 0x42011c0010046 0x14011806b0042 0x1a0c38d40118002 0x8601886a30cda) (w 0x10c406a89690061 0x22fc3bf80fa8047 0x1c011862302a6 0x14000890305a2))) (q (q (w 0xa2459f40078022 0x76c67683211452 0x425588c50f32 0x1dcc749884c8047) (w 0x290c012c6f30cf6 0xcbc29e40278062 0x7c0ed812f0d9e 0x42558023035e)) (q (w 0x1c1be8026803f 0x44002801f0042 0x1c5c61e871e800f 0xdf4521866d0dc6) (w 0x55463c40118062 0x428e85eb117e 0x7bc01c888e8043 0x8e28e89110fba))))) (q (q (q (q (w 0x226c0bd81531241 0x40108023078a 0x17a43364021803e 0x4dc34f40238d46) (w 0x19141e48bd6804f 0x9c48585e90cfe 0xdf4018851d0046 0x140038021007e)) (q (w 0xd601a8004800f 0xe2201fc1530945 0x12b4421858b1176 0x1160008007006a) (w 0xdf433680150e2d 0xd4022837d1486 0x3e200ac00100d6 0x9744a78a6b083a))) (q (q (w 0x43b6889b0726 0x7cc4f7812e808b 0x77402583e909f2 0x1db40f8889b008a) (w 0x400a8035095a 0x1a3200ac007000a 0xad40e9833d0912 0x400c800500ce)) (q (w 0x1c7a01ac007002a 0x13633686e3010e 0x210c65288870281 0xc4026807b00a3) (w 0xdf4003884301aa 0xcf201ac015006a 0x11dc13782b50412 0x205c4a7815916d2)))) (q (q (q (w 0xd400384ad0032 0x9202bc0150002 0xc401a80570022 0xebc2ab4011802a) (w 0x188c0d4800d0d9e 0x162c63a803112d2 0x31d2006c001137e 0x10c4006858b0142)) (q (w 0x97426d811f0002 0x441c9801501aa 0x14ec026400d800a 0x5406a80070e32) (w 0x17a40a84025801a 0x19a201ac3cf194a 0xd601a804d8bd2 0x232401a836301b5))) (q (q (w 0x1c22b8165004a 0xdf400880d50062 0x40028015001a 0xad444d8556801b) (w 0x9740bf87df00ce 0x5400080050726 0x1c00684ad0022 0x1b8c2bd8716804b)) (q (w 0x277201ac37d0d46 0x7a4367812f09d6 0x40018ca50282 0x30ac0f4827880af) (w 0x1bdc326806d17ae 0x15e025890b00ae 0x15c332843d0d6d 0x11cc44d8bdb006a)))))))) (q (q (q (q (q (q (w 0x1c60780110062 0x115c002837d001a 0x35d2002c025002a 0x32940a08637197e) (w 0x8c06d804d181e 0x1c6078031000a 0x37ac0128015001a 0x1e1d782a4800b)) (q (w 0xa52002c1470009 0x1ba4613400d984e 0x5612a82948023 0x4ba011c0011205) (w 0xfa427c80530312 0x1c7a012c0010956 0xff425084370016 0x44cf8037005e))) (q (q (w 0x122017cd030062 0x2fb40de802f01c2 0x76c0d788c91452 0x4255899f003e) (w 0x44a012c0250062 0x9601180250002 0x10240ea8525117d 0x14000809b067a)) (q (w 0x41688a7f005f 0x21143624035800a 0x1363c281808093 0x8c40ce82990bfd) (w 0x3a4c3ae804d186e 0x1acc38d85fd0daa 0xea026c7850002 0x38438787171c5a)))) (q (q (q (w 0x62445c80488077 0x3fc0e6800107d2 0x94002800100d6 0x12841518d348093) (w 0x804139823f1a4a 0x13dc0248031009a 0x185a024c035004a 0x1b9c3778bc71782)) (q (w 0x9400080490146 0x13600083008093 0x1b743b9805f0525 0x13dc374871f0ec2) (w 0xc43c2801101c2 0xebc4c44011809a 0x1bbc35d84d30e22 0x4437186f70de6))) (q (q (w 0xd9c025817d03ca 0xd401280010092 0x3ac22380428023 0x3fc0c48e231172) (w 0x10e002800107d2 0x126387821d0e3d 0x352469281690c65 0x1da415184370d8e)) (q (w 0x136070819b0632 0xb1414980c70831 0xec402681b90636 0x13601880e10222) (w 0x13425088411a49 0xc407085430092 0x9401a80110086 0x9e01386a28093))))) (q (q (q (q (w 0x6d401a80110092 0xd401280430062 0x460088e2f0022 0xd6c018849b0075) (w 0x113452d811d00ba 0x4168802f0862 0x1c3a011c023000a 0x7c000899f0236)) (q (w 0x4b428940258e36 0x1db4004819f062a 0x4255805303e2 0x1284151800a8013) (w 0x44cf80e1006e 0x24018801f1a06 0x2400f802500de 0x38401b400b8046))) (q (q (w 0xc400586f307fa 0x267c011801f0012 0xce438740098002 0x2c578815e8017) (w 0x6e403684d3000a 0xbf43c280010e2e 0x8c00486e30e3e 0x309c02f8d248017)) (q (w 0x33ec11f87610dba 0x8c004878509ee 0x13dc0df40258016 0x1bbc37b86ed0d72) (w 0x243c2800b004a 0x2601181ab0046 0x4359806b016d 0x1f9a004c0230012)))) (q (q (q (w 0x22fc01781d50efe 0x2e28e800105a2 0x8e000801f00c1 0x2d8c03680e10995) (w 0x2c38780290062 0x1c5c29f87130dc6 0x9600880090046 0x1c7c012802105f9)) (q (w 0x132a012c0090016 0x1cfc07083cb0636 0xc437b87690eb2 0xbe011800b0052) (w 0xc4248845f0299 0x1b9c377800b0052 0x120437586e70d2e 0x1982014c023005e))) (q (q (w 0xbe11a823d094e 0x198403283c9014d 0x14fc0178c130462 0xbe28e8769184e) (w 0x2c01088090935 0x94014802f0902 0x2400580110046 0x26004800b004e)) (q (w 0x202005c2a3184d 0x22008c0050002 0x13943b8402184ee 0x1894265831709d2) (w 0x63c5ac80211cea 0xf40ed81af1c12 0x4400784ab003e 0xbc407080011ac6)))))) (q (q (q (q (w 0x414e400f8012 0x7e0dc85a70a7e 0x7c11c89771005 0x3c705843709a6) (w 0xbc427b86bf0e2a 0x2bc0c780110616 0x4fc0bb80091ac6 0x1a3c357400f8012)) (q (w 0x63c00786a3133e 0x358c008830b015e 0x24178813f0002 0x453f804e8013) (w 0xb452d400f800a 0x38446f80308023 0x13ec19a401f81a2 0xbfc1178299040a))) (q (q (w 0xd0a010c23f0c2a 0x954002803f0a32 0xc42568001102e 0x12b4000858b1176) (w 0x652011c009001e 0x216c082802b1632 0x11443a683230066 0x12c46480390306)) (q (w 0x23c0ac88350dce 0x1b8c0028817129e 0x400484ad013e 0x207a012c47b0de6) (w 0x4464845109ce 0x8c0078025000a 0x188c66780308047 0xc543ba84030296)))) (q (q (w 0x39c40f829709c2 0x59c45f838d14b6 0x642c58d53107e 0x960048001000a) (w 0x38c0018d531291 0x426d82430b16 0x960118025000a 0x11c22680130039)) (w 0x440b894f02b2 0x942568013800a 0x13c0090046 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,16174653495),(2,152),(3,8523328081399149674512),(4,1925278),(5,9150620924212186374183),(6,9150620954448621879318),(7,16711999707),(8,1121528813937434777),(9,1121528264047476954),(10,98409981984790),(11,74962034441820491888197663),(12,136905305702581),(13,75264155585591164145246240),(14,119861197521010),(15,8080367521303252688919),(16,92050489634972769687600668906114158864016221103448078),(17,1121516714341957663),(18,9187518967086389133343),(19,9187559499483035467807),(24,1753174),(28,14161666199),(32,5030631862742852208744115099394070),(34,75264524655620766178074782),(35,9187496482084272357490),(37,14698537099),(40,72544182644953152020209686),(42,15704932475),(46,75264487635994439017824286),(53,131955824672880),(54,999534),(65,9187564043221750136862),(81,120410952581174),(82,8855148759859595575326),(100,544983388969500689),(129,1085494517749325969),(135,15704473664),(151,98415552807026),(163,159),(164,1466523),(171,1085494518487900274),(172,12013690994),(173,128657491189814),(179,1548461),(191,136904365744242),(198,111605732392991),(207,9150666051473898553478),(214,8855364963430115491872),(218,136345280757792),(231,7637591606047191334934),(244,15704957051),(251,15704678523),(254,8892375605649107108009),(255,1085494517749563561),(261,7896012674405803417631),(262,120410953367575),(291,1053962170176331806),(296,1040449721489907826),(365,15704383521),(382,14362288160),(383,35738154827808),(424,128657491083328),(433,86869069914142),(439,136350045511710),(485,999527),(500,120410953375858),(510,136355548889145),(516,1121515066552057970),(592,136353266909241),(593,136902956515442),(598,15705358563),(636,1017933926738837618),(709,16712114290),(754,67078330368065),(777,711649014735487006),(778,391843957598208031),(780,128657491943547),(786,999537),(796,614090803668783572939612545056),(797,66526292607008),(868,128657491189824),(871,98968060395688),(934,65289410679054060817121415),(943,48383880593439),(1001,968358042658750528),(1019,80273610948672),(1028,136353803870262),(1035,136904365719666),(1039,136904768684146),(1049,1121528809910419486),(1055,1121495274805854322),(1057,16108044399),(1058,7583948832),(1063,1040445877024571527),(1076,1085494518420791410),(1086,1117021357562339383),(1101,132505379938511),(1124,1794248),(1138,62128312811537),(1172,62128313196576),(1187,163354313698808544749995540239617727201314),(1191,136904365981810),(1258,70126220870273081181192336),(1313,62126769504288),(1321,132505379938449),(1411,98967590600758),(1418,981904030141407378),(1426,1040451924674601159),(1450,810742502202261534),(1483,35737886392352),(1522,8634098664021563957402),(1543,15705358447),(1582,101712409403424),(1618,8188182593),(1655,132505111232685),(1657,4464503914743112024095),(1658,1085466478256726161),(1696,69519064343939762495045662),(1705,1121530463137374361),(1713,10604478497),(1722,1117021365079072888),(1789,8188207169),(1850,119857371365409),(1854,128653464518689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x10240ac844d1629 0x140018817129e 0x12b4013800102fe 0x960118009004a) (w 0x20fc0b384a30035 0x1400c858b1aa6 0x2437186f30002 0x4008881e8033)) (q (w 0x4600c84db000a 0x56402380450039 0x4c0048001102e 0x8c0128011095a) (w 0x91c6fd40118012 0x1acc3518009001e 0x4400080830022 0x114462e874c801f))) (q (q (w 0xe430980cf1192 0x12c239847b02b2 0x1740098817129e 0x12b40bf86a3000a) (w 0x4e35980010012 0x3c00980031065 0x1c3a007c0110d3e 0x9443e988450096)) (q (w 0x1942008c0050002 0x1d7c0e783bf00fa 0x1c3c02587f701c2 0x4401884371252) (w 0x1b438d871f03ee 0x12c25040119086 0x3ac4228b97025e 0x40358251047e)))) (q (q (q (w 0x1d40104005800a 0x21f415184a10dba 0x15412a823f172e 0x1cec1fe80408027) (w 0x38442184bb0026 0xbfc21a89468027 0x19442783af0ebe 0xff436e8021047e)) (q (w 0x21f414f82990546 0x4c0258051033e 0x12ec002803101c2 0x15412a81f71086) (w 0x210c0088ca50022 0x244218350800b 0x4431c8ca48023 0x24421800f000a))) (q (q (w 0x18ec4728006800b 0x12c37981f7033e 0x40518031035a 0x28c404806d0dee) (w 0x3c00488430002 0x56c3124007800a 0x2400286f3000e 0x1e0008156800b)) (q (w 0x1c7c17e800110d2 0x2f92008c005001e 0x13342648317031a 0x4e12a8295036e) (w 0x185200cca530205 0x226c0ff401b8942 0xc4009801b164a 0x1c00f847309be))))) (q (q (q (q (w 0x7a412a81490d9e 0xc000800900aa 0x5e00b80308027 0x3c0048013000e) (w 0x82c02a4013800a 0x21a200dcd750c32 0x5c00980050002 0x2400880130036)) (q (w 0x33bc5834011801e 0x4e00c8a5319ea 0x275200bc0c90dcd 0x232444d8b2509ba) (w 0x11cc009864d002e 0x28c018805503d2 0x1bdc002806d0002 0x44378853b001e))) (q (q (w 0x56c03640058012 0x1bc429d80050027 0xa52002c0090022 0x95400083e9041a) (w 0xa42008c7170372 0x13e412a82950016 0x83400484ad0002 0x13e4008800107d2)) (q (w 0x2400784ad0002 0x5402a400b800a 0x38438b810f0372 0x954070800c8023) (w 0x15412a8cf300aa 0xc40088c0f00da 0x3c00280090016 0xc400781b48017)))) (q (q (q (w 0x2e000800b0146 0x2438b86c90795 0x1b2006c00b000a 0x24607800d0036) (w 0x4c005800f000a 0x2c0028009181e 0x1e00380a4800b 0x11cc00c80c90c91)) (q (w 0x290c359800316aa 0xf140fe400b8d4e 0xc4648b5509ba 0x184c1978a430d66) (w 0x1c018800b0096 0x7dc12a8d410d3e 0x179434f805503d2 0x1a8c00083630012))) (q (w 0x1792001c6b706de 0x1a8c35b8003048e 0x4007800506c6 0x11ec73a40018012) (w 0x2473e8d630b82 0x2416d806d0002 0x1470002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h48 h59 h91 h95 h96 h97 h110 h112 h114 h126 h143
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1076,(R u98 Z2145 98),Z3495⟩,⟨Z341,(R u82 Z1323 82),(R (R u110 Z2377 110) u112 112),Z3940⟩,⟨Z599,(R (R Z1631 u31 31) u160 160),(R Z2726 u181 181),Z4055⟩,⟨(R u48 Z793 48),(R u110 (R u98 Z1936 98) 110),(R (R Z2960 u123 123) u125 125),(R u48 Z793 48)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1121 82),Z2205,Z3765⟩,⟨Z401,Z1400,(R (R u48 Z2460 48) u176 176),Z3965⟩,⟨Z651,Z1778,Z2783,Z4079⟩,⟨(R u82 (R u65 Z862 65) 82),Z1991,(R (R Z3092 u59 59) u188 188),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z194,(R u23 Z1192 23),(R u48 Z2241 48),Z3866⟩,⟨(R u65 Z452 65),Z1456,(R (R Z2619 u59 59) u179 179),(R Z3988 u96 96)⟩,⟨Z698,(R u34 Z1813 34),(R u63 (R u23 Z2826 23) 63),Z4114⟩,⟨(R (R Z965 u87 87) u91 91),Z2040,(R u63 Z3138 63),(R (R Z965 u87 87) u91 91)⟩⟩,⟨⟨Z288,Z1267,(R (R Z2297 u46 46) u173 173),Z3916⟩,⟨Z531,Z1514,Z2681,(R Z4034 u91 91)⟩,⟨(R u95 Z764 95),Z1881,(R Z2911 u128 128),Z4149⟩,⟨(R u82 Z1011 82),Z2094,(R u63 Z3269 63),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1087 18),(R u110 (R u98 Z2154 98) 110),Z3521⟩,⟨(R Z350 u87 87),(R u82 Z1332 82),(R u63 (R u48 Z2392 48) 63),(R Z3946 u96 96)⟩,⟨Z615,(R u34 (R u1 Z1669 1) 34),Z2745,Z4062⟩,⟨(R u48 Z797 48),(R u98 Z1943 98),(R Z2990 u62 62),(R u48 Z797 48)⟩⟩,⟨⟨(R u65 Z130 65),(R u23 Z1136 23),(R (R Z2219 u111 111) u123 123),Z3795⟩,⟨Z405,Z1404,Z2513,Z3970⟩,⟨Z656,Z1782,(R u126 Z2794 126),Z4093⟩,⟨(R u82 Z901 82),(R (R Z2008 u111 111) u119 119),Z3111,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1224,Z2257,Z3897⟩,⟨Z489,(R u95 Z1474 95),(R (R Z2642 u119 119) u123 123),Z3996⟩,⟨Z705,(R u98 Z1829 98),Z2878,Z4120⟩,⟨(R u18 Z972 18),Z2047,(R u126 (R u110 Z3220 110) 126),(R u18 Z972 18)⟩⟩,⟨⟨(R u23 Z306 23),(R Z1283 u91 91),(R u110 Z2307 110),(R Z3923 u91 91)⟩,⟨Z545,Z1534,Z2691,(R Z4039 u91 91)⟩,⟨Z778,Z1893,Z2922,Z4156⟩,⟨(R u23 Z1025 23),Z2102,(R u63 Z3273 63),(R u23 Z1025 23)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1107 82),(R u98 Z2163 98),Z3602⟩,⟨Z382,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u63 Z2399 63),Z3955⟩,⟨Z622,(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),(R Z4068 u96 96)⟩,⟨Z814,(R u98 Z1950 98),(R u126 Z2997 126),Z814⟩⟩,⟨⟨Z175,(R (R (R u23 Z1154 23) u31 31) u151 151),Z2223,Z3813⟩,⟨(R u65 Z437 65),Z1436,(R (R Z2539 u97 97) u114 114),Z3976⟩,⟨Z660,Z1792,(R u63 Z2811 63),Z4103⟩,⟨(R u82 Z907 82),(R u48 Z2013 48),(R (R Z3119 u123 123) u128 128),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1232 u87 87) u96 96),Z2269,(R Z3903 u96 96)⟩,⟨Z512,(R u95 Z1484 95),Z2647,Z4007⟩,⟨(R u110 Z716 110),(R u98 Z1839 98),(R Z2884 u184 184),Z4127⟩,⟨(R u82 Z997 82),(R Z2059 u112 112),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z997 82)⟩⟩,⟨⟨(R u23 Z314 23),(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3928⟩,⟨(R Z559 u91 91),(R u126 Z1546 126),(R Z2696 u114 114),(R Z4045 u91 91)⟩,⟨(R u48 Z784 48),(R Z1900 u97 97),(R (R Z2933 u59 59) u185 185),Z4162⟩,⟨Z1048,(R Z2111 u97 97),Z3324,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1114 82),(R (R Z2195 u59 59) u171 171),Z3641⟩,⟨Z388,Z1395,(R (R u48 (R Z2456 u46 46) 48) u176 176),Z3959⟩,⟨Z645,Z1751,(R Z2778 u62 62),(R Z4074 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u167 167),(R u126 Z3010 126),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z186,(R u23 Z1186 23),(R u48 Z2230 48),Z3847⟩,⟨(R u65 Z446 65),(R (R Z1443 u91 91) u96 96),(R u34 (R u18 Z2561 18) 34),(R Z3983 u91 91)⟩,⟨Z666,Z1799,(R u63 Z2820 63),Z4109⟩,⟨(R u23 Z935 23),Z2021,(R Z3123 u128 128),(R u23 Z935 23)⟩⟩,⟨⟨Z275,Z1248,(R Z2274 u112 112),Z3912⟩,⟨Z524,Z1500,Z2673,Z4011⟩,⟨(R u95 Z753 95),Z1852,(R (R Z2906 u119 119) u128 128),Z4131⟩,⟨(R u82 Z1007 82),Z2083,(R u63 Z3238 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z330,(R u18 Z1306 18),(R u110 Z2364 110),Z3935⟩,⟨Z584,Z1617,Z2708,(R Z4050 u96 96)⟩,⟨Z789,(R u34 Z1906 34),Z2946,Z789⟩,⟨Z1069,(R Z2116 u97 97),Z3488,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1077 18),(R u110 (R u98 Z2148 98) 110),Z3496⟩,⟨Z344,(R u82 Z1325 82),(R u63 (R u48 Z2385 48) 63),Z3942⟩,⟨Z612,(R u34 (R u1 Z1663 1) 34),Z2732,Z4059⟩,⟨Z794,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z794⟩⟩,⟨⟨(R u65 Z127 65),Z1126,Z2211,Z3769⟩,⟨Z402,Z1401,(R (R u48 (R Z2461 u46 46) 48) u176 176),(R Z3966 u96 96)⟩,⟨Z652,Z1779,(R u126 Z2787 126),Z4081⟩,⟨(R u82 (R u65 Z864 65) 82),Z1997,(R (R Z3093 u59 59) u188 188),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1199,(R u48 Z2242 48),Z3868⟩,⟨Z455,(R (R Z1470 u31 31) u157 157),(R (R Z2620 u59 59) u179 179),Z3993⟩,⟨(R u110 Z701 110),(R u98 Z1826 98),Z2859,Z4116⟩,⟨(R (R Z969 u87 87) u91 91),Z2041,(R u63 Z3139 63),(R (R Z969 u87 87) u91 91)⟩⟩,⟨⟨(R Z298 u66 66),Z1268,(R (R Z2299 u46 46) u173 173),Z3918⟩,⟨Z539,(R Z1525 u62 62),Z2682,(R (R Z4035 u91 91) u96 96)⟩,⟨(R u95 Z767 95),Z1882,Z2912,Z4153⟩,⟨(R u82 Z1012 82),Z2096,(R u63 (R u48 Z3270 48) 63),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1088 18),(R u98 Z2157 98),Z3524⟩,⟨(R Z351 u87 87),(R u82 Z1334 82),(R u63 Z2394 63),Z3949⟩,⟨Z616,(R u34 Z1720 34),(R (R Z2747 u119 119) u125 125),Z4063⟩,⟨Z804,(R u98 Z1944 98),(R u126 Z2992 126),Z804⟩⟩,⟨⟨Z139,(R u23 Z1142 23),(R Z2220 u123 123),Z3799⟩,⟨Z406,Z1407,Z2525,Z3971⟩,⟨Z657,Z1789,Z2795,Z4095⟩,⟨(R u82 Z902 82),(R (R Z2009 u111 111) u119 119),Z3112,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1227,Z2258,Z3899⟩,⟨Z497,(R u95 Z1475 95),(R Z2644 u123 123),Z3997⟩,⟨(R u110 Z706 110),(R u98 Z1836 98),(R Z2880 u184 184),Z4121⟩,⟨(R u18 Z981 18),Z2053,(R u126 Z3221 126),(R u18 Z981 18)⟩⟩,⟨⟨(R u23 Z308 23),(R Z1285 u91 91),(R u110 Z2309 110),Z3924⟩,⟨Z547,(R u126 Z1535 126),Z2692,(R Z4040 u91 91)⟩,⟨Z780,Z1894,Z2930,Z4158⟩,⟨Z1032,Z2103,(R u63 (R u48 Z3274 48) 63),Z1032⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1108 82),Z2170,Z3613⟩,⟨Z384,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u63 Z2401 63),Z3956⟩,⟨Z628,(R u98 Z1739 98),(R Z2751 u125 125),(R Z4069 u96 96)⟩,⟨(R (R Z826 u96 96) u112 112),Z1958,(R u126 Z2998 126),(R (R Z826 u96 96) u112 112)⟩⟩,⟨⟨Z176,(R (R (R u23 Z1155 23) u31 31) u151 151),(R u48 Z2224 48),Z3817⟩,⟨(R u65 Z440 65),Z1440,(R u34 (R u18 Z2551 18) 34),Z3977⟩,⟨Z663,(R Z1794 u97 97),(R u63 Z2814 63),Z4104⟩,⟨(R u82 Z910 82),(R u48 Z2016 48),(R (R Z3120 u123 123) u128 128),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1233 u87 87) u96 96),(R Z2270 u112 112),Z3906⟩,⟨Z518,(R u95 Z1485 95),Z2652,Z4008⟩,⟨(R u110 Z717 110),(R u98 Z1840 98),Z2897,Z4128⟩,⟨(R u82 Z998 82),(R Z2063 u112 112),(R u63 Z3232 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u23 Z317 23),(R u18 Z1297 18),(R u126 (R u110 Z2361 110) 126),Z3929⟩,⟨(R Z562 u91 91),(R Z1547 u96 96),(R Z2697 u114 114),(R Z4046 u91 91)⟩,⟨Z785,(R Z1901 u97 97),(R (R Z2934 u59 59) u185 185),Z4163⟩,⟨Z1057,(R Z2112 u97 97),Z3325,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1115 82),(R (R Z2196 u59 59) u171 171),Z3670⟩,⟨Z396,Z1397,(R (R u48 (R Z2457 u46 46) 48) u176 176),Z3961⟩,⟨Z646,Z1763,(R Z2779 u62 62),(R Z4075 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u167 167),(R Z3015 u114 114),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z187,(R u23 Z1187 23),Z2231,Z3849⟩,⟨(R u65 Z447 65),(R (R Z1445 u91 91) u96 96),Z2594,(R Z3984 u91 91)⟩,⟨Z671,(R u34 Z1802 34),(R u63 (R u23 Z2821 23) 63),Z4110⟩,⟨Z941,(R u48 Z2025 48),(R u63 Z3135 63),Z941⟩⟩,⟨⟨Z277,Z1251,(R Z2275 u112 112),Z3913⟩,⟨Z525,Z1502,Z2678,Z4012⟩,⟨(R u95 Z756 95),Z1866,(R (R Z2907 u119 119) u128 128),Z4143⟩,⟨(R u82 Z1008 82),Z2088,(R u63 Z3239 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z331,(R u82 Z1316 82),(R u126 (R u110 Z2365 110) 126),Z3936⟩,⟨Z593,(R (R Z1628 u31 31) u160 160),Z2709,Z4051⟩,⟨(R u48 Z790 48),(R u34 Z1917 34),Z2947,(R u48 Z790 48)⟩,⟨(R Z1070 u87 87),(R u34 Z2119 34),Z3489,(R Z1070 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1081 18),(R u98 Z2151 98),Z3498⟩,⟨(R Z347 u87 87),(R u82 Z1328 82),(R u63 (R u48 Z2388 48) 63),(R Z3944 u91 91)⟩,⟨Z613,(R u34 (R u1 Z1666 1) 34),Z2733,Z4060⟩,⟨(R u48 Z795 48),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),(R u48 Z795 48)⟩⟩,⟨⟨(R u65 Z128 65),(R u23 Z1133 23),(R (R Z2217 u111 111) u123 123),Z3774⟩,⟨Z403,Z1402,Z2488,Z3967⟩,⟨Z653,Z1780,(R u126 Z2788 126),Z4083⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),(R (R Z3094 u59 59) u188 188),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1200,Z2252,Z3895⟩,⟨Z486,(R (R Z1471 u31 31) u157 157),Z2623,Z3994⟩,⟨Z702,(R u98 Z1827 98),Z2865,Z4118⟩,⟨Z970,Z2043,(R u63 Z3140 63),Z970⟩⟩,⟨⟨Z300,Z1280,(R (R Z2300 u46 46) u173 173),Z3919⟩,⟨Z542,Z1532,Z2683,(R Z4036 u91 91)⟩,⟨(R Z772 u111 111),Z1886,Z2919,Z4154⟩,⟨Z1021,Z2097,(R u63 Z3271 63),Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1094 18),(R u110 (R u98 Z2160 98) 110),Z3553⟩,⟨(R Z352 u87 87),Z1337,(R u63 Z2396 63),Z3950⟩,⟨Z617,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),(R Z4065 u96 96)⟩,⟨Z805,(R u110 (R u98 Z1948 98) 110),Z2994,Z805⟩⟩,⟨⟨Z172,(R (R (R u23 Z1151 23) u31 31) u151 151),(R (R Z2221 u111 111) u123 123),Z3800⟩,⟨(R u1 Z420 1),Z1412,(R (R Z2537 u97 97) u114 114),Z3973⟩,⟨Z658,Z1790,(R Z2802 u114 114),Z4097⟩,⟨(R u82 Z903 82),(R (R Z2010 u111 111) u119 119),Z3113,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1229 u87 87) u96 96),Z2259,(R Z3901 u91 91)⟩,⟨Z498,(R u95 Z1476 95),(R (R Z2645 u119 119) u123 123),Z3998⟩,⟨(R u110 Z713 110),(R u98 Z1837 98),(R Z2881 u184 184),Z4122⟩,⟨(R u18 Z983 18),Z2056,(R u126 (R u110 Z3222 110) 126),(R u18 Z983 18)⟩⟩,⟨⟨Z309,Z1288,(R u110 Z2311 110),(R Z3925 u96 96)⟩,⟨Z551,(R u126 Z1536 126),Z2693,(R Z4042 u91 91)⟩,⟨(R u48 Z781 48),Z1898,Z2931,Z4159⟩,⟨(R u23 Z1038 23),Z2106,Z3317,(R u23 Z1038 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1109 82),(R (R Z2191 u59 59) u171 171),Z3632⟩,⟨Z385,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u63 Z2402 63),Z3957⟩,⟨Z631,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2752 u119 119) u125 125),(R Z4071 u96 96)⟩,⟨(R (R Z827 u96 96) u112 112),(R Z1979 u167 167),(R u126 Z3003 126),(R (R Z827 u96 96) u112 112)⟩⟩,⟨⟨Z184,Z1182,(R u48 Z2228 48),Z3823⟩,⟨(R u65 Z441 65),(R (R Z1441 u91 91) u96 96),(R u34 (R u18 Z2557 18) 34),Z3978⟩,⟨Z664,(R Z1795 u97 97),(R u63 (R u23 Z2815 23) 63),Z4106⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u48 Z2019 48),(R Z3121 u123 123),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R Z2271 u112 112),Z3907⟩,⟨Z519,(R u95 Z1487 95),Z2670,Z4009⟩,⟨Z718,(R u98 Z1841 98),Z2898,Z4129⟩,⟨(R u82 Z999 82),Z2064,(R u63 Z3234 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u23 Z320 23),(R u18 Z1299 18),(R u110 Z2362 110),Z3930⟩,⟨(R Z564 u91 91),(R u127 (R u95 Z1595 95) 127),(R Z2699 u114 114),(R Z4047 u91 91)⟩,⟨(R u48 Z786 48),(R Z1903 u97 97),(R (R Z2935 u59 59) u185 185),Z4165⟩,⟨Z1058,(R Z2114 u97 97),Z3327,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1119 82),Z2198,Z3697⟩,⟨Z399,Z1398,(R (R u48 (R Z2458 u46 46) 48) u176 176),Z3962⟩,⟨Z648,Z1765,(R u126 Z2781 126),(R Z4076 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1985,Z3071,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u23 Z1190 23),Z2233,Z3854⟩,⟨(R u65 Z449 65),Z1447,(R (R Z2615 u59 59) u179 179),Z3986⟩,⟨(R (R Z694 u46 46) u142 142),(R u34 Z1810 34),(R u63 Z2823 63),Z4111⟩,⟨Z953,(R u48 Z2026 48),(R u63 Z3136 63),Z953⟩⟩,⟨⟨Z282,Z1254,Z2276,Z3914⟩,⟨Z529,Z1503,Z2679,Z4013⟩,⟨(R u95 Z758 95),Z1877,(R (R Z2909 u119 119) u128 128),Z4145⟩,⟨(R u82 Z1009 82),Z2091,(R u63 Z3244 63),(R u82 Z1009 82)⟩⟩,⟨⟨Z333,(R u82 Z1319 82),(R u126 (R u110 Z2374 110) 126),Z3937⟩,⟨Z594,(R (R Z1629 u31 31) u160 160),(R Z2721 u181 181),Z4053⟩,⟨Z791,(R u34 Z1918 34),Z2958,Z791⟩,⟨(R Z1071 u87 87),(R u34 Z2131 34),Z3491,(R Z1071 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1083 18),(R u98 Z2152 98),Z3517⟩,⟨(R Z349 u87 87),(R u82 Z1329 82),(R u63 (R u48 Z2390 48) 63),Z3945⟩,⟨Z614,(R u34 (R u1 Z1668 1) 34),Z2736,Z4061⟩,⟨(R u48 Z796 48),(R u110 (R u98 Z1942 98) 110),Z2965,(R u48 Z796 48)⟩⟩,⟨⟨(R u65 Z129 65),(R u23 Z1135 23),(R Z2218 u111 111),Z3794⟩,⟨Z404,Z1403,Z2499,Z3969⟩,⟨Z654,Z1781,(R u126 Z2793 126),Z4091⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2006 u111 111),(R (R Z3096 u59 59) u188 188),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1202,Z2253,Z3896⟩,⟨Z488,(R (R Z1473 u31 31) u157 157),(R (R Z2641 u119 119) u123 123),Z3995⟩,⟨(R u110 Z704 110),(R u98 Z1828 98),Z2869,Z4119⟩,⟨(R u18 Z971 18),Z2044,(R Z3149 u62 62),(R u18 Z971 18)⟩⟩,⟨⟨(R u23 Z303 23),(R Z1282 u91 91),(R Z2302 u173 173),Z3921⟩,⟨Z543,(R u126 Z1533 126),Z2690,(R Z4038 u91 91)⟩,⟨Z777,Z1892,Z2921,Z4155⟩,⟨Z1023,Z2100,(R u63 (R u48 Z3272 48) 63),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1103 82),(R u110 (R u98 Z2161 98) 110),Z3559⟩,⟨Z380,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u63 Z2398 63),Z3951⟩,⟨Z618,(R u98 Z1735 98),(R Z2749 u119 119),(R Z4067 u96 96)⟩,⟨Z808,(R u110 (R u98 Z1949 98) 110),Z2995,Z808⟩⟩,⟨⟨Z174,(R (R (R u23 Z1153 23) u31 31) u151 151),(R (R Z2222 u111 111) u123 123),Z3810⟩,⟨(R u65 Z434 65),Z1413,(R (R Z2538 u97 97) u114 114),Z3975⟩,⟨Z659,Z1791,(R u63 Z2808 63),Z4099⟩,⟨(R u82 Z906 82),Z2011,(R (R Z3118 u123 123) u128 128),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1230 u87 87) u96 96),Z2265,Z3902⟩,⟨(R Z510 u66 66),Z1478,(R (R Z2646 u119 119) u123 123),Z4006⟩,⟨(R u110 Z715 110),(R u98 Z1838 98),(R Z2883 u184 184),Z4125⟩,⟨(R u18 Z985 18),(R Z2058 u112 112),(R u126 (R u110 Z3223 110) 126),(R u18 Z985 18)⟩⟩,⟨⟨(R u23 Z310 23),(R u18 Z1290 18),Z2320,Z3926⟩,⟨Z556,(R u126 Z1545 126),(R Z2695 u114 114),(R Z4044 u91 91)⟩,⟨Z783,(R Z1899 u97 97),Z2932,Z4160⟩,⟨Z1043,Z2109,Z3318,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1113 82),(R (R Z2193 u59 59) u171 171),Z3639⟩,⟨Z387,Z1394,(R u48 Z2444 48),Z3958⟩,⟨Z634,Z1746,Z2753,(R Z4073 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1982 u167 167),(R u126 Z3004 126),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z185,(R u23 Z1184 23),(R u48 Z2229 48),Z3842⟩,⟨(R u65 Z443 65),(R (R Z1442 u91 91) u96 96),(R u34 (R u18 Z2560 18) 34),Z3979⟩,⟨Z665,(R Z1796 u97 97),(R u63 Z2817 63),Z4108⟩,⟨Z917,(R u48 Z2020 48),(R (R Z3122 u123 123) u128 128),Z917⟩⟩,⟨⟨Z244,Z1239,(R Z2272 u112 112),Z3908⟩,⟨Z522,(R Z1498 u125 125),Z2671,Z4010⟩,⟨Z724,Z1850,Z2904,Z4130⟩,⟨(R u82 Z1000 82),Z2076,(R u63 Z3235 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z328,(R u18 Z1302 18),(R u126 (R u110 Z2363 110) 126),Z3934⟩,⟨Z565,(R (R u95 (R (R Z1600 u87 87) u91 91) 95) u96 96),Z2700,(R Z4048 u91 91)⟩,⟨(R u48 Z787 48),Z1905,(R (R Z2938 u59 59) u185 185),(R u48 Z787 48)⟩,⟨Z1059,(R Z2115 u97 97),Z3328,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1120 82),Z2200,Z3756⟩,⟨Z400,Z1399,(R (R u48 (R Z2459 u46 46) 48) u176 176),(R Z3964 u91 91)⟩,⟨Z650,Z1777,Z2782,(R Z4077 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1988,Z3091,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u23 Z1191 23),(R u48 Z2236 48),Z3865⟩,⟨(R u65 Z450 65),Z1454,(R (R Z2616 u59 59) u179 179),(R Z3987 u96 96)⟩,⟨(R (R Z695 u46 46) u142 142),(R u34 Z1811 34),(R u63 (R u23 Z2824 23) 63),Z4112⟩,⟨(R (R Z964 u87 87) u91 91),(R u48 Z2031 48),(R u63 Z3137 63),(R (R Z964 u87 87) u91 91)⟩⟩,⟨⟨Z287,Z1260,Z2293,Z3915⟩,⟨Z530,Z1512,Z2680,Z4014⟩,⟨(R u95 Z762 95),Z1880,(R (R Z2910 u119 119) u128 128),Z4147⟩,⟨(R u82 Z1010 82),Z2093,(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191),(R u82 Z1010 82)⟩⟩,⟨⟨Z335,(R u82 Z1322 82),(R u126 (R u110 Z2375 110) 126),Z3938⟩,⟨Z597,(R (R Z1630 u31 31) u160 160),(R Z2722 u181 181),Z4054⟩,⟨(R u48 Z792 48),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),(R u48 Z792 48)⟩,⟨(R Z1072 u87 87),(R u34 Z2132 34),Z3493,(R Z1072 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
