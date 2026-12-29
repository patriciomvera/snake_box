import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2563735 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10939990040) (lf 90119) (lf 90119)) (lf 100617059360903) (lf 7047094345) (lf 111830139842387969061830706)) (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 166029477404714) (lf 1080987069898653840) (lf 1007735)) (node (lf 819738705199775878) (lf 12685058227) (lf 139103322218701) (lf 3359031)) (node (lf 2214830105) (lf 103366643826842) (lf 59930564976683) (lf 3457387))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 12416589993) (lf 129206375243915) (lf 16980549875)) (node (node (lf 114909770817679) (lf 16241279043) (lf 114909770817679) (lf 114909770817679)) (lf 3288702993) (lf 7852499029) (lf 3383707)) (node (lf 828750302635278484) (lf 65424633258007) (lf 1585320401323032608) (lf 3522881)) (node (lf 6509830169) (lf 8389107741) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 22541666164743) (lf 737315) (lf 22541666164743) (lf 22541666164743)) (lf 129204361732267) (lf 14832771277) (lf 16376463544)) (node (node (lf 5570453523) (lf 15705350250) (lf 5570453523) (lf 5570453523)) (lf 1080961228892078224) (lf 122059885166742) (lf 3277083)) (node (lf 102814874558611) (lf 1515577) (lf 1876195) (lf 3539279)) (node (lf 1466531) (lf 4094042145) (lf 9298240007368016167084) (lf 3342715))) (node (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 7584096337) (lf 68727731888189)) (node (lf 954862087250813074) (lf 133602945163411) (lf 53332555817045) (lf 3211559)) (node (lf 103914654638221) (lf 33539064487963) (lf 127558517047462) (lf 3408225)) (node (lf 1876137) (lf 1679561) (lf 132506789224625) (lf 9663963152)))) (node (node (node (node (lf 286739) (lf 10201096216) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 14027399367) (lf 134706483585203)) (node (node (lf 96216999387275) (lf 12482986042) (lf 96216999387275) (lf 96216999387275)) (lf 96218744414351) (lf 63228026183699) (lf 3162371)) (node (lf 48932092846103) (lf 12416622741) (lf 139103053652125) (lf 3359035)) (node (lf 2214797329) (lf 1548349) (lf 13355992207901063725098) (lf 3244397))) (node (node (node (lf 9666409167489918369799) (lf 123155772080156) (lf 9666409167489918369799) (lf 9666409167489918369799)) (lf 15637881001) (lf 1679437) (lf 139104664576181)) (node (node (lf 114910844559497) (lf 1876058) (lf 114910844559497) (lf 114910844559497)) (lf 91882494582086001678942224) (lf 16443482325) (lf 3260681)) (node (lf 1269787) (lf 11437512781245968695318) (lf 123709958095008) (lf 3227973)) (node (lf 123705863938193) (lf 103916399599773) (lf 110016824868412175078228012) (lf 3277173))) (node (node (node (lf 92919001391241) (lf 827427) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 14832738445) (lf 8389615723)) (node (node (lf 10403111059) (lf 16242221170) (lf 10403111059) (lf 10403111059)) (lf 32439284424723) (lf 51133398278219) (lf 3408159)) (node (lf 102265051635850) (lf 3825639449) (lf 16040927459) (lf 3342675)) (node (lf 434211) (lf 175925618933792) (lf 16175194347) (lf 3473789))) (node (node (node (lf 11476885643) (lf 15369355310) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 62128917192777) (lf 14020088513050675216444)) (node (lf 1677910023) (lf 8929061900174174208146) (lf 68725718605909) (lf 3195179)) (node (lf 8117288054694580748428) (lf 67623924949019) (lf 1621353596925313064) (lf 3539297)) (node (lf 1026919682631073954) (lf 1876173) (lf 1085498367650955440) (lf 102264245534736)))) (node (node (node (node (lf 1335431) (lf 15369175064) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 15638012041) (lf 134156727763122)) (node (node (lf 95667176464518) (lf 128655343566906) (lf 95667176464518) (lf 95667176464518)) (lf 1071953480082833550) (lf 16309182611) (lf 3260675)) (node (lf 84122774184073) (lf 16443154581) (lf 1135030266232406172) (lf 3522875)) (node (lf 6509830161) (lf 8389107771) (lf 1071986469458690250) (lf 3375473))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 58827026571307) (lf 7315529805) (lf 139104664330421)) (node (node (lf 7674638247921714299016) (lf 16912449626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 14967005383) (lf 3490065)) (node (lf 6107144219) (lf 101717107957911) (lf 13060772240729089523746) (lf 3162439)) (node (lf 123156108116112) (lf 139100905906333) (lf 139104127639757) (lf 3211639))) (node (node (node (lf 900812294652502150) (lf 16107044899) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633859947400709554314) (lf 22415016010) (lf 8255332443)) (node (node (lf 14161240211) (lf 133056611369066) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 50033349713947) (lf 3522847)) (node (lf 85837127663781805736280084) (lf 12416639157) (lf 16040927399) (lf 3359067)) (node (lf 434221) (lf 811075) (lf 16040943791) (lf 3383707))) (node (node (node (lf 1155085) (lf 138550143057966) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 132505178579089) (lf 139104664527037)) (node (lf 10256632912558071889926) (lf 3557187605) (lf 68725987057749) (lf 3408175)) (node (lf 8117414157133615890572) (lf 11585104750433446215706) (lf 1908937) (lf 3309923)) (node (lf 10846928735012546469922) (lf 1468213065706651654) (lf 65428794531923) (lf 9664503824)))) (node (node (node (node (lf 89070240874630) (lf 138548666662936) (lf 89070240874630) (lf 89070240874630)) (lf 7046897705) (lf 7181393995) (lf 68727329415253)) (node (node (lf 10035389090458612408332) (lf 737347) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 3288719401) (lf 7852433491) (lf 3449251)) (node (lf 101715094462601) (lf 31339772698647) (lf 53332555800657) (lf 3375425)) (node (lf 2214830097) (lf 4094074909) (lf 1071985919098699946) (lf 3482023))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 90067113590792198824411146) (lf 14027432139) (lf 16443580601)) (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (lf 797232803100295312) (lf 14899888326) (lf 3277079)) (node (lf 3959644171) (lf 101167352135830) (lf 827491) (lf 3359055)) (node (lf 417827) (lf 1135011022429847708) (lf 139104396091565) (lf 3342711))) (node (node (node (lf 5033517067) (lf 16912449571) (lf 5033517067) (lf 5033517067)) (lf 4094009387) (lf 6510223437) (lf 8255135803)) (node (node (lf 86321931657363) (lf 138554706460786) (lf 86321931657363) (lf 86321931657363)) (lf 133603213615283) (lf 12765696388745191374874) (lf 3260709)) (node (lf 121506840682651) (lf 12416622745) (lf 15235342503) (lf 3539291)) (node (lf 1417379) (lf 827465) (lf 1657386792527921200) (lf 3506559))) (node (node (node (lf 95118293049483) (lf 123157516910646) (lf 95118293049483) (lf 95118293049483)) (lf 8707709976289488486540) (lf 132506252353681) (lf 139104597409980)) (node (lf 10268893319) (lf 7852204085) (lf 68725987057693) (lf 3309873)) (node (lf 19193397274) (lf 103916399583387) (lf 132506789159081) (lf 3309929)) (node (lf 11745435815) (lf 5973286983) (lf 65428660052019) (lf 133050571571216))))) (node (node (node (node (node (lf 155655) (lf 95667712540696) (lf 155655) (lf 155655)) (lf 12282355879) (lf 7047159881) (lf 111830139851395168316571698)) (node (node (lf 112711552868493) (lf 133053121708086) (lf 112711552868493) (lf 112711552868493)) (lf 166029477404710) (lf 1080987069898621072) (lf 25636585590)) (node (lf 1253401) (lf 12148170901) (lf 123709890863261) (lf 3424567)) (node (lf 2214830097) (lf 103366643761306) (lf 67627146371115) (lf 3506539))) (node (node (node (lf 2617434119) (lf 102265050841116) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 15705145547) (lf 16443662549)) (node (node (lf 114910844559503) (lf 16912449603) (lf 114910844559503) (lf 114910844559503)) (lf 7583703085) (lf 14832804051) (lf 3424519)) (node (lf 828746454143238280) (lf 65424633159703) (lf 1585320401054597152) (lf 3547567)) (node (lf 6509830161) (lf 95509714816837451367415836) (lf 68727060930637) (lf 3506547))) (node (node (node (lf 9740205152083120300038) (lf 1335386) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102815948431499) (lf 15906513101) (lf 1900728)) (node (node (lf 10134659219) (lf 16107044965) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 53332287332377) (lf 3391773)) (node (lf 102814874558603) (lf 3825655861) (lf 1908965) (lf 3162451)) (node (lf 1859747) (lf 175925887434800) (lf 8855504637150434525356) (lf 3375485))) (node (node (node (lf 10403045515) (lf 11677679662) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 6510223377) (lf 68726792364093)) (node (lf 954862087519248530) (lf 133603213598867) (lf 53332555817037) (lf 3309863)) (node (lf 121508719763613) (lf 33539064422427) (lf 130857454583974) (lf 3473761)) (node (lf 1482925) (lf 1745097) (lf 1085498367919587536) (lf 10939924496)))) (node (node (node (node (lf 9518817198302440800262) (lf 10201284632) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 15638012103) (lf 133605898215603)) (node (node (lf 96216999387271) (lf 123157785346106) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 12470512450370236071954) (lf 3187075)) (node (lf 48932092846089) (lf 16443187381) (lf 1135030266232471756) (lf 3391803)) (node (lf 270361) (lf 4094124085) (lf 13355992207350703931434) (lf 3260781))) (node (node (node (lf 9597689991) (lf 10469810204) (lf 9597689991) (lf 9597689991)) (lf 15637749897) (lf 5436448843) (lf 16980549845)) (node (node (lf 114910844690577) (lf 15704342618) (lf 114910844690577) (lf 114910844690577)) (lf 97318524526737) (lf 14832803989) (lf 3326221)) (node (lf 1946378259) (lf 11437512781245968597014) (lf 123709957996704) (lf 3260741)) (node (lf 123705863905425) (lf 139100906021037) (lf 110016824881924623227781164) (lf 3309941))) (node (node (node (lf 110511187435657) (lf 1335397) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 15906480269) (lf 8389615707)) (node (node (lf 12013723795) (lf 16912449637) (lf 12013723795) (lf 12013723795)) (lf 63225878470707) (lf 67626206978123) (lf 3440927)) (node (lf 102264984453258) (lf 3825541145) (lf 15638225095) (lf 3178841)) (node (lf 368681) (lf 581699) (lf 1974511) (lf 3506557))) (node (node (node (lf 13624369291) (lf 128654538260526) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 62128917192721) (lf 14020088513050138345532)) (node (lf 3691192343) (lf 1482805) (lf 51133398294557) (lf 3309867)) (node (lf 8117414157133615939732) (lf 67623924883483) (lf 1974505) (lf 3162467)) (node (lf 1368103) (lf 1876181) (lf 1085497268139327664) (lf 9664225296)))) (node (node (node (node (lf 1204363) (lf 128653061865496) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 1044949476249747592) (lf 1099011914909499570)) (node (node (lf 95667109314694) (lf 131953878499386) (lf 95667109314694) (lf 95667109314694)) (lf 1071952929991475342) (lf 133055135768722) (lf 3293443)) (node (lf 101715094462613) (lf 1499191) (lf 1135028616360984732) (lf 3277117)) (node (lf 794657) (lf 68723570860085) (lf 1071986469458690218) (lf 3408241))) (node (node (node (lf 10134610055) (lf 133051376877596) (lf 10134610055) (lf 10134610055)) (lf 32438747488267) (lf 5436448781) (lf 9298262528114529304756)) (node (node (lf 7674638256168252850316) (lf 15033213024) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 14967005335) (lf 3522833)) (node (lf 50031738724379) (lf 101717107859607) (lf 13060808269526108487714) (lf 3211591)) (node (lf 123156108083344) (lf 851282596235411612) (lf 139104127639725) (lf 3252619))) (node (node (node (lf 1138699) (lf 16107462768) (lf 1138699) (lf 1138699)) (lf 8633913990596238000266) (lf 22415016006) (lf 8255332411)) (node (node (lf 14161436819) (lf 138554169589866) (lf 14161436819) (lf 14161436819)) (lf 100617462112403) (lf 67626072629275) (lf 3178789)) (node (lf 85837127663781805736280076) (lf 101717107875993) (lf 15637995687) (lf 3391835)) (node (lf 827437) (lf 598083) (lf 1958063) (lf 3408255))) (node (node (node (lf 9887797121271134789642) (lf 102266795671606) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12684992653) (lf 132506252353737) (lf 139104664395965)) (node (lf 100615582834835) (lf 7852171315) (lf 53332555767837) (lf 3457327)) (node (lf 157232310468630) (lf 11585104749883086422042) (lf 1908905) (lf 3342691)) (node (lf 10846892702916925472774) (lf 1646791) (lf 64329148555347) (lf 15369109520)))) (node (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 6107521035) (lf 68727329415221)) (node (node (lf 10035389090458612408328) (lf 15033172035) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 3288719377) (lf 6241853525) (lf 3482023)) (node (lf 101715631349909) (lf 65424767508519) (lf 53332287299617) (lf 3408193)) (node (lf 6509830173) (lf 8389107765) (lf 1941613) (lf 3506545))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 14832738507) (lf 1999080)) (node (node (lf 1812127763) (lf 133055940280416) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328744) (lf 14899888278) (lf 3424537)) (node (lf 6107127819) (lf 828762948696850582) (lf 860261) (lf 3408207)) (node (lf 811043) (lf 1135011022027194524) (lf 132507057627309) (lf 3449251))) (node (node (node (lf 9597722763) (lf 16912769148) (lf 9597722763) (lf 9597722763)) (lf 7315234859) (lf 7583965261) (lf 114248065300118170422165562)) (node (lf 117108257235091) (lf 133602810945683) (lf 12765696388745191309338) (lf 3309861)) (node (lf 86322065875085) (lf 12416524441) (lf 16040648871) (lf 3342685)) (node (lf 1482915) (lf 827469) (lf 1657386792527724592) (lf 3539327))) (node (node (node (lf 112710479093899) (lf 12214640694) (lf 112710479093899) (lf 112710479093899)) (lf 1433647) (lf 1080987069898653896) (lf 139104597278908)) (node (lf 12282175639) (lf 4094074901) (lf 105181121517887267174711324) (lf 3326257)) (node (lf 19193397270) (lf 102816351084699) (lf 15638012073) (lf 3342697)) (node (lf 100616656707719) (lf 7047028807) (lf 111830139851395719213367378) (lf 138548129792016))))) (node (node (node (node (node (lf 286727) (lf 100065759117336) (lf 286727) (lf 286727)) (lf 11745419399) (lf 5973286921) (lf 134706483716307)) (node (node (lf 112711552966797) (lf 138550679928886) (lf 112711552966797) (lf 112711552966797)) (lf 166029410254886) (lf 1728595) (lf 1958111)) (node (lf 31337759301641) (lf 16443154611) (lf 139103322218653) (lf 3522871)) (node (lf 270365) (lf 846779546229620890) (lf 13355992207901063921738) (lf 3539307))) (node (node (node (lf 4764917767) (lf 10469531676) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 13691871370) (lf 16443662517)) (node (node (lf 97317584773257) (lf 15033172058) (lf 97317584773257) (lf 97317584773257)) (lf 7583703081) (lf 16443416787) (lf 3457287)) (node (lf 828750302635278472) (lf 11437233557518980268054) (lf 123709890896033) (lf 3178821)) (node (lf 88521223381137) (lf 103916399665309) (lf 68727060930605) (lf 3539315))) (node (node (node (lf 9740205152083657170950) (lf 15033172003) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167038635) (lf 14027432077) (lf 16376463544)) (node (node (lf 10403094675) (lf 16108003440) (lf 10403094675) (lf 10403094675)) (lf 32439284441139) (lf 53332287234073) (lf 3522845)) (node (lf 85772310036618) (lf 3825655849) (lf 1941733) (lf 3277139)) (node (lf 335907) (lf 175925887434784) (lf 9298226494919463764140) (lf 3391869))) (node (node (node (lf 11476787339) (lf 123156980039726) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 7583965201) (lf 14020088513050675347548)) (node (lf 1237015) (lf 6863008549520194945170) (lf 68725987057755) (lf 3326247)) (node (lf 121508719730837) (lf 67624059232299) (lf 130857051930790) (lf 3490145)) (node (lf 1876141) (lf 1876169) (lf 1085498367919587504) (lf 95667175669776)))) (node (node (node (node (lf 1138823) (lf 123155503644696) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 15638077641) (lf 134156727894226)) (node (node (lf 79174434898054) (lf 12483076154) (lf 79174434898054) (lf 79174434898054)) (lf 1071953480082866342) (lf 16309199059) (lf 3195139)) (node (lf 84626873552489231146975240) (lf 12685058197) (lf 1008927826794610844) (lf 3473723)) (node (lf 6509830169) (lf 4094124077) (lf 130307900334251) (lf 3309933))) (node (node (node (lf 10134560903) (lf 15369207836) (lf 10134560903) (lf 10134560903)) (lf 1400875) (lf 6241755211) (lf 16980549813)) (node (node (lf 6493974569610265067656) (lf 16107044954) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849709) (lf 16443416725) (lf 3375377)) (node (lf 1946378251) (lf 11437512780695877238806) (lf 123709823778976) (lf 3293509)) (node (lf 88521156264080) (lf 139100906021021) (lf 139104396091627) (lf 3342709))) (node (node (node (lf 110512261177481) (lf 15704342563) (lf 110512261177481) (lf 110512261177481)) (lf 129205167022219) (lf 8707854109071898132620) (lf 8389615675)) (node (node (lf 14161207443) (lf 16913309820) (lf 14161207443) (lf 14161207443)) (lf 92484965266054652776169490) (lf 51133398212635) (lf 3473695)) (node (lf 1286173) (lf 11511025036863824265240) (lf 15638225063) (lf 3211609)) (node (lf 434217) (lf 614467) (lf 16175194287) (lf 3539325))) (node (node (node (lf 13624500363) (lf 131953073193006) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 132506252353741) (lf 14020088509751603462204)) (node (lf 3691175955) (lf 3825639475) (lf 51133398229021) (lf 3326251)) (node (lf 8117414157133615939724) (lf 11585104750433446281258) (lf 16175145161) (lf 3195235)) (node (lf 30239724216359) (lf 125358554317000) (lf 1990771) (lf 9664413712)))) (node (node (node (node (lf 1335435) (lf 131951596797976) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 1663051) (lf 133605831098546)) (node (node (lf 1187857) (lf 133053390143546) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 1744981) (lf 3326211)) (node (lf 88520954929289) (lf 31339772796951) (lf 1843423) (lf 3326269)) (node (lf 2214830105) (lf 68723570860077) (lf 1071986469458493610) (lf 3441009))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 7315628109) (lf 7986896951)) (node (node (lf 7674638256168252850312) (lf 15369764960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 14161600663) (lf 3326229)) (node (lf 3959644179) (lf 100617327796375) (lf 16309379299) (lf 3342663)) (node (lf 319523) (lf 1135011022429913260) (lf 130307900154029) (lf 3277175))) (node (node (node (lf 2885902347) (lf 16241279011) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 22414966854) (lf 8255266907)) (node (node (lf 7748434236364146507923) (lf 133057014022256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945179827) (lf 12765696388745191374922) (lf 3195173)) (node (lf 88521223397525) (lf 12416639145) (lf 16040878279) (lf 3473755)) (node (lf 827445) (lf 630851) (lf 1974385) (lf 3441023))) (node (node (node (lf 86321394720907) (lf 12214362166) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 123709085524113) (lf 139104127525053)) (node (lf 10268893331) (lf 4094107701) (lf 68725987057741) (lf 3506479)) (node (lf 157232310468630) (lf 103916399648939) (lf 16175145161) (lf 3178857)) (node (lf 10846928731713944436742) (lf 1630343) (lf 64329148424243) (lf 128652524994576)))) (node (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (lf 12416524455) (lf 7181262859) (lf 13724904574675183108148)) (node (node (lf 88520417992841) (lf 15704342595) (lf 88520417992841) (lf 88520417992841)) (lf 7583703087) (lf 7852466261) (lf 3514795)) (node (lf 101715631349897) (lf 65424767508503) (lf 1585320401323098192) (lf 3473729)) (node (lf 2214797329) (lf 4094009373) (lf 68727060930667) (lf 3539313))) (node (node (node (lf 13356032135) (lf 12482723875) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 15906480331) (lf 16376463544)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328720) (lf 14094483606) (lf 3522841)) (node (lf 6107389979) (lf 101167352037526) (lf 893029) (lf 3457359)) (node (lf 1368227) (lf 4094107697) (lf 139104127393965) (lf 3187075))) (node (node (node (lf 10403029131) (lf 100067235512366) (lf 10403029131) (lf 10403029131)) (lf 4094042157) (lf 6510223433) (lf 2072701)) (node (lf 99516339658901) (lf 102816619585683) (lf 12765696388194831515674) (lf 3326245)) (node (lf 121508719730843) (lf 833265998702641304) (lf 130857454813382) (lf 3318163)) (node (lf 1417385) (lf 827477) (lf 1657386792259289136) (lf 83572547584016))) (node (node (node (lf 112711552835723) (lf 15369420854) (lf 112711552835723) (lf 112711552835723)) (lf 26941189349415) (lf 1008921229187940496) (lf 139104060407996)) (node (lf 12282159251) (lf 7852236853) (lf 139103322218709) (lf 3162419)) (node (lf 19193348118) (lf 846779546229620890) (lf 1925227) (lf 3359083)) (node (lf 12282306727) (lf 4899528713) (lf 111830139851395719213367346) (lf 85772107743256))))) (node (node (node (node (node (lf 548871) (lf 102264782405656) (lf 548871) (lf 548871)) (lf 12282290311) (lf 7047028745) (lf 134706483716275)) (node (node (lf 918828891648401546) (lf 12482797626) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524477583) (lf 63228026200147) (lf 1949918)) (node (lf 48929945346057) (lf 12685090997) (lf 139103053717661) (lf 3211577)) (node (lf 6509830173) (lf 102816283967642) (lf 13355992207901063921706) (lf 3178861))) (node (node (node (lf 4765048839) (lf 10469720092) (lf 4765048839) (lf 4765048839)) (lf 12416524425) (lf 15705137290) (lf 139104664576213)) (node (node (lf 114909770817673) (lf 827482) (lf 114909770817673) (lf 114909770817673)) (lf 7583703057) (lf 14295916693) (lf 3178761)) (node (lf 828750302635262088) (lf 11437512781245968695334) (lf 123709958095056) (lf 3195205)) (node (lf 123705863938201) (lf 139100906021045) (lf 110016382146554406048989228) (lf 3195253))) (node (node (node (lf 84122371432583) (lf 15033720928) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 15906611405) (lf 8389615731)) (node (node (lf 12013707411) (lf 16241279077) (lf 12013707411) (lf 12013707411)) (lf 63225610018867) (lf 1549287205720621080) (lf 3359007)) (node (lf 102265051635858) (lf 3825655833) (lf 2007269) (lf 3293523)) (node (lf 368675) (lf 175925887369248) (lf 9298240007367613317292) (lf 3416479))) (node (node (node (lf 13624270987) (lf 11677769774) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 62128917192781) (lf 14020088513050675347516)) (node (lf 1677910035) (lf 8929043885775664726162) (lf 53332555816989) (lf 3162411)) (node (lf 6936696433977169445004) (lf 67624059232283) (lf 1908841) (lf 3514795)) (node (lf 1876149) (lf 1745101) (lf 1085498367919390896) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 10201374744) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 14027399305) (lf 134156727894194)) (node (node (lf 95667176464522) (lf 15369453626) (lf 95667176464522) (lf 95667176464522)) (lf 1071953480082866318) (lf 14295916691) (lf 3227907)) (node (lf 84628054252200188107194376) (lf 16443220149) (lf 1135030266232471708) (lf 3506491)) (node (lf 270353) (lf 4094124061) (lf 131407411962027) (lf 3285391))) (node (node (node (lf 11208302727) (lf 128653330300956) (lf 11208302727) (lf 11208302727)) (lf 32438747504683) (lf 7315497035) (lf 16443416757)) (node (node (lf 7674566190327676371080) (lf 16241279066) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 1098999269653364884) (lf 3457297)) (node (lf 3959660571) (lf 101717107957927) (lf 1859683) (lf 3342661)) (node (lf 123156108116120) (lf 139100905971869) (lf 132507057873069) (lf 3162487))) (node (node (node (lf 900812294115631238) (lf 15704809578) (lf 900812294115631238) (lf 900812294115631238)) (lf 6862972516324592599178) (lf 183623811153990) (lf 8255332459)) (node (node (lf 12013756563) (lf 131957099724906) (lf 12013756563) (lf 12013756563)) (lf 92487031301390908245950482) (lf 67626206978075) (lf 3490079)) (node (lf 51131384569883) (lf 101717107974297) (lf 16040927431) (lf 3277145)) (node (lf 827433) (lf 680003) (lf 1958123) (lf 3359103))) (node (node (node (lf 7453250302387237781643) (lf 133052584837166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686285) (lf 123709085556881) (lf 139104664527069)) (node (lf 3691175943) (lf 4094074931) (lf 68725718605853) (lf 3359023)) (node (lf 8117414155484147122316) (lf 11585104750433446281242) (lf 16175145129) (lf 3260771)) (node (lf 30239724199943) (lf 1630279) (lf 65428794531939) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 3825541129) (lf 6107537483) (lf 2007157)) (node (node (lf 10035389081661512712200) (lf 138550948364346) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 3288719405) (lf 5973385299) (lf 3350935)) (node (lf 101715631349911) (lf 65424767508531) (lf 1843297) (lf 3350935)) (node (lf 53328528777241) (lf 68723570860061) (lf 1062978719843958954) (lf 3457393))) (node (node (node (lf 13355835527) (lf 11678277678) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 7315496973) (lf 205616661282870)) (node (node (lf 7674638256168252833928) (lf 128657893703776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 14966907031) (lf 3211543)) (node (lf 6107127827) (lf 101167352135846) (lf 1089999767986790562) (lf 3342667)) (node (lf 352291) (lf 1135011022429913244) (lf 139104396091597) (lf 3309943))) (node (node (node (lf 5033385995) (lf 16241680498) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 1712209) (lf 8255266875)) (node (node (lf 10182981059645553156114) (lf 138554572243056) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816485367955) (lf 12765561280206010400794) (lf 3227941)) (node (lf 103914654638235) (lf 12416639129) (lf 16040878247) (lf 3490139)) (node (lf 10773348927599370633250) (lf 696387) (lf 1657386792527921232) (lf 3473791))) (node (node (node (lf 95117487743115) (lf 12214550582) (lf 95117487743115) (lf 95117487743115)) (lf 15906218125) (lf 132505178546321) (lf 139104597410012)) (node (lf 100615582834823) (lf 3825639445) (lf 53332555702301) (lf 3522863)) (node (lf 157232310468630) (lf 103916399648923) (lf 16175145129) (lf 3211625)) (node (lf 100617059377319) (lf 5436416071) (lf 65428660183123) (lf 131951059927056)))) (node (node (node (node (lf 2617319431) (lf 95667980976156) (lf 2617319431) (lf 2617319431)) (lf 15637749927) (lf 99740291233316286277107722) (lf 13724936101521842143284)) (node (node (lf 97316511015049) (lf 16107044931) (lf 97316511015049) (lf 97316511015049)) (lf 62125695688721) (lf 5973385237) (lf 3547567)) (node (lf 720660063086346376) (lf 30239992635415) (lf 1585320401323098144) (lf 3506497)) (node (lf 53328528744465) (lf 8389107757) (lf 68726792478797) (lf 3391859))) (node (node (node (lf 13745036271623) (lf 12483584058) (lf 13745036271623) (lf 13745036271623)) (lf 96218878664843) (lf 13758980237) (lf 1999032)) (node (node (lf 5570256915) (lf 15704342629) (lf 5570256915) (lf 5570256915)) (lf 1080961229026295952) (lf 14899789974) (lf 3244315)) (node (lf 85232590957988797898440714) (lf 100617260679318) (lf 958565) (lf 3490127)) (node (lf 1400995) (lf 4094107681) (lf 9298240007368016167116) (lf 3219847))) (node (node (node (lf 11476770955) (lf 102266258800686) (lf 11476770955) (lf 11476770955)) (lf 3288702989) (lf 7583965257) (lf 68727732019261)) (node (lf 117108525703317) (lf 133603213631667) (lf 1810525) (lf 3162407)) (node (lf 103914654638229) (lf 1531963) (lf 130857454813350) (lf 3375457)) (node (lf 1482921) (lf 11953940565911115726914) (lf 132507057856721) (lf 85771570872336))) (node (node (node (lf 95118293082253) (lf 128655075131446) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417126) (lf 1080978823225868432) (lf 1139544861982818492)) (node (lf 12282159239) (lf 12416622771) (lf 123709890928797) (lf 3277107)) (node (lf 1318945) (lf 103366643826858) (lf 67627280851019) (lf 3391851)) (node (lf 11342766215) (lf 5973352521) (lf 111830139851395719213236274) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9246dc53d0b51 0x113a46ec2a7053a 0x1f4436348df88c2 0x5dc471c71911c3) (w 0x239e3e8871891cb 0x1c82474c8e3078d 0x23ae1e487218d3e 0x1b3c1e4869d0e3d)) (q (w 0x23be094838091db 0x1bba478c13d1115 0x64c29148f38fa2 0x23de470875e91eb) (w 0x1f3c34148f982f6 0x1f443af48fb8d42 0x1d7c3e887ce91fb 0x148c480c68311ff))) (q (q (w 0x1c263e887089207 0x1e42482c8e70ddd 0x24263e789078fa2 0x1b42485c44d07d9) (w 0x243e0bc890d8d3e 0x16a439487b30f11 0x1d9c35845a987be 0x1ca612482928d63)) (q (w 0x4a4488c22d0705 0x1b1c37781790502 0x80419e49138d42 0x23cc3c840f781ee) (w 0x245e14e83c8922b 0x246645684e71061 0x1f6a3ecc7d90d05 0x1b4636886830d3e)))) (q (q (q (w 0x246e37987990d99 0xce248ec38f1061 0x195c444491f81ca 0x4f40bc49218caa) (w 0xa02492c1931247 0x63c3f74927846a 0xb8c00c49298326 0x1ef437e492b8382)) (q (w 0xb3e0eb82cf0da6 0x179237ec3910785 0x19c2ca492d855a 0x90415685af051e) (w 0x24c648d8178925f 0xf140bc838911dd 0x1a8434d87190d9a 0x5ea477c6ef0de6))) (q (q (w 0x24d60c6893381d6 0x19e249bc2ff05c9 0x1c6249cc26704d6 0xf141b6893b8e12) (w 0x178a49ec1930722 0x80c2af493f8b5a 0x250e31086109283 0x25161e388e302f5)) (q (w 0x251e3e287c70ec1 0x1d924a4c6a10f85 0x253638f894b8ece 0x1e6439e494f8a42) (w 0x2546239852a8e7b 0x1bd439fc7670e7d 0x1a6634c870292a7 0x1482363c9490d8d))))) (q (q (q (q (w 0x5d60ba870391ee 0x25263e287c70e35 0x1d7c4aac7d10ea1 0x2224325889692af) (w 0x256e34e870e92b3 0x1d5a4aec7c70e15 0xeb445e495b92b6 0x210c00c495f9116)) (q (w 0x22240a081431087 0x258e4aa87c292c3 0x624b2c85b0031 0x20fc00c4847908e) (w 0xf7c34b872e907f 0x1f5434149678dba 0x140427e83ec8fab 0x25ae101828c92d3))) (q (q (w 0xa0c379c69b0de5 0x1bbc141496d8e3a 0x4c0a346ef8d42 0x1f4438041478292) (w 0xdba0a4c32b0e32 0x151c33b432b8586 0x1a6436547018a8a 0x177434f879c92df)) (q (w 0x20ee41d801892e3 0xcfa4b9c69f0ded 0x1f1c3e249758406 0x1b3e34e86ce92ef) (w 0x1b524bcc21f03d1 0x1c1e0eb87070f7e 0x1a7634e87650a41 0xf7a4bdc6470cd1)))) (q (q (q (w 0x151c33c497d8e4a 0x216c0f4497f8a8a 0x1a5c36e485b919a 0xbdc397869783ae) (w 0x18c14942f787be 0x33c19780190dbb 0x260611e838306fe 0x25e24c1c6210c7d)) (q (w 0x18fc32185470c4a 0x151c3074979837a 0xdfa4c3c541130b 0x1d7a4c4c38100d2) (w 0x25341e3498b91e6 0x6f40e0833e931b 0x2646124828c931f 0x183a4c9c2490b29))) (q (q (w 0x14d42c949958c42 0x26664b683c6932f 0x1d7c4cdc7d10e71 0x267e3e38752933b) (w 0x18ea4d0c56b11ad 0x1cf436649a38c42 0x179a4d3c453134b 0x15bc2b149a98b6e)) (q (w 0x15ac43649ab83f2 0x12ac0b280e2935b 0x1964455430d861a 0x158a490c9211122) (w 0xa4a4d7c2030ba6 0xe3c41a49b18406 0x239c3e749b38722 0xe84473c683078e)))))) (q (q (q (q (q (w 0xe3c44a49b58c8e 0xe8443849b79066 0x23b40bd49b9903e 0xd36383834c9377) (w 0x1a1412386dd0705 0x1c1e41b80188dbb 0x38a4c7c98f0031 0x4c445243038606)) (q (w 0x151c30649bd9052 0x91c14749bf8a82 0xa0c48d817a9383 0x271624784ba9387) (w 0x18f24e3c6d102f5 0xce24e4c5430a8e 0x1e5a4e5c0f305ba 0x165429b49cd8d36))) (q (q (w 0x13bc45249cf80d6 0x16524e8c829117a 0x1df24e9c26704ea 0xa6c1e4477d8fa2) (w 0x275e4b683c893ab 0x1e824ecc9150bb1 0x19405647a18f76 0x166c2f2405f80be)) (q (w 0x277611082b893b7 0x1f0a4efc9490789 0x179c46a49e18efa 0x27962a285c493c7) (w 0x279e17f83070701 0x27a61e2893b06dd 0x1b4c4f5c7bd0d11 0x1e7a4f6c1d70016)))) (q (q (q (w 0x24141e3479f8f8e 0x1a2400549ef8502 0x25dc3c946898d16 0x1e4e13282528d17) (w 0x1c2c4f8c7c70de1 0x27ce49d83708e17 0x1c42488c3891221 0x1c243e1469f8d3e)) (q (w 0x1a403585988e23 0x27de2d6859293eb 0x1c7239cc9070e71 0x19da34dc7970d36) (w 0x276414047978b5a 0x27663cc8780920f 0x9b4147470d8e1a 0xb2c1b749f984ce))) (q (q (w 0x27f611a858893f7 0x1c362c4870d06e1 0x19f24ffc7c70efd 0x1a7c1b64a018b36) (w 0x28162b685e29407 0x1dfa48ac9150501 0x166c2f1477f93e2 0x1c943de874293e3)) (q (w 0x21b414d87f68e87 0x282613d829d140f 0x19aa503c8dd140d 0x16742ed4a0b8b3a) (w 0x283e30b863a941b 0xeca508c1e30581 0x128c1f64a1384da 0x190c1858632942b))))) (q (q (q (q (w 0x77415e4a178c76 0x159c50742bd857e 0x283e2b38642857f 0xbfc1ae4a198682) (w 0x287611286429437 0x1bda50fc9d90b11 0x200400c46f792e2 0x1a843e1866a9003)) (q (w 0x2c4f587248d43 0xb244f6497187be 0x128c29449eb858a 0x11cc1f64a218976) (w 0x18ec2a38a169447 0x289e16f833e944b 0x28a629584410a51 0x75a515c2df070d))) (q (q (w 0xe2433e496792ce 0x78402683ec945b 0x26364c6851e809b 0x143e28783e70a21) (w 0x1832288c7670f35 0x15ec31d479b8952 0x18ec114863e945f 0x110422480b09463)) (q (w 0x265e2e789969467 0xce251ac2df0c29 0x1f1c36442d385a6 0x2406480851e946f) (w 0x135451cc99f0fa5 0x106c4b84a3b8d06 0x10242b14971882e 0x25bc0bd4a3d881a)))) (q (q (q (w 0xe841e2496f8652 0x14a40d4847e947f 0x29061f383e30a4e 0x1d422e2c4470b89) (w 0x1d4626a86a18d42 0x1612521c4b5095d 0x17a2522c6490b3a 0x29263428a478ad6)) (q (w 0x2212525c13d02ed 0x28dc3a94a4d8722 0x4f426d8a4b0ea7 0x288e2368a22946f) (w 0x195420c813109b5 0x178c13885c4949f 0x1e643aa45c58bd2 0x10642c584d50f02))) (q (q (w 0x6411f81e88f03 0xdfa528c20503f2 0x148a529c305061e 0x295e0bc8a5591ee) (w 0x4bc0bb4a5988c6 0x2cc015805094b7 0x139426d402b816e 0x1d9c3d14a5d8c96)) (q (w 0xf223d1c7570bf6 0x14443b24a5f91ba 0x1d9616f860e8a23 0x5da530c64b10c5) (w 0x11842eb4a6394aa 0x299e03a806e94cb 0x1832534c7d30d05 0xeb440f4a6b8c46))))))) (q (q (q (q (q (q (w 0x29be272890094db 0x1a0c3e287c70fa5 0xf7a3e9c6650f8b 0x1f0c333472f8e5e) (w 0x29ce29a8a6a94e3 0x19aa537c64b14dd 0x115c2904a759292 0x29e62ef863a94ef)) (q (w 0x23f63e788fd0a39 0x93a53dc24d1255 0x1f6a53ec2e50026 0x1a0c1b98a7f8d3e) (w 0x1c1639187049503 0x2a0e34183290fb6 0xee25c803b0975 0xdba542c2ff0c7d))) (q (q (w 0x23dc0bc4a87872e 0x11842ed48f78a42 0x7f453d8a7c9513 0x15cc2ae855f007a) (w 0x18542cc830503d2 0x16d429a85cf0c1a 0x20dc53983ed087a 0x255c2904a7d90d2)) (q (w 0x111c22185269517 0x24264848682951b 0xf7c3b587bd0e49 0x2a3e110833c8e4b) (w 0x15cc2af821d0c85 0xfb42da81e89523 0x18fc549c4a50c4a 0x2a562e785351522)))) (q (q (q (w 0x2a5e2b981fd0abd 0x7a42da848d07d9 0x2a4a54cc60f05fe 0x29f42e785351522) (w 0x1a1a549c83710d2 0x2a6454a4a9b8b9e 0x173c29a8a931522 0x29f641b886914fa)) (q (w 0x2a4e2eb868b0cc9 0x217a54ac56b0c75 0x188433b4a99827a 0x2a7e09e8372953b) (w 0x1482550c3570679 0x1f443af8aa38326 0x192c3e7c6830f9e 0x4a426d47d189ca))) (q (q (w 0x2a9e30b8668954b 0x136a554c1a90fc9 0x2aa42964aab827a 0xf7a554c45708ca) (w 0x192c341472d8e5a 0x23f647e8682955b 0x2676228899d0a41 0x4f40988a6d10bd)) (q (w 0x132e265845094db 0xf7a557c2650bcd 0x1d9c3ab47438e86 0x1d9e53f86828eaf) (w 0x164c2c8806d0849 0x1d9e3b3836e94ff 0x1482558c4150b21 0x23fe2728aad11fe))))) (q (q (q (q (w 0x1362556c73f08a5 0x93a51cc6831472 0x149a127c37504ce 0x10ec21c8ab38a2a) (w 0x16444348a6b07da 0x2ad653e85350b9e 0xe441b687110cd1 0x15cc0f4824510be)) (q (w 0x185c1168869106e 0x822388c3050586 0xf400c8a9105c2 0x192c388855d0abe) (w 0x183433e887109ca 0x265c30a806d049e 0x10ec55a8865106e 0x21a453983ed10c6))) (q (q (w 0x173c53e85350b22 0x93e2b585e280db 0xf22388c3ef08a5 0x269c0bc4837868e) (w 0xc0e063830294e7 0x822174c1c105d1 0x151c3194209837a 0x14de0e185368c67)) (q (w 0x94a173c1c105cd 0x6fc1284253837e 0xb960e082e484a3 0x171a2e1c5450b85) (w 0x15142df45c78a8a 0x17062a285c08b7f 0x1e4a49bc1c1126d 0xf2c1f84793837e)))) (q (q (q (w 0x107e1e6841e87e3 0x15a211dc1b70475 0x14fc30f45698a76 0x187629f861c8c3f) (w 0x16aa166c1b90599 0x14f42d345ab8a7a 0x122e1e7848a8b4f 0x7d211cc1b70471)) (q (w 0x6d40f941f5836a 0x7c60da81f083e7 0x14c2299c1bb0a65 0x3d44e245318376) (w 0x24be2e6892e956b 0x2902167c1b9059d 0x6fc5284a4189fe 0x28de32c8a3694a3))) (q (q (w 0x25c24e7c1c3139d 0x192c3a84971879a 0x26060ec89808ea3 0x2a349c6930015) (w 0x1a3400546958d2a 0x1a3e347800a8d1b 0xa2005c6910015 0x1a8c01446918d4a)) (q (w 0x1a8e36981d68053 0x75a352c6d503ad 0x1b640eb46d38dae 0x75e36d81d68dab) (w 0xf7a36bc72707bd 0x1ed431b43df8e56 0x1b6e3d886368db3 0x18da393c7b70c6d)))))) (q (q (q (q (q (w 0x1ebc31b472b8f72 0x196e3e0865a8c6f 0x1a0a3d7c7db0d05 0x1f1c36146838fae) (w 0x1aee3dd86ba8d87 0x1aba014c7bb0051 0x1e6434846af8f32 0x1ace39186b28d23)) (q (w 0x1b1235ec7230d79 0x1ef43b546c58e46 0x1cc63de87308e47 0x1b9a36fc7bd0dbd) (w 0x1ef431b46e78f7a 0x1dae3df876c8c6f 0x1e9a374c7bf0dd1 0x1efc346476d8f7e))) (q (q (w 0x1a963df86a48d1b 0x1a3a36bc7bf0dad 0x1ecc369468f8f66 0x1dbe3c7876e8da7) (w 0x1e2a354c78f0d51 0x1e3c005478b8f1e 0x1b563c786d48017 0x1d1a1efc78f07bd)) (q (w 0x1d7434947478eba 0x1cb63ae872c8d27 0x1ad2355c7170d55 0x1c5c37246b58e2e) (w 0x1bb638b86ec8dcb 0x1c5237dc7170df5 0x1c5c34a47158e2e 0x6f60de80188d2b)))) (q (q (q (w 0x620edc1db0031 0x6fc00c41c38386 0x7060e08018837f 0x620ecc1d90031) (w 0x215c00c47179096 0x1e3e42980188ebb 0x623ccc81d0031 0x1f8c00c47a7909e)) (q (w 0x4600881e88033 0x7a200ac01503d1 0xf442994017802e 0x14c61e8853083d3) (w 0x14c20f4c53903d1 0x150429b45318a72 0x14de326893c8a67 0x12ea3d8c069139d))) (q (q (w 0x64452c47b38a2a 0x1ede28a8a9a8f6b 0x24da3dcc133150d 0x440e047bb8662) (w 0x281c1e347bd802a 0x1f061c783c48f7f 0x9423e3c06904a1 0x1f5e1c3838104ce)) (q (w 0x1c623edc01301a2 0x24242ed47e391f6 0x212e34d85da903b 0x1e6a427c75302f1) (w 0x26940bc479b8946 0x1a1a42bc45510a7 0x152c31d493d8b96 0x12a43cd89cf8972))))) (q (q (q (q (w 0x15543434a598946 0x9c44f245558972 0x1a0a543c5e30bd2 0x21ac4368a4513b2) (w 0xfb42aa8a6a956f 0x170a55cc8690aab 0x2af633d8abb84ea 0x21a41f6848d1571)) (q (w 0x2afe1cf86969573 0xf1a560c6231529 0x293a561c3910d36 0x145455c4ac589de) (w 0x2b1e4e685da9573 0x25543e183a10cd5 0x137c32a859d149e 0x21b2564c503103e))) (q (q (w 0x176a565cac9127a 0x266c3c88acd854e 0x1f94436859d08a2 0x149c22b846f08da) (w 0x1612565c4191596 0x293a567c77d0a5e 0x207c4dc84ef0d42 0x2ae2350c65d0caa)) (q (w 0x2b2e3db886b1596 0x207a53aca75078d 0x14545654aa99552 0x212e42583c69597) (w 0x1a1a568c7e30791 0x443834ad38a2a 0x184256ac015002e 0x2b661618ad7890a)))) (q (q (q (w 0x1194429c85308a1 0x2a742218ab295b7 0x2ae456588710a02 0x2ae62b585c48a03) (w 0x17a42cd829514e9 0x207253ac56b0bc6 0x1404431481d8b3a 0x2ae62e58ab88a03)) (q (w 0x2b2e3ec86cf02ed 0x113a56ec9770cd1 0x166c3324adf87de 0x2b8e56e86c895c3) (w 0x1d462ce84190ea1 0x145425c854f0d0d 0xfb425484a30c76 0x1f8c1e24ae590d2))) (q (q (w 0x2ba62cd85e695cf 0x1362575c73d08a9 0x1ee633487b90bea 0x5dc576c8e30789) (w 0x175c39c844e95df 0x1a862ce86a08e73 0x12fa578c5f50cd1 0x166c2eb4af381ca)) (q (w 0x2bde01a81bc95eb 0x1de248fc2c3123d 0x1cb43c64af98e5a 0x175a3c6c2630b4e) (w 0x14542944afb8b3a 0x16cc1838ad495fb 0x28c431f86770cf6 0x1a8257fc8690c56)))))))) (q (q (q (q (q (q (q (w 0x21a41f6886d1482 0x29e455d46a1927a 0x21c431586770cf6 0xfb457285270d42) (w 0x1edc28a886b10d2 0x2af433b46a190c6 0x16bc2f24abb8c56 0x1c644708922957b)) (q (w 0x2c061c883c515cb 0x1ee2581c6170c7d 0x17723dcc4ef0266 0x1362582c3c90d36) (w 0x19f2583c13109de 0x1e8c26a4b09861e 0x96c2d547a38ca2 0x21a456a45ab8b0a))) (q (q (w 0x1d0e3a1848a95ab 0x28ea585c41909a9 0x118447e4a3b8832 0x2c36230845091fb) (w 0x141e283850907d9 0x4c4536881f0cfa 0x105426a4a6d90d2 0x14d42e784850b22)) (q (w 0xad456a406d80da 0x2c460d083c4961f 0x2c4e1f784850971 0x124a58ac8df09aa) (w 0x2c5e25f84b9019a 0x157258cc7890b4d 0x2c6e1f985cb0ada 0x157258ec3050701)))) (q (q (q (w 0xf8453f4b1f87e6 0x2c8e29a8b1a9643 0x1792592c0bf0915 0x1dc2593c5e7081a) (w 0x2fc0f4848b0e8e 0x1df452e84d50b0a 0x1d1e33287c312aa 0x2ca61fa82070ac9)) (q (w 0x1352595c2950791 0x179a592ca5d164a 0x114422b851b1656 0x1d643aa87210e7a) (w 0x167c1ef8745164a 0x172c43088670e8e 0x2c84036451b8832 0x1142590c5cf0a6a))) (q (q (w 0x2cb63af8b259336 0x14d42c84b2f8a3a 0x1832599c5cf1663 0x12fa59ac627091a) (w 0x18a43074b3781f6 0x2cee0fe833c9673 0x24fa59ec3af15a9 0x1a5c3bd493f8b92)) (q (w 0x2d061f984b8967f 0x171a5a1c41508a1 0x166453e826b07c2 0x2d162e785351662) (w 0x2d1e2b2840b0abd 0x14d4598843b14fd 0x2d261fa84be9663 0xe1c1c1830105cd))))) (q (q (q (q (w 0x2d360a183829697 0xfbc2ae4b4f849a 0xe444734b518ace 0x1f6e06987da96a7) (w 0x175a5aac2450705 0x1a825abc45b0b46 0x11b6293847308da 0x2d661f18409162d)) (q (w 0x2d6e1f183f3162d 0xf842e5856d150d 0x2d7e2b6893e96bb 0x38a5b0c2df066d) (w 0x2d8e09281270186 0x276a5b2c6970f59 0xd041e249db852a 0xd0430b863c96cf))) (q (q (w 0x1c844bb83c50cd2 0x115c29087690ec2 0x1f6253ac56b14ea 0x2be42b44b698d3a) (w 0x157401e820895f3 0xbfc1744b6b8abe 0x18fa5b6c33f067a 0xf225b7c3c50682)) (q (w 0x2c3c23e4b718682 0x2c3e2f285e30442 0x2c7a5b9c57507d9 0x3fc5a44b1f8ae2) (w 0x2dc63908b7096eb 0x285a5bbc5c90d0d 0x15ac54a8b798952 0xf8c2ba8a1696f7)))) (q (q (q (w 0x2dfe2b88a1696fb 0x9b45c0c22115a9 0x19f42f2862d0c86 0x173c2d687970ad6) (w 0x2e161838ad49707 0x2cae1a08b2b164d 0x41e04d810702f5 0x15a25c3c3910789)) (q (w 0x85457c4b898ef2 0x12fc2a9833c842b 0xd5c07d864315f3 0x2e361c883c69717) (w 0x822516ca2d0789 0x158401c821d0666 0xd4431e4b8f897e 0x190a5c9c62d1723))) (q (q (w 0x19f25cac3f3171e 0x19ea5cbc5b30756 0xb9a5ccc62d074e 0xdfc5cdc383019e) (w 0xf8c2068a16973b 0x1f543d085fa973f 0x2e8e2b3855c9743 0x18bc1f38ae1161d)) (q (w 0x2a5450b86430c2e 0x2b8643888690ad6 0x29225d2c2dd067d 0xd5442e4ba788ae) (w 0x16bc47d8ad50c6a 0x2b841f38b0f0f86 0x2df450b86430c5e 0x1a14434856b152a)))))) (q (q (q (q (q (w 0x219443884e51536 0x2b8643788630ca2 0x12945bec5530979 0x3ec321863f067a) (w 0xafc2eb4ba986ae 0x25dc3b189cd0cca 0x121425e42bf8ec2 0x2eae0bb84d901ca)) (q (w 0x3f41c48b4f0e0d 0x17c425e897b01fe 0x1c1e31a885d090a 0x18bc5d6c3510c7d) (w 0x217c1d48b54975f 0x4c440f813d15aa 0x15cc2a58bab0252 0x1fc12282789763))) (q (q (w 0xf24503885f052a 0x2b541c483911372 0x185c1a0835512f6 0x2ebc5d8863b0c86) (w 0xfb24dcc8710ca2 0x21a453f89b916fe 0x26e6342886310de 0xfbc40f870710bd)) (q (w 0x136c46f8131027a 0x266c272865109aa 0x1d844bb875f12aa 0xe9416883808e0f) (w 0x217c1228ad5175f 0x4a4098813d103e 0x16542c8854b1756 0x285c2b98707082a)))) (q (q (q (w 0xafc2cd89b907ce 0x1c84486895512ee 0x14843b4875f0ec2 0x1a14272865110d2) (w 0x11843e8863510ba 0x21bc438886310da 0x1f4618786328e0f 0x2a6c57081930e0d)) (q (w 0x2a4456a470790ca 0x2b861d8867c9373 0x25345954bb18b66 0x11dc3f281a30a42) (w 0x18b422b8441161e 0x2a542f184df0c86 0x21942d68b830ad6 0x28c459e41a38b9e))) (q (q (w 0x16c45164b2b8cf6 0xfcc47d83ed0e32 0x200c2b186350342 0xd541ad821d10ba) (w 0x2b542b986430682 0x207c5d88b2b0c5a 0x21a426f84e715fe 0x1f3a516c5cf0ca2)) (q (w 0x21b451684610ca2 0x218c43287070346 0xd5456a47cf90de 0x175c2b386431726) (w 0x190a57fc59b0b66 0x2cf62b98b2b86aa 0xfcc58684d11755 0x29b40bc4b838ca2))))) (q (q (q (q (w 0x266c3b4890d1706 0x273457f875f12aa 0x28b40c985210ec6 0x1f3c31a885d10c6) (w 0x21b4432846110de 0x2b525c1c7070346 0x217c2ca8b93048a 0x29b409e84150ae2)) (q (w 0x2cf45c184d909aa 0x1d8c4aa89cd15fe 0x21740c985210ebe 0x118451687cf0c6a) (w 0x19442e781a310da 0x1c1c432886f10c6 0x179411086428347 0x1c1e2d685c90aee))) (q (q (w 0x1a823e7c0490249 0x1772516c3e307ce 0x1edc0d14ac39586 0x16742f98a928347) (w 0x10644368ab708c2 0x218c32884e51476 0x159c2b5886b10de 0x17bc3be8a448be7)) (q (w 0x16742eb8a930f22 0x17cc2b5886d08c2 0x106443786510ace 0x17be43184e510d6) (w 0x21b42f9c5cb161d 0x18bc332859b0b3a 0x190c1f183e70c2e 0x23ec3e18a170c76)))) (q (q (q (w 0x21ac437865110d2 0x21c42f7886309ca 0x1a7255bc1a310ca 0x172c2f487cb08ae) (w 0x166c2df82710cca 0x2c3e15f852095ff 0x17cc43684610b3a 0x2b5440181a115fe)) (q (w 0x185c3178b3d06ae 0x190c42e83e307ce 0x2adc31a8a170c76 0x21ac437865110d2) (w 0x21c42f7886309ca 0x2b522f7c1a310ca 0x19f42f9c3af0762 0x2ade26f84e7103e))) (q (q (w 0x10642b58b0d10d9 0x21ac3ec873f10ca 0x21bc43186510346 0x4a41c18a9895ff) (w 0x16242fb822d09ba 0x1e444aa877d0b0a 0x1064328859b0bae 0x21b4230886f10d6)) (q (w 0x139c40f85f30cfa 0x15cc2b5856709be 0x1e444cd8b0c8bef 0x2a6623084190bae) (w 0x267c536ca6d09b5 0x1d845514b838e76 0x2a642cd8a6d133e 0x15c443684610bee))))))) (q (q (q (q (q (q (w 0x19442b38aff0ad6 0x68c435841910de 0x17de2f7886510c6 0x26e62e585b91371) (w 0x176c2eb83fb0429 0x26e4436846111be 0x85643088670b36 0x178c2ae845715bd)) (q (w 0x8742b049b98b96 0x21b446f83ef156e 0x190c31682151372 0x1cfc27084e30c76) (w 0x194447d87d90f22 0x21ac20c853310de 0x17bc43288630346 0x1a1458f4a998bee))) (q (q (w 0x16f433e4aa396b6 0x2b5455183ed156f 0x18ac3168b3d0be6 0x2a6431a863b10ba) (w 0x21a426f84e7103e 0x68c299886310de 0x2a662fb85ef10ca 0xfb4214821514d9)) (q (w 0x1cfc3ab84871546 0x23ec3ec8a3b0f22 0x14cc437865110d2 0x218c0d1886b0832) (w 0x18b43158a9910ca 0x8562f785f70c76 0x2b542de8b831371 0x18ac1f6862d167a)))) (q (q (q (w 0x29b2243c8690c76 0x1184290875f12aa 0x16f40d0848710da 0xd5c1f68ad51006) (w 0x18d442e8aa3167a 0x190c315862d042a 0x21bc32888690c76 0x68c43584190a66)) (q (w 0x17dc2f7886510c6 0x13bc55442159532 0x115c39c448789be 0x2b2458b8ab307de) (w 0x15ac436859d0a2a 0x2dfc50b86a10ace 0x68c435841910d2 0x21c410a8a2d10c6))) (q (q (w 0x1e4446e85dc8bdf 0x11bc1f7844f1336 0x14545598b1708ae 0x15c443686a112d2) (w 0x106443485670ad6 0x28b443181a310d6 0x1d022fbc5ef042a 0x21b422788dd11d6)) (q (w 0x11b40bf845708de 0x25a41f78a291566 0x14545518b8f0d42 0x21a42fb86430682) (w 0x68c43584190a66 0x68e2f7821510c6 0x136210ac3911319 0x1cf422845ef827a))))) (q (q (q (q (w 0x118420a85f78eaa 0x21b45a28a7d00da 0x1394340856b0ae2 0x115c2f3406d90e2) (w 0x1ce63128bac8d43 0x19a2036c06d0345 0x9141bf48eb93be 0xe241c8885f05be)) (q (w 0x2b5440181a111d6 0x217e1a0835506ae 0x173c4dcca9116d5 0x185c312885f0a6a) (w 0x1b4340863b0c86 0x218c43881a309ca 0x2cc454e406d90ca 0x217e2e7857114fa))) (q (q (w 0x68c03686210c76 0x1da45b8863c80db 0x68456a851f0c4a 0x17a414a82b5056e) (w 0x118c43687e50b96 0x68c597845708c2 0x29f615a85ea93bf 0xe4453a4a998b76)) (q (w 0x19ec2f9881e9553 0x19ea564c4df09ce 0x2c943c84adf84ea 0x16745a2c5d715ff) (w 0x21ac4d6841908c2 0x125c26a4b718ace 0x1f0c3a3895516ff 0x167415f86650a3a)))) (q (q (q (w 0x139420c868108c2 0xd6c2dd8ad49707 0x115c4018a870bc6 0x21ac20c8b2f13be) (w 0x277e2e5887109ca 0x130c3a3859b0a35 0x10640d185ed098a 0x276c2c2451b89ca)) (q (w 0x1d7c390877d0792 0x2a643f247478ed2 0x148422b8463150e 0x2b5429781930e8e) (w 0x200c1ab835b16d6 0x1a042e589df0a36 0xd0431284e50832 0x185c5c1886d0c86))) (q (q (w 0x21ac4388b710c76 0x2c5228dc1a30bda 0x19e23a3c99b12aa 0x2bd453649db8b36) (w 0x1d7c3b18955139a 0x207a4efc4610d02 0x1e6a2f9c5f30336 0x175c1f68791159e)) (q (w 0x19ec33c859b088e 0x15c44ef85210be6 0x1064340886908c2 0x188431d85671462) (w 0x18ec43589ad0346 0x2b240d1851b0c42 0x68c28d86211462 0x5da036c06d10ca)))))) (q (q (q (q (q (w 0x1c940f4451b81d6 0x207e16f83808e4b 0x2bea036c06d10c5 0xb6430849df88c2) (w 0x115c4f84a6d8c4a 0x1d7c3e1851d0cca 0x185c47d84e50c96 0x21b42b58a950b96)) (q (w 0x1394325806d11fa 0x166c59048fd90ca 0x11844ef85d710d6 0x1f6443687910eae) (w 0x68c2b3856b11f6 0x2194272864b00da 0x11741fc844e93e3 0x297424b80bf0e86))) (q (q (w 0x21ac20c8a3b0b3e 0x185c332859b1642 0x1f0c39f87570c76 0x218443388fb0fb2) (w 0x192c03681a30bda 0x27c447e886509ca 0x274c1c140bf90e2 0x16bc5c04867848a)) (q (w 0x23f62e485e30bd2 0x276a05fc0bf10c5 0x1e4429085d70be6 0x217c43545f38ebe) (w 0x188431d88630caa 0x219423085f311f6 0x18ec2b38a3100da 0x1b605f81a30c42)))) (q (q (q (w 0x26b22f9c5b90cf1 0x2fc310863b00da 0x9d45c2406d8346 0x1b426f8a9d0cf6) (w 0x2fc3108a310c7e 0x6a4289406d8346 0x2fe28a8ab30a56 0x1b40d185710a01)) (q (w 0x14d42e78b1e90bf 0x1b40d18501135b 0x199459287c293b7 0x276c435859d0832) (w 0x217c31d861710e2 0x28b405f49f190c6 0x68c036850107c2 0x27c423287e508ae))) (q (q (w 0x1f960bf8a5e817f 0x2fe4388a61017d 0x190c31288fd16b9 0x21b451185750c76) (w 0x14045168869017e 0x1f9205fc06d0346 0x1f96293852908ea 0x11d438e88dd158d)) (q (w 0x167428a85270fca 0x190c1a089db10d6 0x140426f848710be 0x21c443181a300da) (w 0x23f45434487817e 0x18ec32186850c4a 0x21a4511857508da 0x11b628083e1145a))))) (q (q (q (q (w 0x137c236848710d9 0x2fe03681a3017e 0x11b631085710c75 0x68c0368501017e) (w 0x2fe1cb87b880db 0x17ec30182f30c3d 0x16bc15a85e68347 0x190c1ab89b885e7)) (q (w 0x1ee655d83ec890f 0x5f23f2c0cb0701 0x36c06a485f827a 0x21a61f1850c81b7) (w 0x21ae15182a50d2d 0x1872436c12902f1 0x292a438c72d0f56 0x2d9430e48dd921a))) (q (q (w 0xbf424e887091fb 0x124407e84ba85fb 0x276e2468a6a9373 0xbf633582fd0cc9) (w 0x2a524f8c2210bd1 0xb6c3084a2d8c42 0xb3637f82cc85b7 0x1a14243c56b090d)) (q (w 0x1a1429a84868dff 0x297e2888522890f 0xd6c3214a618bae 0x177254cc57314d7) (w 0x24ac1c04abb8a22 0x2b264ad8370958f 0x19ea567c62d0c7d 0x3ac51b4ad58c5a)))) (q (q (q (w 0x2c562b8896895eb 0x19e2590c0eb12dd 0x1cfc3c14b258c52 0x2d763158a94965f) (w 0x293a5b2c84f1589 0x1a7c1b84b71909e 0x2e0e5ac89689703 0x161a5c2c30f0c79)) (q (w 0x2c0c3344bab845a 0x1d845d9c977175b 0x2ede09984d8976b 0x2ee601c80cd0379) (w 0x2eee35186e70475 0x139c44283ad1041 0x139410a4bbd89ca 0x2efe1238382842b))) (q (q (w 0x97c219849f05ed 0x97e0a981510426 0x148217bc22d0501 0x9241c344338ed2) (w 0x266c38884be893f 0x13944a78b8c9783 0x2f1629a85989787 0x2832505c6491415)) (q (w 0x106443b4bc78d36 0x241648282809793 0x2f2e09a81390d29 0xe6c1e282f90cd1) (w 0xa5c14c86a2979b 0x19344f98b8c979f 0x19645554bd18722 0x4dc09d86929557))))))))) (q (q (q (q (q (q (q (q (w 0x14844ab84d697a7 0x140c27f83ec89af 0xf125ebc52717ab 0x26a25ecc38b0692) (w 0xa640eb49a988e2 0xc041c34bdb852e 0x5441d4bdd8706 0x20ee008887d002e)) (q (w 0x24fa5d1c52f1745 0x22c1484bdf8ad6 0x2f8e124838297c3 0x2f962a685e10521) (w 0x1e4e14887930525 0x13525f3c1f90abd 0x2fa628f895792ae 0x16642c9843d0849))) (q (q (w 0x2d4e3268b5297d7 0xe0241dc87d1075 0x3140b84bed85c6 0x10440154bef82da) (w 0x19f25f8c0b70456 0x18943074bf384e2 0x7e41464bf585b2 0xe0c067837e97ef)) (q (w 0x2fee098817897f3 0x18ea5fec1eb0505 0xc141734b7996f2 0x12e45dc84be97ff) (w 0x300e0f582929803 0xa0a602c9730501 0x8d448a46f78dee 0x10e423e4915941a)))) (q (q (q (w 0x27ce4f983c6980f 0x302613683010775 0x7020a4c1490791 0xc141724c0b8196) (w 0x27b2606c6150c1a 0x91c5a54c0f84b2 0xa9c5e38b8c9823 0x304e101833c978f)) (q (w 0x30560df81bd0525 0x8220a4c3470291 0x305e2ae8565043e 0x6661c78199078d) (w 0x162260cc3f50ac9 0xfcc1f6477f8efe 0x19e4223850c9837 0xa7c3f44c1d8cf6))) (q (q (w 0x308637386a2983f 0xc9a2ffc79f0bfd 0xa7441b4c238596 0xf4429c89ec906f) (w 0x102e20584be93db 0x171a339c6730fa1 0xdc2b247d184ea 0x34c25d4c25806a)) (q (w 0x30a614d8b8c984f 0xdb2615c56b0abd 0x22aa1c9c2c50726 0x18843b24c2d8b2a) (w 0x16cc1d586788ecb 0x24dc17f85430f7a 0x34c31f8a310c76 0x30be310860f0c1a))))) (q (q (q (q (w 0x10f62c9843d0b31 0x1772483c29d120d 0x11845304c3188ca 0x2cb6596852294c3) (w 0xa744dd4c3388c2 0x10f44ed83ec986b 0xbfc3de8937048a 0x18ec2a18a310c7e)) (q (w 0x15c4307860d01a6 0xe0a61bc5cf0c76 0x1f4621e85930fa2 0x19341c88a030f5d) (w 0x54008875c9407 0x4441f4c399192 0xa3261dc88f002a 0x5400881bf037a))) (q (q (w 0xa340318af6987b 0x2f043af4af7851e 0x30ee00b8c3a987f 0x30f2620cbf915ed) (w 0x31041c14c3d802e 0x2bda621c23d1883 0xa32622c5cd055a 0x110c4f24c478b9a)) (q (w 0x31262f285e913cb 0x312e1c382670701 0xb9a626c5350ac9 0xc1c1bf4c4f8c42) (w 0x88410e828c98a3 0x31561d58b9c98a7 0xe0a62bc5b30b25 0x314262cc23d13f2)))) (q (q (q (w 0x139c41a4c5185fe 0x139c4114c5b89ca 0x16b42f24c5d9116 0x318620c844e98bf) (w 0x1ef2631c41908a1 0x319646087f50556 0xfbc575caeb0ea9 0x80419f4c6789aa)) (q (w 0x31ae2e88bea98d3 0x22c2636c5cf0ac5 0x316e62d882709f2 0x31be2948a290a25) (w 0x170a638c6210cf1 0xe9c1bf4c73888e 0x31ae1248c6a98eb 0x2b5a394c5d10e51))) (q (q (w 0xf8c2894ad78c2e 0x316c4e84c7787c2 0x19e4639867a93a3 0x17341248c4898b7) (w 0xec0804c73988e 0x11d41f64c798976 0x177c23d4c7b88de 0xa422efc443081a)) (q (w 0x1a1463ec0330072 0x31fe19e83371816 0x141c22089690a19 0xf842414c818952) (w 0xf9c23e44818902 0x294c03483808907 0xa32641c305061e 0x3216342826b04e2)))))) (q (q (q (q (q (w 0x94a643c4610a41 0x314c644c29100ca 0x322e110821d03ba 0x112646c04b023d) (w 0x148c22984050042 0x12fa022c4630136 0x2c243cb4c8f8a2a 0x172c5024b098b5a)) (q (w 0x19e4640867c940b 0x15ac2e585e49903 0x93a649c26d1923 0x152c25c424f8b96) (w 0x2ede32c8bb6992b 0x325e31683a70cf1 0x157a64cca230a4d 0x8742af4c9b8b96))) (q (q (w 0x1c1c3218533193b 0x172c51886210aee 0x32862d68678993f 0xfb2651c41909b5) (w 0xebc33d4ca588ee 0x32a611a8586994f 0x1a0a655c5730abd 0x24e44cb4cad8c9a)) (q (w 0x32c626f867c995f 0x52a659c57107d9 0x78c1dc4cb580d6 0xec433f43b7876e) (w 0xd1c56843b98a0e 0x34c1744cb78342 0x11fa65cc3050c12 0x149c65dc3e307ce)))) (q (q (q (w 0x234a50bcb79142e 0xc1419b4cbd8832 0x3306032828c997f 0xcf419b80cb05d1) (w 0x331622b85269987 0x304a663c5d10d0d 0x33041484cc981f6 0x332e2bb8c489983)) (q (w 0x302a28dc1810a35 0x33361c08383048e 0x7d2667c5d30d0d 0x1ddc36f86d7000e) (w 0x14ec10885690eea 0x33462d8867c800f 0xfb2669c4611101 0x3740934cd58c5e))) (q (q (w 0x18c631883ec99af 0x19ca66cc35919ad 0x17444c946738952 0x26ae2e589aa9327) (w 0xe4a3dec0170f79 0x174c5fb43938c9a 0x317e2e48c5e97ef 0x1ec2634c0ff18d1)) (q (w 0x6ec4f647b18a82 0x32a632b8ca893db 0x21c23a1c3cf0e85 0x121c54d48718a7e) (w 0x2f962e58be4890f 0x332a1dcc1e50771 0x195451d4ccb83ba 0x2fe32880be9477))))) (q (q (q (q (w 0x24253ac5cb14e9 0x2c1a047c08f001a 0x4c60840918c96 0x2cc62e78b30960f) (w 0x30ea608c26b0b85 0x8045b64c3b911e 0x26c62e989b099b7 0x1fea66ec5ad1101)) (q (w 0x9ac1294cdf88c6 0x1092129c28d1982 0x151453f4ce18872 0x1504672c3e919c7) (w 0x150c2a285e499cf 0x33ae2b5864299d3 0xcda676c56b0c79 0x16742c34cef8406))) (q (q (w 0x33ce0348af699e3 0x1fba59fcb3f0ad1 0xc1419c4cf588ca 0x10f42e34cf78c7a) (w 0x5c60a45c78b26 0x33e620c84dc982b 0x310267dc4190b15 0xcc0464cfd8492)) (q (w 0x14267fc2911982 0x3241c04d018822 0x341607d83389a07 0xdfa683c5b90cf9) (w 0xcbc1bf4d0984d6 0x5c0e14d0b8516 0x34362a08011002a 0x6f2687c2d10f79)))) (q (q (q (w 0x12943194d11802e 0x345623287f89a27 0x512389c6d50e25 0x345e5fc838300d6) (w 0x310268cc515199d 0x1a5268dc2490ba2 0x1a52095c12d0256 0x7f46874d1d81d2)) (q (w 0x34864e685dc9a3f 0x1a2e505868b1419 0xe1c1c183a91a1d 0x349604582929a47) (w 0x1652693c2af1a1d 0x15cc31e4d298b9e 0x34ae16f837e8c7b 0xce21bec14106f9))) (q (q (w 0xe419c4d2d81fa 0xce2697c2df16c2 0x34c601c81fb1a1e 0x158a699c5671861) (w 0x18fa69ac5d307ea 0x15c43214d378c56 0x299269dc9691a73 0xb443194d3d939a)) (q (w 0x18c4fc4d3f85be 0x33026a0c37f070e 0xb746964d4384da 0x171c13885929a5b) (w 0x351e1018b609a8b 0x347e19c8d1f0679 0x2b5e26c8ad70cd1 0xca26a4c5730c85))))))) (q (q (q (q (q (q (w 0xccc1ae4d4b8596 0x2a542b1830b043a 0x15ac2e584b70c86 0xd441aa8d0c9a9b) (w 0x35461d383809a9f 0xf0a6a9c35d0c7d 0x5c4004d5592da 0x20440088811002a)) (q (w 0x5400887a69aaf 0xcf26acc8c1002e 0x2fe26adc35303ee 0x440df4d5d847a) (w 0x4bc4134d5f802e 0x358e0bc89231ac3 0x195c11a877f124d 0x35962b58b6a8eff))) (q (q (w 0xdbc11a812f105d 0x358c364895d06da 0x195c11a870c9acf 0x35a620c88a48e1b) (w 0x35826b5c65706e1 0x106451b4d61827a 0x35b62e58b6a946f 0x35b24fbc5c913ed)) (q (w 0x35be13d8d6d8ad6 0xea6b8c22d0519 0x193c4484a15942a 0x139c4214d738ca6) (w 0x5c0088799108e 0x444234d75802a 0x208a6bbc015002e 0x318c43f4d798262)))) (q (q (q (w 0x6240c687ee9af7 0xa0448d89229afb 0x360600a80189aff 0xa026bbc8b51aed) (w 0x5c61c498b9316 0xa044a984509873 0x23e647c8c8692a7 0x315a6c1c12f0a35)) (q (w 0xa741e34c57848a 0xd1c0c583c49b0b 0x3626698833c9b0f 0x6fa6c5c2110ad1) (w 0x4026c6c0f501f2 0x4c006835906a2 0x22f431488ba9b1f 0x364e32686531b23))) (q (q (w 0xc3c6418d030379 0xc2c19b83390072 0x189445d4c83860a 0xa746a688b89a07) (w 0x3414406818b1386 0x39419b81eb10ca 0x365618583050672 0x36426cbc6351a05)) (q (w 0x2426c8c6510c96 0x2042854d998ea6 0x340a6cdc16b02ce 0x33ac45c4d9d8596) (w 0xc2c140829d1b3f 0x365c3d7897310ca 0xcb26d0cd9510f2 0x367643c8d971b3a))))) (q (q (q (q (w 0xb2429885fd1a05 0x75c34b86930ee6 0x226c1198235045e 0x185c17588451166) (w 0x7bc0f687d50f42 0x364c3d787051b3a 0x280a164c8791b2e 0x189445e88bb0596)) (q (w 0x21941648d970c5a 0x3682164cd9510f2 0x189445e88bb0c8e 0x222c529822d0c5a) (w 0xa6c4dd42c98592 0x27b40f682829407 0x8bc3b385fd0782 0xb2c491813d0466))) (q (q (w 0x1e84116837f1116 0x1f546d086cf12e6 0x3b407787d90f5e 0xc3c182861705d6) (w 0x22946c88d9710ca 0x22ec6ca88790592 0x150c31d42c98c4a 0x88415d48658a8e)) (q (w 0x2bc11182ba93db 0xb7c3084d038166 0x364e06584ba9b23 0x163e2e9858f04a1) (w 0x2b2632c8ac909b5 0x2ca6cac2031909 0x5b26cbc27704e2 0x8d46bf4d9d89be)))) (q (q (q (w 0x368e278872c9b43 0x162255fc39b157d 0x21ac3d64da5845a 0x13d4278872e9b4f) (w 0xbe46d3861c9b53 0x368e27a8da285f3 0xe026d3c5ed1985 0x100c2914dab85ae)) (q (w 0x7ca234c4690bae 0x91c6a041f38046 0x27342308a0c9a83 0x70a6d6c3c70e3a) (w 0x10d42d44daf8286 0x270604489c08b53 0x20722c3c9d90b0d 0x1a546d4481d8c92))) (q (q (w 0x36ce39a83f09b63 0xb0c29b4db58d2a 0x36e609c86889b6f 0x2c62655c1f91955) (w 0x9ac6244b198da6 0x161c6564c499922 0x1eba2c3c64d0b3a 0x64c5734b819702)) (q (w 0x14a427f8c7a995b 0xa9c6184dbb8a56 0x125c1ff88709863 0x148428f82c50856) (w 0xdbc52e84d90cd2 0x25744cf89770ebe 0x139432686c911c2 0x36f65608a22858b)))))) (q (q (q (q (q (w 0x2b5e4bb899f15ad 0xa326dfc75f190d 0x3bc3444dc183d6 0x11dc56083ec9b87) (w 0x5e26e2ca4908e2 0x4bc1b7870f0d9e 0x5d26e3c64d072e 0x317a6e4c13d09ca)) (q (w 0x253c1e4456f8ade 0x19f459385069b97 0x166c6584dcd8b72 0x27344a585db0a42) (w 0x293a658c71d0e3e 0x139c5db4dcf8ea6 0x374e24c861e9ba3 0x324236fc6df0d45))) (q (q (w 0x15dc3214dd58b5a 0x31ec2964dd786b6 0x194c4fd4dd98c56 0x376e310867a93f7) (w 0x37761e2831706dd 0x15d4593866f0c75 0x378653b85e69bbf 0x93a368c6d102f1)) (q (w 0x37962cd8de388ae 0x2dbe3d7872116dd 0x36e26f3c31902f5 0x36e63518135826a) (w 0xa141ca81ef03da 0x25cc540836d0726 0xe4e32687af0d3e 0x27aa1cac0ed1b85)))) (q (q (q (w 0x8bc11981ef03da 0x37a623c852a9b87 0x180e2fe8dd30c05 0x30ba6e9c7ad0a62) (w 0x28f45024c2f8a6a 0xa541414a058b96 0x37ae06982e4947b 0x15a26e9c7731ba5)) (q (w 0x98c2ed85d90802 0x17242f3440184ba 0xa6c6aa4ded8b5a 0x31b429985609bdf) (w 0x37ce48d82809be3 0x1934272813d15ad 0x37d6326813d0656 0x1b626fbc4191555))) (q (q (w 0x1d3426346d987be 0x9c42ca4df98dae 0xa746d64dfb84ca 0x16ec5b94dad8722) (w 0x32925b9c5e70bd2 0x37f65b98ca588e2 0x252c335859b1bc1 0x378638d871f12ee)) (q (w 0xcdc6608c7d1815 0x19e2605c2031826 0x31fa63ec30b060e 0x2c9c6404c7f9982) (w 0x14d416a8b389bff 0x2ce6072812285ab 0x15b62b684770bd1 0x165269cc3571a71))))) (q (q (q (q (w 0x10644fe4e019686 0x7dc66149fd8cb2 0x38160d585289c07 0x8d4493870b1ad5) (w 0x192432588aa8e17 0x382632388ae9c0f 0x24461e389110501 0xcfa5a6c2471699)) (q (w 0x5c0088015037a 0x9a40b74e0b9a1e 0xe1c13383ba9c1b 0x1afc09f43bb8702) (w 0x191c30e468f8d1e 0x1eb4218866b0cda 0xd0c5ed86970e5a 0xa1230ec297068a))) (q (q (w 0x2f6a336c17b1236 0x9ac1c146bf8d26 0x2b5a707c2750f5b 0x38463648ad78c96) (w 0x2202709c8e302f1 0x1b2270ac83b0aee 0x30143d74bb39766 0x38367068382980b)) (q (w 0x19a2389c7130745 0xc0a70bc4e50c96 0x386631f81230c46 0x382270dc5350879) (w 0x26843214e098c96 0x10a41f64e1d990e 0x34961248d249c3f 0x2a9a56ec61715b9)))) (q (q (q (w 0x2a9e47d8b6f0f86 0x25125b7c2751925 0x26842b14c938536 0x388e2b588809c43) (w 0x389623184610fed 0x194446c4e278ad6 0x35da714ce091162 0x14d45fa855f0ae6)) (q (w 0x38b62b985629c57 0x38be0b181590701 0x34fa718c6491109 0x19cc31f4e338952) (w 0x15dc15b85e89c6b 0x8f4155828e9c6f 0x38ee420868e9c73 0x357a71ec29d11cd))) (q (q (w 0x376c1734d5f802a 0xeb40a081591732 0x91431088d09c7f 0xd6431f4e419272) (w 0x21a722c62d1c87 0x364128816f0b62 0x19f4173826b0026 0x32c09140879bb6)) (q (w 0x260c31582e70606 0x3914024835b1462 0x194432a8e409c8f 0x391472387bc9c83) (w 0xd6c0914e4790ca 0x28c46864e498092 0x512725c621132a 0x2342726c017002a)))))))) (q (q (q (q (q (q (q (w 0x52727c6510caa 0x35da728c9890756 0xa0a729c3ab074e 0x395e4ea8e558636) (w 0x1ebc72cc90d17f5 0x1a3435b4e5b8ca2 0x16b43fa468d81e2 0xd3c70546b78fee)) (q (w 0xeac6844e5d86a6 0xe9c64186789a13 0x397672e83389907 0xe0272fc29d1171) (w 0x9ac5cd4087810e 0x26241284b9b83c6 0x232461c4e6186fe 0x34346af85929873))) (q (q (w 0xeac5aa4e638d0a 0x1eb61d587ac96ab 0x27ba4c5c98b0a41 0x37fc5b94e658536) (w 0xe0c2f982650c56 0x1eb634283ab0f5a 0x245a683c3ab1a0d 0x37fe14e84611962)) (q (w 0xcda544c29d1511 0x14343804e67837a 0x15921f5c3e907d6 0x12f425286330c0a) (w 0x1044027802f0062 0x7740f186850246 0x5d2018c63f0c86 0x211c00c84e508c6)))) (q (q (q (w 0x39407c896512c2 0x50c0a081550062 0x4a41af817f0362 0xc62888c868033) (w 0x106442b41559512 0x2992208c8ad119e 0x1044288cc870a22 0x12f413c83ef0b36)) (q (w 0x38643048077014a 0xdfc5fc82e7028a 0x69409481e302fe 0x29632185670c7e) (w 0x1d7c70cc99b08a5 0x10442308c871cd3 0x1f6c25e83ef0823 0x15ac0528069028a))) (q (q (w 0x190c0d2812902fe 0x31425680e2814b 0x1594302853281c7 0x179c20883ef097a) (w 0x48c02380a70412 0x1a14052826d04ea 0x38c09481dd02fe 0x2960f181a50c7e)) (q (w 0x29e2308abb190d 0x1a141738607182d 0x2972071c63f03c6 0x115c0ba44118832) (w 0x38c4c4826d0162 0x12dc0a2807700c6 0x39407c80f5022a 0x694094817f014a))))) (q (q (q (q (w 0xb9c3038598814b 0x1a141bf8bf91a2e 0x4562a584bc81c7 0x164c0a280d101ea) (w 0x38c4e9827500d6 0x78c0d28685048a 0x20a45b888b693a7 0x18fc4e980a5114a)) (q (w 0x4a40bf89d10c86 0x22b200cc019034a 0x14842ee88d709ca 0x1bd4479894b0f22) (w 0x1b47128a090502 0x1fec27287ec814b 0xa04290829b13a7 0x1d044cd89730ebe))) (q (q (w 0x363438884bc9577 0xf9c31986091576 0x15d42f3845708fa 0x1b41168685014a) (w 0x15ac45c4abb8ace 0xa6c6b4895319ea 0x18fc55d87ef116e 0x914036822d0c86)) (q (w 0xe04132824304d6 0x78c0bf83a90706 0x29a00cc1b10032 0xe845d94abb853a) (w 0x2fec46b8b718c96 0x345e55d88ad1062 0x345a735c4ad0605 0x1b40bf8d178ad6)))) (q (q (q (w 0x39b60d286430ace 0x192c1d08ae317f5 0x39b445e88a51052 0x5fc4e8863f0c2e) (w 0x23da00cc019034a 0x12545b94ae39c4a 0x117422c8abf0e5e 0x1f843f887fb08ae)) (q (w 0x148414a82990fd6 0x1d7c1e489d5078a 0x2dce0f286850e32 0x2dcc736c8e102f1) (w 0x2b8e036812915c6 0x1b47128a091315 0x179c220847c9317 0x9a40b7898b164e))) (q (q (w 0x383c1c1822d04ca 0x2b8e1d4868515c6 0x5e4470871913a9 0x2dcc0948e0c96e7) (w 0xea457184df13a6 0xc8c1414ae380da 0x1c6432588f311f6 0xa6c4ea8a03114a)) (q (w 0x2b8c45e88790fde 0x46c1a0806d02fe 0x235a571c1b10032 0x5125b9c8310742) (w 0x9dc5fc80b100c6 0x115c5b985e704d6 0xf242908389052a 0x1c643af83c5122e)))))) (q (q (q (q (q (w 0x39be0948e6d0d0a 0x14845b982950d41 0x1d7c1e289170792 0x22b2738c6850e32) (w 0x245a739c8310262 0x324273acc87129a 0x5e273bce0f056a 0x238473a8e771ce6)) (q (w 0x1b47378e0f1ce2 0x28fa737c9d102fe 0x22f441489bd1c26 0x47457181a51cde) (w 0x660bf80190682 0x23843af8e270a41 0x220418e88fe823b 0x2b8e71288d7115a))) (q (q (w 0x1fb42cd864b0cc9 0x148422b84630bce 0x389e342875f0f86 0x166c325831d0fa5) (w 0x118c2f387ed0fce 0x1e1a3e9c68508ae 0x169c41c8e6f8d12 0x19a4332831d073e)) (q (w 0x38ec32588ff0832 0x12f425283ed0852 0x15c1f7802512ee 0x11442298761079a) (w 0x389c4cd87d30a42 0x1f4e05d80e50c2e 0x216a58ec3a51639 0x15dc2ba82b90fa6)))) (q (q (q (w 0x159c55d886515c6 0x1b408e817b02f2 0x38945048dca8573 0x357c1c347d380da) (w 0x1f4c2bb8ae38f7a 0x5e40948b1d0572 0x21940a6835f023a 0x114354874e823b)) (q (w 0x1cf43af84c70416 0x126c1fc87bd0d5e 0x29cc1bf86cd11c2 0x4a40ab81790f6a) (w 0x324a022c46302fe 0xe240af822b1672 0x1141c383830f7a 0xa6c0bf810314a6))) (q (q (w 0x57e0948b1c808b 0x15dc3678d5f02f2 0x8b414080a50dea 0x4744e9829b008a) (w 0x190c2b3863f10ca 0xe1a022c06d02fe 0x1ef46af837f02ae 0x2194022835906b6)) (q (w 0x379c14140458032 0x1c844b9890d13aa 0xb2431f40a58536 0x11454c8d7706b2) (w 0xeea022c1b10032 0x159c68b411d8f7a 0x393408e41578c86 0x21940ab835906b6))))) (q (q (q (q (w 0x25e4715411d93a2 0x28fc45d88b70682 0x267c38c8635149e 0x1b2447086cf0fb2) (w 0x274445281790c96 0x22f443c8829137a 0x6402281a5023a 0x66036817f0d0a)) (q (w 0x1da41c1890d10d9 0x38944c58521045a 0x4762d68c70808b 0x55e23180a50865) (w 0xae631a8a2d0ff1 0xa04219c2951491 0x5e40948383045a 0x1ebc22b86cf12e6))) (q (q (w 0x31c2354cb690fb2 0x194432a87f90d6e 0x55c3f682b90d52 0x83c38946a98baa) (w 0xa0c35bc2f504b2 0x25cc4ea83c70502 0xa6c29087690e42 0x21ec41c87e708c6)) (q (w 0x1b435480448fa7 0x1b432e835f0fa6 0x194426481a2808b 0x14e446388a70c6a) (w 0x1d3c3a683df0eda 0x10b424d83f9098e 0x11442298523079a 0x2943a087690f4a)))) (q (q (q (w 0x21c1c141a388c6 0x15ec1f64087875a 0x357c2d8835b0c86 0x38fc684837f1cc2) (w 0x19ec33e862b010e 0x5341d6804509be 0x5fc72288650362 0x2a2466e40458032)) (q (w 0x166c3a0879d1af6 0x1d0426587ae810f 0x22ec08e88b68e9b 0x22ea08ec6510caa) (w 0x4743d78635145a 0xd6c1228d5e823b 0x166c32188b71a52 0x176c2b384151ad2))) (q (q (w 0x22e467a8c3108a2 0x2943a0879d023a 0x22943f7829b116a 0x21e4036817f1c8a) (w 0x6402281b1075a 0x2964898718808b 0x19e208ecb9b1a11 0x38e2d9824501c6)) (q (w 0x357c07a80c51c91 0x26241bf8381028a 0x19f2062ce451c8e 0x159c55d84df023a) (w 0x37fc1a086431306 0x5e42738dce823b 0x20c473988ad119e 0x179c238850c8edb))))))) (q (q (q (q (q (q (w 0x17cc2dc82b50c56 0x2fea3d2c6851a0e 0x4743b647d39b9e 0xfac06280e30f4a) (w 0x29ac6ba49139c8a 0x252c2ee85210ace 0xf1c38e871f139a 0x396a4bcc461053a)) (q (w 0x220445688d50c6a 0x39341c3498b9062 0x25e44c54a2d9abe 0x28b41ad86430aee) (w 0xe241d58e471c96 0x5fc1f58e451226 0x39543ec4979834a 0x22e432a829d122e))) (q (q (w 0x31407187a5116e 0x39144528879116a 0x1c6436686f30d9e 0x3164de817911c2) (w 0x394c1e38dd71cbd 0x238438c80c50712 0x5fc4bc89bd02f2 0x2941e440c5834a)) (q (w 0x10d42bf841e814b 0x38e5448b0d190e 0x13ce27b84f30e5d 0x13342cd85811859) (w 0x2c345448c87082a 0x266c4e6894b02f2 0x1c7438f822d11c2 0xa741e389ef0e32)))) (q (q (q (w 0x31402244f78d0a 0x148200cc06d0032 0x2ea469f404589be 0x3161ab8d050c7e) (w 0x2ea44bcc49316f9 0x3ec32182df067a 0x641ab89cb1a0a 0x262e1f78aac8033)) (q (w 0x2b2a535cd0f1cb9 0xa02556c13d0cb2 0xd04675436586ca 0x234259cc9bb163b) (w 0x27aa616c8cf1b8a 0x83c1a649eb8466 0xf241418399073a 0x337637a871f078e))) (q (q (w 0x23843af8bb31c39 0x341e32688b09767 0x19643ec86cf1245 0x1bcc1b287d89a2f) (w 0x2f3a1b2c6cd0d9e 0x30126bac179026a 0xd940bc836706c6 0x28c41d88c3a86c7)) (q (w 0x225c3108ddb1c8a 0x55c26f84e50346 0x1bd21b2c8890206 0x32e414184bd1316) (w 0xcf419c863f03d6 0xd9443980fb06ae 0x1fa41b2c4630536 0x37ba4c5c1b102fe))))) (q (q (q (q (w 0x2d4c649831d0646 0xa6c43b88b10722 0x1c6472b87d8980b 0x238436788850de6) (w 0x19644918bc30d9a 0x3016231829b180a 0x28c4649c7bd1c95 0x68c6ed86210762)) (q (w 0x1974432815709be 0x1cf40438e0082af 0x1b34486887f045a 0x21dc4918da11afe) (w 0x118c6028e4502ae 0x21e08186850536 0x1fd20abc3910589 0xae46178a09124e))) (q (q (w 0x18d43fc81570ff6 0x1b3436786f30fb2 0x1fac09e86591246 0x21e04387e70fda) (w 0x18fc19e8cb916f9 0x3ec1ab8d050c86 0x21e03680870347 0xf240f583410679)) (q (w 0x21c4c542b98506 0x6c400c806d02fe 0x1a5c31a8dd2858b 0xdbc617838b1176) (w 0x22cc43c81ed1b86 0x8bc45b889b108a 0x3ec550422f917a 0x7ac4528659045e)))) (q (q (q (w 0x1c641418c29045f 0x35fc4ae879f0de6 0x1b2436688e11b42 0x1fbc09e89230536) (w 0x5fc162888b114a 0x2ce2162c01900da 0x10cc14183c90632 0x115c38c86cd0de6)) (q (w 0x2fec470875f0a42 0x2dc46f688968867 0x21cc66e8357052a 0x223441e81030866) (w 0x1d7c29084570d9e 0x22444498bfb11c2 0x267c3af8a4f190e 0x31745fd86c911c2))) (q (q (w 0x22b2219c8891046 0xe3c27b83c5163a 0x358c4708719104e 0x2a5448b876c9317) (w 0x260c3108c2f0682 0x18d44198157106a 0x238438c88251042 0xc5c43d82ce82af)) (q (w 0xa5c14c82f10bf2 0xf141b781510182 0xe3c2738dd1078e 0x267c4ae86c302ae) (w 0x196447087190d92 0x19643ec81a302a3 0x358c367898b027a 0x1b40bf843300da)))))) (q (q (q (q (q (w 0x55e16281a50032 0xd0418b8d0510f1 0xbc616187d9078a 0xdba3b6c45708a1) (w 0x1b3c4ae871905e2 0x248c1c786c911c2 0x229441489bd0cb2 0xb140d281571116)) (q (w 0xae200cc01902fe 0x1b3447086f30e32 0xb1643d834c82af 0x208466e86cf17f5) (w 0xbc60c9887b1072 0x85e34482170d45 0x199433484310f19 0xdfc6848d5e8f1b))) (q (q (w 0x262c5cd87bc9317 0xad4731498b92fe 0x2e72550c5ad1bda 0x30bc4c58e63048a) (w 0x376c4c5867c963b 0x2a647228b1c9317 0x2ce64688b1d92fe 0x10ae4cf842b09b5)) (q (w 0x2dc62718a6916d2 0x393c455864f115d 0x2df612183828c9f 0x5125cdc07f02d9) (w 0x2dca602c00d001e 0x3542614c3c5122e 0x28b266ec0151a1e 0x9a40b34a2d8f7a)))) (q (q (q (w 0x2df26a8c3a90706 0x2afc6d44dc38752 0x262e5cc898a9ba3 0x360600880171b01) (w 0x374e1d383ab15c5 0x52a6f3c3050f79 0x9e26f7c00d001e 0x34346b24e018712)) (q (w 0x335431f4d658d0a 0x2af266accd90096 0x21ca55ec685056a 0x20466a4cd9827a) (w 0x335606e835902ce 0x3645f78c8d0a0d 0x387603f83b103ca 0x2e6a713c08102d1))) (q (q (w 0x2fbc65a4e2b8762 0x34e41f64e3f889a 0xd5c4e4863f0c56 0xec42848ab69c8f) (w 0x260c10f8cc28a13 0x7047334ab78c86 0x341e32c8d069987 0x24421b1c19306c5)) (q (w 0x1c844b981790252 0x24463ec87af0d9e 0xc744e14e4b8326 0xc8c3774e4f8636) (w 0xf24377c9bb0e32 0x64c72bce4f1cab 0x115c55783829cbb 0x148441d859b0252))))) (q (q (q (q (w 0x252c06e866502f2 0x220409089770d9e 0x2aec07286f10dea 0x8644e182830c2e) (w 0xb14107863f0416 0xe6c1cf80a50682 0x64c08186850712 0x2abe7258e5d1072)) (q (w 0x13dc72fca751101 0x21dc17884e5155e 0x64c0818e4b1cba 0x399e24388ac955f) (w 0x64c32f866102aa 0x19244558e0900da 0x13dc733465f8c96 0x192470488ab0cbe))) (q (q (w 0x1b40c98aaf0c96 0x2a6408e883a8cbf 0x2941a086431c46 0x22141788e45075a) (w 0x64c0818e5d10ee 0x260c58e864e823b 0x22b2178c0a50682 0xeac27b8a2d1bae)) (q (w 0x39141788389075a 0xbc643281931162 0x2aec267890f0e99 0x2352330c19308c2) (w 0x1d3632889830ad6 0x190c2b386611342 0x64c1c480a50682 0xf2c6da46619c96)))) (q (q (q (w 0x8c4c6845507f2 0x4ec09b84cf09a6 0x23cc4cd81790506 0x251438c81b711c2) (w 0xbc433083c713de 0x64c32f811d1c96 0xfdc1f8411d80da 0x15c178c45508a2)) (q (w 0xe8455f8e3b0e6a 0x226442088a706be 0xa1402a8e3a8cbf 0x32b4553831909f2) (w 0x3b407781790cbe 0x271c367873f12e6 0xd7c0c987d90f5e 0x371445744f99132))) (q (q (w 0x114232fc8650c6a 0x38ec02b8661974e 0x22641af8913029a 0x2abc6eb8dd2955f) (w 0x3bc45881790252 0x13e4367873f01da 0x1fb432f87d9138e 0x21940c98877115a)) (q (w 0x227c35f44f980da 0x8c524829d1186 0xe0c1168285036a 0x5e4094813b026e) (w 0x25cc22b83890736 0x271c47f8aa70d9e 0xa540c987d90f5e 0x2c2c58c46bf89ca)))))))))) (q (q (q (q (w 0x117439782fd092e 0x1d7c28f852108b2 0x1b24470899f12ee 0x4ec1ca4a4989ca) (w 0x2f3c524817b02f2 0x230c428889f157e 0xa6414b829d0326 0x2e9c2904a498736)) (q (w 0x2abe470875f154f 0xa1437a894b154d 0xc8c0948383045a 0x2924557817b02f2) (w 0x139414a81930c6a 0x2aba524c3890d7e 0x3852553c88109ca 0x115c43f85e9048a))) (q (q (w 0x1cfc22a84530832 0x9411682850dea 0x2f4c1c18cd50046 0x2a9c0bd81790252) (w 0x208444087e717b6 0x292443d883910ea 0x1a141c483a10736 0xa6c14e82950326)) (q (w 0x2a9e38c8b669493 0x1ef2585c8e11766 0xe0c1c38e730752 0x8b46f08a3106b2) (w 0x185c479863f050a 0x4a41e288eb0e32 0x5ec0bc831d0646 0x21940c986851616)))) (q (w 0x397c32e829d052a 0x64c27286bf1492 0x313a35fc29d10ca 0x2a646af89391c3a) (w 0x282446b8e731c8a 0xa4990ca 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3874194599633979097127),(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,1008928923755749529),(20,15532473782929555783687),(21,515043509127709532471063355532),(24,1661890391416995872),(29,14899888263),(34,1585388571379499040),(38,954875282531164297),(47,6494024117452704669832),(54,1425454),(67,4523437907903002786007927744847904),(71,11678122127),(72,1558314196654506013),(82,6936817975634656878624),(83,4169432588352093552672),(95,940939013525403965817992208413),(98,138551015956633),(109,64383048328715367900954771),(113,500954136914577839740719816439181007388682),(123,828762948495417479),(131,708183912710852071507095658513),(138,128108340068502),(142,552177781518745143655564845104),(149,15089733908563463725062),(154,14351864159359312551942),(163,12483526811),(164,35665341036673343686909974),(168,47689746133604982923691627978256810010),(170,4169450602750603026464),(171,10589255339507685122080),(175,1103484725190959131),(186,3579082725447983906838),(204,1441184319573041169),(209,12483747993),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(235,14905419600110310195234),(236,95117554827398),(237,99515601338502),(244,23757471843),(248,1324087980348211239),(249,1324083581899038743),(250,1324087979945549830),(260,819750800968704134),(266,37782510941183409924735008),(267,16616688727486171559200521059907477510),(279,4126065293602505377582390844863039016546918426),(284,10994520702001000833034),(285,10994736881380184383498),(295,16175169744),(296,1053937981860438154),(297,71939831077705953421156518),(303,212523165492200682788326650029407069528578917757329434),(348,96725208226832052948164640),(350,131953275027600),(351,106692315816510736250404944),(354,450627403485290499862216065048),(356,9039913525041905909856),(358,14757656497436332810258),(359,282280554095039643588122443794),(361,828762948898046099),(362,1139544312159592629),(365,1099011913835520147),(370,837769598330101906),(371,1089971177462849682),(372,1089973376486105234),(376,183640319934470),(377,8892402629445894381713),(379,166037731803183),(380,289712427748052568062283882530),(382,517249969381996858393991276495674932789314),(385,116560246309013),(390,121508719665298),(405,11585361489697134043162),(422,247605237042488134778759692312),(433,4353868484098373582895),(434,460561150597721904065550745617),(446,6936818042713054355603),(457,20771581006080498721295233621917253666),(458,14351864157160289263626),(475,138551150198940),(476,9335151509361906786461),(477,9298001285247925452954),(495,14794739153262386675778),(501,139103590678684),(504,179225227747334),(512,13578424996242584346664),(517,128108004450454),(520,12765709907790813421594),(527,12175328519691929477130),(533,126035018114760275527311386),(537,4543811928696302139902116495745056),(542,1071985919098724522),(564,111234162421339913628229664),(566,16980533449),(576,131956429430928),(577,1008923428546740368),(579,1094507216374186137),(581,1522279351851835410),(591,1058448728716075162),(613,1504269901748723792),(619,240188176272891670371462545434),(633,123314123386407213708361757),(635,8227756816962693750816),(636,20463509710283730983232886019607547757497776668688),(640,1094498417932353582),(643,1139536064882999453),(644,139101979648157),(647,138553499295900),(648,4169450606599229636640),(653,1288059731944095769),(664,23757406307),(665,16242262243),(667,4612122900030594367530),(682,8966144562597767774408),(692,197919140020264),(694,1085498365570318481),(695,1139543212647907497),(707,37783285803524145505853482),(711,1076485117055426698),(723,13429734148749316948012),(724,2515288693821595332952751874785324),(725,60487216347536200234641856064771407915),(735,1135039063399416012),(736,1135039063399415980),(737,1080994218401956012),(738,623994626362167588914137374928),(739,76171182144862937689718954),(751,130307766091985),(759,12765696388745191374907),(761,1139544862318100653),(763,23287431242),(767,126035018231867612016033842),(769,7545972485668694524207276902219826),(782,284361177655804617240852458975203653532041354454360098),(783,1675407238955171892),(792,9335156008563756302517),(793,1135041812513849524),(795,213862998491190),(798,16376070313),(807,16242262139),(813,123315008947227889232461882),(815,72846008672351539232981047),(816,1504334781659611210),(822,211692274780995606),(825,134706416558269),(833,28455157878),(836,14351864145614343323654),(837,37783101309053563100954672),(838,163424406938721689829441093638),(839,1825580289944514897476308764278790),(840,15680047735519232196615),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,3023169),(846,1932097572630560800),(847,3547451),(848,1085498367919128657),(849,14315123789751604543522),(850,14499591230488700059682),(852,344405802840805609207295303609126832431136),(853,3350797),(855,3481873),(856,3514641),(857,3547409),(858,3350805),(859,2515266397298923036788905084207132),(861,3449113),(862,3547417),(863,303562945689673316741059450936019032350767),(865,3416349),(866,3547421),(867,3121439),(871,3514655),(872,67078128402458),(873,14647165183078376472610),(874,14794739135668052885538),(875,14499591248083033849922),(876,294664187425506681254354370614),(877,215512265932854),(878,8228094636420488282251),(879,10884029392041627942946),(882,3350823),(883,3186987),(884,3219755),(886,3350827),(887,97020687601395353067577376),(889,3481903),(891,4169432579003291918374),(893,3350833),(894,1441220604195176496),(895,1085491769976930457),(896,16980418780),(897,1292586425543950368),(898,3547447),(899,139104396075177),(900,3383611),(901,3947873480190300905498),(902,32644945066126123295170586),(904,22415990864),(905,2515266397298923014271456770277404),(906,3350845),(907,80273610948709),(912,3547457),(913,3187043),(914,34458075653734221088358466),(915,222109335699510),(916,1058448728514674830),(917,224308358955062),(918,14942313105852063088706),(919,15052993570294320398402),(920,3187015),(924,16308953269),(926,3481935),(927,3514703),(929,34458075586179676921987090),(931,1022605572334227233061384970314),(934,9335101941173535506523),(936,37783101309053563839332412),(937,2842911),(939,3514715),(942,1089951383434608754),(946,1139544311555645623),(947,4501537011730468978714),(949,3219811),(950,22416072778),(951,3285347),(958,3383659),(959,3984978645767281836079),(960,36876185542881310797348906),(965,3285357),(966,4237311749177358838688117838567301463753162818),(967,1080944184179867760),(969,71939720181062681064751242),(971,1139544862318485724),(972,702641815480746012),(973,133605831188693),(975,3416435),(976,3449203),(977,292188912363311109422581432394),(978,5132046384530882163606810090766481),(979,1053922586415644778),(982,76473450448212146441789594),(983,28992028790),(984,8929296118144344219787),(985,15101214870),(986,53332219740177),(987,1925345),(988,76473413581748347780825288),(989,837771247530205330),(990,1026919683100868776),(991,11806997166751857737760),(992,1441184320109936669),(994,25569476726),(995,1053937981860438171),(999,6789163015433339715729),(1000,623994324130717185555184304282),(1001,481935743770689565),(1002,28186722422),(1003,8633918497494601515146),(1004,28723593334),(1005,1053958323832209555),(1009,21542944886),(1010,846779544618852499),(1024,684627416971264024),(1038,4612217505313005895728),(1039,1094478076094898330),(1051,11806425144171730042905),(1053,819754099772031030),(1055,837749804301860922),(1057,80273610948698),(1059,1008886590141939808),(1061,4169450593402606714912),(1063,23287037978),(1065,43985431429146),(1067,40686628110362),(1069,1135006073687965820),(1071,157236270161942),(1074,229),(1075,8781708636061403816090),(1076,1008927826257715356),(1077,15089945614031377539106),(1078,19194404896),(1080,35365286459720864111280180),(1133,13429788191944845393964),(1134,1950108670390173718),(1135,1504264404458881094),(1136,3383583),(1137,2629919),(1138,176473763954710),(1139,549504029752164384),(1140,157783945510944),(1141,37783433390979285177008160),(1142,157783677075488),(1143,1364693503376293920),(1144,1008908577555570715),(1145,3383599),(1146,193520556769360),(1147,436899746758787098),(1148,508960090381090838),(1149,27716960374),(1150,289712427268365146958739079202),(1151,4612217496515839131680),(1152,4501537032073648996384),(1153,4501537032073380495392),(1154,176474837868586),(1155,508966138500472874),(1156,24764170358),(1157,584376615431939793531317059724),(1158,3547423),(1159,29058400282),(1160,6899631787596319154208),(1161,2821349197670928926822134589969570384572702752),(1162,37783101309046964621803567),(1163,1441214006924009504),(1164,1080949679992873053),(1165,2482463),(1166,1080949679992578107),(1167,101167351095319),(1168,15704998011),(1169,157236270161952),(1170,157236673077307),(1171,1360145915297792047),(1172,15033565217),(1173,1094477525801844870),(1174,8892402629997260824749),(1175,1085496714558021771),(1176,20334247962),(1177,157233854021657),(1178,157236672782361),(1179,837771247731761298),(1180,139104596893867),(1181,2629947),(1182,1974494),(1183,1139543212648366288),(1184,1071984269831102639),(1185,139104530088114),(1186,32988570320918),(1187,3121505),(1188,3121473),(1189,3514721),(1190,2892097),(1191,1445708812874547232),(1192,1085491220154228896),(1193,360328655341477930),(1194,3383643),(1195,13023950805777125097546),(1196,138550948356154),(1197,2842939),(1198,3416379),(1199,8264992611671437213754),(1200,707150362641645626),(1201,3121499),(1202,1134987379708313724),(1203,2028448957264014187371642338213922),(1204,1139536065151606984),(1205,1071957328440713386),(1206,176474837868582),(1207,4353683833214512398358),(1208,247615514018863101733507317766),(1209,3547439),(1210,100617260753046),(1211,3416445),(1212,8929273586948041261202),(1213,14020088509752073224252),(1214,14315123807345938333762),(1215,16980418748),(1216,589316285113278448538689577094),(1217,16980533432),(1218,133606032556210),(1219,16309330098),(1220,103366643826827),(1221,9335043396581698486440),(1222,3579082729847909646368),(1223,824241204979908742),(1224,8781708627814328426662),(1225,1062978718233223343),(1226,139104530219186),(1227,133606502391978),(1228,270242369075724320),(1229,3383631),(1230,436899746759131168),(1231,3416411),(1232,138554102481008),(1233,16980533480),(1234,2744607),(1235,19260899398),(1236,9335137999662871871633),(1237,132504440135849),(1238,16309379273),(1239,127556637876399),(1240,100617059385486),(1241,138548934582331),(1242,4612217506408557707293),(1243,1089973374874959933),(1244,133605562441875),(1245,30789547065366),(1246,123155772080155),(1247,16309330130),(1248,8781492448984833335435),(1249,216198623187435542),(1250,122060086100115),(1251,67078128402454),(1252,1876152),(1253,842274297670213779),(1254,3481969),(1255,134155654119634),(1256,138553498763357),(1257,1134986277444886544),(1258,1441182670238515217),(1259,252227970566242336),(1260,3481963),(1261,16309305557),(1262,833263249520951440),(1263,13577366650333239771233),(1264,3121515),(1265,73148793799828023897112688),(1266,1135037413930442924),(1267,102816753819802),(1268,36874451373278202670874650),(1269,136123914096138966376609638435557791252486),(1270,1080965627274182828),(1271,270242369075757088),(1272,8892402627796627038377),(1273,36874451373273804087492634),(1274,1071985919098314891),(1275,1139543212648317098),(1276,1071960626908471438),(1277,11585073225236054728730),(1278,13355929156955450859567),(1279,3416427),(1280,139102986403949),(1281,252227419803664401),(1282,132506990485670),(1283,131953073455153),(1284,131951059410991),(1285,14020088508102268911676),(1286,13577366650333239574576),(1287,1507433),(1288,1080963428250878096),(1289,851282596235452572),(1290,8412715218238558503047),(1291,623994928667400459467789942928),(1292,860217),(1293,833265998635532440),(1294,12349481129),(1295,15680281961188467228714),(1296,1013431976244543638),(1297,1085492869623087313),(1298,138554707345620),(1299,1094477526070509718),(1300,123709957972128),(1301,1094477526070542490),(1302,8412557569709464420508),(1303,16376209577),(1304,1999017),(1305,8154384215269987958920),(1306,1094498968359362743),(1307,3948017612971300880406),(1308,4501537029324802768922),(1309,531483586076565586),(1310,166038134448166),(1311,1441220603993653277),(1312,1080987620526956701),(1313,9003002016999626956948),(1314,13356005721448725102666),(1315,132507124760752),(1316,2676337179131738314102464139800869237969772571),(1317,1288079525166710806),(1318,1135007165749616694),(1319,1558304301117038621),(1320,8412526041763226640530),(1321,134702725243050),(1322,1292586425275514912),(1323,436897547735531546),(1324,133605562753237),(1325,1288061931168702486),(1326,12765709902292852490266),(1327,1661881594719895584),(1328,4169450606599229603872),(1329,3579064711049474424854),(1330,1657386792527921249),(1331,61057026490673648194666635),(1332,27918286966),(1333,68915671624570731414888598),(1334,133604757168309),(1335,4612217496515839197216),(1336,15200680133768086650940),(1337,43985162993690),(1338,72842392867292322191605792),(1339,1585381974309830688),(1340,134156593766609),(1341,8966176068551625236614),(1342,8892393620597372199057),(1343,1071986469458690252),(1344,4501537011180109119514),(1345,4501537009531177287702),(1346,16376045747),(1347,76171219038350535755956428),(1348,1657386792527863855),(1349,1562802403186180128),(1350,130307229204685),(1351,824256049930616982),(1352,15973761193),(1353,309521886338996906153726410832),(1354,1999089),(1355,130857051807913),(1356,1384601),(1357,1925342),(1358,139104530301148),(1359,11585104767475876511786),(1360,5132046387855612792625309716643985),(1361,16242196681),(1362,12765845024025636200522),(1363,226511810953248),(1364,596759034634055873851688443936),(1365,1558296054712582203),(1366,531474787768467478),(1367,86749319892392651726225440),(1368,1071986469458690123),(1369,15101296848),(1370,122060086124691),(1371,9334890271995076182185),(1372,9298244509317973385424),(1373,4169432588352093544480),(1374,8892389116998751461521),(1375,15089999657227509891106),(1376,16309428437),(1377,37783101295536165739692064),(1378,1558314197728321565),(1379,8965964399367460831366),(1380,27808651491857247890653210),(1381,549504027872935958),(1382,1657386792527724561),(1383,16980050101),(1384,549504029483728928),(1385,1949921),(1386,139102986404021),(1387,1032515441575152628765896966170),(1388,134156726722611),(1389,508947441970790417),(1390,15385688008110136590396),(1391,1139544862049927341),(1392,1139540462862180509),(1393,8412557569709464420506),(1394,176477723648032),(1395,549504029752229920),(1396,1085498366040080493),(1397,23287382086),(1398,157783945576480),(1399,270246766115504150),(1400,940872213290275484610427584563),(1401,14899789847),(1402,27808651491856697866321945),(1403,8781442908838840983698),(1404,1049460771317538966),(1405,13577366650333239771216),(1406,15101296800),(1407,24763826250),(1408,562999985160257568),(1409,1507445),(1410,4169432579003828797472),(1411,8929066404873044705419),(1412,1139543212648267957),(1414,183626025934922),(1415,309521886228293917665212891168),(1416,1441205211099496473),(1417,14898847815),(1418,1139538814132035805),(1419,133055806865606),(1420,2271899778577775211286597128749090),(1421,16175087817),(1422,76473229064746022336905369),(1423,15973761225),(1424,4353683833214512398361),(1425,133606837936329),(1426,1139544312226742453),(1427,1085498367919333552),(1428,130857051807879),(1429,15570755753),(1430,436897547735875616),(1431,2974031),(1432,133606502392029),(1433,133606502392010),(1434,139104530219221),(1435,122059079737497),(1436,5132048860107438002872193177763946),(1437,101167352062102),(1438,1499305),(1439,31737992437986521172475938),(1440,14899888329),(1441,22416023632),(1442,508966138500743242),(1443,130857051955366),(1444,14899396743),(1445,8929066404872709161106),(1446,846779546028187787),(1447,1058449279075721355),(1448,130857051168839),(1449,563014828567167008),(1450,1139539910891774106),(1451,1657393389933232205),(1452,133055806841033),(1453,16242163913),(1454,16980517077),(1455,1139543212648169673),(1456,1094477526137757862),(1457,64079857652130375701569672),(1458,4612167953617443332122),(1460,4501537032073648930848),(1461,8781695138456325701800),(1462,8929061901822569136274),(1463,16174784685),(1464,36876591366746782084366362),(1465,1135039057962598461),(1466,14899667079),(1467,16175161566),(1468,1135040162575450333),(1469,1135040163179430109),(1470,846779545893945483),(1471,104576584816600608213213258),(1472,4501537011730468913178),(1473,76473487341701395721724113),(1474,127556033904821),(1475,1441220604195176480),(1476,222108395831336),(1477,14899667097),(1478,1441220604195110944),(1479,8560307185776097435822),(1480,134155989344437),(1481,139103791669429),(1482,1044959373263708334),(1483,1139539913106481325),(1484,139102986395829),(1485,66497856833787026402918545),(1486,8929070911221921120426),(1487,1135040162306859209),(1488,4501537042520553046098),(1489,130855172120675),(1490,842273746773524627),(1492,14295687321),(1493,13356212891979453653090),(1494,14020354227078360170556),(1495,842273747780214938),(1496,1139539913106366621),(1498,13024230047098044383292),(1499,12765561280206010277917),(1500,116009685147786),(1501,2150183023526277184971203076702218),(1502,57128644878783260614418486),(1503,846779546028163211),(1504,227064050532432),(1505,37782510941179011878223904),(1506,1094505567106973866),(1507,37783101309046964621672465),(1508,100062739390518),(1509,15089733922307694616582),(1510,114859759342613975515176992),(1511,14315123789751940145186),(1512,4611951757196500664346),(1513,14942272563556993163270),(1514,1026944424931295389),(1515,8412728729587464863901),(1516,1441184319908610073),(1517,14905419600110645796898),(1518,102816485294234),(1519,139104396075216),(1520,8781442908838572466311),(1521,1058449279075868826),(1522,8892380107049778143374),(1523,1071984269831037097),(1524,302086689431369227345536303136),(1525,1071985919098437770),(1526,1094478076094660755),(1527,8117414157133615882380),(1528,70427603630808318149271692),(1529,1139531664621707437),(1530,133605830910133),(1531,96768768688297),(1532,103366643761299),(1533,157236269940765),(1534,166037463367727),(1535,1103514961828012178),(1536,122059079606410),(1537,1071952929991278631),(1538,10470252679),(1539,1008921229120831632),(1540,1135011021960126620),(1541,1071957878666297519),(1542,8966135548799832473746),(1543,16616688737389691836617105506075492358),(1544,1080994218401956011),(1545,101167352111254),(1546,4827778040735130712100415426609286),(1547,8781668101465398689926),(1548,130857051668615),(1549,125358554316999),(1550,9335151502765642449052),(1551,6862837375892594237487),(1552,11031603344631304355874),(1553,93696104969681552993083430),(1554,130857051480199),(1555,122057804398739),(1556,96723363809133159824875552),(1557,132507124908198),(1558,579424855385316572646869958762),(1559,139104530292918),(1560,202317723664401),(1561,508960090112999456),(1562,508937547372822550),(1563,1099011915513610422),(1564,1089970077414260850),(1565,837768498281513018),(1566,71939498793112749145948328),(1567,194078701699152),(1568,8781496958631842013354),(1569,8781496958631842013357),(1570,8892118868581959295122),(1571,1085464278964977830),(1572,76171219038350535755694251),(1573,102816283992218),(1574,1094505567106941094),(1576,102816753819818),(1577,1071958427885191337),(1578,76473487157030168680571050),(1579,9335124487216131694765),(1580,8781492448434943377550),(1581,9335151511563211866284),(1582,8264979100320718872634),(1583,1139543212648366256),(1584,1504261105521393734),(1585,183625623232592),(1586,4746529559774594979481672800354320),(1587,7342353631074583199818),(1588,100617260753031),(1589,1058470169796796554),(1590,129208187142310),(1591,9298172445125791449244),(1592,139104530301116),(1593,623994626140594960057253593254),(1594,1139513522210095274),(1595,138553297805468),(1596,999914578212225170),(1597,1026944424327389329),(1598,139104060121269),(1599,71939314343690258917744806),(1600,9335115476167445512380),(1601,1139540460647669941),(1602,1067475718978773158),(1603,1585329197751697440),(1604,589330187723269991831885406374),(1605,8781704123665549222057),(1606,7416311777694326096017),(1607,15101116566),(1608,16175169712),(1609,9335147001362890719400),(1610,128108340166866),(1611,139104060137653),(1612,8892357587953002447060),(1613,132506722255014),(1614,1071984269831119017),(1615,16980517033),(1616,1139544862318485692),(1617,12765696396991595765786),(1618,1085492868750647441),(1619,1139544860908757149),(1620,13355929156955920621615),(1621,130857051742377),(1622,549504032235290680),(1623,9335151513212613910701),(1624,794833976715789493584905240608),(1625,128108407193804),(1626,111612913737874),(1627,4501537032071165640729),(1628,134704335896755),(1629,131955691233424),(1630,1135035757280059467),(1631,1103483076057931942),(1632,1071953480082833547),(1633,828762946549137542),(1634,123709958094929),(1635,15772401839),(1636,101167352111257),(1637,9298244511517398925481),(1638,6936818041062713122950),(1639,1818799),(1640,1139539913106628796),(1641,1080963972637270070),(1643,6789217058629136621704),(1644,837769592356388891),(1645,73146875099735434166681735),(1646,626466575550026989830371754123),(1647,1134986279256858705),(1648,14027415690),(1649,1071985919300223180),(1650,130857656164578),(1651,15973834981),(1652,132507124932784),(1653,1974456),(1654,16376537272),(1655,101167352135855),(1656,109412398910643651826434090),(1657,8781442908837834277003),(1658,1008885488952279121),(1659,1044936280902115478),(1660,12765696396991528583194),(1661,13355992207350704070698),(1662,8781708628364822446255),(1663,8781442908838572515472),(1664,1049431082355728518),(1665,594274089419844137426158207116),(1666,101167352135833),(1667,16912441403),(1668,1139541010403442861),(1669,465521978879489530049099808910),(1670,124806650757288),(1671,8412557571359201657000),(1672,68915413320611904489603206),(1673,1135041812513841332),(1674,1089950282312196177),(1675,64877293428768),(1676,1843375),(1677,1058449279075877039),(1678,123615100178949695544115210),(1679,8412557571909225906326),(1680,1914091971019407408),(1681,68915671624569631903293594),(1682,71939757079054428111249543),(1683,564557181948514961897437888657),(1684,129758144315562),(1685,1094478076094898346),(1686,102816686727315),(1687,1094477526137757831),(1688,68915671629080378624761991),(1689,1657452763560673297),(1690,127555094233223),(1691,16980287672),(1692,13490380953),(1693,1139536065151606968),(1694,1914091971288039521),(1695,9298262511619103187123),(1696,8781492450084345192587),(1697,8781501455634198216843),(1698,76171182144862937689759914),(1699,1094477526137757871),(1700,1507497),(1701,93696104969681552993083414),(1702,132506117669015),(1703,124806986391724),(1704,6899861494274374975636),(1705,1098978376717500568),(1706,270246767189418022),(1707,810742502202212376),(1708,1053941280395296874),(1709,824254950418882710),(1710,846779546028318867),(1711,1026919682631098536),(1712,10469466139),(1713,157240632238112),(1714,72846008699392382142349480),(1715,579403090993798741592325349408),(1716,123152483745867),(1717,11585037196439035658266),(1718,1085491767225467048),(1719,1085491767225417775),(1720,1071953480082833451),(1721,128655343706227),(1722,47521929253697026383545095085501972486),(1723,1008905284121591904),(1724,837755298705260571),(1725,12323478983612450865206),(1726,123154966257689),(1727,3357573160184586780704),(1728,8412526040113757683728),(1729,1288061932712206361),(1730,1441214007192444960),(1731,175925887426585),(1732,68915671629080378624622727),(1733,197919140020263),(1734,94018513068170),(1735,101716973510795),(1736,1099011913835569335),(1737,122059885011091),(1738,1067475719515660461),(1739,8744693534779314937998),(1740,1292601818639646749),(1741,5111721881337825933207185560600721),(1742,6936696433977169379421),(1743,123157651259488),(1744,3948013091778749390880),(1745,122408351372412926619615298),(1746,13356212891979453653066),(1747,6863017558368784269427),(1748,123315045737123898500644930),(1749,846779546430816403),(1750,37783101309056310470631456),(1751,8375664068916520566918),(1752,20771215915288153484462596383238602758),(1753,224305204486150),(1754,21763284487978060213207046),(1755,6604497381671714619434),(1756,2028404386283927211470834052063238),(1757,8412728729584243286161),(1758,1094507215904841937),(1759,1855545175393927200),(1760,1071953480082866215),(1761,842268248611438731),(1762,8966203112692330659985),(1763,562982392370036765),(1764,37782510941179011878092822),(1765,3579082725449594699808),(1766,626470506440711303673425535133),(1767,1292591923102179357),(1768,2535548817784198423396314847182882),(1769,9335079425928473149594),(1770,139104396075184),(1771,16174620825),(1772,76473598022165837844316305),(1773,139104530170044),(1774,6491148536389833848059906689859610),(1775,9335137999663945818288),(1777,16175169617),(1778,16174129233),(1779,1103507265045233832),(1780,1085491220153893009),(1781,950361788171845811),(1782,1139543212648169648),(1783,12483518599),(1784,133056477839526),(1785,157783140196394),(1786,1032536902406527520764768780347),(1787,1558304301117038651),(1788,30226429389155004641198104),(1789,1071985917487882413),(1790,72846562308897768608211089),(1791,76471494575357098056867872),(1792,8707655931444491026493),(1793,73146875104243433854066857),(1794,1013431976714248337),(1795,15704498299),(1796,16241369211),(1797,68915671624575129729958038),(1798,66497856896844568011686036),(1799,130304678666394),(1800,710651031360953757292124667930),(1801,21542207514),(1802,8597002492448422625334),(1803,14020088509750865256508),(1804,27716616262),(1805,1094505567106998442),(1806,626449951823766004662023643281),(1807,125358554284109),(1808,9298230978723720429680),(1809,128105319366710),(1810,131951059804241),(1811,66498483964537087903039633),(1812,16913416315),(1813,76472675437228434505547921),(1814,130855172645030),(1815,995398333932773533),(1816,1135007169910759478),(1817,9298262516566905512115),(1818,133055739568312),(1819,1085498366040023185),(1820,8781492448434943303822),(1822,4501537040867594199072),(1823,39216688520812842345942549993742360716),(1824,9334894769546583826523),(1825,16376045721),(1826,16980025497),(1827,139101912621209),(1828,761192459732680849),(1830,8412526040113757782171),(1831,4390581824961424777248),(1832,76472970648195005167239307),(1833,9335061411529963667552),(1834,4390577321361797406752),(1835,535958595448463392),(1836,238050374582301),(1837,531487984055484445),(1838,535981685662416943),(1840,8633923006042299809964),(1841,71335294353921087464898728),(1842,270241818984316945),(1844,23690084422),(1845,134702188167317),(1846,27716223002),(1847,13466420430076284846086),(1849,131951865233435),(1850,4169401060403506962464),(1851,1085470326144581777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563735,get4 s2563735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15dc4d08e451ac9 0x1a142f385e91c1e 0x2d9e26684509617 0x2c2c5244ba796d2) (w 0xe0c1c08129052a 0x216a524c12901ca 0x216e6e988350752 0x18fc092830f0456)) (q (w 0xe2465683410c86 0x4a45d384571492 0x1cfc072817917f6 0x64c3ec89c70d9e) (w 0x2ece036829d10ca 0x137c20c8aa51c1d 0x376c63888cf18b6 0x235c46a8b1d0c42))) (q (q (w 0x26842bb898a954b 0x11442d78cbc963b 0xd6c22b8d651316 0x190c2f485e506b2) (w 0x2aba58ec685163a 0x18d45528b1d09be 0x1b3439e86c9133e 0x28c42f9883a989f)) (q (w 0x2c743378c9099ab 0x22144408e4519aa 0x313e366873d189e 0x2c2c58e84570089) (w 0x267c39f894b154a 0xc8c14286f10dea 0xe0c116806d0c6a 0x2a966eb8d64808b)))) (q (q (q (w 0x335431082e71c3a 0x22043f388211c8a 0x4a41c08045110a 0x5ec0bc8bfb01ca) (w 0x324446a4045989e 0x18d44d089830ce2 0x22141d58e149617 0x190c31f830f1616)) (q (w 0x2fec094885a9617 0xf1438c88e102f2 0x2c2c1a0835906b6 0x1afc5d980450712) (w 0xa54432819309f2 0x47414c829b053a 0x22aa022c06d0032 0x1143248e09090e))) (q (q (w 0x6408e829d115a 0x377c28344f980da 0x219434289131316 0xeac7268dd28d7f) (w 0x33ac1ad86bf075a 0x1fb427c88b11c8a 0xa544328193115a 0x6408e829b053a)) (q (w 0x30bc46744f980da 0x216e46b88d50d7f 0x192c714848711a5 0x16b461644878caa) (w 0x2ce426f8c710d52 0x1b44328193163a 0x3352354c6cd0e7a 0x357a489c8830c42))))) (q (q (q (q (w 0xe0c6758e4106b6 0x244c35481790252 0x64c1c484871c8a 0x1b414e829510ca) (w 0x1aa632886550c96 0x29223a6c74d0c85 0x4a42678dd314ee 0x23844a5817b02f2)) (q (w 0xd6c1e287190e3e 0x1aa4243874d0682 0x192c32a865110b6 0x47414e804509f2) (w 0x1b443281930032 0xb7c2568978808b 0x272c321863f0242 0x3ec1ab833d0672))) (q (q (w 0x1a32022c019008a 0x37343d2411d8046 0xd4c3e744878d0a 0x1a3629a8c1889f3) (w 0xa0c09d81370239 0x1c6447088f302f2 0x35d208ec3c7128a 0x271c1b186cf01de)) (q (w 0xd8e1c581930fb2 0xa5414e865f1159 0x209c04383631cba 0x22240c9806d071e) (w 0xd8e44c8841114e 0xa5414d865f0fd9 0x190c1a08cad1cba 0xd8c27b88ad0ad6)))) (q (q (q (w 0x22c21b1c19300da 0x194c32688af185e 0x222443b83631242 0x169c33243638346) (w 0x1c1c55045a7873e 0x169c44b8e450cbf 0x127424b8a3b1122 0x25f43c384e11202)) (q (w 0x11743f483951126 0x4ec22b846108b2 0x2234219887306ca 0x5e45d3883d110e) (w 0x1b3c39f87c31246 0x64c3ec88fb138e 0xe3c3ef436590ca 0x169e0c987e9010e))) (q (q (w 0x219444a8dc51125 0x235c6e288d88d53 0xa6c2d386a90722 0x397431a8295053a) (w 0x21ca383c86500da 0x1afa383c707149a 0x137c2cd8aaf13fa 0x1b244ff8ddb18e2)) (q (w 0x32442dc8aa48d7f 0x1aa449186bf11aa 0xa5414e829b0b4e 0x64c0368e5d0c6a) (w 0x169e3838e450712 0x37fc141820f0589 0x2af429946bf853a 0x388c54c86ff1076)))))) (q (q (q (q (q (w 0x39144408cd50c42 0x1bfc41c86be8dff 0x1b340a886f3010e 0x4f4491838d0716) (w 0xd9438385a710e6 0x1141b181930206 0x2f3a043c38900da 0x21cc09d8343072a)) (q (w 0x5e441e8887111a 0x239c65686cf1246 0x5460c987d9138e 0x37721b2c6a90fd1) (w 0x1b24470895d0e32 0xd9409e89230b4f 0x397431a82950536 0xb121b2c19300da))) (q (q (w 0x1c641b783c505da 0xa6436488e112ba 0x47409e8923052e 0xb1641c887510e6) (w 0x64c03684f706c9 0x40c0438151058a 0x1b402283630326 0x16cc1d88c70810f)) (q (w 0x39145188c3b02a3 0x10cc44a88970c42 0x248432c864b0ca2 0x68c04342c58326) (w 0x1140368363058a 0x21e34289a8808b 0xb161d483a51aed 0x2cea176c2451aed)))) (q (q (q (w 0x1a14179436386a6 0x50c0a0884685e7 0xf0417b838286cb 0x16cc6bb42f78712) (w 0x260c638835906b6 0x13de1648d768867 0x1aa63ec86cf02f9 0xa6c45c8dc50fdd)) (q (w 0x1afe45a8295053a 0x26ec1c483231aa9 0x1bfe4888e4f014a 0x5f41ca841b05e1) (w 0x2afc35181290e6a 0xbc61cd839f05ee 0x2f4c33385a503ad 0x15ac0be86171172))) (q (q (w 0xd0c18c86430c7e 0x7b417883c30682 0x25cc3e1828303de 0x23ec367873f0e42) (w 0x211445987d90f5e 0x1bfc45e88a51136 0xc8c0be41ef90f2 0x24341c182830252)) (q (w 0x241c3ce822d12e6 0xfd425e42f18bb2 0xdfc1b28d8d05ef 0x181c30283811312) (w 0x2a64342863b16d6 0x265c5fa82ec8b4b 0x166c2ce88b70a6a 0x159c2b588b905e2))))) (q (q (q (q (w 0x18d445d806d0b4a 0x2a6416288791532 0x1bfc0c2882903de 0x11445e887900da) (w 0x18d435f88ba83df 0x1cfc6b48660858b 0x2af427b42ed8fb2 0x22dc2b58a99152a)) (q (w 0x22e43f782c505da 0x7bc14a829d0536 0x7be022887900da 0x12f2176c9111115) (w 0x1c4c17582e70c16 0xc642b283c304b2 0xd940be80f907ea 0xe0c5fc837f0252))) (q (q (w 0xa0c11681eb03da 0x1b3c39089730502 0x22cc34287d90f5e 0x257c43c888b108a) (w 0x197417681851052 0xbb62b8850683db 0x394c4c582f18c76 0x61454c86211052)) (q (w 0x7b431a86ff1176 0x7b643c888b116a 0x391472984871aed 0x22e43f788b51bae) (w 0x7b414a829d0536 0x114445806d03de 0x347c28483ec83db 0x20a41a08ba91a72)))) (q (q (q (w 0x55c1c48bfb014a 0x226c4228103023a 0xc4c03688a5116a 0xd5c6cf411d81f6) (w 0x35dc2848e4682af 0x20a407d8e4509f2 0x31408e81851252 0x6402281ed1116)) (q (w 0x31414e8156818b 0x31602281ed00da 0x28c41a08e530149 0x1652052c6211306) (w 0x142412285b3084a 0x8a464e411d8d0a 0x257c21941578d0a 0x1b405281851052))) (q (q (w 0x22ec32588bd1116 0x31432a88b70ca2 0x49a052c045114a 0x12411482e3061a) (w 0x189c72986110f2e 0x2c9c1f68c81091a 0x16b462f80871bda 0xa7414d88b90fde)) (q (w 0x29445a8685052a 0x195445e88bb116e 0x222c062864b0ca2 0x114452806d0032) (w 0x29671f816c810f 0x2145998b310872 0xb246bb83ed0b6a 0x26b461b8a9913b6))))))) (q (q (q (q (q (q (w 0x1d9a062c535116a 0x23aa0f6c6350596 0x185c0c28d171c9e 0x31461b882913a2) (w 0x21e40f688bb0a6a 0x22dc32c835f0032 0x4f445e83910e16 0x11403688a5010e)) (q (w 0x3161af81a28033 0xfb41da82670879 0x14d461b89db0592 0x640f688bb135a) (w 0x1c2c45b80c510f2 0xd7c03688b50d0a 0xe44452813d0cb2 0x660438045117a))) (q (q (w 0x2e043b380ef13d5 0x22cc16286a9018b 0xa5c1c8889b108a 0x68c43c41ef8532) (w 0x22f400c81ef061b 0x4f432c835f00da 0x6602288a5010e 0x22dc2cd8d690efd)) (q (w 0xa0a0f7cc2f18e2 0x1a7c3d08235045e 0x1ebc3ea8a8112e6 0x7bc45d86350596) (w 0x1974452813d0cb2 0x30bc45d41ef90f2 0x1c2c45b887903da 0x4f432c81ef0712)))) (q (q (q (w 0xd7c03681a3114a 0x6600c8045010e 0x248c0be83c10189 0x4f432c87d90d9e) (w 0x22cc1628299052e 0xd7c186889b108a 0x21c00c806d114a 0x1a145f54019808a)) (q (w 0x21e312863e808b 0x381c458865511a5 0x233c32a88ac818b 0x235c32588ac8347) (w 0x8be4a68c8683df 0x5400880170f31 0xc361ad863c858b 0xf0e1d883af1875))) (q (q (w 0x5400880170f1d 0x230c44f89668867 0x1394455448790a2 0x9cc0b444f791a6) (w 0x34c49b45a5876a 0x33b2330c60d0c1e 0x1a1462b46a98c4a 0x1bfe53d843c8d7f)) (q (w 0x293a383c235153d 0x2cbc522470b89ce 0x1dfe4b186648e9b 0x1d723c3c2651abd) (w 0x4400a80170c6a 0x2e645ce47999076 0x1f3e72c87588f4b 0x2b6a42dc70b030e))))) (q (q (q (q (w 0x2fea45ac4190262 0x2242483c4e70e06 0x192444b49118c9a 0x8d446749138cae) (w 0x1e74506494d9126 0x259e3e78ac492bf 0x7b24bccc1f1125 0xfbc63641ed8ca6)) (q (w 0x256668389589317 0x26a6329864d11b1 0x26a444b86471129 0x1146728d5e8c8f) (w 0xd8a4d4cd0d0d0a 0x26240a2436381f6 0x68440a49cb8702 0x194432c889493d7))) (q (q (w 0x222432988ae93fb 0x194440b49fd93fa 0x1a145484a499016 0x540088842949b) (w 0x61c3fe4a7b802e 0x23142194a9f831a 0x2a8632a8ca28867 0x41a53dc8a914f5)) (q (w 0x2b3a083c90d0d66 0x1fcc6c04aa586a2 0x2f141358b328fe7 0x2b6e5fd8834955f) (w 0x2c2e0c8818d0fb9 0x22b43f6829f0505 0x20540cb8830963b 0x2ce629a8890832f)))) (q (q (q (w 0x59c0b684ab01c1 0x244648989108957 0x2cee46786571125 0x2446489891111a5) (w 0x12e2489c4611205 0x4f44584b6b8a9e 0x4f43f44b81912e 0x3f407f81c2974f)) (q (w 0x2ece23088d49753 0x22b25f5c4630ff1 0x234a60cc8931246 0x166260fc897046a) (w 0x446884c2d849a 0x31744444c37802a 0x315e0988888989f 0x3cc1694c9d9046))) (q (q (w 0xb4e3c885dc81e7 0x328e52d8a4b104d 0xb12656c9310501 0x282c45642c5905a) (w 0x16fc2218d9699ab 0x103c02845bf8b82 0x3402672c0ad0166 0x173c5e24ced8456)) (q (w 0x34060a18dc2978b 0xf0a557c5cf155d 0x174c4a043c3875a 0x308e31a8c229283) (w 0x1e022b6c5cb0ad9 0xd4467b47818caa 0x341e31a8d4a99ef 0x31fa605c5d31815)))))) (q (q (q (q (q (w 0x340408e4c7f8d0a 0xf961f28b9e823b 0x2c6259fc53b167d 0x14f42d44b198a7a) (w 0x2e7e0d28dba8b53 0x2ada3d6c1e50f59 0x63c5014ab786aa 0x1c1e32a87069407)) (q (w 0x371a45ac1831169 0x72c2004d11830e 0x352e0f28dfc8803 0x2aa2083c189020d) (w 0x14d43064aa98c9a 0x34962e88d249aab 0x352a55bc1df156d 0x61c4834d4b856a))) (q (q (w 0x241e2e58aa8830f 0x120a554c46308a1 0x139c3ef448387c6 0x9ac6af4d658fda) (w 0x360613282509aeb 0x201a6c6c59d116d 0x1fd26cbc8170ca6 0x367e11a894d053e)) (q (w 0x208a6e1c1331069 0x202a6e2c88909de 0x2fea6e3c7ed0312 0x1fe445788330306) (w 0x37760c088309b9b 0x26422e3c2750b8d 0x7026efc1f70ba2 0x2c1664de185ba)))) (q (q (q (w 0x37766ee8814859b 0x2bca0c0c1811051 0x2b645db4af387de 0x2b66384895506de) (w 0x31ea5dbc1df1c05 0x2d041f64a219442 0x37f66608ba89683 0x37fe4448bfb1045)) (q (w 0xb3c370800303e9 0x32a2001c1b90d4a 0x83400185390a7a 0x35ac142825d05de) (w 0x1bcc11a89270e0e 0x1b24366895d13fe 0x1f42264003827a 0x1a96644828c859f))) (q (q (w 0x195e4458657116d 0x357a001c0031245 0x58405846e1847a 0x6844034161816a) (w 0xcfc0698b6c9913 0xe0c1d58cdc9953 0x35ac1218cdc9ad7 0x8b41c489ee99bb)) (q (w 0x6fa6b5c3870702 0x380e1c1838105ba 0x5a52fca5f0bb9 0x141c715816b075e) (w 0x381e06c80490096 0x2e9270ac48d0c21 0xeb47014e1d81fa 0x224c32c88ac9c57))))) (q (q (q (q (w 0x38fe256816e9c77 0x47a3f1c7e313a9 0x7dc1464e418362 0x380a723c5cd0562) (w 0x1342094bbf977e 0x34430a404d8af2 0x1e6c28540cf819e 0x25741c88df48af3)) (q (w 0xa4c11086e09c97 0x16d469446e18522 0x189c70a4e5d848a 0x397e1f2847e8c4f) (w 0x178e2a185450bc5 0x25b219dc3030675 0x35c24b6c917053a 0x67440a4d71852a))) (q (q (w 0xe845054e678fee 0x28c450d860e9ce3 0x30c44404a1b8c7e 0x39c444b4e798fce) (w 0x39ee41188911126 0x15ac64d821b1995 0xd743214c9b9ada 0x2a54548856b0c5e)) (q (w 0x2f542944e7d8b96 0x3a0646283ec9cff 0x3a0e40381951045 0x3a164698aa11161) (w 0x108a6e1cdc31161 0x33544554e878876 0x267c74284d919ab 0x178c55c4e8992ee)))) (q (q (q (w 0x1d1410986d49d17 0x2e345e682570a7e 0xf1433484990916 0xdc01984be84af) (w 0x238449188aa8dab 0x2f44746c719046a 0x30412b4bd1878e 0x63c0c287de8183)) (q (w 0x17142ba8bd484af 0x2f522e2c5250bc6 0xd1c4dd4e8f90ca 0x1fa41538e9181d6) (w 0x5fc0d381a9100e 0x10642fb8aa09d27 0x288c45488c1027a 0x17142954e9588ae))) (q (q (w 0x171627f84df1d2a 0x119474bcaff1419 0x20346b48af49d33 0x203257ac879116e) (w 0x28da585cb0b1afa 0x64c45b4d7d81d6 0x2aac4b18a0a9d37 0x229445b8d690722)) (q (w 0x25545504e9d9172 0x106409e8ac89d3f 0x3a8e0c288269d43 0x2b22752c18b0ff9) (w 0x1064753c133072e 0x3aae0d088129d53 0x230c24c85a111f9 0x385c335821310a2)))))))) (q (q (q (q (q (q (q (w 0xe445e68b871416 0x1c8420c84d5042a 0x25dc3af89550ed2 0x335210ac51f0ec2) (w 0x37dc45644998722 0x39ec4b18ac49bef 0x39ee44b88911046 0x14d4223879b0a25)) (q (w 0x8d47544ead9662 0x3a8611a8ea09d53 0x359c49182c31c21 0x4f4750882f030a) (w 0x3a5455c4d678722 0x3ab426f88651582 0x248c3a98aaa9c23 0xa6c5e84ea18832))) (q (q (w 0x3a843fa813d0722 0x8d41c88e6497a3 0x2f465e888ab0fda 0x307c3fd829b1afd) (w 0x5fc0d48bd11162 0x3a542e6852b00da 0x14541af84df0b8a 0x3ac47245c589fe)) (q (w 0x150467148e59b0e 0xcae1958ad697a3 0x17245e88b2317a9 0x171670885030b8a) (w 0x2c8e3f682351cc9 0x2a825e8c6251529 0x2b042854ce38ea6 0x17147458e118882)))) (q (q (q (w 0x64c4524e8b8b96 0x14d422385789d2b 0x1c2419545799662 0x23da195c7190e36) (w 0xd045d648f788c6 0xadc15a8a7a975b 0x17142bc8e8a9d43 0x21947088ab88b8b)) (q (w 0x2cae2bb8b2a9c23 0x31825a0c9bf1681 0x1f0c25c899b07de 0x11843a88a0b090a) (w 0x2194659863a9d17 0x2f52757c4ff0a06 0x26b475685790a8a 0x333c0364eb19662))) (q (q (w 0x137c7568d671d67 0x359e28a835f12b2 0x190c2ae85d3171d 0x2d042b883f30c0a) (w 0x3ad62818eaf17aa 0x21946b38eb789fe 0x3041b74d678a2a 0x1d8434f8e8906e2)) (q (w 0xd7c4ac8c870ed2 0x1d0a060cc87128e 0x13542908e8988ba 0x1c6438f89551296) (w 0x2f3410988fc9d73 0x127475c8b87171a 0x167c2d08419042a 0x3a222cfc66b0cd2))))) (q (q (q (q (w 0x1354290849708b2 0x1f0c3e589551296 0x85620c82150b3e 0x85434f80bd06dd) (w 0x64c3ac86c91496 0x230c6fb813d1c96 0x3a2c05ec5ed10a2 0x64c19580c0842b)) (q (w 0x17b442688cf027a 0x2e8a060c35f12b2 0x31842c289df07de 0x1f244cd877d139a) (w 0x282c2ce84610f86 0x1a1405e832b8832 0xe4474e80c1042a 0x256426f8d670af2))) (q (q (w 0x1eea05ec5c506be 0x1dfc55040c18196 0x23c03742158b3a 0x16861ab8d048b3f) (w 0x1dfe50589631541 0x1eee364895d1be9 0x1f26220844917e1 0x23f631d854b0c19)) (q (w 0x6ac43b8d831015 0xa9c03687ed1816 0x2e341a08295053a 0x12e24b1c17f170e) (w 0x145452c4ba391fa 0x1c84486896294b3 0x3ab463784990f9a 0x3ad445684df104e)))) (q (q (q (w 0x22a42e2851514b2 0x64c6434963817a 0x15e424c87cb1296 0x22b426f8963114a) (w 0x5f205ec0bd0b8a 0x258e101833f01ca 0x29641e2817f18dd 0xb0c4b18885062e)) (q (w 0x29a460f836f00da 0x2b24390890d0d3e 0x3a1420c8759133e 0x3ab46e189b311a6) (w 0x22c41af895909be 0x174c58f4963817a 0x258a564c643171e 0x233605e88cd1d6e))) (q (q (w 0x258e0c98a8b1555 0x15e423088d30832 0x137c4668579917a 0x171405e88d71162) (w 0x233428a8578919b 0x2f446b88b109be 0x61475240bd8b8a 0x17166c688b88af3)) (q (w 0x22b2466c29d1159 0x10645224b8f88c2 0x359e49188a497e3 0x360e23a81ab0a55) (w 0x20a26c6ceab116d 0x18526e1c193030a 0x37d625d8c0d0196 0x15726fbc2b30ad9)))))) (q (q (q (q (q (w 0x15042a189bf0962 0x3d408f49bf8d0a 0x17245934e8981b2 0x2cd42864b278b5a) (w 0x2cc65988535088e 0x17ba434c3e110d1 0x370c1e24e9d8cb2 0x4cc1c78ad90e32)) (q (w 0x1884099c8a51052 0x2c5256cc35f1242 0x3a96310863b10ca 0x333c3e4859f03b1) (w 0x11240d7835d16ea 0x38946b081748b3f 0x39408c8117016e 0x24dc4ca854b097e))) (q (q (w 0x9b449c859f06ae 0x110422483070766 0x1244251850d183a 0x3a1c518856b1746) (w 0x18ec4c1834115b2 0x3a940a384df0c42 0x3a946e1835f017a 0x18ec43282ed017a)) (q (w 0x46654d80bd0c42 0x167e25980c11285 0x9b449c828d0031 0x307418383b306ba) (w 0x15342a584bd0946 0x198628a86850cc2 0xf1247ec8fd0979 0x389429087690e42)))) (q (q (q (w 0xe241d9826d0f92 0x23f4251850d183a 0x198439c8357035e 0x18ec26f856b0266) (w 0x167c1a086211462 0x370c1af89211306 0x1a6c53241338a2a 0xbb4099459f922e)) (q (w 0x2f4310863b10ca 0x145459841338232 0x1f264aa8dbe8cc3 0x46409982ed0cc1) (w 0x2f431088650c76 0x234c6e78ada817b 0xa7c1694119906a 0x2c743f688f308ca))) (q (q (w 0x36646ff4133915a 0xa7e44488971046 0x135420c8091105d 0x2b045118ab88123) (w 0x18ea169c50f10ca 0x185c3fa88cf1a66 0x273426a86690832 0x1c6c38e895512ee)) (q (w 0xbb61d083c70e32 0xf1c5d18add0e35 0xbb617683a1090a 0x20c43ef84191d31) (w 0x46450482ed105e 0x20541a3888085db 0x24de1d08d85147e 0x19a424286171745))))) (q (q (q (q (w 0x1c6c4aa89770122 0x2461d089370e32 0x1ff407583471869 0x46404888211062) (w 0x28cc1368d2a8123 0x514726806300d2 0x26e45ba83bb00a2 0x24459e873905be)) (q (w 0x140473d82ed0356 0x31dc05e84df199e 0xb4c06288650a2a 0x143c52c851302fe) (w 0x4664a48d848123 0x333c1d08e710a02 0x22c441388ab115a 0x145463b84df0122))) (q (q (w 0x2460bf82d30a1e 0xb4e4678e7316c9 0x145452c809118dd 0x1ef2048cead0a1e) (w 0x2672176c2d9047a 0x364c63c450188c6 0x144e2e58cca8a1f 0x2d2249bcb4d158d)) (q (w 0xbb41c0494981f2 0x8145f042ed8706 0x5040df8af6933b 0x172c5694a338286) (w 0x2ae6671817894b3 0x319a563c92b0fad 0x2b4e25d84bf090a 0x2b6610380ff144d)))) (q (q (q (w 0x207c0348141037d 0x29647084adb9a56 0x2c764d2893495bb 0x24dc5b2c1410385) (w 0x11844674be1969a 0x15c41f98ac898cf 0x2d04432860517aa 0x145427f85031d5e)) (q (w 0x321c1e08a0c8a07 0x1e0c3be894b0f22 0x3a7c3c843c188c2 0x21ac11c8a0d00aa) (w 0x16240f487730dda 0xe7c1cd83c1148a 0x1064195859d08c2 0x223444b88931116))) (q (q (w 0x174c13d883d1122 0x2fc44f08a0a8b13 0x278645e88b71172 0x2b261ad8049024d) (w 0x15cc149823d1a19 0x81425e85630066 0x70a5a0c5d307ea 0x314c25b824701aa)) (q (w 0x28c432185630c0e 0xea468681f90ae6 0x2d045f0815d02ca 0x321a5a0c5d314da) (w 0x1e0445b88cf1b1a 0x34344aa83590ebe 0x4a4116823d09b2 0x2f86297838106fe))))))) (q (q (q (q (q (q (w 0x2f841d283a91a19 0x182c3028a310c7e 0x140c26f8b41090a 0x174c0fc8e2c9683) (w 0x16245a08cce97c3 0x2d0626f85ed0a06 0x174c1fa82050ac9 0x5040df837e98df)) (q (w 0x2d3449b8c779256 0x32ae2e98caa926f 0x24dc0ae83a915c6 0x2fd428583e918de) (w 0x137c2c48b410f36 0x2b7406280bd0bda 0x1a2a2c4c0910a06 0x2fc414e84610782))) (q (q (w 0x225c449888b00da 0x9441c243c19122 0x2a6463c80130282 0x36bc0b34ae39a1a) (w 0xd7408b811301ea 0x142c2248ae303ba 0x2e8c32184a90c0e 0xec25c8adb0a96)) (q (w 0x14bc1e08a6d0976 0x2b7404885030b12 0x2d92571c4df017a 0x10646334b418286) (w 0x12fa5b2c45508a6 0x18fc2a58d0d1b1e 0xe14121863b1462 0x243a633cb410386)))) (q (q (q (w 0x136405787591252 0x243e26f812902b2 0x28c431f81e306b9 0x243c1c282511997) (w 0x2d2436a80f9005a 0x171445e4ce3801a 0x319c56c8ce29a67 0x181428584410892)) (q (w 0x121424884a30c16 0x14bc1e080c515c6 0x2b7404885030b12 0x23f2571c4df017a) (w 0xe04080860b0c0e 0x319e56d8b4117da 0x8b450489291959 0x110422480af0252))) (q (q (w 0x142c71787d706fe 0xd7431f84a90c0e 0xcc01c85630ae6 0x1a1453684bd005a) (w 0xf0456c83f5001a 0x6403680bd0a5e 0x332c7304ce389be 0x64671860b0c0a)) (q (w 0x2f429783c115b2 0x2b8c00c8c6709be 0x140c2c4852f0782 0x137c05e8add0122) (w 0x143c00987d695c7 0x7f419b4c6798f2 0x35aa665c2df1a9e 0xe1c02f81931412))))) (q (q (q (q (w 0x27b411389e10fae 0x15cc51886430c0e 0x2f429783c100da 0x58c0ae838909be) (w 0x2b8c1d483a51a1a 0x244281852f0782 0x162426f80bd15ba 0x322400c87468783)) (q (w 0x167450681550f22 0x1b420c829d08c2 0x224444b88931116 0x46608c8a0a8e8f) (w 0x31da4f0cad915b5 0x182450d4adb8286 0x2a6463bcc7915c7 0xe0c49582431abe))) (q (q (w 0xfa456d8bed0702 0x137c281874717ea 0x243c57183809913 0x1b5424280f9005a) (w 0x1104644803b1692 0x137c28187470892 0x137c281874713c2 0x24a45648c66805b)) (q (w 0x35dc3a88119090a 0x1b445e88b71172 0x1fd474587fa8233 0x1947328d030fee) (w 0x2b2404746d5845a 0x4c1c3806f18ee 0x340c49486d48ea3 0x2b1c00a875100ca)))) (q (q (q (w 0xe240368bf50232 0x2cf400a41198752 0xea45fa8119158e 0x30042b985608233) (w 0x46400683f50022 0x5740b283a902c6 0x112422083e9005a 0x137c281874717ea)) (q (w 0x4666808014805b 0x1f5a0b1cadb158d 0x12f42428609121e 0x159450d8039005e) (w 0x1d1c1fa8ad9184a 0x5740b1456189be 0x293408c8561158e 0xfa401686850032))) (q (q (w 0x1d1c5fa84490882 0x2052016c4df0a06 0x142a0aec8811266 0x16241e0879b005a) (w 0x31404880bd0a06 0x321a016cadd1d0e 0x64c01841639296 0x8142b1856714ca)) (q (w 0xc62e9893707ea 0x1df4146852f1755 0x1f0c14a81f91956 0xea466a868b14f6) (w 0x174c0188389074a 0x22b423088ab0b3a 0x218c0c981548063 0x167428188a50062)))))) (q (q (q (q (q (w 0x22c444488ab115a 0x24405e84df005a 0x1402016cadd018a 0x91c0df40318322) (w 0xa541c48c408123 0x10ec4c943c1878a 0xd1c73a43e9888e 0x28c46a944498342)) (q (w 0x140625184a914da 0xb2281c29d0501 0x1586752802d9d62 0x1d7c6438a951125) (w 0x208c0cd870b12aa 0x1884445888909be 0x223c016862105e2 0x66e05e88910ac2))) (q (q (w 0x23e464380e5187d 0x30bc0cd42f188c2 0xa9c4dd4561805a 0xf061e083c88b13) (w 0x1e12345c19310f1 0x195440546d5921a 0x22d43f747479026 0x229441488b71172)) (q (w 0x1f5e3108a308ea3 0x20ec21984491aad 0x1f5c1d583a71ca6 0x143433a8441049e) (w 0x158426f8501183a 0x1b40168ea50c42 0xeac6494449999e 0xd645d184a3183a)))) (q (q (q (w 0x112443289831462 0xb431085611d4a 0xeac5188a2c8893 0x18842808c1d074e) (w 0x3102280c51507d6 0xeac11e8c7104e2 0x391400c8a31145a 0x1a1428a83eb0a02)) (q (w 0xb431085610892 0x11260a1816687d7 0xeb44bf846d0a0d 0xfae016856107d6) (w 0x195420c85f709a9 0x207c0348d2a8a03 0x17de4718d848ac3 0x3a0c44980e51869))) (q (q (w 0xd041ab85750816 0x18844b489830c76 0x1b405e8b31111e 0xb41f5819b198e) (w 0x28bc39c8c3a8817 0x223c31081510a0e 0x544330840a82a3 0xb41f580bd0336)) (q (w 0xeac6658d0c817b 0x2b640e18561074e 0x18846c884910eca 0xb601683eb017a) (w 0x5fc295847904ad 0x54623c87f8817b 0x6fa0cdcb5b17a9 0xfae19f8c6901fa))))) (q (q (q (q (w 0xcfc1a082c313d1 0xce2205c2031826 0x19867058d0f18a2 0x19840fb8c530679) (w 0xcc14947658d0a 0x218e16e83350382 0x243e3428d430db9 0x1d5e56287570fb1)) (q (w 0x32424f0cb5d11b1 0x13bc7534a1b8b5e 0x2b1e3118a30945f 0x222444887d31045) (w 0x1b244cf84d88fa7 0x5dc5258d789593 0x176c1318b3e95b7 0x4c44574add8bba))) (q (q (w 0xa74377891695c7 0x64c72789ba8ddf 0x12941f68a291176 0x153c25f84b901ca) (w 0x1a1431f86430ae2 0x23542e9886f053a 0x20ca598c8c90b96 0x22ec3fc8ba3973e)) (q (w 0x1bbc0c9818f030a 0x21bc2e588d50d0a 0x2cc41a088c90ba6 0xa7472786ee9663) (w 0x21bc598817f0ddf 0x2cc62e585d311aa 0x22ec5d5c5150a55 0x30ee486817a986b)))) (q (q (q (w 0x30c4582879d063a 0x5fc3fc8d15054e 0x5da61fcceb11aa 0x1c8448683c7029e) (w 0x29c582879d063a 0x22ba633c4610bba 0xe843344c6989ce 0xc740bd4c778d02)) (q (w 0x26dc11e82789913 0x20c64483c50712 0x18ac31683ed0f32 0x175c2cd8c7711b2) (w 0x1c8448689cd12ee 0x321c3b487630ec2 0x1184633829518d2 0x6940d588331176))) (q (q (w 0x2a640bf88c9187e 0x18fc30b8ceb11aa 0xc4c32185710ace 0x169e34085a6987f) (w 0x296c190831d13d1 0x20cc4db812f0b4e 0x22ba4dbc8950d02 0x8f41c14a5b9246)) (q (w 0x4a452d88950752 0x126c6fc4a5b82f2 0x23d429083f9085a 0x1cf43af845308a2) (w 0x2fac52d86cd11c2 0x231c0d381a51176 0x296e0bf81031142 0x22ec4e88c8711a9))))))))) (q (q (q (q (q (q (q (q (w 0x333c5ce851516de 0x1c7c4a5823d18aa 0x2cc44db823d0782 0x23241898a990f32) (w 0xd643cc8a5b18cf 0x5fc4648c3f0682 0x395252dc3131532 0x1e642d78c91052a)) (q (w 0x35b418583410a66 0x1bbc46a8a9519d6 0x232454c8a5b10de 0x114a52dc17f0626) (w 0xc2c6894c3f95e6 0x22ba634ca9519d6 0x39a42908c7789ca 0x31a446a846107de))) (q (q (w 0x322625d84bf0cba 0x18ca665c3110c7d 0x48431f8311095a 0x5c403f804e8623) (w 0x12b41c483f5023e 0x23ac5bc84bd07c6 0x185c31c8d130c66 0x1e641a0865d0d02)) (q (w 0x33561898a9906b2 0x23441c48d1b1129 0x1c842ce83c5170e 0x29c3b482bf052a) (w 0x23542b38461190e 0x319c66a8a950c76 0x1394188834106b2 0x23246448019115e)))) (q (q (q (w 0x145c32e8a5b0d02 0xf1411788d4857f 0x1122188c68114ea 0xe44419889500f2) (w 0x31dc18883890742 0xd641ad81130f32 0x296c18988c90682 0xafc07c80f50eba)) (q (w 0x20cc5a688948623 0x11261c483a10722 0x321a633c07502d1 0x1b42248681176a) (w 0xc4467588d50dde 0xafc07c80f50eba 0x22414942bf98ee 0x12e43ae82470aa6))) (q (q (w 0x128c55a89b700da 0x23541f68bd50dde 0x2dec1f28a151cbe 0x14a42958a2916f2) (w 0x197415f88bb0a2a 0xafe52d8b311192 0x14542948b830a55 0x24bc5d943119192)) (q (w 0x225420a842512c6 0x21a4120811d1a52 0x1e645ad8019115e 0x190c31d83590cde) (w 0xf8458f85710a66 0xc4c54c8b311192 0xafc46c83111176 0x31521f0c4df14b6))))) (q (q (q (q (w 0x1e644db8449847a 0x2a6446480191c8a 0xafc46c83110626 0xf842838ccf14b6) (w 0x258e46482bf11b2 0x61c46885ad1bc5 0x4c43778ab911aa 0x22bc419896310de)) (q (w 0x232426f83e10a0e 0xafc46c83111176 0x2dbc33e43e194b6 0x18ac3cc83ed0b7a) (w 0xc4c4648a950c5a 0xec41d589b692c7 0x19f433b830f0f32 0xf844dbc3131192))) (q (q (w 0x285615f88d91532 0x28542de85b30f71 0x39143cc83e112c6 0xc4c15f88d91532) (w 0x16cc4db49639192 0x2cc44b18b1f0a66 0x2a64722879907c2 0x232418982bf11b2)) (q (w 0x20cc28a8b9e857f 0x63c0c288bb0ff2 0xafe46482bf0326 0xf8628a88c90335) (w 0xa542f48a0302a1 0x23544dd85cb0ad6 0x3ac68c886f0dde 0xafc40b818b068e)))) (q (q (q (w 0x13146e888d882a3 0x148447a8a950c56 0x361c221845707da 0x1d7c2b68c910bd2) (w 0x15ac14a82990e32 0x26ec3fc88e10b96 0x1bbc501817b11aa 0x215445088c71192)) (q (w 0x205c0c5834701d6 0x15b60a888bb057e 0x14cc1ae858d18a5 0x2a546758e7d0c5e) (w 0x32442f4844307da 0x23242b58df70566 0x15b403685d3057e 0x238449a49638626))) (q (q (w 0x131439749b78e32 0x243449a4a158986 0x2a4252dc5230ed2 0x2e743cc82490a66) (w 0x236444a88330a12 0x2afc175838b0732 0xe2452d8a1510d6 0x232415289b71b0e)) (q (w 0x62c42a88a1118e 0x1b42e982bf102e 0x22ec23083130ada 0x3ac4dd842902a2) (w 0xafc40b818b068e 0x1cb41058b889663 0x10d426184c506ba 0x176c64388f50616)))))) (q (q (q (q (q (w 0x27344a586430c76 0x2c1438e871f0ace 0x2e0e230818b0792 0x8f42998cab0f31) (w 0xe2c44a8b9d0492 0x361c435838905d6 0x1b442a89b7142a 0x22ec4648b830ada)) (q (w 0xafc40b834702a2 0x2e2646388a10626 0x236468d8b871129 0x14cc1f983ed0c56) (w 0xd1c5488be11462 0x23242e982bf102e 0x36a42d18b0e976b 0x29922d1c681157e))) (q (q (w 0x266c4e68451085e 0x2c3e230875f0ec6 0x321c21684351689 0x11843bd8569161e) (w 0x1e642248894961f 0x2ed42d188d90716 0x15b40368d870712 0x21ac175829508c2)) (q (w 0x21540c582a5161e 0x22ec46a88c91706 0xafc40b834702a2 0x26dc46388a10626) (w 0x22ec59884c51712 0x235415f881702a2 0x258c46a846114b6 0x22ec15f88170316)))) (q (q (q (w 0xc2c1ae444982a2 0x2a546758be10b47 0x1b3439e845307de 0x2fac2c4817b11aa) (w 0x15b403684490ff2 0xd1c0c581511176 0xafc40b831301d6 0x106411a895282a3)) (q (w 0x157c19987b2857f 0x114c0f5898a8667 0x1c64479899b0506 0x21bc3fc819d0792) (w 0xa5415682b508ae 0x14cc2d78c91049e 0xd5c61c88170666 0x2cac63483410616))) (q (q (w 0x5444418643152a 0x93a199c56b0b96 0x18ac61c8a230b72 0xccc5c98a951656) (w 0x54444188c90ad6 0x11264718b868667 0xa542b6cc0b00d9 0xf1c6c283c50682)) (q (w 0x83c17a834c92c7 0xa0c1e383c904c6 0x273437987190bb2 0xd3614e86cd11c2) (w 0x61429483e11065 0x25124c5c51502fe 0xf8407288330742 0x28a446c8e5f1442))))) (q (q (q (q (w 0x2324188852b0a52 0x145419988d5053a 0xd2c34b43119316 0x25144dd82f5073a) (w 0x215c02c8cac936f 0x12fc095869507de 0x26dc07280e901ce 0x159c1a68dcc90af)) (q (w 0x205c1ab81ab0c86 0x231c1f0883310ae 0xa7444188551142 0x1cac28a833311aa) (w 0xd36188898b02a2 0x32ec2a9833b0245 0x6ac32184bf009e 0x205c69c80fb06ae))) (q (q (w 0x2284463883310ae 0xccc46a829d10aa 0x2cf428a8b750e56 0xc444c581511106) (w 0xf1a19dc34d1566 0x25cc34b828104b2 0x1e741a4834b0e42 0xf8614e8c31160a)) (q (w 0x280c38c80e51781 0x159c32183410792 0x6a440b87f907c2 0x2acc22b833b034e) (w 0x1cac4c58311069a 0x2154463829d0a2a 0xc4619988d502a2 0xc44199cd1900d9)))) (q (q (q (w 0xd4465f863e8623 0x4bc70981988677 0xd3661f817a8333 0x27121f0c8e11336) (w 0x1fc0d7485781fa 0x10d42ed49b78162 0x119c3af87910a42 0x131c31b874a938b)) (q (w 0x17623a5c1510206 0xd2c0eb8263141e 0x361439683410692 0x1c643c889c5122e) (w 0x22ec42a88a1118e 0x119c6904a5b8622 0x1dd44be871d1b16 0x42402a86890792))) (q (q (w 0x5e414080e701d2 0x2384479817b0506 0x231c3a5881714b6 0x22ec0c988551142) (w 0x387c1ef44678622 0x12ec2ba874f094a 0x6432184c70c7e 0x131e081835701f6)) (q (w 0x30e2167c5bb059d 0x1a5c46c862d04aa 0xd241a58abf0c7e 0x231c1e483c70682) (w 0x8b4691474b90aa 0xa0441988950252 0x23cc5fd892502f2 0x220c0c988c911c2))))))) (q (q (q (q (q (q (w 0x1d3e18888bb02a2 0x1dd622c84e30a41 0x1c643af874b0e5e 0x131c40b88af0e9e) (w 0x64c23388d51656 0x228446388c904f6 0xc4445d81511106 0x131e120828c88cf)) (q (w 0x148a3a5c0fd0eb9 0x1abc3af809b0216 0x1b3447082a70b12 0x2240bd87f917d6) (w 0x11ea3a7c3111176 0x26945864a5b8872 0x1d2e07f874a961f 0xba2598c1511106))) (q (q (w 0x1d3c4d882470676 0x80c19b8ceb11aa 0x4c18888bb0326 0x39459880fb102e) (w 0x220c60981511106 0x269c49142e982a2 0x12f41f788af08c2 0x22ec1ab88170342)) (q (w 0xcbc65488950622 0x54444182e90662 0xab42dc8c908e9f 0x2cc43a788d49663) (w 0xba41aa83511872 0xcfa3a7c1511106 0x80c0a888830e96 0x544441874f0e97)))) (q (q (q (w 0x2cc665883c88e9f 0xa9c685808b0ff1 0x23542308b31052a 0xe0c6ae8c450eba) (w 0xd043a7823d0756 0x6841aa83511872 0x220c1748357102e 0x1d3e18888bb02a2)) (q (w 0x341d585d31301 0xba41aa83511872 0x20ca4c0c1511106 0x2fac0d981870956) (w 0xc4445d808900b6 0x220c174835706a2 0x220a5a2c01302a2 0x2d125c1c1511362))) (q (q (w 0x8fc4578b8300c6 0xd541a88c390e9e 0x2d160a8888305d2 0x23845c4c12f02f1) (w 0x2c444198bb58e32 0x22545a283890762 0x30e41a0874f1302 0x205c0d0835506a2)) (q (w 0x54444182e906ae 0x26c23a7c3111176 0xd541a88c39047e 0x26060a8888305d2) (w 0xf1441983890955 0x22ec40b81a1147e 0x13146d84b458622 0x148c29080e701d2))))) (q (q (q (q (w 0x1c7c470894b02f6 0x6cc5f58b450e32 0x2604044806300b6 0x2284463801300a6) (w 0x6841a8834110aa 0x220c1748357102e 0x236418888bb02a2 0x39c34a405b8e9e)) (q (w 0x15c2628da91303 0x148c290817902f6 0x6c0458beb08a2 0x68442a88a1118e) (w 0x266c47083111176 0x2d1638f894b0e32 0x1a525e0c2a711a9 0x14842288da900ae))) (q (q (w 0xbf42e68ae8987f 0x1464230845911aa 0x231c2628c3f08ae 0x68434088551142) (w 0x220c1748357102e 0x236418888bb02a2 0x368c3934ae98e9e 0x2ba447a851f08ba)) (q (w 0xaac0bc817b01d2 0xd4461c88a1118e 0xc4445d81a106aa 0x25dc38c899b11c2) (w 0x2e438f894b0e36 0x1d3c46c8b450eba 0x220c1748357102e 0x2d14046805b02a2)))) (q (q (q (w 0x220c1748357102e 0x16c3a788d902a2 0xdf616e837c95d3 0x22c6238bc10ff1) (w 0x8f41be875d006a 0xa5441988950712 0xf2451f8b87078a 0xd4461c834115d2)) (q (w 0xd5c40b81a106aa 0x22ec0a8888305d2 0x16c3a788d90622 0xb0c3a540359706) (w 0x2e1c38c870906da 0x8b411e88950722 0x1d3c46c805b006a 0xd4461c83410d02))) (q (q (w 0xd5c40b81a106aa 0x22ec0a8888305d2 0x8845db40358622 0xba66f9817a80b7) (w 0x22ea1bec637179d 0x2952384c3110326 0x119a3a5c17b08c2 0xc4445d84c50986)) (q (w 0x1b62233c03510de 0x10b426286d98986 0x1d3e22885230a42 0x22ba393c1510e4d) (w 0x1c9c3968a5589c2 0x117422c86d90a3e 0x22ec45088c70e9e 0x220c07d88170622)))))) (q (q (q (q (q (w 0x1d7c366873d02a2 0x1c24072817b11c2 0x1c2652a872e8db3 0x303a10bc01d042d) (w 0x2ec02a8023041e 0x5ec0bc82830502 0x1c9e17a890d12e6 0x231c3a7c3c9078e)) (q (w 0xd443788551142 0x22ec29187690e42 0xff40214a558622 0xd241e282fb021e) (w 0x1a9c5e786b901e2 0x9402b86890016 0x114c22881790176 0x295414d829902f6))) (q (q (w 0x1c8448686bd1336 0x231c29187690ebe 0x22ec0a888551142 0x10e01a886f0622) (w 0x115c078c5cb148d 0xff614a8043021f 0x115c353c29501e1 0x22ec34b87088d73)) (q (w 0xf241e382f50622 0x1af646388a110aa 0xd2c61c8e45102d 0x347c44a4a478416) (w 0xd0452386bd071a 0x220c46483c9078e 0x4fa35ec6d902a2 0x1b0439784f309c2)))) (q (q (q (w 0x8c02a800b0d2a 0xa0c14089270176 0x2384479817b02f2 0x16e446886bd0e32) (w 0x215445088c70b5a 0xd443783111176 0x8c02a86948017 0x5e414182810176)) (q (w 0x4fe47088f302f6 0x11740058c7711b1 0xc4445d804308b2 0x31dc45d400b87fa) (w 0x19f446c83110d7b 0x1b0626f83c70712 0x1b0438c813f0e11 0x215445088c70016))) (q (q (w 0x116422e803510de 0xff418888bb0086 0x1c8439383c88017 0x2c28f898d0ed2) (w 0x215445088c707fa 0xd443783111176 0x14cc54b8c388017 0x15ac2d685b91726)) (q (w 0x26dc05a43fd849e 0x220c1fe8c688d83 0x6425d85cb02a2 0xd41888467102e) (w 0xff600586a70db2 0xf241e387270e81 0xf841f7871908a6 0x119c40b8019097e))))) (q (q (q (q (w 0xc4442a88a1118e 0x119e01a886f0db2 0x13943958abf14e9 0x1a0442a88c7115e) (w 0xa6418888bb02a2 0x21bc005845708ce 0x32944f083fd006a 0x115c233829b0ff2)) (q (w 0xff401a886f0016 0x9c4078400b9192 0x2e3446d43fd849e 0x18dc35146a7846a) (w 0x1b6610c8b3e8c6f 0x118402147098bb2 0x2c46a83111176 0x1c9e0f589d68087))) (q (q (w 0xc4445d846108cd 0x21bc00588d5053a 0x1d3a005c043006a 0x25cc15c40358e42) (w 0x64c00540438e42 0x22ba005c3111176 0x110c69442b9827a 0x119e0c787f88623)) (q (w 0x22ec46481851745 0x33ca3a7c4670326 0x2674519498d8026 0x1d3c0c58816936f) (w 0x27861a78c388e9f 0xa0c1e486b7078d 0x1b3447086f30e32 0x1ade14e8179195a)))) (q (q (q (w 0x22ba523c2351501 0x34a41168cad09a6 0x10543a7857f11a2 0x39bc46d457f8b36) (w 0x16412d85810176 0x1bcc367828102f2 0x271c34187d9004a 0x2154450842f0afe)) (q (w 0x196a02cc74f0016 0x5e42c184d306d6 0x243447d813f0502 0x176c3ce879112e6) (w 0x2c42a88a100b2 0x16622884530e9e 0xdae2308e690a45 0x10be0d08019102d))) (q (q (w 0x30e22bfc3a11b09 0x32041d383ab0ade 0x23542d68ded164e 0x38a44648295053a) (w 0x20ca2c0c9fd0c9e 0x148464084e7075a 0x160e464845708ee 0xadc15a8c971871)) (q (w 0x225215ac5831bda 0x218c19e45838492 0x174412481f7066e 0x30e46878c748cb7) (w 0x1ec421248db9192 0x2d5452ac99307d2 0x1a142d98b970d7e 0x2a5e07289448d7f)))))))) (q (q (q (q (q (q (w 0x196c14a86dd0712 0x236c6ef81f718a6 0x92434288c90eca 0x377c157846695d3) (w 0x92435f88db15d2 0x119e4fe8e290c9e 0x231c54480350f39 0x68443788551142)) (q (w 0x236e28b8019102e 0x1352217c42f1175 0x2344fc4ae989ca 0x2e0e1aa833c968b) (w 0xe1a5d1c0891c71 0x13525dbc2dd0192 0x80c2b24bc1933e 0x30fe4e689de981f))) (q (q (w 0x19ea622c34f0671 0x3156316863f060e 0x10923a9c75309b9 0xa0c0364c758876) (w 0x540088c149913 0x19161ac8644982b 0x115264bc2c306e5 0x6a42944cbb87de)) (q (w 0x151c5114cbf8a0a 0x14945af4cd5849e 0x16e4570452592d2 0x2d7e4d2845495c3) (w 0x338e09e87531245 0x335654a8b5d19a9 0x137c39e876d0a4d 0x10640bc8ab90d9a)))) (q (q (q (w 0x19fe53c867e8edb 0x29e66518adb1111 0x29fa56dc5ad1901 0x310a651c5910872) (w 0x522679c5cd055a 0x18fa0a4c0eb0316 0x2392681c62d18a2 0x7dc63f48e58316)) (q (w 0xa7458241f786aa 0x345612483c09a17 0x2dc0258bd50a59 0x1ac63a4d2180fe) (w 0x1a146fd8b9716aa 0x35763428e1a9a87 0x146a2ffc5ff14d1 0xfbc6f8451b8262))) (q (q (w 0x264e2cd89929af3 0x34564ea8d1500d9 0x36362f0854d0519 0x364604580470169) (w 0x147a50fca1f0d05 0xcc08f4d9389ca 0x11c05b80b502b6 0x368e20c803082b7)) (q (w 0x2da6d7c0350f5d 0x5a2238c08108e2 0x313c3e94db181b2 0x2e161838b84989f) (w 0x37360ef81e30575 0xbb26e7c12902ed 0xc741c481770252 0x1c8448683c9078e))))) (q (q (q (q (w 0x1b5636a8bf085db 0x168e31d85a30c85 0x29c26e8cb6f19e5 0x29c6324859d11f6) (w 0x241614e8905122d 0x377e13a82711a35 0x14826f1c4e5190d 0x360c4b44df388d6)) (q (w 0x11842914d839c0a 0x78c3168c5a9bef 0xe9c52986789c23 0xa261448c409c37) (w 0x1f1a620c73f0fb1 0x31f462889e70b5a 0x195420c8a1e8f8f 0x5ec077812a943f))) (q (q (w 0x15dc4d1412b82f2 0xea41d28c3c98fb 0xa146cf8978987b 0x194c47d49798506) (w 0x387e29a80449b3f 0x22e2579caf308a9 0x10644294e2d8326 0x38e64678e251c5f)) (q (w 0x10ca3e0c1850f81 0x164a726c3a70756 0x6144184e4f8ba2 0x5040a1878e9cab) (w 0x314c13684329cd3 0x174c737c307051a 0x39c660982470406 0x174c1498063177d)))) (q (q (q (w 0x80c1238e71001a 0x174c61289b0977f 0x10cc11e8a270a66 0x1e3c1688c1306aa) (w 0x39c61018bbf05ba 0x399c0948e131a29 0x34947378be30fee 0x10cc11e8e710ba2)) (q (w 0x304c1a0835706aa 0x80c16e82d10f1e 0xb025dfc975177e 0x345666082930112) (w 0xd542194e6f848e 0x62c5774e7186a2 0xdfc1c383890252 0x2efc198834101ca))) (q (q (w 0xd5c40a8e71047a 0xa4c03188629ce3 0x3fc3c74863866a 0x39f65df8e7b81fa) (w 0x2cf4687826d1815 0x23167388337118a 0x10645afcb5f02f5 0xfbc4568cc91cce)) (q (w 0x174c4d885650112 0x1b7466388cf0a66 0x91c5df80e5118a 0x1b767388b611cfa) (w 0x1b72462c8e102ed 0x6144da46dd8406 0x2efe0c2882e936b 0x2aae4138aab1045)))))) (q (q (q (q (q (w 0x3326456813d1125 0x2a0631a82cb1501 0x33c2733c29d04fd 0x174462d4cf18d02) (w 0x8840ee8c53188e 0x366428d4c5b843a 0x39c61588bf69b33 0xf341e885851139)) (q (w 0x1a6e34d8a889cfb 0x8b44cd8b431a51 0x3614741ce650e32 0x5e2743c67d0712) (w 0xd0c1a2838d1b72 0x2b44473890d01de 0x25426dcc7af138e 0x149646489690a4a))) (q (q (w 0x11840bc89a500b1 0x2bfc2ed49518e9e 0x1f9606487e495ff 0x323234dc69b1b09) (w 0x89449f4c8d834a 0x194453d4e8b9bda 0x132c2904e999872 0x1da415a865117d6)) (q (w 0x27f42c080350e82 0x194446388a110aa 0xad6714864f0b5a 0x266c0bc84d31619) (w 0x321c3b4875f121a 0xad632882b511aa 0x14c5fc81450705 0x83c35186e70476)))) (q (q (q (w 0xf241c4839904b2 0xa0c4708719078e 0x15f44fe835f17f6 0x8b446388550c9e) (w 0x194441981850b02 0x20cc0c28bfb1236 0x132e3288e290a0a 0x264a269ccc710dd)) (q (w 0x32b248dc5db082a 0x1d3c45781310996 0x149c28288330b02 0x1d0402c44cb9c52) (w 0x231c4508855006a 0x23542c08e090e9e 0xf1a02cc4cb08ae 0x2b6c3fc83891d06))) (q (q (w 0x232422b847308f2 0x38a432785ad0b02 0x132c29285268997 0x1d3c714864f00b2) (w 0xa3c10d872880b3 0x134a265c2490ba2 0x16628a864f00b2 0xeb41d58bf71459)) (q (w 0x17444648e2919fa 0x134e4fe864f0492 0xdfc5ce88631a3d 0x61c41983ad0706) (w 0xabc46a87f908d6 0x38a461c8c530562 0x16445d88af1192 0x27f432782490ba2))))) (w 0xa4b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,34458333872108710631170080),(3,3874194599633979097127),(5,16241320050),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,123160269013145),(20,15532473782929555783687),(21,515043509127709532471063355532),(22,1990877),(24,53332488568849),(26,130869909619362316912181280),(29,14899888263),(33,15975704609030874193952),(34,1058470172212674698),(38,596751179678757247349001887889),(44,133056007463026),(45,8929061901823307538601),(47,6494024117452704669832),(54,1425454),(67,16308961461),(71,11678122127),(72,842269349062525062),(82,4787193422950786419182440184782988),(83,4169432588352093552672),(94,1085491220153860129),(95,940939013525403965817992208413),(96,102266997989527),(98,16913350779),(103,133605830647955),(109,64383048328715367900954771),(113,500954136914577839740719816439181007388682),(120,16174940336),(121,828762948898070675),(123,828762948495417479),(131,15975281232182994214929),(135,16174678097),(138,128108340068502),(140,8412557569709195894923),(142,9335110969817562456221),(149,123623216890473809235410973),(153,8855085730907570954278),(154,14351864159359312551942),(159,124836680609126723541549088),(163,12483526811),(164,531454995821019161),(168,133048893849655),(170,4169450602750603026464),(171,124259780731049),(173,515036254982446491992696430727),(174,10552618574138192035872),(175,1103484725190959131),(176,62871116281940435107168392),(177,1932106369059225632),(186,3579082725447983906838),(192,1008892084880678937),(195,53332421509149),(203,8855139800492855271457),(204,265738768441647121),(205,8929251076100421558429),(209,131957099815024),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(235,14905419600110310195234),(236,95117554827398),(237,99515601338502),(244,23757471843),(246,517946946456313882),(247,138554572234864),(248,1324087980348211239),(249,1324083581899038743),(250,1324087979945549830),(251,1004403334030155945),(260,819750800968704134),(266,309521886338996905603165282330),(267,16616688727486171559200523809223426057),(279,1445717609303212064),(284,10994520702001000833034),(285,10994736881380184383498),(295,16175169744),(296,1053937981860438154),(297,71939831077705953421156518),(299,10470162465),(303,212523165492200682788326650029407069528578917757329434),(324,71938023085112049773371535),(335,9297996768447715295264),(346,73144550422626945116528672),(348,133048557854747),(350,131953275027600),(351,3948013103324359688239),(354,810742502202245148),(356,9039913525041905909856),(358,1338782651207984607975840436797446),(359,72845898136035275971076235),(361,594281946773377150287859679261),(362,1139544312159592629),(365,1099011913835520147),(370,837769598330101906),(371,1089971177462849682),(372,216198623455870998),(374,71949394461949440630149061548028854304),(376,999861246193532960),(377,8892389112049942503569),(379,14094090375),(380,289712427748052568062283882530),(382,517249969381996858393991276495674932789314),(385,116560246309013),(390,16375947417),(392,1058460825156141226),(405,4827523007555325850313511391682620),(409,1843246),(413,12282405030),(422,1504359520603340832),(433,12282306713),(434,8264983604474263158880),(437,508960090112966688),(446,294664187425371560069850062882),(457,20771581006080498721295233621917253666),(458,14351864157160289263626),(475,138551150198940),(476,9335151509361906786461),(477,9298001285247925452954),(480,96722847061618768717742112),(481,1139514620849135674),(495,14794739153262386675778),(496,227064049958944),(498,138554707157193),(500,1058467422225785007),(501,6752310067930112245898),(504,179225227747334),(510,16174940333),(512,1657522582549143597),(517,453138950417630014896186064922),(520,12765709907790813421594),(527,12175328519691929477130),(533,126035018114760275527311386),(535,8929233060599178346529),(537,1080962878159519856),(542,1071985919098724522),(548,1292601816491950112),(563,8929228535009385603186),(564,111234162421339913628229664),(566,16980533449),(568,72845344589573134576918664),(576,131956429430928),(577,123159598211216),(579,594245071879327059109264850984),(581,1522279351851835410),(588,114856808354456190638047291),(591,1058448728716075162),(597,465519862336850895076083253388),(611,8781708621766947348646),(613,1058448728514699406),(617,8929034876377117974642),(619,240188176272891670371462545434),(633,123314123386407213708361757),(635,1135035756072149085),(636,6752269527285920612497),(640,481935743771099216),(641,166033839480874),(643,1139536064882999453),(644,139101979648157),(647,999914578212446360),(648,4169450606599229636640),(649,1135039612953428137),(653,1288079524898250777),(658,73146653711784953364045938),(664,23757406307),(665,16242262243),(667,4612122900030594367530),(682,8966144562597767774408),(688,1094478076094898315),(692,197919140020264),(694,101167352119342),(695,1139543212647907497),(700,10470228001),(703,11806479219253095694365),(704,1089938737439580207),(705,8929282573806599028794),(707,37783285803524145505853482),(708,508937546366107665),(711,1076485117055426698),(719,34156139369260886767558688),(720,12282380441),(721,127555564011672),(722,5111711970866114490478215791067284),(723,86744818152687603084951578),(724,307042076882487431396084695084),(725,60487216347536200234641856064771407915),(735,76171182140358783877128334),(736,1135039063399415980),(737,1080994218401956012),(738,8855491120847081283680),(739,623994324130726197704858771626),(751,130307766091985),(753,132507124932816),(759,12765696388745191374907),(761,1139544862318100653),(763,1292595219489218592),(767,4501537042520552914994),(769,7545972485668694524207276902219826),(782,284361177655804617240852458975203653532041354454360098),(783,1675407238955171892),(787,139104530112690),(792,9335156008563756302517),(793,1135041812513849524),(795,294664187425371560069514461218),(798,16376070313),(802,134155989328025),(803,138554706968699),(807,16242262139),(811,1053965470590263392),(813,71031291813405979881840778),(815,626470506330030858474769252497),(816,68915671624570731549229206),(822,211692274780995606),(825,134706416558269),(831,9335151512112028328124),(833,28455157878),(836,14351864145614343323654),(837,123157516566561),(838,1094505567106678919),(839,1825580289944514897476308764278790),(840,15680047735519232196615),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,4169450602748455542816),(846,1932097572630560800),(847,3547451),(848,1085498367919128657),(849,14315123789751604543522),(850,71939720181063231424790694),(851,60486364449180741083376461566812971040),(852,133606837518517),(853,3350797),(855,3481873),(856,3514641),(857,3547409),(858,3350805),(859,2515298595526971152877742368981018),(860,16173899825),(861,3449113),(862,1089994263515512925),(863,76473487373225491252502701),(864,554660008236503444125805297800),(865,3416349),(866,3547421),(867,3121439),(871,3514655),(872,67078128402458),(873,14647165183078376472610),(874,10588994110392292360283),(875,14499591248083033849922),(876,3874140545991747928098),(877,215512265932854),(878,1080966727188471920),(879,10884029392041627942946),(880,589328374371474593181169139854),(882,3350823),(883,3186987),(884,3219755),(886,3350827),(887,535990481755430944),(889,3481903),(891,4169432579003291918374),(893,3350833),(894,1441220604195176496),(895,601710798849949524908637053062),(896,16980418780),(897,1292586425543950368),(898,3547447),(899,11585037213481465954351),(900,7464206541236346929430086851854370),(901,1558304301452582941),(902,32644945066126123295170586),(904,22415990864),(905,2515266397298923014271456770277404),(906,3350845),(907,80273610948709),(912,3547457),(913,3187043),(914,34458075653734221088358466),(915,752131927318061088),(916,1058448728514674830),(917,224308358955062),(918,14942313105852063088706),(919,15052993570294320398402),(920,3187015),(924,16308953269),(926,3481935),(927,3514703),(929,34458075586179676921987090),(931,128653062004760),(933,508960090112655382),(934,12359881541468409315402),(935,133055806062625),(936,8855491120849161945184),(937,10588980587497104424986),(939,4612235522460294537245),(942,1089951383434608754),(946,564568062428483459448483168406),(947,4501537011730468978714),(949,3219811),(950,8302034691116553732122),(951,3285347),(954,1585320401255899168),(958,3383659),(959,37783101309053563839152154),(960,3948044635120968810538),(963,1026919682966642856),(965,3285357),(966,4237311749177358838688117838567301463753162818),(967,1080944184179867760),(969,71939720181062681064751242),(971,1139544862318485724),(972,73148424621736776397291639),(973,133605831188693),(975,3416435),(976,3449203),(977,292188912363311109422581432394),(978,76473487305652255388516522),(979,1053922586415644778),(982,9335137991415326679194),(983,28992028790),(984,8929296118144344219787),(985,15101214870),(986,53332219740177),(987,1925345),(988,76473413581748347780825288),(989,86749393237972751969910843),(990,1026919683100868776),(991,11806997166751857737760),(992,175925820325917),(994,25569476726),(995,76473450263543670596026540),(996,1562811199614844960),(999,190771374587933),(1000,623994324130717185555184304282),(1001,8633913981794842525728),(1002,28186722422),(1003,16980533417),(1004,28723593334),(1005,1053958323832209555),(1009,4501537009530640269329),(1010,103366643605651),(1017,810742502202146832),(1024,684627416971264024),(1038,4612217505313005895728),(1039,1094478076094898330),(1051,11806425144171730042905),(1053,819754099772031030),(1055,837749804301860922),(1057,80273610948698),(1059,1008886590141939808),(1061,4169450593402606714912),(1063,23287037978),(1065,43985431429146),(1067,122060086370451),(1069,58830382391325),(1071,157236270161942),(1073,589315982734222566295573061783),(1074,229),(1075,8781708636061403816090),(1076,123160135016604),(1077,15089945614031377539106),(1078,19194404896),(1080,35365286459720864111280180),(1114,508965587872096273),(1122,227051298832406),(1126,131947435532335),(1133,599230383048547978765765713968),(1134,1950108670390173718),(1135,1504264404458881094),(1136,3383583),(1137,2629919),(1138,32989040033817),(1139,549504029752164384),(1140,157783945510944),(1141,37783433390979285177008160),(1142,157783677075488),(1143,1364693503376293920),(1144,1008908577555570715),(1145,3383599),(1146,193520556769360),(1147,436899743537512465),(1148,508960090381090838),(1149,27716960374),(1150,134156727763094),(1151,4612217496515839131680),(1152,4501537032073648996384),(1153,4501537032073380495392),(1154,508937547372904480),(1155,8891893646813913636896),(1156,24764170358),(1157,584376615431939793531317059724),(1158,3547423),(1159,8228090126223656927371),(1160,138554170097787),(1161,4501537040870077562912),(1162,37783101309046964621803567),(1163,1441214006924009504),(1164,1080949679992873053),(1165,911194900205812717419707850800),(1166,1080949679992578107),(1167,101167351095319),(1168,15704998011),(1169,157236270161952),(1170,157236673077307),(1171,1360145915297792047),(1172,15033565217),(1173,1094477525801844870),(1174,8892402629997260824749),(1175,1085496714558021771),(1176,20334247962),(1177,157233854021657),(1178,157236672782361),(1179,8965964399368870273158),(1180,139104596893867),(1181,2629947),(1182,1974494),(1183,1139543212648366288),(1184,127558516924591),(1185,139104530088114),(1186,32988570320918),(1187,3121505),(1188,14899421319),(1189,3514721),(1190,8855491099955487432747),(1191,1445708812874547232),(1192,4908892806942053726099687644454938),(1193,360328655341477930),(1194,3383643),(1195,13023950805777125097546),(1196,16912957563),(1197,2842939),(1198,3416379),(1199,15938549891768062181424),(1200,707150362641645626),(1201,1441252493656293408),(1202,1134987379708313724),(1203,563008783400566813),(1204,1139536065151606984),(1205,1071957328440713386),(1206,508937547372871712),(1207,4353683833214512398358),(1208,247615514018863101733507317766),(1209,3547439),(1210,100617260753046),(1211,3416445),(1212,91282754872004460325232678),(1213,14020088509752073224252),(1214,14315123807345938333762),(1215,16980418748),(1216,123615100178949695544049670),(1217,16980533432),(1218,133606032556210),(1219,16309330098),(1220,103366643826827),(1221,133056007389217),(1222,1071953480082743435),(1223,824241204979908742),(1224,8781708627814328426662),(1226,139104530219186),(1227,133606502391978),(1228,270242369075724320),(1229,3383631),(1230,1071953480082661511),(1231,3416411),(1232,138554102481008),(1233,16980533480),(1234,2744607),(1235,19260899398),(1236,8670974116327983480970),(1237,132504440135849),(1238,16309379273),(1239,127556637876399),(1240,100617059385486),(1241,138548934582331),(1242,563014832325263389),(1243,71937986142083755489321105),(1244,133605562441875),(1245,30789547065366),(1246,123155772080155),(1247,16309330143),(1248,8781492448984833335435),(1249,216198623187435542),(1250,15200626076826045120544),(1251,67078128402454),(1252,1876152),(1253,846779546229506194),(1254,3481969),(1255,134155654119634),(1256,138553498763357),(1257,1134986277444886544),(1258,1441182670238515217),(1259,252227970566242336),(1260,3481963),(1261,16309305557),(1262,833263249520951440),(1263,13577366650333239771233),(1264,73146838206245638688153714),(1265,73148793799828023897112688),(1266,1135037413930442924),(1267,102816753819802),(1268,36874451373278202670874650),(1269,1080947480969617441),(1270,1080965627274182828),(1271,270242369075757088),(1272,8892402627796627038377),(1273,36874451373273804087492634),(1274,1071985919098314891),(1275,1139543212648317098),(1276,1071960626908471438),(1277,11585073225236054728730),(1278,16241868923),(1279,3416427),(1280,139102986403949),(1281,30789479874577),(1282,132506990485670),(1283,131953073455153),(1284,131951059410991),(1285,14020088508102268911676),(1286,13577366650333239574576),(1287,1507433),(1288,1080963428250878096),(1289,851282596235452572),(1290,123314123386405014953541657),(1291,623994928667400459467789942928),(1292,860217),(1293,132506923172013),(1294,12349481129),(1295,531484136839012394),(1296,68917073752781059236479121),(1297,1085492869623087313),(1298,138554707345620),(1299,1094477526070509718),(1300,123709957972128),(1301,1094477526070542490),(1303,4612095886679368613917),(1304,1999017),(1305,71937986142083755489321094),(1306,1094498968359362743),(1307,3948017612971300880406),(1308,4501537029324802768922),(1309,531483586076565586),(1310,166038134448166),(1311,1441220603993653277),(1312,1080987620526956701),(1313,9003002016999626956948),(1314,13356005721448725102666),(1315,36876591411765184360210458),(1316,133051108515864),(1317,1288079525166710806),(1318,15168430249),(1319,1558304301117038621),(1320,8412526041763226640530),(1321,134702725243050),(1322,4908932454877698433022475590033563),(1323,436897547735531546),(1324,1974497),(1325,1080987069898645704),(1326,12765709902292852490266),(1327,34155991763778153507848224),(1328,4169450606599229603872),(1329,3579064711049474424854),(1330,1657386792527921249),(1331,61057026490673648194666635),(1332,27918286966),(1333,68915671624570731414888598),(1334,133604757168309),(1335,4612217496515839197216),(1336,4612217506962676211772),(1337,43985162993690),(1338,72842392867292322191605792),(1339,1585381974309830688),(1340,1288131758478589974),(1341,98967590600794),(1342,8892393620597372199057),(1343,1071986469458690252),(1344,4501523500381562552346),(1345,4501537009531177287702),(1346,16376045747),(1347,76171219038350535755956428),(1348,1657386792527863855),(1349,1562802403186180128),(1350,130307229204685),(1351,824256049930616982),(1352,15973761193),(1353,309521886338996906153726410832),(1354,1999089),(1355,83017154822176),(1356,1384601),(1357,1925342),(1358,139104530301148),(1359,85772108308513),(1360,1558304301117038618),(1361,16242196681),(1362,16980041909),(1363,226511810953248),(1364,183624952004625),(1365,12765984654305782218780),(1366,531474787768467478),(1367,133606435012781),(1368,1071986469458690123),(1369,15101296848),(1370,122060086124691),(1371,139100704661673),(1372,481935743770689562),(1373,4169432588352093544480),(1374,8892389116998751461521),(1375,15089999657227509891106),(1376,16309428437),(1377,37783101295536165739692064),(1378,1558314197728321565),(1379,16309199017),(1380,10588980588047464284186),(1381,549504027872935958),(1382,1657386792527724561),(1383,16980050101),(1384,549504029483728928),(1385,8191029975747530547274),(1386,139102986404021),(1387,1032515441575152628765896966170),(1388,133603213631623),(1389,76473450479740094089068732),(1390,7464206532773866210142081138360354),(1391,1139544862049927341),(1392,1139543211641249949),(1393,133048557608987),(1394,176477723648032),(1395,549504029752229920),(1396,104576695632176337960714314),(1397,23287382086),(1398,157783945576480),(1399,270246766115504150),(1400,940872213290275484610427584563),(1401,183633340612631),(1402,4746638499403823764626994631237664),(1403,8781442908838840983698),(1404,1049460771317538966),(1405,13577366650333239771216),(1406,15101296800),(1407,508966136890081328),(1408,562999985160257568),(1409,1507445),(1410,4169432579003828797472),(1411,8929066404873044705419),(1412,1139543212648267957),(1413,123155504037921),(1414,183626025934922),(1415,157787502682186),(1416,1441205211099496473),(1417,14898847815),(1418,1139538814132035805),(1419,133055806865606),(1420,277331515939561726010775109666),(1421,16175087817),(1422,184174707662873),(1423,15973761225),(1424,4353683833214512398361),(1425,43525277514715379905454112),(1426,1139544312226742453),(1427,1139543212648112304),(1428,130857051807879),(1429,16174735529),(1430,436897547735875616),(1431,2974031),(1432,626454483561325360476605251616),(1433,133606502392010),(1434,139104530219221),(1435,122059079737497),(1436,1094499516503900218),(1437,1080992565912625264),(1438,1499305),(1439,3874140543242431954978),(1440,1022419930287661190),(1441,22416023632),(1442,71938059924555350315974790),(1443,130857051955366),(1444,14899396743),(1445,8929066404872709161106),(1446,846779546028187787),(1447,1058449279075721355),(1448,130857051168839),(1449,563014828567167008),(1450,1139539910891774106),(1451,1657393389933232205),(1452,133055806841033),(1453,16242163913),(1454,16980517077),(1455,40686628110358),(1456,1094477526137757862),(1457,64079857652130375701569672),(1458,12323506033797920153670),(1459,1504253408939999259),(1460,4501537032073648930848),(1461,131407277703378),(1462,8929061901822569136274),(1463,16174784685),(1464,36876591366746782084366362),(1465,1135039057962598461),(1466,14899667079),(1467,16175161566),(1468,1135040162575450333),(1469,1135040163179430109),(1470,846779545893945483),(1471,104576584816600608213213258),(1472,138550948364315),(1473,100616656699542),(1474,15570804917),(1475,1441220604195176480),(1476,157234122457117),(1477,14899667097),(1478,1441220604195110944),(1479,131947905630289),(1480,134155989344437),(1481,139103791669429),(1482,1044959373263708334),(1483,1139539913106481325),(1484,139102986395829),(1485,66497856833787026402918545),(1486,8929070911221921120426),(1487,8412728729584041926801),(1488,4501537042520553046098),(1489,8781492448434943303819),(1490,842273746773524627),(1491,837748701635239952),(1492,124806851911818),(1493,15101198496),(1494,14020088513049064341561),(1495,842273747780214938),(1496,1139539913106366621),(1497,1090003058870198353),(1498,176475575943197),(1499,842273747041968275),(1500,116009685147786),(1501,2150183023526277184971203076702218),(1502,57128644878783260614418486),(1503,128653330300961),(1504,15385134047211947704394),(1505,37782510941179011878223904),(1506,133606435012778),(1507,37783101309046964621672465),(1508,100062739390518),(1509,15089733922307694616582),(1510,114859759342613975515176992),(1511,14315123789751940145186),(1512,16309428405),(1513,14942272563556993163270),(1514,1026944424931295389),(1515,8412728729587464863901),(1516,1441184319908610073),(1517,14905419600110645796898),(1518,102816485294234),(1519,139104396075216),(1520,13288988841),(1521,1058449279075868826),(1522,8892380107049778143374),(1523,1071984269831037097),(1524,302086689431369227345536303136),(1525,1089950282312065105),(1526,1094478076094660755),(1527,8117414157133615882380),(1528,13356005721448725102683),(1529,1139531664621707437),(1530,133605830910133),(1531,96768768688297),(1532,103366643761299),(1533,157236269940765),(1534,166037463367727),(1535,1103514961828012178),(1536,122059079606410),(1537,1071952929991278631),(1538,10470252679),(1539,1008921229120831632),(1540,1135011021960126620),(1541,101167352119471),(1542,8966135548799832473746),(1543,1071980969417171119),(1544,1080994218401956011),(1545,101167352111254),(1546,71939498793112199188775054),(1547,8781668101465398689926),(1548,1288161447306461216),(1549,125358554316999),(1550,9335151502765642449052),(1551,9298212957725321977899),(1552,11031603344631304355874),(1553,11437499272096421175334),(1554,130857051480199),(1555,122057804398739),(1556,96723363809133159824875552),(1557,132507124908198),(1558,8781708649256550097035),(1559,139104530292918),(1560,202317723664401),(1561,508960090112999456),(1562,1089985469771300960),(1563,1026919682631073959),(1564,1089970077414260850),(1565,29058400278),(1566,589328374445270574476238848157),(1567,15680295474736128655457),(1568,22482468982),(1569,8781496958631842013357),(1570,824258249557745814),(1571,1085464278964977830),(1572,76171219038350535755694251),(1573,102816283992218),(1574,1094505567106941094),(1575,8634085135077651988512),(1576,102816753819818),(1577,1071958427885191337),(1578,16980345013),(1579,102258473934875),(1580,8781492448434943377550),(1581,76473560948511712078020777),(1582,8264979100320718872634),(1583,1139543212648366256),(1584,1504261105521393734),(1585,183625623232592),(1586,4746529559774594979481672800354320),(1587,66496823744058005491163275),(1588,138554707419347),(1589,1058470169796796554),(1590,129208187142310),(1591,15168036999),(1592,139104530301116),(1593,623994626140594960057253593254),(1594,14832722058),(1595,1089939836951601245),(1596,999914578212225170),(1597,1026944424327389329),(1598,139104530342057),(1599,8228076619823022727334),(1600,9335115476167445512380),(1601,1139540460647669941),(1602,1067475718978773158),(1603,1585329197751697440),(1604,166037933129766),(1605,8781704123665549222057),(1606,7416298266895443984529),(1607,15101116566),(1608,16175169712),(1609,9335147001362890719400),(1610,128108340166866),(1611,11585361489697066795034),(1612,8892357587953002447060),(1613,76171219038350535353090222),(1614,102265050841115),(1615,16980517033),(1616,1139544862318485692),(1617,1071986469458690257),(1618,1085492868750647441),(1619,1139544860908757149),(1620,8929174493463661822102),(1621,15168037033),(1622,216198623455871002),(1623,9335151513212613910701),(1624,794833976715789493584905240608),(1625,128108407193804),(1626,111612913737874),(1627,4501537032071165640729),(1628,134704335896755),(1629,22415990858),(1630,1135035757280059467),(1631,1139534415682314385),(1632,1071953480082833547),(1633,828762946549137542),(1634,123709958094929),(1635,15772401839),(1636,131953878499355),(1637,12349513877),(1638,6936818041062713122950),(1639,1818799),(1640,1139539913106628796),(1641,1080963972637270070),(1642,139104396083425),(1643,6789217058629136621704),(1644,837769592356388891),(1645,73146875099735434166681735),(1646,76472970648196653763477643),(1647,1134986279256858705),(1648,14027415690),(1649,4501415426636164587552),(1650,435805674616520401644369838214),(1651,15973834981),(1652,132507124932784),(1653,1974456),(1654,128103306305670),(1655,101167352135855),(1656,109412398897132852944322602),(1657,1085470876840091821),(1658,1008885488952279121),(1659,127555631227030),(1660,12765696396991528583194),(1661,13355992207350704070698),(1662,8781708628364822446255),(1663,8781442908838572515472),(1664,102815948316811),(1665,139100771754154),(1666,101167352135833),(1667,11437499272096421175318),(1668,1139541010403442861),(1669,4169432579003828789280),(1670,124806650757288),(1671,8412557571359201657000),(1672,563003283695091741),(1673,1135041812513841332),(1674,594283156400384740791489446027),(1675,64877293428768),(1676,1843375),(1677,1058449279075877039),(1678,123615100178949695544115210),(1679,8412557571909225906326),(1680,4624946525520895930869047748665489),(1681,68915671624569631903293594),(1682,8670811983992216232071),(1683,564557181948514961897437888657),(1684,129758144315562),(1685,1094478076094898346),(1686,102816686727315),(1687,1094477526137757831),(1688,68915671629080378624761991),(1689,9298240005718076661856),(1690,127555094233223),(1691,16980287672),(1692,13490380953),(1693,1139536065151606968),(1694,1914091971288039521),(1695,9298262511619103187123),(1696,8781492450084345192587),(1697,9335110969817562489005),(1698,76171182144862937689759914),(1699,1094477526137757871),(1700,1507497),(1701,1085498366308491409),(1702,132506117669015),(1703,124806986391724),(1704,6899861494274374975636),(1705,1098978376717500568),(1706,134156727967954),(1707,810742502202212376),(1708,1053941280395296874),(1709,824254950418882710),(1710,1094503917034250410),(1711,1026919682631098536),(1712,10469466139),(1713,157240632238112),(1714,702640713217318928),(1715,1288152645173207072),(1716,123152483745867),(1717,6899884008966661201952),(1718,1085491767225467048),(1719,1085491767225417775),(1720,1071952929722081323),(1721,128655343706227),(1722,1067478468093370536),(1723,1008905284121591904),(1724,133056477577287),(1725,12323478983612450865206),(1726,32342160285460898355871769),(1727,3357573160184586780704),(1728,1053939631262097546),(1729,9335079445722031136913),(1730,1441214007192444960),(1731,175925887426585),(1732,68915671629080378624622727),(1733,197919140020263),(1734,72846562331424015296880810),(1735,101716973510795),(1736,62870636662092568835793031),(1737,12987070831177367224352),(1738,1067475719515660461),(1739,1089973374606598168),(1740,4612095891077146583065),(1741,5111721881337825933207185560600721),(1742,6936696433977169379421),(1743,227057070923835),(1744,3948013091778749390880),(1745,481938492617351185),(1746,13356212891979453653066),(1747,6863017558368784269427),(1748,123315045737123898500644930),(1749,846779546430816403),(1750,37783101309056310470631456),(1751,302093036586957497344790380576),(1752,66496823744058005826723980),(1753,224305204486150),(1754,21763284487978060213207046),(1755,6604497381671714619434),(1756,2474746155720355867792517684805664),(1757,8412728729584243286161),(1758,1094507215904841937),(1759,1855545175393927200),(1760,1071953480082866215),(1761,15033663521),(1762,837755300987248698),(1763,83572548124705),(1764,37782510941179011878092822),(1765,3579082725449594699808),(1766,131953543487662),(1767,157240564908054),(1768,132503701938349),(1769,9335079425928473149594),(1770,139104396075184),(1771,16174620825),(1772,76473598022165837844316305),(1773,139104530170044),(1774,1080949682677350433),(1775,1067482316853862573),(1776,842273747645841542),(1777,12987070839973862924320),(1778,16174129233),(1779,1103507265045233832),(1780,1085491220153893009),(1781,950361788171845811),(1782,1139543212648169648),(1783,12483518599),(1784,133056477839526),(1785,12987016787981905428497),(1786,8966135555398512885942),(1787,1585329197751664672),(1788,30226429389155004641198104),(1789,1071985917487882413),(1790,71939461913135400608907415),(1791,1288131758478802976),(1792,8707655931444491026493),(1793,6936818045460759527558),(1794,1013431976714248337),(1795,5132014178744612506526785484234889),(1796,16241369211),(1797,68915671624575129729958038),(1798,66497856896844568011686036),(1799,130304678666394),(1800,1139542662825083061),(1801,21542207514),(1802,134156727787698),(1803,14020088509750865256508),(1804,27716616262),(1805,1139540460647653546),(1806,102816619479187),(1807,1094503917033963658),(1808,9298230978723720429680),(1809,128105319366710),(1810,131951059804241),(1811,66498483964537087903039633),(1812,16913416315),(1813,76471457997153916479946886),(1814,131956428636193),(1815,481935193276678170),(1816,1135007169910759478),(1817,9298262516566905512115),(1818,133055739568312),(1819,1085498366040023185),(1820,594281946330596737477337415706),(1821,131953878589552),(1822,4501537040867594199072),(1823,74054823978158554413744268),(1824,67705601971703447456710792),(1825,16376045721),(1826,16980025497),(1827,1085468127255675049),(1828,761192459732680849),(1829,15385679000909204119611),(1830,9335133469124001595504),(1831,1062978719843737770),(1832,76472970648195005167239307),(1833,9335061411529963667552),(1834,131951865233441),(1835,535958595448463392),(1836,238050374582301),(1837,531487984055484445),(1838,1058458625931436205),(1839,9298249016214860431504),(1840,8633923006042299809964),(1841,71335294353921087464898728),(1842,270241818984316945),(1843,1360149213027319846),(1844,8855279414832968810608),(1845,134702188167317),(1846,27716223002),(1847,594283156843120110458912424075),(1848,132502896591017),(1849,131951865233435),(1850,4169401060403506962464),(1851,1085470326144581777),(1852,13577884602226021564470),(1853,1080964526017429616),(1854,1630431716156735555),(1855,8412728729586927665309),(1856,1080980472493310064),(1858,12766281934764289785882),(1859,5132034008454924295451044691050513),(1860,720662262310920328),(1861,1139543212648169641),(1862,11843863570073084321824),(1863,123709890822301),(1864,30239791251481),(1865,68008940267284170283630647),(1866,15033122849),(1867,4612194984014522171440),(1868,1089970077414260859),(1869,128657893703713),(1870,1558296054712647739),(1872,1085466478122246234),(1873,10469720097),(1876,37782879880570133010571293),(1881,1818670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134c29283ab17e5 0x38a45cc89fd1c52 0x176c46a44d393fa 0xad2292c59b0b5a) (w 0x134c03688af09ce 0x264e02c88bb0326 0x149632785251c51 0x16b446a88db12a1)) (q (w 0x193c704867d0b36 0x22ec269806d0b02 0x27f471483ad00b2 0x264c41988af099e) (w 0x134c03688af056a 0x133e02c88bb0326 0xe9c1d58bf71871 0x134e2e8824919fa))) (q (q (w 0xa54269858100d9 0x16063278e2913fa 0x14843b189cd0a49 0x133c26f80591176) (w 0xad445745258b02 0x1b426f80591176 0x38a426982b5899e 0x3a62269c64f13fa)) (q (w 0xf1a46dc2af1a06 0x16445d8581045e 0x2352117c4cf09be 0x148422b822f17be) (w 0x38a41e3871f1296 0x137c02c88bb0c9e 0x3a62117c581099e 0x16b415882ad1c36)))) (q (q (q (w 0x27f432782491c52 0x174452a8e4e8b03 0x236c3fc49518492 0x25442d9852508d6) (w 0xe245f1858111aa 0x27f415a8249045e 0x16445d864f1c52 0x22ec0c984d3099e)) (q (w 0x349c3d2405980b2 0x14143f68cfd06fe 0x1afc751818f075a 0x22a47148193114a) (w 0x9242e880590ca2 0x2292117c9fd0c9e 0x63c3f681931b06 0x19444548e29045e))) (q (q (w 0x534286422f80b2 0x86433c87130952 0x176c2ee859b04c6 0xfa46f98763139a) (w 0x11ac28b835f09be 0x218c19e42b585ea 0xb045ff83e98436 0xd0415a8b970cf6)) (q (w 0x11ac6588b31078e 0x8bc42088a71c12 0x2fe41bf8be31c52 0x160445682950492) (w 0x27f432785d119fa 0xad604a80590ca2 0xb045ff8c5307d1 0x174467e8b970cf6))))) (q (q (q (q (w 0x9245fc837f17c6 0xdfc69c8bfe87d3 0x48a267c24917f2 0x316c1118b9d10c6) (w 0x19e42d982c103be 0x13f44b48303099e 0xad445283e90a0a 0x2f8c71488a9012a)) (q (w 0x33f42c0824906fe 0x164328864f0ba2 0x294c31f422393fa 0xabc1558e9918a2) (w 0x174467e82230fda 0x193c02c86510492 0xabc5fb422393fa 0x9245fb42b58492))) (q (q (w 0xe9c1d58e990583 0x27f43278e290446 0x119448d845087d3 0x1c6438e899b139a) (w 0x16041e388ad099f 0xad43f683e9052a 0xe241d383ab1d32 0x164328822f0446)) (q (w 0x88e4fe8e290c9e 0x27f41d383ab1d31 0xa9c456422f9c52 0x87c15a8c5f0fda) (w 0xa5467e828d045e 0x174402c86511c52 0xfa64fe864f0492 0xb064fe82c10c9d)))) (q (q (q (w 0xad43f683e9099d 0xac445689fd0c9e 0xb0602c86510582 0x17441248c530cb5) (w 0xe245f18063173a 0x1fb40ce82c1078e 0x19440ef84cb056a 0x27f4327824900b2)) (q (w 0xb061f482231492 0x21dc6878d43199d 0x210c6928dc71d22 0x22a4714828700c6) (w 0x33f41f482231492 0x2f8c02c86510ba2 0xb041178bf906fe 0xb064fe864f0492))) (q (q (w 0x7ac101814910ed 0x194434082c10e52 0x29244fe864f00b2 0x2c820a4c3e90446) (w 0x482111c3470316 0x19ea04ec123013a 0x1fb445285051bb2 0x3a8c0c78193075a)) (q (w 0x22a471489fd02fe 0x32b2091c0590ca2 0x35ac1bf8129045a 0xfa622d841e8583) (w 0x5e220fc14102cd 0xb0409483890bee 0x22b2267c29d1ad6 0x34a42cd85ad0bb6)))))) (q (q (q (q (q (w 0x193c7148451082a 0x22b2269c0590ca2 0x145e14a829d0ade 0x2ffc292cca11b99) (w 0x16061bf8bf9173a 0xb9e5ff852505cd 0xb9c16b8a1d0f0d 0x160402c86511152)) (q (w 0x27f4714864f0292 0x1b416089fc85cf 0x2292160c2950292 0x149675181930a0a) (w 0x38a42d6867d0582 0xb0602c86510c9e 0xb9c1608a1d0575 0x38a40a48581048a))) (q (q (w 0x3a8215dc64f13fa 0xaec4f689dd0f8e 0x160412280590ca2 0x193c4fe8e290292) (w 0x1d043ce84d28577 0x22644538461006a 0x1b402c86511082 0x115c5a142c18292)) (q (w 0x38a42d68e8b1a52 0xfa422a42e78c9e 0x31b417383ef115a 0x1cdc116805509a6) (w 0x15f409f89ef02f2 0x1b442088990c9e 0x8bc10d82250292 0x273438c899b11c2)))) (q (q (q (w 0xeb475183c70e3a 0x16432889fd1c52 0xaee15d8389052a 0x13ca173c5151b05) (w 0x100c47088270256 0x2cc45828719075a 0x210444c88a7122e 0x2e6474c412b853a)) (q (w 0x4ac1a38a491532 0x38a44fe84df172e 0x64c0a4806d0c9e 0x2b72095c0590ca2) (w 0x17741a183450806 0x1c844e683c91b0a 0x4ac29087690ec6 0x524036829d1082))) (q (q (w 0x4ae02c86510326 0x4ac29180350ed1 0x2264453819308c2 0x524036829d1082) (w 0x4ae02c865110ee 0x3a1c1f4cb5b12d1 0xd43ce85db0b36 0x22a47148d830fda)) (q (w 0x193c4208899114e 0x22940a4806d053a 0x134e02c86510256 0x14542698e911491) (w 0x524036829d10ee 0x164328812b114a 0x1fb41738a4889a7 0x38a426984651d22))))) (q (q (q (q (w 0x524036829d1152 0x194409588a510ee 0x3202091c12300b2 0x37b4593856f045e) (w 0x38a409188ad0b5a 0x16432888a90c9e 0x1e742ee41238576 0xa7423080350257)) (q (w 0x640c98b77115a 0x2264453864f114a 0x1b402c86511082 0xd5c32185670292) (w 0x37643f6422f8246 0x22a40bf818f0a4a 0x25a45cb8d0e8577 0x22a42678d39167a))) (q (q (w 0x52403689fd0c9e 0xd5c31f822f0576 0x38a402c86510246 0x8bc2b588ac845f) (w 0x16432883570c86 0xbd45dd422f8246 0x25144dd820f04b2 0x51215dc2e91386)) (q (w 0x14c1c18713029a 0x83c1c4825905ea 0x25144dd82bb045a 0xaee1af82e91386) (w 0x241412283411b11 0x1adc09480550706 0x134e1af814d075a 0x13ce1c183891b09)))) (q (q (q (w 0x32b4470822d0e32 0x209c602812d02f2 0xaec07288a909a6 0x210414e84cf05ba) (w 0x2292269c57d114e 0x1cdc07185258f6e 0x38a442184d30d2a 0xd43ce87690e82)) (q (w 0xaec07380e91132 0x62c14e84cf05ba 0x229c420814900da 0x27f4704864f0afa) (w 0x164328822f1492 0xb0429240e38246 0x194432780e3049a 0x29240c589fd00b2))) (q (q (w 0x524036829d045e 0xb061aa8d1e81c7 0x3a2c6f68d4314f5 0x27dc3d88cdc899f) (w 0x210c15d824d0a2e 0x382407280ff01fa 0x210445388a90afa 0x27f4091814900da)) (q (w 0x17241178a490316 0x194407188ad0b5a 0x526714864f00b2 0x34a459e87871921) (w 0x1b3439e8451082a 0x320c26784571152 0x16b44fe812316ee 0x16432880e3115a))))))) (q (q (q (q (q (q (w 0x382a15dce290c9e 0x5e40948b550582 0x48c4548c830576 0x8bc524818b13fa) (w 0x194407188ad0b5a 0x524714864f00b2 0x38e58688bc80b3 0xa9c091c8e902f1)) (q (w 0x39bc1368ccc8293 0xcc2e98c0b19d6 0xcd41988b3d00c6 0x311c15687bc845f) (w 0x6ba15dc2d11c8e 0xe0c33e80af02b2 0x1b043c3827104de 0x22b20acc2d10756))) (q (q (w 0x62c40642c185a6 0x141c0a242d38326 0x28320a2cb9716aa 0x10e418844cf853a) (w 0x134e07f8de08623 0xaea28bc3890705 0x172c61542bb848e 0x15be1988cea8a4b)) (q (w 0x16067198e3f1a7d 0x134c2e4c2471361 0x124a117c4d3045e 0x8bc03644a5894a) (w 0x194607d8578845f 0x27242698cdd0286 0x8ac5b1465b8662 0x15e431f862b0c86)))) (q (q (q (w 0x112c608422b82fe 0x50c33e816d0706 0x196c1158b4f0a0a 0x5fc2b784d305a2) (w 0x397c296422b8662 0x2f540b6807b00ea 0x190c2b886510286 0x272426982df0456)) (q (w 0x1ee198817f0ade 0x1ee03d80fb05a5 0x8ae0b7801901c1 0x50c225cb3d19b9) (w 0x2cf43de46519392 0xcc44e482d10b7a 0x190c31f862b1966 0x196e33e83311392))) (q (q (w 0x1ade4678ab91159 0x1afe45b8ab91149 0x562394c6b7014e 0x3ec16887bd19da) (w 0x2cf43de8279057a 0x18c02e850d0882 0x190c315800d0706 0x196c4e4863f0cde)) (q (w 0x15bc117827b0ca2 0x56626982d10662 0x134c0ac837b0895 0x9e20acc3311392) (w 0x160431f42bd8486 0x14361988d4886f7 0x160634284b70ac9 0xbc673982f11379))))) (q (q (q (q (w 0xbc4394829d0d6d 0x190c2c0856713a2 0x1e41bd42f18a66 0x14343de82f10286) (w 0x134c19a82d105be 0x8bc19889c90ade 0x235a03cc15900f6 0x25dc4e686650bb2)) (q (w 0x185c0b986c90d9a 0x33b4360863f1412 0x173c3de80191bf6 0x272407285731536) (w 0x177c4e8856704f6 0x1ac69480590b36 0x2d3c1c1812900c6 0x5643218079049a))) (q (q (w 0x134c00682d105be 0x1ec2b7822f0662 0x5665b983c680f3 0x2acc25c84570e21) (w 0x5ec366873d0a2a 0x5ce31f8d1301ca 0x1e431f8e3300f6 0x1ee19882df05a2)) (q (w 0x1e403d8d3b0cb6 0x18fa03cc3311392 0x190c5b5807b894a 0xcc416f82dd0d0e) (w 0xac504894485e3 0x1ef41368273035e 0xf8c1f3847b167a 0x64169844b1a7e)))) (q (q (q (w 0x2724072863f05e2 0x9ec03c83770712 0xcc4269856f045e 0x3524691402b85a2) (w 0xdd41bb89c90056 0x2bf2015c33100f2 0xac03c8e3502fe 0xb440b9833105be)) (q (w 0xb7c1988e350056 0x1e41bb844b00f2 0xae26983311392 0x370c494814318cd) (w 0x33d445c407982fe 0x103452d41739c4a 0x5fc0568928845f 0x9344fa87d084e7))) (q (q (w 0x1dc67242f18d0a 0xe843ef4077801a 0x2cac5b787bc8663 0x194031838305a2) (w 0x33a405185e286f7 0x23e342808f06f6 0x1504051c5430abd 0x1ec42af437b8d0a)) (q (w 0x9b413885e10706 0xaf2206c2430d0a 0x16ec03e806f06ee 0x6bc03b847d180e) (w 0x23c1f2840d0a2a 0xdec08c87bd0486 0x2cac6758357065e 0x1ef41fe82d105be)))))) (q (q (q (q (q (w 0x2cac675832f06f6 0x80c15d407785a2 0x243a03bc07710ca 0xcbc737408f8406) (w 0x23c3b281e11392 0x23e342802b048e 0xd546a780a30f79 0x78601582d1067a)) (q (w 0xcbc15dc9c91a3d 0x12f20f0c02b03c2 0xb7c01582dd00f6 0xaf619786430aa6) (w 0x26f21bbc5791851 0x27440bc8e73190e 0x1c7c470894b0a2a 0x15e403683770e32))) (q (q (w 0xaf419e834106ae 0x1dc04781e11a02 0x393a03bc6850056 0xc04622408f8492) (w 0x115c2f38e2483c3 0xdde23088d6857b 0x1036334837b8a42 0x2292225ce2f116d)) (q (w 0x28ba23ec88b0cb2 0x164c2c8822d082a 0x8b464b44d38d0a 0x150e2728da28a1b) (w 0x22dc45e8ea91051 0x15be4e8888b114a 0x20c22c0c29d0bb9 0x2d82160c8d70582)))) (q (q (q (w 0x17861aa85df83fa 0x172c2f1cac11a95 0x7946de83fc8ca3 0x8744f38d5e8cb7) (w 0x1aa61a886a88cdf 0x175a394c3570c85 0x5a239bc3f707f6 0xe5c45847658252)) (q (w 0x267c1b784db1556 0x35846b186c912ba 0x17bc2fa8e16872f 0x25744cf897706de) (w 0x1394491813d0d92 0x2b2c48f87668bdf 0x1e96015833c8beb 0x1f1e5db82670fc9))) (q (q (w 0x19bc431cd0d1309 0x87416f8a2b04ce 0x384c1e2466f860e 0x34ac3f281be91b7) (w 0x1f1c2c78a348fcb 0x3360098bb7019a 0xce419f866f103d 0x155c067458f85be)) (q (w 0xb7c066833f0b1e 0x158407f87e4819b 0x19be3d283368aaf 0x351a0fdc1fb06aa) (w 0x78c3278e6106a2 0x1e941d380c48f4b 0x99c2f08d588f4b 0x2bba2f0c7a50c9e))))) (q (q (q (q (w 0x289c0ca88e981ca 0xd041a9821d1026 0x177c3278a2b0252 0xeac1d68d59105e) (w 0x1e9432785e1018a 0xd546ac41958712 0x34ac3d2823d1a8e 0x193a2efc64f032a)) (q (w 0x23bc14245578aae 0x31423a8c808bc3 0x204c41787f51a42 0x3a6c0c58185031e) (w 0xd0446085e102fe 0x7ac2b08d81045a 0x34ac1358557144e 0x6542ef806d1cc2))) (q (q (w 0x1f9419c45578c9e 0x6542b085571a5e 0x15843f241958c9e 0x2edc3e382508aaf) (w 0x2ee451a81c30406 0x7f400a45df8c9e 0x31445483a70756 0x2d8419c85570bbe)) (q (w 0x65432a864f1a5e 0xe247518aee8bbf 0x3fc094835f12c2 0x19543278d2b1456) (w 0x3942ef8341032a 0x15162a28d748bc3 0x99c1aa88631abd 0x178407f8557060e)))) (q (q (q (w 0x29ea2f0c5df0c9e 0x1e966958c510756 0x9443e3c26b18e1 0x3143d2806906f2) (w 0x163c2ef8a27043a 0x65432a864f0bc2 0x17841018a26832b 0x65649081950c9e)) (q (w 0x18320a8c63502a1 0xd3c07943798c42 0x177e2e9899c81e7 0x2f9a217c42f0e9d) (w 0x195467d45e18ba6 0x1e9632c8ce28e9f 0x23a3f2c18b1d21 0x21945bc408f9bbe))) (q (q (w 0x23be4bf8c8090c7 0x66247bc19111ed 0x6940ad4199830a 0x246e2e58d8c82b7) (w 0x13248fc5151441 0x195410a404d87c6 0x17be32985ee842b 0x512353c25b0d4d)) (q (w 0x2bd4452414583ca 0xcae32a832a92a3 0xa3a30ec3bd0c39 0x16224b0c2490ba2) (w 0x11dc0264589831e 0x25fe2e58c9a809b 0x48a195c4e50655 0xdc71041238536)))))))) (q (q (q (q (q (q (q (w 0x174c3fd8291054e 0x261614a82050bbe 0x27924c9ce3110fd 0x267664880f10ca2) (w 0x27261d583a71a19 0x31c20d8c1b1024d 0x27241f6867b088e 0x277631085730ae2)) (q (w 0x19ea4f2cb0f02f5 0x27744d149c99392 0x3143138921132a 0x12e2313c64f130e) (w 0x8d433649878c0a 0x65416f89208cdb 0x26a46738014832b 0x13540948d9c93bb))) (q (q (w 0x1a144ee49ed89ba 0x27be6b08c5693bb 0x190a4fbc1eb0cdd 0x80c03645518aa2) (w 0x35a409e885293fb 0x10644444a21914a 0x28b62b389de944f 0x22aa211c4390845)) (q (w 0x3f40ec4a2f9646 0x321c1604a3581fe 0x25322b7c9d10ade 0x19f41c483711b0a) (w 0x1c643af856f0b7a 0x358c36488e112ba 0x32421b8cc4f1ac2 0xf1c33582950b36)))) (q (q (q (w 0x267c4bb87191d0a 0x35846b186c911c2 0x24842bc87d31366 0x2a7c0c0880c8adf) (w 0x15be4e8856e8303 0xab42f38ce10b29 0x16f62d78241125e 0x1362427c84f09b1)) (q (w 0xc1c4c1492f890a 0x24924a6c6290cf6 0x27723ddc3910f76 0x5ac2bc4a499ce2) (w 0x3ac43b4a5382fe 0x1fc0b74a559016 0x2ae65c08e8494b7 0x52c0a3805d02e1))) (q (q (w 0x16962d2816a828f 0x234c4588003112d 0x1bfe34286fe95bb 0xd7425e86090c7d) (w 0xb8c16f8101149a 0xb044e88aba8c13 0x154c4878a9f00da 0xde42d185670ad6)) (q (w 0x46437f86090962 0x2c7c3de892b07da 0x276c28a8685149a 0x3902304c2df137e) (w 0x39ac5d18abb809e 0x157449584b70232 0x1a1458f85150032 0x2bbe4df8a4d0f7a))))) (q (q (q (q (w 0x2e8c735804f0361 0x1ef400c86850232 0x11842728a928363 0x210c4b2878f0b3a) (w 0x159c31c81b10f4e 0xde430b80c515de 0x1a1458f82e30c1a 0x29343de8dd1011e)) (q (w 0x14543048019137e 0x2e8c1818aba8363 0x6c4259892b0232 0x1a145268b1f0f7a) (w 0x182400c89bf13b6 0x8945fb41b18a2a 0x2e8c3a843038bc2 0x1ef408c808f1ba2))) (q (q (w 0x1a1400c82470606 0x14540d88847137e 0xd1c1e0408f85c6 0x35a437f88b68607) (w 0xfbc1f9845507da 0x1cf438c8303182e 0x6040bb86cd11c2 0x1ef408c8243137a)) (q (w 0x211c4df89db0d0a 0x23c40680eb05c6 0x14540d882df10f2 0x62c0bd408f949a) (w 0xc920d8c80d01d6 0xc0e3658699068e 0x21e440680eb0362 0xb0c181817a8bc3)))) (q (q (q (w 0x15940f580eb031a 0x1fc05843038d0a 0x1c2c3f388210163 0x35ec43f845708c6) (w 0xa1414a822d1c3e 0x267c379873d0506 0x182643b86c90d9a 0x208409483a91c19)) (q (w 0x21dc3048bfb02f2 0xb7c016818d0606 0xc0e342856503d6 0x9a4585886d0705) (w 0x5e2304c3a900fe 0x5bc0b8812902fe 0x1ff2304c3a90c12 0x18263048a9f17f6))) (q (q (w 0x1ff422b80b10fb9 0x106438584511552 0xa541168e1f1026 0x1bcc39e8283050a) (w 0x182436486cd133e 0x3401683031016 0xb8c4ed80e1184a 0x7fc3de85e1005e)) (q (w 0xfd42b281eb137e 0x31bc00c806d0d0a 0x145416182df011e 0x2c607189a0811f) (w 0x21422b84270899 0x2dcc2cd84d71312 0x385c3328e2d0712 0x1f0c05884e513be)))))) (q (q (q (q (q (w 0x13743aa89550e7a 0x312c09485670832 0x277c45643038c4e 0xc0e2b383031162) (w 0x3a6c46787c909b1 0x4a418188ab09ee 0xf02181c6271896 0x64c0bc43c1847a)) (q (w 0xfb4181879d121a 0xb458f89950ad6 0x4a43078617137e 0x1a14258855d1896) (w 0xc0e28a8615090a 0x135e1d58d090cf9 0x1a144fa82451c3d 0x27646d2837e8bc3))) (q (q (w 0x13744e887550752 0x171445b8419042a 0x31445288bd1172 0x135c2b585e10606) (w 0x87c61b8c4b0252 0x12c430b855d0aca 0x23c30a860f090a 0x276c01685150d0a)) (q (w 0x1204226408f937e 0x17457b82ab04e2 0x32d40a58c17047e 0x2f0c3f6405d9bde) (w 0x13da11fc7e90ff6 0xc45c08cc91d2e 0x24a4712823f10a6 0x19c14782950556)))) (q (q (q (w 0x2f1c4444031882a 0x2a4c27b89d309ca 0x38944ac8b811992 0x38e445643039252) (w 0x1b344e68a650bc3 0x166c494830302f2 0x1bc0448481089a 0x3403e8c170062)) (q (w 0x157410f8c370ace 0x24c44bc40318aca 0x1064058406f9616 0x1b3427b84e50e7a) (w 0x2a7a03ec179109e 0x22b2058c17f02d2 0x1b3445588b1187e 0x20c058817900fa))) (q (q (w 0x25642b5856700de 0x2954336406f932a 0x224203ec8ab1112 0x2c609e84e50a02) (w 0x2c4405818d00f9 0x1bc5c08cc908c2 0x762037c9950ad6 0x185c6378a510062)) (q (w 0x18e419c805d132a 0x2c7c1f684b30c1e 0x87c61b856b13b6 0x12c42b289bf0aba) (w 0xb404786150922 0x1ba018c6850a2a 0xc400c806d01c2 0xce402e81eb090a))))) (q (q (q (q (w 0xfb4259860f0c72 0x30dc2b589db163e 0x15944df855d043e 0x23c30a84910962) (w 0xc63428515005a 0x281c0998d7f053d 0x3840c986c102de 0x640368c25005e)) (q (w 0x9041328267037e 0x10e421f8421045a 0x12140188aaf1aba 0x1744ca81eb0ace) (w 0x12cc30786390672 0x15ac4ed8b1f07da 0x26fc2ae821f186e 0x185424884b10aca))) (q (q (w 0x1a1428a802d011e 0x99c1158828805f 0x16d4269843f0482 0x1c92018caaf1aba) (w 0x27642eb8bf108be 0x13742748755139a 0x171445b8d69042a 0x22f445c813d0062)) (q (w 0x22cc44d88a51116 0xce4214805d005e 0x15ac31c83ed12b2 0x14542f68b1f132a) (w 0x121404789db005a 0x183c30b84910966 0x157410f8c370ace 0x18542588565137e)))) (q (q (q (w 0x4f467c402f8d0a 0x233c00188928063 0xcbc31f4003915a 0x124417285651972) (w 0x1a14047802f0962 0x1be56f867680bb 0x159431c84b70679 0x190a03ec6850abe)) (q (w 0xcbc25e80b18aa6 0xbc306807d066a 0x1741bc407d80ba 0x254434e870e8267) (w 0xcac44941d986da 0x222c44488971122 0x8520ecc95903b2 0x224444988230262))) (q (q (w 0x27a210ac889112e 0x370c10a8d611366 0x2d1210ac95913a2 0x2142d2816f034a) (w 0x1454342835d042a 0x8561a08209005a 0x24b2115c2411c3d 0x2c411582150b76)) (q (w 0x2c634282090aa6 0x27440ec89b30fa5 0x8b4133816914a6 0x113414684570142) (w 0x23404182ab013a 0x14543428c850f26 0xdc2041c427005a 0xb428a818112b2))))))) (q (q (q (q (q (q (w 0x1e442c0815c8303 0x114c3a0899b121a 0x5fc136816108ae 0x2140b4816f0366) (w 0x1b404980510302 0xb428a80830032 0x32b41cb8c9c8107 0x370c36089d11412)) (q (w 0x1b4049816f00a2 0x8b413282670032 0x8ac20a822f087e 0x18e40418aaf1c3e) (w 0x2c42af85670ad6 0x1ef41f684bd07de 0x4cc4ac8a4d163e 0x4c06780c70196))) (q (q (w 0x185c03e8c0d001e 0xbc161805d0c1a 0x145434289bf011e 0x224a017c9db005a) (w 0x14646b88ad0f76 0x1d7c332837b1179 0x17636488e112ee 0x185203ecd631bfd)) (q (w 0x2a3a041c49105c6 0x14445c408f8436 0x2c6209890a80a3 0x1e92031c0630295) (w 0x22c444b88d30832 0x22ac3dd8890818f 0x210c3dd883e819f 0x4ce044884712ca)))) (q (q (q (w 0x52e45b8a211115 0x34ca0b0c067084d 0x1744bb875f081a 0x23202ec6c911c2) (w 0x22c20c0c00f0026 0x235c07181d9997a 0x6442318b6881c7 0x5fc0b68dc2842b)) (q (w 0x8be23088528457 0x214a14fc44b1149 0x22dc20c88b919ea 0xbb44af4303914a) (w 0x38bc4588877115a 0x23da176c9290da2 0xb8c1768c6509ee 0x3894062829505be))) (q (q (w 0xaac49485410606 0x310c67985351a1a 0x272468685150d0a 0x4a4016802f0c0e) (w 0x14d401742ed8706 0xcd651688ac8657 0x148427b84e50c76 0x23840ec89cd0ebe)) (q (w 0xdb60bc88530d9a 0x235c45684e50d6d 0xdb60c9836d08c2 0x22dc45c86d50361) (w 0xdc645288bd10f2 0xcac54a851506da 0xe0c09482ed0032 0x272416f852f0a2a))))) (q (q (q (q (w 0xbb6016802f0c0e 0x295464384e501c5 0x1b3c071c17b02ba 0x1a0c3ec875f0e7a) (w 0x38a1b6c0c511f6 0x38e367873f1296 0x23e40ec8cf109ed 0xdee47e80e513ca)) (q (w 0xdec456874f119d 0x14541b680e30f06 0x6464883710326 0x91411e826b0f0e) (w 0x14bc28a82ed045a 0xb7c3058d0d0a82 0xb401786071392 0xa342a6863a81c7))) (q (q (w 0xb7c3428d530032 0x181c4e48c0906ea 0x343407183a9005a 0x5e2071c02f0a2a) (w 0xbb6062805d80ba 0x33941b6ca091959 0x24c11682690f0e 0xbb41c4898906fe)) (q (w 0xd740d7863f0c2e 0x4a42a0801900da 0xb426b89d10656 0x38c6258c050a2a) (w 0x1720d7c02f1a1a 0xe2424886110c2e 0x8f46a0837f0386 0x3140948685035e)))) (q (q (q (w 0xb426b89d10656 0x38c6258c050a2a 0x168a02ec02f1a1a 0x6be2b58dd10032) (w 0x27343a785811159 0x1b2436684f713fe 0x39422b817702ea 0x188c1f684bd089a)) (q (w 0x18fc2b385710c0a 0x1504297802d0b46 0x9a400c806d06ba 0xfd4116823d04d6) (w 0xea45a0842706fe 0x14540d7805d1a02 0x38c26b8c4b0252 0xbc195802d1a1a))) (q (q (w 0xff445c405d8326 0xa7c4ff845717e2 0x229400c81b10d92 0x27443bf41af916e) (w 0xdfc45c83890752 0x14bc0d7823d1ba2 0x22940178c4b0252 0x21e401684d7117a)) (q (w 0x620d7c515116e 0xea4406837f047a 0x1740d78dc30316 0x38c0178d0d0a2a) (w 0xff4160405d8656 0x1d7c2908c8708ae 0x274435f817911c2 0x17456c8b411b86)))))) (q (q (q (q (q (w 0x135c62581290a2a 0xcac0168d0d01c6 0x35f43f4405d805e 0x38e3f387dd0fea) (w 0x23dc6d1813d1121 0x2e0442940e381c6 0x13dc272841919be 0x27fc3a740e381c6)) (q (w 0x22dc6b382350d92 0x2a720d7c8a51116 0x34340d8cddb04ea 0x289a134c02d005e) (w 0x33c2ce8aff178e 0x24a4712823f00a2 0x222c09e830285db 0x38bc4694303914a))) (q (q (w 0xbb41b8c8b11702 0xaac49483031c4a 0x22b2176c295055a 0x22243f68bc71922) (w 0x2e9c717437b9156 0x392c44843979b46 0x14843b08397081b 0xaf41b8837b09ca)) (q (w 0x52c3508302857b 0xd0c43542bd857a 0x1c843978b8d170e 0x116c3bf878509d2) (w 0x34cc45c858508be 0x226c45984570bce 0xe4445b8419108a 0x222c09e829f117a)))) (q (q (q (w 0xc0e49088a510f2 0x2aac09481a51735 0x10345628aa10832 0x14843af876112aa) (w 0x25dc24c437189ca 0xdee29087611922 0x2fbc0b6898d0385 0x22220e1c1a500fe)) (q (w 0x255455c837106f6 0x1d5a1b8c5210ebe 0x20c451b8d110642 0x11844498881119e) (w 0x115c2f38b8f06ee 0xaf4490830306e2 0x177c0e189d105da 0xdc6176852f057a))) (q (q (w 0x24a46e185df0385 0x124407a84bc8387 0x321410285590266 0xb417681c306e2) (w 0xdde28a80190d0a 0x267c4bb866b1571 0x1f462789b30d92 0x190a1bdc92113a2)) (q (w 0xdec0b7816d0236 0x15341bb818115ee 0x151413b8c85051e 0x1a140e183710b36) (w 0x6413482ed005a 0x14540178d0d00ba 0x44c57b85a48237 0x181425e80f5022e))))) (q (q (q (q (w 0xb434286430c76 0x145400c805d005e 0xedc146854d0ab2 0x9a4176811b04ce) (w 0x1740178d0d0d0a 0x8fa089c5150032 0x44a08bc7ef1c4a 0xbb2089c02f0a6a)) (q (w 0x12aa08dcd0d0a6a 0xa3c0c0837b15ee 0x166c13a854504ee 0x46c0e1c535057a) (w 0x6cc5858d0d0d0a 0x21dc3f2880a8237 0x2c2c29781af01c6 0xbc08d806d0a6a))) (q (q (w 0x38e28a811300ba 0x38425682e51c29 0x9d413b817117de 0xb4342856f057a) (w 0x2c2c02e802f1a1a 0xa5428a81130366 0xbc29a80e31412 0x3840e1806c81c3)) (q (w 0x2c2c0d980e3052a 0xbc68685150d0a 0x12f2070c11300ba 0x12f2071c4910186) (w 0xdec071816f0192 0x9dc13a859b005a 0x4cc2488c850ab2 0x1743428545051e)))) (q (q (q (w 0x343415585350bbe 0x32628a80e1005e 0x2fba071c7e51019 0x330413381bf0142) (w 0x1fc2a6891b17ca 0x177c2b785e50bce 0x764117411b8556 0xd1c22441339702)) (q (w 0x222452a880b02f6 0x1df45f841c390ee 0x8be2728c870ebe 0x70e09980cf0386) (w 0x32408d80510606 0x14bc01685150d0a 0xaac29a811300ba 0x32601780e11a1a))) (q (q (w 0x46e444822f1121 0x1d3c07588dd0f09 0x221444b88d31032 0x14d40d7422f9162) (w 0x307c117423f8a5e 0x70c3288050845f 0xb4c11f852f0a6a 0x343407080c900da)) (q (w 0x44c169805d005e 0x343401681b10a2a 0xb40d840c9805e 0x1f34390896281c3) (w 0x241c3dd8499115a 0xd046db41138722 0xa3463f822d07d6 0x1a1410182ed1982))))))))) (q (q (q (q (q (q (q (q (w 0x178c00141c38a2a 0x70c0368dad145e 0x44c27b84e50722 0xe18986850bda) (w 0x150c44985e30fd1 0xc44488910236 0xe29a852f0d0a 0xbb4648813311ad)) (q (w 0xc56e806d1b2a 0x14d418985150bda 0x118448a811a8007 0x1460678051053a) (w 0xe28a82d30005 0x102c10182ed1bf9 0x6bc09e839100da 0xc45288bd1116))) (q (q (w 0xb4c07089590a6a 0xe29785150d0a 0xbb466082f70381 0x181c30582e10cee) (w 0x14d46ca820312ea 0x145400c802d0d0a 0x174064800301f6 0x2222001c02f1a1a)) (q (w 0x38c43c405d970e 0xa064c8b9053a 0x14411740cf967a 0x33c00185731346) (w 0x14bc169832b035e 0x3522028c515005e 0x14403680e19916 0x14619580030d0a)))) (q (q (q (w 0x1a1402880e10031 0x14619580030a2a 0x236c4708dbf16e5 0x27441dd812902f2) (w 0xb4c2b989a30682 0x1446a4851506b6 0xbc0018a310c0e 0xf1470c871881c3)) (q (w 0x2041c4844d08ae 0xfbc01680e1126e 0x2b1c1f983ed0682 0x58428a835b05a6) (w 0x2f840ee89a30b82 0x1b841108cc1011a 0x1442a086851a92 0xc0fc85731a6a))) (q (q (w 0x1152070c02f0656 0x22dc6b4874f165e 0x314c11680e1114a 0x1a145f08d4907de) (w 0xcac001852f0a2a 0xd046a440e1805e 0x114c3a08721122e 0x26945b240e388c2)) (q (w 0x38e07188ad02ba 0x203c3ff87471b5d 0x44e14e87e50dde 0x21ec6bd80350e81) (w 0xa7408988771072 0x145416980c908c2 0xc941618e608227 0x1d3c6c3827d0712))))) (q (q (q (q (w 0x23844ff86990e32 0x1f941a386c90d96 0x2054440815d01d6 0xf2c08988ad119e) (w 0xc0ee852f01c6 0xb4c028802f0656 0x38400c806d0192 0x33aa017c515019e)) (q (w 0xba028c5130442 0xbc028800318fa 0x2532001c0030656 0x271a017c003005a) (w 0x373c0b7405181d6 0x1fbc3c28081121a 0x22e41f6858917e2 0x14d45e88571116e))) (q (q (w 0xb4c0758d991052 0xc241ac8879101a 0x18fc39c8341060e 0x14bc242848d0c76) (w 0x18940f3860f0c22 0xbc45e802d0006 0x18945428515114a 0x390c00140c98006)) (q (w 0x352067c0030c4a 0x124416d40d581ea 0x238403e40e18006 0xf144e580e38e32) (w 0x370c31f8341060e 0x1454001862501c2 0x44e0018625150a 0x26cc41183a1112d)))) (q (q (q (w 0x46c16c89ca8237 0x38401781130712 0x1a32017c0030c4a 0x1b34379828503d6) (w 0x6403682d302f2 0x504116824903b6 0x26241c0837f0252 0x14543428959074a)) (q (w 0x386313802f0006 0x382089c629194d 0xbc089895905b2 0x2a12070c02d0006) (w 0x5aa099c003060a 0x2f445c74147828e 0x12144278a5502ea 0x2614582416194da))) (q (q (w 0x14d44d08e6108c2 0x34f445641af8ace 0x23945e886cd0cc6 0x21dc52a880b02ee) (w 0x78c0b081af09ca 0xd045fa83810252 0x18ec2b3863f06b2 0xe045fa8b410c4a)) (q (w 0x44c0708133074a 0xc064802f005a 0x2e1c1a0808682c3 0xb408988b11112) (w 0x21e0b08003005e 0x3a7426a84191671 0x70e5e88892835f 0xd640edc0eb1029)))))) (q (q (q (q (q (w 0x18fc31d8bd11c46 0x1d7c64381c31496 0x6bc3ac8955121a 0x4cc3078611090a) (w 0x58400180c901c2 0x22b2070c0030c4a 0x21c483871f02c6 0x32407088b11112)) (q (w 0xb4001802f0226 0x2f4419a40e182c2 0x273429a84f70c76 0x21c312871d0c1e) (w 0x44c07081331162 0x3240168003005e 0x14d424280c6810f 0x1394312860f0c22))) (q (q (w 0x3240b080e1010e 0xb4001802f0226 0x33c169402f8266 0xa017c515005e) (w 0x2302001c02f0e72 0x312017c8a90caa 0x28c2043c059153a 0xeac3de80870ce2)) (q (w 0x16431382d9018a 0x3146ed802f1242 0xbe02c802d00b2 0x75c435834b0791) (w 0x21e6fc872d0e5e 0x31e2c885450b31 0xd3c07980f71985 0x22a432c888e8193)))) (q (q (q (w 0x38616a8c2e819f 0x38406785070765 0x248465780591242 0x3ce33a80590c42) (w 0x3cc60e84a31aa9 0x2484067850712d2 0x162067c0590c42 0x33e4ac80cf08da)) (q (w 0x162079c4611125 0x1f5c4ac40f78006 0x384649411380b2 0x6c438089210226) (w 0x33e02c80cf12b2 0x36a2070c24b1a29 0x44e28f852308ba 0x19ac5e682610d45))) (q (q (w 0x4ce1e383c50426 0x107a0b0c3ff04bd 0xd5c57c416381b2 0x22d443f41af81f6) (w 0x70e44088210fce 0x25a2117c26d17e5 0x31c428a8b1707e6 0x13f4136827103ca)) (q (w 0xc2408f422f845e 0x19c63a423f824a 0x9a66b08c9c84bf 0x189a13bcac902ed) (w 0x14440b42bd8586 0x113216ac0591106 0x63c0a442d980ce 0xb6e0c787e68293))))) (q (q (q (q (w 0xd2172ccd910ed 0x227c50487f7031e 0x2b32176c8511186 0x129425d42f788ca) (w 0xdfc0158bf900de 0x14541d5867d04d6 0xc0e14e85da80df 0x794184c51507d1)) (q (w 0x1f1c695406f80de 0x3052037c3ab00de 0x78634289f903c2 0x3c2192cd5b14d5) (w 0x324a195cc910886 0x260c3eb8865060e 0x30045a343359bb6 0x173c29a800307e6))) (q (q (w 0xdde2e78c4c86e3 0x147219ac1b10669 0x1cf44a5845307f2 0xdee22e86830fb2) (w 0x1fda1cbc99b18c5 0x2b6c49f43b3831e 0x118c0cf8902876f 0xeee09e84dc833f)) (q (w 0xd21f4c9090bb9 0xa6c01a440d9142 0x6560ca80588827 0x292a20fc4130f5d) (w 0x336a213cb8711c6 0x6a46dd4439801e 0xf1414a8e00887f 0x111c0b644498792)))) (q (q (q (w 0x297a042c08504f2 0x192c40c4279853a 0xab4623444b9016 0x14aa100c201047a) (w 0x11b628a8865123e 0x14ac48f81851059 0x370c28a825702fe 0x3ec23682568903)) (q (w 0x12ae2bc8dc302fe 0x2842258c29d15a1 0x171c2c944b383be 0x115c5598172896f) (w 0x135e15387f489a7 0xfb420489871635 0x26b42e58003150e 0x2b0454a89a307da))) (q (q (w 0x15ac2e58ce90656 0x30dc68685248657 0x2c001893c89d3 0xe442d344f78c6a) (w 0x18fc060861289fb 0x30624686230976 0x14062bb89f10c85 0x1fea289c0eb1495)) (q (w 0x2e1c1e488d7054e 0x325400180c08a3b 0x1552060c003091a 0x14c45d0452f8006) (w 0x1a4c4b887710c32 0x303a2a0c41b0832 0x35e422945458ba6 0xfc04d4287850e))))))) (q (q (q (q (q (q (w 0x6ec3a7884c8aab 0x351468d455d836e 0x12de12485d1096e 0x157e005864f0f5d) (w 0xbbc193827d143d 0x2b9c14b82990e26 0x23442af8705196e 0xeb433e859b0b5a)) (q (w 0x137c463885506be 0x139446c84e71066 0x21bc1a384b111aa 0x240a13ec1a10016) (w 0x1a5c3968a1508ba 0xa5c14c838b17b6 0xd1c0d08cb715ce 0x1384271827d112a))) (q (q (w 0x21bc46388a110aa 0x1ae465b427d8016 0xd1c25888d516d2 0x205c0d0800b10de) (w 0x22bc02c881704fa 0x22544fb8e6684fb 0x2714043838d04b2 0xd041a486f30e32)) (q (w 0x12c471e868311f6 0x231c4508855053a 0x130c0d0886f0016 0x2afc50a4087898a) (w 0x17ca177c1a11b26 0x15be2dc85eb0c72 0x2da431584df0cfd 0x23642b78457194a)))) (q (q (q (w 0xa5414c838905de 0xd541e48b111872 0x228442a834106a2 0x68443788c9118e) (w 0x23ec38c87d91296 0x252c3ba8ceb0016 0x220c0d0800b0fb2 0x205c02c88af04fa)) (q (w 0x22544fb827e85df 0x9fe437838d04b2 0x240c270845d0e5d 0x252c3ba8a151202) (w 0x9fc473456f8fb2 0x1a0c379886f052e 0x21c489427f8016 0x9f444182ef11aa))) (q (q (w 0x205c0d0800b00b2 0x9f620687ae810f 0x1f6408586b10135 0xa6c0d0819f0fc6) (w 0x21bc005805908c6 0x21e40b80870ff2 0x2b42177c0590961 0x9f22c0c00b00b2)) (q (w 0x2c463885500b2 0x1fe40ce886f0536 0xbbc46a427d902e 0x205c0c5858085df) (w 0x16260438c348b03 0x20cc1d0805915cd 0x37b446c85890352 0x2c23c8581052a))))) (q (q (q (q (w 0x205c04388bb0316 0x21bc00582ef04fa 0x5e213ec8170316 0x3a436781d717a6) (w 0x21544e387d904fe 0x62c00588c71142 0x220c1a4834b0682 0x1644578817068e)) (q (w 0xe64573427d84fa 0x4b43448bcf0692 0x3a428a843f1066 0x271c01a817901ce) (w 0x2434327800b1192 0x228446384130ff2 0x22ec0c5855f10aa 0x21bc13e8817010e))) (q (q (w 0x231c42a840c810f 0x262c00587af10de 0x1fe40d58de8825b 0x4b414e829b11aa) (w 0x16428a808710de 0xa7402c8dae825b 0x2c46388a110aa 0x9f6096842f10de)) (q (w 0x5ac1a0838915cd 0x13461c427f8242 0x2dc1f6803700fe 0x23240238471016a) (w 0x5941674037834a 0x1241f68c39010a 0x2dc03280670096 0xdc3ae80750166)))) (q (q (q (w 0x36406f80dd194a 0x1cba01bc1a51192 0x116455f8d9b092a 0x2da41bd88d90712) (w 0xd0426f850715ce 0xdc646812104fe 0x22ec04388c9034a 0x271c072827d11aa)) (q (w 0x228401a8299052a 0x4a446388550f5e 0x4b4217886f02f2 0xde00587d90d9e) (w 0xdc026cae31065 0x2c3ec86cf02f2 0xde02c812d085e 0xe7c05d813b042d))) (q (q (w 0x5ec0bc809b179a 0x1acc4bb89d5078e 0x1da43b08721121a 0x21614d84e50a42) (w 0xdc3fc8059083d 0x2c46388a110aa 0xde096842f10de 0xca2043cbe31129)) (q (w 0x1c140758acb06c2 0xa541e340b58f5e 0x5965938ada825b 0x1b4210bcc871175) (w 0x27213ec00b01ee 0x2243ae80d901ca 0x2252045c0370116 0xcb41618369093e)))))) (q (q (q (q (q (w 0x119c36588830d32 0x22c4e3817b0c9e 0x2c147828d03d6 0x9f40948685006e) (w 0x22e28a88bb0326 0x278a04ec2b91129 0x115c230827f8b36 0x9244688c63143e)) (q (w 0x1cf44578d17112a 0x22c11680f70d06 0x64c34280370016 0xaa2045c5151176) (w 0x30e4631820b08c2 0x1be468d89e711a2 0x22bc68b8bd3112a 0x9ec450885501de))) (q (q (w 0x64c13e8129006e 0x22ec07b86830e7a 0x2782147c00b0a2a 0x97414788831ab6) (w 0x3dc5738ad10712 0x64c01b800b01ca 0x22c1a085151176 0xd4c4f0428f8ff2)) (q (w 0x193c1b485828573 0x30e462989c712de 0xa3c15c888306b2 0xdc005808b0682) (w 0x22ec0c9827d0d0a 0x9f402687f90a2a 0x13628a88bb0326 0x22bc55484cd0429)))) (q (q (q (w 0x1a0c39e819304fa 0x22e00585151176 0x132147c0e502f5 0x2b42026c0590116) (w 0x159c00586430682 0x23ec3c882950bba 0x145445d81930016 0x5bc03880988117)) (q (w 0x53c61c883301ba 0x4b415887f90712 0x137c04588d50566 0x9f4094803716d2) (w 0x1ab438c82950326 0x22ec026805911f6 0x22ea038c00b0a2a 0x2eca045c51517d6))) (q (q (w 0x13401b808b0566 0x13603885151176 0x6cc1a08ccb02d5 0x2da2038c00b15a2) (w 0x145445d81930116 0x19bc02d408b8016 0x20cc0388c390436 0x220c04584df029e)) (q (w 0x2b4465b83890682 0xdc005809511ce 0x22ec0c9827d0252 0xa5402688170a2a) (w 0x2ebc419405b80b2 0x1c65c683a1112a 0x236410b84df15a9 0x30e41c4888300e2))))) (q (q (q (q (w 0xabc4738cb711aa 0x1d7c02d87f90566 0xa5402c88fb0e32 0x9f409480370016) (w 0x205c28a88bb0326 0x2a9416a405b809a 0x145445d804d0326 0xd9c04340718016)) (q (w 0xe2409480370c9e 0x22e28a86bc810f 0x1164643827f05f9 0x2da4480845707fe) (w 0x1f0c03888d90116 0x228404388fb0ebe 0x9f4342800b118e 0x16c28a88bb0326))) (q (q (w 0x130c218887080e3 0x2404334866b07fe 0x1f0c40b88a116d2 0x31dc00588bb11f6) (w 0x22e28a88bb0326 0x191c24f83011a35 0xdc46c808b0c9e 0x22ec0c9827d0252)) (q (w 0xbac02d804d0a2a 0x361c441408b80e2 0x16447d8719154a 0x205c00580710116) (w 0x7dc4414071809a 0x16447d87191b0e 0x13440b80370016 0x22e0388c3900b6)))) (q (q (q (w 0x1b3c0fb89351105 0x2c04580870fb2 0x22ec0c9827d006e 0x16c02688170a2a) (w 0x2252005c0711872 0x4c409e8833187a 0x9b445780371192 0x22ec0c9827d0d0a)) (q (w 0x13600581dd0a2a 0x1a1401b8c430139 0x145445d819304fa 0x27202dc04d0016) (w 0x13402d82650706 0x64c13e81290016 0x25d2005c5151176 0x260450a404d85fe))) (q (q (w 0x1c62b58c4880b7 0x33aa043c1651bd9 0x1c22045ca950616 0x2c667409988be) (w 0x3104630400b806e 0x2760c4817a806f 0x33ba096c43f0fb9 0x2c544d1414f8586)) (q (w 0x4bc3fe4165866a 0x1f742fa816b887e 0x145440883c7054e 0x33120b7ca59102a) (w 0xef43fe85dd0a0a 0x296440a8515071e 0x1f740b581ec8313 0xf1c0b782a7100a)))))))) (q (q (q (q (q (w 0xd0432185670312 0x296440a85151022 0x5ae6cf87910e32 0x2b443fe82a70259) (w 0x205428a88110f82 0x367c38c816b14b2 0x5ae2828528825b 0x4b40c4c17f0af2)) (q (w 0x14a2096c00b0a2a 0x20440bf85790336 0x63c5a941b38a2a 0x5bc4024217854e) (w 0x1f04097834103da 0x1f7421f87fd0af2 0xe446cf8719042e 0x1454408812d1032))) (q (q (w 0x4b60058a59102a 0x115c5618567142d 0x66c3ee8527054e 0x23845c487fd087e) (w 0x20641c889630e32 0x296440a85151022 0x4b40d98635100a 0x3684405416f8016)) (q (w 0x17742b389411006 0x85e52c8815054e 0xf2403683411815 0x85c3ce87210826) (w 0xa9c22b88130a66 0x14143ee85271762 0x203c40487ff087e 0x296440a85151022)))) (q (q (q (w 0x2a946ab822f0366 0x2ed44b14217967a 0x5bc10b87fd071e 0x4b431a88050366) (w 0x365c0058a59102a 0x36ec3ee412d900e 0x20440bf8579031e 0x2c04405416f8a2a)) (q (w 0x201c0b786430682 0x31ec15387dc8367 0x6cc2b380c11586 0x2064016852708ae) (w 0x5bc403881102ca 0x145452c8815025a 0x4b640881648183 0x5be1c88bad170d))) (q (q (w 0x14543bf8a9b1025 0x202c26f8a59102a 0x66c3fe41b39032 0x1454408880b0262) (w 0x66a0d9c02d0366 0x6cc1d087fd005a 0x6ce28a88111032 0xb40d988110611)) (q (w 0x2a3454d85c28367 0x31ec0d683ad0cfa 0x14a42938a591022 0x30403785150366) (w 0x296440887b8842f 0x85c1f383e30366 0x202a10bc5151536 0x62465f87fd1cb6))))) (q (q (q (w 0x20140a8800b0a2a 0x193a10dc12d042e 0x104c47d806d198e 0xa9c2ed879d0f22) (w 0x8bc1d68a00845f 0x1f740d6845702a2 0x6242938529100a 0x1ffc09682170436)) (q (w 0x3040d9880f1012 0x4b628a8a59102a 0x20740368cc71025 0x20243ff82a7083e) (w 0x1d5c4054189901e 0x15fc03689611026 0x2ac21f80a10ffa 0x1ebc39081890fba))) (q (q (w 0x296440a80c11022 0x149c22b812d1032 0x14540d9852902fe 0x11bc246852e8157) (w 0x149c4088c7b08ea 0x202a0c4c5150366 0x1f741538aff0832 0x1edc409859d0312)) (w 0x115c40c8a59102a 0x6cc09685150a4e 0x313 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1990879),(3,3874194599633979097127),(5,1982578),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,123160269013145),(20,15532473782929555783687),(21,102816619585687),(22,1990877),(23,1917051),(24,12765696396991528583227),(26,130869909619362316912181280),(27,4501537037571139960902),(29,14899888263),(33,15975704609030874193952),(34,1058470172212674698),(38,833266548525621398),(40,549504029416488985),(44,1982587),(45,16617317561419301641822431885672923142),(46,11806753945430320939040),(47,6494024117452704669832),(49,102264984453263),(54,1425454),(55,1139534413333717165),(56,9298244511517398925483),(59,9298163418683137220747),(60,8265132239754171080737),(61,133055068438674),(62,157242646298656),(65,133605830910099),(66,170161456215886099937551665489632404176913),(67,9335137998015148032176),(69,1974453),(71,100617193595030),(72,842269349062525062),(76,7464206541236678970823413623783458),(78,157231840673809),(81,130857253486758),(82,4787193422950786419182440184782988),(83,4169432588352093552672),(85,1013393487230320664),(88,39216931959250222094769221038484062344),(90,302093035148079938796637126681),(94,1085491220153860129),(95,940939013525403965817992208413),(96,123707541618712),(98,16913350779),(99,8781708649256550039720),(100,824258249356419210),(102,1094506113641406611),(103,1523835),(106,7748434236364347834515),(109,64383048328715367900954771),(112,594283158614007541535029379211),(113,176484099784736),(120,16174940336),(121,1080966171660525626),(123,1826939),(131,15975281232182994214929),(135,16174678097),(137,1010265462141132823407404531744),(138,128108340068502),(139,623994323613987630020269703184),(140,8412557569709195894923),(141,138550948626493),(142,9335110969817562456221),(145,270241818313179153),(149,1945617168411000880),(150,139103321653272),(153,64475265903537216046558040005663801376),(154,14351864159359312551942),(159,124836680609126723541549088),(162,76473228961162680211751050),(163,66497856892333821558685842),(164,62126433714193),(165,8634085135073625636896),(167,101167352111155),(168,16241319991),(170,4169450602750603026464),(171,124259780731049),(172,96723363809133163582980128),(173,62870636581025026764054663),(174,10552618574138192035872),(175,1103484725190959131),(176,25942769225122153660669548427196984680334556897306),(177,56826413324833400894414988),(178,139104530235617),(181,1139534415682338973),(183,114859759342613975515226144),(185,131956428898385),(186,3579082725447983906838),(192,9866182799),(195,53332421509149),(196,133605763514392),(202,15704973435),(203,8855139800492855271457),(204,32438814482449),(205,8929251076100421558429),(207,4501537032073380044817),(209,131957099815024),(215,128108004303001),(216,139104530170029),(217,123709890428952),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,72544183072845150305345590),(235,14905419600110310195234),(236,138554169589835),(237,1080947480969273367),(240,4624941568018599409607088538828942),(244,23757471843),(246,517946946456313882),(247,138554572234864),(248,1324087980348211239),(249,1324083581899038743),(250,1324087979945549830),(251,1004403334030155945),(253,102816619503751),(256,8892172917275381571719),(260,819750800968704134),(266,549504032235552785),(273,64874877435929),(277,8265132240304329556001),(284,10994520702001000833034),(285,10994736881380184383498),(287,815239503753166984),(295,16175169744),(296,1053937981860438154),(297,71939831077705953421156518),(299,10470162465),(303,14832722063),(308,12483526683),(313,8264934056631018258465),(315,36875632109028400601186326),(316,34155991763778153507840032),(323,100954235206885643585183824),(324,71938023085112049773371535),(327,19194372128),(335,8634085085594528251930),(346,1058448728514699409),(349,842274297670369430),(350,15704481843),(351,3948013103324359688239),(352,9298240005713513283616),(354,810742502202245148),(356,9039913525041905909856),(358,1338782651207984607975840436797446),(361,15033630753),(364,71334740861516985543000203),(365,100065222246433),(370,102266795638811),(371,1139536065151049873),(372,216198623455870998),(374,1950190589711351855),(376,76171182131347190804078731),(377,8892389112049942503569),(379,202317723697169),(380,289712427748052568062283882530),(382,517249969381996858393991276495674932789314),(385,1657386792527724591),(390,16375947417),(392,129206643695786),(402,68915671624572380950765718),(405,16309428400),(408,702640715096104976),(409,1843246),(410,16980533468),(413,12282405030),(422,1504359520603340832),(433,12282306713),(434,8264983604474263158880),(437,508960090112966688),(438,8855085699568268214298),(440,133606435004554),(443,133606434980006),(444,139104530219218),(446,294664187425371560069850062882),(457,20771581006080498721295233621917253666),(458,14351864157160289263626),(459,227056332529744),(473,131951059927073),(475,76473450479742294387392700),(476,9335151509361906786461),(477,12765696388194831515707),(480,96722847061618768919068704),(481,1139514620849135674),(495,14794739153262386675778),(496,227064049958944),(498,138554707157193),(500,4501537040870547259440),(501,6752310067930112245898),(504,179225227747334),(510,16174940333),(512,1657522582549143597),(517,453138950417630014896186064922),(520,12765709907790813421594),(521,130869909619361766283935761),(527,302093036586957496794162135057),(529,15705186507),(531,4612095878432829997078),(533,126035018114760275527311386),(537,1080962878159519856),(540,8929061901823173116039),(542,1071985919098724522),(543,1026944424998051985),(548,96722773211589328304013344),(549,138548666654744),(564,111234162421339913628229664),(566,123705796771985),(574,123157785567328),(576,10470211617),(577,123159598211216),(579,594245071879327059109264850984),(581,1522279351851835410),(588,114856808354456190638047291),(591,1058448728716075162),(594,134706416476306),(597,12282200097),(600,4501537040867325763616),(601,131953543487632),(603,9298240006267967332527),(611,8781708621766947348646),(613,1058448728514699406),(615,13577366650333239574575),(617,131956160462929),(619,1053921485226065969),(628,1085492866602860712),(633,96720965417150507980808224),(635,16174211127),(636,6752269527285920612497),(638,86745039779328865614430234),(640,132507124760745),(641,166033839480874),(643,1139536064882999453),(644,139101979648157),(646,11585361516639329673242),(647,999914578212446360),(648,4169450606599229636640),(649,10551947470167238508569),(651,102815746965565),(653,1288079524898250777),(654,96723363809126562956509216),(658,16175087782),(664,23757406307),(665,16242262243),(667,4612122900030594367530),(672,11419342047737176284066574592860019186570583228422),(673,563008783803703313),(674,124258102993071),(680,16040525991),(682,82209907429036953385967623),(683,8965964399369407094918),(686,199027308847139),(688,1094478076094898315),(692,197919140020264),(694,101167352119342),(695,8275525211326468630103052538609689),(700,10470228001),(707,37783285803524145505853482),(711,1094477526070411414),(719,34156139369260886767558688),(720,12282380441),(721,127555564011672),(724,307042076882487431396084695084),(725,60487216347536200234641856064771407915),(734,1085498367852011693),(735,76171182140358783877128334),(736,1135039063399415980),(740,842273747377438859),(752,72544182901684172054855706),(759,37783175050993310567456800),(763,1292595219489218592),(767,4501537042520552914994),(769,7545972485668694524207276902219826),(782,34712057819312087065533747433496526225899220492322),(783,1675407238955171892),(787,15704932475),(792,9335156008563756302517),(793,1135041812513849524),(795,294664187425371560069514461218),(798,16376070313),(802,134155989328025),(807,16242262139),(811,1053965470590263392),(813,133606837854381),(815,626470506330030858474769252497),(816,68915671624570731549229206),(823,102816686727334),(825,134706416558269),(833,28455157878),(836,14351864145614343323654),(837,123157516566561),(839,1825580289944514897476308764278790),(840,15680047735519232196615),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,4169450602748455542816),(847,3547451),(849,14315123789751604543522),(850,71939720181063231424790694),(851,7383589410300383433029353218596896),(852,133606837510325),(853,3350797),(855,3481873),(857,3547409),(858,3350805),(861,3449113),(865,3416349),(866,3547421),(867,3121439),(871,3514655),(872,67078128402458),(873,14647165183078376472610),(875,14499591248083033849922),(876,3874140545991747928098),(877,215512265932854),(878,1080966727188471920),(879,10884029392041627942946),(882,3350823),(883,3186987),(884,3219755),(886,3350827),(887,535990481755430944),(889,3481903),(891,4169432579003291918374),(893,3350833),(894,1441220604195176496),(897,1292586425543950368),(898,3547447),(899,11585037213481465954351),(902,32644945066126123295170586),(904,22415990864),(905,2515266397298923014271456770277404),(906,3350845),(907,80273610948709),(912,3547457),(913,3187043),(915,752131927318061088),(916,15570755737),(917,224308358955062),(918,14942313105852063088706),(919,15052993570294320398402),(920,3187015),(923,1657386792527667271),(926,3481935),(927,3514703),(929,34458075586179676921987090),(933,508960090112655382),(934,12359881541468409315402),(935,1630361895557619754),(937,10588980587497104424986),(939,4612235522460294537245),(946,8117288054694178029595),(947,4501537011730468978714),(949,3219811),(950,8302034691116553732122),(951,3285347),(954,1585320401255899168),(958,3383659),(959,37783101309053563839152154),(960,3948044635120968810538),(963,1026919682966642856),(965,3285357),(966,4237311749177358838688117838567301463753162818),(967,1080944184179867760),(969,71939720181062681064751242),(971,1139544862318485724),(972,73148424621736776397291639),(973,133605831188693),(975,3416435),(976,3449203),(977,292188912363311109422581432394),(978,409872651033993248),(979,1053922586415644778),(982,9335137991415326679194),(983,28992028790),(984,8929296118144344219787),(985,15101214870),(986,53332219740177),(988,76473413581748347780825288),(989,1094443435438071867),(990,1026919683100868776),(991,11806997166751857737760),(992,175925820325917),(994,25569476726),(999,190771374587933),(1000,623994324130717185555184304282),(1002,28186722422),(1004,28723593334),(1005,1053958323832209555),(1009,4501537009530640269329),(1017,810742502202146832),(1024,684627416971264024),(1038,4612217505313005895728),(1039,1094478076094898330),(1051,11806425144171730042905),(1053,819754099772031030),(1057,80273610948698),(1059,1008886590141939808),(1061,4169450593402606714912),(1063,4501419935184130932762),(1065,43985431429146),(1067,122060086370451),(1069,58830382391325),(1071,157236270161942),(1073,138554707345629),(1074,229),(1075,8781708636061403816090),(1076,123160135016604),(1077,15089945614031377539106),(1078,19194404896),(1080,35365286459720864111280180),(1122,227051298832406),(1126,131947435532335),(1135,1504264404458881094),(1136,3383583),(1138,32989040033817),(1139,549504029752164384),(1140,680076532840136730),(1141,37783433390979285177008160),(1142,157783677075488),(1143,1139540462124204220),(1144,1008908577555570715),(1145,3383599),(1146,193520556769360),(1147,53332488175633),(1149,27716960374),(1151,4612217496515839131680),(1152,4501537032073648996384),(1153,4501537032073380495392),(1154,508937547372904480),(1155,8891893646813913636896),(1158,3547423),(1159,8228090126223656927371),(1160,138554170097787),(1163,1441214006924009504),(1164,1080949679992873053),(1166,1080949679992578107),(1169,157236270161952),(1170,157236673077307),(1171,1360145915297792047),(1172,15033565217),(1173,1094477525801844870),(1175,12766097225604768948250),(1177,157233854021657),(1179,8965964399368870273158),(1180,139104596893867),(1181,2629947),(1182,1974494),(1184,127558516924591),(1185,139104530088114),(1186,32988570320918),(1187,3121505),(1188,14899421319),(1189,3514721),(1191,1445708812874547232),(1193,360328655341477930),(1194,3383643),(1195,13023950805777125097546),(1196,16912957563),(1197,2842939),(1198,3416379),(1201,1441252493656293408),(1202,1134987379708313724),(1203,563008783400566813),(1204,1139536065151606984),(1205,1071957328440713386),(1206,508937547372871712),(1209,3547439),(1210,100617260753046),(1211,3416445),(1213,14020088509752073224252),(1214,14315123807345938333762),(1215,9298244509317838848174),(1217,16980533432),(1223,824241204979908742),(1224,8781708627814328426662),(1225,1135035761172635702),(1226,139104530219186),(1227,133606502391978),(1228,270242369075724320),(1229,3383631),(1230,9298253520365921108113),(1231,3416411),(1233,16980533480),(1235,19260899398),(1236,8670974116327983480970),(1237,132504440135849),(1238,16309379273),(1239,127556637876399),(1240,100617059385486),(1242,563014832325263389),(1243,71937986142083755489321105),(1244,133605562441875),(1245,30789547065366),(1246,123155772080155),(1248,8781492448984833335435),(1249,216198623187435542),(1251,67078128402454),(1254,3481969),(1255,134155654119634),(1257,1134986277444886544),(1258,1441182670238515217),(1259,252227970566242336),(1260,3481963),(1261,16309305557),(1262,1058468520059568296),(1269,1080947480969617441),(1270,7018179236681074962464446951866442),(1271,102265050603547),(1273,36874451373273804087492634),(1274,1071985919098314891),(1277,11585073225236054728730),(1278,12282290222),(1279,3416427),(1281,30789479874577),(1282,132506990485670),(1283,131953073455153),(1284,131951059410991),(1285,14020088508102268911676),(1286,13577366650333239574576),(1287,1507433),(1289,851282596235452572),(1290,123314123386405014953541657),(1292,860217),(1293,132506923172013),(1294,12349481129),(1297,1085492869623087313),(1298,138554707345620),(1300,123709957972128),(1301,1094477526070542490),(1304,1999017),(1305,71937986142083755489321094),(1306,100616925012106),(1308,4501537029324802768922),(1309,531483586076565586),(1310,166038134448166),(1311,1441220603993653277),(1312,1080987620526956701),(1313,9003002016999626956948),(1314,13356005721448725102666),(1315,36876591411765184360210458),(1316,72846451605897735960887466),(1317,1288079525166710806),(1319,1558304301117038621),(1322,100065759412247),(1323,436897547735531546),(1324,1974497),(1325,66497856833785376934101137),(1326,12765709902292852490266),(1328,4169450606599229603872),(1329,3579064711049474424854),(1330,1657386792527921249),(1331,61057026490673648194666635),(1332,27918286966),(1335,4612217496515839197216),(1336,4612217506962676211772),(1337,43985162993690),(1338,72842392867292322191605792),(1339,1585381974309830688),(1340,1288131758478589974),(1341,98967590600794),(1342,8892393620597372199057),(1343,1071986469458690252),(1344,4501523500381562552346),(1345,4501537009531177287702),(1348,1657386792527863855),(1349,1562802403186180128),(1352,15973761193),(1354,1999089),(1355,83017154822176),(1356,1384601),(1357,1925342),(1358,139104530301148),(1360,1558304301117038618),(1361,16242196681),(1362,16980041909),(1363,226511810953248),(1364,183624952004625),(1366,531474787768467478),(1368,1071986469458690123),(1369,15101296848),(1370,122060086124691),(1371,139100704661673),(1374,8892389116998751461521),(1375,15089999657227509891106),(1376,16309428437),(1377,37783101295536165739692064),(1378,1558314197728321565),(1381,549504027872935958),(1383,16980050101),(1384,549504029483728928),(1385,8191029975747530547274),(1386,139102986404021),(1387,1032515441575152628765896966170),(1388,133603213631623),(1392,1139543211641249949),(1394,176477723648032),(1395,549504029752229920),(1396,104576695632176337960714314),(1397,23287382086),(1398,157783945576480),(1400,940872213290275484610427584563),(1401,183633340612631),(1405,13577366650333239771216),(1406,15101296800),(1407,508966136890081328),(1408,562999985160257568),(1409,1507445),(1410,4169432579003828797472),(1411,8929066404873044705419),(1412,1139543212648267957),(1413,123155504037921),(1416,1441205211099496473),(1417,14898847815),(1419,133055806865606),(1420,277331515939561726010775109666),(1421,16175087817),(1422,184174707662873),(1423,15973761225),(1426,1139544312226742453),(1428,130857051807879),(1429,16174735529),(1430,436897547735875616),(1433,133606502392010),(1434,139104530219221),(1435,122059079737497),(1437,1080992565912625264),(1438,1499305),(1439,3874140543242431954978),(1444,14899396743),(1445,8929066404872709161106),(1446,846779546028187787),(1448,130857051168839),(1450,1139539910891774106),(1451,1657393389933232205),(1452,133055806841033),(1453,16242163913),(1454,16980517077),(1455,40686628110358),(1456,1094477526137757862),(1458,12323506033797920153670),(1459,1504253408939999259),(1460,4501537032073648930848),(1462,8929061901822569136274),(1463,16174784685),(1464,36876591366746782084366362),(1465,1135039057962598461),(1466,14899667079),(1469,1135040163179430109),(1470,846779545893945483),(1471,104576584816600608213213258),(1473,100616656699542),(1474,15570804917),(1475,1441220604195176480),(1476,157234122457117),(1477,14899667097),(1478,1441220604195110944),(1479,131947905630289),(1480,134155989344437),(1481,139103791669429),(1482,1044959373263708334),(1486,8929070911221921120426),(1487,8412728729584041926801),(1488,4501537042520553046098),(1490,842273746773524627),(1492,124806851911818),(1493,15101198496),(1495,842273747780214938),(1496,1139539913106366621),(1502,57128644878783260614418486),(1503,128653330300961),(1504,15385134047211947704394),(1505,37782510941179011878223904),(1506,133606435012778),(1507,37783101309046964621672465),(1508,100062739390518),(1509,15089733922307694616582),(1510,114859759342613975515176992),(1511,14315123789751940145186),(1512,16309428405),(1513,14942272563556993163270),(1515,8412728729587464863901),(1516,1441184319908610073),(1517,14905419600110645796898),(1518,102816485294234),(1521,1058449279075868826),(1524,302086689431369227345536303136),(1526,1094478076094660755),(1528,13356005721448725102683),(1530,133605830910133),(1531,96768768688297),(1533,157236269940765),(1534,166037463367727),(1537,1071952929991278631),(1541,101167352119471),(1542,8966135548799832473746),(1545,101167352111254),(1547,8781668101465398689926),(1548,1288161447306461216),(1549,125358554316999),(1552,11031603344631304355874),(1553,11437499272096421175334),(1555,122057804398739),(1558,8781708649256550097035),(1559,139104530292918),(1560,202317723664401),(1561,508960090112999456),(1563,1026919682631073959),(1565,29058400278),(1566,589328374445270574476238848157),(1568,22482468982),(1569,8781496958631842013357),(1578,16980345013),(1580,8781492448434943377550),(1582,8264979100320718872634),(1584,1504261105521393734),(1585,183625623232592),(1587,66496823744058005491163275),(1588,138554707419347),(1589,1058470169796796554),(1591,15168036999),(1592,139104530301116),(1593,623994626140594960057253593254),(1596,999914578212225170),(1597,1026944424327389329),(1602,1067475718978773158),(1603,1585329197751697440),(1604,166037933129766),(1606,7416298266895443984529),(1607,15101116566),(1608,16175169712),(1609,9335147001362890719400),(1612,8892357587953002447060),(1615,16980517033),(1616,1139544862318485692),(1617,1071986469458690257),(1618,1085492868750647441),(1620,8929174493463661822102),(1621,15168037033),(1622,216198623455871002),(1629,22415990858),(1632,1071953480082833547),(1635,15772401839),(1636,131953878499355),(1639,1818799),(1640,1139539913106628796),(1641,1080963972637270070),(1642,139104396083425),(1643,6789217058629136621704),(1646,76472970648196653763477643),(1648,14027415690),(1653,1974456),(1655,101167352135855),(1657,1085470876840091821),(1659,127555631227030),(1663,8781442908838572515472),(1666,101167352135833),(1667,11437499272096421175318),(1669,4169432579003828789280),(1670,124806650757288),(1671,8412557571359201657000),(1675,64877293428768),(1676,1843375),(1677,1058449279075877039),(1678,123615100178949695544115210),(1681,68915671624569631903293594),(1684,129758144315562),(1685,1094478076094898346),(1686,102816686727315),(1688,68915671629080378624761991),(1689,9298240005718076661856),(1691,16980287672),(1701,1085498366308491409),(1702,132506117669015),(1703,124806986391724),(1704,6899861494274374975636),(1707,810742502202212376),(1711,1026919682631098536),(1712,10469466139),(1714,702640713217318928),(1715,1288152645173207072),(1716,123152483745867),(1717,6899884008966661201952),(1718,1085491767225467048),(1719,1085491767225417775),(1720,1071952929722081323),(1721,128655343706227),(1723,1008905284121591904),(1725,12323478983612450865206),(1727,3357573160184586780704),(1730,1441214007192444960),(1731,175925887426585),(1733,197919140020263),(1735,101716973510795),(1736,62870636662092568835793031),(1737,12987070831177367224352),(1738,1067475719515660461),(1743,227057070923835),(1747,6863017558368784269427),(1748,123315045737123898500644930),(1749,846779546430816403),(1750,37783101309056310470631456),(1752,66496823744058005826723980),(1753,224305204486150),(1754,21763284487978060213207046),(1755,6604497381671714619434),(1756,2474746155720355867792517684805664),(1757,8412728729584243286161),(1760,1071953480082866215),(1761,15033663521),(1762,837755300987248698),(1764,37782510941179011878092822),(1765,3579082725449594699808),(1769,9335079425928473149594),(1770,139104396075184),(1771,16174620825),(1773,139104530170044),(1774,1080949682677350433),(1776,842273747645841542),(1777,12987070839973862924320),(1778,16174129233),(1779,1103507265045233832),(1781,950361788171845811),(1784,133056477839526),(1786,8966135555398512885942),(1787,1585329197751664672),(1788,30226429389155004641198104),(1789,1071985917487882413),(1793,6936818045460759527558),(1794,1013431976714248337),(1795,5132014178744612506526785484234889),(1797,68915671624575129729958038),(1799,130304678666394),(1800,1139542662825083061),(1803,14020088509750865256508),(1805,1139540460647653546),(1806,102816619479187),(1809,128105319366710),(1811,66498483964537087903039633),(1813,76471457997153916479946886),(1814,131956428636193),(1815,481935193276678170),(1819,1085498366040023185),(1821,131953878589552),(1822,4501537040867594199072),(1826,16980025497),(1828,761192459732680849),(1830,9335133469124001595504),(1832,76472970648195005167239307),(1833,9335061411529963667552),(1834,131951865233441),(1835,535958595448463392),(1836,238050374582301),(1837,531487984055484445),(1838,1058458625931436205),(1840,8633923006042299809964),(1841,71335294353921087464898728),(1842,270241818984316945),(1843,1360149213027319846),(1844,8855279414832968810608),(1846,27716223002),(1849,131951865233435),(1850,4169401060403506962464),(1851,1085470326144581777),(1852,13577884602226021564470),(1853,1080964526017429616),(1854,1630431716156735555),(1855,8412728729586927665309),(1856,1080980472493310064),(1860,720662262310920328),(1862,11843863570073084321824),(1863,123709890822301),(1865,68008940267284170283630647),(1866,15033122849),(1869,128657893703713),(1872,1085466478122246234),(1873,10469720097),(1881,1818670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b41a082030cdd 0x1e7439084130792 0x1b210bc2a7141a 0x2004425829d0b92) (w 0x2843fe88570742 0x85c3ee843f18f6 0x2dd454d88130b3a 0x2ac0c48151100a)) (q (w 0x149c294845702fe 0x204440788090ffe 0x145452c88150182 0x6cc096844b1032) (w 0x14545ac847e8143 0xddc00540ab8882 0x1384271897c8183 0x5460c9880c825b))) (q (q (w 0x1a1a0c4c2350725 0x260c00541b38006 0x86e2f68b7a842f 0x379a0b2c1650015) (w 0x3ac050422f8a8e 0x9fe23c80f084fb 0x2a15cc6150015 0xb454e42cf9286)) (q (w 0xbae617800a85ab 0x3812177c5d300d9 0x2c184c515005a 0x15e41848256865b) (w 0xacc07843099b86 0x28e43e18af086a7 0xd8632688fb0ece 0xd9e1fe8bd109d1)))) (q (q (q (w 0x25aa1b4c419119d 0x62c3ee43778d0a 0xe441b7437b831e 0x1c0c0bd4393827a) (w 0x224533439988c6 0xf8e4cb800a877b 0x2a1ffc6250015 0x1844005440d8c1a)) (q (w 0x10c629a800a885f 0x2a225c5ed0c65 0x17b429944679256 0x11d62f6849288e3) (w 0x2a23cc6210015 0x1244005447f891a 0xb7e16f800a891b 0x2a248c6230015))) (q (q (w 0xb8400542e385c6 0x124e2f687b085c3 0x2a24ac5ed1449 0x17b458b452f953a) (w 0x14d6560800a8a67 0x2a2a3cb350015 0x276c005455f8f36 0x16064d6800a8aff)) (q (w 0x2d6a2c1cb330015 0x17b41f245898bda 0x164e2f68b5887cb 0x2a8a2ccc9b90015) (w 0x17b45b645a58bda 0x16d65fa800a8b4f 0x218a2ddc5ed160d 0x17b433945c38bda))))) (q (q (q (q (w 0x171e5f6800a8b8b 0x2a2e4c9950015 0x2d8400545df9a56 0x1796638800a8bc7) (w 0x2a2f5cc0d0015 0x2b5c00545f39bb6 0x18165e2800a8beb 0x32a2303c5ed0f31)) (q (w 0xb400546098bda 0x182e56c800a805b 0x2a306c9370015 0x1584005460f9bea) (w 0x18462f68c688ac3 0x2a309c5ed1be1 0xde400546159456 0x18864d1800a86f3))) (q (q (w 0x2a311c81f0015 0x267400546258d52 0x1ee2f6807a8c53 0x2a319c65b0015) (w 0x155c005458f8b1e 0x191e2f68b4a8aaf 0x193a02cc5ed00b1 0x334005464d8bda)) (q (w 0x12962f684a4819b 0x2a0d8c1b10015 0xc005464f9926 0x20e041800a8007) (w 0x2a328c7bb0015 0x17b45ce437186e2 0xa1e2f682868cb7 0x2a21cc5ed0871)))) (q (q (q (w 0xcac0054335866a 0x66e2f6819a8657 0x2a055c5ed0155 0x2c9400541b38366) (w 0xb5616a800a8bdb 0x2a1b3c3670015 0x3434051400b8612 0x224a051c6850f7a)) (q (w 0x2441c14309923a 0xe5c3af45c78b8e 0x21e443b887f0a42 0xd1c57346638c6a) (w 0x12ec24784948cd3 0xabc15580148cdb 0x19ec2db86308ce3 0xc20f3c1e70cfa))) (q (q (w 0x2642ed45b7890a 0x18c619d8da68133 0x2a0a0a8c1a102a1 0xb2c52341a18596) (w 0x19d61168d288ce7 0x7fe1fa81ff0c25 0x381233bc2bf10fd 0x614410467f8a2a)) (q (w 0x21f46dd868a8d1b 0xed2346c68d02fe 0x106457f43b584da 0x1a3416d469d8b3a) (w 0xb6c28a868a85b7 0x21f428a843e85b7 0x14541f28e7e8d17 0x159c2b58e7887cb)))))) (q (q (q (q (q (w 0x31cc5c388728d1b 0x21744408c9f110a 0x8741e489d5054e 0x168c1a081dd0442) (w 0x1c643c8868d0c86 0x14a422b81a707c2 0x14540cd8ab30fce 0x1a8616d887d0d16)) (q (w 0x1aa638d89770ccd 0x3262358c3411375 0x21f428a802d0a6a 0x69c29446a18d42) (w 0xf2450c8e788d6f 0x14541f087190f22 0x220423282a705b6 0x1a2e34587e70d42))) (q (q (w 0x6c225bc431096d 0x11dc53e46a1805a 0x141c57044778aea 0x11de2dc81e508ee) (w 0x77464882ad1ad9 0xc4c5d884710aeb 0x1ae61d885b90bca 0x37ec104800d19c1)) (q (w 0x141c1568471140a 0xff42e58c910aea 0x17940f281dd0626 0x82635c83b10b72) (w 0xedc33e847310d1 0x15ac1278b6f08e2 0xc4c2dc81e50aea 0xc9a0f2c6a10412)))) (q (q (q (w 0x211a0f9c32903e6 0x306c60b420981f2 0xbd4389424f801a 0x361413c82630432) (w 0x1c842308a89122e 0x37dc3b189cd0ed2 0x8b460183268433 0x1a644fd8a81077e)) (q (w 0x18d4534895d0faa 0x92423843298596 0x55e110815717ee 0x33ac54a830b09d1) (w 0x19f2185c2b1055a 0xb245c8425f84be 0x1f1450542c99aee 0x11ce12d823a876f))) (q (q (w 0x211a2bac4df190d 0x255c29046998326 0x292c09e87528d43 0x18403581688d73) (w 0x1af60d28c6680c3 0x137203dc34100f5 0x1afe09e89fb12b6 0x1ae645886b9112d)) (q (w 0x1860bf80611b85 0xb219bc341066d 0x145400c46c188ea 0x1b864b987ae8dab) (w 0x68221fc865087d 0x21941f641a180b2 0x1be6432896887db 0x5a37fc8651445))))) (q (q (q (q (w 0x219400a401790ca 0x464328010802b 0x1ee210dc8650435 0x21945eb470190ca) (w 0x141e43285068e13 0x31ea385c8650f79 0x2194687470f90ca 0x1c964328d228e27)) (q (w 0x2e7a39cc8651a61 0x2194705474790ca 0x1d4e4328e628ea3 0x197a3aec8651ba5) (w 0x21946af465f90ca 0x1e664328e508f07 0x3372303c8650c0d 0x219408c479b90ca))) (q (q (w 0x1ec64328ca48233 0x30f2330c8650cc1 0x219417347b790ca 0x1e1e432878685cf) (w 0xc923dcc865186d 0x2194327432590ca 0x2c643280b08c9f 0x7823ddc8651b75)) (q (w 0x219427441e190ca 0x596432816489d3 0x21a0cdc8650335 0x21941b3408790ca) (w 0x19c6432867086cf 0xf923dec8651c0d 0x219412743e590ca 0xc2e432830a849f)))) (q (q (q (w 0x2b9c47384a105f1 0xf1217cca71076e 0x1c6430e872f157e 0x19ba250c2990f86) (w 0x18760f183510e72 0x1f16191831915a1 0x8b411a84f3110d 0x195632a889889e7)) (q (w 0x5e409484f30b16 0x23cc4ff86cf0e32 0xf441e686f10dea 0xeac5c1870a89e7) (w 0x21d41c1838717ba 0x1bc60f580e50f8a 0x145e37885171289 0xf3c1e684dd1131))) (q (q (w 0x4a40bc86c9133e 0x195428b46f18caa 0x249c44382830de2 0x145e2798281045a) (w 0x5ec2ec8323000d 0x27fc486879114d2 0x192452287850efa 0xa0c28b88a30b3a)) (q (w 0xf541e883cd09e6 0x2262191c3d707a6 0x379473e43d38f4a 0x29a439f89ff089e) (w 0x15f41e683cb0fb2 0xf5e31a800287ab 0xf5632a84f707a9 0x17b426f87a31131))))))) (q (q (q (q (q (q (w 0xac430b87530cfa 0x7940438ca10b5a 0xf5c1e783d1079a 0xf3c1e683d2810f) (w 0x139444c41e58326 0xacc09487eb11ee 0x7944438d1b17c6 0xf5444e80871146)) (q (w 0x9241d28a48810f 0x221a0f2c5cb0b7a 0xc07b81e50d7e 0xf5444e83cf079a) (w 0x226444d80870712 0x139c0988a38810f 0x21c41280f71132 0x21e44d83d7079e))) (q (q (w 0x6422a8b1d1011 0xf341e5889b010e 0x2a6c44e40878a2a 0x1152043c08707aa) (w 0x7961e683cb1882 0xac61e783cd0775 0xeee1e783cd15d1 0x1152158c6590561)) (q (w 0xb521e9c3cd0796 0x1cec4ff85850b36 0xf561e883cd07a6 0x27fc52285cf1139) (w 0x227c1e883cd0e76 0xba043c3d3010e 0x22721e9c1e50b9e 0x1a0431a85cf07aa)))) (q (q (q (w 0x21e04388a307a6 0x21c0d9805903c9 0x7941eb868683cb 0xbac25b4087810e) (w 0xeec2728a8a83cb 0x352c22b889b1616 0x13a41b3864b0c66 0x33ac59588a306ae)) (q (w 0x15ac31285350c42 0x172c44c808710ea 0xf3c1e686a085d7 0xf4e29a86fe879f) (w 0x115c451874d089d 0xf341e58ab3066a 0xb4175889f07a2 0x139419a88a287ab))) (q (q (w 0x226c2308151079e 0x22642d0802d07aa 0x227416f82eb113e 0x5460438875032a) (w 0x6cc0a886851535 0x226457582b082a3 0xf341e58151110e 0x228a0cac05902a3)) (q (w 0xa741dd889f1baa 0x1cec021899f052a 0xf341e584550e82 0x21c43a889b0326) (w 0xf2c5af42b19132 0x39444d8193079a 0xa7419142b18562 0x3242175c89b0326))))) (q (q (q (q (w 0x14942cd81eb147a 0x25cc4ff889f1cfa 0x11543a0873b05d6 0xf2c158889d08e2) (w 0x1772158c151079a 0x27fc3c8858b1ae2 0x237c230873b1336 0xf341e58525113e)) (q (w 0x174c101889b07a2 0x15f423889410ace 0x2184043887502a2 0x1d0422a42eb8562) (w 0x131a191c3cd0796 0xd541e4870b052a 0x25d4609834105fe 0x226c0c9817b01ca))) (q (q (w 0x174c04388750406 0xbac44e82b110c2 0x654191890d0e42 0x1fac13f889e832b) (w 0x10c14a829b053a 0x3940438875032a 0xf2c22a874116be 0x66c255427f879a)) (q (w 0x21c43a81510a52 0x9fc0ca851502fe 0x34640ca408790c2 0xc54d4087810e) (w 0x65609d817882a3 0x9fe04380e71a39 0x2aca158c3a51b55 0xb419a42eb8e1e)))) (q (q (q (w 0xfec02b8db48647 0xdac52b80bb004a 0x21c2308c330e96 0xf2e0fd80108777) (w 0x263c0c5833711d1 0x4a42d08801037a 0xf2c16f81430282 0x177c1c483a50752)) (q (w 0xa9c0c78ad0866f 0xf364768178831f 0x6fa1e7c6dd1125 0x6fe12682450e72) (w 0x23844cd8af302f5 0x6fc73d833c87a3 0xfb20dfcd2d049a 0xf562d8858d0a8e))) (q (q (w 0xdc602c824d06e1 0x1640f783d505a9 0x123c06d42d586e2 0x142c25184ba81b7) (w 0xf56342899086e3 0x2d220cec19d13a9 0x21ec01a43d78006 0x271c14181b50f8a)) (q (w 0x21c34186f30f5e 0x85e10b88d6891f 0x316404882b10e15 0xf2a048c3810706) (w 0x1c8422443cb8c3a 0x16e42f344498e82 0x1a1472287f3055a 0x2e1456a44b79bae)))))) (q (q (q (q (q (w 0x3c42b582b709d2 0x27d42dd44c787fa 0x19ba279c68518d6 0x1a14433421f843e) (w 0x142e07b8a9a89ef 0x193431382df1675 0x10c4041450b8a16 0x18120dec1bd00b2)) (q (w 0x9341c3806b00b2 0xe41eb41bd837a 0x147a0dec059037a 0x1d7c1e383c502c2) (w 0x1b2447086c30e32 0x22e448c8bfb030e 0x48c40a87f705ce 0x2c4188e7311ca))) (q (q (w 0xe140368389075a 0x22b44618851093e 0x1ac302449f810e 0x1e3c0f782d5093e) (w 0x127e2858881091a 0x16424f84310571 0x3061fa80c0893f 0x93a0dec1bd093e)) (q (w 0xf8c21885b10a8e 0x7bc0e085cf03ca 0x6f417182d50a16 0x3020dec0590346) (w 0x6f4060c3d70072 0x23920dec1a300b2 0x7061c483ad1ce6 0x7040f2c02d0be5)))) (q (q (q (w 0x3e440a860b1102 0x22e40c6815c8383 0x20c40018815087e 0x220404e851b0fee) (w 0x364a0aec8150c16 0x1dd427286d716fe 0xfc445c8733031a 0x318c22b83f71566)) (q (w 0x267c39e875f08aa 0x57436486cd11c2 0xb420c81c111ae 0x230c07280f9102a) (w 0x233c00d81bd115a 0xc5a480870182 0x191c126878e82bb 0x3a2411381208383))) (q (q (w 0x196a113c0d9034e 0x1e3a127c3a9048a 0x19845d28e5d0842 0x10f425e8b3d0ab2) (w 0xb564408a9b0d0a 0x1e3c1aa8351002d 0x6fe122824d037e 0x4c5d285590089)) (q (w 0xfb43158076808b 0x152c1f9833f0c76 0x2cf43cd42e38ab2 0x1e3c17182f113ea) (w 0x6fc16a84bd008a 0x11654d86851102 0x7060e081290da1 0x39cc5ee824f1351))))) (q (q (q (q (w 0x60216ac6d10252 0x271a15ac4cb056a 0x18d407b86d503b6 0xad416a41db8006) (w 0x76c12481c10026 0x38b402283130c6a 0x2a6c00180f70a2a 0x1b7412482d4808b)) (q (w 0x38b407b8003001a 0x1a542b741c18a2a 0x1b4440a80e70276 0x230c42886d5138e) (w 0x145445c88ad01ee 0x15cc0ff42b5810e 0xc00d82b50382 0x13da00dc5151c5a))) (q (q (w 0x1394212884f0252 0x121423a88d707ce 0x28c2b88115028a 0x18742b28563067e) (w 0xfd410380ff03f6 0x22e400d86351102 0x3dc28a8e2d115a 0x3c00686850006)) (q (w 0x10c403587d08037 0x1ae12685cf0c0a 0x2dcc0bc86c70cd5 0x25ea051c8d71caa) (w 0x2dcc36485f112ee 0x39a43688179109e 0x378208ac8d70252 0x139408a838700ee)))) (q (q (q (w 0xd5415d407791ae 0xe0c1c3875d0056 0x2a943cc411596aa 0x11473d802b167a) (w 0x39a448c884f090a 0x6fc03b81150252 0x76c45688b91102 0xc07b85150036)) (q (w 0x2f3421b8b188037 0x2dcc42880a302a6 0x84c36489770d86 0x56441888d7147e) (w 0x9840bc88e10e32 0x238438c81590146 0x235c0f784ef02f2 0xae45688310afa))) (q (q (w 0x1163ec86cf1711 0x1de72a88311126 0x233c051c6e1124d 0x318c467411580da) (w 0x24640cb851e828b 0x5661a3819c82a7 0x65e272894f170d 0x12ea0cec02d0a51)) (q (w 0x1a1a0e0c0f5091a 0x2c0445640cd819a 0x235c28281b083b7 0x334219889303b6) (w 0x6740bf835106aa 0xe2447240cd8682 0x9f45018eb283b7 0x1fdc0d380cd1102)))))))) (q (q (q (q (q (q (q (w 0x3361a0819d0352 0x1b20f7c391042d 0x33240f7812319de 0x6a43fb817f1126) (w 0x7ee17080cd033a 0xe241168e6500d9 0x50431186150dba 0x6a43fb817f03f6)) (q (w 0x238404e41fb833a 0x171c1c48d870e32 0x280c036800f0282 0x6a43fb8815068e) (w 0x69c0fd888104fa 0x7bc47241ff833a 0x22040ff88931992 0x69c40a80cd03f6))) (q (q (w 0x1b2066c515033a 0x10fc20587f70246 0x1640098e7b0a2a 0x224c6648391019a) (w 0x7be1f2852a833b 0x7bc0d48a0713ad 0x387469681eb0682 0x67436e806d0a2a)) (q (w 0x38aa0cec0cd0cba 0x6a6009800f0282 0x25d20f7ca070799 0x14541a081ef184e) (w 0x7ee0098e7b1992 0x8cc34484d30aa9 0xe341b686a30d5e 0x48c17a834b0d9a)))) (q (q (q (w 0x1b450381ef1246 0x214405c81fb1826 0x332444988ad1186 0x4c73d87f7102a) (w 0x235c0d48505010e 0x1adc28a843f033a 0x67446b85050a2a 0xecc0bf87ba8247)) (q (w 0x1d1a091c5150246 0x103c5d5419d8a2a 0x13e7448227009e 0x3c0d3819d01ea) (w 0x14540cd8afc801f 0x14543dd419d819a 0x18d402c89c68353 0x9f40ce817f1102))) (q (q (w 0x3340918881001e 0x3c7398aca801f 0x3c72a863500b2 0x3940d5846c819b) (w 0x396a066c0cd04fa 0x22b406687f70306 0x33631a800f1062 0x3954739802b0581)) (q (w 0x162437c402b801e 0x29ca015c02b0a2a 0xac1f7852708ae 0x395428a8e7b191e) (w 0x39cc00980cd1102 0xc0e0802b801e 0x6f471d40cd8056 0x10642d5874e8247))))) (q (q (q (q (w 0x5dc0ca827e8307 0x60c3c2890d033b 0x1d243b7878b03d2 0x13ac276848b0e8a) (w 0x2e45628a4f09ba 0x2054739883110a2 0x10640d1800f1bba 0x22b40158151119e)) (q (w 0x377441888ad0f9e 0x1662007c0cd001e 0x3d425d402b8006 0x1b242158742819b) (w 0x13940bb827702ea 0x235c0c684c3098a 0x32c07a82cf102a 0x230c05c84bb01ca))) (q (q (w 0xc00788b9115a 0x17ca05cc123091a 0x364c26f88d703b6 0x5dc470875f0a3e) (w 0x2052065c18d01d6 0x123405c80cb019a 0x22b401588810006 0x352015c00f1172)) (q (w 0x21c34940b9891a 0x33604386948197 0x1cb206ac08707bd 0x21c4be4175810e) (w 0x636043872e8307 0x1a220d1c0870dad 0x21c17e41c1810e 0x7be043887083b7)))) (q (q (q (w 0x2f2a0fdc08717a5 0x21c6d441ff810e 0x89e0438394842f 0x16a209ac0870269) (w 0x21c3474233810e 0xad6043878c84ef 0x285201ac0870069 0x21c09f42d5810e)) (q (w 0xb860438db8827f 0x582171c0871bf1 0x21c0894161810e 0x21604380848227) (w 0x15ba178c087083d 0x21c20942fd810e 0xe1e043854086db 0x4b2166c0870599))) (q (q (w 0x21c02d412d810e 0x626043818880b7 0x18f2043c0870941 0x1da439083c50682) (w 0xeb472689190a3e 0x235c0f284790712 0xc20c83d083cb 0x233a1cac431119e)) (q (w 0xf4620a84190b06 0x7a41058abf0ee5 0x8b4121858b0f06 0x233c1c188511186) (w 0x9341f1420b8efa 0x192c2cd83d10416 0x233c2e78c2c8417 0x82a1efc4150832)))))) (q (q (q (q (q (w 0x385c1c48a5d0252 0x121420686170cca 0x5743c783df17d2 0x192c1ca85b50106) (w 0x25dc3af895509ca 0x20e0f28d930ec2 0x7960ee854b0b45 0xe140f2843104a1)) (q (w 0x139447583890c1a 0x10bc00988d70c2e 0x31e41a382b9059e 0x20544f588810a1e) (w 0xec73484b9037a 0x6fc1b441e58006 0x39a40f2861516be 0x12ec01d83ef01ca))) (q (q (w 0xee00189eb0972 0x5ec20c8bc10d91 0x39407f81bf119e 0x1a401e898e837f) (w 0x6fc2c7833f097e 0xb7c2468485037a 0x1b140b0403d8006 0x1d6451f83c70a42)) (q (w 0x1364418871b0ec2 0xe2409483370bea 0x139401e85df0c2a 0xb7c016833511ae) (w 0x6f44f588511186 0x21c11c403d890a 0x2c441e48c6104b2 0x7a4390873d0f02)))) (q (q (q (w 0x1dc43ac875512aa 0xb540ba84d50dda 0xfb446784290832 0x12fc1f783f302a2) (w 0x131426188511186 0x40427283470006 0x1234242878f00a6 0xcd446b888108fe)) (q (w 0x20540de803d005a 0xf60ae835f13d6 0x155c0bd838915d9 0x39b2043c0e501fe) (w 0xf142c787190252 0xdf44e34087810e 0xce40f580e51386 0x21c1a083490bc6))) (q (q (w 0x1e3c2b083890316 0xb7c2cc8b7500da 0x214446183130dba 0x1c840ac41618006) (w 0x11bc22787f70e82 0x333c0368ab308ae 0xfb401688810832 0x5441f98161119e)) (q (w 0xfbc09188ad102a 0xc25d847f097e 0x5860d382c082b3 0xfb400181651452) (w 0x11fc25f815107e6 0x5660ac80030976 0x5fc296870f0765 0x12ec23f8159005a))))) (q (q (q (q (w 0x139456941598006 0x22e4091833511ae 0x5444678419005a 0x56645681590006) (w 0x5fc0b0800f0201 0xcd400181510a52 0xf4426a400f805a 0xb8c0ed84970b36)) (q (w 0x1d7c3ba852108ba 0x1b24470899f12ee 0x394461810302f6 0x39cc015416189ca) (w 0x58401e81010076 0x48c016833511ae 0x3c45c8e2d0106 0x3e456815902ba))) (q (q (w 0x84c14b83490c6d 0x62c4e38945010e 0x155c03688150712 0xc4c36e80ff01f6) (w 0x48c0ac80e5001e 0x27ba007c8511186 0x145421f402b829a 0xf60c883988077)) (q (w 0x1c2041c5150335 0x18d433940718b96 0x3fe0f1824e810f 0x382080c0030c1d) (w 0x17342de40e18ba2 0x148427182d48247 0x6643fb414d91ea 0x22f20acc8931062)))) (q (q (q (w 0x174c3c9415d8326 0x341eb80330072 0x11c3c7400d8182 0x694090812501b2) (w 0x1d9c18a8aca8067 0x30631a8d168073 0x17aa0b0c893115a 0xd6c093418b8862)) (q (w 0x375c31784e88323 0x34340634199952a 0x13943818922818f 0x190c10f8ab68337) (w 0x100c36c41bd86aa 0xf1c1e48df705ea 0x1c020dfc7190ebe 0xfaa0edc471163e))) (q (q (w 0x80c605824b05fe 0x251c29041e586ee 0x15341ea420b8cca 0x88450e421f89e6) (w 0x99413683828473 0x1360268c12849f 0xa546d383410799 0x3845d442518406)) (q (w 0x91c38983ea81c3 0x9961bb8203047a 0x9242d68e1b1491 0x141c0f342498246) (w 0xeac50941e7875e 0x24e41dc867906ee 0x38215cc203190a 0x353c6058c130472))))))) (q (q (q (q (q (q (w 0x386001820308e2 0xcf46d3890f1469 0xbf2160c1e30006 0x20e443d82cf819a) (w 0x271c49980e901ce 0xb7e3ec86cf032a 0xb3a17fc27f138d 0x30ea167c7f10fc2)) (q (w 0x1ebc08182df14aa 0xc56337863085bf 0x18fa19bc0f7138d 0x78c1a88339045e) (w 0x39407b82df03be 0x10b45b4422f866e 0x1f6439f845908a2 0x179c70783ca8673))) (q (q (w 0xe247018457171e 0xf144448451052a 0x14c09c80570792 0x229c342805b0212) (w 0xcf609480e91082 0x22c444481ff0225 0x15dc53d85b91c1e 0x1fb475085e70bd2)) (q (w 0x148c0cf88ad08ae 0x8bc19c833d1bee 0x1d7c38c86850252 0x229c3ec873f11f6) (w 0x3a407b82df1082 0x1f643678179066e 0x4dc0e0422f81ee 0x1b3c0ca82fe866f)))) (q (q (q (w 0xbcc4ee42ff8fb2 0x115c1a882cf090e 0x28c431f8215190e 0x180c30b84e511fe) (w 0x7140e4855d0bfa 0x6ec0e380050012 0x5d43d582ff0372 0x27643ea87a105fa)) (q (w 0x23ec3af87750d06 0x130c3ec86cf032a 0x248c1664009898a 0x2e8424489c701d2) (w 0x14e40ea88490bfa 0x1f543d080090a7e 0x1f6436781950626 0x230c26387f08013))) (q (q (w 0x71622b84df1196 0x21443f08b090cbd 0xbf417f855d10b2 0x67c26f8457038a) (w 0x29bc4808df70a46 0x276416f822f0012 0xc47d86830ebe 0x1a1471b400981ee)) (q (w 0x79c2388b1a833f 0x13a20e2c0031612 0xff46a6819f19ee 0x14240ed419f8ad6) (w 0x71e00186851762 0x71c0de8c550865 0x13a20a9c15311ae 0x274c57081bd038a))))) (q (q (q (q (w 0x137c0a9819f1aca 0x54e081851f1b26 0x353467b808f09d1 0x23e078856b07fa) (w 0x9fc6d9419f8206 0x6c0bd8b6501d2 0x65409e8cc9079e 0x67c0bc81c590a2)) (q (w 0x1da43af890d1336 0x54e22b845d02a6 0x33241e7801b0289 0x1d7c4cd8a57027a) (w 0x2dbc52d401b8a46 0x2d7410d84e9095a 0x1ec467b8b2b152a 0xc047856b1a9a))) (q (q (w 0x1c20f3c12903b7 0x1c9412787ad048a 0x1fa45d78b3d09d2 0x856094813d03ce) (w 0x1d42117c10314ae 0x353467b8b3d1cee 0x295c09482690ad6 0x2fec3ef42cd8206)) (q (w 0x243400d822f059a 0x6e0a985230ed2 0x54e6fb8e590ed1 0x1e0c1228c63105d) (w 0xe041c182d1167a 0x295c1c4812904d2 0x1da4390846112c6 0x8be6fb875f1336)))) (q (q (q (w 0x46410383891c05 0x2cf42b28963175e 0xb3634284711122 0xaec0fe82290c25) (w 0x7f65d784f70ea2 0x16442ca824101c1 0x1cdc281859b00da 0x1bac1f884010476)) (q (w 0x7ec4b187350ef6 0xb340fe883d04fe 0x394074841507de 0x5ec619845318c6) (w 0x11842ea80030d0a 0x1d7c4cd89730e42 0x24340ca8763139a 0x4f40948df70ed2))) (q (q (w 0x118452b8153045e 0x41404d401b8036 0x15ac4d740e18792 0xa9c0368105879e) (w 0x114c1f780e10536 0x1c84359899b007a 0x4f43b4875f099a 0x118c3da8523165a)) (q (w 0x26ac686401b8036 0xfd463784390402 0x1341488cc1011a 0x39403683cf0406) (w 0x27449182950536 0xc342890d020e 0xa84039403d812a 0xfc357809b012e)))))) (q (q (q (q (q (w 0x1cc40bc83f10d9a 0x106c0c184cd0d56 0x114c3ba8521029a 0x61c3a087691552) (w 0xa9c01e403f88c6 0x130c231803f020e 0xe8a01ec01b098a 0xb5402d87150392)) (q (w 0xfe07484e509c6 0xfc420b87310305 0x1d7c4cd845308a2 0xf14151803f0a42) (w 0x5ec07481090792 0x1c8448681951246 0x11840c384c50986 0x15a41198a64807f))) (q (q (w 0x6fa039c2a50546 0xf1c2ee85db04c6 0x2384002871900e6 0x1cc43bb817907e2) (w 0x60c0d184e5099a 0x114463187750a42 0x1d043b4879d08a6 0x118426284c3007e)) (q (w 0x29cc09d8336800b 0x1314096873107e2 0x187c1618600807f 0x1b41a0834919de) (w 0x31a039c283079a 0x8a4238824103ca 0x26bc2a28c0b06ee 0x8ea046c0030d0a)))) (q (q (q (w 0xa5c1428bdb17b2 0x1cc14a808d00da 0x105426484cd0a62 0x114463183ef004e) (w 0x1bcc39e871908a6 0x1b2436688e10f3e 0xfc00080e902f6 0x5d4272800301ee)) (q (w 0x1ea409686e70e46 0x130c26284e301aa 0x315427440018036 0x1f8440d81bd08ee) (w 0x139c000885910a2 0x1401e84df09ca 0x24340e240018036 0x9e3af899b0ed2))) (q (q (w 0x33ac1a88abd0589 0x1f7c417856b1656 0x5e45fd8027042a 0xf42628103072e) (w 0x1da4486801b000a 0x600085210ebe 0x8b412283731125 0x2a944ee85b30b2a)) (q (w 0x67c46788d7167a 0x17c42fc8415056a 0x25dc26c8aa109b6 0x674364895d133e) (w 0x116416a84570d0a 0x131400280010a32 0x3dc004801b0986 0xa1415440278006))))) (q (q (q (q (w 0x7341a4823b0792 0x984335403f83a2 0x2f3455f81d7128a 0x1b244bb88e10e32) (w 0x104086407382f6 0x2f3406b80730696 0x1aec36489770d6a 0x5ec47087190d96)) (q (w 0x115420c803e8083 0xbec0868021003e 0xf241e2825d0746 0xa545ed856c803f) (w 0x4141f786908043 0x964140806d03e2 0x42c0eb8021078e 0x7c1a083490696))) (q (q (w 0x1bcc39e87190082 0x1b2c36688e10d76 0x4c413f80cd02f6 0x9c09e813b026e) (w 0x1401e863501ee 0x5d428c80030012 0x1bb437284c50986 0x116416a87150df6)) (q (w 0x214200fc01b0002 0x422b801f011e 0x6081801b000a 0x22142cd84e50415) (w 0x140464f8c9108ae 0x33ac2d186170442 0x6e4408e23152a 0x2e1c3318d1b10e5)))) (q (q (q (w 0xe241e482950c6a 0x3844303401f878a 0x1a146218d1b02ae 0x9e07380ca8043) (w 0x2214010892310e5 0x1b414a8389003e 0xd0448b83c9078a 0x53200fc5d50c6a)) (q (w 0x4f4470894b033a 0xf1443987190e3e 0x16c433e8389177a 0x18ac2b183f307da) (w 0x2a44518821d08e2 0x137c62a835d0ae6 0x400d84611072 0x40c00180090c6a))) (q (q (w 0x861a0868501ee 0x1da4390890d003d 0x221200fc4610a42 0x6c00f84e50042) (w 0xc00486350002 0x1a1407b81030a2a 0x5bc10f8872803f 0xa74390897700da)) (q (w 0x198c3b48761052a 0x22142728521014e 0x862b384610c6a 0xfb428481871041) (w 0x84567862b1076 0x18fc32185710ae6 0x1a1400d8461003e 0x18d4000810301ee))))))))) (q (q (q (q (q (q (q (q (w 0x628a80030012 0x248c41080ff10e5 0x198c3b4890d030e 0x22142728461190e) (w 0x1314119401f8c6a 0x37dc2908a890986 0xa7401a87690f3a 0x9b412f403d88c2)) (q (w 0x9041bb89b11a52 0x15f42d9803d00da 0xb0201fc2550cba 0x80c4a082b90c72) (w 0x1063428b1f03c6 0x1e742298b510bb9 0x1b414e80350e82 0x1a1401f84710082))) (q (q (w 0x18d400088771082 0xfe23080030012 0x6f401f8aa514f5 0x24000863510ee) (w 0xdb43b4403f8006 0xc2c29087ed00da 0x19f464884df1d42 0x33dc53d8b6f0b72)) (q (w 0x23c6a6856b08ae 0x40c0de803f115a 0x18d400088771082 0x17201fc0030012) (w 0x1d04197872106fe 0x11c403884530a4a 0x12f455e8ea107de 0x22c424a86110906)))) (q (q (q (w 0x145400186430682 0x353422b8b6f03c6 0x3a402d405d811e 0x26ec1dd84f500aa) (w 0x342c73a8905079a 0x1744568b8f053a 0x210408186430682 0xc004863510ee)) (q (w 0x1b4000803f1162 0xa7401a812a80b7 0x159c2b588ad171e 0x4420806d00b6) (w 0xfac6db888880b7 0xddc1328cc1045a 0xa1a02ec2030d0a 0x26c42248b050ace))) (q (q (w 0x1e1c13788ad171e 0xd0402e82950616 0x16c1018d950582 0x18d443b81e303ba) (w 0xfc45880030012 0xd5453d405b8002 0x80c18a405d86a2 0xa744cc40718006)) (q (w 0x22242b58391115a 0x1ce02e82bb19ee 0x3946a688cd1385 0x1b419d81eb00e6) (w 0x29ea02ec05d00e2 0x22c402d805d167a 0x40c0008877007e 0x600180090c6a))))) (q (q (q (q (w 0x5c00a80110e2d 0x33ac2434011967a 0x232a01fc4e502aa 0x1c4036803f154a) (w 0x74c1ed853d06a2 0xf741ec81d5039e 0x18d4000887b114e 0x20aa01fc0030012)) (q (w 0x11841f681870a12 0x18fc46185710c56 0x444538ceb0c86 0x2431a887b007e) (w 0x281202dc0030002 0x324447782950e4e 0x121c0478b6f0b72 0x14f429d81030b3e))) (q (q (w 0x7540e781d307b6 0xfc00883dd07b2 0x4004863510f6 0x17602d83410006) (w 0xddc23082951609 0x11c409182411186 0xd0402e806d0082 0xfc008853b00b6)) (q (w 0x4004863510f6 0x29dc04740118006 0x14443e584871296 0x4446584e50cca) (w 0xf641ee887b114e 0xf6c0e981cf03aa 0x429f853b0a7a 0xc08180090c6a)))) (q (q (q (w 0xd5c038400181ee 0x1da2004c5150032 0x205414e8c87006a 0x203c40584e519d6) (w 0x1b400080090ffe 0x137c0e3401180e2 0x1da456785211aae 0xa740c380350ffa)) (q (w 0x203c40585d508c2 0x205201fc0010ffe 0x20640de803f19d6 0x24038806d0022) (w 0xa546e540118002 0x115c33e8c9109be 0xd040478b6f0b72 0x441aa83511aae))) (q (q (w 0x1b201fc0090002 0x39d41f98571135e 0xd040e384df0a0e 0x441aa83511aae) (w 0x24000803f102a 0x16c0c387fc80b7 0x202c01f881508c2 0xf0201fc0090002)) (q (w 0x1da403688070e42 0x11846438e75032e 0x1f7202dc4e50d0a 0x24341b6817903ce) (w 0x33cc3fe876900da 0x115c40383a10a42 0x23c5b7890714ea 0x2064272805b102a)))))) (q (q (q (q (q (w 0xd441aa8d57007e 0x203c3ff80110682 0x407b80091016 0x2d945c784528023) (w 0x11840878814807f 0xacc247806c80b7 0x201431a805b052a 0x118c3ee8461102a)) (q (w 0x2da45b386d080b7 0x18d43ec873f00b6 0x33202dc8051016 0x3bc076818d00ae) (w 0x126c4e3833908a2 0x2da448187d90e7e 0xfe4229405781ee 0x1cfc481805700bb))) (q (q (w 0x1b3c0bc80f70fb2 0x5e202bc0f70fb2 0x4402b887716ce 0x2da43ec873f0d9e) (w 0xd04581405781ee 0x6ec41c83270bfa 0x3dc00181b9036a 0x223412488be80e7)) (q (w 0xb2c24388cb0b0a 0x17f453288ff0992 0xf6443d88a70bf6 0xf6c0e981cf03aa) (w 0x14fc29d85390a7a 0x276424d807300ae 0x240c3c887050f42 0x1ebc3ea868316d2)))) (q (q (q (w 0x4402d801911f6 0x145400180f70002 0x1ce5d8887e80af 0xfe47228c611076) (w 0x139c17188851042 0x1dd426f849b09ca 0x1cf43af85210a46 0x23643d86cd11c2)) (q (w 0x20ec04acae1038d 0x139c44288211c8a 0x2a6443b84df09ca 0x21ca04bc0030c6a) (w 0x5e4238813d023a 0x208404a85070b4a 0x234722883b030e 0x15c31a88771532))) (q (q (w 0xc07b800100b6 0x48c6bd408d8022 0x18d443b801f1102 0x190c0108e22803f) (w 0x23400f860706b2 0x25c290875f1336 0x15c31a88771532 0x4008805b0032)) (q (w 0x7e28a800301ee 0x6415980f11101 0xc07b800100b6 0x115c23187e70a2a) (w 0x4400f84611102 0x15e5fd88308043 0x18fc3f4815f0fbd 0xd640b789b502f2))))) (q (q (q (q (w 0x12dc3f989d30ff6 0x6414a82ad0566 0x1c6400f846308ae 0x1f6436788fb0f86) (w 0x16c6eb80210c6a 0xc07b80010022 0x56c519408d8a2a 0x115c04680f0812b)) (q (w 0x3544219408d803e 0x3d406c82b11c92 0x1a144e080950f1e 0x145400c81a51b22) (w 0x25e31a86d0812b 0x39456883410065 0x16ec04a89c7052a 0x15c04b81291992))) (q (q (w 0x16c00c808d02e6 0x118422b80010022 0x18d43ec86cf003e 0x3dc28a80030042) (w 0x2e3c1a987ec8043 0x7c22b84630042 0x4008805b0032 0x607b85150006)) (q (w 0x102008c13d012d 0x35dc45e824108e2 0x7dc1a083511602 0x4443c807106ee) (w 0x400180f7114a 0xd04038401f8a2a 0x7c14a83cd0043 0x222c0088879027a)))) (q (q (q (w 0x400180f7114a 0xd04318401f8a2a 0x21e414183cd03d6 0x359c36686f30022) (w 0x4f407b801f00da 0x400188a51116 0x2af414f40338a2a 0x15ac22b8b3d0592)) (q (w 0xa6c45c87ef011e 0x1b400c8033053a 0x4f40088879003e 0x229407b80031116) (w 0xa7a008c5150002 0x22e40478a1b08ae 0x9946bb806d053a 0x14540048011167a))) (q (q (w 0xa74036401f8002 0x77c04582651172 0x14540008011003e 0x22e40ed87ee803f) (w 0x9ec14e829b0032 0x145400089bd0252 0x1edc6218d768067 0x1a14019806d03ee)) (q (w 0x428a89bd175e 0x7e008801f0252 0xce6bb823d0e49 0x91442384711651) (w 0x2cf46bb87250232 0xc3428d6b05ba 0x428a89bd175e 0xca020c0110252))))))) (q (q (q (q (q (q (w 0x2ebc020806d03ee 0x40088129137a 0x3222019c01f0a2a 0x1bcc3378c0b03d6) (w 0x5e41e686cd0682 0x7e008801f0066 0x8143db82890121 0x32ea019c68503f2)) (q (w 0x11c445b85650832 0xce342803307aa 0x396c0bc88290252 0x1f64367873f00da) (w 0x15e45288790c6a 0x9ec49980191019 0x18d43ec86cf00ae 0x1454001801f10f2))) (q (q (w 0x7e008800101ee 0x19ba028c63500a1 0x1b341a086f317fa 0x21e40208179079a) (w 0x1b400c880d00a2 0x145400080f70006 0x10600f82950022 0x238438c80210791)) (q (w 0x86020801f052a 0xd446bb886d049d 0x7c00880710472 0x8428a80010082) (w 0x8404b88788043 0x3dc28a80030002 0x89418287868083 0x190c1c183810c7e)))) (q (q (q (w 0x239c56883890682 0x4407b80410252 0x21e431a801f052a 0x145400180010042) (w 0x8b46e08c228003 0xefc3d78a810e0a 0x64342813d03da 0x407b88a505a6)) (q (w 0xca008c5150006 0x1a143ec873f136e 0xc45282d30032 0x4444589291b86) (w 0x4628a80f70002 0x3246bb826706ed 0x3ec00c81e10112 0x21e449482d306c6))) (q (q (w 0x7e00085150022 0x1a7c1bb850d12e9 0x21e416980190f5e 0xc92010c8a5027a) (w 0x7c010888b1886 0x1a14008887901f6 0x3dc00082d30032 0x2443c40118a2a)) (q (w 0xc00082d30c6a 0x37409040098a2a 0x24a41558d77069e 0x5fc25580fb06c6) (w 0x145400082d30032 0x8fa00fc0090022 0x1a144948329013e 0x3dc169801902fe))))) (q (q (q (q (w 0x7c16d80090022 0xc452813d0002 0xaac49440218a2a 0x10615789288067) (w 0x8407283bf1a0d 0xb6c3d781ed0e0a 0xcc0208d77003e 0x3dc00082d30032)) (q (w 0x4f400480110006 0x822001c515114a 0x11c11f401f81ea 0xe945a6801f02fe) (w 0x24a46e180031116 0x6401980411aee 0x416980090022 0xac4423401f8a2a))) (q (q (w 0xe945a6801f06ca 0x35dc6e180031116 0x2400880330082 0x428a82d30032) (w 0xc0c980008007 0xe31a81a08003 0x222a004c0a11019 0x4645b86570146)) (q (w 0xdea00cc1931115 0x5fc00085790f76 0xa4c1108786803f 0x252400f40218522) (w 0x45a4401f8002 0x7e00f82d301f2 0xed2019c19308f9 0x1d435e816d01ba)))) (q (q (q (w 0xb42c98e8e8083 0x14600080478a52 0x5fc00087bb0af1 0x16e0bf81a880af) (w 0x208a038cd6103d9 0x12ac16d8071030a 0xb9c02d800b0236 0xefc001405780ae)) (q (w 0x5fc023400383da 0x11e02b800104ae 0x318439d899f0061 0x11146d884748063) (w 0x1a6202bc3e70882 0xdc442b80df0d7a 0x5fc000805707da 0x3ec4948dc3003e))) (q (q (w 0x184423d405b85a6 0x16c068847507ce 0x19740188e9b02a2 0xfbc74a801908ae) (w 0x16e24280470812 0x12941f3879708f5 0x3443de408b88ea 0x22c0a8408d9d12)) (q (w 0xec41d780148117 0x1cec4cf89ed011f 0x22c74d8c610832 0x141c046869900ea) (w 0x121427c805b02ba 0x24a46e1845702fe 0x102400f83ef1d2a 0x12ec02382d301f6)))))) (q (q (q (q (q (w 0x11c169800101f6 0x11ec2d7819880b7 0x1af2045c44307da 0x2363d8821b01be) (w 0x104032811104e5 0x11ec22083110d7a 0x5fc6518493011a 0x370c03a85cf05a6)) (q (w 0x12d434c818b1252 0x7c02d808b01ea 0x23602382d30812 0xf9c02b80d108e9) (w 0x12ec0a8861108f6 0xb4c0bf8001011a 0x15e02384091b86 0x243425d80e510bd))) (q (q (w 0x31840188741090a 0x115c00080571d36 0xfbc0238e950032 0x23631a833480af) (w 0x2ec454c8d0d1945 0x173c2838e450116 0x23401b8e9b05a6 0x16c16d8dc30a0e)) (q (w 0x15c74a845707de 0x12e202bc0470812 0x2cda02dc00108fe 0x1d94001408b8002) (w 0x12fc25c80e50946 0x37c02d817f0002 0x22c16d87b10123 0x24a46e1807505a6)))) (q (q (q (w 0x2a46c78cd6812b 0xf8c74d409f8ce2 0x4a403484dd0832 0x44423d81690886) (w 0x22404f80ad0096 0x370c03a82d302fe 0x1b3c42f409f9252 0x39400c8e950fb2)) (q (w 0x15c0008047097e 0x1bf418b83928147 0x238414e895d0e32 0x5f2054c85f0d92) (w 0x1b404f8759121a 0x64c09e88b90152 0x1b04051808d02ba 0x22c16d8e950a66))) (q (q (w 0x7c34c809505a6 0x121425f80e50032 0x15c00080470972 0x7c34c80750122) (w 0xb6c00c89291b86 0x11c16980570116 0x22c07a84be8117 0x11c169800100ae)) (q (w 0xfb40688e26808f 0x3d406c8ab50976 0x18c02040578002 0x10603a80b7015e) (w 0x3a6c2cb854b0cd9 0x25d416d86351476 0xed413380b30126 0x34c0b38307002e))))) (q (q (q (q (w 0x484024848501a2 0x474484bb097e 0x4c023801f02fe 0xb474a80d901ea) (w 0xfb404084470876 0x455a8e8f0a0e 0x5fc646805709be 0x24a2009c0d901ea)) (q (w 0x7c0bf8013009e 0x4e07a848101ea 0x13e023817f1755 0x170c0d781ed05b5) (w 0xe4474a813d0002 0x1624283815d0032 0x13c6e18001005a 0x2460008b8a8117))) (q (q (w 0x5c425d80df08e9 0x7b4001838901ca 0x12ea001c17f0002 0x23c23a80410222) (w 0x4a435e816d01be 0x2a6404882db0006 0x1d400c804702fe 0x370c00f80130d32)) (q (w 0x13c000808b1252 0x16e521805a8007 0x16fc38682b300d9 0x16c1f6844d0b36) (w 0x106418783070242 0x9b474d808f002a 0x2cc30280490096 0x18c0348389015e)))) (q (q (q (w 0x5a403081470252 0x3a5400c804702fe 0x7c009869900ea 0x22c02789291b86) (w 0x118415f405b8006 0xadc74d81150022 0x234047806d0c0a 0xa54338806700ca)) (q (w 0xb6c05b80af0082 0x11c0bf80fb0222 0x1a6403a8e950032 0x22c494801f0026) (w 0x370c02d80dd0006 0x8840924003809e 0x2ca008c049016e 0x541da827505b2))) (q (q (w 0xfcc1f68011011e 0x11c0bf8003097e 0x4c34c80750002 0x3740458929003e) (w 0x13c6e1805b01be 0xfb413880a48007 0x2cc024804b002a 0xc1158063015e)) (q (w 0x22c02d80dd01be 0x370c494869900ea 0x11c00f817f009e 0x2eac16940038026) (w 0xe0bf80470006 0x4005816b12b1 0x164019800302fe 0xb40b640038006)))))))) (q (q (q (q (q (q (w 0x5fc0a180750017 0x36405c40118006 0x7c34c84670282 0x4e6e182d30006) (w 0x19c05787b100d5 0xe9400a80490c0a 0x5fc00883ad0752 0x934494807505a6)) (q (w 0x460018dc30026 0x4406f802d00f1 0x370c009800305a6 0xfb41f980b08023) (w 0x5fc05b844d044a 0x54024807901be 0xb411583a9074a 0x370c00980750286))) (q (q (w 0x6649482d30006 0x6422b829d0d39 0x3a6c74a8e2d0b82 0xea41de806d0022) (w 0xb411583ad02ba 0x24a400980750286 0x2da00ccdc30006 0x12400c87b1056e)) (q (w 0xea41d280df002a 0x5fc016822b00f2 0x1d4001814305a6 0x664948dc30026) (w 0xce06e83a502cd 0xa5422b841912a5 0x54024805f015e 0x90c123806500da)))) (q (q (q (w 0x4474d8e95045a 0x50c49480750066 0xc1698dc30026 0x108c057404182fe) (w 0xea400540478092 0x640338047002a 0x1d400880330082 0xc0bf80130286)) (q (w 0x2e4948dc305a6 0x58c34c814316f9 0x7c0bf807f0752 0x24a46e182d30006) (w 0x4e1c180028023 0x112c0088a310029 0x1e200cc00b07ce 0xb4c2e2844b01be))) (q (q (w 0x642020cdc3075a 0x24a4169804902fe 0xd6c2bd8640808f 0x10402380df07da) (w 0x2c00983ad0032 0x370c0a18033002a 0x440bf800305a6 0x2c00085928027)) (q (w 0x207431a82da8033 0xeb41ba815d1a0a 0x641f684410456 0x115c0938e2d01be) (w 0x2bc14a82b70442 0x934032805f1d36 0xcc00a80490026 0xb4c001817f0286))))) (q (q (q (q (w 0x4400589291b86 0x5c024811e8017 0x50407a80d90066 0x7c0bf800b0d32) (w 0x24a46e182d30006 0xb5c06d400b8022 0x323402483ed002e 0x3a240a080f501b2)) (q (w 0x2c03a80810d32 0xb4c6e189290022 0xe001801f02fe 0x2efc2eb859b14fd) (w 0x12e42b3854f0a96 0x1cfc3c8863b18c6 0x12a431a87d911f6 0x1c3c16d8ea30946))) (q (q (w 0x95c05e8e550956 0xb402c84571452 0x5fc000852b0a52 0x429580510006) (w 0x7ba001c00302fe 0xd845e6845d093a 0x139447f8a6f1c2e 0x29a44bb8b710722)) (q (w 0x1eba005c8fb0e32 0x19a2008c29d006a 0xe341e340138722 0x5e14a86a4802b) (w 0x229200cc5351a95 0x6d4142401f91e2 0x3944624033836e 0xe3c4b1840b0e32)))) (q (q (q (w 0x304a020c8291172 0xe4417c40478042 0x12e1ab8c0a8093 0x11a027c6df03e5) (w 0x12ea023c203009a 0x136000887f0b6e 0x14644584111121 0x102a02cc2e704f9)) (q (w 0x6042d3405b81ca 0xe4c1a0814e80bf 0x292c364895d084e 0x16e09e839100b6) (w 0x15c23a84a7028d 0x40d284bb0b12 0x101c268838680af 0x5ec6188451003a))) (q (q (w 0x1e4415384650136 0x177200ec13711f6 0x11a030c461037e 0x4f471740478ba6) (w 0x14ec29e85d880c7 0x80c02f804680cb 0x116427a8520808f 0x1a5c16a811280bf)) (q (w 0xd32033c05f0692 0x1ebc3ec890d0e7e 0x1e4403040698002 0x5638c801500c3) (w 0x2992035c4b50c11 0x1f0203ac53b0a7a 0x1c64097838f0072 0x13f40bb403991f6)))))) (q (q (w 0x1b414e803480f3 0x206077817a80ff 0x22e0da8e6710a1 0x271c07780ed0199) (w 0x4d445386a2811b 0x1aa41e2408f827a 0x9e07480268127 0x25623582a71609)) (q (w 0x220445c80590fed 0x26e072817680b3 0x27e29f853d0ccd 0x1fa440382e7112d) (w 0x147 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,33),(2,34155844189827213702725657),(3,3874194599633979097127),(4,10201333784),(5,309521886412711815505657462810),(6,102266326540402),(7,131953945624688),(8,36876591438809321911369760),(9,37783433399968342154149913),(10,124523528821349066022862880),(11,71939720181062681467600945),(12,1085498363691016306),(13,4827664141787080094685893543510048),(14,249954599371521844582584388033683141261512058779951121),(15,123157785346075),(16,8781483443984602022030),(19,1823976542460633098),(20,15532473782929555783687),(21,12482486299),(22,1810546),(23,1917051),(24,36876185511350615109320763),(25,20267261987),(26,15975330754186642210848),(27,4501537037571139960902),(28,4501537011180444581917),(29,15100780689),(30,20605326109424923721637943155399852057),(31,1504334232641347654),(32,39881383586437644800280139564608389146),(33,15975704609030874193952),(34,549504029684924445),(35,6863013050369096941683),(36,20771662180299263844568569487238119456),(37,100617126535321),(38,856725236061221055887613321270),(39,421969743123281148477925555645135582461986),(40,856725237610909689315068428314),(43,544750443661985153210983260275),(44,76473413347497387160166416),(45,55314813170812112823869472),(46,183624415182921),(47,1585335794821341216),(48,124523528821343018440474656),(49,481935193276899360),(50,202317723639856),(51,58488567363354081277899218575065088025),(52,67078128795680),(53,7785422317698141175923),(54,1425454),(55,1139534413333717165),(56,702624767815409719),(57,76472675477767977977069622),(58,202317723639905),(59,8855274910681370902640),(60,37783322453789321315172374),(61,116008275566649),(62,157242646298656),(63,15975664056296752300064),(64,157233854021639),(65,123709890470003),(66,20771662135728283683783151844981997585),(67,36876480731300742438445082),(69,1360219032015683619),(70,123617166592604813125746698),(71,17833574498879822239064070),(72,1499289),(73,37783433390988081270030368),(74,4169432588349677502481),(75,549502380149047322),(76,911158025053197449290488053794),(77,157240296472602),(78,157231840673809),(79,1711436586065633340),(80,15100739608),(81,8301872570873602572304),(83,4169432588352093552672),(85,8855450586806804938867),(90,302093035148079938796637126681),(95,940939013525403965817992208413),(96,517963988886544416),(98,16913350779),(101,1823976541990764550),(103,1523835),(113,176484099784736),(121,1080966171660525626),(128,1017928976990388338),(137,123323420671525002857349152),(139,623994323613987630020269703184),(141,138550948626493),(153,64475265903537216046558040005663801376),(159,15238852603523117629472),(162,12323506033798926786640),(164,62126433714193),(165,8634085135073625636896),(168,1925234),(170,4169450602750603026464),(172,8855274910682847248432),(176,8855274888140710928416),(178,16980385906),(185,131956428898385),(195,53332421509149),(196,2535593386648185441986972878233634),(198,1837523629186318408),(199,549504033308999697),(202,157236269940747),(203,37782510941179011878289440),(205,4612122917624391098400),(209,1769969634775760968),(212,123705796829329),(216,139102986281074),(217,1949810),(224,1751918947952836614),(225,72544183072845150305345590),(235,14905419600110310195234),(236,138554169589835),(244,23757471843),(246,517946946456313882),(250,1324087979945549830),(253,1824007879146037254),(255,1842004685469474822),(267,15053106169082507141192),(268,20605326094568736223856816803125919772),(269,138554640146547),(273,64874877435929),(275,1751930493898776586),(285,10994736881380184383498),(296,460569009612033931431685390362),(297,71939831077705953421156518),(308,12483526683),(315,222846737750257574251306500102),(316,34155991763778153507840032),(318,123705259122711),(319,1841990940970115082),(327,19194372128),(335,8634085085594528251930),(350,15704481843),(354,810742502202245148),(361,15033630753),(362,15052993577442018426905),(368,302093036586925975995756593184),(369,3689749681293335527448),(370,102266795638811),(371,139103321661585),(372,216198623455870998),(373,123709823811729),(374,1950190589711351855),(375,1957934),(376,36876591380233388824985617),(379,202317723697169),(385,1657386792527724591),(388,1080966175620202557),(390,16375947417),(401,2072690),(405,16174678130),(406,123705326968946),(408,702640715096104976),(409,1843246),(412,549504032235429920),(413,12282405030),(422,1504359520603340832),(435,132505111167090),(437,508960090112966688),(438,15975330753636013965329),(444,139103389237362),(457,11585118295319336411186),(475,37783433399998032458252348),(476,9335151509361906786461),(481,1139514620849135674),(486,30789547065370),(489,132506252353650),(496,227064049958944),(500,4501537040870547259440),(502,14228750536),(511,16443154546),(512,1657522582549143597),(517,453138950417630014896186064922),(536,15772442738),(537,1080962878159519856),(542,1071985919098724522),(564,111234162421339913628229664),(568,15705333875),(569,10994750418568285085706),(572,16980549746),(575,14295916658),(579,594245071879327059109264850984),(582,14161174642),(583,6715164346859223638048),(584,16443416690),(588,114856808354456190638047291),(594,134704335569011),(600,4501537040867325763616),(601,131953543487632),(615,13577366650333239574575),(617,131956160462929),(619,1053921485226065969),(628,132503232151720),(638,86745039779328865614430234),(640,132507124760745),(641,166033839480874),(643,139103053611165),(649,10551947470167238508569),(654,96723363809126562956509216),(663,139104060407922),(665,122060019384435),(666,16174981234),(667,4612122900030594367530),(673,563008783803703313),(674,124258102993071),(680,16040525991),(686,199027308847139),(687,124259646742642),(698,1585388572453380128),(703,15168348274),(704,15772229746),(707,37783285803524145505853482),(708,14899814515),(711,842273745968218226),(737,138554036166771),(740,139103388975218),(752,72544182901684172054855706),(753,842274297670320242),(754,139104060145778),(759,37783175050993310567456800),(761,139102986403954),(763,1292595219489218592),(767,4501537042520552914994),(771,6715425585332478730355),(776,138554640064627),(777,127556637737075),(784,16980443250),(788,9298244509314483101810),(802,134155989328025),(806,15704481907),(807,1139509673315336306),(808,563012632094400571),(820,4501537011730200395801),(823,102816686727334),(826,129758144315435),(827,579410947868018176104784592943),(831,123709823328401),(833,28455157878),(837,123707273224246),(838,1657452768191971382),(843,15089887040847405711394),(845,4169450602748455542816),(846,4612194984015260418096),(851,7383589410300383433029353218596896),(856,101708047056918),(860,623977999425785753325233504278),(871,3514655),(872,67078128402458),(873,14647165183078376472610),(876,3874140545991747928098),(877,215512265932854),(884,3219755),(887,535990481755430944),(889,3481903),(891,4169432579003291918374),(892,139103322218696),(895,132506252378321),(898,3547447),(899,11585037213481465954351),(900,1013431975909327005),(903,123709286916241),(904,22415990864),(905,842273747646120104),(912,3547457),(916,15570755737),(917,224308358955062),(926,3481935),(927,3514703),(939,4612235522460294537245),(949,3219811),(950,8302034691116553732122),(958,3383659),(959,37783101309053563839152154),(961,98967590625448),(967,1080944184179867760),(976,3449203),(978,409872651033993248),(979,1053922586415644778),(983,28992028790),(985,15101214870),(988,98967590600871),(991,11806997166751857737760),(994,4501253278355532546071),(1002,28186722422),(1004,28723593334),(1005,1053958323832209555),(1009,4501537009530640269329),(1051,11806425144171730042905),(1057,80273610948698),(1061,4169450593402606714912),(1063,4501419935184130932762),(1065,43985431429146),(1069,58830382391325),(1077,15089945614031377539106),(1136,3383583),(1139,549504029752164384),(1145,3383599),(1146,193520556769360),(1149,27716960374),(1151,4612217496515839131680),(1153,4501537032073380495392),(1154,508937547372904480),(1158,3547423),(1160,138554170097787),(1163,1441214006924009504),(1166,1080949679992578107),(1169,157236270161952),(1170,157236673077307),(1175,12766097225604768948250),(1181,2629947),(1182,1974494),(1184,127558516924591),(1186,32988570320918),(1187,3121505),(1189,3514721),(1194,3383643),(1198,3416379),(1201,1441252493656293408),(1202,1134987379708313724),(1203,563008783400566813),(1206,508937547372871712),(1209,3547439),(1211,3416445),(1215,9298244509317838848174),(1225,1135035761172635702),(1228,270242369075724320),(1229,3383631),(1231,3416411),(1235,19260899398),(1239,127556637876399),(1245,30789547065366),(1249,216198623187435542),(1251,67078128402454),(1254,3481969),(1255,134155654119634),(1259,252227970566242336),(1273,36874451373273804087492634),(1278,12282290222),(1283,131953073455153),(1284,131951059410991),(1287,1507433),(1292,860217),(1306,100616925012106),(1311,1441220603993653277),(1312,1080987620526956701),(1317,1288079525166710806),(1322,100065759412247),(1323,436897547735531546),(1328,4169450606599229603872),(1329,3579064711049474424854),(1337,43985162993690),(1340,1288131758478589974),(1341,98967590600794),(1355,83017154822176),(1357,1925342),(1362,16980041909),(1363,226511810953248),(1366,531474787768467478),(1368,1071986469458690123),(1369,15101296848),(1375,15089999657227509891106),(1377,37783101295536165739692064),(1383,16980050101),(1384,549504029483728928),(1394,176477723648032),(1395,549504029752229920),(1405,13577366650333239771216),(1406,15101296800),(1410,4169432579003828797472),(1417,14898847815),(1423,15973761225),(1429,16174735529),(1438,1499305),(1439,3874140543242431954978),(1444,14899396743),(1451,1657393389933232205),(1459,1504253408939999259),(1460,4501537032073648930848),(1466,14899667079),(1475,1441220604195176480),(1476,157234122457117),(1478,1441220604195110944),(1479,131947905630289),(1481,139103791669429),(1482,1044959373263708334),(1490,842273746773524627),(1493,15101198496),(1505,37782510941179011878223904),(1507,37783101309046964621672465),(1508,100062739390518),(1510,114859759342613975515176992),(1511,14315123789751940145186),(1516,1441184319908610073),(1517,14905419600110645796898),(1528,13356005721448725102683),(1541,101167352119471),(1548,1288161447306461216),(1552,11031603344631304355874),(1553,11437499272096421175334),(1582,8264979100320718872634),(1584,1504261105521393734),(1585,183625623232592),(1596,999914578212225170),(1615,16980517033),(1621,15168037033),(1622,216198623455871002),(1635,15772401839),(1636,131953878499355),(1639,1818799),(1640,1139539913106628796),(1641,1080963972637270070),(1642,139104396083425),(1653,1974456),(1663,8781442908838572515472),(1669,4169432579003828789280),(1670,124806650757288),(1675,64877293428768),(1686,102816686727315),(1689,9298240005718076661856),(1691,16980287672),(1712,10469466139),(1715,1288152645173207072),(1716,123152483745867),(1719,1085491767225417775),(1721,128655343706227),(1723,1008905284121591904),(1727,3357573160184586780704),(1730,1441214007192444960),(1731,175925887426585),(1733,197919140020263),(1743,227057070923835),(1747,6863017558368784269427),(1750,37783101309056310470631456),(1762,837755300987248698),(1764,37782510941179011878092822),(1777,12987070839973862924320),(1781,950361788171845811),(1800,1139542662825083061),(1803,14020088509750865256508),(1806,102816619479187),(1822,4501537040867594199072),(1826,16980025497),(1830,9335133469124001595504),(1833,9335061411529963667552),(1835,535958595448463392),(1840,8633923006042299809964),(1853,1080964526017429616),(1856,1080980472493310064),(1862,11843863570073084321824),(1865,68008940267284170283630647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563735 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd9a052c0011279 0x1912054c5cb0a02 0x454d40ad87fe 0x2c61f08790815f) (w 0x1782059c0010d1a 0xdc3f640b79992 0x1e442ee82a709ae 0x369c059403791f6)) (q (w 0xfbc2a980370c6a 0x42b380cf0a66 0x2e631f8acf0c56 0x174c55282030041) (w 0x1fa403187ec817b 0xd04582809509ae 0x25605b85670172 0x7ac072806b0975))) (q (q (w 0x1b4503896d1376 0x2e600083411282 0x1fb2063c2e514e5 0x63c39f84d718c2) (w 0x31c31a87d915a2 0x33c29983ef0172 0x18ac000834108e2 0x2dc04a86430c76)) (q (w 0x2940b980af0296 0x25cc0198034812b 0xd045828cc8816f 0xa542598da704a2) (w 0x2e6101804719fe 0x235c42888c30109 0x2c42ee4085915a 0x1b45038117010a)))) (q (q (q (w 0x40528173019e 0x2cc31a80688163 0x5cc06780b10172 0x2ce2b38095014a) (w 0x22f445c83910291 0x2e6445801f0fde 0x159c05985d30161 0x2ce05280950172)) (q (w 0xa5425986b11b4d 0x80c02380e519fe 0x66c43940c78b9e 0x270a064c88510ee) (w 0x1c17189d70212 0x148421a84030936 0x1da43ce830311ea 0x45c29d80b7010a))) (q (q (w 0x2e40368a070162 0x21606780a502e6 0x31c058c4711281 0x1a431a80c9010a) (w 0x5cc04a80b90166 0x39ea042c0cf014a 0x1ac04484bb08c2 0x11c46d38545017a)) (q (w 0x45528cc70406 0x11846648096812b 0xc24283867c812f 0x138442740b38712) (w 0xdbc10985f9090e 0x2f6405983c5078e 0x1b24470895d0e32 0x117449182550b66))))) (q (q (q (q (w 0x224c219881508b2 0x2e65c780cf1992 0x1e944ae85f90e0d 0x233c49184190d92) (w 0x332436880bd9126 0x25403680af08c2 0x33c5c7809719a6 0xee2063c085014a)) (q (w 0x9446d382530c72 0x174c66382030082 0x35dc4458571019e 0x1a9a020c0010ae6) (w 0x1c642ec86d30f12 0x23843ce834b0692 0xa746568035079a 0x954020806d1ace))) (q (q (w 0x2a940488d770012 0x211444585730ace 0x2645c801f1166 0x24020c0c110f1) (w 0x222c45288b908b6 0x2f2004c0a5018e 0x33243688b8f0172 0x33c04a806d08c2)) (q (w 0x459e80910b12 0x466380b0812b 0x1b414e83cc8163 0x25400f88b90162) (w 0x190c1a08085014a 0x26004863b0c5a 0x229204ac09719a5 0x254020c88b0082)))) (q (q (q (w 0x2605280cf0012 0x39451a80171375 0x1ac1a080890976 0x11c46d380210aca) (w 0x42e98cc70406 0x201c0028218802f 0x86446883d1126 0xd046858a9b0289)) (q (w 0xfbc299862b0c7e 0x248c366873d08a6 0x24432e81870042 0x8d417440218002) (w 0x342c14e803d0212 0x202c456825504f2 0x222442088a714f6 0x2a9459e865d0042))) (q (q (w 0x245c60c40218122 0x114c3a08721121a 0xd04315853307de 0x842b386430c76) (w 0x19d46bf40218002 0x214c14e85b3082a 0x7c45c8d77053e 0x1b4010888b114a)) (q (w 0x8659e8aa5002e 0x201a01ec1611101 0xf0c07280eb00ae 0x137c62e8b6702ee) (w 0x1f645b486cf0e7e 0x1ae44488730c6a 0x126c3ad833909f5 0x21044818b69011a)))))) (q (q (q (q (q (w 0xb9409c813d0c6a 0x141c039402b8056 0x61c42988210832 0x201472280738c0e) (w 0x2362b98635000a 0x345a04bc2410f05 0x18d46cf408d811a 0x1d603a887b0f22)) (q (w 0x12142a58ab109b9 0x255425d84bf009a 0x18d43af80e50b36 0x240c47a8a6314c2) (w 0x1d42b385d3011a 0x15c52a404d8002 0x209c1c484df01ca 0xe40f68b69138e))) (q (q (w 0xac02688770c6a 0x1974067857300d6 0x13600085890042 0x11c426f838919a1) (w 0x18d46558b6915ce 0x84067887300d6 0x18ec316807280af 0x295a035c63510ee)) (q (w 0x1ac1ad8805000a 0x1624321863510ee 0xac368800100ea 0xd0431583ed00ae) (w 0x33c02686430c76 0x8401e85890cba 0x405280850012 0x21dc33b88728057)))) (q (q (q (w 0xa7454d848f0c6a 0xf4020802b00da 0x2140048021019e 0x17ba004c001014a) (w 0x118446b88930722 0x2b944b14021971e 0x229445e88b90722 0xb54403402b9116)) (q (w 0x2d5c14a886b0096 0xf641e888d0bba 0x2cfc025c2a50791 0x20f401e84030db2) (w 0x25a01ec963073e 0x2244605828d06a2 0x15cc2ee8afb052a 0x13610185d30ace))) (q (q (w 0x1344d783ef06d5 0x25dc5e6807f007a 0x1d8c3b08721139a 0x224c27285210ed2) (w 0x223441e8889112e 0x66c46b403d819e 0x24440c404d915a 0x16c4658a57000a)) (q (w 0x52002c13d019e 0x248c5e188e110b2 0x16002806d053a 0x5609c827f02f5) (w 0xb5400a809b0815 0x210406780911016 0xfec10b4015914e 0xa7409f84531586))))) (q (q (q (q (w 0x148402f801500da 0x23844cd894b11ea 0xe444b187190e3e 0x1442088a71162) (w 0xac010803d009a 0x22041c881ec800b 0x5666488d71126 0x225c439863511fd)) (q (w 0x30444240219112 0x2554497403d9162 0x1484072875f0976 0x409e84e51b92) (w 0x15e1a1808e809b 0x2b9c15282a301de 0x18d40f682e1138e 0xe44026884110ee))) (q (q (w 0x540108075007a 0x240028041012a 0x333a002c0a5019e 0x194446b40158002) (w 0x865c780f308c2 0x29c03685671281 0x224443585030862 0x2fc45e6839f0476)) (q (w 0x1df44bb8963032a 0x7a43908973121a 0x1ba43b4875f0ec2 0x1b6c39585210ed6) (w 0x225c44988ff09ca 0xc4c067888d107a 0x18c0cd88d2807b 0x68a01ec03d02a2)))) (q (q (q (w 0x17c27886db00ba 0x23ec4a588f50a42 0x258c38c871f1336 0x229c45888ad0722) (w 0xac010803d1112 0x1419180cf0626 0x13f44924021814a 0x4f423088d70016)) (q (w 0x2e6698b8f01e6 0x4ca015c3450095 0x7043bc81d70802 0xf609b8bcd03f6) (w 0x20401e815100a1 0x27344bb81950056 0x1d84390890d12aa 0x14843b4875f0ec6))) (q (q (w 0x225c449887309ca 0x21fa015c88d107a 0xe44272877f02a2 0xf609e88851102) (w 0x23fc0cb831d1b91 0x10f412589648083 0x15fc08083ed091a 0x12e2e984310b02)) (q (w 0x76435c8b13089d 0x1cf4036800d0096 0x292c55686cd0dde 0x360008041019e) (w 0x12fc24283ef0061 0x3940a888d30976 0x402080cf001a 0xac01e804111ae))))))) (q (q (q (q (q (q (w 0x3606783230016 0xae29089470931 0x101423480290f29 0xc6c171808f07f2) (w 0xe445c38d870686 0x11a40ff818c8053 0x1c7447089cd0102 0xa647a80290e32)) (q (w 0x24345c3808100ad 0x1e401487690e42 0xa8c01584f509e2 0x22ac2ce884b054a) (w 0x210406789c702a2 0x22241c888ad114e 0xa2c2a9863a8053 0x210c30b822d0112))) (q (q (w 0x123414a80930a6e 0x1b43f6831d0642 0x2d2425d84bf1096 0x16746d68bc70092) (w 0xa407281511156 0x21dc4538841019e 0x44448391115a 0x33c005800d1162)) (q (w 0x8405280050646 0x292c27e8aac8017 0x2e1c49d8392801b 0x22dc024831d0642) (w 0x22e443c800d02a2 0x22cc452801f117a 0x84005888b108a 0x33c05280050646)))) (q (q (q (w 0x1da4486834c800b 0x2e000875f1336 0x273a006c0011729 0x161c42c401f8002) (w 0x860db81bb109a 0xde2014c3ef0c25 0x12fa015c5c91bd6 0x426040318002)) (q (w 0x10600084b8807b 0x2902025c0010d0d 0x4299404d8002 0x15e000858880a3) (w 0x1c2202dc00116e9 0x463c405d8002 0x1ae000876c80c7 0x1f6a000c0010699))) (q (q (w 0x54036407384f6 0x1d613d897e802b 0x1efa03cc27b1cc1 0x9ec006407f84f6) (w 0x5e00b806c801b 0x1b2023c04700d9 0x14e42fe406d99fe 0xec53c40818a7e)) (q (w 0x197405187e901d6 0x2142328000810b 0x6ac3f440019126 0x19a44738807054e) (w 0x2bf2042ce930236 0x2d46c34089805a 0x23ec38c8819068e 0x8340da804e811b))))) (q (q (q (q (w 0x2b44611838d0716 0x2043d7870515ce 0x194c16587d50f42 0x7e251801e809f) (w 0x12047c29d0bb1 0x166c04c40958006 0x7600e86d0812f 0x371453c82270265)) (q (w 0x743f481a90236 0x1f0c486873f032a 0x1f6404287190d5a 0x225c44488fb0f5e) (w 0x33c41e888d1126 0x7ac014401d8c6a 0x1ebc48680008053 0x2bc6b987d90e7e))) (q (q (w 0x2472000c0050c6a 0x10403883ef006e 0x185c2b385ff090a 0x2bf417381a708ae) (w 0x1be4559863f0c86 0x11c431a8b1f0142 0x2bc6b982ef0596 0x13c1a08009068e)) (q (w 0x600186350002 0x137c27f811b076d 0x2eac57e87e90e1e 0x23ec3c8808505ee) (w 0x2bc44888970b3a 0x18d40008893000a 0x271a000c0af1ae6 0x12143d980e50c6a)))) (q (q (q (w 0xb2c31f86170bfe 0x1431a804f0682 0xc0578d730002 0x233c66480868003) (w 0x20401080108013 0x18d43ea87a10596 0x235c0c488ce8043 0xdb441b80a2806f)) (q (w 0x1ebc41e888d1126 0x18d400088fb0e32 0x13e00280af1ae6 0x42038c1b70115) (w 0x1f543d082cb0102 0x197402780090c6a 0x18d43d7897300e2 0x2600080af1ae6))) (q (q (w 0x76004801d0009 0xb2c0408021006d 0x25cc0388009003a 0x43ea87a10f5e) (w 0x631a80af1ae6 0x262ce839f0131 0x3842000c0030001 0xc4c2e4802b0602)) (q (w 0x59200ec001015e 0x15d429740218002 0x1a6c38f859b1296 0x166c0aa402b9b0a) (w 0xe242f985e509be 0x1e4404c402b8056 0x38f447d8343073e 0x1201bc29d0962)))))) (q (q (q (q (q (w 0x1bbc01b40218042 0x244444b859d006f 0x224441e80150042 0x860018893015e) (w 0x740d985490c41 0x69c044401d8002 0x20ac40d8048809f 0x13c41a882f1062)) (q (w 0x25401080010072 0xe6057801d1222 0x204c40a87ff0091 0x2341c88013013e) (w 0x244447d87c30072 0x2bc0008021003a 0xe60ec88528027 0xc741b7893b0a39))) (q (q (w 0xe427e81770642 0x19fc0d3811b1ac2 0x2bf4057801d1222 0x840168ab308ae) (w 0x4e00080950026 0x9f4289809d0fd9 0xd1c28e871911c2 0x7404a80130142)) (q (w 0x30c031401d8042 0x124423f84af0f66 0x2acc009801d0e1e 0x2540008313005a) (w 0x327c6b740018006 0x7614a832a8027 0x22000c0a50001 0xa4229400985ea)))) (q (q (q (w 0x15c400640218506 0x12c450c83e8801b 0x1144104029853a 0x1400088730d16) (w 0x6cc19d80168073 0x369a00bc9fd05de 0xa542598ad10682 0x27f4177804700da)) (q (w 0xbbc00b81b30072 0x4200bc0cf0072 0x273414e807100ca 0x5c06786830de6) (w 0x1dc01d82ec8073 0x5c01c80cf0f5e 0xccc0024017800a 0xe3c2fb8b888073))) (q (q (w 0x4439868b1042 0x1be404b867c808b 0x258c1c4811b073a 0x23841e687190692) (w 0xd403e82690f3a 0x11441e888d1046 0x38c6c24047853a 0xb142d9867c8093)) (q (w 0xe3c08d8aa50df2 0x15c02380490712 0xec04880a1167a 0x9a40354047808a) (w 0x27ca024c8891122 0x13e14e8d851d1a 0xe3c417806b104d 0x11c0248d61009e))))) (q (q (q (q (w 0x5c01c86810076 0x2ac57e4047800a 0x28642ee40499756 0x13e38c8791122e) (w 0x13c4cd871100a1 0x6b4041804d09a6 0x2440238a090092 0x1160028039008a)) (q (w 0x13c4798071027d 0xb4559829d08ae 0xe400b80010e56 0xbaa00bc045000a) (w 0xd0446b8d370df2 0xc2441883c5017e 0x25dc4cf895d0076 0x248c47087190d92))) (q (q (w 0x233c0a880571126 0x5c4568cc900d6 0x110c0594045800a 0x13402e88d71d02) (w 0x28240ac807f171a 0x1c640a88057008a 0x248c03588e1119e 0x224c01c88ad1992)) (q (w 0x5e0018005002e 0x2e2467588e1154d 0x21cc3458821071e 0x13a2000c0170002) (w 0x2e4c5958cd50b72 0x269c0bd40398ad6 0x1ecc02080e507de 0x86c559861108ae)))) (q (q (q (w 0x5c00280010072 0x14d437f80a88003 0xc00b80050002 0x2002c35f0003) (w 0xe0c0004017874e 0x116002823a8073 0x2023c3ab0001 0x2e94000404980e6)) (q (w 0x13e3898000809b 0x9da02bc5e30001 0x394c0004063800a 0x1c6696800080db) (w 0x2039ce1d0001 0x19bc000407780f2 0x1f62c7800080f3 0x11ca037c06f0001))) (q (q (w 0x39340004005800a 0x6007800080ff 0x2082007c68b0385 0x21fc44288770eae) (w 0x21dc4b38820810b 0x96c6108004810f 0xb1c1a18326800b 0x2244618bda8113)) (q (w 0xa0c11b80cb053a 0x3bc0768705050a 0x1ebc4b98033138e 0xfa044c0150c6a) (w 0x245c02c803107de 0xc7c18c808105e2 0x1cfc47d87190112 0x3943ea87a10fb2)))))))) (q (q (q (q (q (q (w 0x271c3d789730066 0x1663268635002a 0x16446788bf0021 0x18d43d789730066) (w 0xa0a02cc0150c9a 0x4c02c40818f8a 0x4a02cc471002a 0x1152044c01508e2)) (q (w 0x21fc01883ef1792 0x1be433e408b8e82 0x18404c88790b36 0x2384118838905ea) (w 0x5ec17489bb128a 0xd43ce808b01ca 0x3443d8839053a 0x21fc440801508e2))) (q (q (w 0x8202cc0590112 0x1c642b388f31336 0x8614e89171a16 0x26202cc0af00b1) (w 0x72c0224005800a 0x32c37186eb03ea 0x24144b683cd00aa 0x4446b4045853a)) (q (w 0xd0c51f40119196 0x10641138063179e 0xc41f78455083a 0x20414e88c3119e) (w 0x3bc07680e50066 0x440bc87210e7e 0xcc4e387d90d9e 0x2bc32687af12e6)))) (q (q (q (w 0x1d400a80590c6a 0x2bc00a847100b2 0x334c0058de28023 0x259c410868b10f2) (w 0x21fc442888110ee 0x2bc2388075015e 0x2e02c8011002a 0x275a008c46100d1)) (q (w 0x13403881eb0682 0x83c002403381fa 0xba44dd839b073e 0xd43ce89451386) (w 0x8c0224005853a 0xa741e689d70176 0xd042a880788047 0x19ea01ac4610042))) (q (q (w 0x10402884a50946 0x35a422a804187de 0x1d0401a88b700da 0xa74019804b167a) (w 0xa3c0214035802a 0xa7401a8043921a 0x156c01e4035802a 0xf607e804900e6)) (q (w 0xd605780350015 0x1063a08041007d 0x4a433e826b0071 0x243441881790a0e) (w 0x34456804110b6 0x384421988cf007a 0x540258b3d00fe 0x22e4057800b08e2))))) (q (q (q (q (w 0x283c37b4035806a 0x841a0807903d6 0x25b2010c29d08c2 0x2614e89990012) (w 0x1dec1a08abf0125 0x362c10880790c32 0x116c00481eb000e 0x1e74181808f08be)) (q (w 0x34cc45b88bd016e 0xa7401088451166 0x54005864d0626 0x1e2003c035015e) (w 0xc41ab87290aa6 0x230c08982d5102a 0x3ec40a40099172 0x230c08982d50012))) (q (q (w 0x22b2004c8b900be 0x2afc34b861b1c2e 0x230c3b487cd0012 0xa5c45c88d710a2) (w 0x7ea010c0150532 0x266c456803f004a 0x2afc5ed80090ebe 0xf140bd81790736)) (q (w 0x230c0108721121a 0xa6445c88d710a2 0x154c0184021802a 0x5ea012c72901f6) (w 0x2f6c3b4890d004e 0x9440a834900ce 0x1c4103878f00a6 0xa64010834100f2)))) (q (q (q (w 0x21444618015052e 0x2052010c8b911ae 0xd041a58079004a 0x1c641e383c9157e) (w 0x2dc3b48009027e 0x214446180150042 0x2c01a800711ae 0x2a5c19f4007815e)) (q (w 0xe2400b87b9053a 0x26037804f00ee 0x115c098805d1069 0x764458845100d6) (w 0x232c46980b70e82 0x1ec3d94021802a 0x14c00280e50046 0x170c55940058f4e))) (q (q (w 0x133c04784570ace 0x2dc3ce80050b3a 0x1600a829d0042 0x16c002855d1081) (w 0x11c4189800d0066 0x10c3ce80650f0a 0x2cf40048015053a 0x5400580af000e)) (q (w 0x1fc7088432800b 0x1d04631400980de 0xec04182ed09a6 0x235c45689671062) (w 0x233c00a8b3d0012 0x2bc0058007000a 0x1e00b8e10800b 0x1600180a50009)))))) (q (q (q (q (w 0x2600a801300e9 0x1f8c57383310ff5 0x394094807c8017 0x36002817b02f2) (w 0x123a009c0050645 0x200bc015005e 0x5c14a829d0656 0x21da00bc015000a)) (q (w 0x221443c8cd30d3a 0x414e86ef10fe 0x21da010c015000a 0xa5472b88790036) (w 0x5434080050656 0x5c01085cb0baa 0x5e00982d3015e 0x6e00b800502c9))) (q (q (w 0x9f411182bd138d 0x264c34580848043 0x5c05080af0042 0x7400040218036) (w 0x1400a86ef1cae 0x22143458086803b 0x6c010801d10fe 0x5e0018017015e)) (q (w 0xa0c1a081eb00ad 0x1400a829d122e 0x1b3447086f30e32 0x140528001001a) (w 0x5e00b800d8006 0x34cc45e80371171 0x6415b8d0c8037 0x2b400485cb0c52)))) (q (q (q (w 0x2600b80050ad6 0x15c41f6801f0abd 0x11c2f284470c42 0x11e4186864f0362) (w 0x1e0028017000e 0x414e8e570021 0x1c0628015000a 0x211400d4011815e)) (q (w 0x5400380c50022 0xaa003c0a5015e 0x4600a8881000a 0x2214272859d02a9) (w 0x21fc43b88810022 0x1882008c015015e 0x150c3f34019800a 0x15ac00c88850012))) (q (q (w 0x2bc43f88770022 0xc006800710f2 0x26057802e800f 0x1c00b80050659) (w 0xd0467580008023 0x1400a800b0052 0x395c00788768003 0x69c00083d31412)) (w 0xb45598afd08ae 0x240578005002a 0x4400380170026 0xd0006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h15 h31 h32 h39 h55 h64 h79 h95 h96 h97 h107 h108 h109 h115 h124 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2563735 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3921,(R u1 Z8 1),(R u1 Z8 1)⟩,Z960,(R u34 Z1811 34),Z2937⟩,⟨⟨Z288,Z4046,Z288,Z288⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),(R Z2061 u103 103),(R u63 Z3237 63)⟩,⟨(R Z559 u79 79),(R u82 Z1319 82),Z2369,Z3572⟩,⟨(R u15 Z778 15),(R (R Z1496 u95 95) u125 125),Z2710,Z3806⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1007 82),Z1888,(R u124 Z2992 124)⟩,⟨⟨Z388,Z4097,Z388,Z388⟩,(R u32 Z1196 32),(R u34 Z2134 34),Z3341⟩,⟨(R Z614 u108 108),Z1357,(R (R Z2459 u47 47) u64 64),Z3619⟩,⟨(R u32 Z796 32),(R u32 Z1516 32),Z2762,Z3837⟩⟩,⟨⟨⟨Z149,(R Z3997 u109 109),Z149,Z149⟩,Z1053,(R u98 Z1942 98),(R u124 (R (R Z3121 u108 108) u123 123) 124)⟩,⟨⟨(R u1 Z426 1),Z4144,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1234 u96 96),(R (R u107 Z2222 107) u123 123),Z3446⟩,⟨Z650,Z1394,(R u98 (R u82 Z2577 82) 98),Z3688⟩,⟨(R u82 (R u65 Z864 65) 82),(R u32 Z1620 32),Z2801,Z3872⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4020,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),(R u39 Z2019 39),Z3187⟩,⟨(R Z509 u66 66),Z1277,Z2330,Z3500⟩,⟨Z711,Z1453,(R (R u115 Z2644 115) u123 123),Z3759⟩,⟨(R u82 Z909 82),(R u98 Z1735 98),Z2904,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,Z964,(R u98 Z1826 98),Z2948⟩,⟨⟨Z329,(R Z4055 u109 109),Z329,Z329⟩,Z1167,Z2083,Z3317⟩,⟨Z575,(R u82 Z1328 82),Z2375,Z3589⟩,⟨(R u15 Z782 15),Z1500,(R Z2724 u55 55),Z3813⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3952,(R Z113 u7 7),(R Z113 u7 7)⟩,(R u82 Z1011 82),Z1905,Z2998⟩,⟨⟨Z398,(R Z4126 u109 109),Z398,Z398⟩,Z1205,(R u98 Z2160 98),Z3355⟩,⟨Z618,(R Z1364 u31 31),(R (R Z2484 u108 108) u128 128),Z3635⟩,⟨Z818,Z1534,Z2778,Z3847⟩⟩,⟨⟨⟨Z184,Z4001,Z184,Z184⟩,Z1064,(R u98 Z1949 98),(R u63 Z3126 63)⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1247,Z2281,Z3462⟩,⟨(R (R Z668 u79 79) u109 109),(R u32 Z1406 32),(R u115 Z2621 115),Z3706⟩,⟨(R u18 Z887 18),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u127 Z2834 127),Z3877⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4027,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),Z2028,(R Z3200 u64 64)⟩,⟨(R u15 Z517 15),Z1286,Z2335,Z3519⟩,⟨Z719,Z1466,(R (R Z2671 u51 51) u60 60),Z3764⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1740 98),(R Z2910 u128 128),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4060,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R Z1180 u95 95),(R u107 Z2106 107),Z3323⟩,⟨Z593,(R u82 Z1334 82),(R Z2379 u109 109),Z3596⟩,⟨(R u15 Z786 15),(R u32 Z1504 32),(R Z2747 u125 125),Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,(R u34 Z1917 34),Z3010⟩,⟨⟨Z402,(R Z4132 u109 109),Z402,Z402⟩,Z1215,(R u107 Z2207 107),Z3397⟩,⟨(R u15 Z622 15),Z1370,(R Z2511 u51 51),Z3642⟩,⟨(R (R Z827 u79 79) u96 96),Z1546,Z2787,Z3852⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4009,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1072,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R u63 Z3136 63)⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,Z2294,Z3467⟩,⟨Z694,(R u124 Z1424 124),(R u115 Z2627 115),Z3733⟩,⟨(R u18 Z894 18),(R u34 (R u1 Z1669 1) 34),(R u127 Z2847 127),Z3881⟩⟩,⟨⟨⟨Z247,Z4033,Z247,Z247⟩,(R u82 Z1115 82),Z2053,Z3221⟩,⟨(R Z536 u43 43),(R u18 Z1296 18),Z2341,Z3538⟩,⟨Z723,(R Z1471 u31 31),(R u124 (R u115 Z2681 115) 124),Z3773⟩,⟨(R Z939 u51 51),(R (R Z1770 u43 43) u51 51),Z2915,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3939,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z985 18),(R u39 Z1866 39),Z2971⟩,⟨⟨(R Z377 u7 7),(R Z4083 u109 109),(R Z377 u7 7),(R Z377 u7 7)⟩,(R u32 Z1187 32),(R u34 Z2125 34),Z3333⟩,⟨Z599,Z1349,Z2446,Z3614⟩,⟨(R u32 Z791 32),(R u32 Z1512 32),(R Z2752 u125 125),Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1044,(R u98 Z1932 98),(R u124 Z3112 124)⟩,⟨⟨Z406,Z4137,Z406,Z406⟩,(R Z1229 u96 96),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3427⟩,⟨(R u15 Z632 15),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3680⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1550 u96 96),Z2794,Z3857⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4015,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1081 18),(R u39 Z2013 39),(R u63 Z3140 63)⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,Z1268,(R Z2299 u47 47),Z3493⟩,⟨Z701,(R u124 Z1436 124),(R u115 Z2636 115),Z3741⟩,⟨(R u82 Z902 82),(R u34 Z1721 34),(R (R Z2881 u55 55) u64 64),Z3885⟩⟩,⟨⟨⟨Z281,Z4041,Z281,Z281⟩,Z1126,Z2057,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u107 Z547 107),(R u18 Z1303 18),Z2345,Z3550⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47),Z1481,Z2692,Z3799⟩,⟨(R u115 Z950 115),(R u34 Z1801 34),Z2928,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3922,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 Z961 115),(R u34 Z1813 34),Z2938⟩,⟨⟨Z289,Z4047,Z289,Z289⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),(R Z2062 u103 103),(R (R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63) u64 64)⟩,⟨Z565,(R u82 Z1322 82),Z2370,Z3575⟩,⟨(R u15 Z779 15),(R (R Z1497 u95 95) u125 125),Z2720,Z3808⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),(R (R (R Z1899 u97 97) u103 103) u109 109),(R u124 Z2994 124)⟩,⟨⟨Z389,Z4101,Z389,Z389⟩,(R u32 Z1197 32),(R u98 Z2148 98),Z3343⟩,⟨(R Z615 u108 108),Z1361,(R (R Z2460 u47 47) u64 64),Z3620⟩,⟨(R u32 Z797 32),Z1525,Z2767,Z3840⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3998 u109 109),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1057,(R u98 Z1943 98),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4145,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2236,Z3452⟩,⟨Z652,(R u32 Z1395 32),(R u98 (R u82 Z2583 82) 98),Z3697⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2802,Z3873⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4024 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),(R u39 Z2020 39),Z3197⟩,⟨(R Z510 u66 66),Z1280,Z2331,Z3505⟩,⟨Z713,Z1455,(R (R u115 Z2645 115) u123 123),Z3761⟩,⟨(R u82 Z910 82),(R u98 Z1736 98),(R Z2906 u128 128),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3930 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u98 Z1828 98),Z2958⟩,⟨⟨Z332,Z4056,Z332,Z332⟩,(R Z1176 u95 95),(R Z2088 u43 43),Z3318⟩,⟨Z585,(R u82 Z1329 82),(R Z2376 u109 109),Z3591⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 Z1501 32),(R Z2726 u55 55),Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1012 82),(R u34 Z1906 34),(R u124 Z3003 124)⟩,⟨⟨Z399,(R Z4128 u109 109),Z399,Z399⟩,Z1211,(R u98 Z2161 98),Z3380⟩,⟨(R u15 Z619 15),(R Z1366 u31 31),(R (R Z2486 u108 108) u128 128),Z3637⟩,⟨Z821,Z1535,Z2779,Z3848⟩⟩,⟨⟨⟨Z185,Z4003,Z185,Z185⟩,Z1065,(R u98 Z1950 98),(R u63 Z3127 63)⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1248,Z2284,Z3463⟩,⟨(R (R Z670 u79 79) u109 109),(R u32 Z1411 32),(R u115 Z2623 115),Z3725⟩,⟨(R u18 Z890 18),(R u34 (R u1 Z1663 1) 34),(R u127 (R u115 Z2837 115) 127),Z3878⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4029,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),Z2031,(R Z3201 u64 64)⟩,⟨(R u15 Z518 15),Z1288,Z2336,Z3524⟩,⟨Z720,Z1467,(R u124 (R u115 Z2678 115) 124),Z3765⟩,⟨Z917,(R u98 Z1742 98),(R Z2911 u128 128),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3935,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),(R Z1850 u108 108),(R Z2962 u123 123)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4061,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R Z1181 u95 95),(R (R Z2115 u97 97) u109 109),Z3325⟩,⟨Z594,Z1341,(R Z2380 u109 109),Z3602⟩,⟨(R u32 (R u15 Z787 15) 32),Z1507,(R Z2748 u125 125),Z3827⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1037,(R u34 Z1918 34),Z3016⟩,⟨⟨Z403,Z4133,Z403,Z403⟩,Z1218,(R u107 Z2209 107),Z3399⟩,⟨Z628,Z1375,(R Z2512 u51 51),Z3644⟩,⟨(R (R Z828 u79 79) u96 96),(R Z1547 u96 96),Z2788,Z3854⟩⟩,⟨⟨⟨Z194,Z4010,Z194,Z194⟩,Z1074,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R u63 Z3137 63)⟩,⟨⟨(R u65 Z452 65),Z4161,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1264,Z2296,Z3488⟩,⟨Z695,Z1428,(R u115 Z2630 115),Z3735⟩,⟨(R u18 Z896 18),(R u34 Z1714 34),(R u127 (R u115 Z2850 115) 127),Z3882⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4034,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1119 82),Z2054,Z3222⟩,⟨Z541,(R u18 Z1297 18),Z2342,Z3540⟩,⟨(R (R u15 (R Z745 u7 7) 15) u31 31),(R Z1473 u31 31),(R u124 (R u115 Z2682 115) 124),Z3774⟩,⟨(R Z940 u51 51),(R u115 (R u107 Z1780 107) 115),Z2920,Z3911⟩⟩⟩,⟨⟨⟨⟨Z88,Z3941,Z88,Z88⟩,(R u82 Z997 82),(R u39 Z1867 39),Z2972⟩,⟨⟨(R Z378 u7 7),Z4085,(R Z378 u7 7),(R Z378 u7 7)⟩,(R u32 Z1190 32),(R u34 Z2128 34),Z3335⟩,⟨Z603,Z1350,Z2453,Z3615⟩,⟨(R u32 Z793 32),(R u32 Z1513 32),Z2753,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,(R u98 Z1936 98),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4138,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1230 u96 96),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3434⟩,⟨(R u15 Z633 15),(R Z1391 u123 123),(R u34 (R u18 Z2557 18) 34),Z3682⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1552 u96 96),Z2795,Z3861⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4016,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1083 18),(R u39 Z2014 39),Z3149⟩,⟨Z489,Z1271,(R Z2300 u47 47),Z3495⟩,⟨Z702,(R u124 Z1440 124),(R u115 Z2639 115),Z3749⟩,⟨(R u82 Z903 82),(R u34 Z1724 34),(R (R Z2883 u55 55) u64 64),Z3886⟩⟩,⟨⟨⟨Z282,Z4042,Z282,Z282⟩,Z1129,(R Z2058 u103 103),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u107 Z548 107),(R u18 Z1305 18),Z2354,Z3551⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47),Z1490,(R u124 Z2693 124),Z3800⟩,⟨Z951,(R u34 Z1802 34),Z2933,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3923,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u115 Z962 115),(R u34 Z1814 34),Z2946⟩,⟨⟨Z293,Z4049,Z293,Z293⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2064,(R u127 Z3260 127)⟩,⟨Z573,(R u82 Z1323 82),Z2371,Z3579⟩,⟨(R u32 (R u15 Z780 15) 32),(R Z1498 u125 125),(R Z2721 u55 55),Z3809⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),(R (R (R Z1900 u97 97) u103 103) u109 109),(R u124 Z2995 124)⟩,⟨⟨Z396,(R Z4124 u109 109),Z396,Z396⟩,(R u32 Z1200 32),(R u98 Z2151 98),Z3345⟩,⟨(R Z616 u108 108),(R Z1362 u31 31),Z2476,Z3632⟩,⟨Z814,Z1532,Z2768,Z3841⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3999,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1058,(R u98 Z1944 98),(R (R u124 (R Z3123 u108 108) 124) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1236,Z2241,Z3458⟩,⟨(R (R Z666 u79 79) u109 109),(R u32 Z1399 32),(R u98 (R u82 Z2586 82) 98),Z3703⟩,⟨(R u18 Z885 18),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2804,Z3874⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4025,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),(R u39 Z2021 39),(R Z3198 u64 64)⟩,⟨Z512,Z1282,Z2332,Z3506⟩,⟨Z716,Z1456,(R (R u115 Z2646 115) u123 123),Z3762⟩,⟨(R u82 Z912 82),(R u98 Z1737 98),(R Z2907 u128 128),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3931,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4057,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R Z1177 u95 95),(R u107 Z2093 107),Z3319⟩,⟨Z586,(R u82 Z1331 82),(R Z2377 u109 109),Z3594⟩,⟨(R u15 Z784 15),(R u32 Z1502 32),Z2733,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,(R u34 Z1910 34),(R u124 Z3004 124)⟩,⟨⟨Z400,(R Z4129 u109 109),Z400,Z400⟩,Z1212,(R u98 Z2163 98),Z3392⟩,⟨(R u15 Z620 15),(R Z1367 u31 31),(R (R Z2487 u108 108) u128 128),Z3639⟩,⟨(R (R Z824 u79 79) u96 96),Z1536,Z2781,Z3849⟩⟩,⟨⟨⟨Z186,Z4007,Z186,Z186⟩,Z1069,Z1955,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1256,Z2285,Z3464⟩,⟨Z671,(R Z1418 u60 60),(R u115 Z2624 115),Z3726⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1666 1) 34),(R u127 Z2841 127),Z3879⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4030,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),Z2051,(R Z3203 u64 64)⟩,⟨(R u15 Z524 15),(R u18 Z1290 18),Z2338,Z3525⟩,⟨Z721,(R Z1469 u31 31),(R u115 Z2679 115),Z3767⟩,⟨Z922,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912,(R Z3908 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3936,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),Z1852,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z353,Z4062,Z353,Z353⟩,Z1182,Z2117,Z3327⟩,⟨Z596,Z1344,(R u127 (R u107 Z2414 107) 127),Z3604⟩,⟨(R u32 Z789 32),Z1509,(R Z2750 u125 125),Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u34 Z1922 34),(R u63 Z3031 63)⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,Z1224,(R u107 Z2211 107),Z3420⟩,⟨(R u15 Z630 15),Z1381,(R u115 Z2525 115),Z3651⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1548 u96 96),Z2789,Z3855⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4011,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R u63 Z3138 63)⟩,⟨⟨Z455,Z4162,Z455,Z455⟩,Z1265,(R Z2297 u47 47),Z3489⟩,⟨Z698,(R u124 Z1429 124),(R u115 Z2632 115),Z3738⟩,⟨(R u18 Z898 18),(R u34 Z1715 34),Z2859,Z3883⟩⟩,⟨⟨⟨Z275,Z4036,Z275,Z275⟩,(R u82 Z1120 82),Z2055,Z3223⟩,⟨(R u107 Z542 107),(R u18 Z1299 18),Z2343,Z3542⟩,⟨(R (R u15 (R Z746 u7 7) 15) u47 47),Z1478,(R u124 Z2690 124),Z3793⟩,⟨(R Z941 u51 51),(R u115 (R u107 Z1792 107) 115),Z2922,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3942,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z998 82),(R u39 Z1868 39),(R Z2989 u60 60)⟩,⟨⟨Z384,Z4093,Z384,Z384⟩,(R u32 Z1191 32),(R u34 Z2131 34),Z3337⟩,⟨Z608,Z1351,(R (R Z2456 u47 47) u64 64),Z3617⟩,⟨(R u32 Z794 32),(R u32 Z1514 32),Z2755,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3985,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u98 Z1937 98),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1232 u96 96),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3439⟩,⟨(R u15 Z634 15),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3684⟩,⟨(R u82 (R u65 Z859 65) 82),(R u32 Z1617 32),Z2799,Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4017,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1087 18),(R u39 Z2016 39),Z3177⟩,⟨Z497,Z1273,(R Z2302 u47 47),Z3496⟩,⟨Z707,(R Z1441 u96 96),(R (R u115 Z2641 115) u123 123),Z3756⟩,⟨(R u82 Z906 82),(R u34 Z1726 34),(R (R Z2884 u55 55) u64 64),Z3895⟩⟩,⟨⟨⟨Z283,Z4043,Z283,Z283⟩,Z1130,(R Z2059 u103 103),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u107 Z554 107),(R u18 Z1306 18),Z2367,Z3553⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R Z1494 u95 95),Z2700,Z3801⟩,⟨(R u115 Z952 115),(R u34 Z1803 34),Z2934,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3924,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u115 Z963 115),(R u34 Z1815 34),Z2947⟩,⟨⟨(R Z296 u66 66),Z4051,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1161,Z2070,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z574,(R u82 Z1325 82),Z2374,Z3582⟩,⟨(R u15 Z781 15),(R (R Z1499 u95 95) u125 125),(R Z2722 u55 55),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3951 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1010 82),(R (R (R Z1904 u97 97) u103 103) u109 109),Z2997⟩,⟨⟨Z397,(R Z4125 u109 109),Z397,Z397⟩,(R u32 Z1202 32),(R u98 Z2152 98),Z3351⟩,⟨(R Z617 u108 108),(R Z1363 u31 31),(R (R Z2482 u108 108) u128 128),Z3633⟩,⟨Z816,Z1533,Z2776,Z3843⟩⟩,⟨⟨⟨Z172,Z4000,Z172,Z172⟩,Z1063,(R u98 Z1948 98),(R u63 Z3125 63)⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1239,(R (R Z2247 u43 43) u60 60),Z3460⟩,⟨(R (R Z667 u79 79) u109 109),(R u32 Z1400 32),(R u98 (R u82 Z2587 82) 98),Z3704⟩,⟨(R u18 Z886 18),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2805,Z3875⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4026,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),Z2025,(R Z3199 u64 64)⟩,⟨(R u15 Z513 15),Z1285,Z2333,Z3517⟩,⟨Z718,Z1457,Z2647,Z3763⟩,⟨(R u82 Z914 82),(R u98 Z1739 98),(R Z2909 u128 128),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4058,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R Z1179 u95 95),(R u107 Z2094 107),Z3321⟩,⟨Z591,(R u82 Z1332 82),(R Z2378 u109 109),Z3595⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 Z1503 32),Z2739,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1025,(R u34 Z1911 34),(R u124 Z3007 124)⟩,⟨⟨Z401,(R Z4130 u109 109),Z401,Z401⟩,Z1214,(R Z2166 u108 108),Z3395⟩,⟨(R u15 Z621 15),Z1369,Z2488,Z3641⟩,⟨(R (R Z826 u79 79) u96 96),Z1545,Z2783,Z3850⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4008,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1070,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 Z3135 63)⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1259,Z2286,Z3465⟩,⟨Z681,Z1423,(R u115 Z2626 115),Z3729⟩,⟨(R u18 Z893 18),(R u34 (R u1 Z1668 1) 34),(R u127 (R u115 Z2843 115) 127),Z3880⟩⟩,⟨⟨⟨Z244,Z4031,Z244,Z244⟩,(R u82 Z1114 82),Z2052,Z3220⟩,⟨(R u15 Z529 15),(R u18 Z1293 18),Z2339,Z3536⟩,⟨Z722,(R Z1470 u31 31),(R u115 Z2680 115),Z3771⟩,⟨Z934,Z1746,Z2914,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z984 18),(R u39 Z1854 39),Z2965⟩,⟨⟨(R Z375 u7 7),Z4064,(R Z375 u7 7),(R Z375 u7 7)⟩,(R u32 Z1184 32),(R u34 Z2119 34),Z3328⟩,⟨Z597,Z1345,Z2435,Z3613⟩,⟨Z790,Z1510,(R Z2751 u125 125),Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3982,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u34 Z1924 34),(R (R (R Z3042 u43 43) u51 51) u60 60)⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,Z1227,(R u107 Z2214 107),Z3424⟩,⟨(R u15 Z631 15),(R (R Z1389 u95 95) u123 123),(R Z2539 u97 97),Z3670⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1549 u96 96),Z2793,Z3856⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4012,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),Z2011,(R u63 Z3139 63)⟩,⟨⟨(R Z484 u2 2),Z4164,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1267,(R Z2298 u47 47),Z3491⟩,⟨Z700,(R u124 Z1430 124),(R u115 Z2633 115),Z3739⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1716 34),(R (R Z2880 u55 55) u64 64),Z3884⟩⟩,⟨⟨⟨Z276,(R Z4040 u109 109),Z276,Z276⟩,(R u82 Z1121 82),Z2056,(R (R Z3224 u125 125) u128 128)⟩,⟨Z546,(R u18 Z1302 18),Z2344,Z3543⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1479,(R u124 Z2691 124),Z3794⟩,⟨Z948,(R u34 Z1800 34),Z2926,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1000 82),Z1877,(R Z2991 u60 60)⟩,⟨⟨Z385,Z4095,Z385,Z385⟩,Z1192,(R u34 Z2132 34),Z3339⟩,⟨(R Z613 u108 108),Z1355,(R (R Z2458 u47 47) u64 64),Z3618⟩,⟨Z795,(R u32 Z1515 32),Z2761,Z3835⟩⟩,⟨⟨⟨Z146,Z3986,Z146,Z146⟩,Z1052,(R u98 Z1938 98),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4143,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1233 u96 96),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3445⟩,⟨Z643,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3686⟩,⟨(R u82 (R u65 Z862 65) 82),(R u32 Z1618 32),Z2800,Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4018,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1088 18),(R u39 Z2017 39),Z3186⟩,⟨Z498,Z1274,Z2329,Z3498⟩,⟨Z709,Z1447,(R (R u115 Z2642 115) u123 123),Z3758⟩,⟨(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),Z2897,Z3896⟩⟩,⟨⟨⟨Z287,Z4045,Z287,Z287⟩,(R (R Z1151 u31 31) u55 55),(R Z2060 u103 103),(R Z3229 u128 128)⟩,⟨(R u107 Z558 107),(R u82 Z1316 82),Z2368,Z3559⟩,⟨Z777,(R (R Z1495 u95 95) u125 125),Z2708,Z3803⟩,⟨(R u115 Z953 115),(R u34 Z1810 34),Z2935,Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
