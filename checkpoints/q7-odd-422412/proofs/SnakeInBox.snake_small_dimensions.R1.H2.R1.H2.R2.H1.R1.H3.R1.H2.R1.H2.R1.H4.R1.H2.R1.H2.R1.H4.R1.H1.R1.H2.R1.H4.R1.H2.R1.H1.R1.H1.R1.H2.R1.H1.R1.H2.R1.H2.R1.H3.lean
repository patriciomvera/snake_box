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
private def s2522541 : Store4 := (node (node (node (node (node (lf 155655) (lf 8633913990596238000266) (lf 14161600663) (lf 3490127)) (node (lf 3154255887) (lf 6863008549520194945170) (lf 15571108006) (lf 3359103)) (node (lf 48932092846103) (lf 1548349) (lf 13651122102529593851954) (lf 16107462768)) (node (lf 88521156264080) (lf 7181262859) (lf 3522833) (lf 138554572243056))) (node (node (lf 2617434119) (lf 15906349229) (lf 53332555817037) (lf 3473761)) (node (lf 114910844690577) (lf 16443154581) (lf 1630362445917470794) (lf 9664503824)) (node (lf 6107144219) (lf 139100906021021) (lf 16443662517) (lf 12214362166)) (node (lf 1417385) (lf 8707854109071898132620) (lf 3260709) (lf 1417385))) (node (node (lf 110512261177481) (lf 96218677297294) (lf 139103053652125) (lf 3539307)) (node (lf 10403094675) (lf 100617327796375) (lf 132507057873069) (lf 128653061865496)) (node (lf 85837127663781805736280076) (lf 680003) (lf 1990891) (lf 133053390143546)) (node (lf 11745419399) (lf 62128917192721) (lf 3162419) (lf 11745419399))) (node (node (lf 13624270987) (lf 797232803100295312) (lf 1859683) (lf 3309941)) (node (lf 954862087250813074) (lf 12416639129) (lf 132506990739632) (lf 138548935098396)) (node (lf 2214830097) (lf 5973286983) (lf 3195139) (lf 15033213024)) (node (lf 15637881001) (lf 14295916691) (lf 3506497) (lf 15637881001)))) (node (node (node (lf 1138823) (lf 7315234859) (lf 1622166) (lf 3293523)) (node (lf 385039) (lf 3825639475) (lf 1908841) (lf 3473791)) (node (lf 84122774184073) (lf 8389107771) (lf 134706483716307) (lf 100067235512366)) (node (lf 417827) (lf 5436448843) (lf 3522841) (lf 417827))) (node (node (lf 13355786375) (lf 26941189349391) (lf 51133398229021) (lf 3162467)) (node (lf 7674638256168252850316) (lf 65424767508531) (lf 15906726115) (lf 138548129792016)) (node (lf 3959644171) (lf 1135011022429913260) (lf 9298262528114529304756) (lf 15369420854)) (node (lf 1876141) (lf 183623811121166) (lf 3211559) (lf 1876141))) (node (node (lf 1812062219) (lf 3288719377) (lf 53332555800657) (lf 3285391)) (node (lf 12013723795) (lf 101167352037526) (lf 139104127393965) (lf 10469269532)) (node (lf 8117414157133615939732) (lf 696387) (lf 2072701) (lf 827459)) (node (lf 3288670247) (lf 132506252353737) (lf 3359035) (lf 3288670247))) (node (node (lf 95118293049483) (lf 1466419) (lf 1089999767986790562) (lf 3252619)) (node (lf 1677910023) (lf 1531963) (lf 1990771) (lf 12215148598)) (node (lf 270361) (lf 7047159881) (lf 3326211) (lf 133055940280416)) (node (lf 58827831894059) (lf 5973385299) (lf 3195205) (lf 58827831894059)))) (node (node (node (lf 1335435) (lf 7315234829) (lf 51133398212635) (lf 3391835)) (node (lf 95667109314694) (lf 4094074901) (lf 16175145129) (lf 85771570872336)) (node (lf 828750302635278484) (lf 4094074909) (lf 1099011914909499570) (lf 123156980039726)) (node (lf 1466531) (lf 7315496973) (lf 3408159) (lf 1466531))) (node (node (lf 11208417415) (lf 1360112928808026126) (lf 68725987057693) (lf 3342691)) (node (lf 1812111379) (lf 65424633258007) (lf 68727060930667) (lf 95667712540696)) (node (lf 102814874558611) (lf 4094042145) (lf 1999080) (lf 138550679928886)) (node (lf 30239724199943) (lf 7583965261) (lf 3195179) (lf 30239724199943))) (node (node (lf 5033385995) (lf 7583703057) (lf 1585320401323032608) (lf 3457393)) (node (lf 7748434236364146507923) (lf 3825655849) (lf 9298226494919463764140) (lf 10469531676)) (node (lf 2214813711) (lf 1745097) (lf 1711436585662906428) (lf 16912449603)) (node (lf 7046832169) (lf 1080987069898653896) (lf 3522875) (lf 7046832169))) (node (node (lf 112710479126669) (lf 63225878437907) (lf 958565) (lf 3449251)) (node (lf 10256632912558071889926) (lf 1414163272303001626) (lf 64329148555347) (lf 1335363)) (node (lf 2214830105) (lf 15638012103) (lf 3514795) (lf 16108003440)) (node (lf 102816082665643) (lf 7852499029) (lf 3342661) (lf 102816082665643)))) (node (node (node (lf 1543577607) (lf 12685025453) (lf 1558296054712582170) (lf 3342685)) (node (lf 114909770817679) (lf 16443154611) (lf 16175145129) (lf 102264245534736)) (node (lf 1269787) (lf 8389107741) (lf 13724904574675183108148) (lf 131953073193006)) (node (lf 368681) (lf 15906513101) (lf 3522847) (lf 368681))) (node (node (lf 9740205152083120300038) (lf 96768768688294) (lf 139103322218701) (lf 3342697)) (node (lf 5570256915) (lf 11437512780695877238806) (lf 110016382146554406048989228) (lf 10201284632)) (node (lf 102265051635850) (lf 175925887369248) (lf 1900728) (lf 12483076154)) (node (lf 11745435815) (lf 6510223377) (lf 3408175) (lf 11745435815))) (node (node (lf 11476770955) (lf 132503030849705) (lf 15101296800) (lf 3391859)) (node (lf 99516339626131) (lf 11511025036863824265240) (lf 1657386792259289136) (lf 15369207836)) (node (lf 157232310435854) (lf 1630279) (lf 1139544861982818492) (lf 15704342618)) (node (lf 12416524455) (lf 63228026200147) (lf 3375425) (lf 12416524455))) (node (node (lf 1140973579) (lf 102816619585683) (lf 2007269) (lf 3391869)) (node (lf 12282159251) (lf 12685107379) (lf 63228563054643) (lf 15033720928)) (node (lf 88521223381137) (lf 1044949476249747592) (lf 3326217) (lf 131957099724906)) (node (lf 102816082649227) (lf 16443482325) (lf 3195211) (lf 102816082649227))))) (node (node (node (node (lf 286727) (lf 1417261) (lf 1720518) (lf 3539279)) (node (lf 122891) (lf 8929043885775664726162) (lf 127558517047462) (lf 3383707)) (node (lf 48932092846089) (lf 4094124085) (lf 16443662563) (lf 16241279011)) (node (lf 123156108083344) (lf 99740291233316286277107722) (lf 3424531) (lf 138554706460786))) (node (node (lf 4764917767) (lf 15906218125) (lf 68725987057755) (lf 3490145)) (node (lf 6493974569610265067656) (lf 9002857885867424759956) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 50031738724379) (lf 139100905971869) (lf 16980549845) (lf 12214550582)) (node (lf 1482921) (lf 5436432399) (lf 3309861) (lf 1482921))) (node (node (lf 900812294115631238) (lf 1450033) (lf 1135030266232471756) (lf 3244397)) (node (lf 12013707411) (lf 101167352135846) (lf 139104396091597) (lf 131951596797976)) (node (lf 121508719730837) (lf 811075) (lf 1990843) (lf 138550948364346)) (node (lf 12282290311) (lf 132506252353741) (lf 3424567) (lf 12282290311))) (node (node (lf 13624369291) (lf 1080961229026328720) (lf 13060772240729089523746) (lf 3342709)) (node (lf 954862087519248530) (lf 12416622745) (lf 132506990543024) (lf 11677319203)) (node (lf 270365) (lf 7047028807) (lf 3227907) (lf 15369764960)) (node (lf 1400875) (lf 16309182611) (lf 3522881) (lf 1400875)))) (node (node (node (lf 1204359) (lf 4094042157) (lf 53332287332377) (lf 3342675)) (node (lf 96216999387275) (lf 4094074931) (lf 1621353596925313064) (lf 3506559)) (node (lf 101715094462613) (lf 68723570860085) (lf 134706483585203) (lf 102266258800686)) (node (lf 811043) (lf 6241755211) (lf 3244315) (lf 811043))) (node (node (lf 10134610055) (lf 1360113478899417126) (lf 68725718605853) (lf 3195235)) (node (lf 7674638256168252850312) (lf 31339772698647) (lf 130307900334251) (lf 85772107743256)) (node (lf 6107127819) (lf 1135011022027194524) (lf 7986896951) (lf 128655075131446)) (node (lf 1026919682631073954) (lf 183623408467982) (lf 3309863) (lf 1026919682631073954))) (node (node (lf 2885804043) (lf 7583703087) (lf 53332287299617) (lf 3375473)) (node (lf 14161207443) (lf 100617260679318) (lf 9298240007368016167116) (lf 95667980976156)) (node (lf 8117414157133615939724) (lf 696393) (lf 68726792364093) (lf 15704342595)) (node (lf 3825541159) (lf 123709085524113) (lf 3391803) (lf 3825541159))) (node (node (lf 112710479093899) (lf 32439284441139) (lf 827491) (lf 3277175)) (node (lf 3691192343) (lf 33539064487979) (lf 65428794531939) (lf 12482723875)) (node (lf 6509830169) (lf 5973286921) (lf 3350935) (lf 138553498501216)) (node (lf 58827831861259) (lf 7852433491) (lf 3227973) (lf 58827831861259)))) (node (node (node (lf 1335443) (lf 11879686315) (lf 50033349713947) (lf 3473755)) (node (lf 1187857) (lf 7852236853) (lf 1908937) (lf 9663963152)) (node (lf 828746454143238280) (lf 8389107765) (lf 2007157) (lf 11677769774)) (node (lf 1859747) (lf 14027432139) (lf 3440927) (lf 1859747))) (node (node (lf 13355901063) (lf 97318524510375) (lf 105181121517887267174711324) (lf 3178857)) (node (lf 1812127763) (lf 65424633159703) (lf 68726792478797) (lf 100065759117336)) (node (lf 102814874558603) (lf 3825606689) (lf 16376463544) (lf 12482797626)) (node (lf 10846892702916925472774) (lf 6510223433) (lf 3244331) (lf 10846892702916925472774))) (node (node (lf 5033517067) (lf 97318524526737) (lf 1585320401054597152) (lf 3482023)) (node (lf 29138736029715) (lf 3825655833) (lf 1657386792527921232) (lf 10469720092)) (node (lf 1812127759) (lf 1876169) (lf 1711436585126035516) (lf 15033172058)) (node (lf 3825541129) (lf 1008921229187940496) (lf 3277117) (lf 3825541129))) (node (node (lf 112711552868493) (lf 92487031301390908245950482) (lf 1876195) (lf 3187075)) (node (lf 10268893331) (lf 1414163272302936090) (lf 64329148424243) (lf 737315)) (node (lf 2214797329) (lf 13490512009) (lf 3547567) (lf 16241279077)) (node (lf 96218878664843) (lf 14832804051) (lf 3162439) (lf 96218878664843)))) (node (node (node (lf 1543626759) (lf 11879686285) (lf 1558295504352788506) (lf 3318163)) (node (lf 114909770817677) (lf 12685090997) (lf 132506789159081) (lf 9664225296)) (node (lf 1946378259) (lf 95509714816837451367415836) (lf 13724936101521842143284) (lf 133052584837166)) (node (lf 10773348927599370633250) (lf 14027432077) (lf 3178789) (lf 10773348927599370633250))) (node (node (lf 84122371432583) (lf 792729753094504590) (lf 123709890863261) (lf 3359083)) (node (lf 5570453523) (lf 101717107957927) (lf 110016824868412175078228012) (lf 123155503644696)) (node (lf 102264984453258) (lf 175925618933792) (lf 2072819) (lf 15369453626)) (node (lf 12282306727) (lf 7583965201) (lf 3457327) (lf 12282306727))) (node (node (lf 13624254603) (lf 132503030849681) (lf 123709823778976) (lf 3424627)) (node (lf 99516339658901) (lf 12416639157) (lf 132507057856721) (lf 128653330300956)) (node (lf 157231907782670) (lf 1468213065706651654) (lf 3129462) (lf 16107044954)) (node (lf 12416589993) (lf 63228026183699) (lf 3408193) (lf 12416589993))) (node (node (lf 1140973575) (lf 133603213631667) (lf 15638225095) (lf 3416479)) (node (lf 12282159239) (lf 12685107371) (lf 13651122103080490647634) (lf 15704342563)) (node (lf 123705863938201) (lf 6107537483) (lf 3375377) (lf 133056611369066)) (node (lf 129205167055019) (lf 14832803989) (lf 3359055) (lf 129205167055019))))) (node (node (node (node (lf 548871) (lf 3288703019) (lf 1720470) (lf 3162451)) (node (lf 3154239495) (lf 8929061900174174208146) (lf 15570878630) (lf 3408255)) (node (lf 84626873552489231146975240) (lf 4094124077) (lf 16443662547) (lf 16241680498)) (node (lf 319523) (lf 15705145547) (lf 3211543) (lf 319523))) (node (node (lf 79187223900077411688054791) (lf 8707709976289488486540) (lf 53332555816989) (lf 3514795)) (node (lf 7674566190327676371080) (lf 1499191) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 3959644179) (lf 139100905906333) (lf 16980549813) (lf 123157516910646)) (node (lf 1876137) (lf 183623811153990) (lf 3326245) (lf 1876137))) (node (node (lf 900812294652502150) (lf 3288719405) (lf 1135028616360984732) (lf 3260781)) (node (lf 14161191059) (lf 101167352135830) (lf 139104396091565) (lf 133051108442136)) (node (lf 6936696433977169445004) (lf 598083) (lf 1925307) (lf 737347)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 3522871) (lf 6715398561535624495238))) (node (node (lf 7453250302387237781643) (lf 1080961229026295952) (lf 13060808269526108487714) (lf 3162487)) (node (lf 1237015) (lf 12416524441) (lf 132506722107568) (lf 11678277678)) (node (lf 6509830173) (lf 5973352521) (lf 3260675) (lf 128657893703776)) (node (lf 58827831877675) (lf 133055135768722) (lf 3547567) (lf 58827831877675)))) (node (node (node (lf 1335431) (lf 7315267629) (lf 53332287234073) (lf 3211609)) (node (lf 96216999387271) (lf 4094107701) (lf 1974505) (lf 3539327)) (node (lf 101715631349911) (lf 68723570860077) (lf 16309313747) (lf 11677491246)) (node (lf 1368227) (lf 7315497035) (lf 3391773) (lf 1368227))) (node (node (lf 11208351879) (lf 1360113478899417102) (lf 68725987057749) (lf 3260771)) (node (lf 7674638256168252833928) (lf 65424767508519) (lf 1062978719843958954) (lf 10200834072)) (node (lf 6107389979) (lf 4094107697) (lf 205616661282870) (lf 131953610063926)) (node (lf 1368103) (lf 1712209) (lf 3326247) (lf 1368103))) (node (node (lf 5033287691) (lf 7583703085) (lf 1585320401323098192) (lf 3408241)) (node (lf 14161240211) (lf 1515577) (lf 9298240007368016167084) (lf 100066027552796)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 1711436585663037532) (lf 16107044931)) (node (lf 7046766631) (lf 132505178546321) (lf 3473723) (lf 7046766631))) (node (node (lf 112711552835723) (lf 32439284424723) (lf 860261) (lf 3309943)) (node (lf 3691175955) (lf 33539064487963) (lf 65428794531923) (lf 12483584058)) (node (lf 270353) (lf 7047028745) (lf 3449251) (lf 15705350250)) (node (lf 90068884478223274941366282) (lf 6241853525) (lf 3260741) (lf 90068884478223274941366282)))) (node (node (node (lf 89070240874630) (lf 12684992683) (lf 1558296054712647754) (lf 3490139)) (node (lf 82209907429036952849072136) (lf 12416622771) (lf 1908905) (lf 95667175669776)) (node (lf 828750302635278472) (lf 4094009373) (lf 68727329415253) (lf 15369355310)) (node (lf 368675) (lf 14832738507) (lf 3473695) (lf 368675))) (node (node (lf 13356032135) (lf 96218744414351) (lf 139103322218709) (lf 3211625)) (node (lf 3422740499) (lf 11437512781245968695334) (lf 68726792478765) (lf 102264782405656)) (node (lf 85772310036618) (lf 175925887434800) (lf 1999032) (lf 12482986042)) (node (lf 10846928731713944436742) (lf 7583965257) (lf 3309867) (lf 10846928731713944436742))) (node (node (lf 9597722763) (lf 132503030849709) (lf 123709890896033) (lf 3506545)) (node (lf 86321931657363) (lf 3825639449) (lf 1657386792527921200) (lf 123155772080156)) (node (lf 157232310468630) (lf 1745101) (lf 16980549853) (lf 827482)) (node (lf 7046897705) (lf 1080978823225868432) (lf 3326269) (lf 7046897705))) (node (node (lf 112711552966797) (lf 102816619602099) (lf 1908965) (lf 3219847)) (node (lf 10268893319) (lf 1414162721943142426) (lf 65428660183123) (lf 1335386)) (node (lf 53328528744465) (lf 15638077641) (lf 3383707) (lf 16242221170)) (node (lf 129204361732267) (lf 16443416787) (lf 3211591) (lf 129204361732267)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 1810525) (lf 3375457)) (node (lf 114910844559501) (lf 16443187381) (lf 15638012073) (lf 9664413712)) (node (lf 1946378251) (lf 103916399665309) (lf 16980549875) (lf 138550143057966)) (node (lf 1417379) (lf 15906611405) (lf 3195173) (lf 1417379))) (node (node (lf 92919001391241) (lf 96768768688270) (lf 139103322218653) (lf 3391851)) (node (lf 82814444134824463330082835) (lf 101717107957911) (lf 110016824881924623227781164) (lf 10201374744)) (node (lf 1286173) (lf 581699) (lf 2072811) (lf 128655343566906)) (node (lf 100617059360903) (lf 62128917192781) (lf 3506479) (lf 100617059360903))) (node (node (lf 10403045515) (lf 132503030833297) (lf 15101198496) (lf 3506547)) (node (lf 117108525703317) (lf 101717107875993) (lf 132506789224625) (lf 131951865233436)) (node (lf 1318945) (lf 1646791) (lf 3162371) (lf 16241279066)) (node (lf 15637815465) (lf 12470512450370236071954) (lf 3440961) (lf 15637815465))) (node (node (lf 3154255887) (lf 133602945163411) (lf 15637995687) (lf 3506557)) (node (lf 819738705199775878) (lf 12550758555) (lf 13651122103080490647602) (lf 15704809578)) (node (lf 123705863938193) (lf 7181393995) (lf 3457297) (lf 138554169589866)) (node (lf 129204361715851) (lf 16443416725) (lf 3408207) (lf 129204361715851))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094009387) (lf 14094483606) (lf 3277139)) (node (lf 122887) (lf 1482805) (lf 15168225446) (lf 3441023)) (node (lf 84628054252200188107210772) (lf 4094124061) (lf 16443662515) (lf 16912449571)) (node (lf 352291) (lf 1679437) (lf 3424537) (lf 352291))) (node (node (lf 10134560903) (lf 1433647) (lf 51133398294557) (lf 3539297)) (node (lf 7674638247921714299016) (lf 31339772796951) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 6107127827) (lf 851282596235411612) (lf 16443416757) (lf 12214640694)) (node (lf 1482925) (lf 183623811153934) (lf 3162407) (lf 1482925))) (node (node (lf 1138699) (lf 3288719401) (lf 1843297) (lf 3309933)) (node (lf 10403111059) (lf 828762948696850582) (lf 132507057627309) (lf 138548666662936)) (node (lf 8117288054694580748428) (lf 630851) (lf 138554707361978) (lf 15033172035)) (node (lf 1384489) (lf 132505178579089) (lf 3211577) (lf 1384489))) (node (node (lf 86321394720907) (lf 1080961228892078224) (lf 16309379299) (lf 3211639)) (node (lf 1677910035) (lf 833265998702641304) (lf 1085497268139327664) (lf 12214255651)) (node (lf 2214797329) (lf 7047094345) (lf 3293443) (lf 131956428636256)) (node (lf 32438747488267) (lf 1744981) (lf 3178821) (lf 32438747488267)))) (node (node (node (lf 1204363) (lf 7315365933) (lf 1549287205720621080) (lf 3359067)) (node (lf 79174434898054) (lf 7852204085) (lf 16175145161) (lf 83572547584016)) (node (lf 720660063086346376) (lf 68723570860061) (lf 16309182643) (lf 11677679662)) (node (lf 1400995) (lf 7315628109) (lf 3359007) (lf 1400995))) (node (node (lf 13355835527) (lf 1360113478899384334) (lf 68725987057741) (lf 3309923)) (node (lf 1204243) (lf 65424767508503) (lf 1941613) (lf 10939990040)) (node (lf 85232590957988797898440714) (lf 4094107681) (lf 16443580601) (lf 133053121708086)) (node (lf 30239724216359) (lf 6510223437) (lf 3162411) (lf 30239724216359))) (node (node (lf 2885902347) (lf 7583703081) (lf 1585320401323098144) (lf 3441009)) (node (lf 14161436819) (lf 3825655861) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 8117414157133615890572) (lf 1679561) (lf 1711436585663037500) (lf 16241279043)) (node (lf 3825606697) (lf 132506252353681) (lf 3506491) (lf 3825606697))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 893029) (lf 3342711)) (node (lf 3691175943) (lf 1414163272303001642) (lf 65428794531891) (lf 548899)) (node (lf 794657) (lf 14027399367) (lf 3482023) (lf 16107044965)) (node (lf 90068884532266470469812234) (lf 7852466261) (lf 3293509) (lf 90068884532266470469812234)))) (node (node (node (lf 1105927) (lf 15906218155) (lf 1558296054712647706) (lf 3539291)) (node (lf 88520417992841) (lf 12148170901) (lf 16175145161) (lf 100065222246416)) (node (lf 828750302635262088) (lf 8389107757) (lf 68727329415221) (lf 128654538260526)) (node (lf 434211) (lf 14832771277) (lf 3490079) (lf 434211))) (node (node (lf 13745036271623) (lf 792729753094504590) (lf 123709890928797) (lf 3309929)) (node (lf 5570224147) (lf 11437512781245968695318) (lf 68727060930637) (lf 10201096216)) (node (lf 102265051635858) (lf 175925887434784) (lf 16376463544) (lf 123157785346106)) (node (lf 100617059377319) (lf 7584096337) (lf 3359023) (lf 100617059377319))) (node (node (lf 10403029131) (lf 97318524493969) (lf 15101296848) (lf 3539313)) (node (lf 117108257235091) (lf 3825541145) (lf 1657386792527724592) (lf 10469810204)) (node (lf 157232310468622) (lf 125358554317000) (lf 139104664395965) (lf 1876058)) (node (lf 11879653543) (lf 1728595) (lf 3350935) (lf 11879653543))) (node (node (lf 1171471) (lf 102816485367955) (lf 1941733) (lf 3375485)) (node (lf 12282175639) (lf 103916399648939) (lf 65428660052019) (lf 15033172003)) (node (lf 6509830169) (lf 14027399305) (lf 3424519) (lf 16912449637)) (node (lf 102815948431499) (lf 14295916693) (lf 3342663) (lf 102815948431499)))) (node (node (node (lf 4764852231) (lf 12684992653) (lf 53332555817045) (lf 3408225)) (node (lf 114910844559497) (lf 16443220149) (lf 1925227) (lf 123154966773776)) (node (lf 3959660571) (lf 103916399599773) (lf 16443662549) (lf 102266795671606)) (node (lf 1482915) (lf 14832738445) (lf 3227941) (lf 1482915))) (node (node (lf 110511187435657) (lf 96768768655502) (lf 139103053717661) (lf 3457387)) (node (lf 10134659219) (lf 101717107859607) (lf 139104396091627) (lf 15369175064)) (node (lf 51131384569883) (lf 614467) (lf 2072763) (lf 131953878499386)) (node (lf 12282355879) (lf 62128917192777) (lf 3522863) (lf 12282355879))) (node (node (lf 11476787339) (lf 132503030800529) (lf 123709823778976) (lf 3539315)) (node (lf 810733705035423890) (lf 12416639145) (lf 132506990739664) (lf 133051376877596)) (node (lf 2214830105) (lf 1630343) (lf 3187075) (lf 16912449626)) (node (lf 12416524425) (lf 16309199059) (lf 3473729) (lf 12416524425))) (node (node (lf 139279) (lf 133603213598867) (lf 15571108038) (lf 3539325)) (node (lf 1253401) (lf 846779546229620890) (lf 13651122103080490516530) (lf 16107044899)) (node (lf 123705863905425) (lf 6107521035) (lf 3490065) (lf 133057014022256)) (node (lf 129205167022219) (lf 1098999269653364884) (lf 3457359) (lf 129205167022219))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a523c2c46f0975 0xe923c3c2510496 0xd642014789876e 0x1e36341858e8f17) (w 0x1e460aa878f8bb2 0xce23c9c6830bb1 0x15cc2f147958f1e 0x17823cbc33b0bc7)) (q (w 0x1e662cb833b0ae2 0x16da3cdc12d0e6d 0x5bc229479d8d06 0x1e863c6861c8f3f) (w 0x1a042ad47a382b2 0x1a0c30e47a58aea 0x187434186808f4f 0x114c3d5c55b0f53))) (q (q (w 0x172634185c88f5b 0xb123d7c7930b6d 0x1a0c32547b1859a 0xd5a3dac6810f67) (w 0x15cc2cc47b78742 0x17ac33486428f73 0x15fa25dc34d0976 0x7ec120457f8c4a)) (q (w 0x1eee125833a8bd7 0x1a32345c68b0ab5 0x16662cc855b0ae6 0x1ef62dd86530b29) (w 0xb123dfc3070db9 0x4b40ab47c181ca 0x8b23e2c16f0f87 0x5b434f47c783d2)))) (q (q (q (w 0x9fc00a47c982de 0x19cc2e0427f8322 0x9ce0cd82730b36 0x55a2e0c3090669) (w 0x3ac0ac47cb8f7a 0xa5414047cd82d6 0x1f3e2e485d88503 0x5bc184833705de)) (q (w 0x1f4e25f84de8fa3 0x12023eac48d09c1 0x1e3c0ac47d7837e 0x19ec30f47d98672) (w 0x15d433b47db8cf2 0x1f7e31286228fbb 0x1f8e22887e18bc2 0x11722ffc6530bfd))) (q (q (w 0x189430047e58792 0x170a2dec5bd0c03 0x1f742c7456d8ada 0x1f9e3d084508b87) (w 0x1fa633c867b0bb5 0x18743f5c6830c1d 0x1fbe2b885ce8fdb 0x16442e5c67b0b95)) (q (w 0x1fbe3f786148fe3 0x4cc37ac6f50029 0x19da3f9c7350262 0x1be400a47f58fd6) (w 0x1bb637680148df3 0xd5a343c6870ab5 0x16ea21cc439086a 0x177c11785bb8ade))))) (q (q (q (q (w 0x15d42db822e8fef 0x4e400781368b6f 0x4e63d9858e826f 0x195a2b6c56d0b25) (w 0x522c7c4d90ae6 0x15cc2df46e98dd2 0x1fee0df82ca8ff3 0x165a3fec67b0cf1)) (q (w 0x19d42ce45978ae2 0x11422e3c19b0b8e 0xd322b8c5710c46 0x15ac2d247ff8bce) (w 0x147429a456b8336 0x6340c882ca8b4b 0x1f763ee85fa9003 0x17ea401c7f70671))) (q (q (w 0x201e30e88058d06 0x14c2404c67b0c21 0x17fc2ca480b8a3a 0x1c62407c3a9101b) (w 0x4dc0324811891a 0x6fc2424813872a 0x205e0df8240902b 0x206618483070dc1)) (q (w 0x156c19c87930d01 0x1b7c18387409037 0x1b2c18c871c903b 0x1b6c18c877c903f) (w 0x208e3cc81589043 0x5216cc5c705b1 0x200400a45c78dca 0x38e14b80e28dcb)))) (q (q (q (w 0xa5e36a81210ea5 0x562400c1f90479 0x532412c22f0f7a 0x1012413c441064a) (w 0x141c142482987c2 0x16640ac45078532 0x11d423c85329057 0x20be2b78650905b)) (q (w 0x1b543b5842b0ea5 0x18ee341863a9063 0x20ce18781e905e5 0xcea41ac2490675) (w 0x19c432d48378fee 0x16402f80a28cb7 0x20e625784e080b3 0xcda130c1db04c1))) (q (q (w 0x11dc268483b8fd2 0x20fe2ec8336907b 0x210619b87cf05e1 0x166c421c6730ab9) (w 0x1962422c19b000e 0x157400346598cf6 0x1ff4326455d8abe 0x193610982008abf)) (q (w 0x1742423c7cf05e5 0x172433b45738ae6 0x17ee3d985fa8ba3 0x9022b7c56f0bbd) (w 0x15bc32847b383c6 0x194613785008adf 0x1734424c6530c7d 0x85410c823c8b9b)))))) (q (q (q (q (q (w 0x12942e682f29097 0x18f633d863c8b9b 0x18162f386730c09 0x213638c82490d49) (w 0x2132427c2270496 0x12c42a9484d8f0e 0x214e25884d690a3 0x99a42ac5130a61)) (q (w 0xfcc1ab4857834e 0x14e414e852890b3 0x684131485b8a62 0x122442a426384ca) (w 0x2156244853884cb 0x2124252485d859a 0x163e2c785be894b 0x154a2dfc6af0029))) (q (q (w 0x179a2bac5750cee 0x179e1a680071086 0x1abe135826d1089 0x210e20283f308b1) (w 0x216a42fc3c906ad 0xb2a430c53108f2 0xe5c22c486384f6 0x1041ab486588ba)) (q (w 0x189432a4041834a 0x14c40f08534834b 0xe5c1cf80a68cab 0x219e33d8590814f) (w 0x1a123d5c7ab089d 0x156c20a88699012 0xdec1bf85e690d7 0x21b618c83368bcf)))) (q (q (q (w 0x115c22c817d07a9 0x1342437c35506a2 0x15d430744d1873a 0x21c620083fe8aeb) (w 0x112439c4b10941 0x1392014c02906e6 0x4b40aa4045891a 0x1846433861086e7)) (q (w 0x219e096841906e6 0x106242fc3c310bd 0x134243ac37d0242 0x134627284df043a) (w 0x18fe31f86530c25 0x6e400a81f30355 0x1e8422948778382 0x55243cc1570f43))) (q (q (w 0x108c20c487b823e 0x21fe3c3833a90fb 0x5520d2c1a50c45 0xedc26946238f42) (w 0x220603380648f43 0x1eaa441c6850ab5 0x19ec34247ab8846 0x153433cc55b0cf2)) (q (w 0x17c62f8834c8d0b 0x154a442c6770a9d 0x136c29847e98fd2 0x1a043d3844c910f) (w 0x22262b9868c8f4f 0x1712445c55b05ea 0xadc34685c58bca 0xcc202488d8ab6))))) (q (q (q (q (w 0xa5429a40338806 0x224618782f0911f 0x1e24449c5fb09a5 0xedc26b4895876e) (w 0xe741cc8456912f 0x1ed63da855a9133 0x125424081d90a71 0x12540dd84809137)) (q (w 0x134c2af854c8377 0x227624685308abf 0xbd244fc61d08a1 0x5bc22842f5825a) (w 0x1a04341861d1143 0x1a52340c4230ab6 0x4b420c48a382fa 0xeec451845e914b))) (q (q (w 0x17bc1a648a3875a 0x1e9e3d3855a8bdf 0x1852302c6050699 0x22242ad46158c4a) (w 0x1e4e3c9860e8c4b 0x1142312c62505e1 0x108c3d4c55b0f52 0x156c43484169113)) (q (w 0xe541c9845690d3 0x22a624684de914f 0x1a0c33b881f0aa1 0x1b2c09084170c1e) (w 0x1fc0ab460f8e3a 0x22ae1ac83a88d07 0x55a456c2d30675 0x1a52457c07f101e)))) (q (q (q (w 0x30c07148b180fe 0x38e0c882848187 0x14a20e2c18d0389 0x64c234428588f2) (w 0xa0e0c8828288d3 0x133a100c18f0401 0x11dc26544cf88ee 0x133623b84cc8997)) (q (w 0x141a140c1910501 0x63c32645078322 0x7b60c381ec8a53 0xe0a1adc33d06b5) (w 0x61c0f74383867e 0x122e236848a83df 0x146228dc4710a35 0x11bc25e451988e2))) (q (q (w 0x12e623784b8897b 0x6d21eec34107b9 0x6140d941b5830a 0x11960c584648367) (w 0x20a2231c18b08c5 0x1d4413464d81e6 0x9ce0c48272904f 0x21da437c43710dd)) (q (w 0x10ec4094877831e 0x179e19f85e69027 0x1a2b3c567000d 0x158400345698ad2) (w 0x158e2b180068ac3 0x92003c565000d 0x160c05e40258aee 0x15962cd819a817b))))))) (q (q (q (q (q (q (w 0x66a2bbc59d0335 0x16840cd45838b3e 0x66e2d1819a8b37 0xd322cec5e90699) (w 0x19ac296434d8bda 0x1686333852c8b3f 0x14b22d1c66d0a59 0x199429645e98cde)) (q (w 0x17b6346855a8a5b 0x16322adc6890ab5 0x19c42c3458d8cf6 0x9633880248b0f) (w 0x15f205ec6710179 0x17942c0457d8ca6 0x16262f285888b03 0x17ca2f2c6730c51))) (q (q (w 0x19cc2d345f38ce6 0x16be33985ae8b4f 0x18aa296c6730a59 0x19d42d846298cea) (w 0x17e633a85f88b63 0x15da2b0c6750ac1 0x19d42ce45778cea 0x158e33485628b3b)) (q (w 0x18b22c1c6690b05 0x1924322462b8c92 0x1e32480068c5b 0xd322cdc6490b35) (w 0x186c304434d8c92 0x159e30d85668c13 0x15e22f7c61b0bdd 0x175c2d645798bae)))) (q (q (q (w 0x17562eb85d48b5b 0x522b4c5d70ad1 0x67c00a418d831a 0x64e0c98014833f) (w 0x520c7c18f0029 0x67400a41918322 0x175e3788014833b 0x5230dc7050029)) (q (w 0x1bf400a46458e02 0x3600681aa802b 0x6aa008c0110355 0xd0c23240138026) (w 0x118e1a184628357 0x118a0d5c46b0355 0x11cc234446388d6 0xe7e1cf881288cb))) (q (q (w 0x2242234c8090bf9 0xaf414046498246 0x4400681908ca7 0xc2442683388ccb) (w 0x19a618383368ccf 0x135a335c7a50bb1 0x15bc26b466d8f6a 0x19c630881568cdf)) (q (w 0xeac339c80d02ad 0x139410e883c8ceb 0x21242ad467b89be 0x1c5c38c88730d13) (w 0x1bc618b856a8d1b 0x48c2a987f50831 0x1b2a37ec30f0856 0x1c6425886fd10de))))) (q (q (q (q (w 0x1c74387837d0e16 0x1c541ab85430a76 0x2272380c5410e2e 0xd5c38087058a3e) (w 0x15bc19c47018e2a 0x22c41d348138612 0x21d2448c3ad079e 0x20bc26b48b18856)) (q (w 0x19dc18c85529167 0x107425888750fd6 0x135a45ac43b0d96 0x15d443a48b784a2) (w 0x1524365881f0856 0x1fa63f483388aeb 0x18c240fc8a30d95 0x116a318c1ab0ad2))) (q (q (w 0x116e21d83c502fa 0xcea337c66f0671 0x342e348a38cd6 0xe9a45cc0110026) (w 0x1fc1dd86738ce6 0x22f609681671177 0x1ac245fc8650e01 0x1b2c45f817b117a)) (q (w 0x1c64258837d0dfa 0x1c5c1e283c30d2a 0x150c385871d0a82 0x134245ec7010a76) (w 0x9a43d844d1891a 0x12bc12187e88f63 0x1fa624684df09ca 0x1bf245fc37d0e2d)))) (q (q (q (w 0x134436587190962 0x1c7438b87150876 0x1c2c45e88bf08ae 0x1c042a0853b0a86) (w 0x19b6258866c8e03 0x552380c7010e1d 0x179a45ec68b0b2e 0xd641d248bf87b6)) (q (w 0x230e3fa84169183 0xdf42a687dd0749 0x19ac19b47dd8962 0x231e25784e2918b) (w 0xc3c09188c30aa1 0x192427984169187 0x172c40488c98aa2 0xc3c3d288830cee))) (q (q (w 0x1e3c19b48cb8246 0x1ac40b888cd82aa 0x232c295870905c2 0xb34385830f0246) (w 0x17ec1d2417181ca 0x12c42ba48cf89a6 0x5c42a287170aeb 0x1b2c380871b0e32)) (q (w 0x15420b8c4050a6a 0x22740b848d189e6 0x10d438e83f3083a 0xd5c1fc870f086e) (w 0x39420441718e2a 0x2356016818c91a7 0x18da3e0c2690f81 0x180444848d78bde)))))) (q (q (q (q (q (w 0x10ac46148918d16 0x236625884d29187 0x13b432485d10aa1 0x1922276c42b09ee) (w 0x105c27786170ae6 0x15d2307c4ed0c1e 0x1c541ab871910de 0x236e1eb84048aeb)) (q (w 0x1514385860f1195 0x1c5c21581210632 0x1c6c43785750d96 0x152438a83570e02) (w 0x1e3409686828aeb 0x183e18483370bb2 0x23762468539059a 0x11642a2870b02ba))) (q (q (w 0x115c2ba83cf0d2a 0x144c29a48df82e2 0x120415f840491c3 0x12341fa853911c7) (w 0x22442958709113a 0x237c38b846506fa 0x115c380871b0aea 0x15d60b8871506ae)) (q (w 0x1e9417884f70835 0xcdc2ec85c90fd6 0x21bc3658121060e 0x11640ae87010e36) (w 0xdf429f870b02e2 0x14d4166853d0e2e 0xd5c2ba871d0a46 0x1c74291889d0e2a)))) (q (q (q (w 0x5c638a83570aea 0x15d621581231191 0x224619d856f09b1 0x105a0b8c1710e1d) (w 0x382464c1210856 0x237e0a7814b0182 0x12f625082090979 0xf7245cc7151171)) (q (w 0xdf443546058c0a 0x239600f835a90d7 0x239e1db83a70f12 0x17da3d3c3b70f4d) (w 0xf6c024801f0ad2 0x10643c483a711ce 0xd5a473c3b7082a 0x22e221fc43f0882))) (q (q (w 0x5dc19b444184ba 0xd641eb840291d3 0xf92476c41511d7 0x23be20484030196) (w 0x11fa478c6430971 0x11fa479c35d091e 0x2e41ee48f586ba 0xf74304862e91ef)) (q (w 0x105425080b90356 0x19dc3f5863b10fa 0x90c19d46098a9a 0x21f447b841491f3) (w 0xe9c47283a491ef 0x112c47c84e291cb 0x178c2ff88e5075a 0x181c47b86170c26))))) (q (q (q (q (w 0x12cc2ce834d0bea 0xdf438687130c12 0x7c05c86308897 0x106420a84a10092) (w 0xd2c47244b3874e 0x158430385f507ba 0x12400f80b9000e 0xe941d38419082a)) (q (w 0x113430e88050fd6 0x12607b8408800f 0xe94026801b0ad1 0x1341c140b98752) (w 0x18e21a5c3a9074a 0xdc424043838ad6 0xd7c20445f5890e 0x23e63f3815491ef))) (q (q (w 0x134a47dc3091035 0x5c247ec3b1096e 0xf0e22b83c90786 0xf261a8836f11dd) (w 0x23fe1a8835d11dd 0x24061a7848f0cf5 0xb0a481c0e511b5 0x240c20b490584f6)) (q (w 0x20e61218838920f 0x14ca484c2cd066d 0xcdc2a882cd0a26 0x189c30f85e30ffa) (w 0x1fa63f483ad08a2 0x16ce2c185b303d9 0x122a3f4c48d0fd1 0x1f6c2a948d791ae)))) (q (q (q (w 0x11fc01a81c49217 0xa54071490d8902 0xcea487c2cb0592 0x11041e94911859a) (w 0x110627084df03b6 0x23da47ac49311e9 0x178c488491381f6 0x24561fc885a9223)) (q (w 0x216a48bc48d113a 0x76c45c49198926 0x247618483369237 0x235a48fc6370915) (w 0x11f416441d183a2 0x3dc29c88d78812 0x5ac358892185c2 0x248e184833882d7))) (q (q (w 0xc40ec82bf0389 0x14ca0e2c4090906 0x14e2492c52505b6 0x216a493c35d038a) (w 0x13ea494c35106ea 0x208a27dc6870cb6 0x241c0aa492b80fe 0x100c1ac8788920f)) (q (w 0xb2a496c3d70826 0x994269492f84f2 0x1ff4310882f0a9a 0xb6c29a42658c3e) (w 0x24ce14f82849263 0x130449ac89b1171 0x149c1aa84410952 0x123444e885b0a72)))))))) (q (q (q (q (q (q (q (w 0x1fac48344a98e2a 0x1144313861d0f72 0x1a04295870902d6 0x12a438c83b7025a) (w 0x1c74211871b11fe 0x151438587110e1e 0x1a0629185308953 0x1254483c2df0a71)) (q (w 0x12a629e84a8926f 0x126427081db0a71 0xf408a4939897e 0xd441aa81709277) (w 0x1c2c09688ae927b 0xeb41e286950a8a 0x21940ae841d08ae 0x1b2c22d8666927f))) (q (q (w 0x17642a2870b1196 0x21940ae871b0f4a 0xdc40b8893f091a 0x23bc1ac871510b6) (w 0x1c3c254871d127a 0xbcc3f7841688b7 0x10ec365812109da 0x1c6c38783ad08ae)) (q (w 0x204e40984d88ccf 0xa4053805f0121 0x1e1c1e2817f08ae 0xc2433388130486) (w 0x1514256870b03c6 0xd7c23d893f08b6 0xd64244871d092a 0x123438c886502ba)))) (q (q (q (w 0xdc40b88899114e 0x1c5442d870f11de 0xa629e84a9127a 0xedc25884f10abd) (w 0x21ac1be87190d1a 0x1c5c38d870f0846 0x21ca053c489091a 0x157c32584eb0c76)) (q (w 0x1c641db84b109a6 0x1c6c24480a7091a 0x1c3c211871706fa 0x12c42208718814f) (w 0x144c293854d095e 0x14c429c835106aa 0x1c543d2867710b6 0x29c38784230e2e))) (q (q (w 0x116e01487110e3a 0x139433e83ad0ae1 0x12bc265821d0a9a 0x13c613284508953) (w 0x1c642afc3b70962 0x1ac40bb84a90882 0x149c49b82e11172 0x1c241a883550a26)) (q (w 0x14ac42d85310a72 0x1c5c38d871508b6 0x1c74053870f0846 0x22e2053c0290e22) (w 0x23ba220c323064a 0x1b2c22085590a46 0x116e1ac841d084a 0x116c3d3836111cd))))) (q (q (q (q (w 0xedc3c484d3095e 0x1c3424684950e32 0x29c388837d0dc6 0x18043d2864b0912) (w 0xa438b868b0c2a 0x133a254c71b0e1e 0xd542e3814d00d2 0x23bc48983f707c2)) (q (w 0x13d420d81190806 0x192c3f5863b0942 0x12bc44a84d306b2 0x14ac384871706fa) (w 0x13d638c83b70e36 0xb2416180f90a0d 0x148c29788ef08fa 0x110427a853f0ab2))) (q (q (w 0x122420e84250d96 0x1254246852b0e12 0x5ac22844418e36 0x10520b5c5ff0c42) (w 0x228227ac419125a 0x5ac27a88090c3e 0x123438c83b70882 0x1c6c254852b0e12)) (q (w 0x1c3c014871706fa 0x24d2220c0a70e22 0xd8c0e844a9898a 0xedc3c484d709a6) (w 0x1c4c25784a90e32 0xeb446041d18e1a 0x120a254c4df08fe 0x1e241ac845b03b2)))) (q (q (q (w 0x14940e884a90e32 0x107c21085310a72 0x1e94345864b0c02 0xa438b837d08ca) (w 0x110405387110e1e 0x334062882688b7 0x120415f840507ca 0x24dc45c88ff06ae)) (q (w 0x14e438485230a4a 0x1b2c22d852b0a62 0x1c3c38d8715084a 0x29c388802908ca) (w 0x12a438c40c58882 0xd5c1c381d109ea 0x180430a83d911fe 0x1e94345886b0c96))) (q (q (w 0xdf4232871b0e2a 0x1c4438780290e2e 0x14c42928523018a 0x5aa0e8c0a70882) (w 0x132426f84a9075a 0xd5c29289371172 0x116e38a85310a46 0x5ac30e87eb09e9)) (q (w 0x116c38c83b708a2 0x23fc17086b102ee 0x14e40e8852b0e12 0x1c5c1be84650e36) (w 0x29c388870f0052 0x207a053c0c50882 0x233a062c41d0856 0x23bc22b8359075a)))))) (q (q (q (q (q (w 0x123438c84b1116a 0x246442d81710912 0xa438b837d0e2a 0x1c74053893d0e1e) (w 0x192c3c384d882d7 0xf141ac83a5100a 0x10e422b88ef075a 0x1234249871902e2)) (q (w 0x1c5c1be87150912 0x29c49e870f0052 0x1e5c30141d182d6 0xf1438c83a50f0e) (w 0x115c1e1815d075a 0x5c421c835910ca 0x14e416688ff038a 0xdf4232871503a2))) (q (q (w 0x29c38780290e2e 0xf6445f402982d6 0x5ae0968416814f 0xa20b8c5211261) (w 0x20ec2a841c58a82 0x189c488853283a3 0x5dc45c844f0a42 0x1394121825d04be)) (q (w 0xedc1dc87190d2a 0x1b8c3868007075a 0x139a1ecc02909d2 0x1062220c4c704ba) (w 0x1fac22dc3a702a2 0x134c228864b100a 0xdf41db84b104ca 0x122438b88110846)))) (q (q (q (w 0x1fac1f484148907 0x153422686770c12 0xdf41db84b104ca 0x131c45c42658846) (w 0x1ac433d84df05ca 0x1c3400383d9075a 0xdf401484e90dc6 0x1e38e84230e2e)) (q (w 0x102c30484af0895 0xdf401484e9081a 0x20e425043d98846 0x18742f1863b0676) (w 0x110434a444b8c4e 0x11441d683b90cf6 0x22e4230816f0896 0x1ac417082e5121a))) (q (q (w 0x108c1be800707b2 0x1c6429c82cd0a42 0x120c298851304ca 0xa427487170e3a) (w 0x71438880290a76 0x9960758154800f 0x246a003c0070e1d 0xf6626f84e50982)) (q (w 0x115c22e817d0889 0xa424987008883 0x119c47a444b800e 0x1fac31d84b288c3) (w 0x1f742a68677100a 0x71438b84b106fa 0x1c7427486e30e1a 0xa422585310a26))))) (q (q (q (q (w 0x24f422044838e1e 0xa40038701069e 0x120c1dd8695075a 0x11060ae887e869f) (w 0x14e429083d91201 0x1c6442f84970a62 0x1c0449e8715069e 0x11021a7c0070052)) (q (w 0xf6622b84590796 0xf2c2ef87871165 0x1c5c258845707b2 0x112c29c82cd038a) (w 0x1c380841d018a 0xd3c38e870f0052 0xd3c20e83c30e32 0x124c29840c5800e))) (q (q (w 0x1c38080c50a3a 0xc3c2ba40078052 0x31629183568053 0x3420e2c12d02b5) (w 0x93c2b540d781ae 0x198428c434f849a 0xa4c1f783c38bde 0xf8c07c84048527)) (q (w 0x154c149854c87b3 0x11060ed84e48527 0x14e2225c1a508a5 0x1362241c49505ca) (w 0x1fbc17944a9834a 0x139e29285348967 0x22c227ac5231139 0x15cc17945718ce2)))) (q (q (q (w 0x171e1e484388aeb 0x187c3fe88e10aa1 0x198609184168c13 0x199e01880cb0319) (w 0x1022338c1c1047d 0x248a33ec8051156 0x214a346c4230fc6 0x1ebc11646958ade)) (q (w 0x49409485688d97 0xcdc14785508dc7 0x91c2b247018626 0x211c491470b848a) (w 0x4ac2b3470f8612 0x10dc1ab4711824e 0x1c4e22b843b8876 0x1c5612282470335))) (q (q (w 0x1ca400980110dd1 0x14a41204717801a 0x6e42404529847e 0x1c5e39487168e33) (w 0x3060a580c1029d 0x55a38ec1b90471 0xc0419c47878242 0x20cc2e888508f2f)) (q (w 0x245429845d1861e 0x100c33384088f4f 0x163e2c7822e8ccf 0x6423d7c8470671) (w 0x81c42247dd8192 0x94434a89229023 0x207e0df82c88d2b 0x209e0c7818d0481))))))) (q (q (q (q (q (q (w 0x13fa2d7c5af0ac9 0x9bc15a44ff8cb2 0x20e612588ac8cb3 0x14d432a829b05cd) (w 0x155e2ab89329077 0x211e016802f090d 0x120243fc0cf0809 0xc2c1774895891a)) (q (w 0xeec26c430b84d6 0x229e044882a9143 0x22b639f811f0db9 0x186a459c3b7074d) (w 0x22d63ba8011001a 0x1cec008800d0dd9 0x63c0c682389173 0x235245fc011001a))) (q (q (w 0x230611e823900ba 0x22e233ec67d0c39 0x150c14148b98026 0x4c45f48cb85fe) (w 0x17ee2fd83a6917f 0x138427283991079 0x76c0ec8238919f 0x23861ac848691ab)) (q (w 0x239e12081f50a51 0x244621184250dc1 0x1b3a48ac85f09c9 0xe9248cc737084a) (w 0xdf41d3491b86fa 0x24c60de82ca925b 0x244436984310ebd 0x116443284448863)))) (q (q (q (w 0xbfc06488ca9223 0x10c621888309267 0x20c611c81fb119d 0x24d6202803301f9) (w 0x1202338c8470ce1 0x24f62a2854308ca 0xf161e283cb06ad 0x24fe0158031047d)) (q (w 0x11421e9c35507a5 0x17c1004941876e 0xfc0874943847e 0xd4442f8900928b) (w 0x251e10c87d49203 0x115a4a4c47b0805 0x764240494b90be 0x126449c853908ca))) (q (q (w 0x14ca28ec6550a3a 0x24e629285590536 0xd5a4a6c37d0831 0xfe4488494f879a) (w 0x7a4251495188b2 0x255624a848092a7 0x15624abc0630275 0x228a4acc43f064a)) (q (w 0x199a4adc17705a6 0x33c0714035806a 0xf52285c2990a16 0x115c4aec35106aa) (w 0x216e3d3885b12bf 0xb0a4b0c37d0ef9 0x17c11c49638532 0xb0c06480e292cb))))) (q (q (q (q (w 0xeb422b49678592 0x10d4267855892d3 0x3dc40f496b86aa 0x25964b2823e92db) (w 0x9924b7c499119d 0x140da426582be 0x18cc31a85a70b3a 0x1623681cd0916)) (q (w 0x45a319c3b70e59 0xfe42ab497181b6 0x199600986648aaf 0x1812498c0fb1261) (w 0x11c41e146058682 0x25660d489588787 0x13b24b7c1a112dd 0xc1c40d44ed861e))) (q (q (w 0x22e639d88b892e7 0x8e44b282170401 0x1bf61be86fc8403 0x138623a847709c1) (w 0x259a4bac48d0a71 0x12342994977837e 0x25e60df82c28a67 0xd541f983d508ad)) (q (w 0x1ec04a497b86a2 0xe0e1c1848a92fb 0x106a4bfc3bb0d3d 0xdf4253498186fa) (w 0x261606381349307 0x8fc4b2802b011d 0x26260fa8238930f 0x64a4c5c0f70589)))) (q (q (q (w 0x11cc00680110026 0x263613a866488e7 0xa124c7c0130319 0xeec353499187ea) (w 0x1b7c215875c9327 0x174e2cd85d2932b 0x15a24cbc47d0ccd 0x15a24ccc11d0236)) (q (w 0x96c11e499b81d2 0x267e09882fe933b 0x14d2162c0f90589 0x124c29c49a18a46) (w 0x9ec13a82849347 0x269e0de8240934b 0x14e2162c2790589 0x9bc15b49a9892a))) (q (q (w 0xb6c16f84729357 0x4400985be935b 0x26be35f800d0d7e 0x26c6009800d031d) (w 0x1f0c4d9c11f0da5 0x7a42e649b582ae 0x26de1be87528b9b 0x219a4d9c12d1365)) (q (w 0x123448649b986fa 0x8e24ddc227121b 0x216401949bd83c6 0x4c00686f88067) (w 0x2401a48598022 0x26fe09086ce806b 0x270611687bd0f85 0x22d23b1c76310b1)))))) (q (q (q (q (q (w 0x16f41d348598026 0x1f44e045bd845a 0x250404487a2916b 0x270612583388f47) (w 0x270e1698169066d 0x63a4e2c1cd0915 0x3f24e3c0f301ea 0x3c00482e305b6)) (q (w 0x272604488248013 0x110a0e2c0890389 0x272e0a4814500e2 0x2736124807d1045) (w 0x273e23c84750a61 0x155622c855512a1 0x10624a8c3bb0cd9 0x87405444b38966))) (q (q (w 0x10740a549d18446 0x4b403e815693a7 0x22d60f488b493ab 0x17ba25cc6470971) (w 0xc4c3784647885a 0x275e1a786628de3 0x2766217842d0be1 0xa3e14789d70a31)) (q (w 0x259a28cc42f0c8d 0x740da464789d2 0x114a4ebc22b045a 0xefe1df84d306d2) (w 0x214a4edc0210365 0xce42ef882f076e 0x12ee1c784ba93bb 0x128a400c08b1001)))) (q (q (q (w 0x15a44ec44a39092 0x2786094855c93bf 0x23c24aac1b912a9 0x85c46748f18b06) (w 0x128c2ad49e38faa 0x15d42f644a38962 0x116421b83c48aeb 0x94445049e588ba)) (q (w 0x279e03b823e9143 0x15724f4c0ef0ab9 0xabc19b49eb810e 0x4b421188f893db) (w 0x146e1f5851a93df 0x1f522d3c5a70ac9 0x126429c49f1897e 0x125c48a49f385ca))) (q (q (w 0xcdc15482f0892f 0x27de2cc868293eb 0x27e625783ad1151 0x27ee11881530571) (w 0x15944f0c12513c1 0xc340d881af13fb 0x222c177830b13f6 0x17b42b985c50ff2)) (q (w 0x6c607689e8835f 0x1402185c3cf08b9 0x198c23184fd0a36 0xc362b2856b0bca) (w 0x122a28dc243045d 0x83c26b84d506ce 0x1ef411643678416 0xd361a6859e8bcb))))) (q (q (q (q (w 0x103e2ce860d081d 0x167e184824b13b9 0x1f72306c3c7129d 0x207c1618965127e) (w 0xf342724663837e 0xb844d1448f891e 0x268e12588fa929f 0x259a4eec0890f85)) (q (w 0x5fc22c49e9836e 0x158c2c5812e93f7 0x158e11f8006825f 0x15422c5c5d30635) (w 0xb3c2b245d38846 0x251e110894693ff 0x1a92500c2990a69 0x1212501c3b9076e))) (q (q (w 0xfe44d24a05892a 0x282603f882a940f 0x282e0f882530479 0x206a506c08902b1) (w 0x444d84a0f8496 0x284617185349363 0x4409a4a138a4a 0x15842c241358026)) (q (w 0x1dd442c4a1581e2 0x225e125889690b3 0x6964a081a50f41 0x250250bc0890751) (w 0x21f2254c3b70952 0x108c34e4a1986fa 0xc643c04a1b8d52 0x4843ad4a1d8dba)))) (q (q (q (w 0x1ee43c34a1f8dba 0x288e09688bc9443 0x1f0a512c2cd12e9 0x23ec2ba85970452) (w 0x289e09683090d16 0xcec0d682cd0591 0xeb41d34a29845e 0x28b62cb87869457)) (q (w 0x74e2ae81d30ac9 0x1ea440483890831 0x52a1c4c4211106 0x1bc44ec4a2f80de) (w 0x28ce096871e9463 0x28ba51ac071028d 0x3044ab4a2f864a 0xabc4e440c18742))) (q (q (w 0xacc2db4957855a 0xcec2dbc8230bb2 0x24262ec8908946f 0x3c216ec2dd1275) (w 0xc1c34840f18b0a 0x172c2ec89f48b0b 0x52a49dc5910f1a 0x9bc31240c18182)) (q (w 0x29c20b49f58a56 0x1f844a040a78832 0xc9419188b88fc3 0x3400986449173) (w 0x87c0a34a398022 0x7a417a421f8652 0x28ee26188a885eb 0x26c22a6c7f50a99))))))))) (q (q (q (q (q (q (q (q (w 0x14ac30d4a3d8426 0x1c5c00680110026 0x28865108616947f 0x22ee1be81211175) (w 0x290621287e70f0d 0x290e39f81e90ef1 0x22c2522c7c30e85 0xd642424a219442)) (q (w 0x4400686f4890b 0x1dc451c4a478026 0x291e3ab8a469473 0x1e1a524c2db09cd) (w 0x382525c6e10112 0x3860a2814b07f6 0x1d7a1fdc3b70f59 0x4b43af4a45948a))) (q (q (w 0x3ec0c94a4d8e86 0xedc3bf419381f2 0x29461dc86a6949f 0x294e39f87c30eb5) (w 0x263a52ac47d11dd 0x1cd2006c011001a 0x295e367898f8242 0x296643d83730da5)) (q (w 0x1d6a3e5c7cb0459 0xe644e84a5b90a2 0x1a9a265c4cd0996 0xc8445c49d18102) (w 0x24061a989009173 0x26aa32cc52b0cb1 0xd4c49449ab8a56 0xe0e236838286a7)))) (q (q (q (w 0x12ea478c46f11e1 0x5e44f244bb88de 0x27360b689cc9253 0xd9a45dc1611175) (w 0x62435743678332 0x5960b28a408d5f 0x26c21e9c35107a5 0x12c43b24a41842e)) (q (w 0x297e09186e094bb 0x298639a842b0d9d 0x1b7c03e81610f0d 0x1b82531c6a70eba) (w 0x57c36e4a6582be 0x64613c819094cf 0x1b1a533ca670d85 0xd644694a6594ca))) (q (q (w 0x27a60d189e891a7 0x29a6187811f05e1 0x6d2421c8430789 0x15dc13985a90002) (w 0x11bc4a940018312 0xa2c0e4800108d6 0xbd417982310416 0x18f42dd81e90f8e)) (q (w 0x4b42c885950b96 0x82e09982fe8003 0x8e2036c06d0741 0x44ee42739286) (w 0x7c44d840018112 0xb2c067890e8517 0x16a61db891a8aef 0x4a225c44b09b1))))) (q (q (q (q (w 0x10fc51781490646 0x250e06a803d007e 0x105a4a9c0f9125d 0x1a2c30a8a2f91b6) (w 0x246a535c8bd01ca 0xff40a6446988d2 0x19ae335883494db 0x6260c4818b0a01)) (q (w 0x29be12c81b70471 0x10624d804106f1 0x173c19b87b105e1 0x76c145449b8bc2) (w 0xf52145c23f0482 0x11dc26f47b186a6 0x30c163447788ea 0x1eec12587f68187))) (q (q (w 0x137e29e8464858f 0x3f23fbc2431379 0x5cc36140fd821a 0xc6442849bd8d4a) (w 0xb3428981d094e3 0x14420e8c5390a62 0x147c1ef85350502 0x1a5c450872c8503)) (q (w 0x1cfc538874294e7 0x25ba538c6cf0e7a 0x1234240896f83ae 0xb9c29c4a75921a) (w 0x227444d848d0a4e 0xfcc1fc85109137 0x29e621d845894ef 0x12ca19ac56f0669)))) (q (q (q (w 0x1a641be81e90612 0x924351869d0d52 0x12ce121823d000e 0x1cf4234c4691299) (w 0x1744396456f8e6a 0x1746398872b0d9a 0x29ee3be894d0ebd 0xdbc29885050805)) (q (w 0x297c3af4a7d86ea 0xbcc2e4883e94bf 0x296e52d8758907f 0x202453d8a7f882e) (w 0x11dc2684a818ffa 0x2a0e29d854108ef 0x73c2cd4a8588aa 0x1c0410284710c0e))) (q (q (w 0x15441f583dd1246 0x27743ac43eb866e 0x166e2ec81e90f1a 0x20fa387c3390e1e) (w 0x5fc3618a4305a6 0x1744387884f0496 0x265c29480071366 0x14a640c815d03a2)) (q (w 0x219c2f189ed1105 0x29ec1be86171012 0x1cc43be875f14be 0x14ec0ae88190a52) (w 0xfaa294c5430a82 0x2a0417881870176 0x1ff42e5881905e6 0x2ee2c8878d0bb2)))))) (q (q (q (q (q (w 0x29121f5c9b3136a 0xfac52f8a7b0c22 0x14ec274852900ee 0x14a62a1815d0a82) (w 0x5fc3dc82650d69 0x21d42e8c6990c2e 0x1b3c39f81211176 0x14a438f87350e7a)) (q (w 0x150c2a0841d150a 0x248c0f184b28a53 0x1e342e585d905e6 0xe7c22244b38b22) (w 0x14ec268439f83c6 0x19dc53f44458a82 0xbcc2e785c90c2a 0xf5c23e87b309a3))) (q (q (w 0x1c07284050812 0x26cc259808914b2 0xe7c26844b39032 0x24d41cfc3d707e6) (w 0xfac0e884b302fe 0x14ec274841d1032 0x26cc007854302ba 0x10741f580770a82)) (q (w 0x5742a0853b09d2 0x3ac0bf86c683a3 0xdf445d88670d52 0x1df43af86e10f02) (w 0x14ec20e81d10e62 0x17420e8c15d0a82 0x1cfc45d88b10242 0x1cd439e87430d9e)))) (q (q (q (w 0x14a454281d10e3e 0x7462a185410a76 0x3ec00a89b90de9 0xd416544b381ca) (w 0x12cc20286e50a1e 0x1d7a01ac3d90a82 0x1012259c77d1372 0x2ec52c80e5073e)) (q (w 0x107440c83eb00ee 0x26cc2a1853b09d2 0x10740ae80350a82 0x1c28787fa806b) (w 0x1ee40728a4b080a 0x29ec1be861710ce 0xd43be875f14be 0x14ec2a0841d150a))) (q (q (w 0x111201ac1d102ba 0x29c42a1873b08aa 0x1b3c43a87eb0cee 0x107401a87350e7a) (w 0xd629d85430a82 0x7460b681630d21 0x12cc4d980bb14b1 0x1ae425886fc8177)) (q (w 0x57e0af8a670d82 0x11ec14080c914ed 0x101420185430a62 0xd4488855507e6) (w 0x4842b742818a76 0x1b6a1cfc7350d9e 0x26cc0af86d308d2 0x3dc38280bb14ca))))) (q (q (q (q (w 0xd64072839f0502 0xeb41f98403080a 0x107401a845d1222 0x150c2a0853b09d2) (w 0x1d5c4dc876c806b 0x100c28688f48177 0x39405d843b06ba 0x15040ae8035083a)) (q (w 0x14c41b8843a8177 0x10142048505139e 0x10ea05dc0350176 0x117453e815f939e) (w 0x1aa205dc0350176 0x240421d428180fe 0xb4c49543718e76 0x1ad434c825101d6))) (q (q (w 0xe7e0ae817b02fa 0x214a1f5ca7d08b9 0x94403f83bb0bf6 0x1cfc1f5817d0d32) (w 0x1d0c21d837d06e2 0x2ec39d87350e7a 0x150c2a0853b006a 0x1fac476891a806b)) (q (w 0x1d9205dc37d100a 0xfe444e437182de 0x14ec54183970886 0x2ec44f43eb806a) (w 0x22943fa885087f3 0x1d4c3b289b70612 0x178c48e44458ece 0x22945358617055e)))) (q (q (q (w 0xedc396812d1372 0x1d6a234c37d07f2 0x126a234c4690abe 0x229418480e50c2a) (w 0x126e1be812d1372 0x250425883091215 0x11a6234849b0eb6 0x187c07288db1501)) (q (w 0xc241db894111f2 0x11a43ac8779025a 0x5bc2a084450a76 0xfac2a0841d088a) (w 0x5bc1fc4445806a 0x1df43af8781076e 0x150420e84450ed6 0x11161f5853b006a))) (q (q (w 0x19dc429833110a1 0xedc1fc80bb0c96 0x1cf43a183eb0e7e 0xd422287370e6a) (w 0x150c2a0853b083a 0x2ee0b186d2806b 0x296a198c1690d55 0x1fc44da43eb8612)) (q (w 0xfe64d980891066 0x11164e180eb0f21 0x2532234c5211139 0x5bc3a9449b8c22) (w 0x17643c689dc8967 0x141624c890689a3 0x2532064c0c90ca5 0x262a286c4b10a9a))))))) (q (q (q (q (q (q (w 0x1fd44a6450f85c2 0x58c198452190a2 0x14a652e87668663 0x21ca2a6c3b70eb5) (w 0x27743a9455586fa 0xf2c0bf845c8abf 0x5bc0b186d48797 0x173e12d823e8adf)) (q (w 0x43a2e8c25b091d 0x1112329c0d501e6 0x287c2b846918242 0x3d447b45718ef2) (w 0x126e24d81568dcb 0x1bf630988490aa9 0x2812387c3b70ef1 0x704243473b8372))) (q (q (w 0xdf4387435f86be 0x1daa387c3ab0752 0x7e40c745298a52 0x92c044822c8eaf) (w 0x64e0fe81928edb 0x19f20fec07f0d31 0xedc3d1894101ca 0x1fc12888228cfb)) (q (w 0x1e8e0b787248f23 0x1d943b388bb0d3d 0x5123d9c7530daa 0x1e3c4e047f18266) (w 0x20ce47f843a8feb 0xb2c49880f9031d 0xb341348840831f 0x20fe0df881f0596)))) (q (q (q (w 0x1a2a433c02b134d 0x1854345489f945a 0x1e0a46dc8b1114b 0x8f400348ed89ea) (w 0x241e03b80811203 0x1982485c4c10fa9 0x119448646618fde 0x5541b989be8fdf)) (q (w 0x24ae03f81589223 0x1eea498c1210eb9 0x1b7a2dbc24b0b6e 0x255c2db49979252) (w 0x1da22dbc0890496 0x1ee4495495788ba 0x22844488657055e 0x574353899304a2))) (q (q (w 0x5524d3c9750efe 0x178c3dc8339027e 0x12a44488657055e 0x1d7209fc3b709b2) (w 0xc642a849b9884a 0x47408d89ea8aa3 0xb3c0aa81590aca 0x7c4112411b855e)) (q (w 0x46c19b8301103a 0x14941ab8a3f00e6 0x12bc2a887830a46 0x1ee441787fd09a6) (w 0x189c310861f0bc6 0x93412789b91282 0x1da41db813f0486 0x269c0bc817f0dbe))))) (q (q (q (q (w 0x1c0c3a787730eea 0x25d43bf848302ba 0x124c24485350a26 0x2102039c2a50a72) (w 0x24ec43d82b1055e 0x1d0436f881d023e 0x4fe3e1875c8237 0x7c417f887f1195)) (q (w 0x46409f8741063e 0x4fe03f82a50d06 0xd841c583ed081d 0xea41d3879f08a2) (w 0x16543c685ff0c3a 0x1a9c528807f027e 0x1dcc0bd81790ed2 0x4fe0ae80ff0e9e))) (q (q (w 0x21b4269c53f0f05 0x1d74458877a8aa3 0x1fac29f87830a8a 0x1b7c08d85510bb2) (w 0xb8c0868a3f027e 0x5743ba8073059a 0x28da039c2a50906 0x28fc26087d50486)) (q (w 0x243414e82cd08ca 0x16dc3bf889d12ea 0x120c039871b0112 0x1ce0ae82a50eea) (w 0x264209fc8d30751 0x154644e8975053a 0x1d0403b8a0b0d4d 0xcec48e83a904a2)))) (q (q (q (w 0x189c30e85e3100a 0x234e211875c9083 0xb9451f884108a2 0xedc1ac8775059a) (w 0x15443bf85b7000e 0x264429a8549054a 0x21062a484050812 0xb8c08882a10a69)) (q (w 0x1dfa420c0731082 0x1f863f483370fc2 0xc2436f820b0e81 0x1fc2105c3010632) (w 0xc2436f874100d2 0x234c3f083010632 0xb8c172810b147e 0x1cc1528775059a))) (q (q (w 0x210407a80f30c36 0x82c50089328217 0x1b7c3a081f90266 0x82e18083190612) (w 0x25023f0c067028d 0x16dc003820b0c12 0x186c08589750efe 0xa9442080f501e6)) (q (w 0x22c12040f591a6 0x100c30d81f908fa 0xfcc326811b000e 0x1dfc1ab843b0b6e) (w 0x245c1a980330f62 0x116422e88650f4e 0x1dd42a480f50ed2 0x171c22e403380e6)))))) (q (q (q (q (q (w 0x23d207ac77508b2 0xcc3c1810b89be 0x10fc29f811a8417 0x1dd401987830416) (w 0x95429e87ee8417 0x28fc1ab84c90faa 0x1dd444e85250a46 0x240c20d45c7854a)) (q (w 0x17f43dc880902aa 0x4b41be891b0c06 0x23bc3a0875d06b2 0xb8c51f46098a7e) (w 0x120c3ba89590a6a 0x18243bd47ef854a 0x46c3f7853d0a46 0x171c3bf83b70a7e))) (q (q (w 0x1e0c07a87690906 0x46a304c0730066 0x14fc32688c10296 0x88c10e822106ae) (w 0x1c3048a410992 0x1cc2e3877f0b6e 0x120c5098a3f0416 0x1dd415280330f06)) (q (w 0xce01987830216 0x58c3b489970d4d 0x1dd4019816f02da 0x1ce3ba88328067) (w 0x17fc1fa878b0751 0x1dfc2ca889d1296 0x1a9c03f87911256 0x116422b817d075a)))) (q (q (q (w 0xb4c075877500e6 0x42e01986c502d2 0x1e0c3ae83190d21 0x42c08d86df0a7e) (w 0x42e01986c502d2 0x148c2068a310f05 0xd5c228879f113a 0x13944e18399075a)) (q (w 0x176430e848f0faa 0x1e342468243048e 0x28343bf88230d4e 0x1dd42db8089139a) (w 0x3ac381874f0ee6 0xcc362816905a6 0x235208dc10b0ed2 0x149c23282e70956))) (q (q (w 0xd5c44e89751136 0x96c3ea84e50732 0xcc3ba848d0ba2 0x82e152811b000e) (w 0x15a401c80d30209 0x10342f88579069e 0x1e7c04180870816 0x1e342c387df0f9a)) (q (w 0x3ac2ec85dd0bc2 0x93c1db816905a6 0x102c20685f08447 0xa440588844891f) (w 0x1f340838083010e 0x114c31387b90b12 0x1d02083c0eb0c46 0xa4618187830a7e))))) (q (q (q (q (w 0x247a264c34f0de2 0x103417385ef038e 0x1e7c14e838f0816 0x14e429884d71282) (w 0x1784244882f0fbe 0x5a419d88910bbe 0x13244e141c7876e 0x93c3818223091e)) (q (w 0xb4c0858769038e 0x1d3c15280330d8a 0x12dc27842238ee6 0x1e8225bc6f113b2) (w 0x201441788e5071a 0x13261db861d0c42 0xe2c1c7889311c9 0x18e424584c91282))) (q (q (w 0xa42264c3b70bee 0xd3c1db89c3096e 0x1c0c0b4824f0992 0x42c3b4877f038e) (w 0xa9401986c505a6 0x412148c7730e9e 0x21c2b480390162 0x161c3e681550106)) (q (w 0xa442ec85dd0f1a 0x103411184c90af2 0x93c0b480eb0e06 0xb4c0858769038e) (w 0x1d3c15280330d8a 0x270a01cc77f0ee6 0x114c08386270bc6 0x71c126824f0072)))) (q (q (q (w 0x24c105877f076e 0xb4c381874f0ee6 0x1da401986c502d2 0xb9a01cc2a50216) (w 0x25d439d8093853a 0x17fc1d48359113a 0x1e44495877f0b2a 0xe43538a5100fe)) (q (w 0x42c3b4811b000e 0xa9407582d302d2 0x16f201cc0330d8a 0x24f2058c37d03d2) (w 0x416246854512de 0x8bc1d481ad0909 0x1764083c79d100a 0x1a9c4e881730676))) (q (q (w 0x95412e83ad0e36 0x13043ea88a90486 0x216436288e308ca 0x1544166829d05c2) (w 0x1cbc29c889d0a0a 0x22a2085c48d0072 0x148c42c885f098a 0x42c492889d0a0a)) (q (w 0xe43978775091a 0x90c33180068217 0xce44e08337059a 0x72c14682d88237) (w 0x8bc19c833b041e 0x20bc2dd85d909aa 0x5ce12585950f1a 0x58c22c80730dbd)))))))) (q (q (q (q (q (q (q (w 0xc643ec41c782ba 0x210c03980e50dbe 0x116443287830f62 0x2243ba80f508ba) (w 0x71c085877f0496 0xc5416b856a81eb 0x82e3ec8823051a 0xd6433a80530f95)) (q (w 0x39c20489990ad2 0x22410580e501d2 0x12240b98a6280a7 0x1b14170817f0a72) (w 0x1dcc03986df00a6 0x22439787030e9e 0x17a4085877f0496 0x1ce07a81c70072))) (q (q (w 0x257423e80c30225 0x5fc29c84090086 0x1b144a780f705c2 0x1d3c3b986df00a6) (w 0x42c3bf824b0e06 0x1cbc49b89130bd2 0x115c07a81c70072 0x81c19c405380e6)) (q (w 0x178c3fc856b13ae 0x224432b82d505ae 0x30e2d6824b1142 0x201420483590171) (w 0x27342ec80e501ce 0x122429c82cd0676 0x5f436286a70186 0x115c1d6805302f6)))) (q (q (q (w 0x17a40e380f500e6 0x1c0c3a787730496 0x14e085877f0072 0x1ce3eb84df10b5) (w 0x1ee440f80e51255 0x22844488657059a 0x1a9c4c980730912 0x1dfc01c872f0eea)) (q (w 0x1ce02980070216 0x3e4129898d0a0d 0x207c33185350586 0x21fa05cc937037e) (w 0x8e430d818f01f2 0x30e01c872f12ca 0x2e412982db10b1 0x24dc061824300e6))) (q (q (w 0x1c0df87751226 0x1ce01c872f00a6 0x2e616d89630a69 0x198c05c825310b1) (w 0x1b1435382e10906 0x6fc039816902da 0xe43978053000e 0x1ce09f815880a7)) (q (w 0x20a2061c78d100a 0xfa430240f581f2 0x11441c784d68217 0x5ce1de861d0c96) (w 0x1142036c4c700d9 0x186a0c7c3af0842 0x40c229420b81f2 0x1e442be861d012a))))) (q (q (q (q (w 0x29442ca878d04a2 0x1dc04581590d4e 0x82a111c0530ed2 0xe4397820b81f6) (w 0x7e405c80e284bb 0x25d43bf8223102e 0x1da40b781bf0586 0x3dc362800f00a6)) (q (w 0xe439780e504ba 0x1e0c18c86de81c7 0x1cbc071881e8447 0x203c3e140e38072) (w 0x1dc1ac875d076e 0xb7c42c88e7080e 0x1da417086c502ee 0xaec2bb874100a6))) (q (q (w 0x1cbc07182db057a 0x13143ea425d8072 0x9743bf429184aa 0xb7c16d88590522) (w 0x97601c872f01c6 0xe4397820b0595 0xa4612886a68417 0x974105c1bf0415)) (q (w 0x97629f80390e5e 0x60c0b280e10dbd 0x1dc045805514a2 0xb8416d80530ed2) (w 0x3c01c872f01c6 0xe440b872e8577 0xb6402e82ba85b3 0x216412e81f30eba)))) (q (q (q (w 0x1cbc07182df05b6 0x47c0ab42bb8072 0x1e3440b8077062b 0xc9447486df0bb2) (w 0x14fc3a082bb0602 0x2164166825d03e6 0x1b140bb82df05b6 0xe439780e305c2)) (q (w 0x205a12ec0530ed2 0xb7c16d885903e6 0xaee01c872f01c6 0xcdc36f830101c1) (w 0x1da4362817710da 0x10344ef43bd80a6 0x114c22880e701d2 0x17843c687df1256))) (q (q (w 0x60c52883bd0bb2 0x22c02e80550d4e 0x1dcc00780470576 0xb6c16687030e9e) (w 0x38c17086c502ee 0x14c3b480390e5e 0x15a215dc25d0f06 0x10344ec83bd81ce)) (q (w 0x11440ab815900a2 0x23452883a708a6 0x1c0c3a78773002e 0x1dc029876902ee) (w 0x1f7c2ec88050f1a 0x1442b4408d8bc2 0x14622883a713b2 0xebc3bf88c70525)))))) (q (q (q (q (q (w 0x1441d68449076e 0x1c0c3a78773081a 0x38c17086c502ee 0x14c3b480390e5e) (w 0x168a028c25d0f06 0x1e7c22783b30a32 0x55c0ac80e900a2 0x21643a7877304a6)) (q (w 0x1da40bb82df05b6 0x20143c6807700a6 0x1f7c2ed87fd0bb2 0x23430d80af0bc2) (w 0xb84362825d0f06 0xaec01c872f01c6 0xb84362808d011e 0x1e0c01c872f01c6))) (q (q (w 0x267a028c2bb04ba 0xb411c408d84f2 0xc040f8808d0c36 0xcdc12186df0e82) (w 0x14419d886d123a 0xb7c16d8859059a 0x38c17086c502ee 0x14c3b480390e5e)) (q (w 0xb6415d825d0f06 0xbbc134820a805b 0xc2448e85d90b92 0xb40f181f10e82) (w 0xb3412e87830576 0x5dc16f82db10b2 0x1cbc07182e10d8a 0xb602987690072)))) (q (q (q (w 0x562028c1db13d1 0x258c299408d8bca 0x5bc3b440e385b6 0x22438d420b80a6) (w 0x102c1a6425d805a 0x11441c5840d0577 0x168a16cc3a708a6 0x107c3ae434d8072)) (q (w 0xaec227834d0bde 0x1dcc16c83b3075e 0x1b1402987690e9e 0x17fc01c872f01ee) (w 0x5643c6861d0b2a 0x82e10580e504ba 0x20420e9c01903a5 0x2cc02780210396))) (q (q (w 0x5640ab822f045a 0x97614687b90ff2 0x11215dc3ad0089 0x15a216cc3ad0486) (w 0x8b40598021009e 0x1e745068157045e 0x2162116c0890f1a 0x131449284650376)) (q (w 0x1544454848d097e 0x82c20280390e5e 0xce412e86028377 0xd642ec8a170676) (w 0x1d3c3b984090186 0x1c6c044820b0e06 0x1bc43f440c3805a 0x1dcc3ae84230bd2))))) (q (q (q (q (w 0x14c3b480390e06 0x1c6c1d680c3048e 0x183447681bb005a 0xeb406182490d4e) (w 0x1dd40dd802d0e36 0x22a410e80448377 0x7a449187848417 0xfa60ea8382869b)) (q (w 0x152c269440789aa 0x1da41db80c2890b 0x6ec3bf824b00a6 0xce2016c02d0e36) (w 0x30e2f1833b04ba 0x6ee2f187f91451 0x14c3b4816f0059 0x14e04e814e805b))) (q (q (w 0x265a04ec16d0d4d 0x5bc3b4877502c6 0x5a4362409d813a 0x7a4445409d813a) (w 0xedc22b876884bb 0x201c1d444b7875a 0x2702263c3b708a6 0x108c20a44c98632)) (q (w 0x13c60458a0a89bf 0x121a283c6fd1161 0xa6c29a4519837e 0xd6450b4533853e) (w 0x15e6308841a8a97 0xb9c41d81a712d5 0xb9417189b08b0f 0x121c1ac83aa8b13)))) (q (q (q (w 0x16b60be84588b47 0x259a2dbc7d7000d 0x11e442f45c78a5e 0x203434144799152) (w 0x20341d545d1874e 0x4b42bc87c28bbb 0x227427a84788bcb 0x17fc515845688f3)) (q (w 0x55c24d8595083a 0x221c2ac45f786fa 0x182627a894a8c0b 0x184652c89110e69) (w 0x2242222c1690889 0x13fc44146918496 0x996090826489ff 0x29e2252c4a50ab5))) (q (q (w 0x108c22746fd8fca 0x124624884e48f0b 0xf1e03883c70159 0x14e2272c0d5028d) (w 0x2212049c5310126 0x1b2a3c5c4b10f4a 0x1b2e12587bb0112 0xa0a3c8c4231281)) (q (w 0xf2c21c4283819e 0xedc22943cb93f6 0x10e421a84968f9b 0x1bf60bd86fc892f) (w 0x12923f2c6010d15 0xc7445f44a586fa 0x79442247e9863e 0x55c179804b0036))))))) (q (q (q (q (q (q (w 0x172c3458597117a 0x1fc2e847ef9106 0x1fc60b787668ba3 0x1de4501837d0ba1) (w 0x58c33448078d4a 0x203e0b186dc8cd3 0x204609881330c89 0x8e446a82191471)) (q (w 0x20142d148298536 0x11943ad85d906fa 0x5b42a2833b0ef2 0x1dc04582430d4a) (w 0xb3443182410472 0x168e0df81f9103e 0x218c2328847102d 0x207c16f8a3903e2))) (q (q (w 0x168c13c864504ea 0x9e63fd8545037e 0x168e16d82df1471 0xbfc408805d1309) (w 0x1dc4145882910ce 0x69c13c82bd057e 0x1912145c5a303e2 0x9e42d1c0f901f6)) (q (w 0xdf42ee892a8ee3 0x1d6c4b686a5137a 0x121c03b808b06b2 0x15143bc8465102e) (w 0x1dc40fc827901ca 0x55213cc28b120a 0x6fc13c428b8f1a 0x177634484a684f3)))) (q (q (q (w 0x1cfa344c1630db5 0x222a3b8c75b025a 0x8aa408c52b04de 0x12843a5422b8496) (w 0x55a250c33f0686 0xb3c168830513fa 0x228c40d87b901de 0x1592414c5ed1056)) (q (w 0x54c0d882f10606 0x22344f089fe9077 0x15cc357883b117a 0x12943ae483b8bda) (w 0x20c043883a9083 0xcec414830505a2 0x20a63d285d90672 0x73c15a82eb066d))) (q (q (w 0x17ec26b42eb8392 0x21160bc89448bf7 0x30a431c86f07a1 0x25c08848658112) (w 0x4c40a240978226 0x14e05080528227 0x10e2433c0890755 0x224003488591fe)) (q (w 0x224e459876a910f 0x1a0e12887950d05 0x20bc26c8a0312fd 0x24f424481590b2a) (w 0x198c4ba824304f2 0x22c3e4807701ca 0x1992454c2c1057a 0x9d4537823904aa))))) (q (q (q (q (w 0x281c4af89a49167 0xaf441688b30a6a 0x22c45482c103f2 0x15c62b8875a9153) (w 0x22ce0b781690d75 0x16b245fc24b10a5 0x3ec0c845ad8876 0x234e15e8974918f)) (q (w 0x23565038a6d1349 0x231c471c1f9102d 0x239429f88a891cb 0xfd41f248a9918e) (w 0x22a6454800687eb 0x117a472c0f70661 0x52c03580670f62 0x124c47281330876))) (q (q (w 0x231c13d853f0a72 0xaf40ae88d3105a 0x1ac07b88b280d7 0x1de424d875a80d7) (w 0x1d9424d875288bf 0x126e044845f0952 0x26a23d8c8d50a69 0x19f414b48d5857a)) (q (w 0x92c22f467d943e 0x10c4044867d0936 0x1ec222fc5390912 0x199422f813300d2) (w 0x234c463827511aa 0x1ac45482bd105a 0xce2034c5450a7e 0xeb42a5445f943a)))) (q (q (q (w 0x16542ff84570806 0x14d44c880e5141a 0x14d4503806b1152 0xaf413d827500d2) (w 0xfd429a40698a7e 0x1a617c806880d7 0x9d6506880d10cd 0x15bc3e481330fc1)) (q (w 0x25fc3b3427b82ba 0xdf433942bd9406 0x16643e1449b8eca 0x1b7404485708a97) (w 0xb8429c45718f02 0x1ec608c81468cfb 0xbc40b584f30ba5 0x16442e588090ffa))) (q (q (w 0x5ae21187c3025a 0x13ce45e87c10c49 0xb0e16180690591 0xca01cc52b0071) (w 0x14fc08240338a56 0x1e9e4e787a6820b 0x1022d9c1870b65 0x4f41fc404186a2)) (q (w 0xd461a8886287f3 0x8f21a6c2090699 0xf3402047c183f6 0xd461aa83508083) (w 0x1f4124879502ad 0x1e5612189e6879b 0x274a284c5090805 0x105620d84150232)))))) (q (q (q (q (q (w 0xb0a416c9b3131d 0x6fc0034863835a 0x26dc09685d09153 0xe4c1c248c78ea6) (w 0xe4e463869e870b 0x3ee07d80f90339 0x1c8a20bc3d7082d 0x53a463c6b901d6)) (q (w 0x15e09d813700ae 0x1c7209bc21f0291 0x1a10fc71903ba 0x1a3434e471d9416) (w 0x1d6a469c6990d52 0x4b44c04807900e 0x239623e853891ab 0x239e4da8a5702ad))) (q (q (w 0x4ea1bcc3790f6d 0xe4c39b405d80ba 0x3c047413b8eca 0x7c412043938016) (w 0x1ede03b8089000e 0x1292476c9610ebd 0x240e3a987650a52 0x224e3c088ed1125)) (q (w 0x24160ae814b0add 0x55a24dc49b0ea5 0x213c3e549118b2e 0x280c469491f8112) (w 0x3cc06848d38d3e 0x1b3c18c874281a3 0xa6444748199032 0x15402e814c8533)))) (q (q (q (w 0x15e02b814880ab 0x66c1a782d70675 0x223e20785ef0be2 0x1e0a4a2c3b709b1) (w 0xedc39f494f932a 0x114c1d989d892bb 0x8342b2444f889e 0xcdc0e785530e02)) (q (w 0x8142d944538672 0xbbe17882ef009e 0x235a089c0d50225 0x133a46bc0f705c2) (w 0xc9a267c53d1132 0xa6c29f82670b5a 0x77423a852f0ab2 0x11d41e28266864f))) (q (q (w 0xc9c4d0845703ba 0x124c24684750872 0x1cd42958828864f 0x1d143aa875d0e46) (w 0x1fc2c245ad8de6 0x161601989f50a96 0x1b3434b88bb0e55 0x1fc35348998e5a)) (q (w 0xcc09685850a96 0x16140fe88e68b0b 0x226401985ed0f72 0xb844b640338b5a) (w 0x57412181810066 0x1f5a0fec0a104c6 0x69c23281bf0b8e 0xfd449a458584c6))))) (q (q (q (q (w 0x24c52a82410726 0x6840fe817b0b0a 0x28413183550426 0x14ec2ac84590a7e) (w 0x86410e853d08ae 0x6a41ba80c483fb 0xb9c0bd8032818b 0x6840d382430a72)) (q (w 0x57429e853b0a7e 0x7f406284590142 0x86410e855908ae 0xcc3eb82628067) (w 0x11942ac81fd018a 0x1164050853b0a7a 0xce10c821d08ae 0xcc4a584dd0d01))) (q (q (w 0x10e2019c4570352 0x6a429d88ef06ba 0x2532019c033086a 0x26cc52b40c5914a) (w 0x7f603083a08353 0x1a5a109c16d0d05 0x28cc391426382da 0x1a940b680c285cf)) (q (w 0x1bfc3b7874d109e 0xcd619a84d686eb 0x135a21ac3bb116d 0xd842f844dd8496) (w 0x1f541cc80448b0b 0xea41b0844c8b5b 0x1ea42ff87df02a2 0x5461d9855b0d16)))) (q (q (q (w 0x1eb2226c16d0d49 0x106a0bac3b902ea 0x1ed426c45c7825a 0x1a0e03e80c28d03) (w 0x1a0a3dac74f0d4e 0x1f435246838492 0xb2c0f0898c914b 0x17b20f0c4750592)) (q (w 0x1e3c1b942c98d06 0x5f44f24475923a 0x8941ce814a8f1f 0x92c225407580ea) (w 0x273c421845c844b 0x210c0b186d88897 0x15bc0e8815d08ba 0x3dc22581d08db3))) (w 0x22de198856f02ba 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34458333872108710631170080),(2,3874194599633979097127),(3,1425454),(4,101716973510795),(6,1026919682631073959),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(18,127242025229758921382625287),(20,940939013525403965817992208413),(22,16241320050),(25,139103321858221),(26,1990877),(28,16241319991),(32,8892249488366194991249),(34,16174940336),(36,13289054361),(40,8929061901823307538601),(41,66498631664601462463430801),(42,544750443661985150461935739019),(43,66497856892333821558685842),(44,6494024117452704669832),(46,102264984453263),(52,102816619585687),(53,133055068438674),(54,72845898136035275971076235),(57,1504359511073488910),(58,507612242114560930430376452250),(70,1771099123350495215630),(73,127555564011672),(75,6789090952341408063631),(78,16241279009),(83,7017998479299053705291418459914246),(88,32342123342433154566053902),(92,12282405030),(93,10469720097),(94,127242468005662085500534803),(96,4787193422950786419182440184782988),(97,1072086299601816100144589045774),(98,531483586076565530),(100,102266997989527),(104,7748434236364347834515),(107,64383048328715367900954771),(112,465519862336850895076083253388),(113,132503433552038),(120,14462490561363849658374),(122,14295687315),(125,100616925012106),(126,6826115050925536198790),(130,16174768297),(131,15238055483981326311438),(133,34458075608697675058839570),(137,56826413324833400894414988),(141,1441252493656293408),(151,1825580289944514897476308764278790),(154,8412526040113757782171),(155,623988277582909994478114914452),(156,3023135),(157,70730425426549530570653728),(159,183623810736142),(168,531478088518279195),(175,123709890822301),(178,436899197002948622),(181,309519770017737200168606105614),(184,16308953269),(185,15200626076826045120544),(186,531478088249450513),(196,1666396741031313443),(198,91819019944070),(199,1585320401255899168),(200,842273747645841542),(201,8670992132375961755799),(205,14905419600110310195234),(206,95117554827398),(207,99515601338502),(210,4169450606599229636640),(212,12483526683),(213,23757471843),(215,20771581006080498721295233621917253666),(216,14351864157160289263626),(217,1324083581899038726),(218,1324087979945549830),(221,130872972157180921396854798),(226,1288079525166833686),(227,133056007389217),(232,10470162465),(233,16616688727486171559200523809223426057),(240,8597025012095827361942),(246,10994736874783114616842),(247,10994736881380184383498),(254,71334740861516985543000203),(256,8744810635517526139046),(261,16174940333),(265,62126433714193),(271,124256559382697),(273,1135040157474242621),(274,34155991763778153507840032),(277,1360149213027319846),(278,124836680609126723541549088),(302,4353913518994531672090),(304,833263249520951440),(305,100065222246433),(306,1288079524898250777),(313,8633913992795529773222),(314,333304858486767638),(316,1080966727188471920),(317,8265132239754171080737),(319,1094477525801844870),(320,138548129792015),(321,1089987120515678387),(322,1135041812513849524),(325,227051298832406),(327,289712427748052568062283882530),(328,1089950282312196145),(329,63140865383266934065693321275441217602),(331,123155772080155),(332,1482931),(349,16174678097),(350,131956428898385),(353,102816686727334),(354,102816686727315),(355,4169216388078565064718),(356,35667001324709718775824401),(364,16173899825),(366,6752269527285920612497),(371,102266795638811),(373,6491138631658380113590736675741728),(375,52174349017582079009859655311515041832),(378,11585037213481465954351),(389,132506251952273),(390,503638508470532683601980978314540155732002),(394,1288061931168702478),(403,9335115478917298135212),(408,10470228001),(410,4169450593402606780464),(421,100957481266341228285886534),(422,7383589410300383433029353218596896),(423,15089945614031377539106),(424,131955691233437),(425,138554707157193),(429,179225227747334),(431,15168036999),(435,1657522582549143597),(440,128657893703713),(441,1288079525166710806),(442,15975961310915394396174),(444,39216931959250222094769221038484062344),(449,3874140543242431954978),(450,15705186507),(452,4353868500592255827994),(457,9866182799),(463,68008940267284170283630647),(478,123615100178949695544049670),(479,111234162421339913628229664),(481,35365286459720864111280180),(482,1026944424327389329),(483,72845344589573134576918664),(484,16242057417),(485,1139536065151049873),(486,270241818313179153),(489,123159598211216),(492,16308953235),(494,1522279351851835410),(500,3874140545991747928098),(501,114856808354456190638047291),(506,134706416476306),(508,4612167936026263945245),(509,531486884946968608),(515,7464206541236346929430086851854370),(519,30226429389155004641198104),(522,856711332602670283501880361034),(523,1558361475721682970),(536,138553498763357),(538,202317723697169),(540,1139536065151606984),(541,1026944424931295389),(543,1139536064882999453),(544,1085495067505270953),(546,32989040033817),(549,123705796771985),(550,131951059927073),(551,1010265462141132823407404531744),(553,7870515857365382719099762496520224),(557,104584406236087860459028513),(559,96723363809133163582980128),(560,16309379273),(561,23757406307),(562,16242262243),(564,16309428405),(569,124806650757288),(570,4612095878432829997078),(571,1135039612953796816),(572,139104396083425),(577,1384601),(578,8929066367485219676221),(581,197919140020264),(583,123314123386405014953541657),(584,132505111232681),(587,9335137994166656278704),(589,70730425021190375439810574),(592,199027308986435),(593,4612217505313006043178),(594,531484136839012394),(596,4169432588352093552672),(601,15033122849),(603,1089992063754051665),(604,14905473674646081077292),(605,307042076882487431396084695084),(606,7383693401798483610300883088785451),(611,4169401058205423108110),(612,11806479219253095694365),(613,76171182140358783877128334),(614,1135039063399415980),(615,1139542663026712748),(616,1445705512124801056),(617,133053457334386),(622,1657386792527724591),(623,12765709902292852555850),(624,16175112368),(626,66496823744058005826723980),(627,16980050101),(630,37783322706010695080042525),(632,842269349196734603),(633,55617339742061665070612506),(634,16980517077),(637,531488535422451794),(639,531488535422320690),(642,16174735529),(643,4612194984015730270237),(644,134706483716294),(645,134704335896755),(646,37783212016547850265255962),(647,12282380441),(652,124258102993071),(653,1360184397399375886),(654,16980517033),(656,37783101309053563839152154),(660,9298240005718076661856),(662,213862998491190),(665,1548469),(677,531474787768467470),(678,131947905630289),(680,138554707419347),(682,13356005721448725102683),(683,134706416558269),(685,3473526),(686,14351864145614343323654),(687,10552546469258912456736),(688,14499438098204019736582),(689,96768164479022),(690,14315123789751604543522),(691,14942159955973048975366),(692,15089733908562725388294),(693,15089887040847405711394),(694,2547999),(695,15033663521),(696,76171182126805100819505184),(697,3547451),(698,531457745338318874),(699,8929174493463661822102),(700,1292583126337929242),(702,3481873),(703,3514641),(704,3547409),(705,14647165183078376472610),(706,123314123350373469155549250),(707,42041784868923204807590530775948525720),(708,1026922431410167961),(709,2515266397298923014271456770277404),(710,3416349),(711,34155991687194967395319822),(715,3514655),(716,2351222),(717,11843863570073084321824),(718,14499591248083033849922),(719,37783101309056310470631456),(720,215512265932854),(721,1080964526017429616),(722,16980533432),(723,10884029392041627942946),(724,12322934006826255736902),(726,16174915760),(727,11031603344631304355874),(728,3219755),(729,262473513392659557448776220682),(731,127558516924462),(733,3481903),(734,2951812344557387202574),(735,684627416971264024),(736,1441220604195176496),(737,3121439),(738,3547447),(739,1558295504352788539),(740,3383611),(741,3416379),(742,32644945066126123295170586),(743,1085463728604979342),(744,360328654267564049),(745,14020088509750865256508),(746,3350845),(747,80273610948675),(750,531483586479079466),(753,3547457),(754,3357676757270472687630),(755,247615514018863101733507317766),(756,224308358955062),(757,1058448728514674830),(758,3539062),(759,14942313105852063088706),(760,15052993570294320398402),(761,3187015),(762,15168250022),(763,8301516768359353630734),(764,3219787),(765,4169450593403546238990),(767,3481935),(768,3514703),(770,9335151512112028328124),(772,1139543212178546908),(774,1085492868750647441),(775,4612095878432829997073),(776,1288131758478589974),(778,3514715),(781,1089951383434608754),(785,3579064711049474424854),(786,531457745338384410),(788,3219811),(789,3285347),(790,3285357),(792,34458038611599794282512390),(793,1080963972637270070),(797,3383659),(798,3416427),(799,2974043),(802,1080944184179867760),(803,6863017558368784269427),(804,11585118278274758623261),(806,14295441555),(808,111829992263922432835280951),(809,720662262310920328),(810,1999017),(812,11437499272096421175334),(813,3449203),(816,11621863147636018077725),(817,101167352119471),(818,1026919683100868776),(819,13288923274),(820,175925820325917),(821,531455545509675025),(822,4612217505313005895728),(823,4169450593402606714912),(824,124256626532487),(825,360328654267564046),(826,333304857480085518),(828,3121270),(829,9298244509318241714380),(830,15570755737),(832,531486885416665136),(833,130869909619361766283935761),(834,563014832392863836),(835,3440758),(836,128653330300961),(837,3506294),(838,37782510941179011878223904),(840,4169432579003828789280),(842,37783101309046964621672465),(855,2028404386284037923462673126735878),(869,508937547372904480),(876,10470211617),(881,15089733922307694616582),(882,1253511),(884,819735405792378934),(886,837749804301860922),(888,15089999657227509891106),(890,80273610948698),(892,1008886590141939808),(894,1085492869622636697),(896,14020966716625668972576),(898,16309428437),(901,14315123789751940145186),(903,100954161428872561898864654),(904,14942272563556993163270),(905,1026944424058880157),(906,14905419600110645796898),(907,819754099772031030),(908,127558516859049),(910,842268247806033966),(925,13288988841),(939,842269349062525062),(945,1008905284121591904),(950,166033839480874),(952,131953878499355),(962,12987070831177367224352),(963,1288079523354746894),(964,1504264404458881094),(965,4612217506962676211772),(966,3383583),(967,125359426347153),(968,12987070839973862924320),(969,2842945),(970,96218407903247),(971,175934544412704),(972,157783677075488),(973,1008908577555570715),(974,3383599),(975,193520556769360),(976,1657386792527921249),(977,123157516566561),(978,3383414),(979,138554707345629),(980,531478088518336544),(981,4612217496515839197216),(982,531478088249901088),(983,2213875027614258954266),(984,8117288054694178029595),(985,8855491120849161945184),(986,8782882564885723231784021220671520),(987,102815948390415),(988,3547423),(989,1441214006924009504),(990,2482463),(991,1080949679992578107),(992,1058448728581857422),(993,1288079525166710798),(994,1288082825849298958),(995,11142315338119512449038),(996,15033565217),(997,1771099123350495248398),(998,1585329197751664672),(999,2629947),(1000,4612122900030594367530),(1001,1139543212648366288),(1002,16175169712),(1003,127558516924591),(1004,270242368068960270),(1005,3121505),(1006,98416425255046),(1007,3514721),(1008,66496823744058005491163275),(1009,1445708812874547232),(1010,2744438),(1011,1292586425543950368),(1012,68915745429563624255717533),(1013,3383643),(1014,2892123),(1015,1315889624183037661928897412690298010691911698),(1016,131956428636193),(1017,707150362641645626),(1018,1292595219489218592),(1019,96218407903275),(1020,3547439),(1021,100617260753046),(1022,3416445),(1023,14315123807345938333762),(1024,842269899086766219),(1025,2213825487468333629454),(1026,3383631),(1027,72544182901684172054855706),(1028,3416411),(1029,16980533480),(1030,2744607),(1031,131951865233441),(1032,517946396431958042),(1033,37783101295536165739692064),(1034,127556637876399),(1035,100617059385486),(1036,138550948626493),(1037,64875212963872),(1038,1089973374874959933),(1039,101167352111254),(1040,1135035759427665981),(1041,252227969559478286),(1042,1771099121151471960078),(1043,788210208669253766),(1044,292184074852076070953027911712),(1045,64873333702670),(1046,102265050603547),(1047,3481969),(1048,623994626140594960057253593254),(1049,1089996469250531485),(1050,1441182670238515217),(1051,2066251534878657216526),(1052,11806425144171730042905),(1053,1315880090627402904314868109240904208389062662),(1054,1135037413930401964),(1055,55314813283368016499965978),(1056,8928755619110864117802),(1057,8412728722437417648273),(1058,7416298266895443984529),(1059,15167774855),(1060,3481963),(1061,103915594293390),(1062,131953073455153),(1063,131951059410991),(1064,14020088508102268911676),(1065,13577366650333239574576),(1066,1507433),(1067,1080963428250878096),(1068,1089970077414260850),(1069,76171255940844782649876624),(1070,860217),(1071,1085492869623087313),(1072,138554707345620),(1073,102816686727207),(1074,130869909619362316912181280),(1075,183623408468015),(1076,531475339672174618),(1077,531483586076565586),(1078,1441220603993653277),(1079,131956496572573),(1080,9003002016999626956948),(1081,13356005721448725102666),(1082,1558304301117038621),(1083,8412526041763226640530),(1084,3579064711049474424846),(1085,1288061931168702486),(1086,12765709902292852490266),(1087,12013715603),(1088,61057026490673648194666635),(1089,3407990),(1090,1139543761934360797),(1091,1425423),(1092,4612217496515839131680),(1093,531457194978525210),(1094,531455546046693398),(1095,3568273056011903256594272626056593476266770464),(1096,4169432579003828797472),(1097,100954604177827254164750350),(1098,16175087782),(1099,1657386792527863855),(1100,72544183072845150305345590),(1101,1085491769305907352),(1102,1999089),(1103,531474785956503566),(1104,202317723664401),(1105,64874944528416),(1106,1080943082922696719),(1107,64874340417558),(1108,12282290222),(1109,183631797157902),(1110,1080966175620202523),(1111,360326455244308497),(1112,1558314197728321565),(1113,15033630753),(1114,32342123247851515010088977),(1115,12282200097),(1116,1139514620849135674),(1117,508965587872096273),(1118,64873333735446),(1119,13577366650333239574575),(1120,792729753094414482),(1121,4612208486017445355549),(1122,64875213029408),(1123,100065759412247),(1124,1558314196654506013),(1125,56826413423925238221193362),(1126,270246766115504150),(1127,9298244509318241452204),(1128,114852565067372739238002739),(1129,623994323613987630020269703184),(1130,1558304301049856059),(1131,15637864601),(1132,13577366650333239771216),(1133,563014831788744733),(1134,8891893643513163939857),(1135,544757697290793403921059741836),(1136,15167963207),(1137,842273747377438859),(1138,13356171431),(1139,1288131758478589966),(1140,1441205211099496473),(1141,680007),(1142,138554169589835),(1143,16242081990),(1144,277331515939561726010775109666),(1145,16175087817),(1146,1851593),(1147,1228935),(1148,3579082725447983906838),(1149,563014828567167008),(1150,1657393389933232205),(1151,1982665),(1152,96768432914478),(1153,76171182126842484617904170),(1154,8265132240304329556001),(1155,96768431890447),(1156,226511810953248),(1157,132506923172013),(1158,1085491767225467048),(1159,8929061901822569136274),(1160,235847391854606),(1161,1499271),(1162,8892375604000980631728),(1163,1135040163179430109),(1164,8264979100320718872634),(1165,1504261105521393734),(1166,1441220604195176480),(1167,8855085699568268214298),(1168,1499289),(1169,1441220604195110944),(1170,139103791669429),(1171,127558517072046),(1172,1026944420635943057),(1173,157232310435857),(1174,1504261105521393678),(1175,842273746773524627),(1176,133048557608987),(1177,56826413423925238221193367),(1178,115460935975058),(1179,1499305),(1180,1139540463667871925),(1181,86744818152687603084951578),(1182,15570788518),(1183,96768768532615),(1184,1585329197751697440),(1185,5132014178744612506526785484234889),(1186,1657386792259428400),(1187,16174784685),(1188,15638225106),(1189,1085492869623152852),(1191,1135040157474242653),(1192,4612217505313005633553),(1193,102816619479187),(1194,15168037033),(1195,1089985469771300960),(1196,9335151509361906786461),(1197,531478086035046425),(1198,1080966171660525626),(1202,96768768655499),(1204,15101296721),(1208,6789217058629136621704),(1209,531457194844225565),(1210,1974456),(1211,8929061902373466046639),(1212,101167352135855),(1213,1080987619922960528),(1214,82209907429036952849022983),(1217,1630361895557619754),(1219,792729752825946256),(1220,1058442681200779430),(1221,101167352135833),(1222,8412557571359201657000),(1224,1135041812513841332),(1225,1089950282312196177),(1229,123615100178949695544115210),(1230,1085463728873414798),(1232,16980287672),(1233,4612217505309784399904),(1237,11437499272096421175318),(1238,124806986391724),(1239,810742502202212376),(1240,1026919682631098536),(1241,10469466139),(1245,1085491767225417775),(1248,1441214007192444960),(1249,175925887426585),(1250,197919140020263),(1251,94018513068170),(1252,216198623187435542),(1253,5111721881337825933207185560600721),(1255,229),(1258,10551947470166701637649),(1260,123315045737123898500644930),(1261,1324083581899038743),(1262,1288079525166833696),(1264,14351864159359312551942),(1265,9298244509318241452203),(1266,1026944420837302417),(1268,8929061902373466005673),(1271,37782510941179011878092822),(1272,139104396075184),(1273,16174620825),(1274,517946946456313882),(1275,64873333735441),(1276,16174129233),(1277,123709823328401),(1284,64873333702673),(1286,157233317150742),(1287,531486882463604768),(1288,16376045721),(1289,16980025497),(1290,163424406938721689829441093638),(1291,183623811121199),(1292,12765709907790813421594),(1293,1134986277444886544),(1294,1135039057962598461),(1295,131951865233435),(1296,4612167953617443332110),(1297,531474787768467478),(1298,1974329),(1299,4612217493215156494368),(1303,1558327940617035802),(1306,66498483964537087903039633),(1309,139104395854029),(1310,1026919682966642856),(1311,73148424621736776397291639),(1314,10552672619530864033806),(1315,98967590600794),(1316,16980041909),(1318,138550948364315),(1319,1090003058870198353),(1320,1089950282312065105),(1321,10552618576334530281486),(1325,114856808354456190638047292),(1328,837755300987248698),(1331,1080949682677350433),(1332,1414199006430904349),(1333,531475339671765018),(1337,13577884602226021564470),(1338,9298244509317838848174),(1340,1026944423521681565),(1341,12766281934764289785882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215a4a6c24b1145 0x115c15e41a38346 0x9443514857875a 0xdbc28488f28d47) (w 0xd5c230867b06ae 0x16b4382889d1016 0x2252230c48d09c2 0x29d2270c00d08e6)) (q (w 0x150427082550a06 0x11a440589cf03b6 0x11842468975113a 0x140e295802d054a) (w 0x1442284c3091275 0x147c20285350192 0x110429c40c987be 0x3ac1b944418932))) (q (q (w 0x1e0412886a88933 0x322288c91d0676 0x13ea064c3df1292 0x179c317851508c6) (w 0xdfe1bf837d0ace 0x1bea01bc03712f9 0x118e0c3818b1306 0x1162062c0c50ec9)) (q (w 0x1fc49644fb887a 0x13ec0be86a71326 0x1d74016868b0c02 0x94433645e78efe) (w 0x279422e86a7075a 0xa4233dc02d0eea 0xb440d429182fa 0x23ce01685ec9017)))) (q (q (q (w 0x1eb249dc42309a5 0x15ac2f7848f0766 0x91412383030e2a 0xb4c0bb895b118a) (w 0x107c210893b0e82 0x1c6c3b9874f0e06 0xb644ad45ef805a 0xb4c4a6877f0f52)) (q (w 0x1b140bb802d0e36 0xb663ae86c50bde 0x81c3a088630455 0x17640b9888f060a) (w 0x1e9416682d50b76 0x92c4a68a0f0ab6 0xb43b9874f0e06 0x103420581770e36))) (q (q (w 0x1e14378848e8bdf 0x1314271478582ee 0x148c20e860490c7 0x218c1d6860d0f52) (w 0x91c18087850f06 0xcec47488590486 0x1c0c16682db05be 0x1c6c3ba87730e9e)) (q (w 0x176434587df02ee 0x63c4ba802d0f4a 0x5dc016868b0fbe 0x1b143ae82d90e5e) (w 0x1dfc2f783fa8c0b 0xb416c872f0c0a 0x25d216cc6c502ee 0x15fc04a426184c2))))) (q (q (q (q (w 0x5d4335868b0206 0x2041dc824902ee 0xb64353871b005a 0xc4446240818d8a) (w 0x4742ae870b05aa 0x39c074878f0dbe 0x22445380c302ae 0x1a9c3dc802d0eea)) (q (w 0x1c0c3a787730d06 0x2043b4816911e6 0x88a040c71b0d8a 0x2043ba83cb1252) (w 0x1dcc381881b0f6a 0x71c01685ed0e36 0x1a9c0bf830a8207 0x40c12582490efe))) (q (q (w 0x106a081c0810e36 0x17b208ec8bd016e 0x1d3c381824b10ca 0x27438d802d0ee6) (w 0x1854093811c82eb 0xc04462411d8d16 0x5260888149059a 0xbc037804110b1)) (q (w 0xf1c05580ad06ae 0xee0bc87750076 0x216403a814300d9 0x18401f803d06ae) (w 0x19c05480ad00be 0x36c306803b0c36 0x5e43ba80d501ba 0x272c1f385f08077)))) (q (q (q (w 0x1e0c18083af0de2 0x10fc46287a902a2 0x4440a482cd083a 0x1dd40bc803b108a) (w 0x5d43bf87690102 0x91c12188a701ca 0x1c0c2f6874f0186 0x2240ab81190ee6)) (q (w 0x165c081809d0e36 0x1b7a01dc02d0d16 0x2240ab803b1262 0x1c6c016868b0b2e) (w 0x4ac0e9403b813a 0x25438083170166 0x20d419c815902ae 0x178c3dc85810ffa))) (q (q (w 0x108c22886270c3e 0x1a9a020c07d0492 0x1d3c381803b0592 0x27438d802d0ee6) (w 0x22f417682b68077 0x1b62f685c501d6 0xbfa03ac1191179 0x121419c407d8f2e)) (q (w 0x90c4a083b709ae 0x1dc4ce88010efe 0x1a9c2ec861d0c96 0xb450487a51056) (w 0xec0fc80e5013a 0xc43ee807c8103 0x1dc11e82410486 0x22f441585d90232)))))) (q (q (q (q (q (w 0x39401d802d0f4a 0x63c085886a80fb 0x22243d5842306ca 0x18743bd87730eba) (w 0x2bc04e802d0f4a 0x2ae26980810c36 0x29444a0825b0efd 0x187404e803b0f52)) (q (w 0x1772081c02d0f4a 0x1c44208862f0356 0x1dec3a787030eba 0x24fc45e8103005a) (w 0xec01680ab002e 0x20403e81e301ca 0x1d200bc545013a 0x1d6072809d005a))) (q (q (w 0x2004040c92b0d4d 0xae439740ab8076 0x39401682690582 0xc0440d4103835a) (w 0x1dc120810305fe 0x171405582431056 0xb434585ed0b2e 0x1d401d81f901ca)) (q (w 0x27403e4075813a 0x1ec318407d80ea 0xf3c49686a700f2 0x1e63a78703075a) (w 0x1e4271825b0101 0x129425784b10efe 0x39404e803b1306 0x1d430d80af0ef6)))) (q (q (q (w 0x1d743c1807d03c6 0x212434586010b2e 0x5c3b4853f0ab6 0x25c203ac02d0a8a) (w 0x1cbc16986c502f6 0x19ea03cc2cd0586 0x964362877f02f6 0x1e4397885905a6)) (q (w 0xc6416686df0586 0x90c0f8881b1146 0xec016893f0482 0x1dec00b8769013a) (w 0xac01380310a8a 0x5e29f878300ea 0xb411e81e30ae9 0x1e0c08f830f0076))) (q (q (w 0x202a013c7410dbe 0x5740138243061e 0x9e3a086df0f06 0x9c03b85990629) (w 0x1d0436f815d005a 0xae17182a2804f 0xc601683090ae9 0xaa03ac9790e5d)) (q (w 0xb4c362852501b6 0x207445182cd00ea 0x90c12a825910b2 0xb4180803b05d2) (w 0xb4420402b84d2 0x1f5425f877b095e 0x1e0c44585750056 0x1fea015c02d0062))))) (q (q (q (q (w 0x4742b44031852a 0xdf44968083010e 0x246c2c2855b0bfe 0x1e0a03ac55b0bfe) (w 0xb43d484230a7a 0x1c0c03a4079813a 0x1eb41f687730e9e 0x27401687a90842)) (q (w 0x123a03ac0790ef6 0x1d43ae4079877a 0x1ee24689e280eb 0x1d401d825b14a1) (w 0x12c42a2877a80fb 0x1d3c3bf81730526 0x248c3a086770ee6 0xb43d285d90f06))) (q (q (w 0x1d42248365013a 0x144c25786848103 0xeb403e853509c6 0x27401688a3059a) (w 0x1e0c04080750892 0x1f43d5875c80fb 0x1f604e802d0f06 0x25da040c8290e5d)) (q (w 0x228c166803b1492 0x20404e802d00fa 0x1dcc3a787030e82 0x1f2040c09d005a) (w 0x1d203ec0810a7e 0x1d452782430576 0x6fc497407580fa 0x227414e897480fb)))) (q (q (q (w 0x96412a88590103 0xb447d40ab8076 0x1d043c18243013a 0x42e1da84068207) (w 0x12c43258313062e 0x1e9440d88a30cda 0x27401687030ef6 0x1e0c3bf82430a8a)) (q (w 0xc9a081c0ab0206 0x1a9a08ec033099e 0x116422b80a11176 0x47423f835d0872) (w 0x1dec3ae85e70dbe 0x1dfc081853d08ca 0x1d43b487750156 0x40e3f2891a8157))) (q (q (w 0x268208ec02d096e 0x100c47780cb01fa 0x4741ac85190812 0x1d7423286710ef6) (w 0x23fc21c84590efe 0xec29e80ab0eea 0x1b7a07ec0750ed2 0x21dc01583230246)) (q (w 0x27401d877503c6 0xac48385e48057 0xf5c06583f50ab2 0x121c204840309b6) (w 0x1d04232809d08fe 0x14f43bd837d0a7e 0x115c1e786a70eba 0x3f43ba80ab092e))))))) (q (q (q (q (q (q (w 0x40a015c0750ed2 0x115c1d6802b06b2 0x1d7429e877b005a 0x1d43b480ab092e) (w 0xea2015c0fd0eea 0x85c1ac85ff120e 0x119441e847f0ab6 0xee01580ab005a)) (q (w 0x15143a088dd0eb9 0x1a9c0158783013a 0x1d43b48457079e 0xd5426d803a8197) (w 0xf3c35383ad1296 0x1d43b4877508ae 0x245c05587d50196 0x184201dc02b0eea))) (q (q (w 0x1a2c421859701ca 0x151447f843b07aa 0xb43ba839708aa 0xec03a8769013a) (w 0x2ac03a89568157 0x9c47f87128197 0x1da43ba85450196 0x2ae055802b00ea)) (q (w 0x5c3ae8121145d 0x20cc36f830f0e82 0x220c30a87fd10a2 0x1074055877b0d16) (w 0x1d43b4802d0eea 0xec3bf802b0f06 0x1dec1eb886a8157 0x9c00b8545080a)))) (q (q (q (w 0x1d43b4802d08b2 0xac4a7875d0156 0xeb41488852802f 0x1d43b484570cf6) (w 0x1e0c016855b105e 0x2ac01d877f0056 0xa4422c4027802e 0x1dec2a2874111f6)) (q (w 0x1da404e802d004e 0x1dfc015878300ea 0x5e00b80ab0076 0x24aa013c9470651) (w 0x1e3c347402b82ce 0x115c01a8916805b 0x9a44bc403b8d7e 0x183c2a286b480eb))) (q (q (w 0x1b1c01d83cf0d1e 0x1aca04ec45902ba 0x40c44a852b057e 0xd6404e86c108ca) (w 0x154416684050806 0xeb435f8975122e 0x1c1435c80170076 0xee35f803b10be)) (q (w 0x10e4304409d8a76 0x27401d86bf11fe 0x1e3c08f86aa8077 0x94434784f3013b) (w 0xec36186bf0672 0x136421e89688157 0x1b0c183832d0d56 0x2744fa40cb8076))))) (q (q (q (q (w 0x2ac12886b30d1e 0x14e424480cb0672 0xec36186bf059a 0x2763d2864b0bb2) (w 0x228c35582510059 0xec36186bf0cd2 0xb63d285d9013a 0xb40ae84fb0661)) (q (w 0x20cc22c402d802e 0x27635f815d0662 0x32e128816d11f5 0xb344fa80ab0d65) (w 0x1aac1988669023e 0x1764065868f0f1e 0xb436383090f4a 0x5c01d86c30d7e))) (q (q (w 0x12c1388a14805b 0x29a4055c2f30036 0x32e08f887b062a 0xeb4409848910b5) (w 0x20cc347845704a2 0x172406586ab0f1e 0xc2408d85d90f1a 0x1afc35b86ad0d8e)) (q (w 0x14ac359803b0d86 0x32e00b802d013a 0x1f5c35888b50d71 0x1b0c12884d90912) (w 0xb3433140fd8076 0x178c341833b000e 0x1b0423280fd0cae 0x115c29e8251075a)))) (q (q (q (w 0x1ab43c7843d0d1e 0x1b0c35f86bd0d6e 0x26bc019809d0076 0xbc2019c9371492) (w 0x172443d83150156 0x47c08d85d90f1a 0x32c01986ab060e 0xb429586b3013a)) (q (w 0xec36186b70d5a 0x1a3a016c6b5002e 0x574198816d13ca 0x183c35c40338d7e) (w 0x147c16683c50d1e 0xcc35f85310a72 0x27622b86b5005a 0x204c1e282510d1d))) (q (q (w 0xeb404e84890192 0x14ec363803508ae 0xb401986b50d7e 0x1b02016c03b0d86) (w 0x1b0c29080338a8a 0x1ae420e802d0076 0x20cc355409d8d8e 0x27435f86b90242)) (q (w 0xd4419409d806a 0x1b1c04e83190d56 0x1afc442409d8d7e 0xb204ec035013a) (w 0x19b401940ab8a7e 0x236c35c403384a2 0x132400387c10d82 0x2843c780990d56)))))) (q (q (q (q (q (w 0x17b42f180330d1e 0xec361802d0d7e 0x115c1d680ab0d8e 0xce04e845902ba) (w 0xb0a050c5430059 0xcec00382cd037e 0x214c32b85e30d06 0x238c00340c984a2)) (q (w 0xc642df866f0496 0xf1404c86ab01ea 0x12c4064868f0f1e 0x1acc48985450d82) (w 0x57401980a10072 0x1ab422b8459075a 0xb435f86bd0d6e 0x2ac363803b0d86))) (q (q (w 0x4fc495402d813a 0xf241ea403380fe 0x10843ff4039872e 0x5bc35d403b883e) (w 0x2860f481ae813b 0x5a055c07f0d2d 0x13a448b40c98b4a 0x3f62a180168197)) (q (w 0xb208ec53b002d 0x142c202412381d6 0x50e1e78044827f 0x206a0a4c9110d15) (w 0x54639f87bf101e 0xcc40e8803513f5 0x96c02241738ade 0x21a433b88d082eb)))) (q (q (q (w 0x13820d7c7a50c4a 0x116a0e3c20b08d2 0x2240a441d386fa 0x5b40b4868e8293) (w 0x4b418482f082d3 0x88e18482f2842f 0x73c13782cf05dd 0x9a612a8988847b)) (q (w 0x5a148c08b1101 0x119c00b42938a82 0xa1627482848577 0x119213fc27f002d) (w 0x13a41f242c189d2 0xb661ef80168593 0x151a176c3e3002d 0x147c00b42ef89d2))) (q (q (w 0x9f613e80168617 0x23ba187c4e910c1 0x1c1400b431189d2 0xd9627488fe864f) (w 0xf221a9c4e906a5 0xf6400b43b989d2 0x5c60b88016877b 0x1e9a1e3c4e9121d)) (q (w 0x13a42ab43c989d2 0xf662748a3e87ab 0x15da1efc4e913d1 0xd400b43e389d2) (w 0xf962748550806b 0x2642028c4e900a1 0x13a403543e789d2 0xfd627483f480d7))))) (q (q (q (q (w 0x5a141c4e90505 0x13a4419440788c2 0xe627480388877 0x5a0e3c1c7002d) (w 0x1efc39f401782e6 0x143c07b813e82e7 0xcd209fc2e10a6a 0x1d9c3b585290612)) (q (w 0x11564bd82c88893 0xc3a22dc2d31189 0x42230c40507c2 0x1922232c25704a6) (w 0x3640a644678cc2 0x2254119807a81b3 0x11a61eb88d480f7 0x11fe29e853f04e5))) (q (q (w 0x272085c10b09ad 0xfea04ec76302ee 0x1cfc39b871f0a56 0x1216137888c82ef) (w 0x125e39585a90e59 0x56a12ec26f04b9 0x2c4395415b810e 0x12fe0b186cc896f)) (q (w 0x57439489e50f45 0x86419444bf897e 0x12c41be85fa8653 0x98e25f82628993) (w 0x29e225fc7290f1d 0x2014019435386a6 0x123453944cf8f1a 0x247438f44d38912)))) (q (q (q (w 0x1cb428e87311062 0xcec41a82510e12 0xb340d081db03b2 0x192c26985390126) (w 0xeb40bd84cf0bb2 0x10ec22b869708b2 0x136e1318729097e 0x138e2ed87fd0a9d)) (q (w 0x252a274c2cd1045 0x136c3948035064e 0x13ce0bd845889b7 0x192c19d885d14e5) (w 0x94413184cf0bb2 0x1a5c26d872d0776 0x95448644bf897e 0xb0426dc1a10faa))) (q (q (w 0x1314152811d0a7a 0xadc4ed82b489f7 0x754146858a856b 0x1eec4e08225041e) (w 0x189c2f183b7112e 0x7563e68621105e 0xaf2285c3050619 0x1382287c3ad008a)) (q (w 0x9544ba889d053a 0x19e4428425984b2 0x14ee10481ee8a3f 0x208a2a0c16f0df1) (w 0x4b42bc45438486 0x18c0a3454786e6 0x5e43f0405b80b6 0x1a7c50d845080c7)))))))) (q (q (q (q (q (q (q (w 0x1ae166806a8aa3 0x1d0a2abc241000d 0x15ba2a3c75f0a8e 0x1cc202dc15d00b6) (w 0x1c94391871f13de 0xb2401a455984c6 0x15e63fc85ec8aef 0xd5a2bfc9cf0f1d)) (q (w 0x273c21c4357939e 0x16064e7885e8873 0x42009c9cf0025 0x273c0654011939e) (w 0x16164e787128197 0x199221fc9cf087d 0x273c1e2458b939e 0x16664e78914878b))) (q (q (w 0x24a22d2c9cf1319 0x273c09a45a9939e 0x16fe4e789b0826b 0x16221ecc9cf07b1) (w 0x273c3064589939e 0x179e4e787e88b93 0xf2a2f7c9cf0df9 0x273c51e43cb939e)) (q (w 0x364e7800c8bf7 0x27921bcc9cf06f1 0x273c2704605939e 0x10ee4e7843a89c3) (w 0x11920e3c9cf038d 0x273c4a14465939e 0xd4e4e783528c13 0xa3a12cc9cf04b1)))) (q (q (q (w 0x147c462881b07e2 0xaac451428f8f16 0x14fc39942ab8566 0x1d4425381e907e3) (w 0xcfc2dc863d10e6 0x1f1c1f845b98686 0xacc00243f18b72 0x192c441815909aa)) (q (w 0x190431d863d0f72 0xfc43a884b110e6 0xd0c19f85b9045e 0xace1a48345068e) (w 0x12821a3c5e50e89 0x180431e83a513f2 0xcfc19e868b1106 0x11721a4c503093e))) (q (q (w 0x1cca1f8c3cf02fa 0x59c1a3c545068e 0x1adc1f8869b00fe 0x1d2c1a0833f0bde) (w 0x5841a341678692 0x1d2c1a0833f00fe 0x1a6c1e78174868f 0xd240b386d1068e)) (q (w 0x247411e892282cf 0x197c2f185730612 0xd0c149826f0a02 0x140c11383410e92) (w 0xd243a585450e66 0x5d429e875082eb 0x1d1c0b783490e96 0xd0c328416782ce))))) (q (q (q (q (w 0x1f9443341758682 0x59c386833f067a 0xcfc2e341678a06 0x18543a283478682) (w 0x5d60ba865d0693 0xd061a0833f09bd 0x1d2c439853f0ea1 0x1ccc2ad88490686)) (q (w 0xcfc0b3874d02ea 0x5d60ba87330a8a 0x151439983490d15 0x21cc08e87508693) (w 0xd243a5855b1092 0x1d341a1833f02ea 0x18fc1a0417582ce 0x1d2c3a8874510e6))) (q (q (w 0xd0c19f8293023a 0x5d429581670e9a 0x21cc149874a8693 0xeb41d285fd0c7a) (w 0xcfc19e803508ae 0x1d440b3874d0686 0xd243a3852b023a 0x78c111416782ea)) (q (w 0x4b408e88170ea2 0x219c38686170ae6 0x1d141a386130bfe 0xcfc19e80fd0e66) (w 0xd1a0bac1670e42 0x1dc1d585fd1012 0x1d1407e873302ea 0x1d420bac33f067a)))) (q (q (q (w 0x92c1a0874d13e2 0x17f40dd88090486 0xcf443380890c06 0x1c843a3816f067e) (w 0x9d2111c74502ce 0x1d1c0b7833f067a 0xaca111c22301ca 0xace3a3816f0496)) (q (w 0x12bc0d6851b0fa9 0x18f43a684a1112a 0x180c2fe82b30ff2 0x1d2c16088670112) (w 0x5d419f833d0446 0x129c3fb84d88447 0x17f4402863d0c96 0x22543a68789076e))) (q (q (w 0x1d1c1a1833f067a 0xb043eb8489037e 0x59c3908175093e 0x562159c2230e1a) (w 0x178c3dc833b0f2a 0x1d342e7869a8683 0xeac3c4807f00ee 0xcfc19e86030693)) (q (w 0x59c39081bf0e8e 0xd221f8c2230e1a 0x25121a4c33f067a 0xcec143874d07d2) (w 0x17ec2e78339060a 0x1a6c39980510486 0x1fc40b85eb047e 0x5bc1a286ef00ee)))))) (q (q (q (q (q (w 0xfc42f182b30e96 0x6fc1a488050c96 0x1c843a382230e1a 0x26221a2c17502ce) (w 0xb7c19d858b0486 0x1fec40f82cd052a 0x5bc1a2815901ca 0x59c39081bf0e8e)) (q (w 0xacc3a582230e1a 0x88e1f887b90bc6 0x92c34d81430e99 0x88c0dd82430492) (w 0x9d407281670e42 0xcfc19e83ab0c06 0x10ec45b41438112 0x59c390817508b2))) (q (q (w 0x50c13ac22302ba 0x26434d41438e1a 0x22441218251047e 0xeb40ae8647059a) (w 0x1d3422b84590172 0x17d444a84890872 0x5d429e82c10fae 0x59c39081bf0446)) (q (w 0x9d408d40998286 0x1d3443986410bc6 0xcfc3a582c1112a 0x50c0df81750686) (w 0xd1a14ac1670e42 0x9d408d85d90fd6 0x14e213ac1670e42 0x2254134848d135a)))) (q (q (q (w 0xa543a282750e9a 0x1ccc04c87510612 0x50c0b38721037e 0x10ec42b84c88133) (w 0x1b443db84f10486 0xc6400889650e9a 0x24dc05c8745091a 0x24f43a582950bae)) (q (w 0x15144a989130ea2 0x88c0ba81bf0a7e 0x2640b387210286 0x20c09581568133) (w 0x264073899a8257 0x3f42a282c08287 0x5d61e2845682cf 0x5b6128816d1145))) (q (q (w 0x221a111c79902ad 0x35a13ac077104e 0xfcc20240d787c2 0x1c9c06142958886) (w 0x22411781850556 0x156c2dd85ed114e 0x3243c042b38132 0xc661e9830e8193)) (q (w 0x15b40aa433d808a 0x16a43b3433f856e 0x4421a1c44d02de 0x3540bd865303be) (w 0x55c2e1855283bf 0xd163c0880f143a 0x504380839111e1 0x163450e86ff068a))))) (q (q (q (q (w 0x21b40e785910ffa 0x176422f86dd0f02 0xd1410681570f1a 0x55c3c685d908be) (w 0x8442b384b8839f 0x2dc00d838d009a 0x232420c81410aa6 0x1fac2c687fd02aa)) (q (w 0x10ac2ec85db0f1a 0x1f04443404d8132 0x1dc026845f0486 0x1e0450e842b039e) (w 0x1d6c36e849f0dfe 0x2de3fd8006809b 0x15d42cb82290629 0x1b7439f868b02a2))) (q (q (w 0x1f1a0a0c80f02e6 0x1c3bc81518af2 0x8464968778841b 0x8a621187e31239) (w 0x10121a2c03508b1 0x1d6a1a3c0f305da 0x4743c043498c1e 0x57407e873f0692)) (q (w 0xb341a2817d0d4a 0x32618480c88693 0x3241e68979000d 0x1a940ae873f0ee2) (w 0x9f41a4834502fa 0x324222438d81fa 0x1cb407e873f0ee2 0x5ec3618349071a)))) (q (q (q (w 0xf3400340c9868a 0x168c2bf883f0d4a 0x1cfc3b88309001e 0xd4e1a9845c8693) (w 0x5f442688a5106d 0xb140d682cd06a6 0xd2413c800712a6 0x88a1a4c0c90a92)) (q (w 0xd4e003884d114a 0xb341a9887f0ff5 0xe3600785a30ee2 0x79c2ae8857006d) (w 0xc1448f85650afa 0xf3414682d70b2a 0x1c426835313aa 0x1bfc057838d103e))) (q (q (w 0x1dc439f875b0ede 0x3c2d186a50d86 0x1e0429f843d0132 0x10f4279857f0692) (w 0x181201bc3490f02 0xdc22681e782ba 0x10c1bb845c806f 0x3cc021c65303be)) (q (w 0x2e005817b0b52 0x77e064843b08b1 0xd26396852b1411 0x1cfc3b8826f067d) (w 0xd24352433f8a56 0x48c0ef815d02fa 0x32401b872d0016 0x2c50f88bc8017))))))) (q (q (q (q (q (q (w 0xde005880f0a56 0x48c072817f0895 0x1fc44f4037806e 0x1d6c01b86a502c2) (w 0xde295800b0dba 0x9e40268571000d 0x1a026c80f143e 0x73c04480c9907e)) (q (w 0x10ac50e880f143e 0x168c36e875b0f02 0xfe40644161801e 0x168c026873f02c2) (w 0x203c50f86dd001e 0x1cb40058a1d0f02 0xd9421c404d806e 0x3d40ba804d809a))) (q (q (w 0x22ba064c0370e5a 0x1341ac8457075a 0x168c06486a50812 0x3c01b872d101e) (w 0xd1c01bc00b143e 0xdf425e8982809b 0x55409581428193 0x32432087b902c3)) (q (w 0x182c315862d0356 0x109c21483dd0c0e 0x2bc45888750836 0x1b0c50f86dd0dfe) (w 0x1de41be800b14ce 0x3263ad80370526 0x224072827d016d 0x9943c381550e5a)))) (q (q (q (w 0x1d6c06486170f72 0x1b0c01b8a1f0dba 0x2e026800b14ce 0x26401d812b0361) (w 0x13617680d0806f 0x15a205bc0990acd 0x2643ff40c98132 0x5f604c85f081a3)) (q (w 0x15720e7c0990b39 0x2642b041df8132 0x9f604c83c284cb 0x1b8a1a3c0990e21) (w 0x2644ec43498132 0x6c604c81b086a7 0x27821bbc0990d5d 0x26425d438d8132))) (q (q (w 0x4be04c812e8723 0x123a061c0990185 0x26411643ab8132 0xf0e04c87ee845b) (w 0x20a21e6c0991075 0x26420743d38132 0xfc604c844e87bb 0x1a0a020c0990081)) (q (w 0x2641bf43f98132 0xee04c803a86ff 0x28203cc09900f1 0xa4c3bc40998132) (w 0x4f609e882c8143 0x15212ec52b04b9 0xb6c29c4055801e 0x106608f8574881f))))) (q (q (q (q (w 0x1daa213c0e502b1 0x1f94449442982de 0x38e0df80e2887b 0xcf624682590679) (w 0x22f20a0c8ad0281 0x16ca153c625054e 0xbac1e644438096 0x152c2ec85c503d6)) (q (w 0xf4c3d285ed1022 0x1de429586ff0ede 0x7ac18288c483d7 0xcfc077875b0a56) (w 0x45a0f5c73f0ee2 0x149c27042eb85ca 0x69219fc89d13e6 0x1f9c3e141a58962))) (q (q (w 0xda41f444458846 0xce419d87cd051a 0x1a225c5d90c3a 0xc440f444d84b2) (w 0x113e03b82228063 0x191c2fd82cd102e 0x1460df80510486 0xebc1d3838b0f51)) (q (w 0x12421c5c68b0c02 0x21c053448f84be 0x65c18d449182ae 0x10841d580790baa) (w 0x3420cbc0e90846 0xe9c1ad837b0be6 0x114430e88050752 0xcec19b824d032e)))) (q (q (q (w 0x1f0c0ac80e90202 0x102c2f187b90256 0x65e1db8165081a 0x93424583910f41) (w 0x83c225437b849e 0xdec19c84d909ae 0xd6c3c680030bb2 0x10442f9863502ae)) (q (w 0x114406881cf0846 0xea41d3892d031e 0x65c30186270cae 0xe1db840d0816) (w 0x195c48d839109ad 0xdcc18d40d18c06 0xce419d82d50202 0x34606885e30f72))) (q (q (w 0x49c26c813902a9 0x6640a180c90916 0x18d41ad80d1032a 0xeac0e785f30baa) (w 0x108c21284210076 0x20c1db840d0816 0x29a068c003010e 0x164a053c4510fda)) (q (w 0x2da05ec0d3017a 0x10341c840d381ce 0x1f3422888970816 0x92c06186270cae) (w 0xea2073c3b70112 0x124209cc70f0a9a 0xea01bc8bd006e 0xe9c00f836103be)))))) (q (q (q (q (q (w 0x4ac0938411074a 0x3c613280f0803f 0xda0c7c53d0e55 0x1a2c30a85970766) (w 0x14ac24240378a56 0x65e01686ba832b 0x5463b281510e6d 0x5a2107c16f0e6d)) (q (w 0x9960ae83310c0a 0x8fc12081db0bf5 0x99637282648483 0x99613286e51165) (w 0x18c0a580db0651 0xee40af431b80ce 0x285a1adc459006a 0x1814198437b901a))) (q (q (w 0x26cc4fa439182ba 0x10440b186ce8823 0x5c40c88b704c6 0x5e1c883cb03ce) (w 0x58e4fa832f0329 0x5c0e8815d06b5 0x17f440488d4802f 0x139416441959236)) (q (w 0x7461aa83970736 0x3d406e80630a81 0x5740e88357052a 0x3dc3e4856f04ca) (w 0xf941e840f59166 0x3d406682c906aa 0x15240ca83710526 0xd64259820f075a)))) (q (q (q (w 0x3d61eb801706de 0x79e32980cd0c11 0xa5619283230021 0xdf42fe8809082a) (w 0x19c29e83711236 0x3d421481e70a82 0xeb40ae83d705ba 0xd6425987c90ade)) (q (w 0x5c45980f704ca 0x5c45980f7080a 0xf44260833e81eb 0x1f520f3c39906ae) (w 0xd4414e80570652 0x14e41e4853101ba 0x15bc459815d061e 0xccc2424323802e))) (q (q (w 0x122424683430d02 0x3cc149852b0646 0x98c0f383ad01ca 0x15bc1b7820f01ea) (w 0xb220f3c0171166 0xf441aa81d1019a 0x79c202829307ca 0xdbc2b788b302ba)) (q (w 0x93c1bb41d1802e 0xaa40f2815b066a 0xbcc3b085290ece 0xdf4184887d05e2) (w 0x1504023812d0a06 0x202420280e501e6 0x17f41eb87b90ae6 0x246c08181950c06))))) (q (q (q (q (w 0xeb421481d106e2 0x5c259820f1166 0x3d4131826506b2 0x79e295811c83a3) (w 0x79c081853d06e1 0xeb41ac80f504c6 0x3d600b81d10966 0x58a0e8c2d90805)) (q (w 0x100c07283f30f62 0x3740e8815d0812 0x12413185c90647 0x1f242b780671166) (w 0xcbe11b8006864b 0x119404f800912e1 0xdf414983708013 0x4240a381190836))) (q (q (w 0x57404580090146 0x1f242b780671166 0x240e280068013 0x12cc34585970c2a) (w 0x39410782650a82 0x15dc18883d70812 0x27e07a80170806 0x17642e082a9042d)) (q (w 0x16443c6824b0b96 0x93c2b240a3838a 0xdc422481df03ca 0xa4c154826b04da) (w 0x15cc0ad821705e6 0x1c00486170f72 0x1bdc3b087670146 0x10a4184816f025a)))) (q (q (q (w 0xc442bb809f03ce 0x12413184b3075a 0x150419280471166 0x1024072820f04ca) (w 0x3d400b840307ae 0x9942a080670646 0x98c10787c90ade 0x5c45980f50092)) (q (w 0x2407984088013 0x2600b88b301ea 0x10141ab80cd1469 0x5e07980d50c9a) (w 0x2b4052805d0635 0x11ec230404980ce 0x14ac4358371095a 0x2a404887fb04c6))) (q (q (w 0xa6c0098329042a 0xf5c06680cf028a 0x10142048111007a 0x24132815d0ca6) (w 0x12cc06a80f3001e 0x1c41ce8395006a 0x19340af843f06ae 0x5744228017083a)) (q (w 0x1f22048c0d501e6 0x9940ae80910086 0x10e07986d901e6 0x246004815d08b9) (w 0xf2446b89f504c5 0x83c18484b3025a 0xd41b2843f0852 0xb2204fc0910ade))))))))) (q (q (q (q (q (q (q (q (w 0x3940a7840501ba 0x5744fa81630602 0x12408484048147 0x52c06e82950592) (w 0x98c051811900c6 0x240ae84831242 0x10c2a08067041e 0x27c3e4856f04ca)) (q (w 0x21c40e840638122 0x173412d80068147 0xd5c1d084af0996 0xa7c14d81110146) (w 0xdc414a801106fa 0xa4c01e803f0432 0x17418080a50152 0x51c02d80570232))) (q (q (w 0x12cc107800902ba 0x994021854100ce 0x27c04887c90ade 0xedc058405b80c6) (w 0x97c1b8820d02a2 0x79c14a80070526 0x124121846500ee 0x42413180ad014a)) (q (w 0x83c004815d01ee 0x10c2a080670966 0x18c04f87c904ca 0x2442b7805b01b6) (w 0x2b40ed81148093 0x7f40544063807a 0xa5400883290442 0x10241ae835700c6)))) (q (q (q (w 0x19c004815d0092 0x1f2413280430a82 0x16c06e80db013e 0x302024c0910ade) (w 0xfc0088357043a 0x17405280a9007a 0x36c06e8049120a 0x1504033809f00b6)) (q (w 0x574048856f0f92 0xfe021800904ca 0x2401f845d1165 0xd40a5400982ba) (w 0x4c406a804c807f 0x24132854104fe 0xde2021c56f1166 0xe840ee835706ba))) (q (q (w 0x9ec06e815d015a 0xc7c18e8011007a 0x19c0998035120a 0x22cc004856f0086) (w 0x92c26440498f92 0x1fc42668049075a 0x1c14983710966 0x10a418f80770522)) (q (w 0x19401a89050642 0x1f2402180670266 0x2b2024c56f0012 0xf402485c904be) (w 0xc7c18e80dd0022 0x57401a890504f6 0x19c00481331166 0x1263e4856f0086))))) (q (q (q (q (w 0x13606d831d0289 0xeb41be80890b79 0xf402c80a50486 0x7e402f80070022) (w 0xdc425981e303ee 0x1f24033804d0526 0x22cc2b780430266 0x29202dc15d0012)) (q (w 0xfa02ec03d070a 0x18402e8011063e 0xa4c026805b0092 0x574021813300ce) (w 0x1f242b788b30012 0x3dc1648404807f 0x7dc0a280dd1196 0xc7c08985410266))) (q (q (w 0x9940ae81a700de 0x1f242b788b30012 0x3dc16e4043807e 0x574004804d1196) (w 0x10c32a80108093 0x16e01f8355050a 0xf5414280dd04f5 0x1762b783211166)) (q (w 0x22cc01e815d05d5 0x127429b40618f92 0x18406e835705ca 0x124190805b00ba) (w 0x44007803f0f92 0x22cc2b78133009a 0x126021815d0012 0x98a02dc3b9007d)))) (q (q (q (w 0x10a44c5866d0a56 0xe5c482832105ee 0x1fc406e805b06ae 0x97c0ed83ad022e) (w 0x1641b880a50486 0xf402481ff00be 0x574099804d0022 0x1f242b788b30012)) (q (w 0x43a008c043007e 0x3540268013007a 0x442a0813101e6 0x22cc004826502ba) (w 0x4602187c90ade 0xd5c009827701ad 0x3cc06a8845007a 0x1c42a086530262))) (q (q (w 0x1f24021801100ce 0x9940ae88b30ade 0x151434440118012 0x1a2c300861503a6) (w 0x22dc13180bb0a56 0xd41d6841d0012 0x440ae845d08b2 0x440ae845d06b6)) (q (w 0xecc1f7827c8013 0x1eac2e981af0e02 0xe2418484231112 0x1e942ec88830ffa) (w 0xf6044849a8023 0xfe12580c30bd9 0x1a021c0870691 0x7c4003404984aa)))))) (q (q (q (q (q (w 0x16639d8006809b 0xce202dc30908b5 0x90c139405d860a 0x6cc05b85aa80bf) (w 0x18e3cd875280c3 0x23ec48e832d0479 0x220c2e587a50bb2 0x8c2033c9a300cb)) (q (w 0xa2a037c187030a 0x46c41f85d901ca 0x24636a8767060e 0xa3a04fc241103d) (w 0xb8433140a38612 0x2a62d382b4814b 0xc60df8031013d 0x2b6072809f80ee))) (q (q (w 0x1a2c2cb88bd02ae 0x1cac23484048163 0x1cdc50c873c8177 0x33e072883e8183) (w 0x1d206ac393078d 0x172c23a8217059a 0xc2406783730b22 0x33e0038075825a)) (q (w 0x35e0d488191199 0x205a058c0b1000d 0x2c206dc0310326 0xfdc02b40dd8292) (w 0x10141b280170592 0x104c1bf401782f2 0x22841d3801906da 0x9441dd80951256)))) (q (q (q (w 0x49c3d2864b00fe 0xedc22584d88033 0x19cc04f800680af 0x4b4152837d0002) (w 0x11b423784d4812b 0x6fc06a8030813f 0xebc21784508063 0x15ac1d583f081ab)) (q (w 0x16d2079c0d505aa 0xca07ac1ed016e 0x17b434587b90c02 0x15e32580568213) (w 0x93c04180870799 0x43e1e9882b049a 0x15e2ec805d00ad 0x1e8202ec40107c5))) (q (q (w 0x19a2088c46d08de 0x176408f8307054e 0x14240aa41138f4a 0x22412580c2822b) (w 0x3bc0ac4117800e 0x61411586fe828b 0x20ac02188bc828f 0x3bc07680c88087)) (q (w 0x22401f40438086 0xa2405a83c28193 0x3160628752816b 0x206a0a4c3070831) (w 0x1d542b2414b8486 0xc520a7c12d071a 0x1a2c2cb81490886 0x56e271833682a3))))) (q (q (q (q (w 0x3a4069415d895e 0xf04128889081a7 0x93c12683cc81d3 0x5520afc3d30106) (w 0x108c535416381ca 0x11c4237854e82df 0x1ad41e5874282f3 0xcf413041938d32)) (q (w 0x14f418c820b008a 0x148c2e441af891a 0x13820d9c7d30a62 0x716105848f0102) (w 0x1414029890b09c1 0xff42ac80d7004e 0x227407282cd053a 0x32c1f2840512ea))) (q (q (w 0x14ac0e283ad0b92 0x532029c48d0366 0x9c08c81370136 0xa741fe88bd0c22) (w 0x10144ba889d01ca 0x1724345859707ca 0x6cc02981c50196 0xd5a029c48d035e)) (q (w 0x1ef4473409b89ea 0x60c04488df045e 0x251c12a867d000e 0x75c49c800d09b6) (w 0x130c1cb839b0486 0x26c1aa85ad1476 0x22540d6848d11ea 0x3602982c105de)))) (q (q (q (w 0x138412d89251219 0x12341058045091e 0x11427a85c8808b 0x14c160800d05de) (w 0x11622081c6801b 0x20143ef80330aa1 0xcec2ec85e10f1a 0x25d416684070486)) (q (w 0x3402283ad023a 0x26e006804480a7 0x14c04d83270b91 0x20bc269400d801a) (w 0x1ea4228852b0c42 0x26e267864a80a7 0x201a06bc4d30d2e 0x40c34e41378ee2))) (q (q (w 0x192c26c82510d46 0x191c06b41038f4a 0xd6423e81030a56 0x139c29184890622) (w 0x6fc120414d8a6a 0x14ac1e641af9492 0x20c04381af01ae 0xdf4096867300ee)) (q (w 0x1a6434e86a10d26 0x2134127824d0d46 0x534166889101d2 0x1012074c1370912) (w 0x208c0d680e500ba 0x1c4268089058e 0x22ba0a6c2cd0fae 0x1a720d9c69705ce))))))) (q (q (q (q (q (q (w 0x5b430086a31236 0x6cc295868b1146 0xb041888359029a 0x14e42988523059a) (w 0x14f409d813701d2 0x30a074c00d057a 0x1dc209bc7f900de 0x191c02882cd1122)) (q (w 0xc44c382430346 0x1dbc020413b837e 0x1063ad87810dfe 0x234c020809b09b1) (w 0x3415e8007109a 0x14ac0848a1a8137 0x26c09d80d700a6 0x1224074800d057a))) (q (q (w 0x1d9c184821280a7 0x1cdc031869f0ed6 0x34074805301af 0x1dc274864680a7) (w 0x261c06d82430346 0x6fc01887d701ca 0x1c8c222871e8213 0x286a055c7310156)) (q (w 0x1ea42cb86010066 0x404412413b8d16 0xfb400283dd106e 0x1e7c228838f06d2) (w 0x104313865709ba 0x224469846d026e 0x35c003884d0136 0x1f5a020c00d057a)))) (q (q (q (w 0x104084809b8582 0x14c09d852b0156 0x3415e80e901ae 0x10141db85a28083) (w 0x14640d7805d0116 0x14f40df82c10c8e 0x1dbc01b40539492 0xedc2a687710dfe)) (q (w 0x172c27b82f48157 0x27741be85910bca 0x35e39f87790112 0x14f41db877101ba) (w 0x2ac3198053000e 0x3a6020800d0a9a 0x191c100852f12b1 0x14f40df809100a2))) (q (q (w 0x12543b187370926 0x160c321834c80a3 0xb5c16a85d909aa 0x30c111878d0cae) (w 0x2242af824b0f96 0x65c1018051000e 0x122452489210ec6 0x1d8437b8737092a)) (q (w 0x57a028c76700c6 0x43c048c54b0036 0x144084c7250a56 0x1d843a987670762) (w 0x3407487370dee 0x153429e80d680a3 0x1c1db877101ba 0x14f404d405380a6))))) (q (q (q (q (w 0x22412582228137 0x18c3b3809b000e 0xb34020800d00a6 0x18ca028c0510a72) (w 0x4243b340538156 0x1cdc37b87610ea6 0x3402880530157 0x3ec02f882280a3)) (q (w 0x1dc045840501ca 0x904243805d059a 0x14f40df82c10c8e 0x1ad400181d480bb) (w 0x22439c86eb0e7e 0x1a4429e821080bf 0xc442918535059a 0x16542ff83a906b2))) (q (q (w 0x15240b2805f13ba 0x23202fc0891242 0x92c073810103d2 0x1d6c10182250d22) (w 0x1bcc3aa8a470d72 0x1524044805f0e6a 0x17e4908a49126e 0x178c3dc87bb14a5)) (q (w 0xd640448a170c06 0x14c416685230622 0x17e02f84890a72 0x17c031853d0079) (w 0xf6524805d000e 0xf4c196853d03d5 0x1dbc39689f50a56 0x17e3b8873f0dfe)))) (q (q (q (w 0x39407580170d69 0x246400f81551172 0x1ea42cb8601083a 0x1c7c0bb852b0d16) (w 0x35e39c86eb0e6a 0x54c30c838b0865 0x1ea4087804307da 0x14ac37987550f5a)) (q (w 0x4f41738129025a 0xf6c13880bc8087 0x1e40ef8161069e 0x344210803b02fa) (w 0x102c0418087014e 0x63a001c40d0006 0x125a053c67306fa 0x17fc1ee83610a7a))) (q (q (w 0x23e42ca841f0842 0x7cc11d40bd86e6 0x1024057847d0dd2 0x21c05e80e501e2) (w 0x94c05380770106 0x1acc50986e507b2 0x125429586e70006 0x39e0fa85be81a3)) (q (w 0x90c204847d047d 0x288c340807701ca 0x34624480d10a96 0x1c9c325852b0f49) (w 0x14f405d40e98222 0x14ac30e80e50fd6 0x3443d6879f0c46 0x5c46340bb81d2)))))) (q (q (q (q (q (w 0x1b4c180841d01ca 0x44c4fa87a9021e 0x2ec37987230a56 0x125406b804301d2) (w 0x11fa00bc03d0a92 0x2ee0d081b904ae 0xfd2068c03d01ae 0x3940788405015e)) (q (w 0x2bc05e8622815f 0x3fc0538083010e 0x1b9c39185310126 0x29e07480bb0a56) (w 0x6240af8079015d 0x1014041808707ae 0x165c32d80e502ae 0x1a2c34387ad117a))) (q (q (w 0x34402180e9014e 0x14c42918357070e 0x17c1b28549002e 0x340208051007a) (w 0x1d840848752802f 0x1c7a021c7370dee 0xacc2958723096e 0x1c125853d0112)) (q (w 0xf402f8043002e 0x5e006804100a2 0xc2403a888702d5 0x15341db87810e7e) (w 0x46c2688006807b 0x1dac3b3830900ea 0x1ad2020c7370ea6 0x90c1a780a50756)))) (q (q (q (w 0x1bac39c84d911fa 0x146127833a8087 0x10c1b483e90706 0x10e08d83170dd6) (w 0x198c11c82db01cd 0x136446c82430e7a 0x17e0df8489092a 0xd6406d8077098d)) (q (w 0x17c3eb88150582 0x1ff438081170086 0x188430f85e3105e 0x1cfc21184510c4e) (w 0x1ce437587350e86 0x111403a88868087 0x1e63ad878100bf 0x20e31180ad10f1))) (q (q (w 0x20c00189210d8d 0x4b403a87770e0e 0x1e3438380568007 0x1c12589dd0d1a) (w 0x21c0ac40038006 0x15e09483490286 0xeac02b8163107d 0x1d5437989210d72)) (q (w 0x204c1b1835280af 0x1c125822d142e 0x1e7c22880d500ae 0x17843c688050fbe) (w 0x1d7c184811b0bb2 0x1e400186f30eaa 0xe020803d0086 0x1cfc396830913e9))))) (q (q (q (q (w 0x222201ec7710f02 0x1cd43a1871f0a56 0x14ac04888bc8087 0x1d7c3838731149a) (w 0x10143f5841680af 0x27bc22880e50c3a 0x53a03cc12d0846 0x9340778083859e)) (q (w 0xf4c08788c5049e 0x1bcc391852b13ea 0x3a402b830900f2 0x2ac029803d0086) (w 0xe00680170006 0x1d400380010141 0x25741db82a50f02 0x12243eb40018a9a))) (q (q (w 0x1db415d84a9000e 0xc5c0f7873d069e 0x46c09585550e02 0x1fe43dc863b0ffa) (w 0x187430f81ab0bc6 0x114431485b10c4e 0x222421185a10bd2 0x1ce437587430e7e)) (q (w 0x103401d403d854a 0x188c47c86c70eee 0x4b407280f713de 0x25402f877c8077) (w 0x374296803b0526 0xee01e812d054a 0xd841b488d90695 0x10b42d085f9039e)))) (q (q (q (w 0x1f7c3cf845101aa 0x178440287a5105e 0xc2408d85d90bbe 0x1cd43aa875f0eb6) (w 0xa9402080010076 0x60068003023a 0xabc43e87931239 0x14243e283730746)) (q (w 0x4b41db87810022 0x46319854d12ba 0x114a01dc2d100a1 0x77c31b819b06ce) (w 0xf60938701068e 0x302020c0870289 0xec020803d0526 0x1fac41787fd0256))) (q (q (w 0x188430f85e30f72 0x108c22886270c3a 0x1bac3a1873f0e3e 0xa4c395403d8e72) (w 0x1cb418484230a42 0x27ba021c12d0e62 0x1464448229055e 0x23b42a388eb0749)) (q (w 0xdcc2ca85ff0526 0xd640ca405380a2 0x1df4202840907ae 0x14402980e50526) (w 0x474008803d0086 0x11443ed83ea807b 0x21c012864e8087 0x53c1b0836b077e)))))))) (q (q (q (q (q (q (w 0x270c16782ad07ba 0x5f2012c309123a 0x20bc02083bf0692 0x942ec85df0f1a) (w 0x10404140258f3e 0x189c2f187b9123a 0x10bc2168115004a 0x19bc127824d0086)) (q (w 0x43c14987590962 0xc243ad87550de6 0x11f429840258e6a 0x144c0f1808b046e) (w 0x90c0ad87d10dea 0x1a7415782b105da 0x1014204866f000e 0x167c34a80a311ee))) (q (q (w 0x39414987590962 0x1c8c3aa86f3004a 0x1d7c39a83090eb6 0xc08e8011007a) (w 0x288a008c001001a 0x85a012c3730a12 0xabc158891d0f9e 0x9414987650146)) (q (w 0x18c3b587670e4a 0x1cdc37b87610ea6 0xc08e80010022 0x1ee40394001801a) (w 0xe30e88050c4e 0x3644e83e70809 0x109a008ca251239 0xea430184050f72)))) (q (q (q (w 0xb7c1ef4025876e 0x1f542628716807b 0x25d412c809305c6 0x1f52021c48d0a3a) (w 0xc24166851302ba 0x1cc44ba889d04b2 0x21418283cc80a3 0x97401f8a0f0252)) (q (w 0x14e3d285d90076 0x62c37d84a30e0d 0x6140304057830e 0x13bc233405f8396) (w 0xae2030c8c30856 0x9bc4d5812500be 0x81c07a405f8a56 0x204407681870096))) (q (q (w 0x1a00dc01b13ea 0x7ec003404b836e 0x1ce0de800680c7 0x1a03ac1c1000d) (w 0x7e400340798472 0x21611a80068107 0x1a043c08b000d 0x94c003408b84ae)) (q (w 0x25611980068123 0x1a050c84b000d 0x89c53a40a59182 0x2ae4aa8006814f) (w 0x1a056c35f000d 0x9e400340af8bce 0x2f638c80068177 0x1a060c801000d))))) (q (q (q (q (w 0x1f400340d1843e 0x35e134800680fb 0x1a06dc757000d 0xd04003407b80f6) (w 0x38e071800681bb 0x249a073c241000d 0x26c00340e9844e 0x17602e80068137)) (q (w 0x1a018c031000d 0x261c003403d807a 0x10e021800681e3 0x182003c051000d) (w 0x11ac27e405189da 0x15fc308406188e2 0x15240c9869901d6 0x3d41dd803281eb))) (q (q (w 0x5fc34c40f58e7e 0x116c40d86b504a2 0x22f207dc39f1032 0x1945228a4d0036) (w 0x1a1c3dc865b00c2 0x37200dc26f0bda 0x270a032c2d301d6 0x176436382d300da)) (q (w 0x614054406d8f4a 0x196418283030392 0x17b42e288c51146 0x9bc343865b00c2) (w 0x37612584d48153 0x1d7a07fc0e50809 0x196c030875b00ce 0x19e295826f0d0e)))) (q (q (q (w 0x283c01d82cf0a15 0x1843838781129a 0x1382080c52b04de 0x4264ba848305c6) (w 0x463d285d90021 0x27da087c0090001 0x6c422940198032 0x181440c8a610c22)) (q (w 0x180409580190d32 0x17642bd86770f72 0x1e942f6868b01f6 0x1ce439f87430e6a) (w 0x14f400cc52b0dd6 0x127c00d8111821e 0x40200dc53d0a56 0x196c0888067144e))) (q (q (w 0x6c3d286870bb2 0x6e29e852b093e 0xbc02a83930dd9 0x1640c084ab065e) (w 0x138408480ab03b2 0x25d4226890b0faa 0xbc12482b2805f 0xb34054402f8d32)) (q (w 0x115c1e78027005e 0x25d414e830f07fa 0x14f41e48459113a 0x14ac00d848d021e) (w 0x19ac3544055854a 0xa9401780550022 0xff416684590a56 0xf2422b83cf061e)))))) (q (q (q (w 0x12344ba829d004e 0x14f400d810f113a 0x17a008c2930012 0x3d200dc129003a) (w 0x1a2c30085ed0f72 0x1efa00ec0010a56 0x100c20883590206 0x144c24484ff07ae)) (q (w 0x11641e5817b075a 0x10e422b85350a72 0xb0429588f5005a 0x5c169801104de) (w 0x14ac00e80a9059a 0x206428f40178012 0x1a641e2841d086e 0x3ec21a845d08b2))) (w 0x1d0c25887a50c96 0x1cfc00080110e7a 0xbc52b002e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033909280),(1,194069171273742),(2,3874194599633979097127),(3,76171218786052737409073184),(4,33),(5,131956496031856),(6,1135039609329336435),(8,15772106807),(9,98967590600851),(10,1053922586415644778),(11,72542411883619017111748640),(12,623994323650881102225441480736),(13,6287831721174738657237788222734351),(15,454664764135704246773196207125195944886299),(18,7748141471046916374542),(20,940939013525403965817992208413),(21,157231840673809),(22,15100739608),(24,6863013036624798703662),(25,1504359511073488913),(26,1810546),(27,2332724721747607972706895016493082),(28,1080985420630720627),(29,1441214006856851488),(30,837770147347193902),(31,35667481093178022554763278),(32,157233854021639),(33,1139543209090138158),(34,16174940274),(36,132503030833198),(37,100616656707630),(38,102815948431406),(40,4612222010011070980125),(41,19608445694738720401215098890307780640),(43,1135035756877586467),(45,4612217475622701891609),(46,626453881681333557988514185248),(48,1666396741031469106),(49,129205167022126),(50,15975627995610272235545),(52,102816619585687),(53,116008275566649),(54,76167935004431274650034208),(55,166029410197518),(57,100616522227758),(58,11208286254),(60,96768433111086),(61,9298244509317838757934),(62,842273745699758126),(64,1974453),(65,102815813951534),(66,94019452526638),(67,79724190720046),(69,97318121644078),(70,1771099123350495215630),(72,97318390079534),(73,127555564011672),(74,97318256042030),(75,6789090952341408063631),(76,2535593386648185441986972878233634),(77,1139538261355421742),(78,8264952087524081336353),(79,202317723639856),(80,103915459821614),(81,2535593388764285457856012111593504),(82,792727003308638254),(83,9298244509317838848047),(84,35667554695511681882505248),(85,15167987758),(86,15167709230),(87,6973711529760827613230),(88,824223606082109466),(90,1315889624182915964994790924293698315379490839),(91,1823976541990764550),(92,12282405030),(93,1080966727187955758),(94,127558516809774),(96,842269897073451054),(97,130869909538296972991266830),(98,8634085097690230390810),(100,4353940563132082831392),(101,138554640146547),(103,6752071330962856067104),(104,124256223830062),(105,1823976542460633098),(106,1585335794821341216),(107,1085496714423746606),(108,66497856869814173953056908),(109,842267148361449518),(110,1657386792527921199),(112,465519862336850895076083253388),(113,132503433551918),(115,833264898251276334),(116,127558517071919),(120,792724804016930862),(121,58488567363354081277899218575065088025),(126,1532018),(127,1720343),(130,16174768297),(131,15238055483981326311438),(133,911158025053197449290488053794),(135,1835194),(137,531457195313987613),(141,1441252493656293408),(142,2072690),(145,123705259122711),(151,222846737750257574251306500102),(154,810742502202245275),(155,15975330754186642194446),(156,12323506033797919981582),(159,12483747993),(160,8855274910681102417967),(163,1360219032015683619),(164,64875145805853),(165,97314698395680),(168,19608263120851337633980036748515999773),(173,4612208495361817772064),(179,1859771),(180,10201727009),(183,4612217496515838738458),(184,12282404978),(185,1080966175620202557),(186,123709823811729),(188,208915598712892),(198,91819019944070),(200,842273747645841542),(201,8301872570873602572304),(203,10201333784),(205,14905419600110310195234),(206,95117554827398),(207,99515601338502),(209,131953543487632),(210,37783101309060161311834144),(212,12483526683),(213,23757471843),(216,1751930493898776586),(218,1324087979945549830),(221,130872972157180921396854798),(240,8597025012095827361942),(247,10994736881380184383498),(265,62126433714193),(273,252227969559511054),(278,15238852603523117629472),(302,4243233054552609906714),(314,80273610948623),(320,138548129792015),(321,950359589014364275),(329,1925234),(331,123155772080155),(332,1482931),(341,247724370401951767),(350,131956428898385),(352,15705333875),(353,102816686727334),(354,102816686727315),(355,4169216388078565064718),(364,14295916658),(389,16443416690),(390,503638508470532683601980978314540155732002),(392,14228701299),(394,1288061931168702478),(403,16174981234),(408,10470228001),(418,15100805234),(419,1824007879146037254),(427,14228750536),(434,1646707),(442,15975961310915394396174),(445,157785287868463),(463,68008940267284170283630647),(469,15052993577442018426905),(478,12282126450),(482,123709286916241),(484,138554036166771),(485,139103321661585),(492,6715425585332478730355),(498,138554640064627),(504,123323420671525002857349152),(506,134704335569011),(508,15975330753636013965329),(509,531486884946968608),(519,15570755765),(536,138553498763357),(540,139103322218696),(541,123709890470003),(542,76171182126842485020737550),(550,16174686254),(551,644045536261046298),(554,8855450581305018941555),(559,96723363809133163582980128),(561,199027308847139),(569,124806650757288),(571,1135039612953796816),(572,139104396083425),(588,10551947470167238508569),(594,531484136839012394),(596,4169432588352093552672),(607,123707273224246),(612,37783101309053013345042446),(622,1657386792527724591),(624,132503232151720),(637,139104395567159),(639,531488535422320690),(642,16174735529),(643,4612194984015730270237),(644,86745039779328865614430234),(646,37783212016547850265255962),(647,123157114650705),(648,96723363809126562956509216),(654,16980517033),(656,37783101309053563839152154),(660,9298240005718076661856),(665,1548469),(669,10994750418568285085706),(673,797167922517819406),(678,131947905630289),(683,93469629595694),(685,3473526),(689,96768164479022),(693,15089887040847405711394),(703,15100780689),(704,132506252378321),(706,123709018407069),(707,42041784868923204807590530775948525720),(708,101716369694873),(711,34155991687194967395319822),(715,3514655),(716,1085495068646342832),(717,11843863570073084321824),(720,215512265932854),(722,842273747646120104),(727,11031603344631304355874),(731,127558516924462),(733,3481903),(735,98967590625448),(738,3547447),(741,3416379),(744,360328654267564049),(745,14020088509750865256508),(750,531483586479079466),(753,3547457),(756,224308358955062),(758,3539062),(762,15168250022),(763,8301516768359353630734),(768,3514703),(778,3514715),(786,531457745338384410),(788,3219811),(793,1080963972637270070),(802,1080944184179867760),(803,6863017558368784269427),(813,3449203),(819,13288923274),(826,333304857480085518),(830,15570755737),(835,3440758),(837,3506294),(840,4169432579003828789280),(869,508937547372904480),(888,15089999657227509891106),(901,14315123789751940145186),(903,100954161428872561898864654),(906,14905419600110645796898),(910,842268247806033966),(952,131953878499355),(966,3383583),(968,12987070839973862924320),(974,3383599),(978,3383414),(980,531478088518336544),(983,2213875027614258954266),(985,8855491120849161945184),(988,3547423),(989,1441214006924009504),(999,2629947),(1004,270242368068960270),(1017,707150362641645626),(1018,1292595219489218592),(1020,3547439),(1022,3416445),(1025,2213825487468333629454),(1026,3383631),(1028,3416411),(1036,138550948626493),(1037,64875212963872),(1040,1135035759427665981),(1041,252227969559478286),(1045,64873333702670),(1047,3481969),(1051,2066251534878657216526),(1052,11806425144171730042905),(1059,15167774855),(1060,3481963),(1063,131951059410991),(1066,1507433),(1067,131956160462929),(1070,860217),(1075,183623408468015),(1077,531483586076565586),(1078,1441220603993653277),(1079,131956496572573),(1092,4612217496515839131680),(1096,4169432579003828797472),(1098,16175087782),(1100,72544183072845150305345590),(1101,1085491769305907352),(1102,1999089),(1103,531474785956503566),(1105,64874944528416),(1108,12282290222),(1109,183631797157902),(1113,15033630753),(1118,64873333735446),(1119,13577366650333239574575),(1122,64875213029408),(1123,100065759412247),(1125,56826413423925238221193362),(1127,9298244509318241452204),(1133,563014831788744733),(1136,15167963207),(1138,13356171431),(1139,1288131758478589966),(1142,138554169589835),(1146,1851593),(1152,96768432914478),(1153,76171182126842484617904170),(1156,226511810953248),(1161,1499271),(1165,1504261105521393734),(1168,1499289),(1169,1441220604195110944),(1170,139103791669429),(1174,1504261105521393678),(1175,842273746773524627),(1177,56826413423925238221193367),(1178,115460935975058),(1184,1585329197751697440),(1186,1657386792259428400),(1187,16174784685),(1192,4612217505313005633553),(1209,531457194844225565),(1210,1974456),(1232,16980287672),(1233,4612217505309784399904),(1241,10469466139),(1245,1085491767225417775),(1248,1441214007192444960),(1250,197919140020263),(1251,94018513068170),(1252,216198623187435542),(1262,1288079525166833696),(1275,64873333735441),(1277,123709823328401),(1286,157233317150742),(1287,531486882463604768),(1288,16376045721),(1295,131951865233435),(1296,4612167953617443332110),(1314,10552672619530864033806),(1318,138550948364315),(1325,114856808354456190638047292),(1328,837755300987248698),(1341,12766281934764289785882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xae4415801b1179 0x14ac2f685c504de 0x13fc1eb840501ca 0xb3413785350a26) (w 0x2400b852b0152 0x1de43b8825c802f 0x268c029877c8037 0x196c137806100ae)) (q (w 0x1de200ec52b0d0e 0x64a013c7810132 0x1ce439f83f91072 0x1e942ec85ed0dd6) (w 0xbe000852b002e 0xc3202ac187028d 0x283c167830500a6 0x1e942ec803b0f76))) (q (q (w 0x196c13780610a92 0xbc00d852b0d0e 0x17b43fc80550a92 0x6e00b80110a56) (w 0x6600d80190001 0x9bc030801d004d 0x1fe402a801b0032 0x5c343865b0bda)) (q (w 0x42a00bc52b0022 0x5a00cc4b1062e 0x6e08e80178012 0x20640d48a610a41) (w 0x1d0c008873d073e 0x401a84590e6a 0x2439f80170036 0x9e0bd8344803b)))) (q (q (q (w 0x1b7436b86c90145 0x44c01386e10db6 0x6c087801d002e 0x1ab405140278022) (w 0x16c0bc86c10d86 0x19dc013806d0612 0x5c00e801b0f4a 0x23b42e840278022)) (q (w 0x1f3c288402f8d52 0x55415882af05e2 0x20644d9802f0a12 0x4400d89fb02f6) (w 0xd422b83ad08b2 0x5c0878027003a 0xbe526802e804f 0x48c24c802b0d39))) (q (q (w 0xb4c28885d90f1a 0x6c0878027005a 0x2fc49a401b803a 0xc2c16c83ff080a) (w 0x115c013801b078a 0x43c00b82a5006a 0x6e04485f6802f 0x26ea00bc009002d)) (q (w 0x149444e401d8a3a 0xb0400e80bd09c2 0x123427d8011054a 0x115a00ec11d002e) (w 0x9e193858108ee 0x20444d810d0019 0x113424689750b32 0xb0406580a708b2))))) (q (q (q (q (w 0x4400e810f054a 0x4400e8027002e 0x233a008c10f002e 0xa240a84017889a) (w 0x18944628205049e 0x47c18381491036 0x661468018803b 0x1322013c49301d1)) (q (w 0x1a6439e825100fe 0x93c05a402b8e6a 0x25cc45e8625118a 0x1b3400e811f060e) (w 0x1b9c393872d097e 0x7600080110e3e 0x206408e80b900b9 0xee00088a90afe))) (q (q (w 0x68c45182cd0c8d 0x22a401880f10486 0x9444a84053803a 0x15e34c87430e7a) (w 0x15c18482811489 0xec029811d0526 0x1e942cb85d90236 0x2c2029c01d0d16)) (q (w 0x76029801d0ee2 0x92c02a809f0191 0x742ad85bb105e 0x5042bf837480a7) (w 0x7402985ed0112 0x144398401d8002 0x1b3438f853d0e46 0x161a029c011097e)))) (q (q (q (w 0x115c1e289a10a46 0x14439883cb0872 0xb0405588f50e46 0x1b3438f801d00a6) (w 0x1460088001097e 0x18a439881ab0a0d 0x12fc36685a1023a 0x144149872b0e46)) (q (w 0xc1c08f82130d2e 0x4438f84bf0d9a 0x239a028c001003a 0xec08d85d90f1a) (w 0x191c07380770afe 0x402888a90172 0x3942a180f08077 0x1dc166803b0062))) (q (q (w 0x22a405c864701ce 0xc2c1ff403180a2 0x115c06f83c505b2 0xd41de813f02e2) (w 0x402880310afe 0xcc067869c8077 0x46c2ec878d100a 0x215c017802b0612)) (q (w 0xc408e8293006a 0xc52015c03b00a2 0x22436683070fea 0xbe008871f097e) (w 0x176408d853d1031 0xbc04488e70f1a 0x6a42fb40318afe 0xce04487350e7a)))))) (q (q (q (q (q (w 0x92c4e0859b0f5d 0x1b6c00d86d28077 0xcc4d9803b060e 0x4015857f0062) (w 0x117401c84588037 0x1eec42e84d88063 0xc42019c5d90c96 0xcc40280891156)) (q (w 0x60421d886f10ae 0x248400d884f0062 0x6e000802b005e 0xcc3ce80550459) (w 0xd422b824b075a 0xac00e80110bd2 0x39a00dc01b0002 0x2e42fb864700ee))) (q (q (w 0x1e0429e811d0ef2 0x22a43ad8771019e 0x1cfc008872d0002 0x10e40ba401d8036) (w 0xa416687811342 0x15fc0b986dd066e 0x16443fe88090b96 0x1cfc4ee878d0bb2)) (q (w 0x17dc3bc829306ca 0x1d6c00e80890ee2 0x1e02014c0010036 0xa442789230a7a) (w 0x17dc3c687790bb2 0x2243ad877113ba 0x400d873f003a 0x35c239401b8012)))) (q (q (q (w 0x4404d8042803b 0xb02014c01b091a 0x38c454803d003a 0x1c38f401d8b6e) (w 0x74014801b0022 0x2422003c01b091a 0xc1c18a89750f1a 0x1c7c25f80890d9a)) (q (w 0x46003801b0022 0x141423c84c509c1 0x56200ec48d124a 0x100c072835906f6) (w 0xf941d68089080a 0x7400380cb08ae 0x1e00d80010022 0x1c19385810089))) (q (q (w 0x6004801b0002 0x14fc000400785d2 0x6e13b80008023 0x200ec5450001) (w 0x4cc000402980c6 0xbe17e80008057 0x2019c1310001 0x1c0f7403585fe)) (q (w 0xee07e80008073 0x201ec2fb0001 0x20c0004043809a 0x13617c8000808b) (w 0x1fca028c31f0001 0x24cc0004053800e 0x15e497800080ab 0x4ba02cc5a50001))))) (q (q (q (q (w 0x1c74000405b800e 0x17e162800080bb 0x2030c1050001 0x2ec0004063815e) (w 0x1b6161800080cf 0x2034c0690001 0x784000407f8182 0x1f603e80008103)) (q (w 0x14ea041c0db0001 0x6440004007800e 0x26e0b380008133 0x1b2000c8cb0001) (w 0x1cc2025c2df0096 0x28e31987231112 0x2a60f180291205 0xfec4a08463003d))) (q (q (w 0x18742f687b9076e 0x212434586010f4a 0xcc0cf401f8ab6 0x2e42df40af8056) (w 0x2160258043010a 0x165c0ac889f118d 0x48c36640b18d16 0x1a2c2cb81590162)) (q (w 0x2d606683f48163 0x99a05cc4550809 0x16205dc06300a2 0x26202cc08b0122) (w 0x16403f807900e6 0x1c8c46d86cc80b3 0x194039c72b0e62 0x239420440658bda)))) (q (q (q (w 0x16fc293831080ff 0x10c01482c10156 0x1fc05f82a311ca 0x2ac2df803d0036) (w 0x6e01480430582 0x1624333847d0125 0xb0405580450036 0x231a00dc0430052)) (q (w 0x2a441586010e1e 0x1c9203fc0290d16 0x1cb43958731034a 0x36420e807f0a56) (w 0x16fc008857f00e2 0x10c01482c10156 0x22e058807e80e3 0x1cc43918a210d99))) (q (q (w 0x22e045852b0e56 0xd5c04b809180e2 0x4429a85270542 0xa416080ab0b7e) (w 0x24e03b803d0086 0x149c4e3809106ad 0x4402285350126 0xa416080ab0b7e)) (q (w 0x24603b803d0086 0x1c92045c0290115 0x14ac1f0872d004a 0x15fc038807f06ae) (w 0x23c04885890116 0x158c244835900ee 0x6c24085f5090e 0x20c0088045007a))))))) (q (q (q (q (q (q (w 0x6e02180290582 0x66c0a982d1056d 0x108c1a3886b09f2 0x12d40208139006e) (w 0xdf42ee84a51236 0x1dbc3bc87810eb6 0x192c05189450dfe 0x2a42cb86010b8a)) (q (w 0x78c34585ed0f4a 0x12a2012c0290486 0x1cc439187250846 0x90c012852b0e5a) (w 0xde2bf8266804b 0x68c032817f032d 0x192c26c83ad08ba 0xf622382430f4a))) (q (q (w 0x484020c4eb0a19 0x1c8c36685070856 0xf4295872b0e62 0xd64012800b006e) (w 0x25424084870912 0xa1c04180110036 0xa416080ab0b7e 0xb04056400b8086)) (q (w 0x24005401b8052 0x52a005c02f0036 0xc04028806307b2 0xa0c20240018002) (w 0x14400dc03500aa 0xb0406880010026 0x1eca000c00b003a 0x284043850f0f52)))) (q (q (q (w 0x10c4195819d0432 0x7c50f40258022 0x55c52d8179052e 0x4c0508077087a) (w 0x1a2c2cb8301004a 0x4421887a50cee 0xb0406880010036 0x20aa00fc01d0016)) (q (w 0x21c03b845501fe 0x44195819d0142 0x199c16688e4804b 0x4c10c8079066e) (w 0x3441808025001e 0x6c2f685e30582 0x74000800b003e 0x288403b805c801f))) (q (q (w 0x1cc439186cd1132 0x4e29583d90e56 0x7416080d1001e 0x600580110002) (w 0x429982990069 0x238433a40018016 0x63400a827506fa 0x464019802b00a6)) (q (w 0x12c4349810a801f 0x208416789f70502 0x90c22f881b1146 0x55c03b890100ba) (w 0x178c34585970406 0x1cc3d2864b0bda 0x3440078013026a 0x464008801d0582))))) (q (q (q (q (w 0x1532007c00b0002 0x29ec06287a902de 0x4e34586150862 0x101401680b51421) (w 0x22f407280eb0026 0x141a009c0730232 0x1c8c366842b0082 0x14ac396872b0e62)) (q (w 0x3c057801d0026 0x600880010232 0x1d42ab809b108d 0x3c0048000801f) (w 0x292000c03b0016 0x1240068055018e 0x1ec03084e1128e 0x74008803b0582))) (q (q (w 0x2c0d380168017 0x44000848d003a 0x38405c81828003 0x20402c804d0436) (w 0x16dc170807d0596 0xec03c801d0582 0x1b416d80e7010a 0x1f62005c0011152)) (q (w 0x14405d857f013a 0x39403480350602 0x90c03b82e10016 0x39c042804b00f2) (w 0x4454806d05b6 0x224401882bc8017 0x39416580590302 0x122400583311046)))) (q (q (q (w 0xec00e82c10b6e 0x90c03b82e1059a 0xb6c073808500f2 0x403388a900da) (w 0x22cc2bf81688017 0x90c17082cd089e 0x2c08c808500f2 0x22a403682db01ce)) (q (w 0xcc4111400f8002 0xb340058119001e 0x1e4121807705c2 0x1b416d80e7010a) (w 0x1382005c0011152 0x21403c800b0092 0x12c03682db01ce 0x1a000c0011152))) (q (q (w 0x8ba003c2090b5e 0x1224083400b8556 0x92c3dd86910bb2 0x1e003810a801f) (w 0x16d40da81990071 0x88c02780b70b56 0x4e12586cb058e 0x5e3bb803f0f01)) (q (w 0x16c38582cf10d9 0x219c1c0837d0362 0x1dbc3bc840906b2 0x394037800b0496) (w 0x178c30080ef01da 0x1a2c2cb801702ae 0x17b43fc806f1056 0x4008852b003a)))))) (q (q (q (q (q (w 0x4405380010112 0x2e00e80010582 0x1c9431980030f21 0x1c8c51086cd097e) (w 0x7439587310e5a 0x22400e82c1014e 0xe008800b0002 0x17c0d682cd106d)) (q (w 0x1a005c0f900ae 0x208c18983170396 0x195c3ec89c9011a 0x1e044824b0186) (w 0x20dc05980210025 0x4e12580890446 0x1ee40dd80e51419 0x6b442a858e802f))) (q (q (w 0xedc00782cd00da 0xb1a007c24b0112 0x6612588030032 0x18e416686f102b5) (w 0x27140e6806d0a2a 0xec400c81ad000a 0x195c26e80dd076a 0x14a43b2876b026e)) (q (w 0x92c00786f70ec2 0x40018089054a 0x1b2002c011003a 0x1024170867d08fa) (w 0x1dbc1f883ab0d86 0x3dc361400f8ece 0x1dbc1f883ab001e 0x1d6a007c76701aa)))) (q (q (q (w 0x1bc42b585170ba6 0x1dbc313867f001e 0x9143b387810dfe 0xd1a00cc001048e) (w 0x20143ad81390046 0x1bc438a800f0c3a 0xcdc0ac81570626 0x1dbc00c85e30f72)) (q (w 0x91c3b387810dfe 0x11f420440198002 0x56200dc67d01ee 0x1c5431387b901a6) (w 0x6c36182d501e6 0x17c0e18645008e 0x91c00c82cd00da 0x1bfc3b78001048a))) (q (q (w 0x1b0a00cc7670f02 0xb3416b806d0036 0x176419c833b0de2 0x4dc313800f045a) (w 0x1bfc3b780010032 0x4400280890f02 0x1600e80010006 0xeb409085850dc1)) (q (w 0x23b43af83a70bee 0x1ddc3be81370c06 0x1012007c0010112 0x1c072801300d6) (w 0x115a003c015008e 0x3741d684890792 0x195c00384b1117e 0x92c0078089026e))))) (q (q (q (w 0x118c37940078002 0x9c0058913000e 0x27c32082c1054a 0x92c04480170cae) (w 0x7400280110002 0x180c49640078006 0x15fc21d837510ae 0x1e043ad8a210dba)) (q (w 0x2243bc80010022 0x740008005000e 0x14e415f800c8003 0x442468895081e) (w 0x4001801d0582 0x3b0012 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h32 h39 h55 h64 h79 h95 h96 h97 h107 h108 h109 h115 h124 h125 h128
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
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1074,(R u107 Z2211 107),Z3686⟩,⟨(R u39 Z310 39),Z1282,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3880⟩,⟨Z575,Z1500,(R Z2938 u61 61),Z4010⟩,⟨(R (R Z824 u79 79) u96 96),(R u39 Z1868 39),Z3399,Z4164⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1120 82),Z2331,Z3761⟩,⟨Z399,(R u82 Z1334 82),(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨(R u15 Z622 15),Z1536,(R u124 Z2995 124),Z4036⟩,⟨(R u82 Z906 82),Z1955,Z3493,(R u82 Z906 82)⟩⟩,⟨⟨Z186,(R (R Z1181 u95 95) u119 119),Z2375,Z3809⟩,⟨(R u65 Z437 65),Z1381,Z2783,Z3935⟩,⟨Z695,(R u34 (R u1 Z1668 1) 34),(R u127 (R u125 Z3161 125) 127),Z4062⟩,⟨(R u115 Z962 115),Z2031,Z3553,(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1229 u96 96),Z2488,Z3848⟩,⟨(R Z509 u66 66),(R u124 Z1430 124),(R (R Z2907 u119 119) u128 128),Z3960⟩,⟨(R u15 Z779 15),(R u34 Z1801 34),Z3319,Z4133⟩,⟨(R u82 Z1011 82),(R u107 Z2094 107),Z3618,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u18 Z1083 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3704⟩,⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1290 18),Z2647,Z3884⟩,⟨Z593,(R u32 Z1504 32),Z2946,Z4017⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),Z3439,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1132,Z2338,Z3765⟩,⟨Z403,Z1345,(R u125 Z2731 125),Z3917⟩,⟨(R u15 Z632 15),(R Z1548 u96 96),Z3016,Z4043⟩,⟨(R u82 Z912 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3500,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1190 32),Z2446,Z3823⟩,⟨(R u65 Z446 65),(R (R Z1392 u95 95) u123 123),Z2799,Z3941⟩,⟨Z720,(R u34 Z1716 34),Z3177,Z4087⟩,⟨(R u18 Z971 18),Z2054,Z3589,(R u18 Z971 18)⟩⟩,⟨⟨Z281,Z1235,(R Z2539 u97 97),Z3854⟩,⟨(R u15 Z517 15),Z1447,Z2912,Z3984⟩,⟨(R u32 (R u15 Z783 15) 32),(R u34 Z1813 34),Z3327,Z4138⟩,⟨Z1038,(R u34 Z2119 34),Z3633,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1095 18),Z2285,Z3735⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1305 18),(R u115 Z2680 115),Z3896⟩,⟨(R Z614 u108 108),(R u32 Z1512 32),(R Z2962 u123 123),Z4025⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1924 34),Z3462,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1155 u31 31) u55 55),Z2345,Z3774⟩,⟨(R u1 Z411 1),Z1357,Z2755,Z3922⟩,⟨Z650,(R u32 Z1620 32),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),Z4049⟩,⟨Z934,(R u39 Z2014 39),Z3519,Z934⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1202 32),(R (R Z2459 u47 47) u64 64),Z3829⟩,⟨Z455,(R u32 Z1399 32),Z2804,Z3947⟩,⟨(R u15 Z726 15),(R u98 Z1736 98),(R (R Z3200 u61 61) u64 64),Z4101⟩,⟨(R u18 Z983 18),(R Z2058 u103 103),Z3596,(R u18 Z983 18)⟩⟩,⟨⟨Z288,Z1254,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R Z536 u43 43),(R (R Z1470 u31 31) u61 61),Z2920,Z3991⟩,⟨(R u32 Z789 32),(R u98 Z1828 98),Z3337,Z4146⟩,⟨Z1051,(R u34 Z2134 34),Z3641,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u82 Z1113 82),(R (R Z2300 u47 47) u61 61),Z3749⟩,⟨Z388,(R u82 Z1323 82),(R u124 Z2691 124),Z3902⟩,⟨Z618,(R u32 Z1516 32),(R Z2989 u60 60),Z4030⟩,⟨(R u18 Z890 18),(R u98 Z1943 98),Z3467,(R u18 Z890 18)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1177 u95 95) u119 119),Z2369,Z3800⟩,⟨(R u1 Z424 1),(R Z1367 u31 31),Z2776,(R Z3930 u109 109)⟩,⟨(R (R Z668 u79 79) u109 109),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),Z4057⟩,⟨(R u115 Z950 115),(R u39 Z2020 39),Z3538,(R u115 Z950 115)⟩⟩,⟨⟨(R u65 Z226 65),Z1215,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3835⟩,⟨Z491,(R Z1418 u60 60),(R (R Z2884 u55 55) u64 64),Z3954⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1746,(R Z3229 u128 128),(R Z4128 u109 109)⟩,⟨(R u82 Z998 82),Z2070,Z3614,(R u82 Z998 82)⟩⟩,⟨⟨(R u39 Z304 39),Z1273,(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨(R u107 Z554 107),(R u125 Z1480 125),Z2932,Z4000⟩,⟨Z814,(R Z1850 u108 108),Z3359,Z4158⟩,⟨Z1063,(R u98 Z2160 98),Z3663,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1076,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3688⟩,⟨(R u39 (R u15 Z315 15) 39),Z1285,(R (R u115 Z2644 115) u123 123),Z3881⟩,⟨Z585,(R u32 Z1501 32),(R u125 Z2943 125),Z4011⟩,⟨(R (R Z828 u79 79) u96 96),Z1877,Z3405,Z4166⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1121 82),Z2332,Z3762⟩,⟨Z400,Z1337,(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨Z628,Z1545,(R u124 Z3003 124),(R Z4040 u109 109)⟩,⟨(R u82 Z907 82),(R u39 Z1962 39),Z3495,(R u82 Z907 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1182,(R Z2376 u109 109),Z3813⟩,⟨(R u65 Z440 65),(R (R Z1389 u95 95) u123 123),Z2793,Z3936⟩,⟨Z716,(R u34 (R u1 Z1669 1) 34),(R u127 (R u125 Z3163 125) 127),Z4064⟩,⟨(R u115 Z963 115),Z2051,Z3575,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1232 u96 96),(R Z2511 u51 51),Z3849⟩,⟨(R Z510 u66 66),(R u124 Z1436 124),(R (R Z2909 u119 119) u128 128),Z3981⟩,⟨(R u32 (R u15 Z780 15) 32),(R u34 Z1802 34),Z3321,Z4134⟩,⟨Z1023,(R u107 Z2106 107),Z3619,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1087 18),Z2236,Z3706⟩,⟨Z329,(R u18 Z1293 18),(R (R Z2671 u51 51) u60 60),Z3885⟩,⟨Z594,Z1507,Z2948,Z4018⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z3445,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1151 u31 31) u55 55),Z2339,Z3767⟩,⟨Z404,Z1349,Z2733,Z3918⟩,⟨(R u15 Z633 15),(R Z1552 u96 96),(R u63 Z3031 63),Z4045⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3505,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1191 32),Z2453,Z3826⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),Z2800,Z3943⟩,⟨Z721,(R u34 Z1720 34),Z3197,Z4093⟩,⟨(R u18 Z972 18),Z2055,Z3591,(R u18 Z972 18)⟩⟩,⟨⟨Z282,Z1236,(R u34 (R u18 Z2551 18) 34),Z3855⟩,⟨(R u15 Z518 15),Z1452,Z2914,Z3985⟩,⟨(R u15 Z784 15),(R u34 Z1814 34),Z3328,Z4140⟩,⟨Z1043,(R u34 Z2125 34),Z3635,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1103 82),Z2294,Z3738⟩,⟨Z353,(R u18 Z1306 18),(R u124 (R u115 Z2681 115) 124),Z3898⟩,⟨(R Z615 u108 108),(R u32 Z1513 32),Z2965,Z4026⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z3463,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1156,Z2354,Z3793⟩,⟨(R u1 Z417 1),Z1361,Z2761,Z3923⟩,⟨Z652,(R u32 Z1623 32),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4051⟩,⟨(R Z940 u51 51),(R u39 Z2016 39),Z3521,(R Z940 u51 51)⟩⟩,⟨⟨(R u1 Z213 1),Z1211,(R (R Z2460 u47 47) u64 64),Z3830⟩,⟨Z462,(R u32 Z1400 32),(R (R Z2880 u55 55) u64 64),(R Z3951 u109 109)⟩,⟨(R u15 Z735 15),(R u98 Z1737 98),(R (R Z3201 u61 61) u64 64),(R Z4124 u109 109)⟩,⟨(R u18 Z984 18),(R Z2059 u103 103),Z3602,(R u18 Z984 18)⟩⟩,⟨⟨Z289,Z1259,(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨(R u107 Z542 107),(R (R Z1471 u31 31) u61 61),Z2922,(R Z3997 u109 109)⟩,⟨(R u32 Z794 32),(R u98 Z1829 98),Z3339,Z4147⟩,⟨Z1052,(R u98 Z2148 98),Z3642,Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1114 82),(R (R Z2302 u47 47) u61 61),Z3756⟩,⟨Z394,(R u82 Z1325 82),Z2692,Z3904⟩,⟨(R u15 Z619 15),Z1525,(R Z2991 u60 60),Z4031⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1944 98),Z3488,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z172,(R Z1178 u119 119),Z2370,Z3801⟩,⟨(R u1 Z426 1),Z1369,Z2778,Z3931⟩,⟨(R (R Z670 u79 79) u109 109),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u127 (R u125 Z3151 125) 127),Z4058⟩,⟨(R u115 Z952 115),(R u39 Z2021 39),Z3540,(R u115 Z952 115)⟩⟩,⟨⟨(R u65 Z227 65),Z1218,(R (R Z2485 u111 111) u128 128),Z3837⟩,⟨Z497,(R u124 Z1424 124),Z2897,Z3956⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1770 u43 43) u51 51),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63) u64 64),(R Z4129 u109 109)⟩,⟨(R u82 Z1007 82),Z2083,Z3615,(R u82 Z1007 82)⟩⟩,⟨⟨(R u39 Z307 39),Z1274,(R u115 Z2623 115),Z3875⟩,⟨(R u107 Z558 107),(R u125 Z1482 125),(R Z2933 u61 61),Z4007⟩,⟨Z816,(R u39 Z1854 39),Z3392,Z4159⟩,⟨Z1064,(R u98 Z2161 98),Z3680,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1077 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3697⟩,⟨(R u15 Z317 15),Z1286,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3882⟩,⟨Z586,(R u32 Z1502 32),(R u125 Z2944 125),Z4012⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1899 u97 97) u103 103) u109 109),Z3424,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z113,Z1126,Z2333,Z3763⟩,⟨Z401,Z1341,(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨(R u15 Z630 15),Z1546,(R u124 Z3004 124),Z4041⟩,⟨(R u82 Z909 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3496,(R u82 Z909 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1184 32),(R Z2380 u109 109),Z3814⟩,⟨(R u65 Z441 65),(R (R Z1390 u95 95) u123 123),Z2794,Z3937⟩,⟨Z718,(R u34 Z1714 34),(R u127 (R u125 Z3165 125) 127),(R Z4083 u109 109)⟩,⟨Z964,Z2052,Z3579,Z964⟩⟩,⟨⟨Z244,(R Z1233 u96 96),(R Z2512 u51 51),Z3850⟩,⟨Z512,(R u124 Z1440 124),(R (R Z2910 u119 119) u128 128),Z3982⟩,⟨(R u15 Z781 15),(R u34 Z1810 34),Z3323,Z4136⟩,⟨Z1032,(R (R Z2115 u97 97) u109 109),Z3620,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1089 18),Z2241,Z3726⟩,⟨Z332,(R u18 Z1299 18),(R u124 (R u115 Z2678 115) 124),Z3886⟩,⟨Z597,Z1509,(R u125 Z2955 125),Z4020⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z3452,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1153 u31 31) u55 55),Z2341,Z3771⟩,⟨Z405,Z1350,(R Z2749 u119 119),Z3920⟩,⟨(R u15 Z634 15),(R u32 Z1617 32),(R (R (R Z3042 u43 43) u51 51) u60 60),Z4046⟩,⟨Z917,Z2011,Z3506,Z917⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1197 32),(R (R Z2456 u47 47) u64 64),Z3827⟩,⟨(R u65 Z450 65),Z1394,Z2801,Z3944⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R (R Z3198 u61 61) u64 64),Z4095⟩,⟨(R u18 Z974 18),Z2056,Z3594,(R u18 Z974 18)⟩⟩,⟨⟨Z283,Z1247,(R u34 (R u18 Z2557 18) 34),Z3856⟩,⟨(R u15 Z524 15),Z1453,Z2915,Z3986⟩,⟨(R u32 (R u15 Z785 15) 32),(R u34 Z1815 34),Z3333,Z4144⟩,⟨Z1046,(R u34 Z2128 34),Z3637,Z1046⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1107 82),(R (R Z2297 u47 47) u61 61),Z3739⟩,⟨Z378,(R u82 Z1316 82),(R u124 (R u115 Z2682 115) 124),Z3900⟩,⟨(R Z616 u108 108),(R u32 Z1514 32),Z2971,Z4027⟩,⟨(R u18 Z886 18),(R u98 Z1936 98),Z3464,(R u18 Z886 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1167,Z2367,Z3794⟩,⟨(R u1 Z420 1),(R Z1363 u31 31),Z2762,Z3924⟩,⟨(R (R Z666 u79 79) u109 109),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),(R Z4055 u109 109)⟩,⟨(R Z941 u51 51),(R u39 Z2017 39),Z3524,(R Z941 u51 51)⟩⟩,⟨⟨(R u65 Z221 65),Z1212,Z2476,Z3831⟩,⟨Z486,(R u32 Z1406 32),(R (R Z2881 u55 55) u64 64),Z3952⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1739 98),(R u125 Z3209 125),(R Z4125 u109 109)⟩,⟨(R u18 Z985 18),(R Z2060 u103 103),Z3604,(R u18 Z985 18)⟩⟩,⟨⟨Z293,Z1262,(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R u107 Z547 107),(R (R Z1473 u31 31) u61 61),Z2926,(R Z3998 u109 109)⟩,⟨Z795,(R u98 Z1837 98),Z3341,Z4148⟩,⟨Z1053,(R u98 Z2151 98),Z3644,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),Z2329,Z3758⟩,⟨Z395,(R u82 Z1329 82),(R u124 Z2693 124),(R Z3908 u109 109)⟩,⟨(R u15 Z620 15),Z1532,(R u124 Z2992 124),Z4033⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),Z3489,(R u82 Z902 82)⟩⟩,⟨⟨Z184,(R (R Z1179 u95 95) u119 119),Z2371,Z3803⟩,⟨Z429,Z1370,Z2779,Z3932⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3152 125) 127),Z4060⟩,⟨Z960,Z2025,Z3542,Z960⟩⟩,⟨⟨(R u65 Z231 65),Z1224,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3840⟩,⟨Z498,Z1428,Z2904,Z3957⟩,⟨Z777,(R u115 (R u107 Z1780 107) 115),Z3317,(R Z4130 u109 109)⟩,⟨(R u82 Z1009 82),(R Z2088 u43 43),Z3616,(R u82 Z1009 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1277,(R u115 Z2630 115),Z3878⟩,⟨(R Z559 u79 79),(R u125 Z1493 125),(R Z2934 u61 61),Z4008⟩,⟨Z818,(R u39 Z1866 39),Z3395,Z4161⟩,⟨Z1065,(R u98 Z2163 98),Z3682,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1081 18),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3703⟩,⟨(R u39 (R u15 Z318 15) 39),Z1288,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3883⟩,⟨Z588,(R u32 Z1503 32),(R u125 Z2945 125),Z4015⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z3434,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z116 65),Z1129,Z2336,Z3764⟩,⟨Z402,Z1344,(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨(R u15 Z631 15),(R Z1547 u96 96),(R u124 Z3007 124),Z4042⟩,⟨(R u82 Z910 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3498,(R u82 Z910 82)⟩⟩,⟨⟨Z194,(R u32 Z1187 32),Z2435,Z3816⟩,⟨(R u65 Z443 65),(R Z1391 u123 123),Z2795,Z3939⟩,⟨Z719,(R u34 Z1715 34),(R u125 (R Z3175 u109 109) 125),Z4085⟩,⟨Z970,Z2053,Z3582,Z970⟩⟩,⟨⟨Z275,(R Z1234 u96 96),(R u115 Z2525 115),Z3852⟩,⟨(R u15 Z513 15),(R Z1441 u96 96),(R Z2911 u128 128),Z3983⟩,⟨(R u15 Z782 15),(R u34 Z1811 34),Z3325,Z4137⟩,⟨Z1037,Z2117,Z3632,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1094 18),(R (R Z2247 u43 43) u60 60),Z3733⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1303 18),(R u115 Z2679 115),Z3895⟩,⟨(R Z613 u108 108),Z1510,(R u125 Z2957 125),(R Z4024 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z3460,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1154 u31 31) u55 55),Z2343,Z3773⟩,⟨Z406,Z1351,Z2753,Z3921⟩,⟨Z643,(R u32 Z1618 32),(R u124 Z3112 124),Z4047⟩,⟨Z922,(R u39 Z2013 39),Z3517,Z922⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1200 32),(R (R Z2458 u47 47) u64 64),Z3828⟩,⟨(R u65 Z452 65),(R u32 Z1395 32),Z2802,Z3945⟩,⟨Z723,(R u98 Z1735 98),(R (R Z3199 u61 61) u64 64),Z4097⟩,⟨(R u18 Z981 18),Z2057,Z3595,(R u18 Z981 18)⟩⟩,⟨⟨Z287,Z1248,(R u34 (R u18 Z2560 18) 34),Z3857⟩,⟨(R u15 Z529 15),(R (R Z1469 u31 31) u61 61),Z2916,Z3989⟩,⟨(R u32 (R u15 Z787 15) 32),(R u98 Z1826 98),Z3335,Z4145⟩,⟨Z1048,(R u34 Z2131 34),Z3639,Z1048⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1109 82),(R (R Z2299 u47 47) u61 61),Z3741⟩,⟨Z384,(R u82 Z1322 82),(R u124 Z2690 124),Z3901⟩,⟨(R Z617 u108 108),(R u32 Z1515 32),Z2972,Z4029⟩,⟨(R u18 Z887 18),(R u98 Z1942 98),Z3465,(R u18 Z887 18)⟩⟩,⟨⟨Z146,(R Z1176 u95 95),Z2368,Z3799⟩,⟨(R u1 Z421 1),(R Z1364 u31 31),Z2767,Z3926⟩,⟨(R (R Z667 u79 79) u109 109),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u124 (R (R Z3121 u108 108) u123 123) 124),Z4056⟩,⟨Z948,(R u39 Z2019 39),Z3536,Z948⟩⟩,⟨⟨(R u65 Z225 65),Z1214,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3832⟩,⟨Z489,(R u32 Z1411 32),(R (R Z2883 u55 55) u64 64),Z3953⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3222,(R Z4126 u109 109)⟩,⟨(R u82 Z997 82),Z2064,Z3613,(R u82 Z997 82)⟩⟩,⟨⟨Z300,Z1267,(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨(R u107 Z548 107),Z1478,Z2928,Z3999⟩,⟨(R u32 Z796 32),(R u98 Z1838 98),Z3343,Z4151⟩,⟨Z1057,(R u98 Z2152 98),Z3651,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1119 82),Z2330,Z3759⟩,⟨Z398,(R u82 Z1332 82),Z2700,Z3909⟩,⟨(R u15 Z621 15),Z1534,(R u124 Z2994 124),Z4034⟩,⟨(R u82 Z903 82),(R u98 Z1949 98),Z3491,(R u82 Z903 82)⟩⟩,⟨⟨Z185,(R (R Z1180 u95 95) u119 119),Z2374,Z3806⟩,⟨(R u65 Z434 65),Z1375,Z2781,Z3933⟩,⟨Z681,(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3154 125) 127),Z4061⟩,⟨(R u115 Z961 115),Z2028,Z3543,(R u115 Z961 115)⟩⟩,⟨⟨(R u65 Z232 65),Z1227,(R (R Z2487 u108 108) u128 128),Z3841⟩,⟨(R Z506 u66 66),(R u124 Z1429 124),(R (R Z2906 u119 119) u128 128),Z3958⟩,⟨(R u15 Z778 15),(R u115 (R u107 Z1792 107) 115),Z3318,(R Z4132 u109 109)⟩,⟨(R u82 Z1010 82),(R u107 Z2093 107),Z3617,(R u82 Z1010 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1280,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3879⟩,⟨Z565,(R Z1494 u95 95),(R Z2935 u61 61),Z4009⟩,⟨Z821,(R u39 Z1867 39),Z3397,Z4162⟩,⟨Z1069,(R Z2166 u108 108),Z3684,Z1069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
