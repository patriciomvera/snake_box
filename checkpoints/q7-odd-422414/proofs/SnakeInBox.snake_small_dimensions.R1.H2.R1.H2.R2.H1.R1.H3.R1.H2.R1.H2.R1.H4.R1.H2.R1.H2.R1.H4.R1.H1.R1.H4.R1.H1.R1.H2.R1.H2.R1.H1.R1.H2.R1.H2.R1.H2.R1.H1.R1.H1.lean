import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95667175669776) (lf 90119) (lf 90119)) (lf 434211) (lf 99740291179273090748661770) (lf 131407411765419)) (node (node (lf 86321394720907) (lf 12483584058) (lf 86321394720907) (lf 86321394720907)) (lf 8633859947400709554314) (lf 132505178595533) (lf 16712114389)) (node (node (lf 10403111059) (lf 13825212494) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 118211661586583) (lf 3359007)) (node (lf 120407060603027) (lf 1441187618644951072) (lf 14832738461) (lf 3162451))) (node (node (node (lf 4764803079) (lf 10939990040) (lf 4764803079) (lf 4764803079)) (lf 1324083581899038754) (lf 1679437) (lf 130307900154029)) (node (node (lf 43433863553039) (lf 16107462768) (lf 43433863553039) (lf 43433863553039)) (lf 1062946280693907596) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 47830836387863) (lf 131956025983066) (lf 47830836387863) (lf 47830836387863)) (lf 8929061900174174208146) (lf 66526963769417) (lf 3162411)) (node (lf 85837127663781805736280076) (lf 827469) (lf 13060772240729089523746) (lf 3318163))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 15906480269) (lf 1974385)) (node (node (lf 113811198697607) (lf 136351119769646) (lf 113811198697607) (lf 113811198697607)) (lf 1071953480082833550) (lf 6241820755) (lf 3195139)) (node (node (lf 48932092846101) (lf 136355548954736) (lf 48932092846101) (lf 48932092846101)) (lf 11946737814) (lf 51133398212635) (lf 3473723)) (node (lf 53328528793629) (lf 14430101703) (lf 15235342503) (lf 3391851))) (node (node (node (lf 2885902347) (lf 11677319198) (lf 2885902347) (lf 2885902347)) (lf 58827026554891) (lf 8781650092566125265038) (lf 7718199347)) (node (node (lf 7674638256168252850316) (lf 12885688384) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524526737) (lf 5973401683) (lf 3326221)) (node (lf 972865490711117960) (lf 12550815914) (lf 999920078253801626) (lf 3293509)) (node (lf 106113677893777) (lf 14564270279) (lf 16712016041) (lf 3162487)))) (node (node (node (node (lf 9518817198302440800262) (lf 113259361976336) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 434221) (lf 113813212455051) (lf 1071986469458493610)) (node (node (lf 112710479093899) (lf 13825064995) (lf 112710479093899) (lf 112710479093899)) (lf 3020251149) (lf 132505178595473) (lf 1117027414004367540)) (node (node (lf 14161240211) (lf 133054732320846) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 972895731106496662) (lf 3490079)) (node (lf 120409073868947) (lf 12953452704) (lf 14967038159) (lf 3424599))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (lf 11745435815) (lf 5167996941) (lf 15906480301)) (node (node (lf 25840603750407) (lf 16644333688) (lf 25840603750407) (lf 25840603750407)) (lf 11142049619144025096206) (lf 133605361361107) (lf 16712007896)) (node (node (lf 10268893331) (lf 15704342624) (lf 10268893331) (lf 10268893331)) (lf 4094107701) (lf 136903762043093) (lf 3408175)) (node (lf 990879889489084564) (lf 1745097) (lf 827491) (lf 3473761))) (node (node (node (lf 9740205152083657170950) (lf 10469531676) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046766601) (lf 1504246261309063182) (lf 1657386792527724592)) (node (node (lf 927837190414786694) (lf 117660227125306) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688749) (lf 6241820693) (lf 3326211)) (node (lf 84628054252200188107210760) (lf 66524816023593) (lf 1558296054712582170) (lf 3309885)) (node (lf 35736342749201) (lf 963883583378350214) (lf 127558517047462) (lf 3539307))) (node (node (node (lf 10403029131) (lf 13825064990) (lf 10403029131) (lf 10403029131)) (lf 102816082665643) (lf 62127843434573) (lf 134706483585203)) (node (node (lf 1543675923) (lf 133053792796736) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 5839151175) (lf 3490065)) (node (lf 32437673631771) (lf 35738222026805) (lf 53332555817045) (lf 3293511)) (node (lf 105563922071696) (lf 15638077641) (lf 136904835670185) (lf 3342711)))) (node (node (node (node (lf 1204363) (lf 9664503824) (lf 1204363) (lf 1204363)) (lf 1384611) (lf 129207314800843) (lf 62129722712109)) (node (node (lf 112711552966797) (lf 14630469667) (lf 112711552966797) (lf 112711552966797)) (lf 4094009357) (lf 941365585509941392) (lf 205616728391766)) (node (node (lf 117108257235091) (lf 14362124374) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 53332287348821) (lf 3227941)) (node (lf 981886983818403986) (lf 614467) (lf 53332555735073) (lf 3211609))) (node (node (node (lf 9597689991) (lf 10201333784) (lf 9597689991) (lf 9597689991)) (lf 1433767) (lf 14027432139) (lf 16175194319)) (node (node (lf 81605370651179753903570950) (lf 113261375242286) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1360112928808026126) (lf 133605092909203) (lf 1999068)) (node (node (lf 14429659287) (lf 15704342629) (lf 14429659287) (lf 14429659287)) (lf 16443154611) (lf 136903762043033) (lf 3326257)) (node (lf 1288047087694594070) (lf 47834057990151) (lf 16040927459) (lf 3162467))) (node (node (node (lf 110511187435657) (lf 10469769244) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 122609573945487) (lf 1085498367919587536)) (node (node (lf 82209907356971112272592904) (lf 128655343566906) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 62126769446959) (lf 14295916693) (lf 3547567)) (node (lf 119307817394327) (lf 33539064422427) (lf 122610379350171) (lf 3473729)) (node (lf 35736342732817) (lf 7047028807) (lf 66528037642313) (lf 3285391))) (node (node (node (lf 11476787339) (lf 827422) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 53331750412305) (lf 134156727763122)) (node (node (lf 5570224147) (lf 14630469699) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 122610110882003) (lf 3211543)) (node (lf 50029859659795) (lf 35738221977629) (lf 53332555702301) (lf 3293515)) (node (lf 352291) (lf 8560262142083443769480) (lf 1630362445917470794) (lf 3219847)))) (node (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 1482921) (lf 1053962173398221003) (lf 132507057873101)) (node (node (lf 1171471) (lf 1335397) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 47834460741651) (lf 8120901689)) (node (node (lf 954862087519248530) (lf 136353804124246) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550824083) (lf 53332287348761) (lf 3162407)) (node (lf 33537051025421) (lf 630857) (lf 1585320401323098144) (lf 3473755))) (node (node (node (lf 11208351879) (lf 133051108442136) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 14832771277) (lf 16040943791)) (node (node (lf 96216999387271) (lf 11677769774) (lf 96216999387271) (lf 96216999387271)) (lf 131403519221927) (lf 1089990970819895442) (lf 1958111)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 1458342) (lf 977398781112287384) (lf 3211577)) (node (lf 1318945) (lf 13893181639) (lf 16040927399) (lf 3211625))) (node (node (node (lf 1138699) (lf 133051376877596) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 8781650092566125297862) (lf 1085497268139327664)) (node (node (lf 97317584773257) (lf 12885450816) (lf 97317584773257) (lf 97317584773257)) (lf 62126769446953) (lf 16443482325) (lf 3211529)) (node (lf 7969714099905612644488) (lf 1414163272302936090) (lf 120410684874907) (lf 3178821)) (node (lf 53330676293657) (lf 5436416009) (lf 16712081641) (lf 3506545))) (node (node (node (lf 13624500363) (lf 16643981342) (lf 13624500363) (lf 13624500363)) (lf 129204361715851) (lf 62128917192777) (lf 136905641320661)) (node (node (lf 82814444134824463330082835) (lf 16241279043) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607913) (lf 122610110881943) (lf 3522841)) (node (lf 50031738707987) (lf 35738222010417) (lf 14832853197) (lf 3457359)) (node (lf 1400995) (lf 58829979639883) (lf 131407546245323) (lf 85771570872336))))) (node (node (node (node (node (lf 155655) (lf 102264245534736) (lf 155655) (lf 155655)) (lf 368681) (lf 99740291233316286277107722) (lf 129207851638955)) (node (node (lf 95117487743115) (lf 12886237248) (lf 95117487743115) (lf 95117487743115)) (lf 8633913990596238000266) (lf 114912858316945) (lf 16712114357)) (node (node (lf 12013723795) (lf 13825253454) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497320592) (lf 122609976533143) (lf 3408159)) (node (lf 102814874558603) (lf 12953452704) (lf 995415378645057692) (lf 3277139))) (node (node (node (lf 1543626759) (lf 95667712540696) (lf 1543626759) (lf 1543626759)) (lf 1324080283297005574) (lf 5436448843) (lf 16175177933)) (node (node (lf 25840603750411) (lf 16241279011) (lf 25840603750411) (lf 25840603750411)) (lf 1433647) (lf 120410953392339) (lf 16712106216)) (node (node (lf 47830836371475) (lf 133055537627226) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 53332287234073) (lf 3309867)) (node (lf 121506840682651) (lf 827477) (lf 13060808269526108487714) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 95667980976156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670217) (lf 8707854109071898132620) (lf 1657386792527921232)) (node (node (lf 783705509597364358) (lf 105565599039546) (lf 783705509597364358) (lf 783705509597364358)) (lf 1071952929991475342) (lf 7852433491) (lf 3227907)) (node (node (lf 48932092846089) (lf 136355683172466) (lf 48932092846089) (lf 48932092846089)) (lf 35737953542169) (lf 50033349713947) (lf 3506491)) (node (lf 18144022437905) (lf 118211393151111) (lf 16040648871) (lf 3441003))) (node (node (node (lf 5033385995) (lf 12482723870) (lf 5033385995) (lf 5033385995)) (lf 58827831861259) (lf 8781650092016033906830) (lf 13651113095330339110962)) (node (node (lf 7674638256168252850312) (lf 12885729344) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849709) (lf 5973401671) (lf 3162383)) (node (lf 1269787) (lf 12550815898) (lf 990912328639266970) (lf 3342661)) (node (lf 106113677861009) (lf 15638012103) (lf 15638012073) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 117657408552976) (lf 1138823) (lf 1138823)) (lf 827437) (lf 129207314784459) (lf 1071985919098699946)) (node (node (lf 95118293082253) (lf 13825761358) (lf 95118293082253) (lf 95118293082253)) (lf 7315234859) (lf 132505178579089) (lf 991347)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (lf 63225878437907) (lf 999917878962077846) (lf 3522847)) (node (lf 120409073868939) (lf 12953452704) (lf 122610177982670) (lf 3473751))) (node (node (node (lf 4764917767) (lf 113259898847256) (lf 4764917767) (lf 4764917767)) (lf 11342766215) (lf 5436448781) (lf 1080994218401956012)) (node (node (lf 43432789794823) (lf 102266258800686) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417126) (lf 133604958691475) (lf 16443613405)) (node (node (lf 118207768879251) (lf 16107044960) (lf 118207768879251) (lf 118207768879251)) (lf 3825639445) (lf 119311441764505) (lf 3457327)) (node (lf 990879889489084556) (lf 1745101) (lf 860261) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 113260167282716) (lf 84122371432583) (lf 84122371432583)) (lf 11879653543) (lf 1504246261309030414) (lf 1657386792259289136)) (node (node (lf 927837190347636870) (lf 119859250413626) (lf 927837190347636870) (lf 927837190347636870)) (lf 35737416622121) (lf 14564368595) (lf 3350935)) (node (lf 84628054252200188107194376) (lf 66524816023577) (lf 1558295504352788506) (lf 3326269)) (node (lf 53328528793617) (lf 1646665) (lf 130857454583974) (lf 3244397))) (node (node (node (lf 11476770955) (lf 14362001438) (lf 11476770955) (lf 11476770955)) (lf 96218878664843) (lf 53331750412361) (lf 133605898215603)) (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (lf 106114751783057) (lf 5839151127) (lf 3522833)) (node (lf 50029859676187) (lf 35738222026797) (lf 53332555817037) (lf 3342663)) (node (lf 105563922038928) (lf 14027399305) (lf 1117024664621220008) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 128652524994576) (lf 1335435) (lf 1335435)) (lf 1417379) (lf 120410416439435) (lf 13429720636300764741676)) (node (node (lf 918828891648401546) (lf 14631067738) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 1080978823225868432) (lf 2039929)) (node (node (lf 99516339658901) (lf 128657222615126) (lf 99516339658901) (lf 99516339658901)) (lf 16308936883) (lf 48934106603545) (lf 3260709)) (node (lf 981886983818403978) (lf 680003) (lf 53332287299617) (lf 3277145))) (node (node (node (lf 11208302727) (lf 10201374744) (lf 11208302727) (lf 11208302727)) (lf 11745419399) (lf 14832738507) (lf 16175194287)) (node (node (lf 81605370723237347941498886) (lf 117659421818926) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510375) (lf 133605361344659) (lf 1933532)) (node (node (lf 14429642899) (lf 16107044965) (lf 14429642899) (lf 14429642899)) (lf 16443154581) (lf 136903762026649) (lf 3162419)) (node (lf 1288047087694594062) (lf 12027628456416746422278) (lf 15638225095) (lf 3309923))) (node (node (node (lf 900812294115631238) (lf 10469810204) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 122609439695047) (lf 1085498367919587504)) (node (node (lf 82209907429036952849072140) (lf 131953878499386) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688721) (lf 14832836821) (lf 3383707)) (node (lf 119307817394325) (lf 11584825526706189451290) (lf 121510733439131) (lf 3506497)) (node (lf 53328528777233) (lf 4899528713) (lf 66528037642281) (lf 3375473))) (node (node (node (lf 13624270987) (lf 15704342558) (lf 13624270987) (lf 13624270987)) (lf 129204227498123) (lf 62127843434513) (lf 133605831098546)) (node (node (lf 3422773267) (lf 786499) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 119311441748167) (lf 3277079)) (node (lf 32437673615371) (lf 35738221912093) (lf 12839352759550854397980) (lf 3342667)) (node (lf 417827) (lf 1663051) (lf 1630362445917470762) (lf 3416479)))) (node (node (node (node (lf 1006706695) (lf 85772107743256) (lf 1006706695) (lf 1006706695)) (lf 1482925) (lf 981897982156300426) (lf 132507057873069)) (node (node (lf 17043571204107) (lf 15704342563) (lf 17043571204107) (lf 17043571204107)) (lf 11879686285) (lf 63228026200147) (lf 66527500640313)) (node (node (lf 1237015) (lf 14630518874) (lf 1237015) (lf 1237015)) (lf 16308986035) (lf 66526426882073) (lf 3211559)) (node (lf 51129237069837) (lf 696393) (lf 1585320401323032608) (lf 3490139))) (node (node (node (lf 13355835527) (lf 136349643374616) (lf 13355835527) (lf 13355835527)) (lf 3825541159) (lf 15906513101) (lf 1958095)) (node (node (lf 113809185431687) (lf 128654538260526) (lf 113809185431687) (lf 113809185431687)) (lf 96218744414351) (lf 1089990970954113170) (lf 1949918)) (node (node (lf 31337759301641) (lf 133056611369066) (lf 31337759301641) (lf 31337759301641)) (lf 1458326) (lf 1117012018828214424) (lf 3277113)) (node (lf 18144022470681) (lf 14430052551) (lf 15637995687) (lf 3309929))) (node (node (node (lf 1812045835) (lf 136349911810076) (lf 1812045835) (lf 1812045835)) (lf 32438747504683) (lf 8191291231262545068174) (lf 1990771)) (node (node (lf 6493974569610265067656) (lf 113262583201856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 16443416725) (lf 3260681)) (node (lf 972865490711134356) (lf 1414162721943142426) (lf 999920078253867210) (lf 3195205)) (node (lf 53330676293649) (lf 7047159881) (lf 16175145161) (lf 3539313))) (node (node (node (lf 7453250302387237781643) (lf 11677319203) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167022219) (lf 53331750363153) (lf 136905641320629)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 119311441649815) (lf 3277083)) (node (lf 50031738707979) (lf 1441187618913452080) (lf 121510733389981) (lf 3490127)) (node (lf 1466531) (lf 50033081278475) (lf 131407546245291) (lf 9663922192))))) (node (node (node (node (node (lf 286727) (lf 105562780467216) (lf 286727) (lf 286727)) (lf 434217) (lf 120410416455883) (lf 1071986469458690250)) (node (node (lf 112709673787531) (lf 548899) (lf 112709673787531) (lf 112709673787531)) (lf 1417261) (lf 132505178595529) (lf 136905641074869)) (node (node (lf 14161207443) (lf 128656685744206) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497287824) (lf 999917878962176198) (lf 3440927)) (node (lf 120407060603019) (lf 1581232) (lf 14967070935) (lf 3342675))) (node (node (node (lf 2617368583) (lf 102264782405656) (lf 2617368583) (lf 2617368583)) (lf 11745435815) (lf 6241755211) (lf 16175177901)) (node (node (lf 43432789794827) (lf 16241680498) (lf 43432789794827) (lf 43432789794827)) (lf 26941189349391) (lf 133605092925651) (lf 16712106200)) (node (node (lf 47830836371463) (lf 136354072559706) (lf 47830836371463) (lf 47830836371463)) (lf 3825639475) (lf 66526963769369) (lf 3326251)) (node (lf 720662262378037388) (lf 11953940565911115726914) (lf 16309379299) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 102265050841116) (lf 13745036271623) (lf 13745036271623)) (lf 3825541129) (lf 1695823) (lf 1657386792527921200)) (node (node (lf 927820697673220230) (lf 12482797626) (lf 927820697673220230) (lf 927820697673220230)) (lf 1450033) (lf 6241853525) (lf 3260675)) (node (lf 84626873552489231146975240) (lf 66524816023605) (lf 1558296054712647754) (lf 3522875)) (node (lf 35736342749209) (lf 13893165191) (lf 130857454813382) (lf 3457387))) (node (node (node (lf 5033517067) (lf 12885426206) (lf 5033517067) (lf 5033517067)) (lf 90067113590792198824411146) (lf 1712209) (lf 134706483716307)) (node (node (lf 7674638256168252833928) (lf 128655746220096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 48934106488855) (lf 3244303)) (node (lf 17044376608787) (lf 12550750362) (lf 999919527894007962) (lf 3162439)) (node (lf 88521156264080) (lf 13490512009) (lf 136905372803273) (lf 3277175)))) (node (node (node (node (lf 1204359) (lf 119856431841296) (lf 1204359) (lf 1204359)) (lf 827445) (lf 120410282221707) (lf 1941613)) (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 132505178546321) (lf 991319)) (node (node (lf 7748434236364146507923) (lf 119861129461846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289920812058490978322) (lf 999917328870719638) (lf 3178789)) (node (lf 837755303000948874) (lf 12953452704) (lf 53332555800657) (lf 3539287))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 1384615) (lf 7315628109) (lf 16175194347)) (node (node (lf 43433863536647) (lf 105564793733166) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899417102) (lf 133605361377491) (lf 16376496348)) (node (node (lf 10268893319) (lf 16241279072) (lf 10268893319) (lf 10268893319)) (lf 4094074901) (lf 136903762043081) (lf 3506479)) (node (lf 990878240020267148) (lf 14228750536) (lf 893029) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 117658213859356) (lf 92918464454791) (lf 92918464454791)) (lf 11342766217) (lf 1504245711217672206) (lf 132507057856689)) (node (node (lf 1187857) (lf 12483035194) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 14832804051) (lf 3482023)) (node (lf 119307280507029) (lf 11511308765289616048152) (lf 122610379350227) (lf 3350935)) (node (lf 53330676293663) (lf 5436416071) (lf 130857051930790) (lf 3309933))) (node (node (node (lf 13624254603) (lf 14630469662) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 62127843434569) (lf 134156727894226)) (node (node (lf 1812127763) (lf 13825065027) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 5839052823) (lf 3424531)) (node (lf 50031738724379) (lf 35738222026781) (lf 53332555816989) (lf 3162443)) (node (lf 1335331) (lf 15638143177) (lf 1925227) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 131951059927056) (lf 1335443) (lf 1335443)) (lf 1482915) (lf 129206509461643) (lf 13429734148748914294828)) (node (node (lf 918828892453707914) (lf 786467) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 1728595) (lf 8121032793)) (node (node (lf 117108525703317) (lf 131955757547606) (lf 117108525703317) (lf 117108525703317)) (lf 102816485367955) (lf 53332287348809) (lf 3309861)) (node (lf 981886983751221386) (lf 811075) (lf 1585320401323098192) (lf 3359067))) (node (node (node (lf 13355786375) (lf 128653061865496) (lf 13355786375) (lf 13355786375)) (lf 1368199) (lf 15906480331) (lf 1958123)) (node (node (lf 96216999387275) (lf 119858445107246) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510351) (lf 981902380739747986) (lf 16376496348)) (node (node (lf 14429642887) (lf 16241279077) (lf 14429642887) (lf 14429642887)) (lf 134152566751380) (lf 136903761928345) (lf 3309875)) (node (lf 1288047087694561294) (lf 12027664485213765386246) (lf 15638225063) (lf 3342691))) (node (node (node (lf 900812294652502150) (lf 128653330300956) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749897) (lf 113813078204559) (lf 1085498367919390896)) (node (node (lf 82209907429036952849072136) (lf 133053390143546) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605713) (lf 16443449557) (lf 3457287)) (node (lf 119307280490633) (lf 1414163272303001642) (lf 121510733373595) (lf 3522881)) (node (lf 53330676293661) (lf 5973352521) (lf 62129453998121) (lf 3457393))) (node (node (node (lf 11476885643) (lf 16107044894) (lf 11476885643) (lf 11476885643)) (lf 102816082649227) (lf 62128917192781) (lf 13724918087123332661300)) (node (node (lf 5570256915) (lf 15704342595) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 119311441748119) (lf 3375385)) (node (lf 50029859659787) (lf 11658617006051033448476) (lf 14832853205) (lf 3359055)) (node (lf 811043) (lf 50033081294923) (lf 1630362445917274154) (lf 3383707)))) (node (node (node (node (lf 1543577607) (lf 10200793112) (lf 1543577607) (lf 1543577607)) (lf 98967590600866) (lf 1053955576194228362) (lf 15906726093)) (node (node (lf 25840603766799) (lf 15704809578) (lf 25840603766799) (lf 25840603766799)) (lf 15906250925) (lf 50033618214931) (lf 13872496542763149099064)) (node (node (lf 17044108140563) (lf 14630559834) (lf 17044108140563) (lf 17044108140563)) (lf 16308920467) (lf 66526963769429) (lf 3309863)) (node (lf 51131384569883) (lf 827465) (lf 1585320401054597152) (lf 3539291))) (node (node (node (lf 11208417415) (lf 10469228572) (lf 11208417415) (lf 11208417415)) (lf 2751782921) (lf 14027432077) (lf 1958063)) (node (node (lf 113811198713999) (lf 131953073193006) (lf 113811198713999) (lf 113811198713999)) (lf 1071953480082866342) (lf 1744981) (lf 3162371)) (node (node (lf 48929945346057) (lf 136355146301546) (lf 48929945346057) (lf 48929945346057)) (lf 11946737814) (lf 1794139) (lf 3359035)) (node (lf 18144022470673) (lf 118210990497927) (lf 16040878279) (lf 3342697))) (node (node (node (lf 1812062219) (lf 286750) (lf 1812062219) (lf 1812062219)) (lf 32438747488267) (lf 8781587041621250719886) (lf 7718330451)) (node (node (lf 7674566190327676371080) (lf 117660629778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91882494582086001678942224) (lf 9003002018649834406036) (lf 3293449)) (node (lf 972861642219094152) (lf 102816351084699) (lf 8191345281055680184474) (lf 3227973)) (node (lf 88521223381137) (lf 5973286921) (lf 16175145129) (lf 3391859))) (node (node (node (lf 9887797121270329483274) (lf 11678277678) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 6862972516324592599178) (lf 62128917192721) (lf 16443662549)) (node (node (lf 10403094675) (lf 117661569302606) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 122609976631495) (lf 3391773)) (node (lf 85232590957988797898440714) (lf 1441187618913452064) (lf 14832853149) (lf 3539279)) (node (lf 1859747) (lf 58829174300683) (lf 130307900334251) (lf 9663963152))))) (node (node (node (node (node (lf 548871) (lf 9664225296) (lf 548871) (lf 548871)) (lf 827433) (lf 129206509478091) (lf 1071986469458690218)) (node (node (lf 95118293049483) (lf 1335363) (lf 95118293049483) (lf 95118293049483)) (lf 4094009387) (lf 114912858284177) (lf 16443416757)) (node (node (lf 12013756563) (lf 131955220676686) (lf 12013756563) (lf 12013756563)) (lf 8855301943827363070096) (lf 999917878962176150) (lf 3473695)) (node (lf 120409073885339) (lf 1581216) (lf 14967070927) (lf 3359063))) (node (node (node (lf 4764852231) (lf 105563317338136) (lf 4764852231) (lf 4764852231)) (lf 96218610196615) (lf 7315497035) (lf 132507057627309)) (node (node (lf 43433863536651) (lf 16643981347) (lf 43433863536651) (lf 43433863536651)) (lf 25841409253391) (lf 118211795902611) (lf 136905574121688)) (node (node (lf 10256777027746147745798) (lf 827488) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4094074931) (lf 103972048106303450790821912) (lf 3359023)) (node (lf 8117288054694580748428) (lf 1679561) (lf 133056612294818) (lf 3440993))) (node (node (node (lf 9740205152083120300038) (lf 105563585773596) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046897705) (lf 1504246261309063238) (lf 13577312604388730732592)) (node (node (lf 927837190414786698) (lf 113262180548666) (lf 927837190414786698) (lf 927837190414786698)) (lf 35737416622125) (lf 5973385237) (lf 3293443)) (node (lf 84628054252200188107210772) (lf 35737953443865) (lf 1558296054712647706) (lf 3277117)) (node (lf 53328528793625) (lf 14430036103) (lf 130857454813350) (lf 3506539))) (node (node (node (lf 9597722763) (lf 548894) (lf 9597722763) (lf 9597722763)) (lf 90068884532266470469812234) (lf 53331750412365) (lf 134706483716275)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 5973401623) (lf 3457297)) (node (lf 17044376608779) (lf 102816283967642) (lf 1810525) (lf 3211591)) (node (lf 105563922071704) (lf 14564335817) (lf 136905372803241) (lf 3309943)))) (node (node (node (node (lf 1335431) (lf 9664462864) (lf 1335431) (lf 1335431)) (lf 10773348927599370633250) (lf 129206375243915) (lf 62129722712141)) (node (node (lf 112711552868493) (lf 14362632278) (lf 112711552868493) (lf 112711552868493)) (lf 3288702989) (lf 1080978823360118984) (lf 942167)) (node (node (lf 86321931657363) (lf 14362083414) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 1777753) (lf 3195173)) (node (lf 981870491076804746) (lf 581699) (lf 53332555800609) (lf 3178841))) (node (node (node (lf 79187223900077411688054791) (lf 119856968712216) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11745419399) (lf 6241755149) (lf 1974511)) (node (node (lf 43433863667727) (lf 11677491246) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899384334) (lf 120410953375891) (lf 1999084)) (node (node (lf 118207768879239) (lf 16643981408) (lf 118207768879239) (lf 118207768879239)) (lf 12148170901) (lf 119311441666201) (lf 3522863)) (node (lf 990879889489035404) (lf 1630279) (lf 958565) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 119857237147676) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 122609573945543) (lf 132507057660081)) (node (node (lf 82208726765350394861289480) (lf 12483076154) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416622097) (lf 16443416787) (lf 3514795)) (node (lf 88520954929289) (lf 1531963) (lf 122610379350219) (lf 3375425)) (node (lf 53328528777241) (lf 5973286983) (lf 1908841) (lf 3342701))) (node (node (node (lf 10403045515) (lf 786462) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 62128917192783) (lf 134156727894194)) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (lf 132503030849681) (lf 12617969311018801217558) (lf 3162391)) (node (lf 32437673615379) (lf 33539064504349) (lf 53332555767837) (lf 3244363)) (node (lf 319523) (lf 15638012041) (lf 59930564976683) (lf 3187075)))) (node (node (node (node (lf 89070240874630) (lf 133050571571216) (lf 89070240874630) (lf 89070240874630)) (lf 1417385) (lf 129207314768011) (lf 16175177963)) (node (node (lf 918828892453732493) (lf 1335392) (lf 918828892453732493) (lf 918828892453732493)) (lf 11611234445) (lf 50033618231379) (lf 8121032761)) (node (node (lf 954862087250813074) (lf 133055269191766) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213615283) (lf 66526963769431) (lf 3326245)) (node (lf 1286173) (lf 598083) (lf 12986944727638820388896) (lf 3391835))) (node (node (node (lf 10134610055) (lf 131951596797976) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 13758980237) (lf 16040943823)) (node (node (lf 113809185431691) (lf 11677728814) (lf 113809185431691) (lf 113809185431691)) (lf 97318524477583) (lf 1089988771796639890) (lf 16376496348)) (node (node (lf 963853893275631750) (lf 16643981413) (lf 963853893275631750) (lf 963853893275631750)) (lf 12013854871) (lf 1117012018962530504) (lf 3178809)) (node (lf 1288046537603203086) (lf 118211393167559) (lf 16040927431) (lf 3178857))) (node (node (node (lf 900812294652559497) (lf 131951865233436) (lf 900812294652559497) (lf 900812294652559497)) (lf 1044931881915957384) (lf 122609439662223) (lf 1085498367650955440)) (node (node (lf 97317584773263) (lf 136351925076026) (lf 97317584773263) (lf 97317584773263)) (lf 62126769446957) (lf 14564368533) (lf 3178761)) (node (lf 720660063086346376) (lf 1414163272303001626) (lf 122610245066907) (lf 3547567)) (node (lf 53328528744465) (lf 7047094345) (lf 13282196222757233557544) (lf 3482023))) (node (node (node (lf 13624369291) (lf 16241279006) (lf 13624369291) (lf 13624369291)) (lf 129205167055019) (lf 53331750395921) (lf 16712114419)) (node (node (lf 5570453523) (lf 16107044931) (lf 5570453523) (lf 5570453523)) (lf 106114751733905) (lf 122610110881991) (lf 3424537)) (node (lf 50031738740763) (lf 1581121) (lf 121510733455517) (lf 3408207)) (node (lf 1368227) (lf 58829174317131) (lf 1630361895557480490) (lf 83572547584016)))) (node (node (node (node (lf 2617319431) (lf 10200834072) (lf 2617319431) (lf 2617319431)) (lf 1368103) (lf 1053962173263995018) (lf 15906726061)) (node (node (lf 43432789811215) (lf 16107044899) (lf 43432789811215) (lf 43432789811215)) (lf 15906218125) (lf 63228026183699) (lf 136905641238745)) (node (node (lf 17044108140551) (lf 128657491050586) (lf 17044108140551) (lf 17044108140551)) (lf 133603213598867) (lf 53332287332377) (lf 3326247)) (node (lf 85837127663781805736280084) (lf 696397) (lf 1859683) (lf 3244381))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (lf 7046766631) (lf 15906611405) (lf 16040714415)) (node (node (lf 113811198697611) (lf 133052584837166) (lf 113811198697611) (lf 113811198697611)) (lf 1071953480082866318) (lf 5973385299) (lf 3187075)) (node (node (lf 48932092846103) (lf 133057014022256) (lf 48932092846103) (lf 48932092846103)) (lf 1360022) (lf 51133398278219) (lf 3391803)) (node (lf 35736342749213) (lf 13490512007) (lf 16040878247) (lf 3359083))) (node (node (node (lf 2885804043) (lf 1335326) (lf 2885804043) (lf 2885804043)) (lf 58827831894059) (lf 8781650092566125297806) (lf 7718330419)) (node (node (lf 7674638247921714299016) (lf 119859653066816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783085) (lf 1761367) (lf 3293453)) (node (lf 972865490711134344) (lf 102816283967642) (lf 999920078253867162) (lf 3260741)) (node (lf 106113677893785) (lf 14027399367) (lf 16712016073) (lf 3277173))) (node (node (node (lf 9887797121271134789642) (lf 12482723875) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8633913991695816810658) (lf 101553901283135817486237712) (lf 16443662517)) (node (node (lf 12013707411) (lf 119860592590926) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497320616) (lf 122609976631447) (lf 3490077)) (node (lf 102814874558611) (lf 1441187618913386528) (lf 14832803997) (lf 3211601)) (node (lf 368675) (lf 99739700883462732043010058) (lf 130307900137643) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22da4a2c4ad0a09 0x184a4a3c80f05a6 0xb6c45649498b5a 0xb44402494b85a6) (w 0x111a4a5c94b1002 0xf9c1d6494d88de 0x118c1ef845e929f 0x254e3fa870092a3)) (q (w 0x1fd43a749558e9e 0x24ac292883692af 0x5dc0d849599282 0x21e446b81cd12b7) (w 0x1c4061495d924a 0x2586080836292bf 0x1d4a3aac6d10ea9 0x258e38483810d9e))) (q (q (w 0x23323f5c7ed0fd5 0x16942e2496582ee 0x25a629783ac92cf 0x16724b5c7f50e4d) (w 0x254c3d1496d839a 0x25b24b8c1b512df 0x1fd439e497392de 0x21d423e87fa8e7b)) (q (w 0x1d843d0871492eb 0x25e61d28977841e 0x156a4abc9570e4d 0x93c2f5497b8822) (w 0x25fe256855a92fb 0x253a4c0c03708c1 0x261623089838862 0xeb24c3c7f50fa5)))) (q (q (q (w 0xeb24c4c483090e 0x1b44385498b8812 0x1d743f187ca8e17 0x1ba2309c3a50c26) (w 0x26363ec86e98f5a 0xd924c7c2770585 0xab40b1899184b2 0x1c0439389938366)) (q (w 0x8bc19f46d38da6 0x18124cac12d0e4f 0xc6c1b049978cca 0x266e16883809333) (w 0x2676490856d10ad 0x267e39587d70e0d 0x25024d0c36d10ad 0x1a3449749a38d1a))) (q (q (w 0x269e08d833a934b 0x16724d4c68d11d5 0x6ca4d5c47d03ae 0x26be0e689ad82ee) (w 0x26c6460868d1165 0xab24c2c98508c5 0x218443189b384be 0x7340e4880e936b)) (q (w 0x167434d864a936f 0x1d3c3d187d30702 0x7ec18f80168d37 0x1a2c2d28922863f) (w 0x1c343f787329373 0x1912399c20f061a 0x1524ddc2cd0ba6 0xf9c28549bd8066))))) (q (q (q (q (w 0x170c28549bf87be 0x267c0d949c18d76 0x271614c86ae9387 0x19424e3c73d0e9d) (w 0x132c4c149c98c2e 0x273611885c69397 0x239c456862f0bb2 0x14c435449cf91d6)) (q (w 0xdfc4aa81b493a3 0x2756447801693a7 0x1d4c4ebc7ad0f55 0x1de63eb877893b3) (w 0x1cb43bdc7ad0ef5 0x27764b7859a93b7 0x1e8c3cac7f50f29 0x2786367874293bf))) (q (q (w 0x1e6a4f1c7f30e7d 0x224c00b49e193c2 0x220e44180169127 0x5a44bc897002d) (w 0xf0422c48819102 0x279e12f887293cb 0x27a62bc84050ac1 0xaf24b4c52b12d1)) (q (w 0x27641bf49eb8462 0x1cae366872a93db 0x6424f7c751055e 0x1e220c8c1930022) (w 0x1fd43c341938fda 0x1c064c387008f0f 0x1e2632586d10fb5 0xd024f8c6d10e5d)))) (q (q (q (w 0x15e41d649f38462 0x1c26367870893eb 0x83c39c87f10e1d 0x26964d2890e93ef) (w 0x1b3e36787ab0b35 0xe92447c88f0439 0x1a3446b49f98eb2 0x1a3443c49fb9192)) (q (w 0x1b2c38b49fd90d6 0xcac4bb46cb841e 0x1bc161432b874a 0x25de33b86a48e2f) (w 0x27fe1c2829506c1 0x28061b1807506c1 0xabc501c96b0f45 0x1942503c59b140b))) (q (q (w 0x1a2c4744a098c46 0x23a2506c8eb1417 0xe12507c8dd0d1e 0x19dc3374a1185da) (w 0x28562d286069427 0x1dd250bc9ef06fd 0x286e3d18a198fea 0x1fcc3cb4a1d8896)) (q (w 0x28861e08460943f 0x1c1a511c6770d41 0x289e2258a258ef2 0x1952514c5d91229) (w 0x289c0da4a2b8c46 0x116403980c2945b 0x104c2ad4a2f88c2 0x8c431e85ca9463)))))) (q (q (q (q (q (w 0x28d611882c29467 0x2fc31f845f00f2 0x21641b688d4946f 0x28ee4b181b49473) (w 0x24dc4fbc9f70699 0x9d438b8364947b 0x21f400b47178d72 0x28fe3bc844a90fb)) (q (w 0x462445c88b002d 0x5ac48d4a41865e 0x267c0da4a4390a2 0x129c2834a45855e) (w 0x93c32b4a478a56 0x292e18783609493 0x4a4526c3190675 0xf9c1f68656949f))) (q (q (w 0x294e218849294a3 0x2956230846307ce 0x192c52bc6cd0fa9 0x1dc30485a694b3) (w 0x22cc28b88c094b7 0x12142ed83f094bb 0xea41d5849287e3 0x1efe3fa87be94bf)) (q (w 0xe023fac3c508c1 0x27bc1c04a61859e 0x29963f786bc94c7 0x299e10780090e1a) (w 0xdfa3eec7f30fb9 0x22534c2ad12ae 0x118235ec6bf0d7a 0xa5414146bf807e)))) (q (q (q (w 0x29b63f9872894d7 0x271c1ac473f8e7e 0x235c12f88c0938f 0x29c624283ac94df) (w 0x182a368c6d10e89 0x118a3a2c07500ee 0xfa42484a738822 0x182a53ac6530caa)) (q (w 0x1dd253bc07100e6 0x1b343a84775930e 0x261e26c85828d9b 0x1ab2366c6cd0fa9) (w 0x15d44fa47d58c2e 0x1a2253cc55b13eb 0xcc43584a7b89aa 0x29fe3eb87c494fb))) (q (q (w 0x1f02540c25f0be9 0x133c25b4a838fe6 0x2a1e30686b2950b 0x1f02544c5db0ca1) (w 0x183432847c194da 0x2a2e26c86b294db 0x1e063ac87ef0f01 0x1ac23b6c7ef0ed9)) (q (w 0x195c4734a8d8d02 0x22f41678814951f 0x2a4e15182d11523 0x1592548c94b1521) (w 0xf042314a95895a 0x18ec4f24a978c76 0xf4020850c93cb 0x2a6e26983ac9533))))) (q (q (q (q (w 0x26fe21c89bf0a0e 0xc1a54ec3b708b1 0x272c2854a9f8436 0x2a861e1850c9397) (w 0x230a551c3090681 0x13341d64aa584be 0xc1410b8302954f 0xc162e786a88607)) (q (w 0x1cba554c2790585 0x208400b472f8f12 0x2453287588f13 0x84400b4759874a) (w 0x208618d83408423 0x1ab2532c31b06cd 0x5b44264aab89aa 0xf841e44aad921a))) (q (q (w 0x27b64f68598955f 0x1f62558c47d0b39 0x12b42834ab38f5a 0x18dc2088458956b) (w 0x285631a8a14956f 0x2ae60d8896f0b31 0x2aee2ad81630ace 0x2af62568585152a)) (q (w 0x2afe2b284330abd 0x19ca560c1210361 0xc4419d4ac38636 0x2b1e3f98702958b) (w 0x2b261fa83fb0eb1 0x2b2e1f483df0b95 0x1072566c5a50cd9 0x2b3e2af855b00ee)))) (q (q (q (w 0x2b4619886690d11 0x1652569c2f90ca5 0x2b5623784491436 0xd601a83e500a9) (w 0x1ae456bc5d90cad 0x2b6e0ef838695b3 0x256c3cbcac70f2d 0x1d62563c1770a92)) (q (w 0x152224ec49d092e 0x1e6256ec3f902d6 0xd823e2c7c50fae 0x25bc2ce4adf8662) (w 0x11c4571c1b315c3 0x5a40d84ae5813e 0xeb4251841a95cf 0x384018805495d3))) (q (q (w 0xf04286403181ca 0x1bc22f4aeb8b12 0x277c2cc4aed80ee 0x1eaa578c54715df) (w 0x286c22347ab9566 0x2b840d84ab38b3a 0x2bd6237864295e7 0x2bde11685dd0b8d)) (q (w 0x169457cc67d0cd9 0x2bf6235859c95f7 0x22f257fc2f70715 0x71c4114b0188de) (w 0x2c16115833e9607 0x119c3b1c7630749 0x2c260ad8822960f 0x166a585c1311045))))))) (q (q (q (q (q (q (w 0x25bc0d84b0d88ca 0x141401f8506961f 0x117c01d84589623 0xf0c01b84629627) (w 0x1eac2ca4b159542 0x1dd43214b178c86 0x2c6e237894d1633 0x1aa258ec2f90709)) (q (w 0x25bc0d94b1f8a1e 0x2c8e0bb8af29643 0xeb2592c46f0c91 0x2ca657d8b278c3a) (w 0xe2a595c9df0b35 0x22b44008b2d85fa 0x2cbe0dc81cd0396 0x1aa2598c1050675))) (q (q (w 0x8b42e34b338bc2 0xc4c3374b358bc2 0x132c3524b378cf6 0x2ca430e8677075a) (w 0x1d763ae83a49673 0x17142e380410791 0x2cf61e285cc9677 0x2ca459384a51361)) (q (w 0x25f42e64b299672 0x173c321497d8b8a 0x2cfe2ec86a09673 0x1ab25a0c1771155) (w 0x2c0c4304b438cee 0x9641f986089607 0x2d1e0bb835a968b 0x19c25a4c0410a11)))) (q (q (q (w 0x15225a5c67b0626 0x4c429d4b4d82ee 0xe925a7c5050a1a 0x18b435d47618ec2) (w 0x2d4e50d859a96a3 0x2d5e04f8b558892 0x16723c0c7810749 0xbf44004a1d943a)) (q (w 0x2d660e681cb115a 0x15923cdc7ad0f35 0x45426e4b5b8316 0x2d762ba86ac89bb) (w 0x181c30280790835 0x22b41a58b0a96bf 0x2d862b386ac9617 0x118a5b1c77b0895))) (q (q (w 0xf042824b658c06 0x2da621986b296cf 0x16943028afb075a 0x194257dc6351652) (w 0x27c0d94b6b8bb2 0x2dbe1d7844a96db 0x2dc619d803d0671 0x27c513ca270365)) (q (w 0x26f612689bc96e7 0xc8207fc0ff1481 0x7f42d3432183f6 0x9f60fc827c8b4f) (w 0xa0a13fc1f904fd 0x7e4140428383f2 0x27a62c389e88503 0x2792520c5851529))))) (q (q (q (q (w 0xddc54849e58b12 0x29ae0fc8a6a9523 0x100a1dac38f0769 0xe4420044038722) (w 0xffe1c883fe8803 0x175a133c1f104cd 0x16bc33a45d78b56 0xc360f9830c8b5f)) (q (w 0x128230ac5ad0c29 0x7c413244a18726 0x88e0f7822284cb 0xeca110c1ef0441) (w 0x7d42d143b3871e 0x16860fa85a08b47 0xfc233ac12b148d 0x161c51843f18772))) (q (q (w 0x291e2c48aa09463 0x25ea54ac12d1609 0x7cc399497b8b0e 0x28f64538a3c8e67) (w 0x2b2252dc1fd14b5 0xe4c24e4aa18722 0x1b1e3638008893b 0x22364c6c90011)) (q (w 0x1b0c00446c18d82 0x2636280088d87 0x3e2017c6d5005d 0x1c3410740f98dda) (w 0x1b56387820e8d8b 0x83a376c711041d 0x1c54107470d8e26 0x1c3e3ad83a4841f)))) (q (q (q (w 0x1a421d2c75f0749 0x1f9c34847118fca 0x1c563f486908e27 0x1bf2348c7e10d21) (w 0x1fb437b46fd8fe6 0x3e63f680f88def 0xba373c7d70dcd 0x1eb437f402f8fae)) (q (w 0x1bae3ab86ea8dff 0x1ec237cc7570df1 0x1fbc3b247578fde 0x1b8e3f786e28eb7) (w 0x1c62377c7ef0ddd 0x1fbc39047198fde 0x1a463f786908e43 0x1b52360c7f10d81))) (q (q (w 0x1fc438746d58fe2 0x1b0e3f186c28e1f 0x1d72376c7e30dd9 0x1f4436d475d8fc6) (w 0x263e880088db7 0xe92386c7d10e19 0x1e8436e43a58fa2 0x1b7e3d086de8dbb)) (q (w 0x1dc23afc7a10ed1 0x1e8436347658f42 0x1d863d087608d8f 0x1c7a370c74d0dc1) (w 0x1d34392471f8e9a 0x1cc63a687308e4b 0x1b223a5c74d0e95 0x7dc00b46c98e9a)))))) (q (q (q (q (q (w 0x85610a801683ef 0x5a0fec1fd002d 0x7e400b41ed83da 0x7ee0fd801683f3) (w 0x5a109c213002d 0x226400b474d910e 0x1dc642f80168ed3 0x5a3d0c8a5002d)) (q (w 0x210400b47ad9142 0x1f4645480168f63 0x5a3ebc89d002d 0x3c10e40178ffe) (w 0x4e009821c801f 0x168a00ac0150439 0xe542d0421d872a 0x8762d4821c8b43))) (q (q (w 0x2b422d0c5a90b41 0x1d452d45a3899e 0x1f8e0e58ae48fc3 0x1f96009800f03f5) (w 0xa023f3c43f0ca9 0x4241b147e980ea 0xc3436387348fdb 0x1fc610f833e8fdf)) (q (w 0x19ca3f9c40d0ac1 0x6ca3ffc66f099e 0x217e2268841944a 0x2182443c62f0d75) (w 0x1cc20f48998366 0x22862308459113b 0x1b22452c7970a95 0x22a60da81250246)))) (q (q (q (w 0x12d252dc679167d 0x42c25a4ac9820a 0x87436487b495a3 0x2c16364878495cb) (w 0x4c00a800f10f9 0x2106420844896eb 0xcea5bbc09f08e6 0x2a0c2f84b798612)) (q (w 0x2df61e3887c96f7 0x2a825bfc3c70a19 0xebc2234b81893e 0x2dee5bd87769707) (w 0xdf25c2c7970a8d 0x1dd42234b8792aa 0x136c0d44b898c86 0x58c0b586b11086))) (q (q (w 0x2e360d888609717 0x22b4585834b1611 0x2e3e08d850a9613 0x2e46356860d0c85) (w 0x269a5c9c03903ed 0x1d843dd4b958612 0x2e66039887c972f 0x141c588810110f9)) (q (w 0x40403b887c9737 0x141c588855b0abe 0x2c4c43e4b9d8946 0x14a2acc55915da) (w 0x1a92029c15d045a 0xfcc2ad4b138d02 0x2e8630d8652973f 0x2e8e1c086cd0c95))))) (q (q (q (q (w 0x19f45d2c5670d61 0x9c5824ba7875a 0x112413180f50942 0x111c45585450a92) (w 0x167c18d83f90bee 0x2bec33686711176 0x1efc4d8868d094a 0x16543d18a190f2a)) (q (w 0xeb425e867d174e 0x22fc460887b115e 0x22b2131c8bd08de 0x17c2582c1cd070e) (w 0x25f43df859f150e 0x2acc2ce83af0f46 0x11bc35c8861160a 0x2aca5d4c3f9117a))) (q (q (w 0x141c1d781311606 0x6aa581c46f0a0a 0x152c43e81630112 0x1e8c2858795026a) (w 0x2c14559859d075e 0x2c0c24a84b110c2 0x159c2b688431752 0x22d41fc88bd08de)) (q (w 0xed41cd84a09607 0x3d4364876b0f0a 0x15142a4802700ba 0x28643ca8ba9929a) (w 0x2c0c2ca8ad50f46 0x22fc43d88af07f2 0x22d413188bd08de 0x103c5be4b0389be)))) (q (q (q (w 0x18d4258860512fa 0x22ec5948afb0b4a 0x98c45f89b11606 0x1aca131c8b1116a) (w 0xa2c30a4b038ace 0x1aca5bec5f70be2 0x2eb62b38bab8c46 0xeb45d7c67d0d61)) (q (w 0x2ece2b38bad1763 0x1aba5dac1d513d9 0x2b744304bb78c46 0x11c42cb87a30f2a) (w 0xbd4456880103aa 0x210c2ee8b7505e6 0x10e42c086510caa 0x188c5db867f0d66))) (q (q (w 0x1e0425045978c5e 0x3d423584670f03 0x275c2a285490b2a 0x18342f887c70f36) (w 0x1294336859f0d5e 0x165c1d684bd0cfa 0x22bc45c83f91766 0x18122cbc4df117e)) (q (w 0xeb42d28b6996d2 0x2ca457d862d094a 0x165e45f85971176 0x26c25dcc3f90a89) (w 0x22d445882630b2e 0x165e01383b484c7 0x2eee2378449129a 0x2d6632a8b5910c1)))))))) (q (q (q (q (q (q (q (w 0x2ef62ca859908ca 0x230445b868b04c5 0x2efe34588c084c7 0x2f0601386c90ed5) (w 0x11245dd849f00ba 0x11bc2a28549129a 0x15fc2c083ac9787 0x210c5e3c6b3178b)) (q (w 0x210a5e5c1c11793 0x2e2e56e8b8b0afe 0xe0458483330d5d 0xbf417a8b75115a) (w 0x195440082c505f6 0xcce2cd846508e2 0x2184584c16b1791 0x12542a24bc98a92))) (q (q (w 0x1f4c1d787950a12 0x1a543218b890262 0x183459488bb07f2 0x2e2623785251046) (w 0x125430283f30a89 0x2f3657d85a50c6a 0x2f3445d83f91791 0x2f2e5e58860979f)) (q (w 0x2f4650f87a50b36 0x22d42378b89179e 0x1e6c5c585489713 0x167c43085f10f8e) (w 0xfe433e84a50cda 0x2ca431188bb075a 0x2f2c1994b8b8c1a 0x1e7450f87550f4a)))) (q (q (q (w 0x22f45c5862f179e 0x297445a88b11712 0xcce5df88bf1182 0xfe434a8b191775) (w 0x14843068b291176 0x22f43598b198a2e 0x1d9c2c68567117e 0x22bc45c856b0e1e)) (q (w 0x13725c4c5210a3a 0x111a26ec67d094a 0xeb25c5c4490b2e 0x2e2426e8bad975a) (w 0xccc2b3856d1086 0x14944118bbf117e 0x230445b826314ba 0x1b22131c8b51162))) (q (q (w 0x9c199c76b01ea 0x15142a48b8980c2 0x17d456a8bbb129a 0x2c5c45d85d107f2) (w 0x21ec457860d1652 0x1a345e78bcb88de 0x1e8c3df87951432 0x11bc2ca868b117e)) (q (w 0x230445e88b70a1e 0x2eec10e8b7a97a7 0x1c3c3b087670f66 0x1674582886096f7) (w 0x174432187d913ae 0x2ca445d83f916f6 0x230445788b90c1a 0x22fc26f88bd08de))))) (q (q (q (q (w 0x2f56116833e9777 0x2eec3594bd78262 0x22fc5d383ab0a6e 0x159c2b58569177e) (w 0x143c45888b717a6 0x2aae2698aaa974f 0xeb433e84d30d61 0x13c435d4bbb8c46)) (q (w 0x1e8c3ca8bc897a7 0xbd45ba4bd98b2a 0x11c432a880105f6 0x22ec1fc8bd908ca) (w 0x2edc33f8bd315f6 0x2aac1d6850f0c5e 0x2eec55585371776 0x22c445b8bbf117e))) (q (q (w 0x14de45a8263174e 0x2ec645f86231761 0x2efc5d88aab1759 0x98c5d385370ace) (w 0x127c3ac4263916a 0x1d9c2cb45378936 0x16343878449088e 0x7641be45978a42)) (q (w 0xebc24a8504974f 0x12e25d6c94d0a8a 0x2ec62858505020a 0x18bc5dbc5db0b89) (w 0x2cbc4304bbb8776 0x2f4e1dd85c4965f 0x2184582c1b91609 0x1f644eb859b17b7)))) (q (q (q (w 0x11bc30686950c86 0x2f3c0dc8b2a97bb 0x22fc29e844504c6 0x16945af4b2b977e) (w 0x1e542a283f91176 0x2184582859b0f46 0x142c28486b9092a 0x4c459583a70776)) (q (w 0x143c29e844517ba 0x208c5df88bf14ba 0x22f423788c10a4a 0x2f7e1d38b5e97bb) (w 0x19425f0c5a51775 0x194a5f1c3e307be 0x2ca25f2c65507d2 0x170419f4be797c2))) (q (q (w 0x1294336850917d3 0x4c431183ad0cfa 0x1424335833a97d7 0x2fac5dd83bb17db) (w 0x17325f5c131117e 0x21f45f7c3c7046a 0x2d7c57d840f0962 0x18bc2d28be10c0a)) (q (w 0xbf41c088ac97e3 0x19544008755058a 0x11942c984710f3a 0x1a6445f8b2b179e) (w 0x208c5ee8beb0c5e 0x143c52e88c10a4a 0x2fb45dd4593977e 0x4c45f5859317c6)))))) (q (q (q (q (q (w 0x22fc52e850f0c5e 0x23042928823177e 0x18d44b3459397ba 0x25345c48b8a92cf) (w 0x17d456a85450a92 0x173c4b388bb07f2 0x2f2c58b83cb0776 0x11bc43d88af0c1a)) (q (w 0x16945ef8bcc9657 0x2b525c4c53d0c6a 0x2e2445d83f91752 0x28643ca87bf1656) (w 0x16544d8868d0f46 0x111443d88af08de 0x164c5df88bf1182 0x2e2631183ac9657))) (q (q (w 0x2f9c5f84ba9897a 0x9c07a8ae49797 0x15242a285f100ba 0x1e543df84470892) (w 0xfe42ca87a31432 0x3d45d4878095cb 0x22bc45c85490a8a 0x98e0dc82629753)) (q (w 0x2ea450f87a50b32 0x2cbc2cc4ba98a7a 0x167c2f887c713ae 0x11ac2338ba91776) (w 0x21ec457860d15ca 0x22ec1fc868d0b26 0x22f44d888c11796 0x14f45df88bf1656)))) (q (q (q (w 0xe6c5c54ae5888a 0x1b043c187670942 0x17401380f50012 0x111c22485490a8a) (w 0x16543d18a190f2a 0x1e0e189833a8737 0xbf434e8b751616 0x19542e785dd05ea)) (q (w 0x1fac31788c10ca2 0x1e042618bbd0f4e 0x22e42a4854501ea 0x22ec1fc862f115e) (w 0x111429e88bf1796 0x2d642cc87a30f2a 0x11ac23384711002 0xfe4572839b08ca))) (q (q (w 0x1a343178bcb1176 0x164c59588bd1362 0x2304222887b115e 0x130e5df88bf0a7a) (w 0x18d42c9c5a50c09 0x2dd408981588d3b 0x20042f183ef03ba 0x22ec5b6861f12ce)) (q (w 0x165c43083f90a82 0x1f6c3e9870b1432 0x183458c86430776 0x145c287856d1086) (w 0x1494411858d0b1e 0x22e4290870f0ece 0x1acc2b4856b115e 0x163e45f8567117a))))) (q (q (q (q (w 0x165c3bb8a8316f9 0x19045e588bb07f2 0x1a5410e81310b1e 0x1d8441187cb0f66) (w 0x148428b85250eba 0x111445788b914ba 0x2efc45f853d1182 0x163e26185690ad6)) (q (w 0x2eca2cbc4a50cd9 0xfe42f8859f1776 0x1e9e3068be71176 0x165a3d9c22d0b95) (w 0x1440af45978cfa 0xd2c411852f03ba 0x22b41c088ad1616 0x176c32b82c505fa))) (q (q (w 0x16444008bb30c5e 0x15b4421846508e2 0x26c43d387c90eaa 0x23045df88bf0986) (w 0x1fae098850a8b23 0x275c2c88b2f0b39 0x130c2c787a70f8e 0x1acc5df88bf1362)) (q (w 0x2ce22c8c4c30ace 0x22ec50c89670fa6 0x11bc45f8b7b1716 0x22bc45c870f0ece) (w 0x2b9633f866e8f4f 0x178c5ba8b0b8626 0x22ec2d289670c3e 0xf2c1dd87a707f2)))) (q (q (q (w 0x16722f1c60d117e 0x190c3ec89d704c6 0x22ec1fc8b7b0ba2 0x22e430685e31652) (w 0x22fc29e8445115e 0x130c2b4856b177e 0x230434689b10b1e 0x2c0c2c888bd08de)) (q (w 0x10d420e42638986 0x1d743cf85728987 0x186420586048ae7 0x12bc0c2887c8b1f) (w 0x16462c2855b0ac2 0x272221bc43701b9 0x4d45bf45e38c5a 0x14342e0833c8ebb))) (q (q (w 0x21f408381330ce6 0x156c2af80770eba 0x230434588bf095a 0x22d44d885850ace) (w 0x1b2c3de479f84c6 0x22e61dd85048f4f 0x27261be89d90b31 0x141258cc585110d)) (q (w 0x2bec1dd896707da 0xfcc5c18b4e9657 0x2b3c2ad83a70756 0x2992597c585088a) (w 0x2af40b188ab00f2 0x21f40e381b115ce 0x46c099882310c2 0x210c282850d12d2))))))) (q (q (q (q (q (q (w 0x27d42bc857d0776 0x1c2c50c8b2b165e 0x11bc2ca87af0f46 0x12b43ae8b19117a) (w 0x26c42c2868b117e 0x1e7c13188b51182 0x2af602c86bc8f3f 0x1a2c45f81311569)) (q (w 0x297429285851046 0x98c45a879f0a1e 0x13c12b42639182 0x62c20b85628f3f) (w 0x2c661f98448956b 0x171a595c6350d75 0x2ed21f1c5cd07c6 0x265c3ea4b2f86da))) (q (q (w 0x2d7a4cbc62d0c2e 0x2ce62d285930866 0x6c25acc3c70a15 0xfb42f14b7b93ba) (w 0x60c1b24b7d87ce 0x42425b4b7f84f6 0xebc2e24ba98ac2 0x4425a4bb38b9e)) (q (w 0x42c3f64bbd8836 0x2efe13883648fdb 0x2f2e1d483bb1761 0x44084841d0ac1) (w 0x178a5e7cacf096e 0xc6c19c4bdd8bb6 0x2f9e512844897bf 0x22da5c2cb850361)))) (q (q (q (w 0x15dc1d6426384c6 0xef428545778af6 0x2e5e5cb85d6877b 0x1ab25f5c7750c91) (w 0x8d419f4bed8c46 0x2fce287859c97e3 0x2fd61dd852d0a15 0xeb25fbc50f0d49)) (q (w 0x14a41d64bf98bca 0x177c2e24bfb8a5a 0x2f4e2ef8bd297fb 0x2cea5ffc13516b1) (w 0xeb2600c5c507c2 0x253a601c5350a66 0x1aa24a7c4d30872 0x2ea42ad4c058bb2))) (q (q (w 0x301e30f86b29753 0x1a3c45985851655 0x22ca604c8b5117e 0x4f40da4c0b8d1e) (w 0x16ec19f413d81aa 0x4c43548c0d8a16 0x30460e38823181f 0x12bc609c1810abd)) (q (w 0x16142c8840d10fa 0x13cc5cf8ab28b23 0x2ace2c2850f075e 0x71c41185311815) (w 0x10345cd4b9f84c6 0x2e6e2c2855b0abe 0x22dc2378a870c85 0x2b9c08d8c0c982b))))) (q (q (q (q (w 0x62c3ed88ab0e16 0x21f42068561182a 0x16444218b9b095e 0x2e742e785df075a) (w 0x22dc2c28c1117fe 0x221c45e86a904c6 0x22fc34788b30b0a 0x164645a826310c2)) (q (w 0x156c31189830ca1 0x13cc2c28bfb0a52 0x18bc2ec85c51802 0x143c5cf859c9087) (w 0x1a7c5c8498388de 0x1a0c3514b918b9e 0x2e7e31486b29737 0x17241168b9b16ea))) (q (q (w 0x208c0e38ab31722 0x1a3c4598bfb0a62 0x11bc4c187a914ae 0x98c2228843117a) (w 0x210e363871c9047 0x22d445f88230b21 0x30242d38861116e 0x208e2ef86a88b23)) (q (w 0x15e434788b317f6 0x22fc131859113ea 0x1a0c3584591916a 0x2ace2c286ba9307) (w 0xd02604c09901bd 0x16ec2844c0d8632 0x1a9419f84cf1823 0x142260ac1310d52)))) (q (q (q (w 0x6c42a3811b092a 0x30661878362982f 0x98a60dc68f117d 0x2ccc5ba4c1d980a) (w 0x159c60386a50d06 0x18341828642983f 0x2f0c2a18c169843 0x1aa2611c3cb0776)) (q (w 0x15241f986050b66 0x22bc6118b09182e 0x1ebc385863510f6 0x30843d187951432) (w 0x2c142cd87a914ae 0x306c4598c1f10c2 0x22dc23788bf0b22 0x305e1318c1d117a))) (q (q (w 0x18245cd827116e9 0x5dc1f985df1156 0x305c2a385451612 0x1e5452b8c211666) (w 0x2c142cd87a30f52 0x22f42378c1f10c2 0x22dc2c88635183a 0x179c3544c1784c6)) (q (w 0x307e027815e983b 0x996430817704c9 0x58c1b28b4110c1 0x17d432e82590a96) (w 0x1f4c3ca87bf0be2 0x22ec1fc860d0c86 0x1acc45e846f117e 0x2d062ec85cf0ace)))))) (q (q (q (q (q (w 0xf3c50c87951785 0x2c6c3218b170fa6 0x2f2258dc46f07f2 0x2d0458d860d17a2) (w 0x17642ef88bd08de 0x21ec45785cf0d1e 0x305c45d83f9117e 0x2c6e13188b70b22)) (q (w 0x19442e284651705 0x1aa41314b418c5e 0x126c5c04b1b9636 0x2e0e08d8b8c9703) (w 0x9925c6c5b5067d 0x197436385f70e46 0x1514013805d093e 0x1e543df84470a92))) (q (q (w 0x165430887a31432 0x21ec4578ad5162e 0x22ec5d2802788de 0x1a7c2ec88bd1656) (w 0x22dc28785910b9e 0x99658d8263117e 0x1e5422383d11785 0x165401387a31432)) (q (w 0x9e347887b115e 0x8b42e484fb067d 0x159c359862916ea 0x2d025e1cb9b17f6) (w 0x1e8c45e8a190c46 0x143c5e18595004e 0x9e34788b317f6 0x11bc45e862f1411)))) (q (q (q (w 0x22ec2d3802708ca 0x22dc2c882651656 0x22fc34788b317f6 0x2f62013c2631636) (w 0x295c5c88567087e 0x22f4237859d0f52 0x14b45fd850f0bb2 0x28262b38c0684cb)) (q (w 0x28242cc89df0a91 0x8b430e8b751612 0x2e6c2e285cb0b4e 0x13dc4308b0504ca) (w 0x143c2c880270d72 0x22cc2968bfb116e 0x2c6c13188bf0d1e 0xfe459588ba804f))) (q (q (w 0x37a132c591004e 0x9cc14b894f0196 0x8d45ba8c07052a 0x2e6c2e589bd045a) (w 0x2c243f18801171a 0x99427b84f910c2 0x18d430e86050c12 0x9c1f983f91176)) (q (w 0x22cc5fd852d0a62 0x164445f84450d1e 0x98c45b8b1b0a1e 0x99601f8aae804f) (w 0x287c23787a50b29 0x2ca42ec8bcd117a 0x30042798afa8b23 0x259c2d2863507c2))))) (q (q (q (q (w 0x282633d86a48f4b 0x164257dc4b30ce5 0x143c1f68b2916c2 0x164633b84450f4a) (w 0x177c5948b391685 0x14f42c886a10c6a 0x164633b88b7088a 0x1e9659489f51685)) (q (w 0x2c261f083ed12cd 0x2c2458dc5df0d41 0x19dc2c888b50f4a 0x2c022c8c263004e) (w 0x21ec457839b0bb2 0x196617a86588737 0x137c3518ba50735 0x143c45d83f90cb6))) (q (q (w 0xe6e01382630cee 0x1e544a684e90a89 0x11bc2ca87a31432 0x1a8c2ec88bd174a) (w 0x143c33b839b1166 0xfe445b8263004e 0x2eb21cdc5911176 0x1aba274ca190f2a)) (q (w 0xe6c4bb45918c1a 0x156a1cdc263004e 0x2c5a3d2c43f086a 0x22f45a1846f0c1a) (w 0x173c1f685d913ea 0x98c33b86a30a1e 0x9c1cd88b5116e 0x21ee4eb87c68737)))) (q (q (q (w 0x159c45ec6770d61 0x9c131839b1603 0x2c5e21c83ac8737 0x25da594c31b06c5) (w 0x9e13180270736 0x1aba131c46514d9 0x2b44337439b8c4a 0xf042e24a6d8cda)) (q (w 0x10d43564ad18c76 0x301a5a0c9e50866 0x8b44f28b75129e 0x2e6c2d385cb080e) (w 0x2fec31d8ad10782 0x226604c889896eb 0xf045d884cf0d49 0x22fc34788b316ce))) (q (q (w 0xf0c4c0850a9723 0x2e9626783ac9303 0x1db64fc876d0801 0x19525d6c6810759) (w 0x2f2630d8bc385ea 0xeb25e6c9710b35 0x18ec35d4bd1951a 0x305e01388b117b3)) (q (w 0x27944c08b9908c1 0x59c4544b998782 0x58c44c48a98366 0x30863d586489133) (w 0x142a611c5770ac1 0x2d9c1e08b99020a 0x6de0bb81b69733 0x1582612c07108bd))))))))) (q (q (q (q (q (q (q (q (w 0x1562613c4111132 0x18dc4bd85610212 0x4cc57545598822 0xe41d6887d0946) (w 0x11841f684050826 0xf0431d8b9913ca 0x436088810c9733 0x1b2a088c3a90b05)) (q (w 0x1cca614c2d705b2 0x12ac1d64c2b864a 0x173c1628644985b 0xe1a617c6a3070a) (w 0x4cc2834c3183c2 0x19e43364c338962 0x30de2038458986b 0x2a72240c48114e1))) (q (q (w 0x2aac1d64a71890a 0x118254ec61716fa 0x22761e089e5113a 0x17da555c5dd15a5) (w 0xd9c2cf8ad384b2 0x58c2a1831b1586 0x13ac4ad81b11156 0x1efc3d7870b092a)) (q (w 0x6e41c345438f46 0x162460d88b296fb 0x2c4a60dc0271162 0x30e63368a6d0996) (w 0x306c4d886770b4a 0x9c45885890b0e 0x2ca44554c3b982e 0x150c578816302ee)))) (q (q (q (w 0x25dc52e45438b32 0x30ec45d85430a1e 0x22d443085891166 0x306c01388b10b0e) (w 0x218458288b7182e 0x1eac2ce4543916e 0x145c2ce48ab8c86 0x2c162ec8ad094bb)) (q (w 0x304a60bc2351679 0xf142e54c138966 0x10ec5a04c1b846a 0x2dd45fd869f0d6e) (w 0x22fc34588c11722 0x132c25c48c18b12 0x142c0828b669683 0x9f25bac3c10b12))) (q (q (w 0x23044594b91882a 0x150c2b380271162 0x17141f6897c9183 0x22fc34788c09877) (w 0x1e8c5f98b589183 0x309c43e8953006e 0x12bc2b0846300de 0x15644bd841108ca)) (q (w 0x161c2a18567116e 0x9c45883c10c76 0x2bac0b18b828ab3 0x118a5acc5870abe) (w 0xeb420289e91132 0x18ec2c38b590946 0x1bc23148998782 0xf420289e910fa))))) (q (q (q (q (w 0x2e745ba850b075a 0x254c3d1859d0a1e 0x2e6423283e91132 0x15642d38ad10b9a) (w 0x150c2b388b70782 0x22c431d88c10b0e 0x156645f8c0b004e 0x226631d83b917f9)) (q (w 0x1aea460c58717b1 0x10ec1d64b598b0e 0x156458089b09707 0x9c45885890a86) (w 0x162435d45438d76 0x26c61d5862a8ab3 0x9c458863b0a85 0x150e2328af2804f))) (q (q (w 0x2ac4458c7ab0c95 0x2f6c0134b0188fa 0x27841ac4027916e 0x2e66184833893c3) (w 0x1a825cec6830d49 0x19425edc6ad129e 0x19425f9c3ad087e 0x2ff631186ad0d3e)) (q (w 0xe12605c29d0d5d 0x30845584c27858a 0x22c42ce4c3d88fa 0x31060b68546987f) (w 0x7da621c5cf0c95 0x142a622c03d020a 0x9d41b24c478786 0x10ac263832a9893)))) (q (q (q (w 0x6840cf8241051e 0xcae03a81f8851f 0xb02625c5a50c15 0xd2c4e44c4d85d6) (w 0x255c15649c98a4a 0x5bc0b986c8989f 0xb1c16586c498a3 0x5c40ba86c698a7)) (q (w 0x315e2b68b2e98ab 0x31661b4834306f9 0x83a515c48b1455 0x1b2a62dc2c70596) (w 0x61c1b24c5d8692 0x1354265866c98bf 0x2e605c82c098c3 0xd92631c1770fc5))) (q (q (w 0x1694630427784ee 0x319e17182be98cb 0x12d2634c0bf08c5 0x16cc3284c6b8996) (w 0xb0453582c298db 0x31be17782c094d7 0x2b22638c5670b31 0x10c420f4c738996)) (q (w 0x16644ef854498eb 0x181c21a841a98ef 0x286c2244c798c16 0x31ee17883889437) (w 0x37407082510069 0x6ac07e81ae806b 0x9541f7803098fb 0x8a415e403181ca)))))) (q (q (q (q (q (w 0xd94083836098ff 0x320e3d185989903 0xeb2642c16b0365 0x32264f48c878772) (w 0x157a0e9c1d31079 0x87c1574c8b93ea 0x1922647c9f1191b 0x31142854c918c1a)) (q (w 0x27c41564c938a0a 0x1cbc1574c9584b2 0x32662188490992f 0x143428383e11915) (w 0x271e4e3837e9937 0x2c5a64ec10303f5 0x327e2b28561099a 0x31d42304ca187be))) (q (q (w 0x272e4e5846098eb 0x299a651c4ad0ce5 0x8c419f4ca5850e 0x157621c855c994f) (w 0x32a60fc81f70585 0x2032655c2990ca5 0xb4416789210912 0x32be0ec882e995b)) (q (w 0x32c61b681d106fd 0x142a659c10f02b5 0xf0e1e18a470996 0xb3c4958489101d) (w 0x18ec3fa4cb585a2 0x17d63e085f48feb 0x173265bc3ed0b95 0x328422f4cb98782)))) (q (q (q (w 0x10fc2c14ca188c6 0x32f635886af1977 0x1aba65fc4390925 0x272c5754cc18662) (w 0x330e1e089cb952e 0x299a4abc9570555 0x172a662c3950b52 0xec2e64cc78782)) (q (w 0xeec2854cc98072 0x325664a87ae9997 0x1582666c57d0ac1 0x2d6e5ad84b7099a) (w 0xe14357829d0c55 0xd5410f8b98999f 0x133425b4b998556 0x334e2d385cc99a3))) (q (q (w 0x33561d684a91915 0x247a66bc5d90b8d 0xee465b4cd98c12 0x87c5514cb78c76) (w 0x18c42f2865099b7 0x181c21a860a99bb 0x28405787fa99bf 0x21a404e880899c3)) (q (w 0x11cc3254ce199c2 0x22ae23788aa99c7 0x11bc50dca1b0b39 0x21940e5880499cb) (w 0x5a44254ce791c2 0x215a674c8c710d2 0x33ae469887502d2 0x2192676c46f0891))))) (q (q (q (q (w 0x2532677c8db015e 0x181c1f9860d17d6 0x2aa25f5c46f0c16 0xbac4744aa98c72) (w 0x3c3d04cf1902e 0xb7c0074cf38026 0xb7c3f24cf585ca 0x3c4404cf785ca)) (q (w 0x7dc15e4cf98026 0x33ee009800f03f2 0xafc15e806f1725 0x33f600a8cf89727) (w 0x33ea5c9cc811725 0x2e4c1b24cfb802a 0x133425c4b9384d2 0x4c3b84cff8aa6))) (q (q (w 0x1a22680c015001e 0x340e35986af09b2 0x3c00980151105 0x8bc09683409a0b) (w 0x11c41fc8b549a0f 0x342e1e280429a13 0x1732686c3e30791 0x16942e34d0f8b4a)) (q (w 0x344e1d785cc9a23 0x1a2268ac4cd0969 0x18cc3154a8b9516 0x1ac43578281087e) (w 0x18cc1404d17938a 0x136435982990c56 0x29aa68ccd170756 0x169a68dc2c304da)))) (q (q (q (w 0x34762e585c90c6a 0x347e238847d120d 0x348642d85251035 0x348e4928525105d) (w 0x2112692c63d0d75 0x2c0a693c8cd0ada 0xfe42234d298c1a 0x34b61fc84489a57)) (q (w 0x172a697c22f0681 0x9bc1b24d318c6a 0x34d633b86ae9a67 0x263a69bc43f0c55) (w 0x34dc358498f8c72 0x89c05c4d378d5e 0xdc01e82c08173 0xce464e86b9044f))) (q (q (w 0x136458b4d39867e 0xa6435989c5162f 0x105c0c285609a77 0xf7400f80489a7b) (w 0x34fc36e820e9a7f 0x1b7606980d50512 0x2b7c6a0c07506c5 0xa7415e4adf8662)) (q (w 0x166a6a1c6b90532 0x1c41414d4588de 0xbec6804d478582 0x1440ac4d4985ea) (w 0x18941258d009a97 0xe326a6c6510cae 0xbcc5f2438d8496 0x21941c68d010c4a))))))) (q (q (q (q (q (q (w 0x21aa1c6c1b903b6 0x1a3c43b4d4f8d1a 0x353c43c86771aa3 0x1d6c3624d4f90d6) (w 0x91401083b50652 0x354225838106fe 0x25ac374877b0e9e 0x21a467082af0e5a)) (q (w 0x353426f84650902 0xea41e585db1a9e 0x1fec10f887110ba 0x840244d4d8c5e) (w 0x3542ce844b07ba 0x185c3594d4f88e2 0x2a263178a889aa7 0x35344324d558c4a))) (q (q (w 0xb8c17988610d5e 0x172c5f2838d058a 0xf7c24687fb0c5e 0xa1410d8d5507d2) (w 0x2c5c359438d8c4a 0x18bc3294b178d5e 0x189458b4d4d8bb2 0x355e31786549aab)) (q (w 0x21cc4348ce11a11 0x219430489e503a2 0xa544fe87fb10c2 0x2dac6a482e305e6) (w 0x20f431784330caa 0x2f141d6886f10da 0x1acc2b384d913ea 0x189410d8d550d5e)))) (q (q (q (w 0x34241c6886e9a13 0x342603b818c871b 0x195a6a4c6830d5d 0x179c3514d558c5e) (w 0x1aec27c833e9ab3 0x1a3c435862f045a 0x1aa46ac867710ee 0x1aba6accd010bce)) (q (w 0x2e6c6ac4d5b8c2e 0xfe42a44d598bb2 0x357e24683ac9abb 0x1cd411182050619) (w 0x9407986c70e3a 0xaac156835506b2 0xdec3a7896b0e7a 0x1741ac4d6184be))) (q (q (w 0x358e4b5873d055a 0x97c1bd8d610e9e 0x358612f8d6286f7 0x34022f9c25f0be5) (w 0x1694336867b045a 0x101c30e869c9ac7 0x35961dc8c65075a 0x359e33d8b331a01)) (q (w 0x19bc1898b351a01 0x169431a8d651ace 0x1dc42038c2c9acb 0x359414c82730b26) (w 0x164e1dc83c50c6a 0x10541d684ab0ee1 0x18d42c9860b19be 0x12ae1dc83c50b4a))))) (q (q (q (q (w 0x34042c9c5e10b8d 0x101c34e86211ac6 0x19b433c867b075a 0xee42d286350956) (w 0x326a255c3c113fa 0x10419f46798b0a 0xc743b88c2d807e 0x12a457c4d6380f2)) (q (w 0x3425a4af9875a 0x12c43b84d658792 0x102c6b24d67878e 0x12cc3b84d65875a) (w 0x35941d383bf16be 0x358c33987ff1ace 0x169431a85ff00f2 0x105c3b84d638956))) (q (q (w 0x2faa5decbbd0966 0xe14437886505a2 0x3404125822910c2 0xcc430b861f10ea) (w 0xf8c5de866d0ce6 0xebc1d483bb077e 0x337c30384ab10d2 0xefe2d286351ac6)) (q (w 0x18d46b18cdf15f2 0x165c1e44af98b4a 0xeb457c841b0016 0x18d46b18cdf077e) (w 0x165a1dfc4ab0b4a 0xefc34e8b270b4a 0xeec4fe43bf93fa 0x271450a43bf877e)))) (q (q (q (w 0xc4c59a8d010c3e 0x169431a86770cde 0x2c2c68043bf877e 0x173412782730957) (w 0xefc4b385a50c6a 0x1dc4119827c938b 0x19b4337810b062e 0x16942e6821b0cfe)) (q (w 0xc5e31a89c5077e 0x1e7257cc2350ee1 0xc7457c4b2793e2 0x12c44fe4af98b9a) (w 0x2be4339866f0cee 0xefc2d28635138a 0x192c23e886e977b 0xb4c155896b0fa6))) (q (q (w 0x1dc466480df0ff6 0x17ac5de83e907de 0x19bc33b838d10ea 0xa5c136886115f2) (w 0x271418b8d01052a 0x93c10f85cf04b2 0x259c2d286350b9a 0x187c2554297877e)) (q (w 0xefc4b385cd049e 0x18d42d282970c0e 0xc5e03b8194852f 0x11721dfc41108bd) (w 0x195a22dc45b0d72 0x2f1435b445d8c62 0x27161f485ea8957 0x146e28b851b1061)))))) (q (q (q (q (q (w 0x146c41d8519125d 0x243c292882c8a37 0x19a4085832095f3 0x2be448c4bbd8662) (w 0xcc419c451b8a36 0x2fae1f780de95f3 0x20d251ac63d1469 0x24b26b1c9290a32)) (q (w 0x7da6b2c8390a32 0xb7c1c24d678026 0x35ae03882bc9ad3 0xcfc19c81030641) (w 0x1ade31586b69adb 0xb026b7c6390d75 0x11040494d6b9ad6 0x6bc35980690127))) (q (q (w 0x2d144394d718352 0x11c44da82ad0892 0x21843fd886919c2 0xbe41798d009ae7) (w 0x35de14b88769aeb 0x93c1604d798d16 0x1aa428d4d7b84a6 0x9d464e4d7d8a1e)) (q (w 0x88a6bfc36306ca 0x1ee438c870f000e 0x16ac11f85d70f6e 0x1fec0ed886e800f) (w 0x2a1c32449b7936e 0x1a1634283ac9b03 0x1b226c1c11302c1 0xeb26c2c7630146)))) (q (q (q (w 0x300c6c146878d0e 0x31ce27a8c729b07 0x251267fc10919fd 0x18b42c749458b0a) (w 0x2dae3178b6a8b1f 0x339a54bc589152d 0x8f469f4ce7936e 0x2aae3178aaa9a7f)) (q (w 0x2d725b3c58916cd 0x18dc61b4b5d8cfa 0x29c62c48a70986f 0x33723f2c0150fc9) (w 0x16241e14cdd890a 0x31fe31e8c7e8787 0x34ba65cc63b1971 0x162458a4d2f826a))) (q (q (w 0x137629584dc962b 0x33124c0c5891301 0xe4c3c041f583ea 0x22762c4889c8f03) (w 0x330a3b6c3910ed9 0x14a460a4cc38b12 0x32862c38ca0982b 0x31e063800b0191)) (q (w 0x29c2064c587156d 0x15fc26e4a718c62 0x227631d889c89bb 0x2ce255bc63b1985) (w 0x7644e44b398c6a 0xdcc1a386c49393 0x10ec2484cc38d7a 0x1662248c6570ca6))))) (q (q (q (q (w 0xa641414cc593ae 0xcfa141c2bd1ad6 0x19dc3514d87806e 0x171c1f185ea9b13) (w 0x362e237886e8bd7 0x1fce66a89f50fe5 0x1a7403c829504f9 0x1e9c2eb427d942a)) (q (w 0x335633386ac8f4f 0x24026c6c24b1ad9 0x1dc26c7c80f08e6 0xcea6c8c0c1017e) (w 0xce26c9c6a30662 0x365e1898d958462 0x4c6ccc0151951 0xb7e16f82e519ea))) (q (q (w 0x3c00980150fa1 0x343668685cc99eb 0x24b46cdc68f121d 0x367e1fc85f69b3b) (w 0x63a6d0c4cf0a0d 0xfe45f34da38202 0x36961f7805497cf 0xd8a04ac4410129)) (q (w 0x86c52584418fd2 0x369e098833a8fd3 0x17da6d4c6250ca9 0x189435947c58f8a) (w 0x1894545839a9b57 0x36be14c83609b5b 0x7f24c6c98d01a9 0x36c60078013002a)))) (q (q (q (w 0x7da6d9c30f0fc9 0x1c343a34db5802a 0x36e61f985489b6f 0x63a6ddc2e50709) (w 0x36f6640836500ee 0x19b26dfc5870ac9 0x5943644dc1895a 0x47c3644dc382ce)) (q (w 0x18cc17782be9b8b 0x3726187835e9b8f 0x36ca6e5c6350c11 0xd7a6e6c2f105ee) (w 0xf419d435f82fe 0xcea6e7c31b17be 0xf41158dd19b66 0x37564ff8d009ba7))) (q (q (w 0x141c28683e11535 0x340c4d886889537 0x1e9431549b19a6e 0x37662aa8dbc9baf) (w 0x376e34084d30d49 0x1aa26c3c0391b0d 0xb0a6eec3e907ce 0x60c6e44ddf845e)) (q (w 0x378631c860a9b93 0x378e4d8829d1a05 0x17aa6f2c2d30ff5 0x4cc19d4de784a6) (w 0xcfc1168db29bd3 0x8b46864deb8676 0x37be12583849bdb 0xcfc0a884f9026d)))))))) (q (q (q (q (q (q (q (w 0x36cc129824b0d52 0x37c61b18385070e 0x21ca6f9c135067d 0x1aa26fac877052e) (w 0xa026fbc5d909f2 0x17ee14c863d0bf6 0x37e62c285870791 0x37ee03a80791481)) (q (w 0x3c00980150f11 0x37f627681b48f13 0x10bc148824512f1 0x3541bf83810b36) (w 0x1b9c3a787a301a6 0x1c1c4a985150a22 0x27c2388b6d0fc6 0xf7428889789bff))) (q (q (w 0x166c2178291048a 0x3541bf838112da 0x1b9c3a787a301a6 0x1f5a700c70712a6) (w 0x1f5e00a8013001e 0x7e2701c225067d 0x23fa702c015001e 0x222a703c5850b12)) (q (w 0x382600a8013001e 0xce2705cddb0759 0x5a44274e0d8622 0x38460d989ad1c1f) (w 0x17d612f85f51365 0x1f062f887c1055d 0xe14357864d0d45 0x38560fb83389c27)))) (q (q (q (w 0x5470bc013001e 0x384c3418e198fca 0x384e1c282f3163a 0x386e48083f91235) (w 0x2b1a707c1771c1d 0x96415e4ac787f2 0x5400788969c3b 0x5dc41e4e1f8026)) (q (w 0x5ac4224e2182da 0x218c09088c89c47 0x71c4074e25904a 0x1a2c4924e278386) (w 0xab44cf89ac9c53 0x38b600980169c57 0x33ca501ca030559 0x276c2244cf3802a))) (q (q (w 0x27471549db855a 0x38c612f81cb1c5f 0x38ce49d881710ee 0x326a22ec48908b9) (w 0x25c264dc585095a 0xb441bf4e35815e 0x38e66e9833e9c6f 0x24b271dc23f0bad)) (q (w 0x25840fb4e3d8cfe 0xce419d803d15be 0x19ec496403d8662 0x38fe48789a50d1e) (w 0x37dc497868b1c79 0x71452282d11256 0x24044378831015e 0x238471f85891b4e))))) (q (q (q (q (w 0x46c19c821f116e 0x240271ec3310676 0x29142c48e41815e 0x46c19c821f1c7e) (w 0x21bc1c282c50372 0x38fe198833b070e 0x1db2721c0af1489 0x38fc71e476d884a)) (q (w 0x27451d4e3d916e 0x2844074e3f859e 0x391e44c83ac9c8b 0x2a4e549894b11cd) (w 0x38406e825105fd 0x3926175838884a3 0x19c2725c26f1331 0x27842a44e4d8636))) (q (q (w 0x18dc2c383be93c3 0x393e1188d42877f 0x1a2c1b4834506f5 0xa7c14e80e09ca3) (w 0x39562b381aa9ca7 0x395e0bb809d0365 0x2e9a717c25f1c5d 0x17c1334ba78696)) (q (w 0xb84173888e80bf 0xaac02f82ae9cb3 0x2bf62908afc80bf 0x396e11a812d067d) (w 0x2cf272ec65b1ad9 0x91c3d34b3d8466 0x27341188de69cbf 0xab401282229bcf)))) (q (q (q (w 0xf6c2ce4e618556 0x2522731c4790c86 0xda462e4e658516 0xb441bf899b06d6) (w 0x171c6bd85ea9ccf 0x39ae28e87609cd3 0xeb2736c17f13a9 0x1c647304e6f87c6)) (q (w 0x143c4b64e718d8a 0x39d612c835a9ce7 0x1c7c3e68e651cc1 0x147421687630ec2) (w 0x16742cd85d30ba2 0x295c4eb864b0c92 0x245a2e8c7510ea6 0x399648c868b0b4a))) (q (q (w 0x167273bc0bb0fe9 0x295c4eb864b0d2a 0x1daa73cc7510ea6 0x10b43094e7b9852) (w 0x166c0b18b208c27 0x39f63b583b49643 0x3045354e7f8d92 0x3a0e2098c449d03)) (q (w 0x117a742c6991989 0x1a8a743c0b70826 0x8a42c94e898bb2 0x223c2c9c6390b4a) (w 0x3a360b4884c9d17 0x3a3e17482e3111d 0x3a4630c84070c11 0x12d2749c2db19c5)))))) (q (q (q (q (q (w 0x1e0274ac6730ffe 0x2641604e9787aa 0x300c52d83ac9d33 0x296e56c848b091a) (w 0x2f1274dc3d50eb1 0x3a7631286b317ca 0x275c3248d290b35 0x3a7e3a8875314ae)) (q (w 0x3a86324847d121d 0x2b72751c51d0ec5 0x27d2752cb6d0f2e 0x17646c44ea797ca) (w 0x31062b68c409d53 0x3532755c683111d 0x300c3544ead8c2e 0x1aca757c6230bce))) (q (q (w 0x18944474eb18532 0x5a41ab4eb39d5e 0x3ade2f08d889d6b 0x192275cc10f0351) (w 0x32fc22f4ebb88fa 0x174c0fa4cbf92a2 0x174e2458b5e83eb 0x1954528843f0759)) (q (w 0x2454514845c9d7b 0x3b0634084809d7f 0x764761ccc50f8d 0x300c489882d0be6) (w 0x1a842cf85a50a1e 0x16042be85df14da 0x18342b3857f178a 0x243c33b8d35117a)))) (q (q (q (w 0x3b1e16282ae9d8b 0x1b1a764c9f50d61 0x175a765c0a90146 0xa4c324864507ae) (w 0x18b432a4ecd851a 0x19f47374ecf8c2e 0x3af2737c6350b4a 0x267c1564ebd89a6)) (q (w 0x3b4e2d28d0c9da3 0x1c4276ac3f91699 0x47c6284711874a 0x1c3c3c8852698a3) (w 0xa5414e86088f23 0x195c3138bf89daf 0x122c6af46278caa 0xcfa6afc62717f3))) (q (q (w 0x46c4b58c8d991a 0x3b661bf89d30e9e 0x3b6e17d82f5111d 0xd641aa80f31855) (w 0x3b7608d895a9857 0x327276fc08b01c1 0x329c19c8d6b044e 0x2e541ab4ee18462)) (q (w 0x254c39e895b172b 0x3b8e0bb837f0e9e 0x2b22772c68b122d 0x19c419d854d099a) (w 0x34e22a6c3130cfe 0x3a3c7704ac99ad6 0x245448c8ee51b2e 0x3b9e5f28b169a73))))) (q (q (q (q (w 0x24547478a291735 0x379a69ccd391dc2 0x19044598ee11cca 0x1a5c34c8b009ccb) (w 0x202c23e8e790702 0x379c2d38d971cb2 0x24643208ee1058a 0x34e448788dd1cca)) (q (w 0x187c69a4de79166 0x22f41f68bc49ccb 0x3a2a73cc9771b12 0x382a732cd971cca) (w 0x177c35786b10c3a 0x39946b68b9b0d06 0x143c1824e0b8462 0x173c580880a9ccb))) (q (q (w 0x25dc6c48e590a1e 0x34da72cc2c51b2e 0x3a3e10d8e8b8d06 0x8c47708e591ada) (w 0x34e43208de71c16 0x223a69cc90f1166 0x16945854de79b5a 0xd645a285489c17)) (q (w 0xdfc3a7873d0f2a 0x2434556884d06da 0x2ab62b389f5178a 0x3b925a2c48d1511) (w 0x3b9c7674e599c16 0x9f630b827d1dd3 0x9f46f382a31b1a 0x185c72c8ee90546)))) (q (q (q (w 0x1a7213ecd391232 0x183447e8a151722 0x295c2e8864508de 0x23bc3a7875112d6) (w 0x17462f682a31222 0x1acc358861d1cdd 0xdfc1b6884d178a 0x171c1f185cf0ba2)) (q (w 0xb44464888f045a 0x3a8a2e8ce0b0b4a 0x1664733847508f2 0x159c4eb874f0d36) (w 0xaac359872d12d6 0x17ac50a821f04b2 0x16942e882170c3e 0x2324446891111de))) (q (q (w 0x3b9448a82d11232 0x34e446e890f04fa 0x274435427d9232 0x2e4634c85988ba3) (w 0x1f1c3aa89d70702 0x18342b385f30f92 0x2c2c2cf86af0d62 0x17ca6f3c8c90cfe)) (q (w 0x1efc4eb859d04c6 0xdec3a787530d32 0x109c30a426386fe 0x1ca454185f30bee) (w 0x1b543e7871b1cc2 0x167c131836b0d96 0x8dc2ee822d0b8e 0x23bc7288de7111e))))))) (q (q (q (q (q (q (w 0x2464487888d1222 0x196c32088c904be 0xd2439e8c2a84c7 0x97c1bf837b0e9e) (w 0x17441fc89da884f 0x1194242880b11fa 0x3a74544890d05ea 0x1acc4268bc50afa)) (q (w 0xa14312842706da 0x2444477865b04c6 0x232412f8919111a 0x95a131c9191dca) (w 0x172c56583c9009a 0x1774116865708ba 0x176c2468656809b 0x1ac43118aa68793))) (q (q (w 0xc4c33f86710d5e 0x12161e4804d111e 0x12143128b170ca9 0xb3c4058ee50792) (w 0x244c48c8263058a 0x184434b864484c7 0x1a2c52b842706f6 0xdee168837f0ea2)) (q (w 0x183434c8c710d65 0x275c3a785f30702 0x1ca4396896b1506 0x1ed438d821d1cc2) (w 0x196c12f86cb0daa 0xee41f9845a884f 0x1acc2cf8bc50bee 0x26410f860d0bd6)))) (q (q (q (w 0x26cc15589bb11fa 0x1efc52b846508de 0x1d3c3a88e9f12d6 0x109c11b83490702) (w 0xda41b582d104be 0x24541bd836d109a 0x244444688c91232 0x244c1318ee511de)) (q (w 0x243c46e891904fa 0x377458b42639a72 0x9f62ec86170bc6 0x1b242d3865b0e29) (w 0x87c01280f30b8e 0x3584155835906aa 0x29a43a7896b0e7a 0x223a1bdc25f06fe))) (q (q (w 0x35344058625009a 0x23bc1bd82c5059e 0x2e6c34988c9111a 0x12aa026c9130bb2) (w 0x2dac5f18b3b1d82 0x2cd42e2888f0c4a 0xdb44268ec50b4e 0x17645cd827d009a)) (q (w 0x143c599404d9192 0x1a0c2b3888f0b32 0x14e213ec6af0d66 0x1a04601822d196e) (w 0x2e6c35186a9111e 0x183430e86450b9e 0x275c23788fd04fa 0x1d443a98e9f14ae))))) (q (q (q (q (w 0xf842e5427d921e 0x177c1168b33090b 0x1acc3418aad111e 0x14e22e8c8c90d5e) (w 0x1a04601822d090a 0x2e6c35186a9111e 0xeb45e28a8c890b 0x174430e84850bbe)) (q (w 0x9f41bf836d109a 0x2c7c4f6427d9192 0x1822242c5df05a2 0xaac12c83511b72) (w 0x1e8c10f89f10f2a 0xf842cc85cb0f5e 0x15f448686a90a1e 0x177c242836d109a))) (q (q (w 0x187c3598567155a 0xb4448788c904fa 0x2374131804d122a 0x1cf45cc427d9a72) (w 0xb441bf874f12d6 0x1216464891304be 0x169c59a8e8b111d 0x12141b6884d1d8a)) (q (w 0x1216464804d122a 0x2c42fb817707fd 0x1c4c372876f0cbe 0x11bc23e86c70d86) (w 0x192c01280f30c1e 0xaac1ac83550c8a 0x1cf43df8d6114ae 0x1d3c3a885cf12d6)))) (q (q (q (w 0xb441bf8a6906f6 0x31f44ea40b184be 0x119422181dd0812 0x16745e280911016) (w 0x300429c83ad1562 0x1aa4340850f07c2 0xaac39689d70d46 0x171c2e2821f046a)) (q (w 0x13448a82d1121e 0x2442ef8bc68123 0x19147318e5e8123 0x275c3a787d30702) (w 0x35b21bdc72d12d6 0xdec1ffc2ab043e 0x169c048860d0ba3 0xdb41b4884d1d8a))) (q (q (w 0x121410d82850162 0xb4413e891304be 0x98c349804d122a 0x223448888ef1a72) (w 0x13646e890f1192 0x1aa2048cb45178d 0x21aa058c5df0a6a 0x243c0268263839a)) (q (w 0x18f4459404d91ba 0x26cc057886a84fb 0x11bc34d896b1192 0x18ec48a88fd05a2) (w 0x244c48c827d0c5e 0x13213ec90f0c6a 0x1a0c2e844858c7a 0x1a4c35986b10c1a)))))) (q (q (q (q (q (w 0x27c41ff45d185a2 0x35142ef87af1736 0x39e42e88567178a 0xdac1b68369109a) (w 0xb442378e9f06fe 0x18bc31d891511fa 0x9f424288b304be 0x223448886351226)) (q (w 0x13446e890f1192 0x13646e890f04c6 0x2bea13ec0af1359 0x159c5a643ff863a) (w 0x17461fc8a80890b 0x35b230ac2251ad9 0x46c19f465f8d06 0x2ea2361c1b5043e))) (q (q (w 0x132372c6810bf2 0x1a3c4a1476f870e 0x24c0d649bb8d1a 0x2a064b8859c8127) (w 0x264e4f8870b1325 0x166c28b84711215 0x267c1584a8d8b32 0x46c12c899f836a)) (q (w 0xce419d8367043e 0x2ab614c8364954f 0x27467085871019 0x2c7e2878c8295f7) (w 0x2bc42cc84eb161d 0x13842738b8489d7 0x37f422544e189d6 0x1ebc3d1870b1432)))) (q (q (q (w 0x139c2718a2c89d7 0xdd2516c4eb0b3a 0x396c3d04b0f9b6e 0x2744e94b3b8d1e) (w 0x2e1606082c2968b 0x24b25a2c2cf1689 0x30ae18d8b998d1e 0x2052641c12d112d)) (q (w 0x347e68f880908de 0xd9269cc24f0b99 0x36de1c28d61852a 0x2ae256fcadf0025) (w 0x145c4a04ab982d6 0x379e2f085ca9b73 0x249272cc0a918a9 0x166454685170b0e))) (q (q (w 0x397e0d18362951b 0x1a8c26983ed0a71 0xbec32b4e638d4a 0x116a733c4890bce) (w 0x9bc10980bb078a 0xb8415f4e6f8fca 0x37745f542bf84d2 0x3a2e1a3820e97d7)) (q (w 0x484762c0af0369 0xb9c11282c09dd3 0x38160098e049dd7 0x3bb645e8cbb1a69) (w 0x3bbe00a8013031d 0x33763128cdd178d 0x169c1378b351c09 0x2cec0c18b7f06ca))))) (q (q (q (q (w 0xc3c18d8a4f0d72 0xd8450081f89de3 0x293c7788ef396e2 0x187c6de86089deb) (w 0x36f62c386b904e2 0x15b477bc16b09c1 0x24b442c89231df3 0x3bd42c381b90d1e)) (q (w 0x3bcc18d8d510636 0x3aec48a4ef5949e 0x2f14359860d1d66 0xc3c4c987db0162) (w 0x77440582cf013a 0x1e4275dc0270372 0x1e8c2a38599097e 0x1c0c4a98479143e))) (q (q (w 0x57408d81b116f6 0x10cc73782a101b2 0x120c314808f0d66 0x223c07f83ad0842) (w 0x4e43528b330d02 0x244447786930372 0x21ac426816b0ada 0x1624486830f0632)) (q (w 0x1bc2047c0b10b0e 0x28c06cc1270d82 0x1c2c4c981b10152 0x166457887af093e) (w 0x4e4168808f0a1e 0x213448b816b0ada 0x22342c3890d10d6 0x162418d81b911de)))) (q (q (q (w 0x245476d8ebe811f 0x3aec0f4830f011e 0x243c46e886b004e 0x2752047c5891dea) (w 0x293c5b886f19402 0x23e2c48ef5011e 0xd241a28373041d 0xb3c4c94e6f86fe)) (q (w 0x250430b893c9d77 0x205430b88129d7f 0x3bd654a800e9db7 0x26ea77dc4150c11) (w 0x3bfe0478efd8636 0x3bee35c827b1df5 0x161c780c68d1249 0x3a544dd4f03811e))) (q (q (w 0x5fc14c82810bfa 0xd8c1b08a010d66 0xf43574f059cbe 0x21e477c885a807b) (w 0x15b455c4f078372 0x3c143468f069573 0x161c2c48eff1e06 0x23c2c489a5011e)) (q (w 0x4b409486f09dff 0x245c18d833b0b12 0x23c77f89190d16 0x27d445e408f8b12) (w 0x3bfe4bb85350de3 0xd8a220c44106c1 0x194a781c6b30aa2 0x3c1635c85e705f6)))))))))) (q (q (q (w 0x1ae46d88e050c0d 0x964501859a8c0f 0x280e35983650ace 0xa543408ee70c4d) (w 0x1ae455683650736 0x3c167578f048c4f 0x3c1e31385511b55 0x2e74784c53513e9)) (q (w 0x17fc1404f0b9306 0x168c556856300f2 0x61c35883630d66 0x130a786cc5f0afa) (w 0x2a142b180790bfe 0x61c35888bd0d66 0x2422261cc5f0afa 0x2c922ffceff0d1e))) (w 0xb2585a2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,4427691501835755520039),(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(19,1425454),(23,128450951049373550557331463),(24,70427603630808318149271692),(26,62871485144761566481203340),(30,15839223989),(38,117660630597718),(41,534850549424166664050440274054),(47,747805852612901954708832616486),(71,67405252260356036714832025),(72,132506990125201),(73,586850075887736166076705276042),(74,1067447680156934282),(88,16711753881),(92,8781442908838773792903),(99,113261375783055),(100,1058466322915647686),(108,212945635287595744712930181126),(124,127242468005662085500534803),(127,116560246309013),(134,64383048328715367900954771),(136,995415378108162204),(158,47525417885100442990887960881211252750),(200,119859250954395),(201,3449175),(219,10551947470165627813902),(233,702614870398582801),(246,80273610948643),(250,2454451368228686071661726022057990),(251,91819019944070),(252,94018043199622),(253,98416089710726),(254,124804368777350),(263,14905419600110310195234),(264,92918531571846),(265,95117554827398),(266,99515601338502),(270,23757471843),(272,161631296618535),(273,161630893957126),(275,1071953480082710663),(296,4868293345967603203088656224075916),(305,963823652343128097),(306,977398780709626007),(307,10994736881380184383498),(315,129205167055002),(318,86441553765684210439553055),(319,1053944579064430763),(320,1053937981860438154),(321,71939831077705953421156518),(327,212523165492200682788326650029407069528578917757329434),(331,16309379102),(351,8781492448434943303822),(367,8781519472781755277454),(385,1080969475564880016),(386,16711876713),(390,1378164161628233746),(395,981896331680506002),(399,1094477525801844870),(400,1089973376486105234),(405,94018647244934),(409,98832748210268439733944326),(431,842270998262947987),(445,3378726251891047644721581529802507937904869408),(454,16174653470),(461,16376537261),(466,14794739153262386675778),(473,1468216364308684806),(474,1468220762355195910),(478,8191327264457543041159),(479,1058466322915647630),(481,968391031765778567),(484,1085498365570318481),(497,130857051955366),(504,1085486271345270920),(511,133605831172243),(512,12175328513094859710474),(513,12175328519691929477130),(531,181845241509519929610913232580307522458712944255713312),(539,62871706699349633019265160),(544,1053945129088696492),(557,936862535504150670),(558,1085495067438088337),(576,132505379938511),(578,12766142244557404200991),(584,72846562326908870193447056),(590,2028466291749516060052333485178886),(592,12470512451469814947858),(597,134156257919133),(609,75263712908798533414658194),(622,1094492921246490777),(624,29319845736439717038383130),(628,68625898512183373512982781257176440906),(629,106690913674791253176475662),(653,136353804386393),(667,19109680905698706004960229466862338054),(673,63169953139549035506647062),(678,1094497319830339765),(684,15973671119),(686,67103463608387038451679386),(697,247616118703174372530829410332),(699,121510733349021),(711,1085496717980950733),(712,1998957),(713,1121529913650045097),(715,133605831139541),(720,23757406307),(721,136355885244595),(723,16242262243),(727,1675405039931916340),(744,109411771653779054783848495),(745,4888650045274046758093280920584337),(747,1621361843598065704),(753,132506923630800),(757,9150666055327558205606),(761,13355929156955920621615),(762,32644945066125572801159182),(765,131407545720970),(767,9187464950285716873294),(771,8707921671310967931048),(777,269902968788200383292715319340),(778,1089973376486072489),(787,9187564038825650266266),(812,8892393620597372199057),(815,1121531013631525030),(826,999917329071677587),(828,986406529988247702),(834,1121531011081502901),(835,134703866249397),(840,213863065600086),(845,1020099166546597742856454406176),(846,133606502392010),(859,9003092100538456178860),(862,14351864145614343323654),(863,71939277558301695017074823),(864,14499438098204019736582),(865,1288050936052441102),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3023169),(871,1932097572630560800),(872,3547451),(873,124828490173692652445491214),(874,14499591230488700059682),(877,3285257),(878,203543699398976242476939802418115188018589915515330574),(879,3318029),(880,3350797),(881,3186959),(882,41377191158393622280046047883471577302),(883,3481873),(884,3514641),(885,3547409),(886,14647165183078376472610),(887,3186967),(888,136905506906312),(891,3449113),(892,3547417),(894,3416349),(895,3514653),(896,3023135),(900,3514655),(901,3547423),(902,14794739135668052885538),(903,14499591248083033849922),(904,297140067504086453401722355778),(905,222109402808406),(906,224308426063958),(907,1004405532986228875),(908,3186983),(911,3350823),(912,3186987),(914,3350827),(915,11745280135),(917,3481903),(919,1364652816480206896),(920,3350833),(921,34458075442046894512341010),(926,3383611),(927,2580783),(930,1071985919098314891),(933,3350845),(934,80273610948675),(938,3547457),(939,3187043),(940,2028448957264014187361744988487686),(941,3187015),(942,122060220809351),(943,3318087),(944,14942313105852063088706),(945,15052993570294320398402),(946,3318091),(948,80273610948709),(950,262473514905463726972644950026),(951,117660227731542),(952,80273610948638),(954,3023183),(956,3481935),(957,3514703),(960,282280555275775397087943393298),(961,16308936854),(963,3383639),(964,810742502202212376),(968,2434136767347830231678982132613144),(970,3383643),(971,2842911),(973,3514715),(975,8560081976655523029137),(976,1089951383434608754),(978,1067475172176052429),(979,297137347420929252496962289698),(981,3023201),(982,1080944184179867760),(984,702641815480746012),(985,130857454583977),(991,3383659),(992,267427390867211961919565250574),(994,1562807901146923050),(1000,1116972981198831736),(1002,134156593750236),(1003,1053941280395296874),(1006,3416435),(1008,8929296118144344219787),(1009,3579064710499651502097),(1010,98968060395688),(1011,8892402621749313249456),(1012,1053945129290055854),(1013,999917878962077849),(1014,14161502355),(1015,282270278151781429998077952006),(1016,1228839),(1017,8966117539350064611467),(1018,999913480378237063),(1023,133605831123122),(1040,133603213492374),(1041,16711876809),(1056,24181431311140196295327758),(1057,10883876259756947619846),(1071,23879015370781403396653070),(1085,2974049),(1086,783706608773414958),(1088,837749804301860922),(1089,864771402066083904),(1091,1974494),(1093,927821796849270862),(1095,963869287847886934),(1097,981864992377716826),(1099,80273610948704),(1100,136904365957321),(1102,8634058129426297249996),(1104,589330189051624734467613622470),(1106,1292583126337929242),(1108,8296213655892576140887563882962958),(1109,34156139369260888915304480),(1112,1589832797848731696),(1116,999917878962176201),(1118,16712098012),(1120,1794255),(1186,1094495120471548102),(1187,783705507583754289),(1188,1639370194860736556),(1189,864786795631353905),(1190,12322934001327489499206),(1191,14832836817),(1192,8781650092016033931406),(1193,3383583),(1194,2629919),(1195,1445681871819456550),(1196,1117024659184681049),(1197,10551947470165694996502),(1198,708176663915671775896394014742),(1199,783720353071489158),(1200,102816283811987),(1201,1292568830941724704),(1202,837722313356206107),(1203,133606435258566),(1204,119311441690777),(1205,3383599),(1206,12986944725439260139551),(1207,2892063),(1208,1589788262728384526),(1209,10588867995857018429471),(1210,1080943081916342302),(1211,16712098008),(1212,2028448957264014187371642338213922),(1213,1058466873409683663),(1214,9150666055327558467782),(1215,8966117539901095993546),(1216,8781623074816718921863),(1217,16711909557),(1218,71939277598836844201033870),(1219,1103503419372044444),(1220,116562259992721),(1221,954876934080757899),(1222,111526358554691710335696904),(1223,1058448728514674830),(1224,12550619179),(1225,130873119271765798319022094),(1226,11745304711),(1227,8966203116540420317386),(1228,16308986026),(1229,11806425149669892284448),(1230,8855419025868775497821),(1231,14206428078128464511811598),(1232,8855139778499468304443),(1233,136355548889175),(1234,16644751456),(1235,1458199),(1236,136352327458880),(1237,12987016787981636935697),(1238,10551947470165694996494),(1239,86441775180659589822799886),(1240,9150675063626861543596),(1241,11142315338119512449038),(1242,91280762353385084899541006),(1243,9664208929),(1244,1058470721632542810),(1245,16644980823),(1246,109962371203209),(1247,8191349782456284356758),(1248,999917878961823894),(1249,1364608281359892494),(1250,1117024664621293736),(1251,19647258443765338347929626),(1252,4464548965583463874585),(1253,71939277589826895562850446),(1254,130857454813359),(1255,8338793078423386849326),(1256,136904768675993),(1257,19647258394216945615552526),(1258,963850593868234838),(1259,3514721),(1260,2892097),(1261,24181431311148993462222862),(1262,1292586425543950368),(1263,2892123),(1264,27808651491857247890653210),(1265,3416379),(1266,118211460325578),(1267,1053874751552184350),(1268,120410416455834),(1269,130853696299178),(1270,29319845722916825407553568),(1271,1445681871819423758),(1272,3547439),(1273,11946811542),(1274,14832853192),(1275,297135834677144667480610062360),(1276,14315123807345938333762),(1277,136353804664890),(1278,16644751390),(1279,106115422896301),(1280,12550815883),(1281,4787111702583710036102248078245902),(1282,1589797059895279630),(1283,240188175866910160218164035598),(1284,136905506881717),(1285,133053792854080),(1286,136355683762240),(1287,133055269830720),(1288,16174817455),(1289,136905506963634),(1290,133606502391978),(1291,19647258394225192422604814),(1292,3383631),(1293,29319698112943136232964110),(1294,29319698112943135964528654),(1295,3416411),(1296,8781650096414483144846),(1297,136905507012824),(1298,2744607),(1299,24181431293125797785845774),(1300,1121524414682103894),(1301,1085498365838753937),(1302,29319661219454985995280398),(1303,589326561757607511420547760262),(1304,990912328639307915),(1305,15570878639),(1306,11745443982),(1307,999913480378507403),(1308,8929061886975671803965),(1309,19647110820264355939139598),(1310,74957828291418468139728920),(1311,1914073827399745550),(1312,1094495120404332698),(1313,981870487116439579),(1314,14508844000472858901004302),(1315,968389382498336903),(1316,8892402614600339890343),(1317,12550840490),(1318,12550586515),(1319,12550611091),(1320,1085498366644265136),(1321,1080978823158759568),(1322,594283158134581366046397169806),(1323,3481969),(1324,1914091971019407408),(1325,75264598474120606522744977),(1326,12987052816778589241376),(1327,131955691233424),(1328,11806208971939372072977),(1329,19647110820272602746191886),(1330,133603213525146),(1331,2028404384168011861222355525255174),(1332,19647258394225192691040270),(1333,71939720181062681064751242),(1334,9003105606939157643476),(1335,9150422825756194070571),(1336,1085485721589465289),(1337,71939757236704607076925582),(1338,72846562344923268971364496),(1339,1071985919098216587),(1340,999919527894008008),(1341,1117027414004408500),(1342,14765433011),(1343,3481963),(1344,29319698112917294823948302),(1345,3416427),(1346,1103514963975757970),(1347,1802349),(1348,132506990543049),(1349,1117027414004564148),(1350,7140022266146067064092308141244433),(1351,71939646493174924548374592),(1352,1080959577744744497),(1353,8855301942176215605295),(1354,11342651527),(1355,118211393175694),(1356,999917328870465671),(1357,8191349782456284315798),(1358,132506923507916),(1359,8855301946026721869968),(1360,2028466290842674116885172300431366),(1361,11141300275),(1362,7084387452663326171179),(1363,56523849801454337803935758),(1364,1058442130840731787),(1365,132506990420137),(1366,130304678666394),(1367,977398780709625990),(1368,12987016787981636993041),(1369,15973703895),(1370,8670960626972128403595),(1371,118211392749710),(1372,29319808829410534100279318),(1373,36890519250730488161581304996241334294),(1374,14352192925980401221638),(1375,999919527894032538),(1376,10551929440923711389721),(1377,133605831098555),(1378,12147933331),(1379,264946977058585753522872246294),(1380,1071979318673268902),(1381,130855911104678),(1382,134156727967954),(1383,70730351792736862400528588),(1384,127558517186767),(1385,1630397080533745738),(1386,34155733486843123370377230),(1387,1121528814340014256),(1388,1121528813333381296),(1389,12953297049),(1390,104576031414278396255133725),(1391,1103484724587069579),(1392,1292586425275514912),(1393,29319698112917294823981070),(1394,133605830860978),(1395,10551803340134145040406),(1396,64987548258139110620332170),(1397,118211594543254),(1398,8781650092566124912779),(1399,1562802403186245664),(1400,29319845736440270149648410),(1401,29319698112917294823981078),(1402,13577312604388730871887),(1403,132507124908201),(1404,16443154598),(1405,8227896424701978992655),(1406,12987052816778052313120),(1407,106114214789265),(1408,34155991763778151360233489),(1409,1933405),(1410,1121528813534765263),(1411,1010189298781407367250928271426),(1412,133606435135689),(1413,16309305525),(1414,1585381974309830688),(1415,247606446115881701997610811420),(1416,999917878962176135),(1417,16711876821),(1418,8781618568468245332103),(1419,15839404232),(1420,1504313881341321230),(1421,136905573990601),(1422,16174817449),(1423,1855602349998571552),(1424,46849454592792328503812110),(1425,240187873930747283524966146070),(1426,111225344855148633803726895),(1427,2842927),(1428,16308986010),(1429,1925342),(1430,132504104468625),(1431,29319845722916825340444701),(1432,14161428627),(1433,16711876777),(1434,136905171419305),(1435,136905506963637),(1436,8966180598542350631118),(1437,1089955232262209623),(1438,1071980970021085319),(1439,136905574195416),(1440,1089990971155439762),(1441,136905507045596),(1442,19647258389713345988182033),(1443,11584965138294637936671),(1444,7969961829222340280455),(1445,136905506832565),(1446,12765561280205473407007),(1447,74961592138866218084401350),(1448,16175161566),(1449,1508759207657734176),(1450,29319845686895725909377038),(1451,240188175867049786649616834577),(1452,15973703887),(1453,4908892835657731691631724427624587),(1454,133606502260949),(1455,71939794188743398680805580),(1456,16376496221),(1457,1932088225909227534),(1458,589330491467565092710152233102),(1459,118761685926095),(1460,1071986469458690253),(1461,136905372827856),(1462,10551893412126692425745),(1463,1504311682318065678),(1464,1458311),(1465,24181431293125797785845777),(1466,118761685901459),(1467,34155069322960886986653713),(1468,1228851),(1469,29319845686869884500394006),(1470,1581089),(1471,129205166907531),(1472,2332724719933924086383570313297926),(1473,130306356682952),(1474,8781582520427289559175),(1475,1292568831210225696),(1476,132507057684680),(1477,100957333602311148436799560),(1478,15638225046),(1479,999917878962077719),(1480,12987052816778924597280),(1481,1071959527463968941),(1482,1414163272302805015),(1483,297137347420983308888509530152),(1484,16241131607),(1485,16712007861),(1486,16711876789),(1487,14765629613),(1488,8892402629447505019053),(1489,34155991687204313848217632),(1490,134704336044232),(1491,11806461196059701379097),(1492,73148203431966121018425546),(1493,16175038669),(1494,136905641001160),(1495,16309256405),(1496,73148203422957272563351750),(1497,130857051168839),(1498,29319845722916825407553565),(1499,1085498367248244934),(1500,12765628834750780817487),(1501,132506319511753),(1502,134704335896755),(1503,129205167038618),(1504,98832305488410670100766730),(1505,8892402629995650195601),(1506,14832697501),(1507,15839330461),(1508,8892402629445894381713),(1509,8929224050653963935945),(1510,29319845686869884500361230),(1511,4908922547125590342974219367334092),(1512,136903963279560),(1513,1121527164267323593),(1514,1384598),(1515,14429790361),(1516,1818831),(1517,1121530463473434833),(1518,132506923434185),(1519,16308986022),(1520,1094507216374522057),(1521,1085498367919333575),(1522,1085498367919333552),(1523,10588913033502559690766),(1524,15235342486),(1525,75264229359069306633175180),(1526,134156593627341),(1527,130857052070023),(1528,1228935),(1529,72846562326917117336223944),(1530,1121518367435989142),(1531,16712106073),(1532,132505379938449),(1533,136903762043084),(1534,75264524673631866286899405),(1535,122060287959175),(1536,8781695138458674839758),(1537,136903761952921),(1538,16712081624),(1539,15772385453),(1540,7674638247921580048399),(1541,16376012973),(1542,102815478497427),(1543,1121518367503212697),(1544,8597155634079757295766),(1545,8966117539901095518355),(1546,136903627808921),(1547,130857052004487),(1548,12550840474),(1549,130857454657671),(1550,136905372663977),(1551,7969754636150751019153),(1552,1589832798117167152),(1553,8191340768109532520602),(1554,71939277558301698439864459),(1555,1581105),(1556,123616834470152191827386402),(1557,102816350470231),(1558,1630343),(1559,13577925168710816768108),(1560,12953297041),(1561,1094496769738989715),(1562,1121529913046376658),(1563,8670969628123868012742),(1564,9187577560622266269910),(1565,9150666055327558607046),(1566,34156139337730741036646417),(1567,34155991763778153507848224),(1568,12765583798204147130397),(1569,1657452763560935472),(1570,116009685147786),(1571,8191327264457945694343),(1572,102816082509963),(1573,1094505567106973866),(1574,8781519470032237764750),(1575,1445681871819456526),(1576,1012654901588333646378166329367),(1577,117269494144196338226946082),(1578,122407096840658888262115334),(1579,29319808829428677921341469),(1580,11806208973589042167833),(1581,122105197422654854925770786),(1582,1012671525831125987457279295522),(1584,133605831155925),(1585,29319808829436374502596625),(1586,133606435135701),(1587,8892402596458196713614),(1588,71939277553795349765021835),(1589,981904030141407378),(1590,8892402629996925550791),(1591,8892402596457726746766),(1592,1585388571379564576),(1593,119861331779735),(1594,4827792908710909820252891741536394),(1595,29319845736440270149992480),(1596,71939757254718455763255434),(1597,106114483224721),(1598,990879889489027212),(1599,96768768688297),(1600,12550750355),(1601,689133765914607712),(1602,10551947455322220896270),(1603,116562125750471),(1604,986404880519848090),(1605,999919527893991578),(1606,1360169554059583502),(1607,1950150451093954574),(1608,1657454962584191024),(1609,8191327264457341853834),(1610,1589864679927570446),(1611,34155991687194967395319822),(1612,941365585442832528),(1613,1094495120403939478),(1614,98416425255046),(1615,8191340771957957787802),(1616,8781636581217151434894),(1617,1094498968963571890),(1618,16616688737389691836617105506075492358),(1619,1433750),(1620,8781438389294415822982),(1621,8892402627794479456427),(1622,65894168840314705865482287),(1623,8043465016613079097377),(1624,11806208973588706598929),(1625,7969714102104837243027),(1626,7711671320714378879023),(1627,119310904795302),(1628,124259244040358),(1629,1067474622353146012),(1630,134155050057884),(1631,594283158134599380445175087246),(1632,15839174835),(1633,1115127105272613118710286232465629873531076614),(1634,1932097572630626336),(1635,1071984269093101734),(1636,130857051480199),(1637,999917878962102422),(1638,999919527356768410),(1639,1099010266178879681),(1640,1089992620221554834),(1641,1090001967412461734),(1642,1094504467058622643),(1643,1121528814340161702),(1644,71939794112169007653929050),(1645,10066747431),(1646,1121528812259352733),(1647,1071985919098724522),(1648,113259361722383),(1649,13577312602188029493265),(1650,34155733468823776722681870),(1651,12886081569),(1652,927843788289327131),(1653,1080966175620202523),(1654,12322934001327489499150),(1655,927847080649941007),(1656,8929021365024385925136),(1657,1089970077414260850),(1658,1116991675178483832),(1659,7121253958802984001682),(1660,6862999537922155364410),(1661,8781460923787441963176),(1662,837768498281513018),(1663,133055739748507),(1664,98967590600734),(1665,136355684122804),(1666,864790096045736000),(1667,97868280176775),(1668,914332989407846546),(1669,7637699726526800527495),(1670,8781668110263102259334),(1671,1094505567106941094),(1672,1094505567107219622),(1673,130857051668551),(1674,995415378779332754),(1675,1099009716422795402),(1676,1076488968097587338),(1677,71937949244090909535092874),(1678,133056477839526),(1679,1080977169931051089),(1680,9150287705671201398812),(1681,9150566928848098377817),(1682,1818799),(1683,837755298839748666),(1684,893021),(1685,12322906976431257542726),(1686,12322906976431257542670),(1687,118209446797447),(1688,129208187142310),(1689,102815948292235),(1690,16712098028),(1691,134156526633132),(1692,1071984819587039401),(1693,114912388292779),(1694,8670969634721742692491),(1695,1188999232510689289),(1696,102816283975819),(1697,1067475718978773158),(1698,12987016787981905813536),(1699,589330187723269991831885406374),(1700,16712040629),(1701,65289410570967669760229521),(1702,136905372827824),(1703,3925385817382702699704222881551757502893400078),(1704,16241057822),(1705,16175161564),(1706,132506722107568),(1707,132506990543024),(1708,136905372303390),(1709,16376537323),(1710,12765628834750780792858),(1711,75264524673627465488638097),(1712,102816216883354),(1713,1053925882802675799),(1714,1089954680358510679),(1715,6641602578041531416710),(1716,12953444525),(1717,1071953480082833547),(1718,133053390684326),(1719,15772401839),(1720,8117342099539577962640),(1721,454667425391012523395453537288895066406942),(1722,1085473625149415454),(1723,15771516958),(1724,15771574302),(1725,1071984816164249742),(1726,127557711364185),(1727,842269347921715334),(1728,1657445616735354928),(1729,75263159357832243644145800),(1730,136126905203972540194209550650157849239558),(1731,1171591),(1732,16712098024),(1733,62127843434526),(1734,1089973376486088873),(1735,927820695659610193),(1736,932341339932188702),(1737,136904768397462),(1738,1458351),(1739,16308936879),(1740,589313866818858806467603021958),(1741,14362239072),(1742,16242098272),(1743,13355924648408021327914),(1744,9039904513996642492566),(1745,981870491076845706),(1746,1049431082355728518),(1747,14429864089),(1748,1085498366040080557),(1749,16175038637),(1750,1117025764669554861),(1751,130304678707373),(1752,124806650757288),(1753,102816351092904),(1754,6641602578041531351174),(1755,106115422855322),(1756,9150665986049667965015),(1757,12953444521),(1758,8670974131172397129884),(1759,986403781008244890),(1760,1099011914909573335),(1761,123615100178952994481725446),(1762,1012654900665982928595003260938),(1763,1085463728873414798),(1764,842272647530389643),(1765,129758144315562),(1766,869297544433639569),(1767,16308985991),(1768,102815881298070),(1769,102815881289863),(1770,7121285484550198460446),(1771,72544293987533062103777452),(1772,8154375214119725007003),(1773,16711917781),(1774,16711819465),(1775,1071952929991278727),(1776,1058470170803429546),(1777,9150675063626861543601),(1778,648580472037040158),(1779,1121527162387898534),(1780,14429864083),(1781,12550766742),(1782,8781668110263102283910),(1783,12953395367),(1784,616561544299848372626794889350),(1785,14429765767),(1786,7651278878),(1787,1121528813333438615),(1788,1004423126850265222),(1789,1094495120404078731),(1790,10551929462364255281166),(1791,9135466937891663127740337780236323776850680823825),(1792,214768032062890090241803503869556212477074084810858510),(1793,11745435798),(1794,98967590625448),(1795,122609975640142),(1796,927840490828922958),(1797,16309379253),(1798,12148064403),(1799,981870484633411611),(1800,86446239585456102966550542),(1801,16712081601),(1802,97866333896838),(1803,810745801005662354),(1804,12081004712),(1805,981897975645864011),(1806,1071953480082833451),(1807,98967590600800),(1808,85768014356507),(1809,6862891406993494630427),(1810,963872585039691799),(1811,79167052046361),(1812,136354072518746),(1813,225322920576877649162462814222),(1814,54408008319304680359378960),(1815,264946673646399610962649014289),(1816,264948488215770193770485899281),(1817,4908922523547625601238539262361647),(1818,13023757126250176700438),(1819,11806425149670160719904),(1820,102815881150599),(1821,1621361843598065703),(1822,1103504516400398432),(1823,19647110815760756311769105),(1824,927794302950825999),(1825,23878056036510077672480790),(1826,648571128201469967),(1827,1121520566257967308),(1828,106114617442449),(1829,133603213549707),(1830,134156727763131),(1831,130307094601901),(1832,2454436501159933558788927737159714),(1833,8744693534779314937998),(1834,720662262377971805),(1835,86441553675605619815735313),(1836,1002758937318736161087940681743),(1837,1253511),(1838,102266662338675),(1839,995398333932773533),(1840,11143157505202449629224),(1841,1121530462466654360),(1842,16710967385),(1843,9187564047073329619089),(1844,74962256325243357290086542),(1845,1002768005516987078039959044162),(1846,64684431138816591129526358),(1847,67132504457823135167063773071087501341),(1848,6125535304028468298201679662481442),(1849,12987485162342346924063),(1850,1414224295198343194),(1851,999913480378261639),(1852,16712097949),(1853,98833855168052293745909794),(1854,1837515931799576582),(1855,212947450041573385342862573574),(1856,589330188498078278923557355655),(1857,8080624277619236724887),(1858,15827851404130195546144),(1859,71939277607841844432085131),(1860,16712106225),(1861,1000285777286411091199117246489),(1862,7895909072372517560347),(1863,136905305702581),(1864,8892402629445827535018),(1865,13577312602188029632529),(1866,8966135553199758000274),(1867,2312442309725920209139147519655954),(1868,1071953480082833423),(1869,16617155289764583561958757454873444358),(1870,1085498363892572317),(1871,11843318655411108053024),(1872,111229071119975569053581329),(1873,1010195645752699359689353789506),(1874,2170445636063934371261629612638225),(1875,8892402629996522987696),(1876,16712098033),(1877,9187582048275350749270),(1878,136905372819632),(1879,1121528814272585881),(1880,14765367467),(1881,75264524669124965641166934),(1882,11584825526706189361181),(1883,16712097961),(1884,8117288054694580789395),(1885,1072112593701494718335553773582),(1886,8892402621749917253808),(1887,1117023007769755754),(1888,1121531013564604623),(1889,1634859997224173600),(1890,10551893420373096783894),(1891,1360184397399375886),(1892,16376357064),(1893,122406174417886809864421391),(1894,111234457600773036735569960),(1895,132506923434160),(1896,1292559484488859662),(1897,73451025250231382111993990),(1898,104576031414278396255363103),(1899,1071985917487882413),(1900,19647258394225192019943438),(1901,1067432284041068560),(1902,10552217703737335218207),(1903,62870636653085369849487502),(1904,15973351599),(1905,27505460743210812423012383),(1906,133055269249110),(1907,1085498367919399088),(1908,86441406191725022686732313),(1909,1071952929924194446),(1910,1121529912509497500),(1911,8043591158639566749851),(1912,75263860361139087731794007),(1913,12550815890),(1914,98967590477959),(1915,29319845736439717038383133),(1916,3579078225696647274525),(1917,8707921671312779993227),(1918,136351992668247),(1919,136905506906265),(1920,136354072313943),(1921,1062972122304307378),(1922,9187564038824442142865),(1923,9187564038827797864621),(1924,1121517817948741785),(1925,136903895982233),(1926,1117013116661907613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295c5928ef50f59 0x62c0d989830e0e 0x2bc52781630aa2 0x2c944c987da98bf) (w 0x158a77ac0af05a2 0x18ac69b8579150a 0x3bd43d6827b00f2 0xc6c18787e5152a)) (q (w 0x293c62f836506c6 0x266459d45638c1a 0x293c55682990316 0x158c77f887698bf) (w 0x158e26f868f18be 0x3c3e1878f050fc9 0x158c30b86250882 0x3c4601381b90bfe))) (q (q (w 0x36cc096826f1939 0x1aa402885e902ba 0xd9408c8c03075a 0x3c0c2a8857909b2) (w 0x130c2f4c6b30d5e 0x35266a484df149e 0x39963258e650b39 0x1d443a98a5713ae)) (q (w 0x3c4e168846f06fe 0x38e2788cf111a91 0xc6c5074e39825a 0x317c71c88831402) (w 0x3c446a48a4f09be 0x1aa46c38bea98bf 0x62c6018bd1112e 0xa7c314829d0aa2)))) (q (q (q (w 0x28025f5ca4f155a 0x293c71c88971856 0x86c5f585e89857 0x7a462f8a4f1856) (w 0x137c2c58a4f0986 0x3abc32945e9811e 0xc6c5568d028ca7 0x24b25f5c3630fca)) (q (w 0x317e4978c2b8d16 0x3c4626f808f0b15 0x7ec0258d8701bd 0x266434483a9091e) (w 0x36bc14f8629053a 0x293c10d82991b56 0x84278ac6b30d62 0xcfc18787e51ba6))) (q (q (w 0x1a343e84f178676 0x62c78a8f17025a 0xd8a78aca4f0aa2 0x242a78acf151dfa) (w 0x2bc5534f178d1a 0x7a40478f14954f 0x17a678885e91e1a 0x26c2788c21717d5)) (q (w 0x351278cc36504f6 0x33ba3d5cb250f56 0x136c08c4f1b85a2 0x22c46a240fd81fa) (w 0x136c07f4f1d88de 0x3c864ec899a9e3f 0xa1c5874f239a8a 0x15ce48e85729e4b))))) (q (q (q (q (w 0xab41a483451e49 0x1d544f88a6106fe 0x3abc3128e1e9e4b 0x1b4e369874e9d5f) (w 0x3c2c7828f07111d 0x3c9e18286449e17 0x3ca632a848b0b05 0xe6c31282f50d02)) (q (w 0x192a795c6b91b56 0x3cbe52b8f2d860a 0x189417a8ea71b55 0x1b4c1c04f318d72) (w 0x3a8e2338ea28da7 0x2bf42cd85991b86 0x1d4c4a989d70366 0x3a9c3594dc38e9e))) (q (q (w 0x15bc3b14ea78d72 0x3a8c2cc45718ae2 0x13647944ea38b36 0x1ae41cd86251b56) (w 0x1abc24589868737 0x136630b8ecf0d66 0x33621cdc2f50735 0xfcc2a0860d0bde)) (q (w 0x6cc6768b251a8a 0x254c50c8a5713ae 0x1d3c3a8875304b2 0x1ae4168837f14d2) (w 0x159c2cd4cd9815e 0x3cce261858a9e53 0x7a2503c21f140d 0x3042799ca4f1e66)))) (q (q (q (w 0xcfc60a8f358972 0x14c409889d10636 0x3ccc79bc5851b4e 0x280a799ca4f011e) (w 0xb4430686b30aa2 0x3c2c48a846f1dea 0x23f42c5886b015e 0x23c0dc890f11ba)) (q (w 0x3cdc79985e9004e 0x3c342c54f0b949e 0x323e647833e9e67 0x3ccc0f44f378f5e) (w 0x3a8a799c08f1e16 0x264c36587af15fa 0xdc41b986d30692 0xa41574ea3815e))) (q (q (w 0x274c3a78dc312d6 0x370e0578ea306fe 0x1104751c31b1dc9 0xb147538f398c2e) (w 0x3cc401382d1122a 0x6e46e182d1122a 0x2134446891111de 0x3a9e013886b03ba)) (q (w 0x1b2c3d18afd0ae1 0x1b4c0d9834912a6 0x2bc1b88373033a 0xa436485709e77) (w 0xabc57e80ed02ce 0x254c4b589d70366 0xdfc4e9874f0ea6 0x1aca79dc0af1e76)))))) (q (q (q (q (q (w 0x245479889191e72 0x3a9c2b38f3b05a2 0x774426858b10d6 0x237447e89191e66) (w 0x23bc488888d121e 0x17a4013808f0372 0xc6c6d34ea79e16 0x3cce34589091e63)) (q (w 0x15a43c84f399216 0x166c2ce83cf084a 0x1df43d7844b0892 0x21e449284711d76) (w 0x23ec49b892f1032 0x264c3d78b908f23 0x1a2c40b4b918da6 0x33847988b91059e))) (q (q (w 0x1040294b91804e 0x1a2428483a9022a 0xcfc18785a314f6 0x159c35881311b4e) (w 0x3c92020cf311722 0x35e44394053859e 0x1df422483f90b47 0x21b43fd847100a6)) (q (w 0xd3c020885d10e2 0x3ce40cb8ce10b0a 0x3cc46154041804e 0x4e479c87910082) (w 0x7a42c28f0b0372 0x9c0478ea719c2 0x58c59440418bd2 0x2d8e1d78b628bd3)))) (q (q (q (w 0x23ac19d831b1415 0x4c478580411417 0x1c2c64240419d4e 0xbd417d8cf49723) (w 0x250475f8655007a 0x2b742cd8d4508ca 0x1c0c4a98a1f0f46 0x249442d856d190a)) (q (w 0x9c05786b9125e 0x3c963458922807b 0x136279ec68b10b1 0x24fc49d8dc3058a) (w 0x351445188f9126a 0x287c3d1868b15ba 0x3cf4642870312a6 0x37aa26ccf25015e))) (q (q (w 0x3cec16889211b56 0x247444888f1109e 0x4c479884d90ace 0x15b479e4dc38b0a) (w 0x161479884d91b86 0x161401e8f311856 0x292419f403d804e 0x21da26cc6b905f6)) (q (w 0x21e47988a498d16 0x23c0dc8f39007a 0x1040ee8ea71e16 0x23e18d833a8083) (w 0x3a9c09880411415 0x5dc27040419e16 0x24e452d893a9417 0x21d41c68d589b87))))) (q (q (q (q (w 0x29b2785c2d11d4f 0x36240a88533171a 0x1a3c46a867712ee 0x25b2792c04d0b0e) (w 0x3cde28781511e6e 0x3cdc347897711a9 0x231c23880a110c6 0x9c40182cf1e4a)) (q (w 0x3bda792c041009a 0x161c4658f379a4e 0x3ce6422804d0372 0x1dec22588a9160d) (w 0x390c39684e50e12 0x144428a80af055e 0xb446af88d289cb 0x93c67e84e5058a))) (q (q (w 0x2e743408d6d043e 0x143c35486a512ee 0x231443f80270d72 0x11ac2b844e5919e) (w 0x275c454896d0b32 0x8ec4fb4b078e12 0xe04157837106e6 0x33f6396875306fe)) (q (w 0x3a2467e82d111a5 0x23542728677160e 0x3ce446380af0d1e 0x3c940ee884510c6) (w 0x4e443f88c5119e 0x10402680270372 0x3b043284d5f8d26 0x205476d8e890bb2)))) (q (q (q (w 0x1a3c40b4ec18d72 0x2bec5058567117a 0x3c9601381b9013a 0x11f43598617127d) (w 0x282c7198e010ace 0x24d44918817135a 0x1a3c73c88a311f2 0x3b02719ced906d2)) (q (w 0xc244f1835b04be 0x5dc4d6833b0e06 0xb3c602880d02a2 0x3c947198a911296) (w 0x13401381b903d2 0x252e2c38d5f0082 0x254c39e8b9515cd 0x2e561b6837f0e9e))) (q (q (w 0x2b644904e3382d2 0x9c16282d1195a 0x161c4278e330b0e 0x32b6347885895b3) (w 0x282c2b3856d117a 0x252c0ee8ad995b2 0x357c020804d0372 0x38ce52d88589297)) (q (w 0x6d427384eb12d9 0x24d4275c4711c02 0x242440b88a311f2 0x3b643478369117a) (w 0x1a7c3584ec199c2 0x2a4460285350922 0x7a42be8ec1058a 0x9c2c581b90d72))))))) (q (q (q (q (q (q (w 0x1040268d5f1296 0x212c6748b948923 0x1a3c77f8a388a6b 0x14d629a80af1db2) (w 0x241c3478a5b1211 0x2e5616882c5015e 0x24fc49c85a51425 0xd5c347825f0612)) (q (w 0x6cc38189e306b2 0x284e42b8ceb06da 0x370a792cea91471 0x5a41ac825f1d5a) (w 0x370e38189e31c66 0x6cc0b48ea910b1 0x284c3478f251b86 0xb141688b95004e))) (q (q (w 0x12440ee8a138a6a 0x9c0dc894b0b16 0x12466af8041009a 0x143c4a5c5cf1601) (w 0x2e566a889771b12 0x2e5443a8cdd1ab1 0x33760dc81e90ff6 0x143c347897710ed)) (q (w 0x33740ee883d18ae 0x33762c3886d1e16 0x2e5443a8dab1ab1 0x7a43fd8f0b0afa) (w 0x212a5cac1b90b16 0x2e52719c8ff02da 0x1346af849119ba 0x3a9a5cac041004e)))) (q (q (q (w 0x20f4434836d1e26 0x124466e8b9503ba 0x13401381b91abe 0x39e449644918082) (w 0x2e725cac1e90d1e 0x3abc3118cdd9806 0x32d4168892b0caa 0x21441b68ee3058a)) (q (w 0x161c48d8b9503ba 0x13401381b90d72 0x357e0208491119a 0xb44495868f1b85) (w 0x5a476c81b3058a 0x2e540ee885106da 0x6e46af8901015e 0x1244466804d004e))) (q (q (w 0x1246248886f0082 0x2e56248804113f5 0x38026afc22d1ad9 0x206404e8e5708fa) (w 0x1a3447d8937114e 0x254c72b4dc386d2 0xdfc346874f1032 0x20647178ebe9c03)) (q (w 0x38046e186b30d1a 0x370e7808a0b0ace 0xb3c700c68d1031 0x216a6e1cdc31d4f) (w 0x3afe2b68ea98d1a 0x370c0ee8f011416 0x13401381b9172a 0x26942c384910082))))) (q (q (q (q (w 0x14c3d74b958922 0x7a4238819712da 0x233c43f81b91006 0x25c42cc4f25815e) (w 0x1b2c19f85710236 0xdc41b98349043e 0x3ce61bf8381055e 0x229c40c84eb1215)) (q (w 0x1a341b488fb126e 0x33840dc8ed919c2 0x2e544fd804d1d4e 0x13ae02080270922) (w 0x3aa2753c36d1d51 0x1d3c4a981b302d2 0x2bc78b4f3b86fe 0x3cee7538f3b1e2f))) (q (q (w 0xdf451e832506ad 0x254c4f1874f064b 0x216c0b481b30e06 0x3a9c78b868d1e7b) (w 0x77479d82c70596 0x6e409c89fb09d6 0x1244020804d004e 0x13ae24889a5172a)) (q (w 0x1246275849113f9 0x1ae47578bc31c3d 0xcec0a88c0489d7 0x312c22985cc972b) (w 0x283c12c821f0b4a 0x26cc47282ad055e 0x1c1c395809d0d72 0x6e42c388df1cae)))) (q (q (q (w 0x3a446018c0488a7 0xd6c12c825f11ca 0x114c5498b950612 0x201472b870313c6) (w 0x237c0bb81b90d72 0x15b450544538b0e 0x237c22981dd108e 0x28b2229c1b90b0e)) (q (w 0x23840dc880508e2 0xcfc0a88976972b 0x1a3c15788e9043e 0x5a40d987070e56) (w 0x296c4734bc38372 0xb145078a2d08de 0x2e540ee88471786 0x6e422988db19de))) (q (q (w 0x230c470804d004e 0x1344d480410922 0x124443280410922 0x14245b1872c88a7) (w 0x1a9410f8bbd055e 0x14c4098833f0676 0x16244638471059e 0x265c32588d28923)) (q (w 0x159c28488d10d2a 0x23541d783f307f2 0x1a2c22584490b36 0x143c3be87af0fb6) (w 0x235c0988f2500a6 0x200c16784710922 0x21fc46788c71196 0x162467085850372)))))) (q (q (q (q (q (w 0x3042029c1e9032e 0x2744352833f177a 0x124629881311b4e 0x32322b9c51d0ae5) (w 0xb3c4cbc7070e56 0x33847038809135e 0x10bc2b94b638b12 0x34c57e859b12da)) (q (w 0x254c37387a3085f 0x15ce47884710e0e 0x11c437489d7085d 0xd44156442f91e2) (w 0x10bc3a9872d06fe 0xb3c49285730366 0x10bc4cb827c885f 0x174476d4573859e))) (q (q (w 0xfe44094b958c1a 0x119464c84490d3a 0x2a445ca8be50caa 0x205c64682c505a2) (w 0x2a0c39587790d16 0x206413e87030e0e 0x4c45b18573101a 0x6e435c80530922)) (q (w 0x9c2c48ce10b0a 0x114c0f481970082 0x2e56098833e80a7 0x1c1c39581311919) (w 0x246c407827d059e 0x338402988cd1202 0x162402080270372 0x3b3a029c4530b0a)))) (q (q (q (w 0x4e43498cfd058a 0x119438488cf10fe 0x32144a987a30b36 0xa1c1948c5c9787) (w 0xb14156838106fe 0x235c28e87631d9e 0x119c23588d31786 0x16646a288d108ca)) (q (w 0x1d3c3d18add0b36 0x1c1c4a98a1f0e56 0x2bc6938c850e06 0x233c46388cb108a) (w 0xd625e1c87f118a 0x1d4c3a1837f054a 0x3a42158e9a854b 0x256c2cd8599098e))) (q (q (w 0x1c244eb819f0342 0xdb42b682a50dfe 0x240c7038e331096 0x2bc05188ed1112) (w 0x3a62c285890152 0x3dc21586611d2d 0xd5c2cd8599097e 0xdb42b68c410342)) (q (w 0x240c7038e331096 0x67e2c2858909be 0x68412e846700f9 0x1b7c2b883530b36) (w 0x369c62d86cb0612 0xdf416382cb068a 0x2bf41b6816906fe 0x247444888f1109e))))) (q (q (q (q (w 0x278c37e89251c0e 0x254c3d1874f0e06 0x1f62c280e91c22 0x287c4f186fd033d) (w 0x38444a987a30e06 0x39aa0cfc58501d2 0x2bf45a6859907ea 0x9762b487608343)) (q (w 0x68657e81a10ad6 0x316c1a2836906f9 0x214c41f885b0342 0xc246d343539092) (w 0xd4c1b6842b86ae 0x5dc0cf8131191a 0x1d3c3d1849100fa 0x254c4f18a1f0e56))) (q (q (w 0x3a470887030e0e 0x10401381b91786 0x33422985850b12 0x10aa074c05303ba) (w 0xdb4215c70313c6 0x246c4288a4304fa 0x77407488cd1202 0x10401381b900a6)) (q (w 0x14e22985850b12 0x1dec4eb86d91a9d 0xdac39686d50dd2 0xdfc64683290692) (w 0x168a074c2cf14c2 0x3a43a7896b136a 0xb3c24888790262 0x6e409c87fb19c2)))) (q (q (q (w 0x21a4437887110ba 0x14c43180270b12 0x21d2074c4530082 0x21a478989d10bb2) (w 0x131e41e836d0b12 0xc241ab8e850e85 0x35e44f345a39b4e 0xdf43a7873d06b2)) (q (w 0x15b426388790b46 0x77441e8e2106da 0x21bc431886d01d2 0x10401381b900a6) (w 0x3412029c4530b0a 0x382c2d289671a72 0x301c2938693141a 0x159c2b483a50f26))) (q (q (w 0x1ae43f1859b079e 0x2dcc1d788d911c6 0xfd41fc88e508e2 0x4e440284710892) (w 0x219447084df0372 0x161446f858911b6 0x3dc73a8c4a81d3 0x1a4c3458a0d0f02)) (q (w 0x12fc1d287930a4e 0x238c2cd859908d6 0xfd42b6817711b2 0x2b745a688e507e6) (w 0x774423856d1882 0x287c3bc87a301d2 0x1c0c383895313c6 0x33bc46f89ad02ee)))))))) (q (q (q (q (q (q (q (w 0x2384461886511b6 0x137c2c4858500a6 0x6e4020802708a6 0x7f2020c1390d72) (w 0xc6c6e78e951402 0x3a60e68ed880a7 0x2cea07bc09d059e 0xf3e5278ef11402)) (q (w 0x18347598ea11229 0x2c45e289830d66 0x3aec3ed8053079e 0x293c0e682cf013a) (w 0x293c02983ce88a7 0x8b45ef44c79016 0x9c22984c68b47 0x14c4dd44538b0e))) (q (q (w 0x293c02944c7949e 0x131c48c868b122e 0x1bfe700880a898f 0x114e2c38453098d) (w 0x162c7868a4f0985 0x1c24642445388a6 0x914024478199fa 0x34c06786d908f6)) (q (w 0x6640b381250d82 0x6cc0da86d302ca 0x33f407b86e90e12 0x2244478884f0093) (w 0x161c0e68139123a 0x1a4c013809d059e 0x216449a8780819f 0x33c029868f1146)))) (q (q (q (w 0x27416785870272 0x293c34981cd004e 0x24343c0884c819f 0x1a4c0678911111a) (w 0x27416785870272 0x3ce2067c1cd004e 0x1c1c4a9872b0e9e 0x25b423d85711152)) (q (w 0x24940ccca8d0a2e 0x247444888f1109e 0x9c04e82cf039a 0x24dc4538cfc8f03) (w 0x32142cc87090a2e 0x4e43c08ea90ada 0x3aec3d782cf0b0e 0x1e060e68027013a))) (q (q (w 0x1d3c3b08e6f14c1 0x254c290851d08ee 0x15b464285990b36 0x22344868919109a) (w 0x33c3c088ef1222 0xb3c04e8ebb0f5e 0x33e2c381cd004e 0x19dc4bb8c6b1c99)) (q (w 0x203477c87f88f03 0x7342c380cf1016 0x1af412286c4819f 0x4e43498048848b) (w 0x240c44488ed11fa 0x1260e68027059e 0x1ebc02481991215 0x212c29e82cf1d76))))) (q (q (q (q (w 0x22244818ce11012 0x33c2c588fd11da 0x1260e6802708a6 0x33e1b08daf1c09) (w 0x185c76782f50c0d 0x143c2c68f2c8333 0x181e17a8ede88a7 0x1e4e4bb85331dd9)) (q (w 0x130a454ce891229 0x61e0c3857d1d72 0x22c601848301b9 0x12c0968e3902be) (w 0xf3c4ea44c38176 0x2f12471ca4f0306 0x1f92128c251090e 0x1ae42448e670c0e))) (q (q (w 0x2dc13781ab04a2 0xc3c1e789d50102 0x130c471836306ca 0x2162128ca4f1cf2) (w 0xf3e34789231dee 0x15b442c44c38b0e 0x734261868f1246 0x2e7477744c38b0e)) (q (w 0x3bec30e8c031666 0x293c2c3818f1b7a 0x151c05485368c0f 0x1c2423c8a1f19fa) (w 0x46c0d88b7b0e06 0x3f41d6815b0842 0x73409c86a50d02 0xb442b6816b0d26)))) (q (q (q (w 0x264c05480d881fb 0x166457887af093e 0x15b40b581cd1572 0x143c5ce80fc8a6f) (w 0x3f609c82d10a6e 0x24544548f2b15bd 0x1642d38b3501fa 0x2c435c818f0c0e)) (q (w 0x245c44688ef109a 0x293c3c08911121a 0x2ccc00940fd8b0e 0x46c55c850f173a) (w 0x396c4ea8d331bd6 0x130c486884d01fa 0x10452782510f02 0x161c02481cd004e))) (q (q (w 0x2ec11a8d0a81fb 0x39b2128c04b025a 0x9440fe44c38306 0x60c2c3831b1d2a) (w 0x3b9448c453782fe 0x14de29b86079376 0x3723c0c08b0355 0x20405b8f190912)) (q (w 0x22a44dd89d49153 0x13c54a831b0632 0x30645f58f1106c6 0x340c745378a6e) (w 0x36cc50048a98016 0x113c243897c91c7 0x169c1cd8d031ca6 0x1ae4471821b1b7a)))))) (q (q (q (q (q (w 0x172a471c0b70b0e 0x113c4f3c24b04a6 0x238c02780dd01b6 0x63c05b806900a6) (w 0x14dc2c386b9149e 0x14e020804901fa 0x57c0ab84d701fd 0x113e6d9836281ff)) (q (w 0x3f40298b290c0d 0x22c14a80da80a7 0x9bc70440fd86ca 0x3a29bcc1906ca) (w 0x12c54a8d8701fa 0x62444540fd9832 0x17fc47e48e38316 0x23f478a80530b16))) (q (q (w 0x126029858b0092 0x1cb2029c445030d 0x14c7864187998a 0x124222858b0082) (w 0x1ff455e801680a7 0x353c0768125100e 0x1c2436d81b3036a 0x1cb439b873b0dd2)) (q (w 0x1df43d78329069a 0x264c3698a69055a 0x3a22ffc0af039a 0x34cc10940e9815e) (w 0x293c60c8cf501fa 0x3c00a8e2c81fb 0x1b6e19887e48da7 0x7b43b482cf19f9)))) (q (q (q (w 0x3fa0f6c7b1002e 0x4b45b8833f0066 0x6cc38481ec81ff 0x7b60e681630316) (w 0xb1454885e70ca5 0x4e435c82370bfe 0x179e5278693004e 0x17fe5278d331675)) (q (w 0x36cc1b282590bcd 0x9c553831b0bfe 0x2bc09c81ed039a 0x124222858b004e) (w 0x14c07f8a4f0d26 0x2b0c59d41ed8082 0x293c2ab818b03fa 0x158c5568f0e8bcf))) (q (q (w 0x9c55384451a92 0x3fc0f685e7039a 0x124222858b0082 0x1f8c00b41ed80a6) (w 0x3fc3e88f150a2e 0x6240c58163088a 0x3bf455340178082 0x7b400b8027039a)) (q (w 0x14c02484450b16 0x34c0cd81b2802f 0x1ebc37487090b36 0xb3c2388ebb19fa) (w 0x280a0f6c0af039a 0x11bc77a82d10c1a 0x7b44058f05122a 0x2a9c1878d33111e))))) (q (q (q (q (w 0x293c07f89d50316 0x2bc0e681390d26 0x3fe426888d1222 0x37441688dab1229) (w 0x27540968a95132e 0x15440c581890366 0x2a9a0f6c1cd02c6 0x2bc0f681cd1d46)) (q (w 0x14c00b80ff1232 0x10402484450b16 0x4c0ca4017804e 0x1a143524049802a) (w 0x14e6c18c0300a2 0x3fe35c82f51741 0x1a0c02985810d61 0x234601816080a7))) (q (q (w 0x43c00a81a7009e 0x110c63e831683db 0x158e08981568887 0x1a9434080b10759) (w 0x16045cf45e79806 0x35b2329c5e70bff 0x1a163548977049e 0x357a2a1c11b0a85)) (q (w 0x161c02487379d6e 0x1cee0898d708093 0x35b4009800f03ed 0x385a342c9770d0a) (w 0x93c6c449938fca 0x53419d833f0642 0x2a541088089034e 0x2262c086851326)))) (q (q (q (w 0x5419f824d02ad 0x536044810f0252 0x179c2c0873b0092 0x7b404446858ca6) (w 0x179c2c080490113 0x126342865300a6 0x73440482cf1d81 0x6140c0888a83db)) (q (w 0x14c7048a950112 0x15f432985e703da 0x104024858b118e 0x12600b804d004e) (w 0xcfc00780330ac5 0x3852019c12d152a 0x6140c0808983f6 0x534029873a83db))) (q (q (w 0x194c2f3803303da 0x11142c580338afa 0x12600b80410092 0x7344658f371089) (w 0x14e0e6858715b2 0x275c6ff819d0b35 0x11c407b8cfd06e2 0x231c4018845059e)) (q (w 0x73443f88c5119e 0x15e45d540f799c2 0x2a440f6c5e7029b 0x9c09c80f70a6a) (w 0x234a07bc693039a 0x2c1c67e82d103da 0x231c42280af09ca 0x4e443f88c5119e))))))) (q (q (q (q (q (q (w 0x9c07b8693039a 0x14c2c580f71426 0x1340e680270092 0x91c2eb4049802e) (w 0x295c3a7864b0702 0x25743dd870712a6 0x1454273858d0ec2 0x15ac2b4893711f6)) (q (w 0x91c1074053924a 0x1d3c3b086450702 0x1c1c4a9847914ae 0x23ec0e6895d15e6) (w 0x24f207bc8a7126e 0xaac60381ed94de 0xcec11b823b0fca 0x36144d744e5947a))) (q (q (w 0x1d3c74f895308f2 0x49409184e50702 0x18341bd80f70236 0xda435886b30cfe) (w 0x229c49b88fb06d6 0x26ec2b5856902ee 0x2494505856700a6 0x3b8a029c027039a)) (q (w 0x32dc1f840f7839a 0x33d41d6822d009e 0x19fc33e86250c46 0x14c35886b31282) (w 0x370c09c89bb01ee 0x7345058567004e 0xcd2029c587124a 0x45433e80f78626)))) (q (q (q (w 0xf242ee83ad19ea 0x1894311845d1376 0xb444a084890caa 0x15b442d8053058a) (w 0x370c35c89251416 0x1a340e680270b0e 0x5c024804d13f6 0xdac1b48a3c80a7)) (q (w 0x390c4e98a3b0476 0x33d2092c0af039a 0x1e04358837b8cfe 0x13640d981630afa) (w 0x2504092811b132e 0x1194238846f1032 0x4e479d89bb145a 0x9c48580af039a))) (q (q (w 0x1ac4312837a824b 0xb444a08ea70aee 0x44c33f80f686f7 0xdec79e862519ea) (w 0x119432a86570bba 0x20644dd8a2d0792 0xb1c16782cb1282 0x2bc09282c505a2)) (q (w 0x73409c86b91216 0x162c346802713f6 0x5c026804900a6 0x60c29b40178082) (w 0x136c79a40499116 0x2744352815b0636 0x4c419f833b149e 0x5c2c280410a62))))) (q (q (q (q (w 0x3de26e83ac80a7 0x58c19f822d01f9 0x265c642885b0366 0x162448580af0262) (w 0x3f60e68585124a 0x1ae401e8e9d1bd5 0xb444a082c50262 0x2bc2c2879101fa)) (q (w 0x73426f85891216 0x9c02080170272 0xc8c6d6405380a6 0xa406c40fd9bd6) (w 0x4962c48f3281b3 0xe6a1bdc68b1211 0x2421cdc6b91d3a 0x24635c83c91712))) (q (q (w 0x5c406c43f189ba 0x25ac0d982af02ea 0xdfc4e9874f12a6 0x1664233825c89b7) (w 0x1e8c57e869912da 0x166212ec1cd12a6 0x275c22686990a82 0x964158872d0ef6)) (q (w 0x31541b2802b0052 0x9740d981b502c6 0x2bc0e6834518b6 0x396c69987a084bb) (w 0x6cc0b18a4f1bd6 0xd160e689970d16 0x2c3a272cdad1bd5 0x205c01e819701fa)))) (q (q (q (w 0xd3c3458935127e 0xb3c16382d10d26 0x73479883450596 0xf601380af0262) (w 0x3cc401e868b1145 0x1a2c7988922807b 0x3f600b858500a6 0x14d60f881ef0561)) (q (w 0x6cc0b18c1909c9 0x9741be874f12a6 0x228c47c8935127e 0x1a4c79883450d16) (w 0x161466c8131015e 0x4940e6803d004e 0xf607e801700a6 0x14e2c284911249))) (q (q (w 0x56a07ec3131b4d 0x49660f8cf50226 0x3a74092852b0121 0x4c435c836d10b6) (w 0xb2c4a08819064a 0xb1416882c7059e 0x254c4cb89e30e9e 0x5dc13e80af0e06)) (q (w 0x4c424888d71216 0x9c020813900a6 0xf400b8589039a 0x11bc0cc892080a7) (w 0x25b4116891f08ca 0xd2434c833f084e 0x25ac4eb874f0702 0x6cc1a882ad0e5a)))))) (q (q (q (q (q (w 0xdac448891d132e 0xdb4217880d06d2 0x248c0e680af0d26 0x24449041258d16) (w 0x137409282c505a2 0x2034345892301fa 0x7341b6842f109e 0x2bc2c281310d26)) (q (w 0x28ac1d640919c0e 0x203403e83c909ba 0x248c07482c5059e 0x24466c89210d16) (w 0x73435c88cb1c0e 0x31c203ec6930b0a 0x21c39681ab13ae 0x8b44408cf9055e))) (q (q (w 0xcfc72d831d043e 0x3f409886991b4e 0xaba043c68b11aa 0xe043a7896b01b2) (w 0x58c0ba8171010e 0x4e44cb81b3036a 0x1f409884df039a 0x231c05788c510fe)) (q (w 0xfc446a40878b12 0xb3c46988030d16 0x2f0c04382c505a2 0x9c2c28589039a) (w 0x301c30f8b38810f 0x109c11689051c12 0x240c4448349067e 0xd6a048c68b1212)))) (q (q (q (w 0x4a06cc2ab19b6 0x106c30f8969183e 0x16946258a1519be 0x36412c825f120a) (w 0xe043a7896b0e7a 0x1a2c48480fd0122 0xda41b585850d72 0x4c45b1858902ee)) (q (w 0xfc44844091839a 0xb1416889070d16 0x7340cf8b630122 0x9c03e81310b12) (w 0x287c0d08c5a8123 0x9f44a987a30e06 0xfc449a40d9839a 0x217a074c8111266))) (q (q (w 0x362092c38f0722 0xd4c07481250a6a 0x1e8c34582c505a2 0x265c50f872b0e9e) (w 0x15cc381870712a6 0xda404880af04fa 0x104043817706da 0x4c43498585039a)) (q (w 0x5c01e805300fa 0x1ae45154087804e 0xf2426e83ad0123 0xb3c401868b11aa) (w 0x336426d88d3058a 0x23144638bc3015e 0x73409c86b910fe 0x1f42c2858909be))))) (q (q (q (q (w 0xf2407b40d9804e 0xb4448380911212 0x67c5b18ee3058a 0x73409885890d72) (w 0x10ac13e40e98d16 0x21c06c817701d2 0x14c0e6802700fa 0x225a00bc017007a)) (q (w 0x24b472d831b1402 0x243c01eca4f0d1e 0x1ae45e44053802e 0x21e1918c5a80fb) (w 0x387a06cc17f112d 0x1ac471e8d6d045a 0x194c73c85e70b02 0x3a600b8053134a))) (q (q (w 0x2e6207bc08101b9 0x3a44d285870f26 0x203a074c017121e 0xb44167892b14b6) (w 0xcc428419f858a 0x24b40cf8ed906da 0x240405789a50d1e 0x14c46680e90b16)) (q (w 0x1040138017121e 0xa8430d8928833f 0x26920d0c25904be 0x67c0df88510066) (w 0x14c02080e90b16 0x16946f64033802e 0x122c4b440538d72 0x11342cf8d1281d3)))) (q (q (q (w 0x240435c8e1b0bee 0x9762ff83ac833f 0x24bc60a80b11bd6 0x24b4642868b10a2) (w 0x161448d8f31132e 0x9c2c48901015e 0x1a2c49743258262 0x307c3298e1e868b)) (q (w 0xd4e0988531173a 0x28041b1823501b1 0x1a2c496831b1042 0x26dc4288353125e) (w 0x4c44668325037e 0x36602080170066 0x4c460f80e909b1 0x3a41cd8dd081d3))) (q (q (w 0xb44167892b101e 0x10409880d9058a 0x23340198585004e 0x110c0d540d9802e) (w 0x1f42d285d2864b 0x87c0cf89290c36 0x1cac3bc8a7f0562 0x67e35c83590e82)) (q (w 0x684494829f1429 0x387c0cf825904be 0x67e2c2858901fa 0x68650f84850d65) (w 0x26cc2fa87290c1a 0x2404057891b1c36 0xeb411683e2853f 0x1ae430f861d1c3e))))))))) (q (q (q (q (q (q (q (q (w 0xd4c59c86b286a7 0x161407e85a50b2e 0xa7c4948c2b0b12 0x124449785850b12) (w 0xcc06c834f004e 0x3b9c275429f802e 0x1ae45ce8f051d5e 0xdb474e885086a7)) (q (w 0x1ae407e819f1c3e 0xd4c49780e91856 0x5dc2c48901015e 0x2444b485851236) (w 0x203c16282d11256 0xcc06c829f059e 0x5e0208027002e 0xce434858710d9))) (q (q (w 0x1fe206cc6b918f1 0x340a0cfc1d503b6 0xc6c43b41db9982 0x293c435868f1de6) (w 0xd4e0948770853f 0x5c4318017053d 0x15245c08546853f 0x179c2ff8d008737)) (q (w 0x57c19f8f1f049a 0x2e74352815b1b4e 0x21da126c1310a62 0x93443c868b011e) (w 0x5c14f813110c6 0x3c2c4fe424d8082 0xfc63e98c42853f 0x4c00780150f61)))) (q (q (q (w 0x38c0338094884f 0x213204ac65501ca 0x3adc43b40e5995a 0x21ac4fe8d010d1e) (w 0x10be2be86b28857 0x4c00780150f59 0x12160ea884a8887 0x227c49988f712f1)) (q (w 0x136602880f68917 0xa7e00b829f004d 0x1a8c29985b514d9 0x18343d544db8d4a) (w 0x194c21544dd8ace 0x315c19c883d0626 0x143c33b886d09b6 0x27f477f89fd12ee))) (q (q (w 0x134347829f10ee 0xa7e126834f002e 0x1fec1c680e91a01 0x3a616882cf10ea) (w 0xc74116838d1325 0x3f40988da7067e 0x5e40fa44db90ee 0x1f4c1ad85f70c96)) (q (w 0x1ca44b589e31506 0x8b44c982ab050a 0xcfc184831d043e 0x3f412f81311b4e) (w 0x11bc4ed80a7015a 0x3a472884db10ea 0xfe412f886710ba 0x16144368d7910e6))))) (q (q (q (q (w 0x21dc07e858910d2 0xa7c24888790d16 0x104013824d069e 0x1ae45b440a7802e) (w 0x29c00b886e815b 0x29e1d78a3e802f 0x2b635c80ad16bd 0x176430b8bdb0bc5)) (q (w 0x195417a880481d3 0x7d635c846508e2 0x237a126c6771871 0x1a8a14fc8dd0b0a) (w 0x153c35944db8cce 0x13ae35c860509cb 0x2d1a295c1c1108d 0x17fc08c453784be))) (q (q (w 0x2e740ad8deb149e 0x14c40988491075a 0x162c08cc0b1182a 0x1bc4507415b8082) (w 0x5c058815b0b0a 0x124608c8a0e82b7 0x211c2b1c1c11571 0x46c5a58d050bfe)) (q (w 0x300c5c68c730bc2 0x25dc6c4824d0a1e 0x238446f81190922 0x56c2c388650082) (w 0x1bbc4fc4041802e 0x56e34688dc8233 0x5c020824d91d6 0x14dc39f82b08923)))) (q (q (q (w 0x23a418d88c304be 0xcfc184821f0d16 0x4c402088eb1b4e 0x237c4568cef10ca) (w 0x7d22b9c0170b0a 0x7d623788e70c4a 0x12422e9c56d15b9 0x124600b88e50ae6)) (q (w 0x15ce12f87c51699 0x23ac248858902b5 0x2832248c0170082 0x2b22f3c041002e) (w 0x341430f80ad89d6 0x37b4275c5a51c16 0x169400b86b91cb6 0x13aa2fac4910bce))) (q (q (w 0x179c2fa813117aa 0x932248c0170922 0x5c02084910b12 0x10614a8e04802f) (w 0x15442cc8c9506c9 0x5a40d9424d8ace 0x1e72275c1c10923 0x179e2e981c11722)) (q (w 0x17d61fc816b16ed 0x21cc42a80af09d5 0x3842275c8d1120a 0x21b442780af0382) (w 0x3212329c8cb11fe 0x1fe2342c56d13ba 0x34da377c1c10396 0x1f94220473b8436)))))) (q (q (q (q (q (w 0x3c0a39fc2f905e6 0x379443a40cf819e 0x1dee3f28e948e83 0x24e2329cc850ca5) (w 0x1f8a3c0c8d304be 0x244c42a851702d2 0x241449e88731026 0x161448f479191a2)) (q (w 0x215423886850f22 0x1e4648288731026 0x2f542ee814f04ad 0xe1400b414f845a) (w 0x19fc2a686b084af 0x2d2410a454d8c0e 0x160c03d84d3099a 0x1abc21f80970832))) (q (q (w 0xcfc18883310d62 0x16140988da70322 0x10662a68e18812f 0x10646d380970fc9) (w 0x95c17982f904fe 0x78c0638adb1c26 0x351204bc017070e 0x1f8c52b87a308a6)) (q (w 0xb4c0b4870712a6 0x204c42a84eb0f22 0x2344482893910e6 0x86c18040c799c2) (w 0x19dc6c6427f8432 0x114e13f8d370602 0x34d42b38a071ad9 0x9c229829d0d66)))) (q (q (q (w 0x2132229c27f058a 0x6d42ce816909ce 0x1cb438489d70366 0x9c4fd89fd1366) (w 0x114c1628adb018e 0x338404b8d1f070a 0x5c1c381b903c6 0x3ca435940c7804e)) (q (w 0x1cb414e89d708a7 0x92c15783010f23 0x31c098833f043e 0x25c68f8ce10372) (w 0xb14013838703c6 0x2cb204bc017070a 0x74c3fd40c783c6 0x2bc43141d38dde))) (q (q (w 0x92c19f46ef918e 0x1cfc18784408f57 0x5c220c38505e6 0x34cc6f8473f812e) (w 0x3bcc0968c9d0316 0xc6c6f147b1949e 0xe145278ef30f62 0x1f16098858b0f63)) (q (w 0x159c4348d4510e9 0x275c0b186b30366 0x1cb46db829d0e12 0x87c12582af1b66) (w 0x33843e2833b067e 0xb140dc81e304fe 0x5c0138385070e 0x26ca04bc73f012e))))) (q (q (q (q (w 0x1cfe383872b184e 0x2144437816916d9 0x1cfc1c381b903be 0x31c050c80f0142) (w 0x31c22088cc818f 0x31e4948017004e 0x2840efc1e3070d 0x24044948017119a)) (q (w 0x1aca050c097004e 0x387c6db829d0aa2 0x246c3d8833f0496 0x203c13f81bd0bea) (w 0x2144437825703be 0x31c49580a115b6 0x5c04b89011252 0x2862378684812f))) (q (q (w 0x2112063c1c115cd 0x110670882578ca6 0x166c2b38d811339 0x1c1c4a98a570f46) (w 0x191e2e786468aa3 0x194e3578433130d 0x1ec66d88e0501b1 0x2a1a3e2c1e315fd)) (q (w 0x21ac28b8c3d049a 0x161443a88790ff6 0x20460de8850849b 0xbcc30b86db0d5d) (w 0x3b5c32986b28db7 0x369c36d8301053a 0x2b6c04b86b90b16 0x5c1c2838703c6)))) (q (q (q (w 0x1194367872c8ca7 0x964544821f0552 0x38f419886090672 0x36c42b3854f13ea) (w 0x185c05686b30d5e 0xe1c0dc80270d72 0x2b61c282f3058a 0x2b2154ce8d1191)) (q (w 0x25c1c381e319c2 0x2b63298027002e 0xc0414e84e51dad 0xe140f18653015a) (w 0x5c04b86b9070e 0x21f47218770815b 0x280408d821f11c6 0xcec19c8b7106c6))) (q (q (w 0x2b45eb858a89cb 0x8640298d6c8a9f 0x153c2c2822d152a 0xcfa04bc0ad012e) (w 0x24522a7c1311bde 0x1e8c324859d1b72 0x6d4383895314ae 0x9c68f8ce1049a)) (q (w 0x62c78c424d8b16 0x76c306824d112e 0x46c0a886a90b16 0x92c2728bdf067e) (w 0x6e416282f904a6 0x153c2c58387070a 0x2a543e28097149e 0x5c0568219042e))))))) (q (q (q (q (q (q (w 0x1abc2038986812f 0xc0414e8ed70d66 0x1ae41c3838503c6 0x19fc69b40ad8b0e) (w 0x27434241db8436 0x93648a880b08fa 0x13962c48eb71b39 0x16241c282f30831)) (q (w 0x153e00b80971c26 0x194e3c983cf1aa1 0x1b3e5058e2309c1 0x2bec48f873f1c21) (w 0x26644fe86cf1196 0x78c0dc86531516 0x1acc3578567070e 0x9fc2c4802715b6))) (q (q (w 0xc0414e80ad052a 0xe1c0f1854f070a 0x5c04b858715b6 0x21ac126890c8ca7) (w 0x194c126c8b3109a 0xe1c2a781b903c6 0x161c00b8adb0b12 0x53c1c5454f812e)) (q (w 0x53e00b854f05f2 0x3842215c5890855 0xcfa329cab112de 0x94c12586a902a2) (w 0x1b3a36dc385070e 0x145c32946cf9d7e 0x2484492880d15f6 0x74c2c386cf1196)))) (q (q (q (w 0x162421586db098e 0x1f1410b82190b0e 0x53c00b854f15b6 0x53c1268027012e) (w 0x16242a787c503a6 0x5c56d80970b0e 0x162470989a4829f 0x9360a78097002e)) (q (w 0x24a4717803d1199 0xb14407824d015a 0xe1c1c28b7d03c6 0x246c2c4890f10de) (w 0x22dc00b8adb0b0e 0x25a00bc097029e 0x269400b814f09ca 0x5e04b814f0b12))) (q (q (w 0x1ac201ec2f30709 0x2b634180979cc6 0x53e0e681c7104d 0x9360e681d91039) (w 0x20bc412827d1039 0x398c45e442b9056 0x2ca446144c78cee 0x13862708a0b02c6)) (q (w 0x1a342b388bd11d5 0x53c46e8a0f09c2 0xa8c00b88df10ca 0x25c2270c5890b0e) (w 0x24fc40b89ab013a 0x3992272c5190d1e 0x1c1c4a98a570f46 0x245404e847d036a))))) (q (q (q (q (w 0x223a272c4e51016 0x27423e82af0f22 0x202c48a821f045a 0x139408d8121067e) (w 0xb141518017098e 0x1a3c41c44e58b12 0x131c0f084e5105a 0x384c1c28387015a)) (q (w 0x13962c482a3002e 0x189433f8b1d19e9 0x159c4a086b30d62 0x1c2c3d785991356) (w 0x30c440c809d036a 0x223a2a7c1210d1a 0x1ac4312867f163a 0x26ac2b389150d66))) (q (q (w 0x17a446446538b32 0x1ebc38589ad0366 0x30c4405809d0ca6 0x146c303854f121a) (w 0x1dea2a7c2a3002e 0x224a2f4c0151b62 0x194e00a8013001e 0x1b3e416868d1075)) (q (w 0xa8c00b84e50a9e 0x21da272c5890b0e 0x21ac4fe868f098e 0xa8c00b84e50a9f) (w 0x3862272cb7d0b12 0x79417b82f1015a 0x216a36dc385070e 0x24323bdc9251572)))) (q (q (q (w 0x1dec346884d1572 0x79417884188ef7 0xcfc1c28387045a 0x1b6c28d877b0236) (w 0xcea3bdc2a3002e 0x1e461b18a011b46 0xe141c381e51b9a 0x13942c4877a8f27)) (q (w 0xa8c00b854f0b0e 0x70440d454f8b12 0x73c41e477b838e 0x153c3e2c77b103a) (w 0x1396151801709ca 0xe1c1c282fd03c9 0x138627284e08a9f 0x1396774846f15c1))) (q (q (w 0x2bc237816915c5 0x206c41b882b104a 0x238e39f8ee89167 0x79417882f70831) (w 0xa8c00b8387070a 0x106615180170db6 0x1b6e41585251215 0x2bc23786851a45)) (q (w 0x25c669089590db6 0x2ae4484811b0f05 0x212c4858e070d16 0x11bc4ce85988f07) (w 0x11044a985510f46 0x11062c28783015e 0x1102050c0af0141 0xbc417b8e1912e2)))))) (q (q (q (q (q (w 0xe143c981e5058a 0xa8c00b854f070e 0x32ea220c4190b0a 0x154635886af0a52) (w 0xbdc70c86830d4a 0xe1c1c281e505e2 0x106422087838b0a 0x292220cc2a3002e)) (q (w 0x192430686af0cfe 0x14942ce87a914ae 0x2b2220c017103a 0x340422088790f06) (w 0xb146c582f105ee 0xe1c1c2887503ca 0x106443480170a9e 0xa8c00b87c50546))) (q (q (w 0x242c34688fc815b 0x246427289408833 0x31ea220c51b1076 0xbcc53a478383c2) (w 0x1ae42ff87830c4a 0x25c629288d68f27 0x348c36d842b04fa 0x20d4292893c8857)) (q (w 0x261e0d186b292f3 0xe1c70c829d1b6e 0x1b0c1574993870a 0x114a361c9f10e16) (w 0x114e3c9829d1a3e 0xcec2d385030b89 0x354c32683310cfe 0x193635c86b30d62)))) (q (q (q (w 0x11c440c85250fed 0x1e4e2cc859b0db6 0x1e4c2b3864d0a99 0x5c1808e131c32) (w 0x7843d784530546 0x25622a6c385070e 0x159c35486b31922 0x347c2ce859b0a1e)) (q (w 0x1f6c2a682f904a6 0xb1467086c30f5e 0x5c1c3838503c2 0x15365be80ad0546) (w 0x1e8c4f88a191ae5 0x264c14e84530f5e 0xe1c0f086b91c32 0x172a229c385058a))) (q (q (w 0xcfc35c864d8a06 0x15f45438c3c8d87 0x94c361858b1afa 0x35d443a84530496) (w 0x1fec1c282c5002e 0x83a229c38703c2 0x8f4214807f0dbe 0x34c22480650512)) (q (w 0x286415782ad01aa 0x1ebc3d189f10dd6 0x384c43c85250b3a 0x11c4229832304fe) (w 0x7841628ce10ff6 0x2b40cb8387070a 0x21741518017103a 0x2df42a6886910e2))))) (q (q (q (q (w 0x1c2c375813c80cb 0x230c5df88e4815b 0x161446f89ad07f2 0x6cc22488dd02c6) (w 0x1e8c3858a191dd2 0x2f4c5e8413d8f5e 0x2a3a144c5a7032f 0x10a635c846508de)) (q (w 0x230a229c58511b9 0x19dc144454d935a 0x1ac460388eb11ba 0x16742b385250a32) (w 0x17fc0fa813d0b36 0x33bc41388db0d72 0x13840328865029e 0x237a144c2a3002e))) (q (q (w 0x58c2c28c190a9a 0x153677481b311ba 0x1ac4341867f1419 0x23aa361c5990ace) (w 0x1b0c2878525173a 0x236c2a689530f46 0x21940a78cef104e 0xa8c00b84e100ca)) (q (w 0xac44c888c28a9b 0xcfc46f821f135a 0x237408d81630b0a 0x1c2c77481b50366) (w 0x177421446c393e2 0x11c4473880505f6 0x53c46d859d08de 0x23aa36fc01710ca)))) (q (q (q (w 0x1b7c28785251666 0x153468286c30f5e 0x33bc41388db0512 0x13840328865029e) (w 0x114a144c2a3002e 0x114e2ce88df0a32 0x209c0fa8685027a 0x4f61518017029e)) (q (w 0x7d67748c85053d 0xbec21482550129 0x11bc23888e7100a 0x114a04ac6b908ca) (w 0x153468280950d0a 0x4f40fa89530f46 0x53c144884703ce 0x219446d882719de))) (q (q (w 0xa8c00b84e100ca 0x256780890c80cb 0x4f662582990d39 0x7d67048589111d) (w 0x357443c8d7909d5 0x1ebc3858e2104fa 0x95a144c7a30f2a 0xa2438588630dde)) (q (w 0x209212bc53d0f5e 0x381c47e428992e2 0x146c2c28d22853f 0x114e23789588853) (w 0x13862cc859b0db6 0x75e0e581d71039 0x75c3fd81c70fed 0x15364d1891489d7)))))))) (q (q (q (q (q (w 0x73e41b81cf10ad 0xfcc1fc813d11c9 0x1b7e11c82228d87 0x1a3443c88870881) (w 0xddc032841909be 0x347c540444189be 0x139449f479399c2 0x131c28c81c71212)) (q (w 0x71c09c84411c26 0x1aec31d868f09be 0x357a220c37700ca 0x10bc0f244e58432) (w 0xe1c1c282f1053a 0x25c610d8dac885f 0x354c1c381a30a9d 0xd841b18e050fd2))) (q (q (w 0x153e70989711b66 0x7942be8dd70d65 0xe1469b82f7177a 0x13824b8c217070e) (w 0x58c2b381b112de 0x16fc339496f8ab6 0x16c426d49918672 0x1aa42db894489b7)) (q (w 0xcfc2e1850c9327 0xcdc27d85c8932f 0x136c6e089930d3e 0x159226dc4ad1322) (w 0x2bc674496f92de 0x6b24c9c1b50362 0xe124d1c3850536 0x268c0f249ab85e2)))) (q (q (q (w 0x27465de86a29347 0x200a501cc3b0a15 0x6c404e880d02ee 0x4d40fe4a07836a) (w 0x103455d4a138266 0x1a2c40c4a2b957e 0x24242388816947b 0xcec4d587e4947f)) (q (w 0x29860578ce494b7 0x2792501c3c11405 0x27145b38bcb1d06 0xf045688c3b12fa) (w 0x11bc540497d8bd6 0x245447e89c5815e 0x1fa618787e894df 0x359a53acdcd0709))) (q (q (w 0x2a0653a833913fe 0x1ebc4f88ec70709 0x2a2e6708d1f0b3a 0xc3c5258d410429) (w 0x292e53a8338842b 0x24fc546c68b1281 0xdee1bd890a951f 0x22a2553c3c10a15)) (q (w 0x221a454c1a30aa6 0x36d2556c37700ca 0x153a55dc013001e 0x136c639454f963a) (w 0x16c4263833f0cda 0x19dc6c489770b72 0x157c03b8c9c898f 0x46c256899112de))))) (q (q (q (w 0x2ae442544db826a 0x25be4ce846f11fe 0x16642ce856709b6 0x30c44c989530f46) (w 0x2f6408d8a6f0f26 0xddc03286bb098e 0x2ae6217888e89b7 0x2ae455ec4ad132d)) (q (w 0x8b419d83130d76 0xfe45304ab9867e 0x245448988fd121a 0x14ec1d38cce957f) (w 0x142c4cb8597177a 0x170c2df8ab9157e 0x131c26d833b067e 0x1945ec8b2b0d76))) (q (q (w 0x5dc47f44db86ee 0x6d40d880af0dde 0xac436f82ac9573 0x1ebc36389f10e3a) (w 0x11bc530859d07fa 0x47408f825f015e 0x29bc464891311fa 0x71c44688ef122a)) (q (w 0x16f42cb853a87fb 0x1b7e283850d07c2 0x11040e3813909b5 0x302c69b4a61955a) (w 0x2494050885a95b3 0x50c90b1282 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,4427691501835755520039),(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,14966702233),(19,1425454),(23,128450951049373550557331463),(24,70427603630808318149271692),(25,122601586933790),(26,62871485144761566481203340),(30,16174817453),(32,98967926169768),(36,62266579549128028729688142),(38,117660630597718),(41,73450914515723744326262918),(47,747805852612901954708832616486),(50,122602056581167),(62,8892389112049942503569),(67,122108185952827929656680482),(68,9799024774),(71,16308986006),(72,1085490119501545617),(73,586850075887736166076705276042),(74,136354073329754),(75,136905573974168),(80,41210936187441391024980355749647745055),(83,1914139248408780814),(86,8782503735888453515113983645982734),(88,16711753881),(92,8781442908838773792903),(99,10551974491763392094230),(100,1058466322915647686),(103,8228234248009272410280),(108,71032730835103358228185226),(114,133055269535772),(116,136905574195435),(123,62870046285209169762017416),(124,127242468005662085500534803),(126,133605092663449),(127,8892389116998751461521),(134,64383048328715367900954771),(136,995415378108162204),(140,10293733599277256081474),(146,2914887322415409610766),(158,1094505567106973869),(166,16175030477),(167,864774697848676383),(173,117660630065216),(195,1364644019581943840),(200,119859250954395),(201,3449175),(203,9187550529678250533068),(204,72846451605913129459187857),(207,702640713217089569),(208,15385647457018571087903),(219,10551947470165627813902),(231,8855139800492855271457),(233,85771571437601),(235,83569393541137),(237,133606770819253),(239,12953264273),(246,9150639005139001606187),(250,8228058599376661692494),(251,91819019944070),(252,94018043199622),(253,98416089710726),(254,124804368777350),(263,14905419600110310195234),(264,92918531571846),(265,95117554827398),(266,102816485097606),(270,23757471843),(272,161631296618535),(273,161630893957126),(275,1071953480082710663),(290,16616688727486171559200521059907477510),(294,83569393803297),(296,113809722318983),(299,480519912338871382000889280209957910077472),(302,116561655734429),(305,963823652343128097),(306,977398780709626007),(307,10994736881380184383498),(315,129205167055002),(318,86441553765684210439553055),(319,1080963428250927248),(320,1053937981860438154),(321,71939831077705953421156518),(324,9150422813660022513722),(327,212523165492200682788326650029407069528578917757329434),(331,16309379102),(335,1004415972641783886),(338,1059696320886729280101571313679),(340,7896044218846057586715),(351,8781492448434943303822),(367,8781519472781755277454),(385,1080969475564880016),(386,16711876713),(390,1378164161628233746),(395,981896331680506002),(399,1094477525801844870),(400,1089973376486105234),(402,4787193425973211725244649044156556),(405,94018647244934),(409,98832748210268439733944326),(418,16643940448),(425,689133765377703966),(431,842270998262947987),(445,136355683876942),(454,16174653470),(461,57491443542417847953778846112267059206),(466,14794739153262386675778),(473,1468216364308684806),(474,1468220762355195910),(478,8191327264457543041159),(479,1058466322915647630),(481,968391031765778567),(484,1085498365570318481),(487,599228871227114101085806264351),(497,130857051955366),(504,1855611147165237296),(510,326709956503923376410394783683586537283609),(511,133605831172243),(512,12175328513094859710474),(513,12175328519691929477130),(524,136353804828750),(531,810742502202245148),(532,9150589446846235230297),(533,389324238247498315707069157191330348400671),(535,120409476669592),(539,62871706699349633019265160),(544,7120880109447652040729),(545,1080962878159519856),(551,102815881298074),(553,74962255937862865064173647),(557,936862535504150670),(558,1085495067438088337),(576,132505379938511),(578,7600761173241754034209),(581,594245071879327059109264850984),(584,10551803340134145040398),(590,2028466291749516060052333485178886),(592,12470512451469814947858),(597,134156257919133),(609,7896048723000072126550),(611,136905507070104),(620,515043810768819082324989821067),(621,330794341401991347104733995989826739109919),(622,586850375942205011821372760096),(624,871584749913088801011032358944),(626,16241868969),(628,68625898512183373512982781257176440906),(629,83572548182049),(653,136353804386393),(661,7084252339176946802719),(666,166029410197518),(667,94904624852840169098043423),(673,63171945428472179177283610),(678,136355549724784),(679,8929309605301042135192),(680,9187577546877766918300),(684,15973671119),(686,67103463608387038451679386),(689,3579078226246335963158),(696,123314123386407213708361757),(697,264948790484262715057731133471),(699,121510733349021),(711,1085496717980950733),(712,1998957),(713,1121529913650045097),(715,133605831139541),(720,23757406307),(721,16308986025),(723,16242262243),(727,1675405039931916340),(744,109411771653779054783848495),(745,104576031436796394391986205),(747,1621361843598065704),(753,132506923630800),(755,32342344752912628957028366),(756,8966099522201434030248),(757,9150666055327558205606),(761,13355929156955920621615),(762,279806791001833856837592784913),(765,131407545720970),(767,13758734493),(771,16644980950),(777,269902968788200383292715319340),(778,1089973376486072489),(787,9187564038825650266266),(803,13577853039093062697008),(806,8781695136809272787095),(809,981883686357368922),(812,8892393620597372199057),(815,1121531013631525030),(826,999917329071677587),(828,986406529988247702),(834,29319808793381737081315342),(835,134703866249397),(840,213863065600086),(845,1020099166546597742856454406176),(846,133606502392010),(859,9003092100538456178860),(862,14351864145614343323654),(863,71939277558301695017074823),(864,14499438098204019736582),(865,601710797263290781109953585216),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3023169),(871,136353804386328),(872,3547451),(873,810742502202146832),(874,14499591230488700059682),(877,9150512885652569923662),(878,203543699398976242476939802418115188018589915515330574),(879,614091710547633789634365030550),(880,3350797),(881,3186959),(882,41377191158393622280046047883471577302),(883,3481873),(884,3514641),(885,3547409),(886,14647165183078376472610),(887,927843781712404495),(888,136905506906312),(891,3449113),(892,3547417),(894,3416349),(895,136353804320784),(896,3023135),(900,3514655),(901,3547423),(902,14794739135668052885538),(903,14499591248083033849922),(904,297140067504086453401722355778),(905,222109402808406),(906,224308426063958),(907,1004405532986228875),(908,3186983),(911,3350823),(912,3186987),(914,3350827),(915,11745280135),(917,3481903),(919,1364652816480206896),(920,3350833),(921,34458075442046894512341010),(923,136901681381545),(925,134156526633141),(926,3383611),(927,10589300351865197027342),(928,1080943078694838302),(930,1071985919098314891),(933,3350845),(934,80273610948675),(938,3547457),(939,3187043),(940,2028448957264014187361744988487686),(941,3187015),(942,122060220809351),(943,3318087),(944,14942313105852063088706),(945,15052993570294320398402),(946,3318091),(948,80273610948709),(950,262473514905463726972644950026),(951,117660227731542),(952,80273610948638),(954,3023183),(956,3481935),(957,702645111263338527),(960,8855491099955487432747),(961,106114483200145),(963,3383639),(964,810742502202212376),(968,119859318243484),(969,4868288379697495049240156569853974),(970,3383643),(971,2842911),(973,3514715),(975,8560081976655523029137),(976,1089951383434608754),(978,1067475172176052429),(979,297137347420929252496962289698),(981,11879653526),(982,1080944184179867760),(984,581899224122280501407271682186),(985,130857454583977),(991,3383659),(992,267427390867211961919565250574),(994,85772108308513),(1000,1116972981198831736),(1002,134156593750236),(1003,1053941280395296874),(1006,3416435),(1008,8929296118144344219787),(1009,3579064710499651502097),(1010,98968060395688),(1011,8892402621749313249456),(1012,128655411290286),(1013,999917878962077849),(1014,14161502355),(1015,282270278151781429998077952006),(1016,1228839),(1017,8966117539350064611467),(1018,999913480378237063),(1023,133605831123122),(1032,702614320642777105),(1040,133603213492374),(1041,16711876809),(1056,24181431311140196295327758),(1057,10883876259756947619846),(1071,23879015370781403396653070),(1085,2974049),(1086,783706608773414958),(1088,837749804301860922),(1089,864771402066083904),(1091,1974494),(1093,927821796849270862),(1095,963869287847886934),(1097,981864992377716826),(1099,80273610948704),(1100,136904365957321),(1102,8634058129426297249996),(1104,589330189051624734467613622470),(1106,1292583126337929242),(1108,995411526931406983),(1109,34156139369260888915304480),(1112,1589832797848731696),(1113,326705303637906856022794843715073139269656),(1116,999917878962176201),(1118,16712098012),(1120,1794255),(1137,32069795831564131460060751918279106574),(1186,1094495120471548102),(1187,783705507583754289),(1188,1639370194860736556),(1189,70424098393610353373347857),(1190,12322934001327489499206),(1191,14832836817),(1192,8781650092016033931406),(1193,3383583),(1194,2629919),(1195,1445681871819456550),(1196,1117024659184681049),(1197,10551947470165694996502),(1198,708176663915671775896394014742),(1199,783720353071489158),(1200,102816283811987),(1201,1292568830941724704),(1202,837722313356206107),(1203,133606435258566),(1204,119311441690777),(1205,3383599),(1206,12986944725439260139551),(1207,326707297885548708846760014269559454556182),(1208,4868357727918249991529191756341400),(1209,10588867995857018429471),(1210,1080943081916342302),(1211,16712098008),(1212,9150638986442740342873),(1213,1058466873409683663),(1214,41210976806739634046438455136363020439),(1215,8966117539901095993546),(1216,8781623074816718921863),(1217,16711909557),(1218,71939277598836844201033870),(1219,129753177890971),(1220,116562259992721),(1221,954876934080757899),(1222,111526358554691710335696904),(1223,1058448728514674830),(1224,133606703513778),(1225,708163969013839053447290413078),(1226,11745304711),(1227,1076482371162357910),(1228,16308986026),(1229,11806425149669892284448),(1230,8855419025868775497821),(1231,14206428078128464511811598),(1232,8855139778499468304443),(1233,544751954339662340529402839184),(1234,16644751456),(1235,1458199),(1236,136352327458880),(1237,12953428113),(1238,10551947470165694996494),(1239,86441775180659589822799886),(1240,9150675063626861543596),(1241,11142315338119512449038),(1242,91280762353385084899541006),(1243,9664208929),(1244,1058470721632542810),(1245,16644980823),(1246,109962371203209),(1247,8191349782456284356758),(1248,999917878961823894),(1249,1364608281359892494),(1250,279803768576604364068803043350),(1251,19647258443765338347929626),(1252,4464548965583463874585),(1253,71939277589826895562850446),(1254,130857454813359),(1255,8338793078423386849326),(1256,1121523864725569715),(1257,19647258394216945615552526),(1258,963850593868234838),(1259,3514721),(1260,2892097),(1261,24181431311148993462222862),(1262,1292586425543950368),(1263,2892123),(1264,27808651491857247890653210),(1265,3416379),(1266,118211460325578),(1267,130855172710569),(1268,120410416455834),(1269,130853696299178),(1270,29319845722916825407553568),(1271,1445681871819423758),(1272,3547439),(1273,11946811542),(1274,14832853192),(1275,297135834677144667480610062360),(1276,14315123807345938333762),(1277,136353804664890),(1278,16644751390),(1279,106115422896301),(1280,12550815883),(1281,614090803816393608762201071766),(1282,1589797059895279630),(1283,708167595791243854139286085654),(1284,136905506881717),(1285,29319845736439718850330655),(1286,136355683762240),(1287,133055269830720),(1288,16174817455),(1289,124808999395466),(1290,133606502391978),(1291,19647258394225192422604814),(1292,3383631),(1293,29319698112943136232964110),(1294,29319698112943135964528654),(1295,3416411),(1296,8781650096414483144846),(1297,136905507012824),(1298,2744607),(1299,24181431293125797785845774),(1300,1121524414682103894),(1301,36890519250731394265650205609416712214),(1302,29319661219454985995280398),(1303,589326561757607511420547760262),(1304,990912328639307915),(1305,15570878639),(1306,11745443982),(1307,999913480378507403),(1308,8929061886975671803965),(1309,19647110820264355939139598),(1310,136349106462736),(1311,8929151952371149709393),(1312,1094495120404332698),(1313,981870487116439579),(1314,14508844000472858901004302),(1315,968389382498336903),(1316,16241336350),(1317,106115422797969),(1318,12550586515),(1319,12550611091),(1320,1085498366644265136),(1321,1080978823158759568),(1322,594283158134581366046397169806),(1323,3481969),(1324,1914091971019407408),(1325,869293695404523665),(1326,12987052816778589241376),(1327,131955691233424),(1328,601697196626116912424128077849),(1329,19647110820272602746191886),(1330,133603213525146),(1331,2028404384168011861222355525255174),(1332,19647258394225192691040270),(1333,71939720181062681064751242),(1334,9003105606939157643476),(1335,39881180819263273528301556917617287190),(1336,1085485721589465289),(1337,71939757236704607076925582),(1338,106115422904465),(1339,1071985919098216587),(1340,999919527894008008),(1341,1117027414004408500),(1342,14765433011),(1343,3481963),(1344,58337570689429726754381958),(1345,3416427),(1346,1103514963975757970),(1347,1802349),(1348,132506990543049),(1349,4868288394508570374017230299250720),(1350,136355548913776),(1351,136355684155504),(1352,1080959577744744497),(1353,8855301942176215605295),(1354,11342651527),(1355,118211393175694),(1356,999917328870465671),(1357,8191349782456284315798),(1358,132506923507916),(1359,8855301946026721869968),(1360,2028466290842674116885172300431366),(1361,11141300275),(1362,7084387452663326171179),(1363,999917878962151574),(1364,1058442130840731787),(1365,132506990420137),(1366,132504103952431),(1367,977398780709625990),(1368,12987016787981636993041),(1369,15973703895),(1370,8670960626972128403595),(1371,118211392749710),(1372,708167596529302768272017711126),(1373,98967590600871),(1374,8966194102194272919702),(1375,326709956585072827910259129536919801954335),(1376,10551929440923711389721),(1377,133605831098555),(1378,12147933331),(1379,264946977058585753522872246294),(1380,1071979318673268902),(1381,130855911104678),(1382,134156727967954),(1383,70730351792736862400528588),(1384,127558517186767),(1385,1630397080533745738),(1386,34155733486843123370377230),(1387,1121528814340014256),(1388,134156526633137),(1389,12953297049),(1390,104576031414278396255133725),(1391,1103484724587069579),(1392,1292586425275514912),(1393,29319698112917294823981070),(1394,133605830860978),(1395,10551803340134145040406),(1396,64987548258139110620332170),(1397,118211594543254),(1398,8781650092566124912779),(1399,1562802403186245664),(1400,29319845736440270149648410),(1401,29319698112917294823981078),(1402,13577312604388730871887),(1403,132507124908201),(1404,16443154598),(1407,106114214789265),(1408,34155991763778151360233489),(1409,1933405),(1410,1121528813534765263),(1412,133606435135689),(1413,16309305525),(1414,1585381974309830688),(1415,247606446115881701997610811420),(1416,999917878962176135),(1417,16711876821),(1418,8781618568468245332103),(1419,15839404232),(1420,1504313881341321230),(1421,136905573990601),(1422,16174817449),(1423,1855602349998571552),(1424,46849454592792328503812110),(1425,240187873930747283524966146070),(1426,111225344855148633803726895),(1427,2842927),(1428,16308986010),(1429,1925342),(1430,132504104468625),(1431,29319845722916825340444701),(1432,14161428627),(1433,16711876777),(1434,136905171419305),(1435,136905506963637),(1436,8966180598542350631118),(1438,1071980970021085319),(1439,136905574195416),(1440,1089990971155439762),(1441,136905507045596),(1442,19647258389713345988182033),(1446,12765561280205473407007),(1447,74961592138866218084401350),(1448,16175161566),(1449,1508759207657734176),(1450,29319845686895725909377038),(1451,240188175867049786649616834577),(1452,15973703887),(1453,4908892835657731691631724427624587),(1454,133606502260949),(1455,71939794188743398680805580),(1456,16376496221),(1458,589330491467565092710152233102),(1459,118761685926095),(1461,136905372827856),(1462,10551893412126692425745),(1463,1504311682318065678),(1464,1458311),(1466,118761685901459),(1467,34155069322960886986653713),(1468,1228851),(1469,29319845686869884500394006),(1470,1581089),(1471,129205166907531),(1473,130306356682952),(1474,8781582520427289559175),(1475,1292568831210225696),(1477,100957333602311148436799560),(1478,15638225046),(1479,999917878962077719),(1481,1071959527463968941),(1482,14429765785),(1483,297137347420983308888509530152),(1485,16712007861),(1486,16711876789),(1487,14765629613),(1489,34155991687204313848217632),(1490,134704336044232),(1491,11806461196059701379097),(1492,73148203431966121018425546),(1494,136905641001160),(1495,16309256405),(1496,73148203422957272563351750),(1497,130857051168839),(1498,29319845722916825407553565),(1499,1085498367248244934),(1500,12765628834750780817487),(1501,132506319511753),(1502,134704335896755),(1503,129205167038618),(1504,98832305488410670100766730),(1506,14832697501),(1507,15839330461),(1509,8929224050653963935945),(1510,29319845686869884500361230),(1511,4908922547125590342974219367334092),(1512,136903963279560),(1513,1121527164267323593),(1514,1384598),(1516,1818831),(1518,132506923434185),(1519,16308986022),(1520,1094507216374522057),(1521,1085498367919333575),(1522,1085498367919333552),(1523,10588913033502559690766),(1524,15235342486),(1526,134156593627341),(1527,130857052070023),(1528,1228935),(1529,72846562326917117336223944),(1530,1121518367435989142),(1531,16712106073),(1532,132505379938449),(1533,136903762043084),(1534,75264524673631866286899405),(1535,122060287959175),(1536,8781695138458674839758),(1537,136903761952921),(1538,16712081624),(1539,15772385453),(1540,7674638247921580048399),(1542,102815478497427),(1543,1121518367503212697),(1545,8966117539901095518355),(1547,130857052004487),(1548,12550840474),(1549,130857454657671),(1550,136905372663977),(1551,7969754636150751019153),(1552,1589832798117167152),(1553,8191340768109532520602),(1554,71939277558301698439864459),(1555,1581105),(1556,123616834470152191827386402),(1558,1630343),(1559,13577925168710816768108),(1560,12953297041),(1561,1094496769738989715),(1562,1121529913046376658),(1563,8670969628123868012742),(1565,9150666055327558607046),(1567,34155991763778153507848224),(1568,12765583798204147130397),(1569,1657452763560935472),(1570,116009685147786),(1571,8191327264457945694343),(1572,102816082509963),(1573,1094505567106973866),(1574,8781519470032237764750),(1575,1445681871819456526),(1576,1012654901588333646378166329367),(1577,117269494144196338226946082),(1578,122407096840658888262115334),(1579,29319808829428677921341469),(1580,11806208973589042167833),(1581,122105197422654854925770786),(1583,16644980832),(1584,133605831155925),(1585,29319808829436374502596625),(1586,133606435135701),(1587,8892402596458196713614),(1588,71939277553795349765021835),(1589,981904030141407378),(1590,8892402629996925550791),(1591,8892402596457726746766),(1592,1585388571379564576),(1594,4827792908710909820252891741536394),(1595,29319845736440270149992480),(1597,106114483224721),(1599,96768768688297),(1600,12550750355),(1601,689133765914607712),(1603,116562125750471),(1604,986404880519848090),(1605,999919527893991578),(1607,1950141105245118478),(1609,8191327264457341853834),(1611,34155991687194967395319822),(1613,1094495120403939478),(1614,98416425255046),(1615,8191340771957957787802),(1616,8781636581217151434894),(1617,1094498968963571890),(1618,16616688737389691836617105506075492358),(1619,1433750),(1620,8781438389294415822982),(1621,8892402627794479456427),(1623,8043465016613079097377),(1624,11806208973588706598929),(1625,7969714102104837243027),(1626,7711671320714378879023),(1627,119310904795302),(1628,124259244040358),(1630,134155050057884),(1631,594283158134599380445175087246),(1633,1115127105272613118710286232465629873531076614),(1635,1071984269093101734),(1636,130857051480199),(1637,999917878962102422),(1638,999919527356768410),(1640,1089992620221554834),(1641,1090001967412461734),(1642,1094504467058622643),(1643,1121528814340161702),(1646,136902889349273),(1647,1071985919098724522),(1648,113259361722383),(1649,13577312602188029493265),(1650,34155733468823776722681870),(1651,12886081569),(1652,927843788289327131),(1653,1080966175620202523),(1654,12322934001327489499150),(1655,927847080649941007),(1656,8929021365024385925136),(1657,1089970077414260850),(1658,1116991675178483832),(1659,7121253958802984001682),(1661,8781460923787441963176),(1663,133055739748507),(1664,98967590600734),(1665,136355684122804),(1666,864790096045736000),(1667,97868280176775),(1668,914332989407846546),(1670,8781668110263102259334),(1671,1094505567106941094),(1672,1094505567107219622),(1674,995415378779332754),(1675,1099009716422795402),(1676,1076488968097587338),(1677,71937949244090909535092874),(1678,133056477839526),(1679,1080977169931051089),(1681,9150566928848098377817),(1682,1818799),(1684,893021),(1685,12322906976431257542726),(1686,12322906976431257542670),(1687,118209446797447),(1688,129208187142310),(1689,102815948292235),(1690,16712098028),(1691,134156526633132),(1693,114912388292779),(1694,8670969634721742692491),(1695,1188999232510689289),(1697,1067475718978773158),(1698,12987016787981905813536),(1699,589330187723269991831885406374),(1701,65289410570967669760229521),(1702,136905372827824),(1704,16241057822),(1705,16175161564),(1706,132506722107568),(1707,132506990543024),(1708,136905372303390),(1709,16376537323),(1710,12765628834750780792858),(1712,102816216883354),(1713,1053925882802675799),(1714,1089954680358510679),(1716,12953444525),(1717,1071953480082833547),(1718,133053390684326),(1719,15772401839),(1722,1085473625149415454),(1723,15771516958),(1725,1071984816164249742),(1727,842269347921715334),(1731,1171591),(1732,16712098024),(1735,927820695659610193),(1736,932341339932188702),(1737,136904768397462),(1738,1458351),(1739,16308936879),(1740,589313866818858806467603021958),(1741,14362239072),(1742,16242098272),(1743,13355924648408021327914),(1744,9039904513996642492566),(1746,1049431082355728518),(1747,14429864089),(1748,1085498366040080557),(1749,16175038637),(1751,130304678707373),(1752,124806650757288),(1753,102816351092904),(1755,106115422855322),(1757,12953444521),(1758,8670974131172397129884),(1759,986403781008244890),(1762,1012654900665982928595003260938),(1763,1085463728873414798),(1764,842272647530389643),(1765,129758144315562),(1766,869297544433639569),(1767,16308985991),(1768,102815881298070),(1769,102815881289863),(1770,7121285484550198460446),(1772,8154375214119725007003),(1773,16711917781),(1774,16711819465),(1775,1071952929991278727),(1776,1058470170803429546),(1777,9150675063626861543601),(1779,1121527162387898534),(1780,14429864083),(1781,12550766742),(1782,8781668110263102283910),(1785,14429765767),(1786,7651278878),(1787,1121528813333438615),(1788,1004423126850265222),(1789,1094495120404078731),(1790,10551929462364255281166),(1793,11745435798),(1794,98967590625448),(1796,927840490828922958),(1797,16309379253),(1798,12148064403),(1799,981870484633411611),(1800,86446239585456102966550542),(1801,16712081601),(1804,12081004712),(1805,981897975645864011),(1806,1071953480082833451),(1807,98967590600800),(1808,85768014356507),(1809,6862891406993494630427),(1810,963872585039691799),(1811,79167052046361),(1812,136354072518746),(1813,225322920576877649162462814222),(1815,264946673646399610962649014289),(1816,264948488215770193770485899281),(1817,8043708243427744768027),(1818,13023757126250176700438),(1819,11806425149670160719904),(1821,1621361843598065703),(1822,1103504516400398432),(1823,19647110815760756311769105),(1824,927794302950825999),(1825,23878056036510077672480790),(1826,648571128201469967),(1827,1121520566257967308),(1828,106114617442449),(1829,133603213549707),(1831,130307094601901),(1832,2454436501159933558788927737159714),(1834,720662262377971805),(1836,1002758937318736161087940681743),(1837,1253511),(1838,102266662338675),(1839,995398333932773533),(1840,11143157505202449629224),(1841,1121530462466654360),(1844,74962256325243357290086542),(1848,6125535304028468298201679662481442),(1849,12987485162342346924063),(1851,999913480378261639),(1852,16712097949),(1853,98833855168052293745909794),(1854,1837515931799576582),(1855,212947450041573385342862573574),(1856,589330188498078278923557355655),(1859,71939277607841844432085131),(1860,16712106225),(1861,1000285777286411091199117246489),(1863,136905305702581),(1864,8892402629445827535018),(1865,13577312602188029632529),(1868,1071953480082833423),(1874,2170445636063934371261629612638225),(1877,9187582048275350749270),(1878,136905372819632),(1880,14765367467),(1882,11584825526706189361181),(1883,16712097961),(1886,8892402621749917253808),(1889,1634859997224173600),(1890,10551893420373096783894),(1891,1360184397399375886),(1892,16376357064),(1893,122406174417886809864421391),(1894,111234457600773036735569960),(1895,132506923434160),(1896,1292559484488859662),(1897,73451025250231382111993990),(1898,104576031414278396255363103),(1899,1071985917487882413),(1902,10552217703737335218207),(1904,15973351599),(1905,27505460743210812423012383),(1908,86441406191725022686732313),(1909,1071952929924194446),(1913,12550815890),(1923,9187564038827797864621),(1924,1121517817948741785),(1933,7600923311622486089743),(1934,34155991763780352463994912),(1936,13023910258534722691104),(1937,279803768724178326555694850080),(1939,13577925153312285229104),(1940,1585388571379499040),(1943,15680853977715173883952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141c28683e10a75 0x1de41fb8b8a95f7 0x1c4c38389f90ebe 0xcfa57ec1b50d22) (w 0x11bc57e811b1382 0x24dc49e86db015e 0x131c4ac851b11f6 0x2cac28786bb0cb6)) (q (w 0x4e41bb806517b2 0x1494291851f038e 0x2706556844114c2 0x1aa435285b90cbd) (w 0x322c515818c8cbf 0x197c29684f517f6 0x28ae099811b0d76 0x28ac547846f06f5))) (q (q (w 0x1e8c2cc859d12de 0x194618899312a6 0x29bc08d879306ee 0x27045568441038e) (w 0x18ec4c2496f8236 0x2f644b749858782 0x27424b7c37700ca 0xff435d89970b72)) (q (w 0x11041bb80651656 0x25bc19f833b155a 0x1ade10d86b69327 0x296c08389a3070d) (w 0x134c35b83210fca 0x2bec1d584d509ae 0xcec2728b2b0a0e 0x268e56c83848d6f)))) (q (q (q (w 0x42c5de873b0641 0x4e419d89930d6e 0x2cac1fe896f1382 0x1104556837700ca) (w 0xddc03286ba87fb 0x1945ec83fc8d6f 0x197c35d43fd86ee 0x31440d9496f8a1e)) (q (w 0xfdc3848763036a 0xb144d989db0e5a 0x24f4057846f070a 0x23ec453893703da) (w 0x25bc4ac82890db6 0xa8c59581c70272 0xfde29285230a3e 0x2bc6918be70855))) (q (q (w 0xeec5c7442b8db6 0xff45ec83f69327 0x2704556837700ca 0x29ec6d0868887ef) (w 0x7dc3f68afa87fb 0x2bc41088fd046a 0x1c2c0d881b30236 0x34d42b385990f5e)) (q (w 0x2cac2fd8d190d66 0x58c1bb80650d76 0x266418d836300ea 0x30cc5ff87d08d13) (w 0x34d428785250a36 0x71c09c85fb0d12 0x1d41bb80650d76 0x17ee4cc831b06c6))))) (q (q (q (q (w 0x1acc1c488a903f1 0x1aec31d85fa8713 0xfdc220837700ca 0x46c2178dea8bf7) (w 0x1945958a6f157e 0xbdc540468986ee 0x46c09a81330f26 0xddc0328b2b0fd2)) (q (w 0xc6425c47938546 0x37ac19d8997085e 0x2b6434086890f26 0x19435d8b2b070a) (w 0x378c1c2468986ee 0x2cac3f486890f27 0x1a26151837700ca 0xa743f6c98706c9))) (q (q (w 0x292c6d981e5052a 0x2ccc35485b90672 0x1e4c454c385070e 0x1aec3f486890a1e) (w 0xddc03282a31656 0x373410f8a8a8d13 0x36ca4e0c33b067e 0xe1419d833f0496)) (q (w 0x71c09c868893a3 0x17ec1fb8aad0882 0xddc0328bd887ef 0x30c43fd43f787ee) (w 0x22820ebc7c503ae 0x18c44f28d57086a 0x131c35d44418782 0x1d0467089b4898f)))) (q (q (q (w 0x1a0c76445fb8546 0x10bc32f8d010a5a 0x197e26384e50d76 0xfe42b68e210a91) (w 0x30c441e865f10da 0x27c43ca886b0bf6 0x16743d787a30d1e 0x75c431886908de)) (q (w 0x2cac4398e1310ea 0x19409c84c710ee 0x1945ec83f706ee 0x194263896f06ee) (w 0x34020ebc13906ee 0x12b44c8831312e2 0x1aec3178b2b085e 0x21b42b68256885f))) (q (q (w 0x17ec618883d085e 0x16743d789fd13e2 0x75c43c85250272 0x21a42378b2b10e6) (w 0x1aec31788750c76 0x2df41fb837700ca 0xfdc0eb88791492 0xcec080832a83af)) (q (w 0xc6c6e7836306c2 0xcdc1168dd484af 0x21ac4e084fb0b92 0x22a4347850f0d3e) (w 0x1fa456c85a71bc6 0x1945958bd90d76 0x6e443b838506ee 0x75c12b854f070e)))))) (q (q (q (q (q (w 0x75e1fb82a30272 0xa5414c81090711 0x392c4cc8ac306c6 0x13ec557432b8636) (w 0xb4c5024389807e 0xc021fbc09d1562 0x4a4562442f853a 0x72c6138e2e8bf7)) (q (w 0x244c405890d1192 0x1d062988c0e8cbf 0x20d434a872f1365 0x1943468b2b09b6) (w 0xe1c0dc882506ee 0x207404e8385058a 0x20dc61887f708fa 0x75c73c883b155a))) (q (q (w 0xfc4354472f95b6 0xfdc157850f12d6 0x11f404e8d6d043e 0xfde345883a87e3) (w 0x9fc397883907e2 0x30c40dc82c50fee 0x20741518387070a 0x75c56d8aad106e)) (q (w 0xddc03284c687e3 0x1c1c05389448e5f 0x2bc23781b30856 0x18ec41a850f1056) (w 0x1a344168b2b09b6 0xfc440d81690ef6 0x2ab441b8825103a 0x20ec1bb80650d76)))) (q (q (q (w 0x22ca053c1d70e5e 0x1a942878529130a 0x35c17887890d06 0x1941c3838503ca) (w 0xfc440e877b06ee 0x1394347882d155a 0xfdc05381d71072 0x29e0eb80a71072)) (q (w 0x35e1bb80651655 0x14cc29886f114d9 0x25dc33b85df0b62 0x4c455e442b9b12) (w 0x2bc2378a2d1232 0x1945ec890b0142 0x221c215894106ee 0x7041bb80650d76))) (q (q (w 0x19435d842b10b6 0x28605383f106ee 0xaa4057873f0365 0x32f2154c4191226) (w 0x265c2528bbd095a 0x136e35d81311b4e 0x2f6426d82a913f5 0x19405383f101ae)) (q (w 0x284346869306ee 0x15b449140a196fa 0x1dba06bc3cf0d1e 0x39406b865f03c6) (w 0x1acc0f1842e81af 0x2c44fa8387070a 0x2cac272860701ae 0x35e151837700ca))))) (q (q (q (q (w 0x369c4cb8bbd1345 0x1adc06b80e58262 0x2ab41bb80651656 0x2b9c4ad884e81af) (w 0x29c05080d68553 0x1aea050cb7d07e2 0x21ac6a880d78856 0xddc03280a70e82)) (q (w 0x2cac07243cf8142 0x27f4072c6bb0c5e 0x29c1bb8065079e 0x94c2e340a18142) (w 0x270c15640a7845a 0xfc613d8088879f 0x16fc57289ff1c09 0x1aec18d8bdf1332))) (q (q (w 0x10bc14a87ec8857 0xe14215854f0602 0x1a22215c38703ca 0xddc0328bd90d1e) (w 0x20e405083870372 0x92c17c8bdf03ae 0xddc03282a30856 0x2c82215c0a1070a)) (q (w 0xa5435983650ace 0xc042178d1f19c2 0x194151888717b2 0xe1c0dc838506ee) (w 0x54459943018142 0xe1c5958deb1bc6 0x2f7c17c82170432 0x19421583850496)))) (q (q (q (w 0xc06050830106ee 0x1e24215cb2b0fd1 0xc040f182f105ee 0x1941518385070e) (w 0xc0605081d706ee 0xbdc6808e5b0429 0x78c63d8a4f0706 0x856347886a83c7)) (q (w 0x21dc5958de30e82 0x78c443838504fe 0x2840eb881d04ae 0xc04151837700ca) (w 0x1aa40a889d08143 0x104c04441d7870e 0x20dc28c891483c7 0xe0e6b189128603))) (q (q (w 0x36c07083eb00a9 0x95612a8da481b7 0x2bda26dc2a31525 0x18d4625454f8c5e) (w 0x16fe0c18d328b63 0x29ca09ec6350279 0x18f44e6465f8b0e 0xf2631783c88d13)) (q (w 0x2e1235bc6371d21 0x40c4b046f18c7e 0x1dbe31e8ee08e5f 0x1e9a3bdc6b91591) (w 0x16b430947a78b56 0x1fb60e48b448c27 0x17d23fbc1c91c7d 0x80472845f5837a))))))) (q (q (q (q (q (q (w 0x22ce1018ecc9153 0xd924a2c5891405 0x70c05649619bb2 0x25be2c4897c815b) (w 0x197a0f8c1f10db9 0x86439b465f8c6e 0x1a160e086848dbb 0x1fe239bc4710891)) (q (w 0x38124b8c80d0ada 0x294c231497d8532 0x1aa43408538930b 0x265e59589289323) (w 0x2b9a4d1c0a11349 0x35c26349b58242 0x284487868f125a 0x354443540d79346))) (q (q (w 0x268e18c81fa898f 0x2706118863d0bd5 0x145e46485171199 0x74c407881110dd) (w 0x204604f890883a7 0x1852464c3af171d 0x93c4b746158432 0x18ec5688cb9128a)) (q (w 0x22e645c83ac928b 0x88a4b7c70b1db9 0x1b54399871b0006 0x16b42f9400383e6) (w 0xc9c11c80030b52 0x14dc1ac82b1051a 0x1cac0f9c25f1366 0x1c0c38389e31506)))) (q (q (q (w 0x1fa43c9423982ee 0x16a61848536864f 0x235a38dcd470579 0x35a43f245178a2e) (w 0x1e4e4ef8d5c8e67 0x1fa60b6856d1a8a 0x9a193cb2b064d 0x199428649c381ae)) (q (w 0x270c19585bd1426 0xd8c03a82811a2e 0x1aec193831b1332 0x28462f43279656) (w 0x8e413e432b804e 0xdbc00145bd815e 0x21440b4835906b6 0xb344a382c903c2))) (q (q (w 0x1c1c4f1872b055a 0x46c0da899f0e06 0x16f448d84ad0dbe 0x18ec480886f015e) (w 0xcac32d86bb01ca 0x265c466892704be 0x9c05080d71256 0x387a001c1b9064e)) (q (w 0xc1c340d78f06 0x39611c8e108007 0xe4438d250005 0x2ac2164c3191bd1) (w 0xc3c67b42cd8396 0x8c419c876f0632 0x53c1268864864f 0xaac78d82b08657))))) (q (q (q (q (w 0x230c0ec882486df 0x1b7e0c28c228ccb 0x14044fa848708b5 0x2dc2098dbf0ac2) (w 0xd94137844e932f 0x1ad630686b4889f 0x267e1db89e90759 0xd941b1831903f1)) (q (w 0x255e4ab837e9387 0x1ebc34b87551335 0x2736168859d187e 0x1a6432586cd1335) (w 0x55a366c2d10d2a 0x6a20abc10f03ba 0x277e0878051178a 0x2bea295c52b10c9))) (q (q (w 0x128409384bd0272 0x1b2400487850de6 0x256c4d6802301e2 0x2bc43d784950e16) (w 0x1b12250c1770b32 0xda401180b30dc6 0x351416d82d905ae 0xe041be895b135a)) (q (w 0x1e543aa870b0f46 0x2ce0bb85470f3a 0x192a371c63f08c5 0x303234bc3810d2e) (w 0x7740d247858266 0x7540e6883c93d3 0x21a2295c52b13ff 0x157a501c8db039a)))) (q (q (q (w 0x7343b84a058afa 0x14406e4a2b9106 0x292e1b689c89493 0x3092529c1ed06b1) (w 0xc641b14a5b80f2 0x29be62489c294c3 0x1162085c10b1661 0x4243394a738902)) (q (w 0x35744344a7b820e 0x12247434a8190e6 0x4cc64d4a8b8c62 0x1d0c5bc8356951f) (w 0x30431f8a6a8e87 0x18846e54a93845e 0x12e4523462184e2 0xcf21e1c00d0786))) (q (q (w 0xd9a19eccb90cd6 0x1cc2304aad84ea 0xc742588672957b 0x440c58b5a957f) (w 0x2b26206855a958b 0x2b961d584351751 0x27be4cd82d113dd 0x2dd464981fd1971)) (q (w 0x2b245674af78782 0x2bee1628e1c9593 0x3002562c4131589 0x10445d44afd8bb2) (w 0xa0e1418654960f 0x2c860e481bf0ff1 0x2640578c4d004d 0x2cee0bb85469663)))))) (q (q (q (q (q (w 0x20225a2c95b0f2e 0x21a448288ff1c62 0x389c43748099202 0x2402275c4eb1062) (w 0x7344724a039406 0x73446f4b479252 0x46c3cd87429693 0x2d265a4886c9697)) (q (w 0x237a5a3cb4710e5 0x3b5443a4b5b995e 0x1e5c6ae4b639242 0x1c2c15289ac96d3) (w 0x5dc59d879d0f36 0x2dd65a4891a96e7 0x2de623889dd16d9 0x2e0617d82f50ca5))) (q (q (w 0x2223f3c4390fcd 0x2e161188bff1ad6 0x24a45638b4b1ab9 0x20240134b4b82ee) (w 0x202616282fd05da 0x203c013809f1365 0x240416282fd05da 0x16a43374b8990de)) (q (w 0x15cc3ce859f0da2 0x15ce0bb83f91aba 0x21ca2d4c0af004d 0x11bc4904b8f9772) (w 0x2d8c49c4b9191fe 0x246c13e886e96c7 0x7345778b4c9733 0x23fc5a2886895df)))) (q (q (q (w 0x2e8603a8a34968b 0x97c0b6836d13c1 0x5b649488511c36 0x239a4f0c6cd1399) (w 0x1fa647288470fd2 0x2ca5d4cd25004d 0x12542508b730d32 0x4c4445850700b2)) (q (w 0x27244158bff1866 0x21a4501890706da 0x222446d890b1096 0x137c480890311da) (w 0xdb45a540b38cb6 0x1286470885110de 0x215449e8a4b1069 0x13843d187951aba))) (q (q (w 0xdb434c837c9497 0x1e8c6a288571282 0x2bc43ce87950eaa 0x4c428384950a8e) (w 0x388425087e91496 0x21440df886e9697 0x2ca295c52b11c2 0x1d0a059c52b1696)) (q (w 0x35145bd89d70236 0x24841b68e0f08de 0x237c427891b10da 0x221c29580b311fe) (w 0x2d3443740b38ace 0x2b1a5a5c9291c36 0x24a44378bc51326 0x2f125b9c5671202))))) (q (q (q (q (w 0x264e2b38b451326 0xeb25a2cb3b171d 0x1e8c27081311996 0x2dcc4c98b450f2a) (w 0x16042bf88b9092a 0x1fac41848b98ace 0x21bc5e281c50776 0xeec3f5499391c2)) (q (w 0x22e44c9832b178a 0x2e12059c8870166 0xb1416880270c7a 0x1d5452b8c330d2e) (w 0x11bc6a287af0f52 0x237c48d89211692 0x221c05988ff124a 0x128448040b38ace))) (q (q (w 0xb8c74c8e108943 0x380c3a181f50e12 0x5c07e81310462 0x21a41b689c91056) (w 0x137c46d890b1096 0x4c43a141f58d72 0x35744e4879b103a 0x219443c887306da)) (q (w 0x34ea45cce21107a 0xa0c15e8cfb0792 0x8c41778e030507 0x20d400b80fd0262) (w 0x24f4409836d1392 0x204e35c834f10aa 0x46c41acca7004d 0x204c56385bd1327)))) (q (q (q (w 0x204e7108b790cb6 0x9c04c823118dd 0x211c40280650bce 0x22e45bc881311ca) (w 0x1ae42b384a103ea 0x4c465341f59c42 0x20ac45cc0171027 0x242c425836d1392)) (q (w 0x393c3574b7391b6 0x27046d883410cce 0x3f40988e030462 0x292c3f44b85802e) (w 0x7d42508b73170a 0xf220face210ace 0xbd43fd44a185de 0x1ebc4b785088fd3))) (q (q (w 0x5dc5788599092a 0x2e142ed8a3292df 0xeec4b786db002e 0x159c4808869178a) (w 0xd0433585cc8db7 0x9c1dd85090462 0x2f1456385bd0236 0x196c2b3892910de)) (q (w 0x17dc2928ec29497 0x9c00b825f103a 0x176c5dd8a330b3e 0x21cc5e283f90776) (w 0x25e2563c56710f2 0x28cc01380170b7a 0x196c1dd85db12de 0x1ae45258567158e)))))))) (q (q (q (q (q (q (q (w 0x1a5c73d8b8a92f3 0x1d5450c8a5718b2 0x1ebc3d187a9103a 0xfe42378d45170a) (w 0x21c442e887310ea 0x1a5e26f886510f2 0x3c444d89311541 0x35745a680ab097e)) (q (w 0x1e545bd89ad1676 0x1ebc3d1846f0e16 0x25bc5c284e112b2 0xeec4bc869702ee) (w 0x292c2b38bc50796 0x2cc0fa86b90db6 0x1ae41778be481e3 0x43c0958158897f))) (q (q (w 0x2e14250801682b3 0x2f140e288310943 0x14ac67388e110de 0xcac2508bc48d2f) (w 0x3c4673852b0d2e 0x2e0414140f18166 0x3f435c8b850462 0x20bc00b81311c06)) (q (w 0xdb45bc89c9101a 0x24941a7884f1c1e 0xac2141c86d1236 0x97c0578429030e) (w 0x172c0138017043e 0x9a0c3c6b91466 0x1a5e16284a18ede 0x10a42378f1d139a)))) (q (q (q (w 0x173c2ed8b851242 0xa0c5e283bb030e 0x246c48f886d1692 0x3c447f892511be) (w 0x2f92059c5670166 0x2ca078c6170c5a 0x165c2c1462d9656 0x10fe59c85a5087e)) (q (w 0x259c1278b0b1c3d 0x16941dd861f07c6 0x10fc5e2889b9672 0x24c6059862d0d72) (w 0x21d2088c3a70221 0xef24acc86908de 0x2bd449043bd826a 0x1e5452b8b3b11fe))) (q (q (w 0x57427087a30f52 0x125427f87e5065e 0x19bc12785cf07de 0x1aac1f18967159a) (w 0x2f841dd860d0c3e 0x159c59c85a5052e 0x160435c857f075a 0x2cc498862d087e)) (q (w 0x2dec229896e82bb 0x5dc08d85030262 0xfbe33f8db0852f 0x5c5c28617097d) (w 0x15fc1d689310656 0x18b4673852b0b02 0x2ce4bb80b302ba 0x246c480857310dd))))) (q (q (q (q (w 0x97c1ad415d9252 0x1f5c2f38e1e88a7 0x35d467084270ca6 0x1f9c17e880905e6) (w 0x2ca213c62f1556 0x109c2c144bf8006 0x109e33e86ab0cfe 0x15ce0dc8e4909d5)) (q (w 0xbcc1f7462d89c2 0x3c45af86af05f2 0x30c413f40f18c2e 0x2840ae427f870a) (w 0x159c5088027084e 0xbe6050891a82bb 0x38420aec43f02b9 0xfbe38582311662))) (q (q (w 0x2d2c2fa879d101e 0x2404428892b10de 0x8c416044279252 0x384404c82df0beb) (w 0x1e8c38587951502 0x15cc21384e10f5e 0x159c71086b903b6 0x380c399833a85bf)) (q (w 0x203207ec13101fa 0x383c3f187af07de 0x21b421487c509c2 0x3f416f88ff1236) (w 0x39216fc6b90ace 0x21bc41880af0376 0x24a448d890110a2 0xb7c013801700ca)))) (q (q (q (w 0x57421f83770cb6 0x292a072c4bf0166 0xddc032890116fa 0x39435c8a11004e) (w 0x2f120aec4bf0166 0xbe2078c58101e2 0x284401380f102ba 0x39425f86b90166)) (q (w 0x33b45e08b8a82bb 0xfe4695817b02f2 0xe4c42e88731502 0x14220bcc46f168a) (w 0xf2c0bc82970776 0x2d145b18495178a 0x18b43d18a190f2a 0x137c2b986db1496))) (q (q (w 0x39456d86b90ace 0x5ee25f815d0166 0x27c43688a7f03e5 0x5dc057879d0f32) (w 0x24a4480886f1696 0x159c0bd802700ca 0x12fc05983770cb6 0x7860f08e4882f7)) (q (w 0x7ce2d28dbb1381 0x7cc01380651135 0x1ae41bb817b178a 0x12fc0ae80b301ca) (w 0x5bc08f8e7e82f7 0x2db40da844b02e6 0x1c2c50c880d013e 0x9c3d787a303c2)))))) (q (q (q (q (q (w 0x11bc2ca81c70796 0x10a44178bc50142 0x23fc48d892110da 0x5740bd88f11122) (w 0x137c25f80e515b6 0x2ce4bb80b30ace 0x236a072c16d11c1 0x204c013415d890a)) (q (w 0x444072853b02db 0x39605984d30ace 0xdb42cc89d70e85 0x236c719884b02ba) (w 0x24e41688c5682bb 0x239a0bdc8e510aa 0x1e4c2cc42979342 0x9c0bd852b1c42))) (q (q (w 0x394098815d1a4a 0x14ec443850f0ace 0x10fc05984d30222 0x2cbc168816c81cb) (w 0x237c48d884f1242 0x159c088853b01ca 0x221c05984d30a1e 0x21bc0e285bc81cb)) (q (w 0x196c4948a33004e 0xf8458488311202 0x23845e2896907da 0x57607285810166) (w 0x28cc2cc8f21004d 0x241c41581d90696 0x2d8a0b6c8db1216 0x28643ca827d02f2)))) (q (q (q (w 0x16643d787a30e16 0x5ee2b384df049a 0x239c1fc8cef15a9 0x28cc013817b11ca) (w 0xf2c1f683e102da 0x134c28785670a76 0x160444380b312d2 0x14ea0aec15d01ca)) (q (w 0x5744b484d31612 0x57607285810166 0x3c8c0bdca33004d 0x2d6c417834b049b) (w 0x2f144b483ed07c2 0x249446f891b1242 0x3942c0815d11fe 0x3960598567110e))) (q (q (w 0x394295843f03e9 0x237c21f828282bb 0x159c295815d11fe 0x16f40bd415d81ca) (w 0x7d643789011252 0x21bc41881c51612 0xa0e1f6865b11c2 0x172c12583131b61)) (q (w 0x1aac14e866d0ce2 0xb7e4a78ebd0ca2 0x2d8c0bc827d02f5 0x1ae426f82df02da) (w 0x1ebc38583ed0796 0x16643d187951432 0x25a4141850f0656 0x13c40ae8bc50b02))))) (q (q (q (q (w 0x159c05980e509ee 0x2cc0ae8bc51612 0x3af4126892082db 0x1ebc3aa8381058a) (w 0x2d2441785990696 0x23fc49288df1236 0x2f144b483ed02da 0x13dc4a7815d0b02)) (q (w 0x143c2b380e50d72 0x57600180e58166 0x14ec3f382ed002d 0x57435c81110b06) (w 0x57607280b309a6 0x29445a58b271711 0x24a41d688870d72 0x134c2b3815d0b02))) (q (q (w 0x5a0aec0e50166 0x44429d800301fa 0x5b605980e509a6 0x6e42758aff01ad) (w 0xfb41f081db03ea 0x5740b68bc50a5e 0x35e07280b30cb6 0x2c245e2415d887e)) (q (w 0x2cc06b815d02f3 0xc032817a81af 0x5b45e283ed07c2 0x35c07283770166) (w 0x21b40e3818681af 0xfb41f0882f0006 0x5b42c08bc512d2 0x23fc0728567123e)))) (q (q (q (w 0x35e06b80b31236 0x2cc06b8179087d 0x39616884a081af 0x2cc0aec4d31979) (w 0x14b45e280d70cee 0x3a92059c0b301ae 0x2114431880302d6 0x2d5a06bc8c711a2)) (q (w 0xbbc3b7416d88e2 0x5ee5b481b282f3 0x20820c3c31f06c5 0x7e20edc235026a) (w 0x2664594807502fe 0x936237893883eb 0xa0e31e82291bcd 0x18f41e382330b99))) (q (q (w 0x112c1fc824c85bf 0x5fc445424d889a 0x76c0fa42ed8306 0xc7e2df801285f3) (w 0xab20b6c1cb02d9 0x284a1f7c2d10dde 0x1bbc2f3442784f2 0x2c6a214c8c710c6)) (q (w 0x12162c08bc517f6 0x12fe04f82db1475 0x74641e81d10ff5 0x138649781cd10f1) (w 0x234a278ce5f070d 0x1e543d18d4502f2 0x35c2148add004e 0x75446388d110c6))))))) (q (q (q (q (q (q (w 0x159c46688c3108a 0x199206bc0b31196 0x1e8c2cd83bb0fd6 0x2ea2214c46f09d2) (w 0x2094332834b1e46 0x221c46984290a5e 0x10a646688c311ae 0x87c16280af0f81)) (q (w 0xf242cf80270c1a 0x176c0bc8a890b96 0x1ae424683bb1776 0x2344431816d1006) (w 0x2ac1994179919a 0x2e2c6ae8545014a 0x1e8c50c879519da 0x5e4469846f1a8a))) (q (q (w 0x137c2148863039a 0xfe446188c510fe 0x2f141e588cd11a2 0x159c46588c701ae) (w 0x1d44cc40d78166 0x4cc0c741799652 0x76c0bc8187011e 0x7d20edc0d7030f)) (q (w 0x35e06b81db1b9e 0x2cac06b41db887e 0xa242e788aa8667 0x2e144b3860d11a6) (w 0x231c1dd8b3917c2 0x76c5e280b3119a 0xccc4668863039a 0x35e06b80b31186)))) (q (q (q (w 0x35e06b82f903b5 0x1e542e981e11089 0xa240e385990f46 0x9c40180fd104a) (w 0x2334431806502da 0xddc2b383f90006 0x10fc46840fd918e 0x2cc06b88cb01fa)) (q (w 0x76c07881f283b7 0x1ae44668065004e 0x232c07e88d10006 0x2ce06b83770166) (w 0xc6c06b84f1030d 0x5744bb40b38166 0x19dc24280b30cee 0x2c840e840b38166))) (q (q (w 0x34bc09981f881af 0x372418f40f18682 0x7ec01b82c281fb 0x377a0aec319066e) (w 0x256c7114187806e 0x27c0da41d18362 0x7ce14987a683b7 0x248a17cc64b0c92)) (q (w 0x2fec57b43339566 0x27942c48483016e 0x16dc3544429952e 0xcce2b68332887f) (w 0x69a242c8c90895 0x1a0459f44e98102 0x147c291876289e3 0xcce19988588a77))))) (q (q (q (q (w 0x15ce1fc825f13b5 0x1656162806901b5 0x12822dbc6231a99 0x1a5a2edc2c505a6) (w 0x100a316c37f1c6e 0x144c2f784ef092e 0x11a42eb87630c8a 0xec4225844d08da)) (q (w 0x1ef438c82230002 0xa1c36586c50ee6 0x295c3958779055a 0x1c1c11d83290326) (w 0x390c4e98a3b0e0a 0xb4405781211dd2 0x8ec19489f68763 0xabc1bf83810526))) (q (q (w 0x295c395874f0c8a 0x100e168870712a6 0x1a92236c11b03b5 0x11b419f451395f2) (w 0x325c3ed821f0e16 0x1722236c0af19c6 0x19462f08b33155e 0x5a465889550365)) (q (w 0x19be05b84608ccb 0x254c50c84850369 0x2bc5108908890b 0xc446f446db8132) (w 0x28416888e88e33 0x22c0f34733925a 0x3cbc38340df81be 0x3ac41b247738362)))) (q (q (q (w 0x159c5ce8b3319e6 0xca412381f28f27 0xe041bf86490c96 0x1ebc3d4875514ae) (w 0x2b6c47487930b36 0x5dc0b588d510b2 0x72c451877302c6 0x301449f847d0bb6)) (q (w 0x104c3d041f3925a 0x161c31d845f0fea 0x10b41248b968f27 0x192432580d50b36) (w 0x254c52b86e70f46 0x11f40e581b50e0e 0x124c0f1855c8493 0x1e4c52f84b71596))) (q (q (w 0x1d4408863b0b0e 0x329c19c812d193a 0x2740138231146a 0x7cc49182490132) (w 0x23e449a88170bb6 0x78e602893f125a 0x327468682790b4d 0x28d46538339025a)) (q (w 0x2bc013863d0462 0x144c6b641f39212 0x16ec51a82750abb 0x18ec22f845b002e) (w 0x10245d647c18d52 0x120c5d647c58f42 0x1a9405887c50f82 0x139c0f182510f42)))))) (q (q (q (q (q (w 0x14544dd8d650a22 0x21dc26f868d125a 0x2b6c42c47c18a1e 0x24b40e681c111d2) (w 0xb9c5ce8cf28f8b 0xbe23ebc76f05c2 0x8fc003832908ea 0x1ccc52284031336)) (q (w 0x1d3c31687d7117e 0x6d4383895314ae 0x301449f88a3126a 0x24b40ef88e90f8a) (w 0x2643e081f283bf 0x21dc28781e303be 0x144428c85150d1a 0x359426f84e7125a))) (q (q (w 0x10b432441e39376 0x11d43d187d30b36 0x21640ee8cb283e7 0x27e40f9895315ce) (w 0x77c05480a30d7a 0x39c45188f9126a 0x24fc3998a4f11aa 0x28447481cd180a)) (q (w 0x24b40948ca7117e 0x205c04e824883bf 0x329c45f873303be 0x301449f81e30252) (w 0x359428c851109ce 0x24d434685151376 0x21dc287892d11f2 0xa4076812683bf)))) (q (q (q (w 0x78e0da82af0366 0x4e429386910f1d 0x311a124c69303be 0x2ada201c589026a) (w 0x21dc05789090132 0x256c4cb8922885b 0x24242c4809d102e 0x6c40b18917015e)) (q (w 0x28447481cd0236 0x1e42144527925a 0x58c29388d506ca 0x46c09981b10f42) (w 0x23a40e68953085a 0x27440b892d0142 0x21dc05789090806 0xa4c7934429922e))) (q (q (w 0x1d841a18347041e 0x1f4c0f9899b1c6e 0x228c47c89350e9e 0x7ce49680a111d2) (w 0x1d4471d847514b1 0x1af41c087b713f2 0x47408f813f00c2 0x6d415781b3055a)) (q (w 0x7cc4a9896b0852 0x24d434982491072 0x77c28788a311f2 0x21dc05088e9039a) (w 0x5c55341f3925a 0x11bc41c89090262 0x7cc4a186cd0a4a 0xa8c0ef89170a1e))))) (q (q (q (q (w 0x21dc05088e9039a 0x108c08c41f3925a 0x2bc22681e3090a 0x28641d783c11212) (w 0x1d3c285895312d6 0x20e41c08131002e 0x24d44a185250d32 0x77c48b850f11f2)) (q (w 0x28447481cd0546 0x2e9208cc92d10ee 0x78e35486a50bca 0x2b5a124c0af0895) (w 0x3012211c6310912 0x24fc08c84298a1e 0x15ac2cd411983e6 0x2e5441c41f388ce))) (q (q (w 0x24b44a182310a4a 0x1572216c1df122e 0x1a8a293c231064e 0xe1c19881b91296) (w 0xce41628cf11ada 0x9c118876f064e 0x143c474892d0142 0x28429380268abb)) (q (w 0x149e2ae88e9125a 0x33c446a842d18c5 0x284013876f064e 0x248c2c48909125a) (w 0x23a400188770b0a 0x24fa216c5270c0e 0x284013842d1422 0x1e82216c8e9125a)))) (q (q (q (w 0x50c2ce45278266 0x12fc37387a301aa 0x2424383895305b6 0x2fc0da8817147e) (w 0x10b44968099016a 0x15765128cec897f 0xc841988e891a6d 0xce414a827504f2)) (q (w 0x443b78231146a 0x13ec35446cd817e 0x149e09a85268f1f 0x235449184651645) (w 0x180c6d9865f08b6 0xa0c2e682950b4e 0x32746c383c5030e 0x245c0ef82310672))) (q (q (w 0x1dbc31f86cd0a4e 0x24b42168877039a 0x2d8478e46038236 0x3c49f85fd0662) (w 0xa542e785d90b4e 0x61c51982830b9a 0x8c419c8c9d007e 0x7343b782c50c7a)) (q (w 0x2424496842d10ee 0x28fc4b941878c06 0x28d404c80b5036a 0x8c468685a704f2) (w 0x73448b81df0c7a 0x2c496842d10ee 0x301427d8a328bfb 0x13ec28946cd8bb2))))))))) (q (q (q (q (q (q (q (q (w 0x9e419085a70b9a 0x24fc25f8a3504ea 0x18f411883390d9a 0x24b42168877039a) (w 0x17f409888390022 0x329c08d8603030e 0x12fe08e86c8830f 0x319a1afc31906bd)) (q (w 0xd2c51d45fd8c66 0x4c443b832b1072 0xddc4968ca70236 0x2644a18607085a) (w 0x18f415e82c5146a 0x28ea301c1870462 0x46c09888770656 0x18ce2168377125a))) (q (q (w 0x242404f82ef102d 0x2a5c1a58a3b1382 0xcac30a85a7058a 0x35ac03c88771072) (w 0x4c4038827504f2 0x180c653811b0a4e 0x181c4a1863d0462 0x10b41bb892d030e)) (q (w 0xdde76881b4830f 0x4409b4603813a 0x73443b46cd8016 0x1f16216892d0f83) (w 0x11944848e350b39 0x22fc496865708ba 0x21dc3e2811b030e 0xbec5cd8cf288bb)))) (q (q (q (w 0x18bc2ec845d05ea 0x117648b81df0c0e 0xf4476580f509dd 0x91c14982f9041e) (w 0x1f5e1948c3f0c92 0x3b2c1d9849909dd 0x1266054875f0ec2 0xebc491849d09dd)) (q (w 0x5c09484610f26 0x22cc10783471072 0x11e423a84990f76 0x26405480a30fae) (w 0xdfc0d881b50652 0x1c2c3c38a570702 0x1ebc3d187a90eaa 0x10b445188f9126a))) (q (q (w 0x242431d87330d1a 0x1f1443b81df138a 0x24b40c388bf0236 0x130407a8758893b) (w 0x1b040b8892281eb 0xecc23087670b0e 0x242445188f9075e 0x5c43c989228767)) (q (w 0x8ec15540e781ce 0xdd410783510983 0x3b2c3a387b91166 0x67407380090d82) (w 0x295c1c0837f0652 0x1e343c5875513e2 0x28c07a83b309de 0x6c40da80990152))))) (q (q (q (q (w 0x10b445188f9126a 0x242431d87330d1a 0x61c45f811b138a 0x167423a84790b32) (w 0x1f1443b81df093a 0x158c1ba40f5925a 0x25243c9825f1246 0x20e432282ab0252)) (q (w 0x83c1a382470476 0x1d243dd87cd1166 0x23e449a80990932 0x2714484868d1146) (w 0x167423a84790236 0x24b443b81df093a 0x1cac52b87050326 0xdfc1c083290e0e))) (q (q (w 0x1ccc07a89530e9e 0x10b43e28187117e 0x252412f8374833b 0x1d1c3e586450ae2) (w 0x1c3437687a70d96 0x29141bb823b050e 0xe041bf8329033a 0x1c1c4a98a570e9e)) (q (w 0x166423c847501ea 0x23e449a849d0b3a 0x46c216892d1146 0x21dc0ef868d0f8a) (w 0x3d60c388bf0e66 0xe041bf87d70369 0x1d54385878714ae 0x2bcc3d787a30f52)))) (q (q (q (w 0x1ccc07a84650b3a 0x1a340ef845d127e 0x228c47c8935122e 0x61c45f842d125a) (w 0x3d643b87c50236 0x2fec3898c550ee5 0x248c2d389450d26 0x23e454b8413082a)) (q (w 0x137c3e2811b1146 0x242405480990a4e 0x24fc3998877015e 0x12242418187117e) (w 0x2bc48480f508ca 0x67643b8187117e 0x24b4291851f0231 0x1b6a1a8c187117e))) (q (q (w 0x24242c4819d0c76 0x21dc0c388bf015e 0x1ccc1a8419d81ea 0x1194244859d127e) (w 0x2dc31d83c108c2 0x61c45f892d0b12 0x3d409888390a4e 0x6740da89530f46)) (q (w 0xece43b87c50236 0x148c22ec51f0e21 0x16742cd84250a4a 0x149422e44258892) (w 0x51c1968c5a88bb 0x1c4c1a58ba70c66 0x61c45f842d1146 0x11743a787050dee)))))) (q (q (q (q (q (w 0x1e8c212846b08ce 0x6d4383877912a6 0x1f140ce88770236 0x4c441c83b31212) (w 0x23e449680f509be 0x13d46024499926a 0xd2c4a18585140a 0x248c42c8147030a)) (q (w 0x1d842b4856f0992 0x24fc22e85990932 0x1094237846b08ce 0x23e449a83b31212) (w 0x149c26f842d125a 0x1bdc07a81311072 0x1e8c38387790e0a 0x46c0ce81b512a6))) (q (q (w 0x248a07ac8770f8a 0x2bb425e8569133e 0x16243188763145e 0x16642328a3f08f6) (w 0x4c441c83510b3a 0x24b447c8527026a 0x291411d83290d96 0x180c14388a30fee)) (q (w 0x24d421687ed059e 0x2740da89530f46 0x61c45f80f5102e 0x67643b87c50236) (w 0x4e451f83b90a71 0xd342ce85cb09aa 0x18bc2ec8c051d12 0x245c303868d03be)))) (q (q (q (w 0x1e8c10f892d033a 0x1b5439c81b512a6 0x274522823b0652 0xb3c30182870fee) (w 0x3d440b87ed0f8a 0x22fc08d842d10ee 0x67649a88a3030e 0x2ac423e835103e1)) (q (w 0xca4301892d126a 0xb3c522823b0fda 0x1c1c373842d0fee 0x2740da89530f46) (w 0x61c45f80f5102e 0x7c643b87c50236 0xe7c23b81190b39 0x7c449f819d0732))) (q (q (w 0x2740da89530f46 0x21dc07a8817059e 0x10b4496811b0f8a 0x91207ac187117e) (w 0x3b402d8291003a 0x6d406980d50366 0x329200ec329013a 0x3b403080290476)) (q (w 0x6d40d982af055a 0x16e194870b13e2 0x1af40918ab7122d 0x228c47c89350d8a) (w 0x1fc4155419d81ea 0x61c45f828703e3 0x5c35d423b81ea 0xe040c383471072))))) (q (q (q (q (w 0x916318842d0eaa 0x1b1457980e70d79 0x122411d8245033a 0x2a405780a31212) (w 0x7440b805b0132 0x24d41c0837f0652 0x22fc21688a311f2 0x1c2c4f88755030e)) (q (w 0x24b42ce87af0dd6 0x2dc52687a0803b 0x181a073c0f50176 0xe7e55b82918846) (w 0x205c16280f501ce 0x10b40c388bf059e 0xb1407a839e81cf 0x61c45f82cf102e))) (q (q (w 0x12bc575439f885a 0x1e8449182910767 0x26405d80b7135e 0x24b407388d5073e) (w 0xb3c40b82c501ea 0x39e2168187117e 0xcb40a583d3008d 0x1bcc093834306fa)) (q (w 0x1af400486d718a6 0x3b46fe802b00c6 0x3b1412484490366 0xb2c0738909015e) (w 0x1be450c801d059e 0x1ebc3d187550e16 0x228c47c89350b3a 0x61c45f842d125a)))) (q (q (q (w 0xae3178ad6803b 0x12f46798761010d 0x189431183ad0bba 0x18bc32a83c90cae) (w 0x10b445188f9126a 0x28fc2328187117e 0x74484846708d6 0x17ca023c2c5125a)) (q (w 0x1ed42b88b0f043a 0x1f24194892d0d96 0x10b41c0837f00b6 0x23e44518187117e) (w 0x33744a14063926a 0xd1c1a48cf31072 0x2352043c42d046e 0x21c031836b1bd6))) (q (q (w 0x3d4216838106fe 0x18e0c388bf015e 0x1d8c2b8856902f9 0x18400486c90df6) (w 0xab44d980ed0052 0x25ac76281b3055e 0x24ec031874f12a6 0x24d430b86250c46)) (q (w 0x2bc49688a311f2 0x11ac3068187117e 0x24b400e890908ce 0xe02004cb03008e) (w 0x27b43d7875500b6 0x2bc02380090b32 0x228c47c89351212 0x61c45f842d125a))))))) (q (q (q (q (q (q (w 0x31545ac89228013 0x9140ce820f0362 0x8ec04c80a90146 0x27b41c0832900b6) (w 0x1d544f8870b01ce 0x23e449a85990f5e 0x22fc216892d1146 0x11e0048631030e)) (q (w 0x185c31185a71c8d 0x2dac7448c0509aa 0x25a421a86b280c3 0xf041a5850b1072) (w 0x181c4a1858913ca 0x7423280f500c2 0x21dc02385670012 0x33ca023c42d0702))) (q (q (w 0x18945cd85a7166a 0x1865b585d90c2e 0x32dc2d386b70759 0x87c12c84cb1972) (w 0xf0415782ad0a16 0x22fc2c486db15d6 0x18e31880f5030e 0x25ac03180610c0d)) (q (w 0x7423280470e9e 0x11e43b80090c62 0x16241d98ecf0881 0x1e8407a802b0c0e) (w 0xe7c40b80b70176 0x2402382c5059e 0x22fc216801d08ca 0x2a9a004c877030e)))) (q (q (q (w 0x143c07a801d8b12 0x11e00481df122e 0x182031c0df01c5 0x147408c40618c5e) (w 0x24b403089430a42 0x1e7a030c187117e 0x248a043c22d0bba 0xeb446a84a30b7a)) (q (w 0x19543118deb1276 0x11c48488771d9e 0x142c1dd85070c5e 0x245c28780f5002e) (w 0x250c292883903be 0x61c45f892d0056 0x36a40048061058a 0x243178061058a))) (q (q (w 0x12ac199859a80c3 0x5c24283fd0f46 0x2f944a185251072 0x143c07a892d1a9a) (w 0x2bc00481df122e 0x61c45f80471212 0x18bc030846510ee 0x1df206fc6250436)) (q (w 0x9241c0837f00b6 0x142c24283af0e9e 0x24d41a88839002e 0x3d421688a311f2) (w 0x2bc0ef89170a1e 0x38e43b8187117e 0x248c62d81f30ec1 0x33cc25187a30646))))) (q (q (q (q (w 0x5c0438507090a 0x250c29285211072 0x23e449a80df09e2 0x143c07a892d1146) (w 0x21dc05781df122e 0x205c5fc84bd058a 0x242423280e3059e 0x61c45f8009008e)) (q (w 0xaa004c061085a 0x3532023cb6b053a 0x97c4a440618c36 0x77c00e8916810f) (w 0x18344c886ae81bf 0x1ce426f834d0272 0x1b1436a83cb0d22 0xca4123829305f2))) (q (q (w 0x295c1c0837f0c92 0x173c3d787a90eaa 0x228c49a8c3f0b3a 0x24fc399842d125a) (w 0x250c0c388bf0012 0x125c2f78c7681cf 0x1c843b1805f0ad2 0x46615586c50d96)) (q (w 0x20e400b8aed089d 0x23e449a8119068e 0x1ccc216892d1146 0x61c45f8009127e) (w 0x3d419f821f069e 0x49e12387a68233 0x245c49181190c8a 0x1e8404c8ab70f26)))) (q (q (q (w 0x87c11a8319055e 0x37ac19f833b042e 0x3d445183290476 0x11940c388bf0e66) (w 0x242431d847508f2 0x24fc49680e708de 0x60c22741198012 0x1e84491856d10b2)) (q (w 0xcfc64082350f26 0x26412c80f5125a 0x8fc0a5c2af0556 0x24242328733046e) (w 0x275c2cc80e708de 0x2449f899b0ea6 0x24b42168187117e 0x2f642c3892282fb))) (q (q (w 0x175c3dc870f0ad2 0x11e447c893502fa 0x39c237890908ea 0x266c3a989d70b32) (w 0x61c45f8009127e 0x34a4322892d085a 0x266c3a989d70b32 0x22fc399842d0232)) (q (w 0x2449f892d030e 0x85c10f814a8233 0x275c2cc8deb067e 0x1ccc07a81190fb2) (w 0x24242328187117e 0x24fc49680e708de 0xa143d341198012 0xca43228deb048e)))))) (q (q (q (q (q (w 0x1f4c2cc83811a52 0x1cb44b589d70e9e 0x3d421688a30232 0x11e40c388bf0e66) (w 0x2449f892d01ce 0x49c54386448233 0x228c4b5874f0702 0x2449f8733085a)) (q (w 0x33ca0a5c187117e 0x3d4272833b14fa 0x24ec12f81f082fb 0x1ccc07a817d180e) (w 0x5f646a8187117e 0x24b407384790296 0xda41b58009127e 0x159c216811911aa))) (q (q (w 0x6762608e708297 0xeb41168cb71665 0x1a0c340861d19e6 0x24ec60386b10d66) (w 0x27c41c0819d04be 0x159c0a587db0eaa 0x22fc39988a3126a 0x39c2378909030e)) (q (w 0xdac004893f125a 0x10b408c88d506d2 0xd1c376414b9286 0x21c05887cb1072) (w 0x6740be8645178a 0x27c452b8381024e 0x16643d787a90eaa 0x28e41b583690296)))) (q (q (q (w 0x228c49a811911aa 0x61c45f8733085a 0x39c23a84791286 0x2c6004893f125a) (w 0x372c2b484111245 0x183449d88f90c26 0x22fc12f8259125a 0x301c6794119830e)) (q (w 0x173c3d382371736 0x97c49d81190c8a 0x61c45f87331146 0x11bc48484791286) (w 0x2449f892d01ce 0x943f7414b8ace 0x255c534805d01e6 0x23e40a5835906aa))) (q (q (w 0x1ccc49689ed1146 0x1d4452b874f0e7a 0x2449f842d1c6e 0x210a0a5c187117e) (w 0x398402e80f3004a 0xd641aa895714d2 0x248c2c38b06804b 0x1c3c26f84bd0ad2)) (q (w 0x175c3db87b90d22 0x97c08c893b0c8a 0x24d40a58205004a 0x11d423c88a311f2) (w 0x159c073846f1212 0x25ac399892d13da 0x1d4452b874f0e7a 0x2449f842d1c6e))))) (q (q (q (q (w 0x9202ec187117e 0x23e402e820304b6 0x1cf44b587331146 0x24fc2168e370e9e) (w 0x960c388bf0012 0x1ccc07a87f112ad 0x22fc004893f085a 0x58c1b2405d830e)) (q (w 0x245c41c88771582 0x61c5ec8589002e 0x9446a805d04b2 0x2c471b874f12a6) (w 0x24b4073846f1212 0x22fc004893f085a 0x87c5314025830e 0xeb441c8cb70696))) (q (q (w 0x26461b89690996 0x2bac1e0801d0b4e 0x24244a28589156e 0x2734303846508de) (w 0x10b449680250d26 0x2449f873301ea 0x38a012c187117e 0x24fc399892d08de)) (q (w 0x940c388bf0012 0x2406f89088013 0x2607a80250a1e 0x1d541c0805b06fd) (w 0x51c07581b0804b 0x1f04004405b823a 0x582004c92d085a 0x372a02ec1a7129e)))) (q (q (q (w 0x2dc07b40b18876 0x38e38581b481bf 0x45a073c61d1b95 0x6ac26b832f02a6) (w 0xd941b1806b035a 0x2c92075c1830022 0x16743d48a570d6a 0x14942cc40f388de)) (q (w 0x39e20380e681eb 0x3261f383e10191 0x7ea07bc9611b95 0x1b8a08bc6f1017e) (w 0x4d4441411998ea 0x54e11885cc8297 0x21e20b0c06511c1 0x10cc20d417d9ab2))) (q (q (w 0x4c0078d98830f 0xb8c65585fc83bf 0x24a4717886e83e3 0x1334358421d901e) (w 0x296c05f807a846f 0xd6a03dc41315da 0x404441423b8612 0x11245128b6c847f)) (q (w 0x5dc45289ac848b 0xaa40e888ca8493 0x18142188b5e83a3 0x896112877a8523) (w 0x3472154c2d11745 0x9646e5432f875e 0xcfc13286a88667 0xd362088dbe84cb)))))))) (q (q (q (q (q (w 0x2df446e8263121d 0x5b61fc816c84c7 0x35521a8c74f1335 0x11142c543558bba) (w 0xe7e00b853886b3 0xb444cd80af189d 0x2645b785ca8797 0x18f463f82c304a6)) (q (w 0x101464343d38452 0xf864c4845f08c2 0x1d8a1fec46f0b39 0x912202c5110a2a) (w 0xcb45334245813e 0x51c121801b051a 0x6d40a4838100b6 0x156c684855e8037))) (q (q (w 0x239c0f0801680b7 0x73440a8857106e 0x24ac0e581c1038e 0x5fc0c187ac8383) (w 0x18f46648a3483c3 0x6e00d837c8837 0x35ac16180b5060d 0xb0c037815c8847)) (q (w 0x8c45ef415d866e 0x4cc09a87ac884b 0x10ce3478914885b 0x24fc6538435885a) (w 0x1c5c6924441884a 0x1106118844108bb 0x11de490817711a5 0x124a0a7c14f11c1)))) (q (q (q (w 0x17c447a447b87ce 0x3782242c391072a 0x10da24bc41504f2 0x7746a544378862) (w 0x123e3ea848e8933 0x127676782530bc5 0x166a260c17f0349 0x2bc22644c99842)) (q (w 0x135604e8a448997 0x79a285c2e30fc9 0xd9435980dd0346 0x18c020829d0536) (w 0x7920d1c30f14ea 0xe141c3842f130e 0x3472288ce131b6e 0xfc19b831b07da))) (q (q (w 0xe2a1f6c8231346 0x7140a7438b9b9a 0x53e195883110de 0x7160dc84eb0716) (w 0x2efc4fa8bc5031d 0x169c6d8818f980e 0xfb42e68d1d0bc2 0xc3c18c831b0d72)) (q (w 0xcae4d1803f066e 0x158454285f90d59 0x18042b2438b8abe 0xe2c6ed84b706ca) (w 0x1aac2aa8dca8717 0x1b9435843ed9cc6 0xe2c1ae83ed0d66 0x2f4457286b28717))))) (q (q (q (w 0x169c2e485df13ea 0xc6418d86bb0716 0xfc09a812d066e 0x221c5c9a30656) (w 0x1a3c46e43ed8d1e 0x1de41fc8cec896f 0xfb43838a291226 0x23f228ec0af1d8a)) (q (w 0x149e48485218d1e 0x237a263c4c70a3a 0x23fc48689210762 0x23c4448882f10da) (w 0x18ec31a84c7123a 0x1aec34988871a3a 0xcac1c5812d038a 0xcdc4d18135007e))) (q (q (w 0x4d46ce831b0236 0xcac5d489a30636 0xe2e67b83848657 0x9c1d8c0a11b39) (w 0xcac1c581350636 0xcae18c830f1346 0x335a058c4310161 0xc6c2d384c78c5e)) (w 0x2a74602451d866e 0x9ec30b8dcb081e 0x28ec32b0a3a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16644817089),(3,4427691501835755520039),(4,1982578),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,14966702233),(13,239478555724302879372056982676053456799775627191435274),(14,118761685901462),(18,71946493676246668789299004826024402958),(19,1425454),(21,136905372598448),(23,128450951049373550557331463),(24,70427603630808318149271692),(25,122601586933790),(26,62871485144761566481203340),(30,16174817453),(32,98967926169768),(35,136905372598445),(36,62266579549128028729688142),(38,117660630597718),(41,73450914515723744326262918),(45,67103500542408130997485714),(46,517507299247044817684809220232),(47,747805852612901954708832616486),(48,1121528814138425517),(49,515041091276092816812334497928),(50,122602056581167),(61,589326562163440389589654667403),(62,8892389112049942503569),(67,110016271317445334008168491),(68,9799024774),(71,16308986006),(72,1085490119501545617),(73,586850075887736166076705276042),(74,136354073329754),(75,136905573974168),(80,12952805423),(83,130857051758761),(86,1072082975572320985181528924174),(88,129206643695786),(89,1094496220117393614),(92,8781442908838773792903),(99,10551974491763392094230),(100,1058466323519627465),(103,8228234248009272410280),(107,85771571175457),(108,71032730835103358228185226),(109,435805674616520401644369838214),(111,62871780292669494613074056),(113,1950076232918024206),(114,96764607078449),(115,129206509478058),(116,136905574195435),(117,990911227583766667),(120,7932901688647523549322),(121,4949452671064026619587861047271456),(122,12987052816778924392473),(123,8707921670211926048924),(124,127242468005662085500534803),(126,842266600082219147),(127,8892389116998751461521),(133,1728659),(134,64383048328715367900954771),(136,121510666248348),(139,62568515887658852229988495),(140,4827792908710909820250141418963082),(146,2914887322415409610766),(147,36271648728984866989113378),(158,133606435012781),(165,7932964725846489251904),(166,16175030477),(167,12886147105),(169,130857051930799),(171,5792966772361025167496),(172,65289927079803932852248712),(173,117660630065216),(174,71937986155594555243847831),(176,122608431923247),(182,32342344757422828875407377),(188,16308985995),(189,264946977058585738679398121486),(190,132502694854686),(195,995415378242396298),(199,8670870537384911585418),(200,119859250954395),(201,3449175),(203,9187550529678250533068),(204,72846451605913129459187857),(206,6125535305539773151177804836323362),(207,702640713217089569),(208,15385647457018571087903),(209,4219204241240053938296309626814600),(219,10551947470165627813902),(224,1080986513631879199),(226,102816350928929),(231,8855139800492855271457),(232,86446239720617418101612566),(233,10470162465),(235,9187523489936329506969),(237,10551893412126692392977),(239,8781460923237484789902),(240,8855279414832968810608),(241,1121528812863643852),(246,9150639005139001606187),(248,8892402627794412347534),(249,12986944727088460570656),(250,133603213418630),(251,91819019944070),(252,94018043199622),(253,98416089710726),(254,124804368777350),(263,14905419600110310195234),(264,92918531571846),(265,95117554827398),(266,14362239006),(270,579399463257248817460218814496),(272,161631296618535),(273,161630893957126),(274,122607359090857),(275,1071953480082710663),(283,16376307923),(284,710612040883680386502258581518),(285,1414228693244788762),(287,7084247865269100265536),(290,24181431311140196295327761),(292,27506087995559712257204238),(294,827016490425324027076103684110),(296,113809722318983),(298,128103306305670),(299,1990843),(302,116561655734429),(305,14362001441),(306,9187523501482476888230),(307,10994736881380184383498),(315,129205167055002),(318,86441553765684210439553055),(319,1080970025589129373),(320,1053937981860438154),(321,136902486646953),(324,9150422813660022513722),(327,212523165492200682788326650029407069528578917757329434),(328,71939794188743398680830158),(331,8855301932278463569979),(335,1004415972641783886),(338,1059696320886729280101571313679),(340,34155991687204313848209440),(351,8781492448434943303822),(356,14429937811),(358,12987016787981636984849),(367,124259243778183),(374,7600900817820719300686),(380,61146921975057198405520127935715278882),(384,8855401009271242760281),(385,1080969475564880016),(386,16711876713),(390,1378164161628233746),(395,981896331680506002),(399,842272097640358027),(400,1089973376486105234),(402,4787193425973211725244649044156556),(403,12953542831),(405,1121499123566174346),(407,133056477577287),(409,129758144315435),(414,8966086009755096367254),(418,16643940448),(422,1058466323049865370),(424,15200626059232449781792),(425,689133765377703966),(426,132505111232681),(428,122610177982543),(431,102815746990227),(439,91281500304216125042147366),(443,14508844018487257410486286),(445,136355683876942),(449,1053959970750283865),(452,119310837670039),(453,869293696142925970),(454,16174653470),(461,57491443542417847953778846112267059206),(463,8228225255655572308142),(466,14794739153262386675778),(472,133055269838895),(473,986406529786888339),(474,1468220762355195910),(478,999917878962102407),(479,1058466322915647630),(481,8929206034605582499975),(484,132504641470609),(485,279798327561762288056119066655),(487,14508844018487257410519054),(489,12323213264642600730703),(496,71939277607844043455340686),(497,130857051955366),(502,1982551),(503,747778050270777577357435068458),(504,1058448728246075526),(507,136349643333656),(510,12987016787981637378080),(511,133605831172243),(512,12175328513094859710474),(513,118761685901447),(514,123314123386405015691821122),(524,136353804828750),(525,124256559382663),(529,4868367622369997219398796692471947),(530,16308986031),(531,8670992149968147800215),(532,16712081497),(533,122058341523630),(534,1080982118203474032),(535,8855504605810728960144),(537,131955757572208),(538,1080946932958781552),(539,7564079388915934544008),(543,136905238446279),(544,131953946124400),(545,1080962878159519856),(551,102815612747915),(553,11585037195888675905562),(557,936862535504150670),(558,102816082608267),(566,2292169800922241311058070801211409),(571,8855419042361449373723),(573,1080983221607956624),(576,132505379938511),(578,199027308986435),(581,594245071879327059109264850984),(583,73753145957113853959045320),(584,10551803340134145040398),(587,1058470171138973835),(588,65289410557456870878118033),(590,132506923434153),(592,1441838),(597,134156257919133),(603,117660630016064),(607,1012654900665982928595003195398),(608,6899802945829347680396),(609,7896048723000072126550),(611,136905372745894),(612,34156139337732942207516704),(613,12322780866295170981919),(618,14508844000472858901004305),(620,515043810768819082324989821067),(621,1080969473349263407),(622,586850375942205011821372760096),(624,136347495440417),(626,16241868969),(628,66496823744058005491163275),(629,10201727009),(632,136905372664021),(645,8892141389879100956840),(648,616552477134781787779009544336),(649,136903694655654),(651,1117010367815032890),(653,136353804386393),(654,1121528810917224599),(656,117661569540174),(659,133055269945422),(661,12886179873),(666,166029410197518),(667,94904624852840169098043423),(669,123314123386405014953541657),(673,63171945428472179177283610),(678,136355549724784),(679,16175087785),(680,9187577546877766918300),(684,15973671119),(686,10588940058398791647246),(689,3579078226246335963158),(697,264946674421302480245042307086),(699,121510733349021),(711,1085496717980950733),(712,1998957),(713,1121529913650045097),(714,3407841001077535926276414782881841),(715,133605831139541),(720,23757406307),(721,16308986025),(723,16242262243),(724,95662813470735),(727,1675405039931916340),(728,133606435012778),(731,136905372573872),(734,282282671080404632231871774751),(735,102815948316811),(744,109411771653779054783848495),(745,104576031436796394391986205),(747,1621361843598065704),(749,7583703057),(755,32342344752912628957028366),(756,8966099522201434030248),(757,9150666055327558205606),(761,13355929156955920621615),(762,130853696299150),(765,12147957907),(767,13758734493),(769,14508844018487257410486289),(771,16644980950),(777,32947139713123221101887532),(778,133053390643369),(784,1058458625931436205),(787,9187564038825650266266),(790,1441214007528095776),(803,13577853039093062697008),(806,8781695136809272787095),(808,75263971163215564140494982),(809,981883686357368922),(812,8892393620597372199057),(815,1058466322848465038),(818,160950038533970314825782403086),(823,71939277558301698171216011),(826,999917329071677587),(828,986406529988247702),(834,3579078221848289452046),(835,134703866249397),(836,15571108015),(843,401454),(845,1020099166546597742856454406176),(846,133606502392010),(862,14351864145614343323654),(863,71939277558301695017074823),(864,14499438098204019736582),(865,601710797263290781109953585216),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,117657945956491),(871,136353804386328),(872,3547451),(873,810742502202146832),(878,16711631017),(879,8191340768109532520587),(880,3350797),(881,8191286724913870004366),(883,3481873),(884,3514641),(885,3547409),(886,14647165183078376472610),(887,927843781712404495),(888,932341341542989959),(891,3449113),(892,3547417),(894,3416349),(895,136353804320784),(896,3023135),(900,3514655),(901,3547423),(903,14499591248083033849922),(906,224308426063958),(907,1004405532986228875),(908,14429888659),(909,71939720181063231424790694),(911,3350823),(912,3186987),(914,3350827),(915,11745280135),(917,3481903),(919,12550594707),(920,3350833),(923,12322861933837510909966),(925,134156526633141),(926,3383611),(927,10589300351865197027342),(928,136904097587353),(929,1927623107913670682),(930,1071985919098314891),(933,3350845),(934,80273610948675),(938,3547457),(939,3187043),(941,3187015),(942,122060220809351),(944,14942313105852063088706),(945,15052993570294320398402),(946,3318091),(948,80273610948709),(950,262473514905463726972644950026),(951,1441967),(952,80273610948638),(954,3023183),(956,3481935),(957,122607359090854),(960,8855491099955487432747),(961,106114483200145),(962,118210050703507),(964,810742502202212376),(967,1121523864994111639),(968,119859318243484),(970,3383643),(971,2842911),(973,3514715),(978,1067475172176052429),(981,11879653526),(982,1080944184179867760),(984,581899224122280501407271682186),(985,130857454583977),(991,3383659),(1000,1116972981198831736),(1002,134156593750236),(1006,3416435),(1008,8929296118144344219787),(1009,3579064710499651502097),(1010,98968060395688),(1012,1085464828585426960),(1013,999917878962077849),(1017,8966117539350064611467),(1018,999913480378237063),(1019,2398328957001978265617),(1023,133605831123122),(1040,133603213492374),(1050,1228846),(1056,24181431311140196295327758),(1071,23879015370781403396653070),(1085,2974049),(1086,783706608773414958),(1088,837749804301860922),(1089,864771402066083904),(1091,1974494),(1093,927821796849270862),(1095,963869287847886934),(1097,981864992377716826),(1099,80273610948704),(1100,136904365957321),(1102,8634058129426297249996),(1104,589330189051624734467613622470),(1106,1292583126337929242),(1108,299613830707999702000601530415),(1109,34156139369260888915304480),(1112,1589832797848731696),(1113,13578425000094364835885),(1116,14967038105),(1118,16712098012),(1120,1794255),(1137,32069795831564131460060751918279106574),(1186,9150675063626324959439),(1187,783705507583754289),(1190,12322934001327489499206),(1191,14832836817),(1192,8781650092016033931406),(1193,3383583),(1196,1080977166776803358),(1197,10551947470165694996502),(1198,708176663915671775896394014742),(1199,783720353071489158),(1201,1292568830941724704),(1202,837722313356206107),(1204,119311441690777),(1205,3383599),(1206,12986944725439260139551),(1208,8043483056850581823504),(1210,1080943081916342302),(1211,16712098008),(1213,1058466873409683663),(1214,130304208887976),(1215,8966117539901095993546),(1216,8781623074816718921863),(1217,16711909557),(1218,4868367631438195402748009397747854),(1220,116562259992721),(1221,954876934080757899),(1222,111526358554691710335696904),(1223,1058448728514674830),(1225,376855),(1226,11745304711),(1228,16308986026),(1229,11806425149669892284448),(1230,8855419025868775497821),(1233,102816350814342),(1234,16644751456),(1235,1458199),(1236,136352327458880),(1237,12953428113),(1238,10551947470165694996494),(1239,86441775180659589822799886),(1240,9150675063626861543596),(1241,11142315338119512449038),(1242,86441406101644783734988825),(1243,9664208929),(1244,1058470721632542810),(1246,109962371203209),(1247,8191349782456284356758),(1248,1117024664151253160),(1249,102814673092742),(1250,279803768576604364068803043350),(1251,19647258443765338347929626),(1253,71939277589826895562850446),(1255,8338793078423386849326),(1256,106115422847126),(1258,963850593868234838),(1259,3514721),(1260,2892097),(1262,1292586425543950368),(1263,48362825755862776908226697),(1264,36574175444396339576037408),(1265,3416379),(1266,118211460325578),(1267,130855172710569),(1268,5792971277609987088524),(1269,130853696299178),(1270,29319845722916825407553568),(1271,34154552733070276633559054),(1272,3547439),(1273,11946811542),(1274,14832853192),(1276,14315123807345938333762),(1277,136353804664890),(1278,16644751390),(1279,85768417058849),(1280,12550815883),(1281,113262583201825),(1282,999919527893639322),(1283,708167595791243854139286085654),(1284,136905506881717),(1285,29319845736439718850330655),(1286,136355683762240),(1287,133055269830720),(1288,16174817455),(1289,124808999395466),(1290,133606502391978),(1291,19647258394225192422604814),(1292,3383631),(1293,29319698112943136232964110),(1294,29319698112943135964528654),(1295,3416411),(1297,136905507012824),(1298,2744607),(1299,24181431293125797785845774),(1301,7084207325725359611937),(1302,29319661219454985995280398),(1303,589326561757607511420547760262),(1304,990912328639307915),(1305,15570878639),(1306,11745443982),(1307,999913480378507403),(1309,19647110820264355939139598),(1310,136349106462736),(1312,1094495120404332698),(1313,981870487116439579),(1314,14508844000472858901004302),(1315,968389382498336903),(1316,62871558931738411075223692),(1321,6369290704535133481679323430084634),(1322,594283158134581366046397169806),(1323,3481969),(1325,8781650092566125043851),(1326,12987052816778589241376),(1327,131955691233424),(1328,12550619283),(1330,133603213525146),(1332,19647258394225192691040270),(1333,71939720181062681064751242),(1334,9003105606939157643476),(1335,102816082509958),(1336,1085485721589465289),(1337,72846562281876172924600518),(1339,1071985919098216587),(1340,999919527894008008),(1341,133605830647955),(1342,14765433011),(1343,3481963),(1345,3416427),(1349,8892330563055696093323),(1350,136355548913776),(1351,1094495120403939475),(1352,1080959577744744497),(1353,8634008573885262413959),(1354,11342651527),(1355,118211393175694),(1356,999917328870465671),(1357,8191349782456284315798),(1358,132506923507916),(1359,8855301946026721869968),(1361,11141300275),(1362,7084387452663326171179),(1364,1058442130840731787),(1366,842270998598467723),(1368,12987016787981636993041),(1369,15973703895),(1370,8670960626972128403595),(1371,118211392749710),(1372,708167596529302768272017711126),(1373,98967590600871),(1374,71939277558301698507194507),(1375,133605831139475),(1377,133605831098555),(1378,73148203427459772142018699),(1380,70730351792736862400528523),(1381,130855911104678),(1382,134156727967954),(1383,70730351792736862400528588),(1384,127558517186767),(1385,1630397080533745738),(1388,134156526633137),(1391,1103484724587069579),(1392,1292586425275514912),(1393,29319698112917294823981070),(1396,64987548258139110620332170),(1397,118211594543254),(1398,8781650092566124912779),(1399,240188176272918688670088126495),(1400,29319845736440270149648410),(1401,29319698112917294823981078),(1402,13577312604388730871887),(1403,8191327264457945596038),(1405,1071952929722081323),(1406,75264524673635164821831886),(1407,106114214789265),(1408,34155991763778151360233489),(1409,1933405),(1410,1121528813534765263),(1412,133606435135689),(1414,1585381974309830688),(1415,247606446115881701997610811420),(1416,999917878962176135),(1417,16711876821),(1418,8781618568468245332103),(1419,15839404232),(1420,1504313881341321230),(1422,16174817449),(1423,1855602349998571552),(1426,111225344855148633803726895),(1428,16308986010),(1429,1925342),(1430,132504104468625),(1433,16711876777),(1435,136905506963637),(1437,12765561280206010277919),(1438,1071980970021085319),(1440,1089990971155439762),(1441,136905507045596),(1443,128655746220065),(1447,74961592138866218084401350),(1448,16175161566),(1449,1508759207657734176),(1450,29319845686895725909377038),(1454,133606502260949),(1458,589330491467565092710152233102),(1459,118761685926095),(1461,136905372827856),(1462,10551893412126692425745),(1464,1458311),(1466,119859653066785),(1467,34155069322960886986653713),(1468,29319845682366284873023505),(1469,29319845686869884500394006),(1471,129205166907531),(1473,130306356682952),(1475,1292568831210225696),(1478,15638225046),(1480,8855419053355559501905),(1481,1071959527463968941),(1484,86446239315251122252668960),(1485,16712007861),(1486,16711876789),(1487,14765629613),(1488,96217670467723),(1492,1818670),(1494,136905641001160),(1495,16309256405),(1496,73148203422957272563351750),(1497,130857051168839),(1498,29319845722916825407553565),(1499,1085498367248244934),(1501,132506319511753),(1502,134704335896755),(1503,129205167038618),(1506,14832697501),(1507,15839330461),(1509,8929224050653963935945),(1510,29319845686869884500361230),(1511,4908922547125590342974219367334092),(1512,136903963279560),(1513,1121527164267323593),(1514,1384598),(1516,1818831),(1518,132506923434185),(1521,1085498367919333575),(1524,15235342486),(1526,134156593627341),(1527,130857052070023),(1528,1228935),(1529,72846562326917117336223944),(1530,1121518367435989142),(1531,16712106073),(1532,132505379938449),(1533,136903762043084),(1534,75264524673631866286899405),(1535,122060287959175),(1537,136903761952921),(1538,16712081624),(1539,15772385453),(1540,7674638247921580048399),(1542,102815478497427),(1543,1121518367503212697),(1545,8966117539901095518355),(1547,130857052004487),(1548,12550840474),(1549,130857454657671),(1550,136905372663977),(1551,7969754636150751019153),(1553,8191340768109532520602),(1556,123616834470152191827386402),(1558,1630343),(1559,13577925168710816768108),(1561,1094496769738989715),(1562,1121529913046376658),(1565,9150666055327558607046),(1567,34155991763778153507848224),(1568,12765583798204147130397),(1569,1657452763560935472),(1570,116009685147786),(1577,117269494144196338226946082),(1578,122407096840658888262115334),(1579,29319808829428677921341469),(1580,11806208973589042167833),(1581,122105197422654854925770786),(1584,133605831155925),(1586,133606435135701),(1588,71939277553795349765021835),(1589,981904030141407378),(1590,8892402629996925550791),(1591,8892402596457726746766),(1592,1585388571379564576),(1594,4827792908710909820252891741536394),(1595,29319845736440270149992480),(1600,12550750355),(1601,689133765914607712),(1604,986404880519848090),(1607,1950141105245118478),(1611,34155991687194967395319822),(1613,1094495120403939478),(1614,98416425255046),(1615,8191340771957957787802),(1616,8781636581217151434894),(1617,1094498968963571890),(1619,1433750),(1620,8781438389294415822982),(1624,11806208973588706598929),(1626,7711671320714378879023),(1628,124259244040358),(1630,134155050057884),(1631,594283158134599380445175087246),(1633,1115127105272613118710286232465629873531076614),(1635,1071984269093101734),(1636,130857051480199),(1637,999917878962102422),(1638,999919527356768410),(1640,1089992620221554834),(1641,1090001967412461734),(1642,1094504467058622643),(1647,1071985919098724522),(1648,113259361722383),(1649,13577312602188029493265),(1650,34155733468823776722681870),(1651,12886081569),(1652,927843788289327131),(1653,1080966175620202523),(1655,927847080649941007),(1658,1116991675178483832),(1663,133055739748507),(1664,98967590600734),(1665,136355684122804),(1666,864790096045736000),(1667,97868280176775),(1670,8781668110263102259334),(1671,1094505567106941094),(1672,1094505567107219622),(1674,995415378779332754),(1677,71937949244090909535092874),(1678,133056477839526),(1679,1080977169931051089),(1682,1818799),(1684,893021),(1685,12322906976431257542726),(1686,12322906976431257542670),(1688,129208187142310),(1690,16712098028),(1694,8670969634721742692491),(1695,1188999232510689289),(1697,1067475718978773158),(1698,12987016787981905813536),(1702,136905372827824),(1705,16175161564),(1707,132506990543024),(1709,16376537323),(1710,12765628834750780792858),(1712,102816216883354),(1716,12953444525),(1717,1071953480082833547),(1718,133053390684326),(1719,15772401839),(1723,15771516958),(1725,1071984816164249742),(1727,842269347921715334),(1731,1171591),(1732,16712098024),(1735,927820695659610193),(1736,932341339932188702),(1737,136904768397462),(1738,1458351),(1739,16308936879),(1741,14362239072),(1743,13355924648408021327914),(1747,14429864089),(1748,1085498366040080557),(1749,16175038637),(1751,130304678707373),(1752,124806650757288),(1753,102816351092904),(1757,12953444521),(1758,8670974131172397129884),(1762,1012654900665982928595003260938),(1763,1085463728873414798),(1765,129758144315562),(1766,869297544433639569),(1767,16308985991),(1768,102815881298070),(1769,102815881289863),(1773,16711917781),(1774,16711819465),(1781,12550766742),(1782,8781668110263102283910),(1785,14429765767),(1786,7651278878),(1787,1121528813333438615),(1788,1004423126850265222),(1789,1094495120404078731),(1793,11745435798),(1794,98967590625448),(1796,927840490828922958),(1797,16309379253),(1798,12148064403),(1799,981870484633411611),(1801,16712081601),(1804,12081004712),(1805,981897975645864011),(1807,98967590600800),(1808,85768014356507),(1810,963872585039691799),(1812,136354072518746),(1813,225322920576877649162462814222),(1819,11806425149670160719904),(1821,1621361843598065703),(1822,1103504516400398432),(1824,927794302950825999),(1826,648571128201469967),(1831,130307094601901),(1834,720662262377971805),(1836,1002758937318736161087940681743),(1837,1253511),(1838,102266662338675),(1840,11143157505202449629224),(1841,1121530462466654360),(1844,74962256325243357290086542),(1849,12987485162342346924063),(1851,999913480378261639),(1852,16712097949),(1854,1837515931799576582),(1856,589330188498078278923557355655),(1860,16712106225),(1861,1000285777286411091199117246489),(1863,136905305702581),(1865,13577312602188029632529),(1877,9187582048275350749270),(1878,136905372819632),(1882,11584825526706189361181),(1883,16712097961),(1890,10551893420373096783894),(1891,1360184397399375886),(1892,16376357064),(1893,122406174417886809864421391),(1897,73451025250231382111993990),(1899,1071985917487882413),(1902,10552217703737335218207),(1905,27505460743210812423012383),(1908,86441406191725022686732313),(1909,1071952929924194446),(1913,12550815890),(1923,9187564038827797864621),(1924,1121517817948741785),(1934,34155991763780352463994912),(1940,1585388571379499040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15565fd8c03026d 0x2f42180c3011255 0x1a7c1cf8e630756 0x15be26784b8873f) (w 0x9c195833708b9 0x4c41f6826288bb 0x3aa0e2c31b038a 0x2ccc2aa80eb8b02)) (q (w 0x15c60058183089e 0x32f42f1c69f1a39 0x1ac22f7c3ab0af2 0x15541c485ef0bc6) (w 0x2ccc3f245e38016 0xeb22f7c30f0c52 0x1a9434085ef0bbe 0xcac2b885e30d52))) (q (q (w 0x1acc18d8319066e 0x3de13d80f68bdf 0x21d449c817b1241 0x24a40bd891a8bf3) (w 0x5ee2fc8f1d10de 0x2bc43a8f1d10dd 0x9540d1417b82f6 0x149a0d1c30f0fca)) (q (w 0xc6c18181a30262 0xb140bd89010142 0x10e459987e50542 0x1bc0c580690b06) (w 0x714005836502c6 0x159c35485cf0d02 0x178c35286ab01ee 0xa8c2b885ef066e)))) (q (q (q (w 0xc64187851d08ba 0x113a07bc31b0656 0x3dc1ae817b9666 0xc6418d85710bc6) (w 0x173207bc32b066e 0x1ae468681a38a06 0x3b1451284ca838b 0x339c0c184e88543)) (q (w 0x24aa22ec1b90a56 0x169a28ecd1f1b1e 0x149e65c8a97082a 0x3f40f2801717b1) (w 0x3f61c383850082 0x75c2aa80eb03c9 0x3f410b82530d52 0x37341c383850016))) (q (q (w 0xc3c18c838b070a 0x4da075c0f70656 0x1c5c07ec0170b12 0x3dc19b8bd90016) (w 0x2f6207bc3190656 0x20c06d41d781fa 0x144468140838016 0xc6c1c2829d1b9a)) (q (w 0x35a400b8217061e 0xcae09a860681b7 0x7944d88b7f193a 0xe144e88dcd01d6) (w 0x36ec58e8017070e 0x36c187831b0fca 0x225c050887c81b7 0xc9c500872f01d7))))) (q (q (q (q (w 0x36e06d833b16e2 0xc9e35783311b29 0x2ca1c5cd691c31 0x144635c8ab30ab2) (w 0xe2e6dd83270715 0x3864172c2e50449 0xc4c195833e8ab3 0x347c264432b8672)) (q (w 0xcac0448aa9017e 0xbac16281b90c1a 0x1cec1c38e0d070a 0x159c1c58a110662) (w 0x2f32195c33914fa 0x2aa405f80991a3e 0xcac49f8875086a 0x46c1c282eb0372))) (q (q (w 0x1cec1898387067e 0x29f42b38a110662 0x1aac049432b8672 0x79408080fb066a) (w 0x22418885fb0676 0x3864118832a8127 0x3ee1c58e4f1b76 0x26920f2c4e30895)) (q (w 0xfe4420432b8b0a 0x243a1c5c929066b 0x161c48044358b12 0x13264ad81db1236) (w 0x35a417283271c3d 0x190c2e78a32864f 0x140c508892b1b1e 0x295c193860d0b16)))) (q (q (q (w 0x46c40784c90e0e 0x36c466886f0372 0xc4c2d389c08ae3 0x8c46ca85131552) (w 0x17ec0a88897017e 0x35a41728e1f132a 0x24e36680928b07 0x1bc45b882590475)) (q (w 0x160c049422f845e 0x15c41178589064e 0x1c0c4f1891b02ee 0x21bc08d880f0992) (w 0x35a41728e1f0372 0x24e50880db119a 0xebc2ed86471465 0x28444958d8f0896))) (q (q (w 0x24c2c38901013e 0x13243838a570ef2 0x183406d88cd101e 0x21bc0dc811b064e) (w 0x24c17583848127 0x24e07d8387194e 0x1a0c27c8151012d 0xe1c6538093173a)) (q (w 0x24c6b485588127 0x36c36e8e188127 0x24040908434812f 0x2c6207dc27d12b6) (w 0xe143838ed70ef2 0x203c6c784eb0992 0x2bc49588cd0d72 0x36c01385871202)))))) (q (q (q (q (q (w 0x21bc2c2890f0242 0x54604980171062 0x3b5c38183f30341 0x20c435c821d01f6) (w 0xa7416281b9002e 0x9c466838710de 0xe1417880db0126 0x238c49440fb812e)) (q (w 0x16140a88901121e 0x27407d891b0b0e 0x6e4178880f10de 0x25c0138387070a) (w 0x5c41880db119a 0x28404b803d0126 0x9a01ec093004e 0x28443740978142))) (q (q (w 0x16f4603892881f7 0x246c345892d0a22 0x21440dd89a50b0a 0x24044978831119a) (w 0xfcc09e892c82a3 0x8740bb8b770d16 0x13ac195880f1236 0x24040a88783128e)) (q (w 0x9c4978017119a 0x4f42c489a4827b 0x6e457f84ea827b 0x387c17b838482a3) (w 0x28407d892b027a 0x24c06d8027007a 0x8742e78d108343 0x363c48d822d08da)))) (q (q (q (w 0x16242c2892d1202 0x24bc35c89a50d16 0x5440d08947101e 0x2334495813d1c3e) (w 0xf407d80170142 0x4f606d8093004e 0x54627285a50a9d 0x6860dc8b2d09d5)) (q (w 0x8be0498017027a 0xbcc30d82911aad 0x24a40a885a51c3e 0x24b4480891b0b7a) (w 0x269434585890b0a 0x1ae4466892f045e 0x24c013803d01f6 0x9c050813d01b6))) (q (q (w 0x87448d40fb8126 0xb1417e8097119a 0x9c1c383850372 0x38f204bc09301b6) (w 0x3ec0138d5b0142 0x25e04b813d8126 0x2bc39f813d1251 0x21bc48789011dd2)) (q (w 0x9c05088cd1062 0x6842c2858701b6 0x25e0498017012e 0x4f60bb82390365) (w 0x49a0a8c4730895 0x2fc64e41a187ae 0x38e04c80e2845f 0x190a11dc67b1d11))))) (q (q (q (q (w 0x1182172c3cd07a2 0x2b62175c4630862 0x389426a42f18cee 0x2402179c80310c6) (w 0x349401380a117b2 0x269217ec09705ef 0x9fc65e86b11bb6 0x240471e85870b12)) (q (w 0x24c07d80270142 0x10aa17bc2f705fa 0x3dc19f42fd81b6 0x4cc28643278672) (w 0x7e2195c3c10962 0x29821e6c9990e5e 0x13ec68e43d78312 0x178411686511bd6))) (q (q (w 0x10ae10b8b330c76 0xef61d68bfb0779 0x29ca115c22b064d 0x5e41e644358c62) (w 0x19f42548670879b 0x12c63378a2e88db 0x5a264c57d0a55 0x281429544eb9b2a)) (q (w 0x21940de880489f7 0xd4a06bc0d7108e 0x161c54541bd825a 0x153e2c2897e86a7) (w 0x26d22acc6351a21 0x18fc63441bb8376 0x160e5188ac88ae3 0x1ea2edc5871589)))) (q (q (q (w 0x85c041407b8c7e 0x66624e81988107 0x2de224ec58915ed 0x18fc08c45e38396) (w 0x6fe0df86648233 0x2e820aec35d02b9 0x2c25845ef80de 0xcf619e8aea8963)) (q (w 0x10aa043c28b010d 0xe24354442b8b46 0x171c31d833f0b92 0x1ea2d1c5e1045a) (w 0xb3c301407b8b0e 0x17e60c58aac8b8f 0x117a2aec55d0369 0xa2fdc9511706))) (q (q (w 0x140c09b4097812e 0x172c706833f007e 0x191415785cf043e 0x12443838a570e56) (w 0xb14306886f015e 0xe1c1c286af0372 0x214417b80170d72 0x3ec71e892b04fe)) (q (w 0x24c01380a1119a 0xe04b800301b6 0x395204bc0130f61 0x3ee2a5854502c6) (w 0x386413fc6dd0005 0x26ac72280268a8b 0x34d22fec2f71ad2 0x26ac6b68385085e))))))) (q (q (q (q (q (q (w 0xc9c10d82171ad2 0xc19385450006 0xe2431e8cd2885f 0xbdc2228b9d0626) (w 0x3864001833f0672 0x35a411880931ade 0x1644617409384fe 0x3b245cc870714ae)) (q (w 0x2e6c1c385df0372 0x24ac17b80030d06 0x24c01380a1119a 0x1acc2bc8bfa870f) (w 0xfb42e7890f0d52 0x17f42b98c971236 0xbc4494821f1b1e 0x2cac21789ab053a))) (q (q (w 0x23341c3803d1c32 0x24c01380a11256 0xc17b844504fe 0xec201ec385058a) (w 0xae417e80411332 0xc9c12580db0d76 0x24e01e83850006 0x22ec430816d1169)) (q (w 0x62c04988b71002 0x2cac2b389ab05ee 0x1acc67f85c30a1a 0x26641b28e19053a) (w 0xbf4020836101ee 0x92c06d86bb0572 0xf40018385064e 0x104640823501d6)))) (q (q (q (w 0x36c35d82b905fa 0xe1400183270496 0x5dc122403d807a 0x24e222891b1c36) (w 0xe0018e130079 0x327a01ec093101d 0x78a049c06f00e6 0x84a050c0110aaa)) (q (w 0x21e206dc1350266 0x2192075c86f01ea 0x1e5c0d940f58006 0x1a40d7416d8a8e) (w 0x14220f1c1950322 0xeb433483bb1876 0x91628886b90d62 0x2aec13fcdaf0d65))) (q (q (w 0x13f42e285cd049e 0x144435c831b0ce6 0x23fc0bb88c68573 0x13fc19d42f790d2) (w 0x234a1c3c67305fb 0xec649089390b7a 0xae42888bbd0d61 0xcdc12242b9870e)) (q (w 0x1ae431286290bd6 0x144433b86b3042e 0x8b40d1833e848b 0x165c35c82450fca) (w 0x68e15c866d070e 0x231c469828919c9 0x6560378194848b 0xae6535826b0585))))) (q (q (q (q (w 0x23320f8c6b903e1 0x21bc4808929007a 0xae635c82b8807b 0xe1e00680110189) (w 0x14aa0e0c1c110e9 0x23aa0d5c1b90356 0x1c04592442f89c2 0xe2c48044e184fa)) (q (w 0x24aa1c5c86f1236 0x13f643789010796 0x144427fc6670d61 0x136c1e745458346) (w 0x151413f455599c2 0x15160d18db10a22 0x97c3818a831b3d 0x240446689291732))) (q (q (w 0xa741c245739236 0x68c6d885110d66 0x164672786b2870b 0x167c2d28573004e) (w 0x27840b04573829e 0x16f46d5893908de 0x53c32d8591004e 0x16242c285110ae6)) (q (w 0x1efc1a583508bd7 0x241c359860d0be6 0x241446d80271b56 0x167c2d285eb0b22) (w 0xd462c48511029e 0x24f42c885bd004d 0x196c1a8890b0b4a 0x162428888bd029e)))) (q (q (q (w 0x2bc6d5824486a3 0x1644468802707f2 0x53c1a888c70b4a 0x16142888573117a) (w 0xf2c1d842458b12 0x247c013825f1b56 0x24941a589b90b22 0x91447f88cb11be)) (q (w 0x53c2c285890cb6 0x9a122c511117a 0x16444ac887513c2 0x91443288791b56) (w 0x14442b988bd029e 0x17aa122c5890b0a 0x20bc412883b0b4a 0x22f4122881d1056))) (q (q (w 0x91628885850b12 0x14447278cd513e5 0xe141228131002e 0x9160d18db10a8a) (w 0x2e617386b90171 0x5620abc12b02ad 0x3904437435192d2 0x8b427f8338870b)) (q (w 0x68e0d182450a22 0x91614184f70d51 0xa0e43a80af120d 0x1ac21d8c525104d) (w 0x78c0d443cb8cfe 0x68c18982fc8353 0x78c33f867083c7 0x142a0d1c1a30626)))))) (q (q (q (q (q (w 0x45c16141e385d2 0x15846688564822f 0x327413c81168587 0x329c6ca82310252) (w 0x18144be860a822f 0x13fe20986de85fb 0x134e269894f17e5 0x236a026c0030099)) (q (w 0x234a285c8e708de 0x7f4339451188de 0x141c2af8c9d0202 0x153c2568b11082e) (w 0x9e421145458346 0xa3e1ea828e8847 0xedc2408abd14e1 0xa044cc43b78c62))) (q (q (w 0xba4112417982f2 0xba608784c08503 0x61a195c1a30655 0x388442243d580e6) (w 0x120670788cb02d6 0x236a0c3c1870c11 0x18b2260c84b06da 0x8b4193457386da)) (q (w 0x17ce16886488bd7 0xa6e14d80dd0605 0x279423080730939 0xc42343039302) (w 0xc9c02645fd8696 0x1662300c3ed0c0e 0xdfc1be859b051e 0x254c37e874f0f46)))) (q (q (q (w 0x329a147c36d0e06 0x5a40d886038236 0x20ea305c85b11ae 0x162448c80170376) (w 0x182c01380af1216 0x6ee42d88d70922 0x38ea2fec5fd1035 0x2634325460b8d2a)) (q (w 0x23321eec3db07ba 0x214443788e1037e 0x18ce2d28a7a8c37 0x221a2bfc57f175d) (w 0x1a2c47546438346 0x194631a8d0e8c8f 0x341201cc0390076 0xaec1148a150c3e))) (q (q (w 0x19cc68680cb0662 0x12cc319834d159a 0x18d42d28a771106 0x326a01dc03909be) (w 0x328c44181030c66 0xe431a85a514ee 0x15c201cc03b11ba 0x2c241d6403b882a)) (q (w 0x18ec60d410398ca 0x2f640b080268577 0x8d400180430182 0xb145804043878a) (w 0x23840138519044e 0x239c2e7863b02c2 0x396c41382bb0bb2 0x18ce001868d11d6))))) (q (q (q (q (w 0xdc31989850fe9 0x209c02b81c30086 0x177c1e2863b1cb6 0x23ac15d85d90bc2) (w 0x10e00188050d1a 0x17dc28c887b0b39 0xfcc12f88e1029e 0x230c535802708ca)) (q (w 0x167c12b8e7708c6 0x209c05d863b0b9a 0x8d432888e504a2 0x29aa02bc003078a) (w 0x15c0b08027084a 0x194443280430176 0x283c31d8235078a 0x10e001888311ba))) (q (q (w 0x305a02bc1770a95 0x373c2d342518c76 0x1944303442584a2 0xc9c2128235078a) (w 0x176415d4425846a 0x284c19e83c28c67 0xcf612882350016 0x228424980bb08c5)) (q (w 0x396c29c83ab083e 0x177c1e2863b0016 0x18cc460833d0576 0xf0e1e282350ca2) (w 0xf0c72d8e81073d 0x109415d85df0c76 0x194400588c1067a 0xfb44bb83c5046a)))) (q (q (q (w 0x230419e8425009a 0xcf601b86be8577 0x30fa1cfc00b1525 0x4d452343c385a2) (w 0xfb6001852a878b 0x39a229cc219153d 0x2132119ccc90466 0x27641fe46338d1e)) (q (w 0x25dc00446579336 0x2aec6d884c68ccb 0xf0417583ac8cd3 0x19b60d18b67094a) (w 0x112a0a9c63d02a5 0xade04c82b7065e 0x166a197c77519c5 0x1b0436c466f9162))) (q (q (w 0xfcc2b38b548ce7 0x156a33ec5650abe 0x254c1f987a31e52 0x19f40b181b31082) (w 0x2dac15980b08ab7 0x462058c6190b6e 0x14ea08cc6e300f2 0x1e465042b3897e)) (q (w 0x94c1258d30897f 0x329c0ae82768c33 0x8fa0aecd950c7a 0xc507423f80de) (w 0x19fe6ad84228cfb 0x104682829d1429 0x1564189876f04a6 0x15666ca82310006)))))))) (q (q (q (q (q (q (q (w 0xcfc6c3867f1939 0x18f411887e50662 0x35b2198c0031b2a 0x8c451a83310436) (w 0xcc60ae85590c2a 0x104188814b067d 0xc30a833104f2 0x15646ca815d0462)) (q (w 0x22b42ac867d0ede 0xad43b7414b8006 0x2e720aec003115a 0x283a188c1530712) (w 0x52c2d383111972 0xc4600188ad0462 0x28320e1c1c303b5 0xb04020833f0622))) (q (q (w 0x18f411884e502ba 0x89a0aec003115a 0x36cc19f8d7f014e 0x8c40ae826906ba) (w 0x22b40a585a70c7a 0xc506415d8006 0x22b40ae8d94844f 0x4cc507415d8006)) (q (w 0xcbc0a843118006 0x2fc05a88db100a 0x1a4c4e783111106 0xebc34485cf044e) (w 0x52c2d3841b02a6 0xaf41628a350132 0x22b431e823102ba 0xc4568ca70006)))) (q (q (q (w 0x220c18e8d94816b 0xc45680c1017e 0xc4c0f140c1816a 0x22b40aecd950ede) (w 0x76a0f1c003016a 0xf4c3be870b19ce 0x239c46d847310ca 0xad4653811b03c6)) (q (w 0x22b440280c10ede 0x138c46e42278006 0x1e8c5208151059a 0x1c1c4a988df0ef2) (w 0x339c2ae81db0d86 0x1cc1138d0511c2 0x224189811b047e 0x239c6ca8ca71b0e))) (q (q (w 0x236c432838703c6 0x2d4456863d0182 0x2372060c003100a 0x367c34688df1482) (w 0x1ddc3538a8311d6 0xebc22281510712 0x1a346c488ea82a3 0xf0446e81e38006)) (q (w 0x1d403c815111b6 0x36546168c9d0cce 0x1eac129859f1466 0x23944738307014e) (w 0x96440280b50296 0x3041608a35052a 0xc456863d0462 0x1e454b815a8183))))) (q (q (q (q (w 0x2d40ae80c08297 0x236a060c003115a 0xc0ad4151813e 0x341411d830682b7) (w 0x94c0f142278006 0x23740ad88eb044e 0xb0451a8295016a 0x18f411880c10132)) (q (w 0x5420adc003115a 0x94c51988650782 0x8c404c82c10006 0x27c43241518c7a) (w 0x23ac078814b11b6 0x54468282270626 0x28d4160829502b6 0x8c440280c10132))) (q (q (w 0x2d400188ad0c7a 0xb9c6cb8d048183 0x2d400188ad05c2 0xc456876f0182) (w 0x30611c81b6816b 0x3b4a0a5c63b198d 0xea41db41518c6a 0x6de1e0830282b7)) (q (w 0x6da0f1c231064d 0x194400441b78c76 0x15a42b589f8844f 0x8fe65180088473) (w 0xa5640c809f1215 0x2d4215ac2f10011 0x2fec5ce42cd8b0a 0x5860b080b485e3)))) (q (q (q (w 0xc0e00b80bd0b15 0x1ae417382e103bd 0xcbe35c89ea8623 0x76a198c5a50c0d) (w 0x221aec47113ba 0x12b40044387942a 0xc8632d8320876f 0x22189c3130011)) (q (w 0x19c400443d38cf6 0x11ce2d280088837 0x22256c65b0b4d 0x19ac00444e38cce) (w 0x12e632d84b88ab3 0x222aec6770011 0x12a400444a5894a 0x12ee32d84ba8953))) (q (q (w 0x22259c4b30011 0xc74004431b8636 0x167e32d87e0863b 0x222d2ca410011) (w 0x2d0c00445a79586 0x199e41080088ca3 0x22335c65b1761 0x1ffc00445978b2e)) (q (w 0x19de5ae80088ce3 0x2f2a33dc69d0011 0x196c5e7467d8cb6 0x1a4653680088cff) (w 0x2234acc330011 0x3184004469d9412 0x1abe60980088d57 0x2235ac7f30011)))))) (q (q (q (q (q (w 0x362400446b79a6a 0x1b066fd80088d7f 0x22361cc9b0011 0x39e400446d5917a) (w 0x1b6670580088daf 0x2236dcb370011 0x164c00445b18b62 0x181e32d86068b27)) (q (w 0x2512029c0530011 0x196c1bd46df8cb6 0x139632d84e486f7 0x22371cabf0011) (w 0x2a3c00443ff87fe 0x176e32d85da8dcb 0x22059c0b30011 0x7d4004454f8a9e))) (q (q (w 0x1bc632d8d1c83eb 0x1852379ca650011 0x17a400446158cb6 0x1bee51180088bd3) (w 0x2237ecb290011 0x8ec004425784ae 0x23e04780088477 0x2d021e6c3cd0011)) (q (w 0x11b4004470d8cb6 0x149e32d852688db 0x222b7c65b0add 0x196c1614711986a) (w 0x180632d86008587 0x222a2c5450011 0x5e400443cb8796 0x68e0d1800882f3)))) (q (q (q (w 0x22195c32b0011 0x15fc00446438c86 0x40e08180088aff 0xada01cc0390011) (w 0x19b400442b78cb6 0x5760ae80088cb7 0x220a8c1510011 0xa5c46940099d6e)) (q (w 0x1c4e2dc86a88cdb 0x4a353c50f0d4d 0x39a2397c2e705c2 0x188c34347338c7a) (w 0x216a311c6b30d62 0x1912343c92f1882 0x12aa0d0c6490342 0xfcc6e546b18c52))) (q (q (w 0x55406e473984b2 0x3ba428c8ae082ab 0x179424686588e77 0x12345e28daa891b) (w 0x2f8c5db448d8c4a 0x196634782628bcb 0x98a39fc68d085d 0x177c37d42638d1a)) (q (w 0x1d26001814e8e8f 0x185c33b85e50759 0x2bf22c7c4730b1e 0xca458745e58c5e) (w 0x38dc1e18293048e 0x1d542378b251336 0xff43d48a570f5e 0x1d666bd81de8cef))))) (q (q (q (q (w 0x20b23afc68f0099 0x8c430047678d1e 0x92c19384e48ee7 0x38f4351477585fe) (w 0x18f459e47839c3e 0x1e2e51588968f0f 0x75a3c6cce7016e 0x75e08280371b22)) (q (w 0x1e4e12b85db0975 0x2861d580a114bd 0x41409b82bb13f9 0x133c35289fc8f2f) (w 0x161c3cfcc6b096a 0x4143cf47a1820a 0x1e7c2f784be8f3f 0x4146c88a35037a))) (q (q (w 0x2d941cf44bf8c76 0x4dc212803f0f0e 0x4146c88a35097e 0x118a25fc7a10c76) (w 0x104c3d0863b03ae 0x1e1e3cb879f037a 0xb3c6508163138d 0x104c31d87fb03ae)) (q (w 0x37d425f802704be 0x20f41b6886f13fe 0x8543c383b909fe 0x218c00188650f3e) (w 0x1e843cb81bd0f26 0x2dc1f044bf820a 0x18ec3cf84a9097e 0x8543cb81bd0f42)))) (q (q (q (w 0x1a2c3528878837b 0x6f427a84a5099e 0x56c4c58434897f 0x26240db47878b12) (w 0x278443c47978b12 0x28d41f480270df6 0x12e43cb8975036e 0x104c03c8073075a)) (q (w 0x21bc2c488650812 0x21d40988003029e 0x100c3b884bf0f0e 0x6f4280810509ea) (w 0x12fc0eb8a96897f 0x262422d41bd837a 0x133c11b41d7816e 0x127225fc45b1312))) (q (q (w 0x13d420184bf016e 0x36c18382bc897f 0x2fc62281f90422 0x100c00181050c7e) (w 0x310c0a5421189ea 0x1c1c10f878114ae 0x11940da8a4506ee 0x95c0db85b1029e)) (q (w 0x257c04c81310236 0x9c26d84f50806 0x6f425f80030422 0x327a15ec589086a) (w 0x162431d81b71596 0x19ac6738a45043e 0x30c26d82bd00de 0x46c21a8211004e))))))) (q (q (q (q (q (q (w 0x13d420185890006 0x30e04c81bd097e 0x237c4708685108d 0x1f542568cb88423) (w 0x291410f84a50926 0xea41d584cf099a 0x9c08d84bf0186 0x2640de85890ae2)) (q (w 0x6de2c484f5036e 0x35e0dc81a701ad 0x32d416789710b35 0x7ac23281a70422) (w 0x136c3d1863108b2 0x35c0da81b712a6 0x15c40378067004e 0x4c42c480030236))) (q (q (w 0x128c04c81bd097e 0x22406184cd09a2 0x2a5c27a8403020a 0x30e0bb88a480cf) (w 0x35e4068803140e 0x95c33580a10c8d 0x237c04e82491186 0x104c1f98495100a)) (q (w 0x11840018ce7093a 0x100c0de85890c76 0x196a050c06709ea 0x13520dbc5271596) (w 0xd9c06b41eb859e 0x6dc10f833703d6 0x104c03c80770142 0x339c1f98495093a)))) (q (q (q (w 0x19c31d84610006 0x46c0de84f50806 0x30c4ad40a18b12 0x32a403c8a348187) (w 0x41427a84030c76 0x1e603380a1004e 0x41403c80730111 0x1e603384f50806)) (q (w 0x133c27a86a50dbd 0x262424484a5095a 0x1e405b858908c2 0x22431d8067082a) (w 0x19e08284f50806 0x12b456584a90759 0x161c32f833d05d6 0x1e601b863b0b9a))) (q (q (w 0x1e8c28d859d1349 0x256c22d895308ca 0x89c04a89fb083e 0x1e425a84bb0756) (w 0xaec2128037025a 0x46c31d85cd03fa 0x311403381bd020a 0x734641814e806f)) (q (w 0xc0828043006e 0x327a01bc067037a 0x1e34673845b090e 0x161c20983ed030a) (w 0x118a021c00b0006 0x1dc0d340798c76 0x11740d4407780da 0x345425a84d10a56))))) (q (q (q (q (w 0x10e00181b90086 0x97c2e380c111bd 0x27ea050c027013a 0x30633289250d0e) (w 0x287c026868d092a 0x1e4c2bf81d10e06 0x46c63584b50976 0x6f403380370086)) (q (w 0x1bc03c40d7820a 0x166c30d880e80f3 0x12c423184650132 0x15c401384db0c76) (w 0x38c231412d886a 0x159c096863b0f5e 0x75c2c380790ac2 0x61466640798826))) (q (q (w 0x46c254807901c7 0x1e4c0de80430006 0x161c2098067020a 0x134347803701ae) (w 0x19c08280370f26 0x16c40f685c6806f 0x13434686ff11d6 0x13bc287866500cf)) (q (w 0x6d401387050326 0x26405b80bf00e2 0x104c1d78003092a 0x18ec6504079809a) (w 0x154c209807901af 0xf9406f8ce680f3 0x6e41f684ff07be 0x1e62c3800300f2)))) (q (q (q (w 0xf842fd865100cd 0x614013852b0c76 0x15842f7806f00ea 0x161c00184a900f2) (w 0x1e4c026868f0826 0x140408281bd0236 0x7742744079806e 0x37c12b81d081bf)) (q (w 0x132096c1b102c6 0x294c4fd41a784ae 0x6440ee81a8836f 0x37c060419184ae) (w 0x30612b868d0322 0x30206fc665085d 0x12d40d384d1092a 0x3066358d150976))) (q (q (w 0x1e7438580df0259 0x31ac34680030182 0x12ec25a81a709a2 0xfcc06140c19a2a) (w 0x9c04a89fb00ce 0x19e0018a3714b6 0x8c439985591b29 0x297c033801708ae)) (q (w 0xc673863b092a 0x28428a876c80cf 0x269459d89370186 0x145c34680950dfe) (w 0x1c1450f819309de 0x1340138a070e06 0x1254222806702ba 0x339c25e8059075e)))))) (q (q (q (q (q (w 0x30412b86650006 0x1e463584b50976 0xfc09b81bd0236 0x22401b8501020a) (w 0xde0828037007e 0x14aa01fc95d11d5 0xeb2033c1b900ee 0x75c204806d1492)) (q (w 0xc9a03bc989016e 0x1fa03cc21b1ba6 0x1c2406981b30336 0x182c15740898dd2) (w 0x1b843dc80890e5a 0x184430787630e1e 0x1314324864b0b5a 0x34fa044c2d307ba))) (q (q (w 0x7bc01480ed0ce6 0xabc0da81b301aa 0x27c438586eb015a 0x2ac42cd80890fb6) (w 0x1c74111408985a6 0xa4076823d0d8e 0x6d40d980d503de 0x27c438586eb055e)) (q (w 0xa616980890f5e 0x96412f83651189 0x1c240d981630bee 0xe44394872d1506) (w 0x1a2c47d4089872a 0x23b412b82bb0143 0x23c40c4818b0e9a 0x4941c983910a96)))) (q (q (q (w 0x58c0d98703143e 0xd9404489b3118a 0xab412c89b3118a 0xdc00e40898112) (w 0x734479401d96ce 0xe4c1c880568183 0x26fc08d8b7a80af 0x2364060886681a7)) (q (w 0x1de44a688f28183 0x11bc0ea8b5281bf 0x15f44798849129a 0x3b61c8838f0ace) (w 0x212412f836d138d 0x62c0c2852b118a 0x23d400188d902c6 0x4962ba8bd0820b))) (q (q (w 0x1942096c8c111d9 0xe542f8860d01da 0x1ddc541800311b2 0xe3c1c888f3129a) (w 0xeb425487108313 0x105c3a6823507c6 0x168c36d82fd0816 0x23d431a847307fe)) (q (w 0x1a3447d812d0312 0x1a520c4c8f711de 0x160c3a688671ce6 0x11bc00188d901da) (w 0x25343ae8a190f46 0x23dc1c7839111e6 0x3b60c483b70346 0x1d3436084170b61))))) (q (q (q (q (w 0x1d74076847307fe 0x3b60c483b70346 0x34e2b3846501a5 0x6cc34a8953163d) (w 0xefc57680990e9a 0x58c43381cd01a6 0x25ec1a68b150ace 0xc46c86370822)) (q (w 0x6241db81a311e6 0x4120c8c0ed11da 0x34c03d88af05a2 0x1a40c288670a56) (w 0x104c2c185a502c6 0x64419583c50e9a 0x68c1db80ed11da 0xc46c88f70312))) (q (q (w 0x34c433407b91e6 0x16940cf816315da 0xd4c2098a3109fe 0xc46c863102b6) (w 0xedc0d1807b11e6 0x3b66e388ae81a7 0x178c403885f015e 0xe441c7816300de)) (q (w 0x236443381cd00f6 0x3b2082c8f30006 0x1cc1ae88070542 0x41436185a50236) (w 0xe441c78867039a 0x1ec479800311b2 0x1ce06988ed0d82 0x160c69e8ab500b5)))) (q (q (q (w 0x68c00880730ace 0x102c54e4073876e 0x34e2a7807b0a8a 0x3b60d183b70eb9) (w 0x14343d2843118d9 0x4cc1ff862f083a 0x34c076874d0656 0xedc0d1807b0a9e)) (q (w 0x15ec0c640d380e6 0x4d436186671536 0xedc0d1874d1532 0x2a6a039c0d300e6) (w 0x34c03981330af2 0x1ea039c3b70346 0x48415040d3910e 0xe3c45780171052))) (q (q (w 0x5742c388ed0722 0x1ec03988ef01a6 0xc46c8867039a 0x1a34477407391e6) (w 0x1afa03dc8fb0c86 0x1a4203dc07b0bb2 0x4d41e640d38d56 0x17a422a8d1a81db)) (q (w 0x54c36d82fd092e 0x8c431d84730b26 0x219c0608248820b 0xe44535815b8132) (w 0x1cc47880030726 0x4a0c4c257118a 0x62405f8a3504d6 0x8c431d85a30db6))))))))) (q (q (q (q (q (q (q (q (w 0x13bc3ac86a68313 0x64c08d831309c6 0x17dc3e18ca71b2a 0x2fc51a825904d6) (w 0xe4c1ca8391071e 0x724403418d8c76 0x2f40c8c8670492 0x6240c68a6b0132)) (q (w 0xe44118810511ea 0x23c400188d90726 0x18ec12b88c500e6 0x15c433418991de) (w 0x97c2fb87c70f36 0x23141ca8391031b 0x64e03988f104ae 0x1d341d6831d0ce1))) (q (q (w 0x168c17e8415080e 0x23d423986db1132 0x18ec0c488af0326 0x23bc34688fb0576) (w 0x32fc328418991da 0x1ec22f85fb1312 0x66e0c481a311da 0xc1c9839102b5)) (q (w 0x95c462807311e2 0x30408d80c282b7 0x1294294850710ce 0x231400183930722) (w 0x68c03988f104ae 0x1d345fd86948183 0x56c0cd8415080e 0x23b415d81a30c6e)))) (q (q (q (w 0x23d2060c1890182 0xe541c880c1031a 0x1cc4788257118a 0x121430686b68183) (w 0x15c3cc8a7f1ade 0x23c412b88c510ce 0x22bc0c481a300e6 0xec08c40c18182)) (q (w 0x1cc05f83c1146a 0xee0c481a311da 0x2a5a0c6c193115d 0x23b40c688f5082a) (w 0x64201dc03b0312 0xe4401d8099016e 0x23c400188d90726 0x23b412b88c500e6))) (q (q (w 0x2adc5098c3a8077 0x56c31d801d0782 0x23b40c480c10076 0x37c3cc403b80f6) (w 0x23c41c8838f00ae 0xec12b88c500e6 0xee433807b11ee 0x23ba02bc88711ed)) (q (w 0x1a3c01d40738d1e 0x3061b68eb480f7 0x46c04c8ab700e5 0xe4c1c880c30492) (w 0x236443381cd0076 0x1d32061c8f30006 0xecc4f280c90126 0x23bc15d801d152e))))) (q (q (q (q (w 0xec345868f11f6 0x30c47885870822 0x11944f288ee8127 0x58c2b38b7b0d1e) (w 0x46c01b834d12f6 0x219c0e6803b0126 0x1044479800311b2 0x24e46280c311e2)) (q (w 0x105c2058ae90abd 0x21245fa8c230aee 0x58c0b488f10b0a 0x217c12488fb11de) (w 0x2bc345868f0236 0x231404988ed0542 0xec1c98391071e 0xc46c8867039a))) (q (q (w 0xb3447b409391e6 0x1df464788ef05a2 0xe3c26580af0d1e 0x2364433803b0722) (w 0x253c4f240c38006 0x30c09640c9803a 0x2bac164870c8187 0x23da06fc03b003a)) (q (w 0x323c16282d11d5a 0x2bc345877d11f6 0xec1c8838f0996 0x4b600188d910ce) (w 0x4b447680df00e5 0x30e01d80930186 0x12c444380b708f5 0x162420a80e708c6)))) (q (q (q (w 0x9ec31a801d0782 0xe441c782a081bf 0xc46c8867039a 0x37c3a640e791e6) (w 0xec03981350266 0x39c47680930546 0x15a049c0c30236 0x12c42e784650786)) (q (w 0x1624568874d0a1e 0x23bc099801d0782 0x236443381cd00f6 0x18ec15188f30006) (w 0xec04984ad04a2 0x734168808880af 0x23cc00188d910ce 0x23dc58280a08113))) (q (q (w 0x23d455b80990112 0x15c039803b095a 0x353202bc0930076 0x131c306821f1d8e) (w 0x27c454188f7090a 0x1df43bb808911f6 0x23b426580af0d16 0x24c47a84ad00ae)) (q (w 0x219c01d8391071e 0x17dc57d864a80af 0x1ddc50c8a830fa6 0x23dc476894d08de) (w 0x23ec47784c70782 0xe441c7868b0d1e 0x18f411888f3072a 0x12b434485cf02a6)))))) (q (q (q (q (q (w 0x15c457803b0bda 0x2265098b8c80e7 0x26405f844d11d9 0xe441c78279146a) (w 0x32e4044814a8127 0x31bc40340898462 0x27c050c09911ee 0x224476844d129a)) (q (w 0x1df434788ef0126 0x23cc01d8391071e 0x22bc31e823110ce 0x22603988f500ae) (w 0x11344a684710141 0x24e1c8838f088e 0x23dc093846f0c95 0xdfc1b583810646))) (q (q (w 0x1854162804118de 0x263c1608807118a 0x221404c809f146a 0x236443381cd072e) (w 0x2243aa807311ea 0x24c3458a190fa6 0x15c45782310c7a 0x1ce01d800311e6)) (q (w 0x73403986030369 0x23cc00188d910ce 0x2243858057115e 0x15c65388ae80e7) (w 0x32e42938a128127 0x1ec0da88ef0132 0x1cc47680930236 0x22bc11880890e16)))) (q (q (q (w 0x219c0e6803b00ae 0xee479800311b2 0x15e05281750365 0x1ce01d811d1b89) (w 0x6c203dc1a30b15 0x258c0d94089970e 0x28622088d28127 0x314c3628373142d)) (q (w 0xd1c1a1811f0d7a 0x374c0fc40c38076 0xeb206fc27b04e2 0x10b419f40e78946) (w 0x37e164827b01be 0x2072086c4a70219 0x1a2c43c40eb81d6 0x8b413285ca825b))) (q (q (w 0x34a0a5c5e10d72 0x4cc1d940d38346 0xeb40818cca82b7 0x8d411341038346) (w 0x1b8c0fc4189878e 0x337c30e867b081e 0x18d423985970206 0x39640d841038312)) (q (w 0x6fa0c4c03b036a 0x8c405a877b058a 0x233404f80170546 0x2404407886f10a2) (w 0x29740dd418d8b0e 0x1df450c870b0f46 0x64e346804c8323 0x11c43f1819103c9))))) (q (q (q (q (w 0x216c40c829502d2 0x1342c388d710f2 0x1a340c681d30b0a 0x161c20c8585009a) (w 0x30446d41918b0a 0x46c19d80030612 0x66e38586d1018e 0x300a0cfc4290b39)) (q (w 0x16642b38c0517fa 0x1ae40cf84650852 0x143c3478664833f 0x67c0d3c51d0b3a) (w 0x231c425819b0f5e 0x1342c3853d0066 0x6440c681d30b0a 0x74c2c381a68067))) (q (q (w 0x19945f68c028337 0x66c2b3868f0aba 0x1614026818d0322 0x1b4c1718da8833f) (w 0x11c460e86b9173a 0x16642cd850f08ca 0x1614026819b033e 0x6440c6801703a6)) (q (w 0xc2406041918066 0x46c001833b100a 0x200c3fd87f9018e 0x31e30181da8183) (w 0x2d43b782c51961 0x31c43180170546 0x3043aa8033002e 0x6443d7870b0da2)))) (q (q (q (w 0x20f20cdc1d3031a 0x1b44060819b018e 0xcc0c887af0e16 0xce0e98017031a) (w 0x176417d8b9b0cd1 0x3a2a060c0470056 0x6c1b580ab0d8e 0x6d40b7817318b2)) (q (w 0x2bcc39d80b50c5a 0x214c422883f0242 0x1d542c2804d107a 0x16743d786f90e16) (w 0x15cc0b040c78076 0xdc4661418d8006 0x5940b380ab0036 0x6d400181610c5a))) (q (q (w 0x218c43f8e2515e6 0x1d54063818d119e 0x1ebc38585850df2 0xc9a00dc03b0b3a) (w 0x3812063c6a9049e 0x9c1b282bf1dd6 0x59635c8099015e 0x59e54b863b18e9)) (q (w 0x10da0c6c3c11875 0x32c28e835f03ce 0xfcc2078a1b0f5a 0x26f41168abb0c42) (w 0x13dc5c68d311b26 0x24ac48381c10a1e 0x9c14180170006 0x337c1d385890882))))))) (q (q (q (q (q (q (w 0x103c3d640cb8d72 0x17046e88c0d0c42 0x337c06585091666 0x362065cb2b0d72) (w 0x3660088c0d0b82 0x16cc1dd8bad0d41 0x1d140bd419197f6 0x142406c87ad0322)) (q (w 0x1ae406f80cb17f6 0x32e59585850b12 0xd043f285df031d 0x4d411580790b96) (w 0x2c35c83c7046a 0x3dc6f5400d801a 0x280203ccbbf06ce 0x1254065842d01ee))) (q (q (w 0x58c0f0899d02da 0x248449580df00f2 0x16242c2800d0506 0xcea006c02710ea) (w 0x153203cc1070202 0xc74372841b0aba 0x19e2065c0790966 0x1a3c48a84af085a)) (q (w 0x1e603c80110196 0x32e4838d2d1271 0x3664ce81cf0b31 0x1b2206fc03b0d8d) (w 0xec1d241018076 0x4d601d8760820f 0x1d8a0bdc03b13f1 0xec387418f8076)))) (q (q (q (w 0x66e01d86bc8323 0x22a20cfc03b18a9 0xec76541a78076 0x6ee01d86128353) (w 0x14ea012c03b0049 0xec20241bd8076 0x70601d828e837f 0xaca0e4c03b0471)) (q (w 0xec01441cf8076 0xee076808e8053 0x582076c4c30099 0x72c1ae41d18006) (w 0x74e115842a8397 0x14a0eac1c70e75 0x18f411940538346 0x45e31b81168347))) (q (q (w 0x6f20ebc6390845 0x7864b6859b0ad6 0x2194470809d0051 0x1aca014c80511ca) (w 0x1bc209863b0bf6 0x2762c384a90aa6 0x15942548c890869 0xa20f2c4130b0e)) (q (w 0x2dc01c880508fa 0x238431d80b51942 0xc473841300b2 0xf9406e402983ca) (w 0x1e344c484ff0102 0x6e4673852b0086 0xc008800b0052 0x161c2b284a90b4a))))) (q (q (q (q (w 0x262426c40298826 0x13fc4db814f0f1a 0x2c2c381b90a56 0x104c66640398022) (w 0x17f442d40438b0e 0x285c14b836d13de 0x1bec0af821f05e6 0x253c1f483eb1596)) (q (w 0x2a4431d83b908b2 0xc04c80bf004e 0x104c06b41eb84ae 0x2dc0f481ea81af) (w 0xdc2d2804301ae 0x12a4014803903ca 0x161c20985610aca 0xa62c386b50006))) (q (q (w 0x1bc209863b12a1 0x27453c85870052 0xa620985870052 0x158201bc78f1b25) (w 0x176c0c580398192 0x10e01484130b0e 0x442c380390585 0x2a5a01cc0290826)) (q (w 0x1d7c01c806f0826 0x922014c0430052 0x4d43dd4039892a 0x91c30780438bae) (w 0x180204ec64b0c92 0x44c4f440b7846a 0x1a2c37e40c98e5e 0x254c0d8816308ee)))) (q (q (q (w 0x35e29e81c70dea 0x11dc345803b0a99 0xee349853d10ea 0x90c2b585690915) (w 0x1e8c1c08599051a 0xf644a9832d0e9e 0xec57981b10112 0x71c06b8149028e)) (q (w 0xc473852510ea 0x26c052847e8077 0x7240c8819b0efe 0x239204dc5690ad6) (w 0x66c36240d7954a 0x230c0e68862828f 0x79604581ae838f 0x156a0f4cdb105f9))) (q (q (w 0x28ec0b041eb88de 0x11c43f4895883df 0x380c0ef421190d2 0x28cc15b8503006e) (w 0x173c43c80030eea 0x21d44ac8f1d0d16 0x21a42c2807b0d72 0x2864162886f0b12)) (q (w 0x1a2c0be40378f46 0x16142c4807b02fb 0x30140754037806e 0x25643fd82ef002e) (w 0x16642cd850f08e2 0x21bc2c48869006e 0x34ac153805e806f 0xe641e880870896)))))) (q (q (q (q (q (w 0x1b143e7872105f2 0x5c40e83470d96 0x217443882a3033a 0x20d4324837f0652) (w 0x3c742e786a909f2 0x1a2c43c838d10ea 0x21a42c2886d00f6 0x27c43aa82850b12)) (q (w 0x295c3d18a190f5e 0x2194437859b0f52 0xe040e8405f8006 0x166c3d7875500be) (w 0x21bc2c480370422 0xa745814037858a 0x92c129864c81d7 0x77e35c8d010f56))) (q (q (w 0x3ac0ef89830259 0xdc2b3858900f6 0x2e7443c40378b0a 0x3ae5da868b0a1e) (w 0x218c10c8db30f21 0x20f42b680eb06da 0x161403d886f10da 0x160417840eb8b12)) (q (w 0x1a2c43c81df9306 0x16242c2807b01d6 0x2ccc27c8bd481d7 0x16142c4807b025a) (w 0x49a075c0eb1a02 0xe041fe832907b6 0x49e3a787a306fe 0x275c3248d291a89)))) (q (q (q (w 0x21bc3a8875314ae 0x65e2568196825b 0x2c0c2b3861f0c52 0x21e4096838100be) (w 0xe3443a89590d16 0x161403d86b901d6 0x3d4437858910d2 0x3d4072887480bf)) (q (w 0x5f201bc03700be 0x161401b807b071a 0x2fec60240378b12 0x94c122405f8b6e) (w 0x171405884ac81cb 0x301427b8bfb0de2 0x16142c4807b0d72 0x71465340b18bb2))) (q (q (w 0x397207ac23101d7 0x75c509412d8462 0x9d46d980f082fb 0x3c6197823104d2) (w 0x161403d80b106f5 0x2f1431140b18b12 0x12b416f80ea838b 0x16142c4807b0462)) (q (w 0x3d616f80f481d7 0xf5435942118b12 0x350c51a86090447 0x16242c286b904da) (w 0x3940be42278462 0x89c072c76f194e 0xc11880eb0422 0x16242c2807b06f6))))) (q (q (q (q (w 0x12b400180e481d7 0x16142c4807b0462 0x284c30c81d681cb 0xc3b78ca70a06) (w 0x162403d8231095a 0x1c5c06d417d8b0a 0x162403d833f1cba 0x3aa06dc21b0b0a)) (q (w 0x440c340b18162 0x2aec190861f180e 0x162403d86b903be 0x97c482833b0b0a) (w 0xcfc10f82ab04b2 0xd1c1c0874f12d6 0xda462d820f0dba 0x222448184c106d6))) (q (q (w 0x231c032800306f6 0x161403d80171056 0x162448080b1004e 0xb4401589068023) (w 0x119477180eb858a 0x443a189d703c2 0x46c08e80730352 0x1941bd88891206)) (q (w 0x5c41588c705ee 0x161403d84df053e 0xdc05185891202 0x39720c3c0b1004e) (w 0x84627c81d78a26 0x1ec1bd8227867e 0x972115c5850b12 0x1aa455d86810bbe)))) (q (q (q (w 0x8ce27c8b9d0d4a 0x152c29b856b0801 0x6a424f830b1676 0x8ac11980110eca) (w 0x287c15284c10dba 0x6c4381870913c6 0xdec44480a3030e 0x231c17b80650006)) (q (w 0x1ec01b84df053e 0x240405880270b0a 0x11940f040118b12 0xb2c16380eb0d96) (w 0x39720c3c8891206 0xdfc10f84c103be 0x1e8c62c8187055e 0x1c1c4a9872b0e9e))) (q (q (w 0xc0328011135a 0x161403d88c706f6 0x240426f829f006e 0x2c400b882b004e) (w 0x30c58740118b12 0x36cc02c811d050a 0x8b44458ef3148a 0xc9c164821f046a)) (q (w 0xdfc1c08343068e 0x20ac4448903006e 0x194008834f002e 0x162448080b1004e) (w 0xb4402f890680b3 0x16244808065058a 0xabc10f832680cb 0x1643a7896b0187)))))))) (q (q (q (q (q (q (w 0x44058802700ca 0x8d4116804880b3 0x442c483270592 0x26f458b829a8093) (w 0xbd46b0859f17a6 0x1ec35c8083053a 0x79c00885890b0a 0x1a92032c0b1002e)) (q (w 0x1946f58adf09f2 0xb2411a822d1116 0x2640018011064e 0x9c2c4805919c2) (w 0x1ec1bd80490162 0x66a008c5890b0a 0x12b45dd404982e2 0x1ec6a981c500b3))) (q (q (w 0xd52032c5850b12 0x194041ccf505f6 0x1a2c060885b1b56 0x2c62c2858900f6) (w 0x1ae460385ff032d 0x3062c2858900f6 0x110a0c3c5eb0db9 0x364060818703be)) (q (w 0x162403d868b1282 0x19433440d98b0a 0x28f44b88dab030e 0x159c2b680d90162) (w 0x162403d81390b32 0x1eac33440658b0a 0x17640238df71b26 0x26c1cd402b8056)))) (q (q (q (w 0x6cc0d880ab023a 0x159c2b680b08137 0x65e055839a81b3 0x2c45e28bdd00b1) (w 0x162403d868b10b6 0xd9202cc02b0b0a 0x58c46b865d15a6 0xfe46ae8aef18ee)) (q (w 0x235a058c68b127a 0x7160b181771832 0x20a0cbc1970365 0x2c403e8197038a) (w 0xac453881901b2 0x1ec3458011006e 0xc0b085850b12 0x47c0398e7c80fb))) (q (q (w 0x59400681b5049a 0x5dc23b80a11832 0x4402b84df02c6 0x1a2c4a0889f006e) (w 0x20e2c2858900f6 0x2054041846b0135 0x1e543df807d113e 0x1ebc3d1870b1432)) (q (w 0x1ec232846b00ca 0x4401b85850b12 0x59400680ca80cb 0x5dc23b80a11832) (w 0xdc2c2858902c6 0x2bc4c9400d8022 0x1c2c03ecae30362 0x3404dc59d0f5e))))) (q (q (q (q (w 0x4401b8941102a 0x16142c4807b0d16 0x362ce87a31432 0xac5fc852909e1) (w 0x7a42ee87b28163 0xebc1f9893d177e 0x59422584491a5a 0x1ae405881c511ae)) (q (w 0xdc0bb81630022 0x61c31386688197 0x32c51e88031832 0x1a2c01b816302ee) (w 0x32e2c2858900f6 0x286400880370136 0x194006859d0f46 0x11bc0b5809a801b))) (q (q (w 0x9c4696885480cb 0xc3c0c38e0502ca 0x58c240836306ca 0x11bc42d87f90136) (w 0x3661fe87a31432 0x306418f82351385 0x24f446885a30b9a 0x37aa0b2c6b9095a)) (q (w 0x9b407241c5977e 0x183401386050c12 0x22cc13382e507de 0x1dac3de8723076a) (w 0x235c039819f0c5a 0xebc0b281c510fe 0x34b408d811f07e6 0x137c0da8ce50896)))) (q (q (q (w 0x162403d868b0d72 0x190400181610b0a 0x28644f8875508de 0x15c3d48a570f46) (w 0x441fe87af0e16 0x39601b817702c6 0xb04170817d01e9 0x26405780270462)) (q (w 0xdc35c809b01ca 0x4423786410b12 0x61c02080f08137 0x2bc60c8365004e) (w 0x58c0bb80e51006 0x19406c809b147a 0x162403d80370d16 0xdc03e80110b0a))) (q (q (w 0xff43d7870b08de 0x352006c00d0022 0x20d2020c3810276 0x72c08d8041059e) (w 0x1ebc2a087550dd6 0x27c3f1859d1436 0x4401b800d08e2 0x312006c00302c2)) (q (w 0x8c41608d6b0e4e 0xb14167811b004e 0x1ae438580ad0386 0x33400181610b12) (w 0x10601b8011013e 0x35406882d500fd 0xed438380450dce 0x1504370875b16da)))))) (q (q (q (q (w 0x166c0f083fb02f6 0x1ebc39b844b03e6 0x11c404f86850efa 0xdc26f84710082) (w 0x147c00181610022 0xdd2020c00d0a46 0x6f40e7874b0402 0x5ea022c11f0ad6)) (q (w 0x11241da83f50eb6 0x166c3d18a190896 0xe041be82d7008a 0x26b40da811f027e) (w 0x147c3aa870b00ae 0x11623786850a46 0xb5c2eb81bb15e9 0xa4c093406585b2))) (q (q (w 0x1941bf864b0c92 0xed44a980050e9e 0x15043ad87b90366 0x7cc2cd817b0322) (w 0x1f6c22584491a5a 0x147c022877d0f5e 0x1922002c46f0a46 0x1df43ed8d2b0376)) (q (w 0x4fc4ad8374808b 0x1c2c1bf83810686 0x6c2022c0450eaa 0x175c0b8864b0e02) (w 0x7fc10180730202 0x1d2c3dc83b5008a 0x7240de81910eb6 0x148c28f856d0ad6)))) (w 0x1405580a508de 0x8b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,193),(2,10962522408214554370479063757878135211033087909902),(3,4427691501835755520039),(4,16711491698),(6,552186240973869602862600028185),(7,98967590600839),(8,122609975541792),(9,98967590600843),(10,98967590600851),(11,14966702233),(13,2486831207897302556640617885380480355736485913),(14,14497276111),(18,8782530966035846037480816169443342),(19,1425454),(20,14698537099),(21,1121528813333438672),(23,128450951049373550557331463),(24,70427603630808318149271692),(25,8228234247457905778832),(26,62871485144761566481203340),(27,122609975164958),(28,63774194625391914270318606),(29,594247792995533446190446354454),(30,579421832443623273013118107680),(31,708176663915698833779585720342),(32,552186240973869602858841874449),(33,36271648855100501573304360),(34,89804983568093629735312061499730327769652164070465561),(35,136905372598445),(36,117571393418083533951418374),(38,14362820694),(41,8670974130621433036914),(43,10551947481160811274251),(44,8892335064456367317020),(45,67103500542408130997485714),(46,517507299247044817684809220232),(47,136905372655792),(48,1121528814138425517),(49,515041091276092816812334497928),(51,8117481728719608438817),(57,15089589791725851959306),(59,64080706283422559432220811),(60,131956093378672),(61,122610177917042),(65,30512036012554117132171691195466142362762718961689),(67,13429720619805338624043),(68,19647258430245742634549270),(71,12550586482),(72,1085490119501545617),(73,19647110820264355939172366),(74,136354073329754),(75,71032620132114319019442344),(78,61146921975065359687923792996582498352),(80,131953140301882),(83,130857051758761),(88,1121528813333438609),(89,995415378846400626),(90,524334),(91,14362402931),(92,1004398935513636999),(96,9187482972384969203869),(97,11142954919635343237134),(99,136903694704809),(100,438283670204604034950469091467),(101,6774921562124140428229703608000528),(103,8228234248009272410280),(105,9003029044096224927858),(107,8633941019883402027051),(109,1004420926149075110),(111,1823976541990764550),(113,999919527356768395),(115,986406530055766216),(116,136905574195435),(117,75263307044329737853214767),(118,963856642323038294),(120,8228216233610494468264),(121,4949452671064026619587861047271456),(123,136901748482199),(124,127242468005662085500534803),(125,104577987061911124087291978),(126,8228180197664971964550),(127,8892389116998751461521),(128,1841990940500246534),(129,129207045898354),(130,616565171999766036633336799346),(131,1805998431794724936),(133,1728659),(134,64987621918987124745617555),(136,121510666248348),(139,1058459723630846086),(140,579423041812259350695613128846),(146,1121516718034354376),(147,560805281397815643465989601895997036052512),(150,102266662412403),(154,1824012830304206920),(158,282282671080314553641247957006),(163,247603725516224686323537100806),(165,1121518917124735145),(166,16175030477),(167,12886147105),(168,8670933598224585375858),(169,15168225455),(170,537328847096122236276697055372),(171,7932807100959110078600),(172,65289927079803932852248712),(173,120410953343123),(174,16174669938),(176,14966849600),(179,579423041812295384441977684106),(182,27808651527870649867649038),(188,1053945128820244594),(195,2039977),(196,1002817873374779577945752330262),(198,74962256325243360109060303),(199,1837523629186318408),(201,14362820729),(202,981886983751221391),(203,3858418221483236265264885407569734608315736090),(204,8892389112049942560913),(205,1751918947952836614),(206,6125535305539773151177804836323362),(208,7464223873909382364845528995692578),(209,1117024664151253127),(211,36573953939340721308172335),(212,14942074387581001416719),(213,990897481473687585),(219,6369290704536166553420337533911066),(221,4021867640762111950892),(222,15052993577442018426905),(223,15052993577442018517068),(224,47688082829932397421023843468236267546),(227,864793389546553377),(228,14315123814493904920648),(231,16617317561419300461217300369379508230),(232,1826880),(233,1121527714022908073),(234,29319661219454987001913369),(235,1121515066954662003),(237,10551893412126692392977),(239,136903627546781),(241,16711639215),(242,8117346603139205333137),(245,4503237213220652761497982344617998),(246,9150639005139001606187),(247,552179288026872631437245464590),(248,8892375601248845799566),(250,102814874386546),(251,91819019944070),(252,94018043199622),(253,98416089710726),(254,124804368777350),(263,14905419600110310195234),(264,75263860487243726192828531),(265,95117554827398),(266,14362239006),(270,579399463257248817460218814496),(272,161631296618535),(273,1062969372652953743),(274,122607359090857),(275,9187482969634243919987),(279,7637758287066455728262),(283,16376307923),(285,136905372377202),(287,1017933926738837618),(292,27506087995559712257204238),(294,827016490425324027076103684110),(296,15168299143),(298,128103306305670),(299,1532018),(305,14362288161),(307,10994736881380184383498),(315,129205167055002),(318,86441553765684210439553055),(319,120958829871277),(320,132506117857449),(321,1080977167783157775),(324,9150422813660022513722),(328,71939794188743398680830158),(335,1004415972641783886),(340,34155991687204313848209440),(346,1121528264315510898),(348,70730388533078430749868174),(349,16711803015),(356,14429937811),(372,6899802945829683224716),(374,7600900817820719300686),(379,981897980947316763),(380,61146921975057198405520127935715278882),(384,1080981568514555993),(385,8228229759251239805071),(386,16711876713),(390,1378164161628233746),(392,8228058602125911007374),(393,12148170866),(395,981896331680506002),(397,12550824050),(398,12013690994),(399,842272097640358027),(402,4787193425973211725244649044156556),(403,16711639206),(405,118211392725106),(408,136355214287062),(409,129758144315435),(410,264946674421302465400494309390),(418,16643940448),(424,64987289796530653948436616),(426,132505111232681),(428,122610177982543),(439,91281500304216125042147366),(443,14508844018487257410486286),(445,136353267212366),(449,1053959970750283865),(450,113256140496911),(451,129758144053362),(452,119310837670039),(453,579421832443217913857987264526),(461,57491443542417847953778846112267059206),(463,1053956124741853319),(472,7084234337974791905344),(474,1468220762355195910),(475,120410953375858),(478,9187478466036361691271),(481,279805884528870633537433624608),(484,132504641470609),(485,14765432946),(487,14508844018487257410519054),(489,136905640812658),(491,14698373267),(504,1058448728246075526),(507,136349643333656),(510,12987016787981637378080),(511,124259511984242),(530,117661637238919),(531,8670992149968147800215),(534,1080982118203474032),(535,136352327729185),(537,131955757572208),(539,7564079388915934544008),(543,136905238446279),(545,1080962878159519856),(551,102815612747915),(553,11585037195888675905562),(557,936862535504150670),(566,120410818887794),(569,15772442738),(571,8855419042361449373723),(581,594245071879327059109264850984),(582,1121528809977520273),(583,73753145957113853959045320),(584,10551803340134145040398),(588,65289410557456870878118033),(592,1441838),(597,134156257919133),(598,15705333875),(600,71939277558301698171453579),(603,117660630016064),(604,981901281160478835),(608,7600923335263932358715),(612,121510733283361),(613,12322780866295170981919),(617,8892402627797499715784),(618,14508844000472858901004305),(622,586850375942205011821372760096),(624,18777536180887004683810397234389057567),(625,134705409581170),(626,12483633267),(629,14966735001),(637,8191340772507042136097),(638,594273482078760312271570026528),(645,8855365002463449587776),(648,8855274878243026100282),(653,136353804386393),(654,131955220938833),(656,117661569540174),(661,12886179873),(666,166029410197518),(667,94904624852840169098043423),(668,1080969475833340048),(673,63171945428472179177283610),(678,136355549724784),(680,9187577546877766918300),(682,4868288394206338693908301862920218),(685,4503237213220062389126429973667854),(686,16712114290),(689,3579078226246335963158),(695,1103501769634365555),(705,8634076146574324023435),(711,1085498367852372082),(712,122610311880877),(714,3407841001077535926276414782881841),(720,23757406307),(721,16711958697),(723,124258908332146),(724,95662813470735),(727,1675405039931916340),(734,282282671080404632231871774751),(735,102815948316811),(739,19646778751849431402987537),(744,109411771653779054783848495),(745,104576031436796394391986205),(754,9187564040476931309774),(755,32342344752912628957028366),(756,8043744285425212391538),(761,13577312604387119996975),(762,130853696299150),(764,986391134678147211),(767,13758734493),(771,16644751475),(785,132505916735669),(790,1441214007528095776),(793,117658214096924),(803,136352327688256),(808,136905037152370),(809,981883686357368922),(811,279803768576604373966018437152),(812,14362239009),(818,16711876722),(820,1121528810447405224),(821,67103426741923787801411699),(822,8855301948774091194429),(823,34155991763780352531103776),(826,999917329071677587),(827,153824247165823129813666153551805991354396),(830,8191336272207493537907),(831,4746633559130934304641483720458355),(834,3579078221848289452046),(836,15571108015),(843,401454),(845,1020099166546597742856454406176),(846,136903694655602),(855,8191345281052122964082),(856,1098991022443438237),(859,16712040562),(863,16712007794),(864,986406527370879090),(865,986406526230118514),(866,14315123789751604543522),(869,15089887040847405711394),(870,117657945956491),(871,136353804386328),(872,3547451),(874,16711909490),(875,16711393394),(876,15772065906),(879,9150666048729750560883),(886,14647165183078376472610),(887,927843781712404495),(888,127556637737075),(889,102815746965618),(891,3449113),(901,3547423),(902,981904029939548275),(905,136905238446247),(906,224308426063958),(908,14429888659),(909,71939720181063231424790694),(911,3350823),(912,3186987),(914,3350827),(917,3481903),(920,3350833),(924,129758143275051),(926,3383611),(927,136352327458849),(928,136904097587353),(931,136903694819442),(932,1245217),(933,3350845),(938,3547457),(939,3187043),(941,3187015),(942,122060220809351),(943,14362820723),(947,117657945661464),(948,80273610948709),(951,1441967),(953,14362730611),(956,3481935),(957,122607359090854),(960,8855491099955487432747),(961,75264192564659253316747360),(962,118210050703507),(964,810742502202212376),(965,864771402066083873),(970,3383643),(982,1080944184179867760),(991,3383659),(1000,1116972981198831736),(1006,3416435),(1013,999917878962077849),(1019,2398328957001978265617),(1050,1228846),(1056,24181431311140196295327758),(1088,837749804301860922),(1089,864771402066083904),(1091,1974494),(1093,927821796849270862),(1095,963869287847886934),(1097,981864992377716826),(1099,80273610948704),(1100,136904365957321),(1102,8634058129426297249996),(1109,34156139369260888915304480),(1113,13578425000094364835885),(1116,14967038105),(1191,14832836817),(1193,3383583),(1196,1080977166776803358),(1197,10551947470165694996502),(1202,837722313356206107),(1204,119311441690777),(1205,3383599),(1206,12986944725439260139551),(1220,116562259992721),(1229,11806425149669892284448),(1233,102816350814342),(1234,16644751456),(1235,1458199),(1236,136352327458880),(1238,10551947470165694996494),(1239,86441775180659589822799886),(1247,8191349782456284356758),(1248,1117024664151253160),(1249,102814673092742),(1250,279803768576604364068803043350),(1251,19647258443765338347929626),(1253,71939277589826895562850446),(1258,963850593868234838),(1259,3514721),(1263,48362825755862776908226697),(1264,36574175444396339576037408),(1265,3416379),(1266,118211460325578),(1267,130855172710569),(1270,29319845722916825407553568),(1272,3547439),(1274,14832853192),(1277,136353804664890),(1278,16644751390),(1281,113262583201825),(1285,29319845736439718850330655),(1289,124808999395466),(1292,3383631),(1294,29319698112943135964528654),(1295,3416411),(1299,24181431293125797785845774),(1302,29319661219454985995280398),(1305,15570878639),(1306,11745443982),(1313,981870487116439579),(1314,14508844000472858901004302),(1322,594283158134581366046397169806),(1323,3481969),(1328,12550619283),(1332,19647258394225192691040270),(1333,71939720181062681064751242),(1335,102816082509958),(1350,136355548913776),(1352,1080959577744744497),(1354,11342651527),(1355,118211393175694),(1361,11141300275),(1368,12987016787981636993041),(1371,118211392749710),(1372,708167596529302768272017711126),(1373,98967590600871),(1383,70730351792736862400528588),(1388,134156526633137),(1393,29319698112917294823981070),(1397,118211594543254),(1400,29319845736440270149648410),(1401,29319698112917294823981078),(1414,1585381974309830688),(1417,16711876821),(1419,15839404232),(1426,111225344855148633803726895),(1429,1925342),(1433,16711876777),(1443,128655746220065),(1447,74961592138866218084401350),(1466,119859653066785),(1469,29319845686869884500394006),(1480,8855419053355559501905),(1481,1071959527463968941),(1484,86446239315251122252668960),(1485,16712007861),(1486,16711876789),(1487,14765629613),(1492,1818670),(1497,130857051168839),(1501,132506319511753),(1503,129205167038618),(1506,14832697501),(1507,15839330461),(1512,136903963279560),(1514,1384598),(1516,1818831),(1524,15235342486),(1527,130857052070023),(1528,1228935),(1531,16712106073),(1533,136903762043084),(1535,122060287959175),(1537,136903761952921),(1538,16712081624),(1539,15772385453),(1540,7674638247921580048399),(1543,1121518367503212697),(1548,12550840474),(1551,7969754636150751019153),(1553,8191340768109532520602),(1556,123616834470152191827386402),(1565,9150666055327558607046),(1567,34155991763778153507848224),(1579,29319808829428677921341469),(1580,11806208973589042167833),(1581,122105197422654854925770786),(1592,1585388571379564576),(1607,1950141105245118478),(1619,1433750),(1628,124259244040358),(1648,113259361722383),(1651,12886081569),(1652,927843788289327131),(1653,1080966175620202523),(1655,927847080649941007),(1664,98967590600734),(1667,97868280176775),(1670,8781668110263102259334),(1682,1818799),(1685,12322906976431257542726),(1686,12322906976431257542670),(1688,129208187142310),(1710,12765628834750780792858),(1719,15772401839),(1723,15771516958),(1731,1171591),(1737,136904768397462),(1738,1458351),(1741,14362239072),(1747,14429864089),(1749,16175038637),(1752,124806650757288),(1758,8670974131172397129884),(1765,129758144315562),(1774,16711819465),(1781,12550766742),(1782,8781668110263102283910),(1785,14429765767),(1787,1121528813333438615),(1788,1004423126850265222),(1796,927840490828922958),(1804,12081004712),(1805,981897975645864011),(1807,98967590600800),(1812,136354072518746),(1813,225322920576877649162462814222),(1819,11806425149670160719904),(1838,102266662338675),(1840,11143157505202449629224),(1841,1121530462466654360),(1861,1000285777286411091199117246489),(1863,136905305702581),(1865,13577312602188029632529),(1877,9187582048275350749270),(1890,10551893420373096783894),(1892,16376357064),(1902,10552217703737335218207),(1908,86441406191725022686732313),(1923,9187564038827797864621),(1924,1121517817948741785),(1934,34155991763780352463994912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1c35488a705f1 0x295c1bf83810686 0x1ebc3d485cf0eaa 0x143c022859b1e3a) (w 0x17d2022c46f0a46 0x2bc0138045058a 0x1a2c35c80050132 0x365418480f8808b)) (q (w 0xb0416283810282 0x1c144a9874f0462 0x73c0cd81b1093e 0x26405780a5004e) (w 0x289c29181c90ad6 0x1940ba804880cb 0x148c0e4875b076a 0x16bc18486628093))) (q (q (w 0x24c01383431b2a 0x31641334065855e 0x9c16382b118b6 0x168403282c50ede) (w 0x34b4016853f0a82 0x1de43a7844b0892 0x1c1c4a987dd0e56 0x2ac08f81b50e06)) (q (w 0x1a2c35c80490002 0xdc008800302c2 0x137c2c2858900f6 0x7243908757026a) (w 0x148c2b581070fbe 0x19a2000c00d0a3e 0x229c0c3848d173a 0x444f87fd107e)))) (q (q (q (w 0x104287868b0ada 0xc0b0800d008a 0x162403d80370022 0x2052000c4df0b0a) (w 0x28643d7870b0106 0x148c0cb80cb0f46 0x58400680450082 0x1ec01b80110006)) (q (w 0x1c2c26f85850b12 0x1e8c3ca8a190f5e 0x229a000c0010b36 0x1a2c000889f180a) (w 0x58400680450a1e 0x1ec01b80110006 0x626f85850b12 0xb602b80730361))) (q (q (w 0x182438c83f10511 0x16430b81990382 0x1ae40158819127a 0x162403d868b0272) (w 0x12600181610b0a 0x964138835b11a5 0x2e7404b861f0c12 0x1244a089391666)) (q (w 0x152400c866107e6 0x287c1cd85471aba 0x1ae4016870313c6 0x1194020850f0d16) (w 0x42c68467037a 0x137c0018161008a 0xdc008800d0a46 0x662c2858900f6))))) (q (q (q (q (w 0x99c1c082b105b9 0xb610482050686 0x2842ec82ef1031 0xb2024ca330ede) (w 0x8400f844d07f2 0xa341ba832d028a 0x128200fc38106fa 0xba010c2c518b6)) (q (w 0x9c1108049075e 0x841bf8287055a 0xd0c1a38143041e 0x1cac3bc874f003e) (w 0x1c1438389530dee 0x1cc08080ab036a 0x5dc0ba817102d6 0x114020868b0032))) (q (q (w 0x1ec01b800302c2 0x4d426f85850b12 0x1c9438f85230a3e 0x119c0de874b0e62) (w 0x6600680110002 0x6444f802b114d 0x34022800108ca 0xdc26f800302c2)) (q (w 0x162403d868b0022 0x148c0dd40018b0a 0xff42cd8b250a3e 0xb4401287af0fb6) (w 0x372a006c46f015e 0x9c1368a350446 0xa142f6861f001a 0x7e11880da8033)))) (q (q (q (w 0x1f6c2258bb30c95 0x2bc16880250efa 0x64256801f004e 0x74444880370d72) (w 0x16142c4807b0002 0x9a00cc01108de 0x13e42e78ca70786 0x194c5ce8b9b0a1e)) (q (w 0x744008846f0032 0x1a2c0008925030e 0x662c2858900f6 0x1894359894f1809) (w 0x37dc2ec8d930ca6 0x61c00c89210056 0x1ec000868b124a 0x842000c5850b12))) (q (q (w 0x1ec1188ca7064e 0x1da200cc5850b12 0x61c00a8013001e 0x77c3418550803f) (w 0x43458937173a 0x862c2858900f6 0x214c01584650d09 0x2fec45585ff0916)) (q (w 0x16ac00880370a1e 0x81c10583a10b5a 0x24741d1839d041a 0x1a2c49b8021003e) (w 0x16142c4807b0002 0x1a142ff8852805b 0x177c340846f075a 0x301435486a51266)))))) (q (q (q (q (q (w 0x6401380af005a 0x7c48e8011006e 0x434589370042 0x62c2858900f6) (w 0x30200fc019002d 0x77c2cd87890ace 0x1a14012881b0f5e 0x1614417846f05a2)) (q (w 0x2bc000881f1066 0x2c5a010c0370022 0xac02f8ddd0c9e 0x9c0c38021106e) (w 0x400f81d10032 0x9345c8844a803f 0x237c0bb88c28043 0x7c45c83f6805b))) (q (q (w 0x42c2858900f6 0x1a2c00c892e8003 0x662c2858900f6 0x87c113401f8002) (w 0x1c1c3958385055e 0x9c345892f1732 0x1ec00888cd003e 0xbe00085850b12)) (q (w 0x61c3c180ff0715 0x203c01585d908ca 0xbc16882cf1256 0x9c1c2868b125e) (w 0x5dc00188e1003e 0xdc2c4807b119a 0x7e2c280011236 0xac03084650715)))) (q (q (q (w 0x387c01382d11256 0x238400f818701e2 0x1ec345892f0006 0xae00085850b12) (w 0x3c449582d1004d 0x24bc015821900be 0x16142c4807b0d16 0x400188e1003e)) (q (w 0x24ac058880e8057 0xc47082d1059e 0x2e4c70f402f8002 0x1ae40178027044a) (w 0xac0b180011832 0x162403d8345003e 0x2fba015c0010b0a 0xc7c1388897095a))) (q (q (w 0x24bc0c38e1f06ca 0x1ae41b1868b0632 0x290c60c858900f6 0x58c2c28001006e) (w 0xabc013402f803e 0x24bc193876f043e 0x6cc383872b0d16 0x162403d802b005e)) (q (w 0x400f8585006e 0x2bc2fa80268057 0xdc35c802b0132 0x1cac06140118022) (w 0x6cc3458707125e 0x1ec0138385005e 0x161400080370b12 0x6400882c5003e))))) (q (q (q (q (w 0x12c0af40018002 0x22e43a480008023 0x43c0f280148003 0x7e2068c228033) (w 0x1d24097801119cd 0x372008c0030372 0x14ac04681b91b0e 0x71c466402b99ce)) (q (w 0x25a4025802a805f 0x53c008800319ce 0x10ec359402b8006 0xac01bc969129e) (w 0x46001814f0022 0x4257818109f5 0x1e2a015c0030a56 0x44000802b01c6))) (q (q (w 0x57a020c0030a56 0x25a41d680510262 0x15f4033840d022a 0x440dc802b0f16) (w 0xc673852b029e 0xeac247402b8082 0x277a020c4b90ade 0x40a022c1590212)) (q (w 0x287c07d40418082 0x2d1c69583f90eee 0x1143c580810082 0x6e424a84f3178a) (w 0x2dd4673852b08ca 0x441d78a030056 0xc0a7813107be 0xc2422980268083)))) (q (q (q (w 0x65403a8da7146a 0xbc01581ab02c6 0x1e2c0a78969087a 0x62017c0030022) (w 0x1b445ea802f0796 0x6e4695877d0d16 0xac5ba852b08ca 0x339c4df83af1406)) (q (w 0x1042838531085e 0xc0a781310002 0x18d45f482908033 0x25a421d8019168e) (w 0x409880410a0e 0x66001802b029e 0x53a017c0010a19 0x1faa01bc003006e))) (q (q (w 0xc01b814f0002 0x25a400e40198032 0xc0a78ce70906 0x1b2c0c740198032) (w 0x1062978498806f 0xeb45e2808d035d 0x19d409581b90082 0xc673810f0002)) (q (w 0x2f12020c0030a56 0x14ac00080b30cfa 0x11600e80030056 0x6ba024c001181d) (w 0x1043c580810372 0xc673852b0022 0xa74192404b808a 0x13c0288013075a))))))) (q (q (q (q (q (q (w 0x6ac0ca80dd01c2 0x1140258113022a 0x14ac673878b0102 0xac00880030372) (w 0x552022c0410032 0x6e40d581af032a 0x645e28ce70a56 0x1e2c040802b0a5e)) (q (w 0x339c29580110082 0xc0a78003008a 0xae08981a48033 0x22c17485bf0f15) (w 0x53c00c80110372 0x1060018ce70a56 0x307a022c3650031 0x60c022404b8262))) (q (q (w 0x11600c80030a56 0x53c0dc83e70095 0x6aa025c00319ce 0x45402583ad0872) (w 0x11403880dd00ba 0x60c0158013009e 0x14ac0a780190372 0x4e020800319ce)) (q (w 0xac00a804f02ad 0x6e4009878b02fe 0x14ac0a780190022 0x4e020800319ce) (w 0xeb400a83150219 0x4ac0878499009e 0x1e2c4b4835102fe 0x1040098081011a)))) (q (q (q (w 0x6e40a7852b19ce 0x4600c80110006 0xe2a009c61d0ca1 0x44e54015870a) (w 0xae212839e8033 0x20b428d868f0ab9 0x43b340418002 0x146c0208bf6808b)) (q (w 0x78c02640418002 0x3b46de404b8002 0x13e000804d177e 0x2640f3843708b5) (w 0x291423285ff1016 0x16ec33783ad09aa 0xc9c2e78681043e 0x9c16886a90d4a))) (q (q (w 0xc46e804d0096 0xc7c4e140518002 0x154028821480af 0x223c02784ad1132) (w 0x42c582bb173a 0x98405182ac80a3 0x275c2cd8475039e 0x266c3a7875312d6)) (q (w 0x2234028811f027e 0x9c16882151222 0xc0400188dd0096 0xaec0278383180a) (w 0x146c5ce888f0b16 0x402085190a1e 0x1acc3148bd080a3 0x2264028856700ab))))) (q (q (q (q (w 0x162c15d804f095a 0x10428c8b9d111e 0x13e000850f0a36 0x402680ed00ad) (w 0x1660c5844e80a3 0x1644ea80f717e1 0x13c5ce80cf0632 0x134287851b018e)) (q (w 0x366c00080410a32 0x10600086590002 0x428786650a35 0x430340418082) (w 0x158c08d808e809f 0x21ac21281f5109a 0x134486804100f6 0x3f202ec04f0002))) (q (q (w 0x1dbc19f8339063a 0x94470c80a7045a 0x435c8331180e 0xdac0ce405f8796) (w 0x9c0db81ed06f2 0x186453893713f6 0x329c6ca831d026d 0x402f80610056)) (q (w 0xf6412180368057 0x2240a4838106d6 0x1cac3a78c590056 0x15ac2b489e30dee) (w 0x1c1c4a98af30ace 0x5dc50587030e0a 0x58449b88a7007e 0x4346809513f6)))) (q (q (q (w 0x13c03d80030082 0x27f2015c05d0242 0x7d442d40378002 0x109434680950ac6) (w 0x1ec01b81210056 0x17402780410002 0x187c13983868057 0x1b640a880531576)) (q (w 0xdfa005c00b0002 0x68c013405386d6 0xffc4a087d1138a 0x1ae4239800b0b1e) (w 0x48443c85871216 0x2e000891910f2 0x189470c89f50c45 0xb1432a83550792))) (q (q (w 0x171c1bb84651032 0x9c0f680af03aa 0xc47586b902ba 0x4842c3890b0016) (w 0x448c804110f2 0x206404c831080bb 0x76c0da83cb0ede 0x9c00d870b0afa)) (q (w 0xff44e2846f0f5e 0x13c020805d1282 0x21e409085871216 0x6e00089190056) (w 0x5e202ec31b1b29 0x1e8c2cc856704fe 0x1740138ee912a6 0x21e42c3890b0016)))))) (q (q (q (q (q (w 0x6c18d80011232 0x2e015804f0082 0xb1404883c90759 0x23743fb81ef1016) (w 0x195c2a689a70002 0x11b46ca8027015e 0x21ac00188dd0082 0xc6c2c3853d053e)) (q (w 0xd2c0158001009a 0x4005800311ba 0x2e005868d009e 0x2c00dc0011349) (w 0x7440ec801a8017 0x9dc013400b8016 0x2c367401b82c6 0x41ac400b8002))) (q (q (w 0x30640c380568057 0x243c2b1863301da 0x14f401588fd0576 0x1a3c026800b0082) (w 0x3aac074402b8002 0x161c0a5804d1e0e 0x6c579404f8002 0x13c48a846f138a)) (q (w 0x23f4005804d0082 0x6e000890f0b0e 0x42ec85e50d51 0x2dc537404f8b0e) (w 0x2714579802702c6 0x12b4027891508de 0x2c02680410036 0x2434487858711fa)))) (q (q (q (w 0x6e000868f0056 0x1446d5811109a5 0x30142ec8b9b111e 0xae00081870d72) (w 0x3a2a027cdeb0099 0x1d54012899b0352 0x16644f687af06e2 0x2134013856d05a2)) (q (w 0xac028804b122a 0x104486858b0576 0xa1410d8911111a 0x4487800b030e) (w 0x33c05b89a28057 0x1340c3802b00b2 0x46c027821b023a 0x4005868f0036))) (q (q (w 0x1b5200dc001096e 0xae000855d1cc6 0x6e00d80418016 0x6e00d80010429) (w 0x102025c5cf0785 0x114001814f0036 0x1dca005c00b0056 0x6e00580170002)) (q (w 0x2702015c9651235 0x1e43d6404189ca 0x3c55d8d0c808b 0xce2007c0010d72) (w 0x13e00d82310626 0x572028c01b0475 0x11440f840578036 0x27ea023c0470bb2))))) (q (q (q (q (w 0x138c56c405f8002 0x36543b78117014e 0x159c2c88e19152a 0x44d280951416) (w 0x13c02b86b90036 0x4026800b002e 0x8bc15c405f80be 0x4146ca8ca70bd2)) (q (w 0x13c02f82bb0012 0x5c00d80010462 0x17e00d807b0016 0x402880470bd1) (w 0x29aa023c01b0012 0x14e40ee830300ee 0x1a8c2d985b50e36 0xf4c36c853301a6))) (q (q (w 0x435c821b0d3a 0x5c00d807b008e 0x300c3a340518016 0x2c36a85ff178a) (w 0x14602885e90036 0x17c000873f0099 0x4028852a80c3 0x6c030800900be)) (q (w 0x5a01bc0370013 0x1dba027c00b009e 0x11c00d8d77056a 0x2403d800b002e) (w 0x26001801b006e 0x5c004801b00b9 0xb843bd40098016 0x8c402b89c11b62)))) (q (q (q (w 0x3e6d8800e806f 0x2c0198037002d 0x1b5201bc04f0012 0x6c00586651e12) (w 0x1c6a01bc009006e 0x8a417380b902a2 0x6c00086b9042e 0x242c3800b002e)) (q (w 0x240058033006e 0x6c2be83ca8067 0x164201bc0090066 0x2400580170afa) (w 0xdc0048587001e 0x15f4356400f8066 0x279c6fc83a70c56 0x13ac3b7815109c6))) (q (q (w 0x1ae454a82811bda 0x400485870036 0x2c00b8229042e 0x1bca000c00f0066) (w 0x7f40fc85a70aae 0x4a4047400f8036 0xc6c2fc8d07001e 0x2400580170036)) (q (w 0x139c2768a1c8013 0x600480008017 0x1a2c46b4009910e 0x2fc08c8a34801f) (w 0x41cf815303fa 0x26401c8b4e802f 0x11841d383ab07e6 0x41e0889d13ca)))))))) (q (q (q (q (q (q (q (w 0xf0419580168037 0xce0088606802f 0xde65384271469 0x10425680011add) (w 0xab414581268073 0x138452b872b0c96 0x254c453846f05a2 0x9f43458a8d0e0e)) (q (w 0xdec01c8027015e 0x240078e29068a 0x11f404c8ae28073 0x143c497881914aa) (w 0x2f401b40478002 0x6842b481ba806f 0x11e43d787db0b32 0x13e1688ae3004a))) (q (q (w 0x2adc54b84151425 0x13c1b4862c80a3 0x24c4a9825b0e9e 0x14404c89ad1c56) (w 0x11c01b802705a2 0x5dc28784ad0bda 0x24bc00e83c10dbe 0x2a3449b88a7124a)) (q (w 0x18ec004868b0c0e 0x329a01bc00f0072 0xe043a789531dba 0x191c01980368073) (w 0x11e2de8834806f 0x46c027c1031272 0xdc41b834b0076 0x1534495892111a6)))) (q (q (q (w 0x13a01dc0091282 0x241c2a6803b0262 0xdc004892111a6 0x13e0008d248077) (w 0x11bc4f08051804e 0x15e46388d7119a 0x17623781270c95 0x17461481bf0e29)) (q (w 0x1d3c316836b06d2 0x1c1c4a9856b14ae 0x5dc4ad8b7b15e6 0x2bc41a405f88de) (w 0x24f4081804d0016 0x11bc02f811b008e 0x24dc453890b125e 0x278434b869a80bf))) (q (q (w 0x1864ad895308de 0xd2c08181311061 0x9c2de899b1252 0x254c3a78061009e) (w 0x17c346804d12b6 0x278441a406180ae 0x11c494406588de 0x18408d810300ca)) (q (w 0x15c02f868d009a 0x83c2b48134808f 0x1a641a4859900c3 0x27844cd847508f2) (w 0xdac1b4804f004e 0x240c3a787a30c5a 0x37c39a40659112 0x14dc0d380ef061a))))) (q (q (q (q (w 0x329c01382d10146 0x8c08d8103120a 0x254c39e89ad12b6 0x11c444890100ca) (w 0x15c02f868d009a 0x15e0008b2a808f 0x246c5c889e11751 0x240008047124a)) (q (w 0x6201dc03b006e 0x4f457980990236 0x5c00d802708ca 0x143c61d84731272) (w 0x1534495801d0782 0x6631d88d308ee 0x12c440180bb1101 0x2784232847d08c2))) (q (q (w 0x30ec2398017004e 0x27ec00e83c10656 0x431d88d7119a 0x9643068386808f) (w 0xdac1b4819d0342 0x1cac3a7862d1336 0xb44383895314ae 0x1960c6801c80bf)) (q (w 0x2ac401c85150139 0x1c1c52b82db08fa 0x282c2b489530f46 0x1ac06486cc8073) (w 0x329c1608a6b00ea 0xe440c80bd146a 0x18ec1188017009a 0xdb442d893d126e)))) (q (q (q (w 0xe64a9874f0c5a 0x7b4168819d1335 0xdac1b48039004e 0x254c395874f0c5a) (w 0xe645389370e0e 0x1b1423c85d50785 0x66c1b583690392 0x48c16880a3138e)) (q (w 0x9c0f684e71416 0x8c55b8ca7009a 0xfc4d7811b0132 0x24dc453892f0072) (w 0xec00c804702ee 0x8e02b8009006e 0xc5c03681ad10a1 0x271c54b816706da))) (q (q (w 0x4f412f84d70132 0x253c10e89291312 0x9c23282d113c2 0xf0419580170036) (w 0x8c346804d003a 0x64023817700ae 0xec31d80370012 0x2ec44940198002)) (q (w 0x11f42588461101a 0x401389e108ca 0x30ec23980171236 0x25400e83c10656) (w 0x2400c89251242 0x5e01d863b006e 0xec200cc63b00c9 0x40c47083fd0262)))))) (q (q (q (q (q (w 0x23944a9804d0f46 0x2d42de827d0d1a 0xdc46d88c311be 0x2400b88e711d6) (w 0x11842a188e08037 0x239409e8099156e 0xf0400c850f08e6 0x405a863b003a)) (q (w 0xb446f80370326 0x2400b88eb1186 0x444d240178036 0x6e00b8019839a) (w 0x23ac00ec01104c5 0x17200bc0170036 0x6e3a780530fa6 0x16a2011c0010d75))) (q (q (w 0x5a40e0849102a6 0x229c497885b0776 0x1a2c303837b126e 0x15c256800f13ea) (w 0x5c2be80170ace 0x181a007c0170992 0xeb201bc0170946 0x2b3c01b867f1776)) (q (w 0x15c2568017029a 0x39a007c00f0002 0x40c2855f003e 0xde280833e803f) (w 0xb4400d896b0559 0x24bc4a081ed015e 0x9c453890b11ae 0x12b4020868b0073)))) (q (q (q (w 0x191c019800f00ae 0x1f440ad8606801f 0x5c01484ad04a2 0x56c0fb403380ae) (w 0xee12880291972 0x3e007868b0065 0x10bc0048d250071 0x2baa019c00100ae)) (q (w 0xa41db803b1426 0xe60008bd88053 0x1b0453540338066 0x9c31e8231146a) (w 0xedc2ad80990dde 0x11bc4fd8001118e 0x231c466800911a6 0xee00b800f00ae))) (q (q (w 0x16c24885670381 0x24cc03c885719d6 0x2bc2ad846f113e 0xb444e3403f8002) (w 0x33a4260890704be 0x8fa01fc03f120a 0x1abc2c181fb03fa 0xfc00083b70afa)) (q (w 0x64c00083b70eba 0x15c00b804f004e 0x2401d8033001e 0x46c0b186c2807f) (w 0xb441bb83cf134a 0x24ac028838504be 0xec004803f1252 0x640078057002e))))) (q (q (q (q (w 0xa601481928033 0xcc00b800f0032 0x156c1db804c8033 0x3c004850b1352) (w 0x33bc46d88e1002e 0x740008019016a 0x3c014801911d6 0x3e00c88eb002e)) (q (w 0xb200bc56b031d 0x6600081630ac2 0x397200ec00103d5 0x4014c66b0b76) (w 0x3c3528b9d0d02 0x3c354868f009a 0x30fc23b8ae28067 0x943ed8e928077))) (q (q (w 0x249c480880f1256 0x2a44670803b112a 0x349401dc51d004e 0xcc28780090b9e) (w 0x14d4012403f8002 0x33842d5804193e2 0x9c548803b0f5e 0x12b401e868912da)) (q (w 0xcc287803f00ae 0x4b2019c0090a3a 0x2f1c336403b973a 0x122c2b4816c807b) (w 0xdfc1ab82410cc2 0x1d3c62c803d06fa 0x187c381895313c6 0x119c235827d050a)))) (q (q (q (w 0x234c22188370506 0xfe5c88477120e 0x9244f186610a6d 0xa0c13e83f90e06) (w 0x11e48388d31272 0xa7425586810051 0x271c04c84c100c6 0x3824482825f079e)) (q (w 0x11bc16888c705ee 0x15c01385df08ca 0x178401d8bff04aa 0x3c0198b9d0092) (w 0x9c02b80470002 0x3c0048b910076 0x1bb43e580868053 0xd1c1a186450077))) (q (q (w 0xf3c01280930fb6 0x4b4013838505a2 0x12470f8831050a 0x23342f085cf173a) (w 0x24ac0158927112a 0xa4480892b08d2 0x963af8009001e 0x18743d18c710d59)) (q (w 0xeb40d9804712a6 0x2e4423780af08ee 0x95460483ce8053 0x1c34482875d04be) (w 0xbfc70487191656 0x315c42586b1011a 0x231c17b80eb17f6 0x177c2328b910052))))))) (q (q (q (q (q (q (w 0x14a434f850f0bc2 0x3c02780270a62 0xec0d040298002 0x295c12d83470686) (w 0xb4438383cf0126 0x24ac41889ad08d2 0x249c480891b0056 0xee1c288cd112a)) (q (w 0x1a4c02780270052 0x3c29880330012 0x11a012c75f004a 0x1662014cb91007e) (w 0x4740e7819b0392 0x2a44a989d712b6 0x24c3a787530146 0x231c44482f71056))) (q (q (w 0x11e4168899b1206 0x94354403388de 0x2a8c1ab403f801e 0x34c401e89e30712) (w 0x9f4116861d0e06 0x234c1d68029008e 0x3c5cd8477120e 0x96c03040299722)) (q (w 0x2bc201ec9c713da 0x1b2c0c7849b0ad2 0xd1c1a1803d06d6 0x222417b882b0066) (w 0x11e41688903118e 0x2e44014846f08ea 0x13c013803b0a1e 0x14a401280090d26)))) (q (q (q (w 0x3c01f85310a5a 0x1433b40258ebe 0x233c43f88d3104a 0x2c4c3354005815e) (w 0x1c1c3bc844b075e 0x1a4c342800504fa 0x4057804909be 0x4fc12f8376800b)) (q (w 0xf0c15482d1001a 0x194c4178921050a 0x144658891123a 0x1245ce8b33015e) (w 0x19bc3658016800b 0x148c28f83470686 0xf0c15482d1050a 0x241c444882b1c12))) (q (q (w 0x2ccc00288ff1206 0x161828049173a 0x187c1f983331c55 0x387c00a884105a2) (w 0x240448d802b1256 0x9c0028385119a 0x165998b9d025a 0x3623b828315c5)) (q (w 0x1cc0ce87cf010d 0x2bc05188891056 0xca414980410dde 0x266c71b85f30b56) (w 0x108400682d10786 0x1c2c52b8ab917f6 0x1ebc3d4875513e2 0x36298850f12da))))) (q (q (q (q (w 0xb44715861d0e71 0xe145fd80151082 0x240448d802b1256 0x13c013800d119a) (w 0x24012875f000a 0x14444634005801e 0x16f40098938802b 0x3494332802717f6)) (q (w 0x4e00089070166 0x282c00bc5670da9 0x4c014c04d004b 0xa405986d48027) (w 0x24a200acb91002a 0x24ac13e85bd00be 0x225449389011236 0x5c2cd4029919a))) (q (q (w 0x1bbc16880410f5e 0x248200bc8cf11a6 0x3433240138026 0x254c0058ec4801b) (w 0x224447f801b015e 0xb44006804d004a 0xa400a80170026 0x14349804f004e)) (q (w 0xc2002c00f0012 0x7c04282c503ce 0xcfc08d842d06ee 0x11bc3c080230b72) (w 0x2bc3a084650a3a 0x27d45e88d25004e 0x2e000800f0bbe 0x16e419f84f503ad)))) (q (q (q (w 0x2bc005855b0046 0x15c0028d25004e 0x2e000800f0012 0x110a006c52d0d51) (w 0xda009c46f00aa 0x2e7c55d40158b86 0x156c01180150b92 0x344fa8bd10026)) (q (w 0x12b42d1800b1736 0x349401380af00ae 0x4004800f000a 0x18a4704400b8ebe) (w 0x2f44009ce8f0d66 0x5625685a313ea 0x54006c5df0019 0x24005875f00ae))) (q (q (w 0x1b52005c005001e 0x1afa00ac00f13ea 0x2c00780150bbe 0x47c0a3400b800a) (w 0xd1c1b5817302de 0x29a41e783770686 0x15c494825f09fa 0x1d041c282d11062)) (q (w 0x249c44a8d25004e 0x3c00480011256 0x2e3af800b119a 0x157435f85df1d91) (w 0x16002800f0016 0x1bc2005c0110cb1 0x42824015875e 0x960008560802f)))))) (q (q (q (q (q (w 0x2ffa013c0010eb9 0x41de40298002 0xc6000866a8057 0x218a000c0010e81) (w 0xce00188c3000a 0x49200ac21f0029 0x137435b40378752 0x21bc43a88690daa)) (q (w 0xeac01b403b90ca 0xf600180d6806f 0x112a008c01113f9 0x7200ac2af002a) (w 0x1bc2ca403f876e 0x6401283cf0aaa 0x220c00f840d03ce 0x239c00e84af007a))) (q (q (w 0xe446d88e119de 0x15c01b83ad13ea 0x660018865001e 0x6400ec2351be5) (w 0x12dc00680010b46 0xc432800f016a 0x237a00cc057095a 0xe446d802d066a)) (q (w 0x33bc00c801f8006 0x2384472850b016a 0xe402b800310ca 0xaa41a38e608033) (w 0x148c0de80070e3e 0x3972003c2d10a3e 0x108400380f30d06 0x11bc4f089f517a2)))) (q (q (q (w 0x1c0254025843e 0x17441d7860f0b92 0x87c012886d1a56 0x28643df881d06de) (w 0x6c000800d12d6 0x27841688879042a 0x21cc237805104be 0x21c4434887510de)) (q (w 0xcc00c800510ba 0xe402b8003095a 0x7c01f804c800f 0x23942858cef145a) (w 0x1447388db11c2 0x1c01c80570006 0xec43c400580a2 0x21d4437846f13c2))) (q (q (w 0x144002886510d2 0x1601c8003000e 0x1e001800f0022 0x14ac36b800b0009) (w 0x240018005000e 0x12003c361000b 0x9bc002400f86ca 0x6622780048023)) (q (w 0x1200dc2c90009 0x1e14002401f85da 0xb65308004804b 0x12019c2570009) (w 0xc9c002403b83a6 0xfe07b8004807b 0x12023c3d70009 0x22cc107400580b2))))) (q (q (q (q (w 0x286400a40498f76 0xaa43a785cf12d6 0x220a00ac2d11336 0x143c02380050052) (w 0x1ebc69683fd11be 0x12e00188e50efa 0xb400c801d1105 0x12c38581b302c6)) (q (w 0x61c323401d8006 0x238428584b7003a 0x7600188db19de 0xff428787130079) (w 0x12e5cf802a805b 0x1401b89f5112e 0x8da026ce8f1c3e 0x5e00b80310ade))) (q (q (w 0x84c01f8011000d 0x5c3868027005e 0x13470d84cb075e 0xb44948e8f1c3e) (w 0x3401d877d0f5e 0x14400d8023095a 0x323c08d8ec4804f 0xb4405780270e16)) (q (w 0x4c015402780a2 0x1401b89f51116 0x8c21f80168057 0x16642b380128063) (w 0xc4009c50f17f6 0x10400d87af0056 0x12b4006803b05a2 0x6e48180510046)))) (q (q (q (w 0xd2015c0470055 0x212c0f3856d161a 0x64034801f002e 0x240400180291116) (w 0x2404000801311fe 0x8c01d800d0056 0xba009c057095a 0x4cc08580250b86)) (q (w 0x37c08e81888033 0x266c19483470092 0x1d543858a570c5a 0x6400987af0f52) (w 0x28c054802b11fe 0x20ac00d809919c2 0x9c48188891202 0x1a4c00e8001001a))) (q (q (w 0x14401184ad0076 0x1043d7400180ae 0x1a3c4878911005a 0x429082d1015e) (w 0x14402b801d0046 0x91c1ed80428003 0x17cc32584c50c1e 0x1f6c00a859d0b36)) (q (w 0x24bc020846f0f5e 0x2bc345893d126e 0x74000837b05a2 0x112000c05700a2) (w 0x1401b89f50096 0x2fea009ce8f0886 0x215c00b8bc5173e 0x1e7401085d3075e))))))))) (q (q (q (w 0x248449c89070efa 0x1acc14c800e802b 0x215c0d98bc502c6 0x248400a85e70e16) (w 0x241c00c800d0026 0xec74784431272 0x15c21984ad0046 0x449580510506)) (q (w 0xba000c001151a 0x14003856f007e 0x170c0fb80110d46 0xf468082350b72) (w 0x61c01180191d1e 0x25644f08879042a 0xc432805710de 0x24028800110ea))) (w 0x19800b0072 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h79 h91 h92 h94 h95 h97 h112 h114 h115 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3900,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z887 18),Z1875,Z2742⟩,⟨⟨Z275,Z3986,Z275,Z275⟩,Z1072,Z2040,(R u126 Z3003 126)⟩,⟨⟨(R u65 Z443 65),(R Z4105 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1231,Z2211,Z3460⟩,⟨Z651,(R (R Z1631 u31 31) u64 64),(R u126 Z2375 126),Z3697⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3921,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z939 u27 27) u51 51),Z1905,Z2789⟩,⟨⟨Z310,Z4010,Z310,Z310⟩,(R Z1126 u94 94),Z2088,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z519,Z4129,Z519,Z519⟩,Z1286,Z2240,Z3517⟩,⟨Z695,(R u34 Z1724 34),(R Z2511 u51 51),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),(R u98 Z1950 98),Z2859⟩,⟨⟨Z345,Z4032,Z345,Z345⟩,(R Z1180 u95 95),(R u34 Z2122 34),Z3319⟩,⟨⟨Z581,Z4163,Z581,Z581⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2285,Z3594⟩,⟨Z781,(R u115 Z1789 115),(R u115 Z2636 115),Z3803⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3963 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1039,Z2009,(R u59 Z2928 59)⟩,⟨⟨Z403,(R Z4070 u112 112),Z403,Z403⟩,Z1211,(R u59 Z2173 59),Z3380⟩,⟨(R Z617 u92 92),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2326 u125 125),Z3639⟩,⟨Z817,(R u98 Z1827 98),(R u115 Z2682 115),Z3850⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3906,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z894 18),Z1882,(R Z2750 u125 125)⟩,⟨⟨Z282,Z3993,Z282,Z282⟩,(R u18 Z1082 18),Z2047,(R Z3015 u114 114)⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,(R Z2220 u123 123),Z3465⟩,⟨Z663,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 Z2425 127),Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3926,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 Z950 115),(R u34 Z1912 34),(R u126 Z2799 126)⟩,⟨⟨Z317,Z4014,Z317,Z317⟩,(R Z1150 u31 31),Z2096,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u91 Z541 91),(R Z4136 u112 112),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u18 Z1299 18),Z2252,Z3538⟩,⟨(R Z720 u94 94),(R u98 Z1736 98),(R u34 (R u18 Z2551 18) 34),Z3761⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3947,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z986 18),(R (R Z1982 u47 47) u55 55),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z351 u79 79),Z4054,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1186,(R u34 Z2135 34),Z3327⟩,⟨Z590,Z1412,(R (R Z2300 u47 47) u61 61),Z3603⟩,⟨Z785,(R Z1794 u97 97),(R (R u115 Z2644 115) u123 123),Z3809⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3969 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1051,Z2014,Z2948⟩,⟨⟨(R u1 Z408 1),Z4076,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,(R u59 Z2184 59),Z3397⟩,⟨Z621,Z1501,Z2330,Z3649⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1837 98),Z2693,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3910,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z901 82),Z1892,Z2757⟩,⟨⟨Z293,Z3997,Z293,Z293⟩,(R u18 Z1093 18),(R Z2059 u112 112),(R u59 (R (R Z3042 u27 27) u51 51) 59)⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,(R u91 Z1264 91),Z2224,Z3491⟩,⟨(R Z667 u79 79),(R u34 (R u1 Z1666 1) 34),Z2450,Z3726⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3931 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u115 (R u91 Z961 91) 115),(R u98 Z1932 98),(R u127 Z2840 127)⟩,⟨⟨Z322,Z4022,Z322,Z322⟩,(R (R Z1155 u31 31) u55 55),Z2106,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u91 Z548 91),Z4143,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u82 Z1323 82),Z2259,Z3551⟩,⟨(R (R Z747 u31 31) u47 47),Z1764,(R u115 Z2621 115),Z3765⟩⟩,⟨⟨⟨Z185,(R Z3952 u112 112),Z185,Z185⟩,(R u82 Z1008 82),Z1993,(R Z2906 u128 128)⟩,⟨⟨Z375,Z4060,Z375,Z375⟩,Z1191,(R u98 Z2152 98),Z3339⟩,⟨Z598,Z1455,Z2306,Z3617⟩,⟨Z791,(R u34 Z1802 34),Z2664,Z3823⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3973 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,Z2020,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4083,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1222,Z2197,Z3424⟩,⟨Z631,Z1512,Z2344,Z3668⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,(R (R Z2721 u55 55) u61 61),Z3868⟩⟩⟩,⟨⟨⟨⟨Z88,Z3916,Z88,Z88⟩,(R u82 Z907 82),(R Z1899 u97 97),Z2782⟩,⟨⟨Z300,Z4003,Z300,Z300⟩,(R u82 Z1109 82),Z2068,(R u59 Z3081 59)⟩,⟨⟨(R Z510 u66 66),Z4122,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u91 Z1273 91),Z2230,Z3498⟩,⟨Z679,(R u34 Z1719 34),(R (R Z2458 u47 47) u64 64),Z3738⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3937,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z971 18),(R u98 Z1942 98),(R u127 Z2847 127)⟩,⟨⟨Z332,Z4026,Z332,Z332⟩,Z1162,(R Z2115 u97 97),(R u127 Z3260 127)⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R Z2271 u112 112),Z3582⟩,⟨Z777,(R u115 Z1778 115),(R u115 Z2627 115),Z3794⟩⟩,⟨⟨⟨Z194,Z3958,Z194,Z194⟩,Z1023,Z2005,(R Z2911 u128 128)⟩,⟨⟨Z396,Z4065,Z396,Z396⟩,Z1200,(R u98 Z2160 98),Z3352⟩,⟨Z613,(R (R Z1471 u31 31) u61 61),Z2320,Z3632⟩,⟨Z796,(R u34 Z1812 34),(R u115 Z2678 115),Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3979 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1065,Z2028,Z2994⟩,⟨⟨Z429,Z4097,Z429,Z429⟩,Z1226,Z2203,Z3439⟩,⟨Z637,Z1617,(R u126 Z2363 126),Z3684⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,Z2729,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3902,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z890 18),Z1877,Z2745⟩,⟨⟨Z276,Z3988,Z276,Z276⟩,Z1074,Z2041,(R u126 Z3004 126)⟩,⟨⟨(R u65 Z446 65),Z4106,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1232,Z2214,Z3462⟩,⟨Z652,(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z2377 u112 112),Z3703⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3922,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z941 u27 27) u51 51),(R u34 Z1906 34),(R u126 Z2793 126)⟩,⟨⟨Z314,Z4011,Z314,Z314⟩,Z1129,Z2091,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z525,Z4130,Z525,Z525⟩,Z1288,Z2241,Z3524⟩,⟨Z701,(R u34 Z1726 34),(R Z2512 u51 51),Z3758⟩⟩,⟨⟨⟨Z139,Z3943,Z139,Z139⟩,(R u18 Z982 18),Z1955,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z347 u79 79),Z4050,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1181 u95 95),(R u34 Z2125 34),Z3321⟩,⟨⟨Z585,Z4165,Z585,Z585⟩,Z1406,Z2294,Z3595⟩,⟨Z782,Z1790,(R u115 Z2639 115),Z3805⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3965 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1043,Z2010,(R Z2937 u61 61)⟩,⟨⟨Z404,Z4071,Z404,Z404⟩,Z1212,(R u59 Z2178 59),Z3382⟩,⟨Z618,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2327 u125 125),Z3641⟩,⟨Z820,(R u98 Z1828 98),(R u115 Z2683 115),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3907,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z896 18),Z1886,(R Z2752 u125 125)⟩,⟨⟨Z287,Z3994,Z287,Z287⟩,(R u18 Z1083 18),Z2053,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1254,(R Z2221 u123 123),Z3467⟩,⟨Z664,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2430 u79 79) u112 112),Z3721⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z951 91),(R u34 Z1918 34),(R Z2802 u114 114)⟩,⟨⟨Z318,Z4018,Z318,Z318⟩,(R (R Z1151 u31 31) u55 55),Z2100,(R u126 Z3220 126)⟩,⟨⟨Z542,(R Z4137 u112 112),Z542,Z542⟩,(R u18 Z1302 18),Z2253,Z3540⟩,⟨(R Z721 u94 94),(R u98 Z1739 98),(R u34 (R u18 Z2557 18) 34),Z3762⟩⟩,⟨⟨⟨Z172,Z3949,Z172,Z172⟩,(R u82 Z997 82),(R (R Z1983 u47 47) u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z352 u79 79),Z4055,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1187,(R u98 Z2145 98),Z3328⟩,⟨Z591,Z1413,(R (R Z2302 u47 47) u61 61),Z3604⟩,⟨Z786,Z1799,(R (R u115 Z2645 115) u123 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3970 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1052,Z2016,Z2958⟩,⟨⟨(R u1 Z411 1),Z4077,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1216,(R u59 Z2186 59),Z3399⟩,⟨Z622,Z1502,Z2331,Z3651⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1838 98),(R Z2699 u114 114),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3913,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z902 82),Z1893,(R Z2778 u62 62)⟩,⟨⟨(R Z296 u66 66),Z3998,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),(R Z2063 u112 112),Z3071⟩,⟨⟨Z497,Z4119,Z497,Z497⟩,(R u91 Z1265 91),Z2227,Z3493⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1668 1) 34),Z2453,Z3729⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3932,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u115 Z962 115),(R u98 Z1936 98),(R u127 Z2841 127)⟩,⟨⟨Z323,Z4023,Z323,Z323⟩,Z1156,Z2109,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u91 Z554 91),Z4145,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u82 Z1334 82),Z2265,Z3553⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1769 u51 51),(R u115 Z2623 115),Z3773⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3953,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),Z1995,(R Z2907 u128 128)⟩,⟨⟨Z377,Z4061,Z377,Z377⟩,Z1192,(R u98 Z2154 98),Z3341⟩,⟨Z604,(R Z1468 u31 31),Z2309,Z3618⟩,⟨Z792,(R u34 Z1803 34),Z2665,Z3826⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3976 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1059,Z2021,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),(R Z4085 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1223,Z2198,Z3427⟩,⟨Z632,Z1514,(R Z2354 u62 62),Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R Z2722 u55 55) u61 61),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3918,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z910 82),(R Z1900 u97 97),Z2783⟩,⟨⟨Z302,Z4007,Z302,Z302⟩,(R u82 Z1114 82),Z2070,Z3091⟩,⟨⟨Z512,(R Z4124 u112 112),Z512,Z512⟩,(R u91 Z1274 91),Z2233,Z3500⟩,⟨Z680,(R u34 Z1720 34),(R (R Z2459 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3938,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z972 18),(R u98 Z1943 98),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z333,Z4029,Z333,Z333⟩,Z1167,(R Z2116 u97 97),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z573,Z4159,Z573,Z573⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z2275 u112 112),Z3585⟩,⟨Z778,(R u115 Z1780 115),(R u115 Z2630 115),Z3799⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3959,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1025,Z2006,Z2912⟩,⟨⟨Z400,Z4067,Z400,Z400⟩,Z1202,(R u98 Z2163 98),Z3355⟩,⟨(R Z614 u92 92),(R (R Z1473 u31 31) u61 61),(R Z2323 u125 125),Z3633⟩,⟨Z797,(R u34 Z1813 34),(R u115 Z2679 115),Z3832⟩⟩,⟨⟨⟨Z244,Z3981,Z244,Z244⟩,Z1069,Z2029,Z2995⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,Z2205,Z3446⟩,⟨Z638,(R (R Z1628 u31 31) u64 64),Z2364,Z3686⟩,⟨(R u82 (R u65 Z864 65) 82),Z1867,Z2730,(R Z3897 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3903,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z891 18),Z1880,(R Z2747 u125 125)⟩,⟨⟨Z277,Z3989,Z277,Z277⟩,Z1076,Z2043,Z3007⟩,⟨⟨(R u65 Z447 65),Z4109,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1233,(R Z2217 u123 123),Z3463⟩,⟨Z653,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u127 Z2420 127),Z3706⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3924,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z948 91),(R u34 Z1910 34),(R u126 Z2794 126)⟩,⟨⟨Z315,Z4012,Z315,Z315⟩,Z1132,Z2093,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z530,Z4131,Z530,Z530⟩,(R u18 Z1290 18),Z2242,Z3525⟩,⟨(R Z718 u94 94),(R u34 (R Z1729 u2 2) 34),(R u115 Z2525 115),Z3759⟩⟩,⟨⟨⟨Z146,Z3945,Z146,Z146⟩,(R u18 Z984 18),Z1958,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z348 u79 79),Z4051,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1182,(R u34 Z2128 34),Z3323⟩,⟨Z586,Z1407,(R (R Z2297 u47 47) u61 61),Z3596⟩,⟨Z783,(R u115 Z1791 115),(R (R u115 Z2641 115) u123 123),Z3806⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3966 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1044,Z2011,Z2946⟩,⟨⟨Z405,Z4074,Z405,Z405⟩,Z1213,Z2179,Z3385⟩,⟨Z619,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2328 u125 125),Z3642⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1829 98),Z2690,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z898 18),Z1887,Z2753⟩,⟨⟨Z288,Z3995,Z288,Z288⟩,(R u18 Z1087 18),Z2056,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,(R Z1259 u27 27),(R Z2222 u123 123),Z3488⟩,⟨(R Z665 u79 79),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2446,Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3929,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u115 (R u91 Z952 91) 115),(R u34 Z1922 34),(R u127 Z2834 127)⟩,⟨⟨Z319,Z4019,Z319,Z319⟩,(R (R Z1153 u31 31) u55 55),Z2102,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u91 Z546 91),(R Z4138 u112 112),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u18 Z1305 18),Z2257,Z3542⟩,⟨(R Z722 u94 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u34 (R u18 Z2560 18) 34),Z3763⟩⟩,⟨⟨⟨Z173,Z3950,Z173,Z173⟩,(R u82 Z999 82),(R (R Z1984 u47 47) u55 55),Z2898⟩,⟨⟨Z353,(R Z4056 u112 112),Z353,Z353⟩,Z1189,(R u98 Z2148 98),Z3335⟩,⟨Z595,(R Z1418 u27 27),Z2303,Z3613⟩,⟨Z787,(R u34 Z1800 34),(R (R u115 Z2646 115) u123 123),Z3816⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3971 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,Z2017,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4079,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1217,(R u59 Z2190 59),Z3405⟩,⟨Z628,Z1503,Z2333,Z3661⟩,⟨Z830,(R u98 Z1839 98),Z2700,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z903 82),Z1894,(R Z2779 u62 62)⟩,⟨⟨(R Z298 u66 66),(R Z3999 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),Z2064,(R u59 Z3079 59)⟩,⟨⟨Z498,Z4120,Z498,Z498⟩,Z1267,Z2228,Z3495⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2456 u47 47) u64 64),Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3935,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u115 (R u91 Z963 91) 115),(R u98 Z1937 98),(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨Z329,Z4024,Z329,Z329⟩,Z1158,(R Z2112 u97 97),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨(R u91 Z558 91),Z4147,(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R Z1337 u92 92) u94 94),Z2269,Z3560⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1770 u51 51),(R u115 Z2624 115),Z3774⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3956,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1012 82),Z1997,(R Z2909 u128 128)⟩,⟨⟨Z378,Z4062,Z378,Z378⟩,Z1196,(R u98 Z2157 98),Z3345⟩,⟨Z606,(R (R Z1469 u31 31) u61 61),Z2311,Z3619⟩,⟨Z793,(R u34 Z1810 34),Z2666,Z3829⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3977 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1063,Z2025,(R Z2991 u62 62)⟩,⟨⟨(R u1 Z424 1),Z4093,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1224,Z2200,Z3432⟩,⟨Z633,(R Z1525 u62 62),(R u126 Z2361 126),Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,(R (R Z2724 u55 55) u61 61),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3919 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1901 u97 97),(R u126 Z2787 126)⟩,⟨⟨Z308,Z4008,Z308,Z308⟩,(R u82 Z1115 82),Z2077,(R Z3097 u64 64)⟩,⟨⟨Z513,Z4125,Z513,Z513⟩,(R u91 Z1277 91),Z2235,Z3505⟩,⟨Z681,(R u34 Z1721 34),(R (R Z2460 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3940 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z973 18),(R u98 Z1944 98),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z336,Z4030,Z336,Z336⟩,(R Z1177 u95 95),Z2117,Z3317⟩,⟨⟨Z574,Z4160,Z574,Z574⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2276,Z3589⟩,⟨Z779,Z1781,(R u115 Z2632 115),Z3800⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3961 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1037,Z2007,(R u59 Z2926 59)⟩,⟨⟨Z401,Z4068,Z401,Z401⟩,Z1205,Z2166,Z3357⟩,⟨(R Z615 u92 92),Z1490,Z2324,Z3635⟩,⟨Z814,(R u34 Z1814 34),(R u115 Z2680 115),Z3835⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3982,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1070,Z2031,(R u126 Z2997 126)⟩,⟨⟨(R u65 Z437 65),Z4103,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1228,Z2207,Z3452⟩,⟨Z643,(R (R Z1629 u31 31) u64 64),(R u126 Z2365 126),Z3688⟩,⟨(R u82 (R u65 Z866 65) 82),Z1868,Z2733,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3904,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z893 18),Z1881,(R Z2748 u125 125)⟩,⟨⟨Z281,Z3991,Z281,Z281⟩,(R u18 Z1081 18),Z2044,(R u126 Z3010 126)⟩,⟨⟨(R u65 Z449 65),Z4110,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1234,(R Z2219 u123 123),Z3464⟩,⟨Z654,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u127 Z2422 127),Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3925,(R u1 Z101 1),(R u1 Z101 1)⟩,Z949,(R u34 Z1911 34),Z2795⟩,⟨⟨Z316,Z4013,Z316,Z316⟩,Z1141,Z2094,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨(R Z536 u27 27),(R Z4133 u112 112),(R Z536 u27 27),(R Z536 u27 27)⟩,(R u18 Z1293 18),Z2247,Z3536⟩,⟨Z719,(R u98 Z1735 98),(R (R Z2539 u97 97) u114 114),Z3760⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3946,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z985 18),(R (R Z1979 u47 47) u55 55),(R Z2882 u55 55)⟩,⟨⟨(R Z350 u79 79),Z4053,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1184,(R u34 Z2132 34),Z3325⟩,⟨Z588,Z1411,(R (R Z2299 u47 47) u61 61),Z3602⟩,⟨Z784,(R u115 Z1792 115),(R (R u115 Z2642 115) u123 123),Z3808⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3967 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1048,Z2013,Z2947⟩,⟨⟨Z406,Z4075,Z406,Z406⟩,Z1214,(R u59 Z2180 59),Z3395⟩,⟨Z620,(R (R Z1499 u95 95) u125 125),Z2329,Z3644⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1836 98),Z2691,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3909 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R Z900 u2 2) 18),Z1888,Z2756⟩,⟨⟨Z289,Z3996,Z289,Z289⟩,(R u18 Z1088 18),(R Z2058 u112 112),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z486,(R Z4115 u112 112),Z486,Z486⟩,(R u91 Z1262 91),Z2223,Z3489⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1663 1) 34),Z2448,Z3725⟩⟩,⟨⟨⟨Z113,Z3930,Z113,Z113⟩,(R u91 Z960 91),(R u34 Z1923 34),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z320,Z4020,Z320,Z320⟩,(R (R Z1154 u31 31) u55 55),Z2103,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z547,(R Z4139 u112 112),Z547,Z547⟩,(R u82 Z1322 82),Z2258,Z3543⟩,⟨(R Z723 u94 94),Z1746,(R u34 (R u18 Z2561 18) 34),Z3764⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,(R u82 Z1000 82),Z1989,Z2901⟩,⟨⟨Z374,Z4057,Z374,Z374⟩,Z1190,(R u98 Z2151 98),Z3337⟩,⟨Z596,Z1447,Z2304,Z3614⟩,⟨Z790,(R u34 Z1801 34),Z2647,Z3817⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3972 u79 79) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,Z2019,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4081,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1218,(R Z2192 u47 47),Z3422⟩,⟨Z630,Z1506,Z2342,Z3665⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),Z2710,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3915,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z906 82),Z1898,(R u126 Z2781 126)⟩,⟨⟨(R Z299 u66 66),(R Z4000 u112 112),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1108 82),Z2065,(R u59 Z3080 59)⟩,⟨⟨(R Z509 u66 66),Z4121,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1268,Z2229,Z3496⟩,⟨Z671,(R u34 Z1714 34),(R Z2457 u47 47),Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3936,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R u98 Z1938 98),(R u127 Z2846 127)⟩,⟨⟨Z330,(R Z4025 u112 112),Z330,Z330⟩,Z1161,(R Z2114 u97 97),(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4149,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u91 Z1381 91),(R Z2270 u112 112),Z3581⟩,⟨(R (R Z750 u31 31) u47 47),Z1777,(R u115 Z2626 115),Z3793⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3957,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1021 u92 92),Z2002,(R Z2910 u128 128)⟩,⟨⟨Z387,Z4063,Z387,Z387⟩,Z1197,(R u98 Z2158 98),Z3351⟩,⟨(R Z612 u92 92),(R (R Z1470 u31 31) u61 61),Z2315,Z3620⟩,⟨Z795,(R u34 Z1811 34),(R Z2671 u51 51),Z3830⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3978 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1064,Z2026,(R u126 Z2992 126)⟩,⟨⟨(R u1 Z426 1),Z4095,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1225,Z2201,Z3434⟩,⟨Z634,Z1606,Z2362,Z3682⟩,⟨(R u82 (R u65 Z859 65) 82),Z1855,(R (R Z2726 u55 55) u61 61),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3920,(R u1 Z91 1),(R u1 Z91 1)⟩,Z917,(R Z1903 u97 97),(R u126 Z2788 126)⟩,⟨⟨Z309,Z4009,Z309,Z309⟩,(R u82 Z1121 82),Z2083,Z3111⟩,⟨⟨Z517,Z4128,Z517,Z517⟩,Z1280,Z2236,Z3506⟩,⟨Z694,(R u34 Z1723 34),Z2488,Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3941,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z974 18),(R u98 Z1948 98),(R u127 Z2852 127)⟩,⟨⟨Z342,Z4031,Z342,Z342⟩,(R Z1179 u95 95),(R u34 Z2119 34),Z3318⟩,⟨⟨Z575,Z4162,Z575,Z575⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2281,Z3591⟩,⟨Z780,(R u115 Z1782 115),(R u115 Z2633 115),Z3801⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3962 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1038,Z2008,(R u59 Z2927 59)⟩,⟨⟨Z402,Z4069,Z402,Z402⟩,Z1210,Z2170,Z3378⟩,⟨(R Z616 u92 92),(R (R Z1494 u94 94) u95 95),(R Z2325 u125 125),Z3637⟩,⟨Z815,(R u98 Z1826 98),(R u115 Z2681 115),Z3847⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3985,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1071,Z2034,(R u126 Z2998 126)⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1230,Z2209,Z3456⟩,⟨Z650,(R (R Z1630 u31 31) u64 64),(R u126 Z2374 126),Z3690⟩,⟨(R u18 Z886 18),Z1874,Z2736,Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
