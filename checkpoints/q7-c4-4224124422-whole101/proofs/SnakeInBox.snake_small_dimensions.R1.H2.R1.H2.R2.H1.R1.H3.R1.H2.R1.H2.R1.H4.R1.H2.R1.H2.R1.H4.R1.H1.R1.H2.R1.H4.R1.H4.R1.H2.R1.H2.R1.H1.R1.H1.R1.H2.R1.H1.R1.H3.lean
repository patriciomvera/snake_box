import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106114751733905) (lf 6376054815) (lf 3309929)) (node (lf 5570453523) (lf 33539064422427) (lf 1062978719843958954) (lf 10940039198)) (node (lf 87421711769739) (lf 126458200121478) (lf 2039929) (lf 131955220676686)) (node (lf 8486322021408760414342) (lf 102158438020455122562727954) (lf 3309867) (lf 8486322021408760414342))) (node (node (lf 13355786375) (lf 133602945163411) (lf 827491) (lf 3424627)) (node (lf 17044108140551) (lf 11658617006051033448476) (lf 139104396091565) (lf 1572899)) (node (lf 6936696433977169445004) (lf 120410416439435) (lf 14020102025498824900700) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 119311441748167) (lf 3547567) (lf 15637749897))) (node (node (lf 13624369291) (lf 16443220149) (lf 127558852591782) (lf 3408255)) (node (lf 118208171532435) (lf 1581239) (lf 1990771) (lf 1425509)) (node (lf 2214797329) (lf 44535523139655) (lf 8658034801) (lf 2214797329)) (node (lf 1417261) (lf 12765570287955624935450) (lf 3539279) (lf 1417261))) (node (node (lf 97316510998665) (lf 11511025036863824265240) (lf 136905372803241) (lf 86871619387416)) (node (lf 7969822190145161560200) (lf 1459221260487163970) (lf 66528306159701) (lf 138550948364346)) (node (lf 1482915) (lf 7583965257) (lf 3522845) (lf 1482915)) (node (lf 8707709976289488486540) (lf 6241820701) (lf 3318163) (lf 8707709976289488486540)))) (node (node (node (lf 1204363) (lf 7084346957107568115856) (lf 1585337443887579168) (lf 3457387)) (node (lf 10403111059) (lf 1414163272302936090) (lf 62129722712109) (lf 113260301500446)) (node (lf 102814874558603) (lf 58829979639883) (lf 1693423836756508728) (lf 126458467762266)) (node (lf 7046766631) (lf 133605361344659) (lf 3408183) (lf 7046766631))) (node (node (lf 891803995751907463) (lf 8929061900174174208146) (lf 1892455) (lf 3252619)) (node (lf 47830836371475) (lf 139100906021037) (lf 1974385) (lf 15436374118)) (node (lf 8117414155484147122316) (lf 1712331) (lf 139104664527069) (lf 8117414155484147122316)) (node (lf 10994520700901422022666) (lf 972895731106496662) (lf 3260741) (lf 10994520700901422022666))) (node (node (lf 95117487743115) (lf 1396146674501828646) (lf 62129454243913) (lf 3539327)) (node (lf 7896026205551422750854) (lf 1532079) (lf 1666395641519816754) (lf 16241770610)) (node (lf 106113677861009) (lf 12322848423588720623686) (lf 3187075) (lf 106113677861009)) (node (lf 4094042157) (lf 120960977617098) (lf 3342675) (lf 4094042157))) (node (node (lf 792721505079361672) (lf 136901614297241) (lf 1925227) (lf 128653061865496)) (node (lf 32437539397651) (lf 56630687948871) (lf 68727597867093) (lf 14631305306)) (node (lf 98967590600866) (lf 132505178595473) (lf 3490079) (lf 98967590600866)) (node (lf 1450033) (lf 14832853149) (lf 3473761) (lf 1450033)))) (node (node (node (lf 1105927) (lf 63225878454323) (lf 1859683) (lf 3285391)) (node (lf 14161240211) (lf 12550824107) (lf 13429788191944845590572) (lf 128653464518686)) (node (lf 120407194820747) (lf 12175328519691862294538) (lf 136905574121656) (lf 15704342629)) (node (lf 11879653543) (lf 6241820755) (lf 3359035) (lf 11879653543))) (node (node (lf 221195) (lf 7852204085) (lf 1612345848116068390) (lf 3506553)) (node (lf 47832447049751) (lf 106115557073053) (lf 13577380161132188794928) (lf 16912769148)) (node (lf 10551960966121102983190) (lf 1810641) (lf 139104597278908) (lf 10551960966121102983190)) (node (lf 129205167038635) (lf 16644776150) (lf 3211591) (lf 129205167038635))) (node (node (lf 95118293082253) (lf 101717107957911) (lf 66528037642313) (lf 102264245534736)) (node (lf 101715094462601) (lf 1433759) (lf 134706483585203) (lf 119858981978166)) (node (lf 811043) (lf 13960339658) (lf 3326211) (lf 811043)) (node (lf 12684992683) (lf 990912328639266970) (lf 3473751) (lf 12684992683))) (node (node (lf 936845490254913672) (lf 106115288604825) (lf 1630362445917274154) (lf 100066027552796)) (node (lf 50029859659795) (lf 98531217785703672605851654) (lf 112434676557187076642734132) (lf 16107700336)) (node (lf 10846928731713944436742) (lf 63227757764691) (lf 3227941) (lf 10846928731713944436742)) (node (lf 132503030849709) (lf 778331) (lf 3162467) (lf 132503030849709)))) (node (node (node (lf 2617434119) (lf 133602945179827) (lf 133606435250403) (lf 3482023)) (node (lf 86321931657363) (lf 1548349) (lf 16980484331) (lf 138549069316126)) (node (lf 8043618172539944263818) (lf 15772377291) (lf 1121530463204868280) (lf 136355146301546)) (node (lf 12416589993) (lf 1540282755446358086) (lf 3522875) (lf 12416589993))) (node (node (lf 5033517067) (lf 16443154611) (lf 128108608413863) (lf 3391869)) (node (lf 87421443301511) (lf 139100905906333) (lf 132506990739632) (lf 1425475)) (node (lf 2214846489) (lf 1810573) (lf 25636634718) (lf 2214846489)) (node (lf 129205167022219) (lf 51133398212635) (lf 3342667) (lf 129205167022219))) (node (node (lf 5301854219) (lf 1515577) (lf 108807751488355205353373736) (lf 128652524994576)) (node (lf 6789122479188201341064) (lf 614467) (lf 1099011914909499570) (lf 113262180548666)) (node (lf 1859747) (lf 5436465225) (lf 3514795) (lf 1859747)) (node (lf 15906250925) (lf 8389369947) (lf 3440987) (lf 15906250925))) (node (node (lf 3422740499) (lf 7084382990303170461848) (lf 129758144512202) (lf 119857237147676)) (node (lf 50031738707987) (lf 127007486173319) (lf 139104933028021) (lf 14630469699)) (node (lf 127004935774343) (lf 63227757748243) (lf 3211559) (lf 127004935774343)) (node (lf 132503030849681) (lf 6376087639) (lf 3424615) (lf 132503030849681))))) (node (node (node (node (lf 1138823) (lf 132504104607913) (lf 6375989279) (lf 3342697)) (node (lf 10403094675) (lf 32439015923739) (lf 129207784521898) (lf 11678236702)) (node (lf 120407194837147) (lf 5436416071) (lf 1693423836756607080) (lf 119861129461846)) (node (lf 1384489) (lf 133605361377491) (lf 3326251) (lf 1384489))) (node (node (lf 11208417415) (lf 133603213598867) (lf 860261) (lf 3506547)) (node (lf 30238650343447) (lf 11658900734476825231388) (lf 16175177901) (lf 1573027)) (node (lf 8117288054694580748428) (lf 129206509461643) (lf 14020102025498824900668) (lf 8117288054694580748428)) (node (lf 1400875) (lf 118211661586583) (lf 3178821) (lf 1400875))) (node (node (lf 13624500363) (lf 9002857885867424759956) (lf 127008761233574) (lf 3441023)) (node (lf 118208171532423) (lf 1581231) (lf 64329148555347) (lf 15436464230)) (node (lf 88521357631641) (lf 5436465227) (lf 1056889) (lf 88521357631641)) (node (lf 3288703019) (lf 12765570287405265141786) (lf 3162451) (lf 3288703019))) (node (node (lf 114910844559501) (lf 11511308765289616048152) (lf 131957033582760) (lf 11678187544)) (node (lf 1269787) (lf 1630279) (lf 66528306159669) (lf 1572931)) (node (lf 1417385) (lf 7583965201) (lf 3359007) (lf 1417385)) (node (lf 11879702699) (lf 8389369885) (lf 3375457) (lf 11879702699)))) (node (node (node (lf 1335435) (lf 8855301943827497320616) (lf 12987084340327048937504) (lf 3178861)) (node (lf 12013723795) (lf 1414162721943142426) (lf 68726792478765) (lf 117658348077086)) (node (lf 120407060603019) (lf 50033081278475) (lf 136905641238745) (lf 128657491050586)) (node (lf 3825606697) (lf 119861130453138) (lf 3424567) (lf 3825606697))) (node (node (lf 84122371432583) (lf 3825639475) (lf 57731273482311) (lf 3375481)) (node (lf 47832446984211) (lf 139100906021021) (lf 62129722695761) (lf 15704342563)) (node (lf 8117414157133615890572) (lf 1810635) (lf 139104664527037) (lf 8117414157133615890572)) (node (lf 10994736873683535806474) (lf 118761685827734) (lf 3293509) (lf 10994736873683535806474))) (node (node (lf 9731940491) (lf 1396146674501828630) (lf 62129454243881) (lf 85771570872336)) (node (lf 1253401) (lf 1532063) (lf 1666395641519685682) (lf 16644423800)) (node (lf 319523) (lf 114363102478534) (lf 3195139) (lf 319523)) (node (lf 7315267629) (lf 990912328639266970) (lf 3359063) (lf 7315267629))) (node (node (lf 936836693155217544) (lf 106115288703129) (lf 59930565173323) (lf 138548666662936)) (node (lf 32437539397643) (lf 47834057990151) (lf 68727597867061) (lf 1572965)) (node (lf 1368103) (lf 16174948497) (lf 3522847) (lf 1368103)) (node (lf 1369121227708629008) (lf 139103053766813) (lf 3490145) (lf 1369121227708629008)))) (node (node (node (lf 188423) (lf 32439284424723) (lf 63229100089443) (lf 3375473)) (node (lf 14161436819) (lf 12550758555) (lf 13429788193594314358828) (lf 131951999451166)) (node (lf 120409073868947) (lf 14698537163) (lf 136905573990584) (lf 16241279077)) (node (lf 12416524455) (lf 7852433491) (lf 3391803) (lf 12416524455))) (node (node (lf 352267) (lf 7852236853) (lf 1612345298024710182) (lf 3187075)) (node (lf 47832446984199) (lf 139101174472877) (lf 13577380161131920359472) (lf 12215238710)) (node (lf 87971601793174) (lf 1941713) (lf 139104060407996) (lf 87971601793174)) (node (lf 129204227498123) (lf 16644776088) (lf 3342663) (lf 129204227498123))) (node (node (lf 10537279629) (lf 12416639143) (lf 66528037642281) (lf 12886081552)) (node (lf 119307280507017) (lf 864793395251757214) (lf 134156727894226) (lf 128655075131446)) (node (lf 1368227) (lf 13960339654) (lf 3350935) (lf 1368227)) (node (lf 11611234445) (lf 120410617757850) (lf 3490135) (lf 11611234445))) (node (node (lf 7674638256168252833928) (lf 136902151184553) (lf 1630361895557480490) (lf 102265050841116)) (node (lf 32437673615371) (lf 98531217821732469624815622) (lf 139104933028083) (lf 16241918066)) (node (lf 10847144904496058220550) (lf 63228026200147) (lf 3260709) (lf 10847144904496058220550)) (node (lf 97318524493969) (lf 778327) (lf 3228003) (lf 97318524493969)))) (node (node (node (lf 4764917767) (lf 133603213615283) (lf 128658297348258) (lf 3506545)) (node (lf 99516339658901) (lf 68723570860085) (lf 139104127639725) (lf 1425443)) (node (lf 8043618171440365453450) (lf 14698504331) (lf 2072701) (lf 138555109113976)) (node (lf 11879653513) (lf 1540282755446358038) (lf 3178813) (lf 11879653513))) (node (node (lf 10403029131) (lf 12685090997) (lf 127558852821190) (lf 3416479)) (node (lf 118208171548823) (lf 7084401006900703232156) (lf 132506990543024) (lf 13825851470)) (node (lf 2214846481) (lf 1941645) (lf 8658067577) (lf 2214846481)) (node (lf 6862972516324592599178) (lf 50033349713947) (lf 3359055) (lf 6862972516324592599178))) (node (node (lf 5301854215) (lf 66524279136309) (lf 136905372803303) (lf 131951059927056)) (node (lf 7969714099905612644488) (lf 680003) (lf 133605831098546) (lf 119859250413626)) (node (lf 434217) (lf 7583965263) (lf 3547567) (lf 434217)) (node (lf 12684992653) (lf 6241869853) (lf 3490139) (lf 12684992653))) (node (node (lf 5570224147) (lf 1531963) (lf 129758144512170) (lf 128653330300956)) (node (lf 50031738707979) (lf 127008023044231) (lf 136355885498548) (lf 117661569302606)) (node (lf 127005338427527) (lf 63228026183699) (lf 3309863) (lf 127005338427527)) (node (lf 106114751766673) (lf 6376087631) (lf 3457383) (lf 106114751766673))))) (node (node (node (node (lf 1204359) (lf 132503030800529) (lf 6241787937) (lf 3359083)) (node (lf 12013707411) (lf 1414163272303001642) (lf 1941613) (lf 102265185058846)) (node (lf 102814874558611) (lf 7047028807) (lf 13872528070710125199416) (lf 14362124374)) (node (lf 3288670247) (lf 120410953375891) (lf 3244337) (lf 3288670247))) (node (node (lf 13355901063) (lf 6863008549520194945170) (lf 893029) (lf 3277173)) (node (lf 47830836387863) (lf 103916399665309) (lf 16980484269) (lf 14630469667)) (node (lf 8117414157133615939732) (lf 129207314768011) (lf 14020102025498824769596) (lf 8117414157133615939732)) (node (lf 58827831877675) (lf 118761685926086) (lf 3195205) (lf 58827831877675))) (node (node (lf 909820593553113227) (lf 1499191) (lf 1908841) (lf 3473791)) (node (lf 118209782145159) (lf 1581215) (lf 63228563054643) (lf 15704899690)) (node (lf 88521223381137) (lf 5436465223) (lf 1056881) (lf 88521223381137)) (node (lf 4094009387) (lf 121510733439131) (lf 3277139) (lf 4094009387))) (node (node (lf 114910844559497) (lf 136901614297269) (lf 136355080093864) (lf 12886147096)) (node (lf 32437673631771) (lf 47834058006599) (lf 68727329415253) (lf 13825998926)) (node (lf 1482921) (lf 16174948559) (lf 3408159) (lf 1482921)) (node (lf 11745452199) (lf 12839492372788973043740) (lf 3408225) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 1466419) (lf 1585337443887480864) (lf 3244397)) (node (lf 14161207443) (lf 12685107371) (lf 68727060930605) (lf 119857371365406)) (node (lf 120409073885339) (lf 58829174300683) (lf 136905641238713) (lf 131956025983066)) (node (lf 7046832169) (lf 133055269986450) (lf 3522871) (lf 7046832169))) (node (node (lf 92919001391241) (lf 7852171315) (lf 1612345848116297798) (lf 3424633)) (node (lf 30238650327047) (lf 106115557138589) (lf 13577380161132188991568) (lf 15704809578)) (node (lf 1302559) (lf 1941707) (lf 139104597410012) (lf 1302559)) (node (lf 129204361732267) (lf 118211594469526) (lf 3342661) (lf 129204361732267))) (node (node (lf 95118293049483) (lf 1396146124410372118) (lf 66527500755017) (lf 86871082516496)) (node (lf 84122774184073) (lf 1499311) (lf 1666395090623021106) (lf 16912859260)) (node (lf 352291) (lf 114363102478534) (lf 3260675) (lf 352291)) (node (lf 7315365933) (lf 120960977617050) (lf 3408215) (lf 7315365933))) (node (node (lf 936845489248239752) (lf 136902151184565) (lf 1630362445917470794) (lf 86871887822876)) (node (lf 50031738724379) (lf 56630151012359) (lf 112434528969722038816768052) (lf 15436611686)) (node (lf 56628540153895) (lf 1728595) (lf 3178789) (lf 56628540153895)) (node (lf 106114751783085) (lf 16980353181) (lf 3514795) (lf 106114751783085)))) (node (node (node (lf 319495) (lf 63225878470707) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 7748434236364146507923) (lf 102816351084699) (lf 139104396091627) (lf 133051511095326)) (node (lf 120409073868939) (lf 15772278987) (lf 1121530463204868280) (lf 16912449637)) (node (lf 11342766217) (lf 7852499029) (lf 3440955) (lf 11342766217))) (node (node (lf 614411) (lf 12416622771) (lf 128108608643271) (lf 3219847)) (node (lf 87421443301523) (lf 139101174472861) (lf 132507057856689) (lf 12483674170)) (node (lf 1318945) (lf 1712269) (lf 1139544861982818492) (lf 1318945)) (node (lf 102816082649227) (lf 1794139) (lf 3162443) (lf 102816082649227))) (node (node (lf 11611119757) (lf 12416639127) (lf 108807456308923179341512744) (lf 113259361976336)) (node (lf 101715094446217) (lf 869298094524989600) (lf 134156727894194) (lf 138550679928886)) (node (lf 1400995) (lf 13893189830) (lf 3449251) (lf 1400995)) (node (lf 15906218155) (lf 1810525) (lf 3359067) (lf 15906218155))) (node (node (lf 1204243) (lf 136902151184537) (lf 130307900137643) (lf 12886179868)) (node (lf 50029859659787) (lf 127008023109831) (lf 136905641320629) (lf 16644571256)) (node (lf 127005338443943) (lf 63228026216531) (lf 3309861) (lf 127005338443943)) (node (lf 132503030849705) (lf 778319) (lf 3309923) (lf 132503030849705)))) (node (node (node (lf 4765048839) (lf 133602810945683) (lf 133056343859362) (lf 3359091)) (node (lf 1237015) (lf 68723570860077) (lf 15906726061) (lf 1425571)) (node (lf 8043618172539877081226) (lf 15772246155) (lf 68727329366109) (lf 8043618172539877081226)) (node (lf 15637815465) (lf 1540282755446259734) (lf 3244349) (lf 15637815465))) (node (node (lf 13624254603) (lf 12416622741) (lf 127558852821158) (lf 3359103)) (node (lf 118207768879239) (lf 9298023808194401697964) (lf 132506722107568) (lf 14362722390)) (node (lf 2214830105) (lf 1062970472298791052) (lf 8658067569) (lf 2214830105)) (node (lf 8633913990596238000266) (lf 12765570287955625001034) (lf 3457359) (lf 8633913990596238000266))) (node (node (lf 3288604689) (lf 66524279136297) (lf 132506789404841) (lf 136349106503696)) (node (lf 7969822190145161576596) (lf 811075) (lf 2007157) (lf 128655343566906)) (node (lf 10773348927599370633250) (lf 5436465169) (lf 3383707) (lf 10773348927599370633250)) (node (lf 15906349229) (lf 68725718605853) (lf 3244381) (lf 15906349229))) (node (node (lf 3422773267) (lf 33539064487979) (lf 1062978719843958954) (lf 131951865233436)) (node (lf 85231410240267290920763402) (lf 117661570228358) (lf 138554908754100) (lf 119860592590926)) (node (lf 127005875298439) (lf 102157552558725185994768402) (lf 3326247) (lf 127005875298439)) (node (lf 132504104607917) (lf 6376087583) (lf 3506535) (lf 132504104607917))))) (node (node (node (node (lf 1335431) (lf 132504104607889) (lf 1585337443887579216) (lf 3391851)) (node (lf 14161191059) (lf 1414163272303001626) (lf 68727060930667) (lf 12886196254)) (node (lf 120407060603027) (lf 1663051) (lf 1693423836756607032) (lf 14630559834)) (node (lf 3825541159) (lf 133605092909203) (lf 3326257) (lf 3825541159))) (node (node (lf 13356032135) (lf 8929043885775664726162) (lf 958565) (lf 3309941)) (node (lf 30238650327059) (lf 103916399599773) (lf 1135039063399415980) (lf 14631067738)) (node (lf 8117414157133615939724) (lf 1053962173398212746) (lf 14020102025498287898684) (lf 8117414157133615939724)) (node (lf 58827831861259) (lf 118761685926038) (lf 3227973) (lf 58827831861259))) (node (node (lf 86321394720907) (lf 31339772698647) (lf 66528037642343) (lf 3506559)) (node (lf 6715326495144419672198) (lf 1532087) (lf 1666395641519816786) (lf 16107552880)) (node (lf 106113677893777) (lf 5302214727) (lf 3162371) (lf 106113677893777)) (node (lf 7315234859) (lf 120410684874907) (lf 3293523) (lf 7315234859))) (node (node (lf 114910844690577) (lf 136902151184567) (lf 136355549880488) (lf 119856968712216)) (node (lf 50029859676187) (lf 56630151028807) (lf 68727329415221) (lf 14362869846)) (node (lf 1482925) (lf 14027448465) (lf 3440927) (lf 1482925)) (node (lf 96768768688294) (lf 16980353243) (lf 3440993) (lf 96768768688294)))) (node (node (node (lf 89070240874630) (lf 32439284441139) (lf 1585337443753263136) (lf 3342701)) (node (lf 12013756563) (lf 103916399648939) (lf 13429734148749317144620) (lf 126454441230366)) (node (lf 120407194820755) (lf 12175256455500754599946) (lf 136905574121688) (lf 136354072559706)) (node (lf 7046897705) (lf 133055538421906) (lf 3211577) (lf 7046897705))) (node (node (lf 1138699) (lf 4094107701) (lf 1612345848116297766) (lf 3449251)) (node (lf 47830836371463) (lf 139101174472885) (lf 13577380161132188991536) (lf 16912449571)) (node (lf 2214846487) (lf 1663117) (lf 139104597409980) (lf 2214846487)) (node (lf 102815948431499) (lf 136903762043033) (lf 3162439) (lf 102815948431499))) (node (node (lf 10537246859) (lf 101717107957927) (lf 66527500754985) (lf 11678122000)) (node (lf 119307280507029) (lf 1499295) (lf 134706483716307) (lf 12886392886)) (node (lf 417827) (lf 114363102478534) (lf 3293443) (lf 417827)) (node (lf 11879686315) (lf 120960977551514) (lf 3424599) (lf 11879686315))) (node (node (lf 936845490254913676) (lf 136901614280857) (lf 1630362445917470762) (lf 11678220316)) (node (lf 32437673615379) (lf 98530627489893313900199942) (lf 112434676543674628493180980) (lf 15705047146)) (node (lf 56628540137479) (lf 50033618231379) (lf 3195173) (lf 56628540137479)) (node (lf 97318524526737) (lf 138553297944732) (lf 3539297) (lf 97318524526737)))) (node (node (node (lf 581639) (lf 63225878437907) (lf 106994141352965631956762658) (lf 3457393)) (node (lf 29139004497941) (lf 846779546229620890) (lf 16175177963) (lf 136350046027806)) (node (lf 8043618172539944263826) (lf 13893197963) (lf 136904768684216) (lf 131957099724906)) (node (lf 15637749927) (lf 1761367) (lf 3506491) (lf 15637749927))) (node (node (lf 2885902347) (lf 12685058227) (lf 128108608643239) (lf 3375485)) (node (lf 118207768879251) (lf 139100905971869) (lf 132506990739664) (lf 1573038)) (node (lf 2214846493) (lf 1941725) (lf 1056863) (lf 2214846493)) (node (lf 129204361715851) (lf 51133398278219) (lf 3244363) (lf 129204361715851))) (node (node (lf 5301854225) (lf 828762948696850582) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 119307280490633) (lf 581699) (lf 134156727763122) (lf 12886425658)) (node (lf 1466531) (lf 1712209) (lf 3482023) (lf 1466531)) (node (lf 12685025453) (lf 6241869909) (lf 3391835) (lf 12685025453))) (node (node (lf 1812127763) (lf 136901614182553) (lf 129207851638955) (lf 113260167282716)) (node (lf 50031738740763) (lf 118211393151111) (lf 139104664576181) (lf 16913006716)) (node (lf 127005875314855) (lf 50033618214931) (lf 3326245) (lf 127005875314855)) (node (lf 106114751783057) (lf 778271) (lf 3359079) (lf 106114751783057)))) (node (node (node (lf 11208302727) (lf 133603213631667) (lf 133056612294818) (lf 3391859)) (node (lf 17044108140563) (lf 68723570860061) (lf 16980517101) (lf 12483584058)) (node (lf 85837127663781805736280084) (lf 129207314800843) (lf 68727329235005) (lf 85837127663781805736280084)) (node (lf 15637881001) (lf 12617996332616565440534) (lf 3350935) (lf 15637881001))) (node (node (lf 11476885643) (lf 16443187381) (lf 1044962122311188646) (lf 3383707)) (node (lf 118209782161559) (lf 1581243) (lf 1085497268139327664) (lf 14631157850)) (node (lf 2214830097) (lf 1695823) (lf 1056893) (lf 2214830097)) (node (lf 8633913991695749628042) (lf 12765570287955625000986) (lf 3490127) (lf 8633913991695749628042))) (node (node (lf 5436088337) (lf 66524279136281) (lf 136904835915945) (lf 138548129792016)) (node (lf 7969822190145161576584) (lf 696393) (lf 68727597867123) (lf 131953878499386)) (node (lf 1417379) (lf 62127843434513) (lf 3293467) (lf 1417379)) (node (lf 15906218125) (lf 8389369941) (lf 3342685) (lf 15906218125))) (node (node (lf 5570256915) (lf 33539064487963) (lf 129758144315562) (lf 138548935098396)) (node (lf 87421711769747) (lf 126457663250566) (lf 138555110105268) (lf 128656685744206)) (node (lf 6715398561535624495238) (lf 102158438002440724053245970) (lf 3244331) (lf 6715398561535624495238)) (node (lf 132503030833297) (lf 6376054863) (lf 3211625) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2238ec4250921 0x1c861ad871f87ea 0x158a2fbc63f0bed 0x3dc09845638c7e) (w 0x1c961b383508e47 0x10ea316c62f0c59 0x111c28147278832 0x1cae2b185e28e53)) (q (w 0x15762ae863d0a71 0x178c396c63f0c79 0x1cc6206872f8a72 0x178c2c8c63f0b21) (w 0x16ac2f085748e67 0x17ea39ac2e102ba 0x1ce621987378aae 0x14e4396c72d0c55))) (q (q (w 0xf2239ec7290e77 0xb8c1aa473f863e 0x1d0e0cb84668e83 0xd4a3a2c2f706a9) (w 0x156c2b547478652 0x169c314860c8e93 0xd4a248c2e10922 0x191c29c474b86ae)) (q (w 0x14e42ad86488e9b 0xb8c1a9456b8ad6 0xd523a8c3990e9f 0xfdc34647478e8e) (w 0x88c007475387e2 0xa6c291475582ae 0xbfa14dc53b09d6 0x8d4112475786ca)))) (q (q (q (w 0x7440ea852e846b 0x1d6e24a84b68eb3 0x17923aec3af0a2d 0x1a0a3afc6390c76) (w 0x17aa3b0c2c50586 0x18642de47638bda 0x16fe2f685be8b7b 0x102a2aac5550b15)) (q (w 0xfe4346458b8e56 0x41c085800e8ecb 0x175631f85d48ecf 0x15642cb47698bc6) (w 0x164e31d85928ed7 0x1bda3b5c76b0bb5 0x1d9c36d476d8a7e 0x1a9c00747678d3e))) (q (q (w 0x43408281090d4f 0x1ac400747678ece 0x1dc6351800e8edf 0xd2a34fc69f001d) (w 0x190c29c477385ea 0xf9c18983ce8eeb 0x1de61f986e68eef 0x45e08c8009022d)) (q (w 0x46634484010df5 0x46420183ff0d15 0x43c088800e8233 0x1bee31785ce821f) (w 0x1df61ce877b8ace 0x159a3bfc63f0b95 0x18ec31c45678aaa 0x15662ac85688f03))))) (q (q (q (q (w 0x15ba2b4c3af0a25 0x1e0e0ae858f0c6a 0x5a23c2c5a305c1 0x154c2bb46b18d62) (w 0x13cc289455382ba 0x103e3af840e8aef 0x3a3afc4f309a9 0x106423d4787807e)) (q (w 0x1e2e1f9840a8f13 0x175a2ddc63f0b75 0x17362e6878d8c76 0x143a3c7c2f506a5) (w 0x127c25d479189e6 0x1e562a186f48f27 0x100e35d84030d05 0x1c0a3b2c7650d15))) (q (q (w 0x1d963b2840107fa 0x3a3cbc4470861 0xfdc34547998d3a 0x104c348479b87e6) (w 0x1e7e1fb86950f3b 0x11f23d0c3f70d01 0x1e8e18a81ad093a 0x1e961f682b90251)) (q (w 0x185a323c5ed0c8d 0x77423f45578aae 0x18fc30247a783a2 0xdb41e946058c56) (w 0x188631786208f53 0x18fc30e45958b2a 0x18ec2c4461d8c26 0x30c060800e8b13)))) (q (q (q (w 0x1d0618387408f57 0x15b43d6c6330a8d 0x141a3d7c15d0002 0x137c34b47b189c2) (w 0x187e31d861e8f67 0x23d9c7b30d31 0x18522a3c5490a8e 0x137c26545498f02)) (q (w 0x1ed618983548c2b 0x14922adc55b0b31 0x1ede29b83e3053e 0x1d123dcc41108f1) (w 0x56420e47bb863e 0xfc0208482883b 0x1efe18f83548f7b 0x1a223e0c49508f5))) (q (q (w 0xc7c3e1c3f507ee 0x137429647c58ea6 0x1f2624a852c8f8f 0xf22330c3f70cc1) (w 0x1e8400747cb87ce 0x131c24287c68f43 0x1f3e1fb86828f9b 0x18223e8c3f70d21)) (q (w 0x90429646098c32 0x18ec30347d38a66 0x1f5610080688c0f 0x170a3ebc485096d) (w 0x1f662d185c38c66 0x149a2dac6330b69 0xd5437247db890e 0x1f7e3bf86128fbb)))))) (q (q (q (q (q (w 0xf4a12fc25f0de9 0x18bc2fc47e18706 0x1f9617a83548fc7 0x1ba23f3c29f0ce9) (w 0x67423247e987e2 0xeb2232c4b70976 0xc4c37247eb85ee 0x175a3f4c7e907ea)) (q (w 0xfd43ee45898b12 0x8fc27e47dd8fd2 0xf3a3f6c50f0a2e 0x43c3f7c3510662) (w 0x1ba4372868705ee 0x1de41f883f507ee 0x43e35187e90fba 0x1a8e37684130ddd))) (q (q (w 0xd423bcc7cd08d9 0x137428747cd8082 0x118a3f4c4450fbb 0x1fc62878513033e) (w 0xb8400087ad0b45 0x83c10987ae8b47 0x84e12084fe841f 0xffe35d83ff0d79)) (q (w 0x1eb635e83f90d7d 0x10323d7c3f50d75 0x17b430d47f386c6 0xf9c18c83ce8feb) (w 0x1fe618f834a8fef 0x1fee287819f0a25 0x14b23fec5310d99 0xcac1e647ff865a)))) (q (q (q (w 0x294098480187a6 0xa7c14440a58802 0x159631d85649007 0x1cb629c872d0a0d) (w 0x1cbc204480589be 0x20263c68640900f 0xf64405c539077a 0x92a406c3f10a7e)) (q (w 0xdd410a83bf0b12 0xc2e18585a28b13 0x203e23982830999 0x134c22284dd0a05) (w 0x80c25c48118876 0x2056243846c9027 0x175a40bc45b0979 0xf0439185658aca))) (q (q (w 0xdbc2d1481981ee 0xe741cc80a91037 0x206e1bb881a903b 0x1864322c6450a71) (w 0x12da2fdc5fb0c33 0x17b43a6481f866e 0x1cac20648218bb6 0x208e07281308e57)) (q (w 0xf02412c2f50759 0xc1c1a8482787b2 0x20ae24c84789053 0x1fd42f5482d862a) (w 0x11241b084ac8feb 0x20be10386b68893 0x12b2395c72b0261 0xf6c403483186b6))))) (q (q (q (q (w 0x2c43be81309067 0x20d61ac840c8efb 0x20de206835b0d8d 0x174a41cc1390cc5) (w 0xe74323c5390c8e 0x20f62b587229077 0x19ba41fc6410a71 0xf6c36688418556)) (q (w 0xf643fe884387b2 0x21161ec88068ffb 0x19023fec3d50ff9 0x14e4423c6390c76) (w 0xb82425c5211093 0x18dc29145ad8b5a 0x15ae2b58130909b 0x1b1c22385fb0859))) (q (q (w 0x213e3b086b68bf7 0x174a428c3570815 0x2c441d45d38bda 0x14e442385269077) (w 0x214e0dc8754908f 0x19222fdc5fb0d85 0x14e414588558ab6 0x216639e86c690af)) (q (w 0x163242dc2cb0d05 0x92c324858d8b42 0x941d3485d8a72 0xd5c1a54025874a) (w 0x101a430c2e310bf 0x21961ab88638e5e 0xb0435b486786a2 0x21ae14f828690d3)))) (q (q (q (w 0x101a436c3510d75 0x21b2437c4ad0fea 0xa540dd487186b6 0x21ce29f86cc852b) (w 0x21d601282ff0749 0x4d40f4806f0c9d 0x101a02ec4b100ba 0x21de31e863f0bc6)) (q (w 0xd6c363853d10c5 0xfc436383510d76 0x125c199832d07b2 0xa5243cc4990d9a) (w 0xf2435f4295807e 0x21ee19b832d10f2 0xd4243ec2690cc5 0x186430b487f8666))) (q (q (w 0x12b43ef83988c2f 0x184c02e840c8c33 0xe642e5863f0bc6 0x4c202ec35b07e6) (w 0xba402e47df8162 0x14fc19683510d76 0xcec36384990d9a 0xe0c35e86c30666)) (q (w 0x1afc24b848506da 0xe6202ec87b10f2 0x178431348798c8e 0x8c417084ef0b56) (w 0x10b2440c5030a12 0x1bec1cd4883888e 0x93c11a48858bce 0x64c28b424f8a2a))))))) (q (q (q (q (q (q (w 0x5a2443c45f087a 0x10f2444c4f5093a 0x1352445c45f02ee 0x1aca446c4f50432) (w 0x1cc327487d90fa 0x101c2048363026a 0x148431c863b0bca 0xf3a447c3f107b2)) (q (w 0x223c35f83890f0e 0x120c0bc81950322 0xcdc199833b087a 0x2224366845f065a) (w 0x121434e84dd09e6 0x65602e841910f6 0xbec1d08853049d 0x21bc222843b087a))) (q (q (w 0x1dcc24186bb06b6 0x1a741c5832d0666 0x65426a8093090a 0xf6443d805d0832) (w 0x93e36383b507e2 0x12742418295079d 0xa5620c832d066e 0x65412784d50d7e)) (q (w 0x1b34363805d0832 0xb820cac69d0932 0x21c4203424f8b4e 0x148431c863b0bca) (w 0x1b341ec83f109ba 0x17961ad88628b4f 0x24c1c587730d76 0xfc41da85a709aa)))) (q (q (q (w 0x169e36683d90832 0x152625685490a41 0xcb424c83330b4d 0x1b1c02e887b090a) (w 0x10f401382fc8b4f 0x1e1e22286398876 0x110a438c2f90885 0x12b23a1c43b0e86)) (q (w 0xd443c34889888a 0xa5426a84dd0a06 0x106419683330706 0xe642e5863f0c56) (w 0x1afc1c186bd07e6 0x21ec1b6869d0b4e 0x6543a182e30d96 0x143a02ec05d0832))) (q (q (w 0xc8c1a8419588b6 0x17624b805c852b 0x17602e849910e5 0x213a2d3c3571051) (w 0x21ce14585cb81ee 0x218a43dc4f30a59 0x21ec366888f87b2 0xfc41a883570662)) (q (w 0x20e43414891862a 0x3c3d580b71073 0x4ec42747ab8d3a 0x224244ac64f1127) (w 0xc1c23f489180ba 0xd6c1f8888e912f 0x201a447c6c70d76 0xf541f6866f027a))))) (q (q (q (q (w 0x223c366889990f6 0x224443a83af0cc6 0x1ad2447c05d07e2 0x11fc0d182931006) (w 0x101c2f585ed0b2e 0xd4435d87af06b6 0xcc41f3866f0d9a 0x38c1e483d507d2)) (q (w 0x223c35f88010632 0xd42401c6c700ba 0xfcc43b488f862a 0x1e2a448c35b10ef) (w 0xd441ab8367112a 0x18fc35d85e3062a 0xf6429c863d1122 0x1e2e35e83f30d8e))) (q (q (w 0x1aec1ad88770a71 0xf54198835110ef 0x1e2c35f83190792 0x200c35e86c707e6) (w 0x21da3c5c6c70a8a 0xcc41f383510f5a 0x1b3443d83d50656 0x151440186bd0f16)) (q (w 0xf023c5c05d0d8e 0x2bc40e830b01ea 0xe641ce837706de 0x173c320863b0bae) (w 0xd3a057c6430c5e 0x104421640f585c6 0x173e07b83c0869f 0x10b42ebc2e30e8d)))) (q (q (q (w 0x14e4321862f0bf2 0x17418a84790822 0xeb405f83b28bf3 0xfc42fc462f874a) (w 0x1b2c22385410bf3 0x135c0b384fe8c77 0x3c089808f0376 0x18ec35f8801007e)) (q (w 0x1a7418a874508fe 0xb8231dc51b00ba 0x178417385ab8b56 0x5742088575085a) (w 0x13a4275818b09a6 0x1ca428484b309ba 0x17b431885fd0c36 0x21bc203848d0bd6))) (q (q (w 0x17ae1ad84470a82 0x1afc2fec3190791 0x1ebc2f583d507b2 0x1a6c35c863b0d76) (w 0x1b2c36386c30d82 0x104426946318f16 0x13fa320c4dd0c77 0x190e26984db0472)) (q (w 0x219a39dc73b0a11 0xf642f586bb062a 0x1504360869b0d72 0x1af41fc86c30d96) (w 0x1eb6318878b0d8e 0xd4435d83ff0bd5 0xc641e483d50662 0x1ae431887ad0d7e)))))) (q (q (q (q (q (w 0x1b1c36186c10d36 0x1f1a1ffc78b0d96 0x18ac203872907aa 0xd6c2ae85410bc6) (w 0x1741f885f90d76 0x1e2c36584470a82 0xffc36686c30d8e 0x17e618c87ca8bd7)) (q (w 0x1b342fc85eb0d7d 0x72c24843ff87fe 0xc541b283508923 0x18c609c884e8bd7) (w 0x1e2e1d78663100e 0x14fc35d83fb10ea 0x2bc42747ad87b2 0x1a6c35c840706b2))) (q (q (w 0xf6429f83fb0d82 0x2be31e863f0bc6 0x10b4219818908b1 0xba4057853888b3) (w 0x1b0c29f87ad0d7a 0xffc2f586bb07f6 0xf644328464815f 0x14ec1ff805d07e2)) (q (w 0x5a2057c0af0d96 0x8dc3d384b708c2 0x135c297832b0662 0xa2231ec4f310f6) (w 0x19242d085990b96 0x150c14c86b50a72 0x1ebc29981a3051a 0xd94194833108fe)))) (q (q (q (w 0x1b3431e86cb08ca 0xffc02e869d015e 0x39c42086b4815f 0x73c25d459981ee) (w 0xa4c01f83310376 0x11fc34e88010792 0x1f64170463d8632 0x2bc31e86be8c7f)) (q (w 0x193a057c05d07fe 0xffe09d86b7040e 0x68c14888730d69 0x17b42ed463d841a) (w 0x1ebe42d86b48f5b 0x92a3e3c8550a71 0x216436147d98162 0x20763a584069007))) (q (q (w 0x1ebe07380ed0f5d 0xa1a3e3c7c7050d 0x1b1a399c4090e66 0x1b32420c6c31106) (w 0xf541ec88558a5a 0x216e05886b290b3 0x219e208830708f1 0x202629c8809077d)) (q (w 0x6ea439c2e90691 0x140a43bc28f03a2 0x22463658639088a 0x17b42ed85cb104d) (w 0xa4431e86b50b2e 0xbd41d2459787e2 0x14cc2cb86cc8b97 0xc1c18c832b0d7e))))) (q (q (q (q (w 0x136c23c804310ee 0x17405787890832 0x116c25b40af8d3a 0x106e0ac841a8b2f) (w 0x5fa114c1570451 0x56420f417f82a6 0x89e0ab8226883f 0x6f20ddc1550375)) (q (w 0x54c0c041bd82aa 0x8960ab82248303 0x8d20dfc155037d 0x5340d5423582ae) (w 0x176e2a087288357 0x13ba22ac42308a9 0xb5c17944ef884e 0xc4616c831085e7))) (q (q (w 0x115a187c2d9061d 0x109c27844578846 0x13b621384ec89e3 0x124a0b8c14b02e1) (w 0x10942474493884a 0xe0616d8380891f 0xdfa1bec2db06f9 0x5340d4437f85b6)) (q (w 0x5ce0a581728353 0xbba178c2d705e1 0x54420b42ef85ae 0x10560a88414882f) (w 0x1c8a02ac0550f49 0xfc441345ed87fa 0x1a762a287f28c7b 0x211216cc2d90615)))) (q (q (q (w 0xb6c40d430b87e2 0x1c8e1fb872a85b7 0x2394c54510dd 0x1544000454f8a9e) (w 0x152e2a580008aa3 0x572000c54d0001 0x15bc0ae454d8ada 0x15be2b8815c8adb)) (q (w 0x5722b8c57302b9 0x1694170415d8aea 0xb862d482e08ae7 0x158229cc6490a71) (w 0x18cc2f845618b42 0x168631985ae8aeb 0x15b22a5c6350a95 0x18d42b9456d8c6a))) (q (q (w 0x169631485f28ae7 0x93a2b7c6290add 0x1844000424f8c52 0x15c630885708003) (w 0x157a170c61105c1 0x17842e3455f8bc2 0x153e2f0854e8b53 0x15f22d5c5e10b55)) (q (w 0x167c2c1457d8b3e 0x161e2cf85868b07 0x3a2a8c59f0aa1 0x584007415382a6) (w 0x5660ac800e82c3 0x3a0aac155001d 0x57c007415782ae 0x167e340800e82bf)))))))) (q (q (q (q (q (q (q (w 0x3a2d7c6a9001d 0x1c0b4400f8d5a 0x2e0058168800f 0x105a006c00d02d1) (w 0xb7420a416985ba 0x5a6210816885bb 0x1f7a16ec42105b9 0xff440c44158802)) (q (w 0xc2e29f830a882f 0x16222e3c4011075 0xbec1c5458987f2 0x21ca2f0c09302ae) (w 0x3b443545f18612 0x2c00381568be7 0x18a618b83508c23 0x19ba319c32b06a1))) (q (q (w 0x24c26a463581da 0xcdc25d46498716 0x1aa624f84648d03 0x1ab6226844f0e69) (w 0x1aca395c6170961 0x1e623d2c683059e 0xc4c1a847df862e 0x206601882da8fe7)) (q (w 0x191207cc0f90351 0x1b1436388150c12 0x160407c85469037 0xb940e385ab0f0a) (w 0x11cc1e1803305d6 0x18243d6834908da 0x1b04322874d0b7a 0x3e6184869b0d72)))) (q (q (q (w 0x209e17582e50b45 0x11b231dc36d0c75 0x10443c3483b8822 0x21ae3c786ba908b) (w 0x2c00680070f31 0x8341b684d690df 0x1b1c243884690e7 0x116c40f48478d8a)) (q (w 0x1d84160885a90ef 0x1cae243872a90b7 0x226e1e4836d0735 0xeb444ec2fb0f31) (w 0x228625b86c6913f 0xc3e2378039061d 0xb62451c36d0799 0xb8c1a448a586f6))) (q (q (w 0x9b4139886e914f 0xd54171839e9153 0x22b624284789157 0x22be29684850959) (w 0x114422981c90e69 0x12b425885230536 0xf0a458c6130c6e 0x137426348b38062)) (q (w 0x22de2d58600916b 0x211626388450a05 0x104c2ed86051029 0x2243cc460589be) (w 0x10445cc3a7004a 0xd4245dc3c9079a 0x123439a43c7878e 0x22f624384ac8e6b))))) (q (q (q (q (w 0x21f22f9c55b0be5 0xc1c1e4487d882a 0x16fc1cf834906da 0x22fe3ba874d0df6) (w 0x1522460c36d074d 0x137c42a48c389ba 0x904299485589ba 0x231e12084fa918b)) (q (w 0x23262818445096d 0x1dd4310862d1089 0x231c29948459006 0xcc16d48c78a5a) (w 0x3e4239872105d6 0xd6c34d86c10612 0x1d342df883f0c0e 0x1b1420c889081f3))) (q (q (w 0x16ac2fa816901f2 0x140c203845107ae 0x1dd43a6862d0ec6 0x1b2c35c86c10d7a) (w 0x10a435d835b0d92 0x15cc2d882f281f3 0x140c3908451002e 0x1dd43a6862d0b7e)) (q (w 0x1b1c35c86c107ae 0xe5c36588030852 0xdfa16dc6bf0612 0x16cc2e482f305be) (w 0x5c018807f0aa2 0x175439083bd0782 0xb6c20385e30b76 0xd6c34d86b90612)))) (q (q (q (w 0x200c21486bf0d8e 0x227216dc3970d96 0xe1c23c8743063a 0x1b1402e80af0832) (w 0x1b2c40180f905b6 0x1aec35f86c70d92 0xb6e15a86b681f3 0xf541ed85310cde)) (q (w 0xd6c3a68763080e 0xdb41d242df8d8e 0x1c841de82e30b67 0x227619584789123) (w 0x1aec07c84dd05bd 0x71c24940f98d7e 0x233623988cb88da 0x127c16dc2db0a65))) (q (q (w 0x233e1ed866f07aa 0x12da41dc4851075 0x101c1ab88d1893e 0x1d8c2818445119e) (w 0x234e3ba874d0c5a 0x75c43782af0d6d 0xcc425b84bb08ba 0x235624f852d0a5e)) (q (w 0x1b2a46bc63f06fd 0xcc423248d391a6 0x137424f88d50a5a 0x1b3435f80f911a6) (w 0xf54421853281f3 0x211642a88449087 0xf0c01b80770aa1 0x1542469c30908e2)))))) (q (q (q (q (q (w 0x133403c82d91166 0x211424288d305ba 0xf5c2d585ad0bea 0xba417282eb07aa) (w 0x1d8c1cc839b080e 0x1bec310878d0c0e 0xd6c3ba883f0e9a 0x1a6c35c86c10d8e)) (q (w 0x1e635e83750d76 0x127c26083d5118d 0x202e184880a85b3 0xe641de8341080d) (w 0x1d3437d878d0ec6 0xb64422c775107e 0x1aec35e837500f2 0x5c17940798d96))) (q (q (w 0x70c14440178e42 0x14c40ae86b50532 0x1b0426e84e30ffa 0x131a179c3d50d36) (w 0xee416e82f3076e 0x16c42fa80170612 0x114c22885730b56 0x1b0425684b1088e)) (q (w 0x156c1ad83d70d72 0x16fc3ba86210a72 0x5e2ae86130e9a 0x130400b8485118d) (w 0x5e1ea83970d96 0x1b1a179c4c1118d 0x1e435d801705b2 0x140c0c78454802f)))) (q (q (q (w 0x130c16cc72d00f3 0x23343ba862d0826 0x15cc12785ff0c1a 0x181c184880b06e6) (w 0xffc42743b9907e 0x1b1424a84bb1167 0x101c1ab83590772 0x1b043a688070ec6)) (q (w 0x179436386cd0d72 0x85435948cd8d96 0x2332469c2cf0d6a 0x5e36686bb002e) (w 0x3e2466c3751089 0xe9a00bc6bf002e 0xfb429940f98176 0x4dc33786b7056a))) (q (q (w 0xefc071813291b3 0x1a0c05d80f906da 0x1e343b1840b11b2 0xef207cc83f0e9a) (w 0xdb446dc479060e 0x1b1a46ec0af0832 0x154c30748df8bca 0x238e24f86cc91c3)) (q (w 0x193c472c82f0975 0x1d8c203835706ba 0x18c420448e78e9a 0x23ae46e846491d3) (w 0x231a476c1ff10dd 0x203c1e148ef893e 0x101c1ac83b891e3 0x12cc0c585048773))))) (q (q (q (q (w 0xf642f248f388a6 0xed419f801691eb 0x1ada47bc8f5002f 0x2341c748f990b6) (w 0x239a046c3ab074a 0x1f5a473c6cd092a 0x137c2818521088a 0x1e043ba862d11ce)) (q (w 0x1d8c2038357107e 0x122c0ae48e78e9a 0x1484292822f031e 0x137c40285ab0a06) (w 0x1b1440583b906e6 0x1e04203835911ce 0x1dd441f87630c5a 0x1a6c35c86c10e9a))) (q (q (w 0xee647b86c70d96 0x8e01180bf02fd 0xee400bc3d9002d 0x239e05f83aa8773) (w 0x5a41bf85a90be9 0x23de10384bc86ff 0x17436448fb8d6e 0xe4c29088e291fb)) (q (w 0xd6446b88e3890a 0x1d8c1e0840700fe 0x20fc3a6878d0f02 0x23f436283091016) (w 0x23f61cb86b90d82 0x1d8c203835711d5 0x23f441f874d0f1a 0x179436383b90d92)))) (q (q (q (w 0x235c1c988c891d7 0x101c03f835706b2 0x18b43c687630782 0x202c3ba883f0e9a) (w 0x23f447586c50612 0x1b2c35c86c1072e 0x1fe2f286c70772 0xe72464c4190c85)) (q (w 0x1b2246bc2eb0026 0x23ae422836d015e 0x1e1446b80310a8d 0x1d8c1e0840706b2) (w 0x20fc3a686fb0f1a 0x23ac36283090eea 0x1af4422837706de 0x1a6c35c86c100fe))) (q (q (w 0x2ec099407f8772 0x106423c41438286 0x142411884ee8773 0x5e00b807e91d7) (w 0xb5203fc8eb0a05 0xedc39048eb856a 0x1642a848fd8732 0xe7247fc3590b5a)) (q (w 0xba43ba86fb11f2 0xd4009855091f3 0x23e435e49018692 0x63c277872c91f3) (w 0x189c03f845502b6 0x18b42b985ab0bfe 0x1ec1c0415b8eea 0xd0422ac399073a))))))) (q (q (q (q (q (q (w 0x5a402e86c508da 0x240e24286c909df 0x240c26f80791009 0x1e142ff85f50b86) (w 0x1b341ef85730b56 0x1ae43608359093e 0x12a435e80170d96 0x1dd431686fb11f2)) (q (w 0x1e9203cc83f0c0e 0x213a055c0ab0152 0xde448047a5826e 0x93c1728399073a) (w 0x177e1f285dd0bbe 0x4bc34181030265 0xe0448085c89207 0xe061cc839d00f6))) (q (q (w 0x1064362834708d9 0x1dd4316836d1022 0xb8c364883f0c0e 0x1b14186846c8b93) (w 0xe6c055855100ba 0x16b42fa81690b92 0xe0417282eb0b56 0x1a6c35c86c10d92)) (q (w 0x181c3ba86fb0d86 0x12143a685bf107e 0x1adc45982d48157 0x201429182590532) (w 0x1b341ef80ab09be 0x1e42068135093e 0x23e435e80170d96 0x1d343b1883f0f02)))) (q (q (q (w 0x170c2774079890a 0xd642d587850bea 0x1b2424286b90d82 0xd6417283808157) (w 0x1dd431682d889df 0x27409a890285b3 0x1724459c39b1023 0xd1420682d90a3a)) (q (w 0xf8c0b484550cde 0x56c2ff85f50b86 0x1b042b985ab0f0a 0x1afc3b186c30952) (w 0x1bec3a685bf09de 0x56e35c869b0eea 0x17262b985ff05b1 0xb9420688110739))) (q (q (w 0x137c33785c906b2 0x130446386cd07c6 0x1b2c35c86c102b6 0x1af41ea80170d7e) (w 0x1dd437d88f90952 0x56e03c874d0ec6 0xadc220819110dd 0xb8c22284b90572)) (q (w 0x1b341cc85030a66 0xf7c1c883950cde 0x18b403c815b07c2 0xf5436587750df6) (w 0x1e647c86c30d7a 0xf3a0adc3190771 0x11522ffc10b064a 0xdb4057463f8c7e))))) (q (q (q (q (w 0x1b24480c39911f3 0x73c16581ba9207 0xc94263841108f6 0x40c1e683cf06da) (w 0xd5c20683ff0d06 0x148a482c4b70972 0x57424684b10392 0x17d416e84c90456)) (q (w 0x23cc28184510b56 0x18b431084df100a 0x155c41f87810eea 0x1474281422b8c8a) (w 0xb8c393448d895a 0x11a411586c91206 0x1bec34d86b90d82 0xa82479c6c30eea))) (q (q (w 0x148c458822f0392 0x6a2150c4df100a 0xc340e1815d0536 0xa840b4881b08de) (w 0x23cc36284870962 0x157434d86b90d82 0x155c41f87810c0e 0x111c2fa86c70c8a)) (q (w 0x93c2d5857f0b3a 0x1234222845308a2 0x1ae436083e307be 0x19142ab87750c5a) (w 0x1ada229c6c706b6 0x123625881e911d6 0x1ae436087a50bbd 0xadc437457f8d36)))) (q (q (q (w 0x1dd437d857e8bbf 0x1d343b1840d0b7e 0x17741f2457f86b6 0x17763d283e5849e) (w 0x134a458c6b90d82 0x13bc45848eb86da 0x1bec34d86b90afe 0x1d8c20685bf0eea)) (q (w 0x114c363835b0e9a 0x5c36586bd00f2 0xe44459866e88a7 0x1d8c206845307c2) (w 0xd6c3ba874d0df6 0x1afc35e80790d8e 0x2041be4079802e 0x2ba040c4c9098e))) (q (q (w 0xc6423c44538706 0x2412458c4970aff 0x42c3cc48b3892e 0x23ce1e483cf070a) (w 0x22cc20f843b05f6 0x11141828349060e 0x137c2e4850306b2 0x188435c86c10982)) (q (w 0x1d8c2df87750c5a 0x22ce21484a90e9a 0xbec482c0bd0759 0x41c45c87990766) (w 0xe0c1e483cd0636 0xf5436588b30d92 0xf7c00b86bf00f2 0x193a459c3e30cde)))))) (q (q (q (q (q (w 0x241e1ab835d11f6 0xd61a480350621 0x241c040842b0826 0x93c3c285b70b86) (w 0x137c2818445089a 0x18b431086b90d82 0xf7c3a685bf0eea 0x16de197806a8857)) (q (w 0x27c0108663028a 0x16404e8551075a 0xd6420285ad0262 0x1a6c35c86c106ae) (w 0x441f1866f07be 0xb8c4828662920f 0x241c20683490272 0x1a0c3cc80570c9e))) (q (q (w 0x38c0818041020e 0xe0c1e483cd060e 0x241e1f1866f07aa 0xd6c2e4842b0d8d) (w 0xf7c35c86c106b2 0x10ac36145c989be 0x1b241cb86cb1166 0x1d342df8763120e)) (q (w 0x1afc03c85390e92 0xa84258442b802e 0x8ac12784870b3a 0x10ac36385db08a2) (w 0x1b2426f85030b92 0x1b041f183df120e 0x1afc365869b0d72 0x157403c8397002e)))) (q (q (q (w 0x1dd431685390e92 0x1d8c2df883f0f02 0x8ae32285570e9a 0x8ac36683d511dd) (w 0x11442ee42a18982 0x1ae436085030857 0x1d8c20687750c5a 0x10ac25644518e9a)) (q (w 0x1b042288855090a 0x19142ab83d50d72 0x1d343b1835b081a 0x964242848c8857) (w 0xf843d888c70cde 0xd6c20681350856 0x1b2c26082a10d8e 0x1d8c3ba862d07aa))) (q (q (w 0x1b3432285570e9a 0x12fa150c0170456 0x1fc222849f105e 0x1ae436085ab0c4e) (w 0x514035442b8d9a 0xcbc1d683b30042 0x1e643418131013a 0xf8433781070206)) (q (w 0x1014363864f0856 0xd5c1ac835b06ba 0x10445c80e30d96 0xe0c1ea83cd0792) (w 0x20e2081c6bf0d92 0x30e3d580c3017a 0x10341a482e3075a 0xf3418380410206))))) (q (q (q (q (w 0xa8436483830792 0x18b42df87630456 0x14e43ba874d0e92 0x5c35f807907aa) (w 0x12b424884b280f3 0x8ae1c188ba8207 0xa6435b820705a9 0x137c150c52504b2)) (q (w 0x23bc36643e1900a 0x101c1ae864f07c2 0x201c3c08763026a 0x1b1c365883f0e9a) (w 0x10ae26080790bca 0x1b341f587a50cdd 0x101c1ae864f07c2 0x201c3c08763026a))) (q (q (w 0x1b2c215883f0e9a 0x179436380170d7e 0x1740ad43e180f2 0x10ae171890282b7) (w 0x1b0c364815b0d7d 0x122c117855288a3 0x1494281818f0c06 0x18b439682d90a42)) (q (w 0xb6641f87810eea 0xb6427480ab11c9 0x1a6c36084510d8a 0x1b1c35e80170d96) (w 0x1dd437d83e10bca 0xd641ab883f0c0e 0x1d8c203835d0c9e 0x1cb216cc0790e9a)))) (q (q (q (w 0x4d441f87810542 0xa84274863e8543 0x1ae436082d905d2 0x1b1c35e80170d96) (w 0x1bec40383e10bca 0xd7432783590eea 0x1e43a68763080e 0x140c22288fa85b3)) (q (w 0x23521f0c7750c5a 0xd5c36183e109ba 0x1d8c203835d0c9e 0x179436386cd0e9a) (w 0x1e94408866e88a3 0x201c22882e9073a 0x1af416c87750df6 0x1e400b86bf0d96))) (q (q (w 0x23c061889e85b3 0x11461e483cd0636 0xeb4069833900d5 0x114440f8435074a) (w 0xe0c09a86310cc6 0x1144057841a88a3 0x1b241c184d309ae 0x201c15084dd09be)) (q (w 0x1d343b1840706ae 0x13041f388ee8543 0x123624a88e488a3 0x123426988d50835) (w 0x1b241c183e109ba 0x193c15086cd08a2 0x1d8c203835706ba 0x1b2c2f286c70e9a))))))))) (q (q (q (q (q (q (q (q (w 0x5c35f82d900f2 0x1e602e83b8802f 0xee2150c8850811 0xbec1d542d98656) (w 0x154c307871c87c3 0x14240e5818b0462 0x155c31684b30bb6 0x101c39485e90bce)) (q (w 0x162c098448d888e 0x162e15f86b68923 0xe361e780910719 0xe622cec2e90731) (w 0x1c9c36145c986da 0x180e18383ce8bbb 0x1032307c4970975 0xd6c39847ab8ec6))) (q (q (w 0x20161f4866e8f63 0x102a408c33708f1 0x20e61ad882f8e5e 0x115a42ac4950afd) (w 0x14742364457916e 0x227e0ed806e910b 0x14b2459c02702fd 0xb2c46948b7893e)) (q (w 0xdb418387789173 0x10ea3bcc3cd079e 0x1b1a459c43d1166 0x22ee1ab835b10ee) (w 0x234e35b82750cc5 0x1fb2477c3d5100d 0xca425b48fb88b6 0x145c12988b29213)))) (q (q (q (w 0x12da129c43d110e 0x15c327849706d6 0x15fa485c01708b6 0x94c22284ad090a) (w 0x9d435b457f86b6 0x102c09c88d2921b 0x131c26e851d0a26 0x111425685fd06da)) (q (w 0x155c3ba8621002e 0xd6c3a687630c8a 0x5c2bf87ed0822 0x19142ab86cd0d92) (w 0x17f61b683c88aff 0x1af442d83191135 0x1adc09c8663075e 0x1b1c1ad857f081a))) (q (q (w 0x1dd437d80171216 0xe7a2bfc74d0ec6 0x11e244dc3790152 0xdc447f48d3892e) (w 0x235c44d83990692 0x107445848ff85d2 0x22fc097840c9217 0xd6c3a6876305d2)) (q (w 0xeac061840c917f 0xc1c192872105c6 0x1114256848508f2 0x1032487c35b0fda) (w 0x243c1d786630272 0x1b1c1ad88bf0d7a 0x15fc361841d1216 0x1d342de85570ec6))))) (q (q (q (q (w 0x1afc42780170c8a 0x22fe01f81ba8aff 0x101a487c0c507c1 0xcc440f491187be) (w 0x5c489c45b103f 0xa4e14988be922b 0x201245fc9151215 0x22fc46f4805826e)) (q (w 0x15fe35f857f07aa 0x145c0eb819910dd 0x116c29984b909f2 0xf2245fc4950f92) (w 0x1e9c299438d871a 0x1264299490b8936 0x4dc33782b5122b 0x1d343b1840d0d6e))) (q (q (w 0x204c35b491786b6 0x12e427c81d710de 0x12543e4845b0a66 0x246e48b86c69233) (w 0x120a48ec0171232 0xa4e1e7890b0526 0x246a485c2750a2d 0x213c48e841d10aa)) (q (w 0x23ba42ac57f0d7e 0x23be1f5866f026e 0x213c35f857f10aa 0x1adc222890a8aff) (w 0x184c09c84ad0cc6 0x115a42ac55d0e62 0xd6c42a491b831a 0x247600b88fb0d8e)))) (q (q (q (w 0xe1448fc1070799 0x1e66479831b0f32 0x23ec36384871239 0x19ba479c0170d9a) (w 0x201c1f187998f32 0x116c21d82fb0d9a 0x198c09c8017083e 0xcfc22d8639075e)) (q (w 0x1b1420f88f3002e 0x184c3c384ac923b 0x4e433183af0aba 0x1e1e1ad8017067e) (w 0x247436384870f62 0x1b34362841f11e6 0x1f402c854691e7 0xc3cc407d8ad6))) (q (q (w 0x1e1403e80c3026e 0x27426384cd09ca 0x1af41d283ab06da 0xb8c17482ed05ce) (w 0x1b043f68445085a 0x1b3400b869b0d72 0x1dd431087e30826 0x1b1436488f30d86)) (q (w 0x139c10884c88f33 0x1b042c185530352 0x139429045838d36 0x112c2c185ad07be) (w 0x11bc25684b10386 0xd6c243830d0892 0x1ae436086c71036 0x157431b86130826)))))) (q (q (q (q (q (w 0x20fc30387750c42 0x221404045838d8a 0x170c22c82e90682 0xf7c2d587850c02) (w 0x104c206880706b2 0x18843f1855d0bc6 0x20641f86070eea 0x1af4174885b0739)) (q (w 0x4e433186b7075e 0x160c25487990102 0x23cc361874d0ba6 0x140435c86c10d9a) (w 0x213c35f86c9002e 0x94a040c57f0d8a 0x16fc47f425388b6 0x29443e44598ba6))) (q (q (w 0x116418383d101c6 0x143c26e84c706da 0xba421684450a2e 0x156434d86b90d82) (w 0x131c3f4842c814b 0xe9c1d5836d05c6 0x1de4071856b013a 0x1d3400b80a50d7a)) (q (w 0x181c3ba86210fc6 0xb52052c413107e 0x198c35b82b504ea 0x4dc09c83ff0cde) (w 0x94c36180a5026a 0x20441b80a5802e 0x1b2435f884f083e 0x15fc362855d0bc6)))) (q (q (q (w 0x145c242888884a7 0x1adc15a82750a66 0x4dc09c866f0cc6 0x1574309801704a6) (w 0x20405286c706b6 0x213c2bf86c5083e 0x2422052c6c90d7e 0x18e41d083c9093e)) (q (w 0x14ca129c45b0876 0x19bc24282b5856a 0x103409b87870d6e 0x142c45745c386b6) (w 0x9942884601888a 0x1cbc2e1478789f2 0x5c19f82530d8e 0x5c42a7857a84a7))) (q (q (w 0xe7418681890032 0x10b4219889b0b8e 0x1ae436082e908b2 0x5c62e984130d36) (w 0xd642a883910b59 0x28404f8059098e 0x15ac26e840d100e 0x1ae4360852d11b2)) (q (w 0x18842ae85e30d36 0x127c41b409f8eea 0x198c071809f0272 0x5c435e83af0ef2) (w 0x178c3f186210c0e 0x15743a68775107e 0x29412986c30826 0x1afc36480170102))))) (q (q (q (q (w 0x15fc362841f109e 0x1b1c24388548103 0x1b1400b88bb11f6 0x27403e409f8d9a) (w 0x1e1417182ed0756 0x13942228359085a 0x131c26687ed0816 0x21d4337836d026e)) (q (w 0x18840b886bd07d2 0x1d343ba85e30fc6 0x27c36184130aba 0xcfc34d86b90d82) (w 0xf5436286c9002e 0x22ec431407d8d9a 0x1af204fc3d5002e 0x4e40b88663075e))) (q (q (w 0x1d343ba88070fc6 0x5c03e809f0d86 0x23bc1ea86c50d92 0x213c35f857f0102) (w 0x20618c882a80fb 0x27e3ba8621098d 0x1f436683d91199 0x219c26440a18d92)) (q (w 0x3dc10a84dd0c7a 0xafc13a86b50a26 0x121433186b70d66 0x102c42a813910d2) (w 0x213c47d86c706b6 0x1d343d6855d0bc6 0x1b341ec87750c42 0x29600b807d0d92)))) (q (q (q (w 0xdb4406830711a5 0x1f4366833f10ea 0xc1c4564171883a 0x3dc222863d095a) (w 0xafc13a86b50a2e 0x102c09c86630d6e 0x10740b886c706b6 0x178c30987ad014a)) (q (w 0x1af4427855d0e9a 0x1f436683d90142 0x221c43740a1802e 0x5c60e78896814b) (w 0x126c129c2b90a65 0x116c198875a88b3 0xb7445a457f917e 0x16ac22285f50a1e))) (q (q (w 0xf5c47e82e50206 0x146c23486b90d82 0x1b1c1ad83750852 0x174c31088cd0afe) (w 0x1d343ba86130b7e 0x1b2403e80170aba 0x15fc00b41038142 0x14c43fd85de8aff)) (q (w 0x177e45486b68b87 0x13e4437845f0a2e 0xf6c33784590b86 0x126407c45f587aa) (w 0x102c09a86310cc6 0x1af42fa855d0bc6 0xd6c00b807d0206 0x3e6050857f0d8e))))))) (q (q (q (q (q (q (w 0x145a081c3750b39 0x125423084b90332 0x145c13986b68aff 0x1b1c24284ad088a) (w 0x1b1c1ad82db0afe 0x170c27c886f0afe 0xf541ed866f08b2 0x157430980a1002e)) (q (w 0x13e4437459d80fa 0x12ec3e481cf0b87 0x11e423d83290656 0x107446f84950afe) (w 0x5c05080f90b3a 0x3e60e782088143 0x826231816509f9 0xd6c24384c30a91))) (q (q (w 0x202c18486c71036 0x1b14364807d07b2 0xb9c01b85a28987 0x104c216847305da) (w 0x18f4261845b0d86 0xdec3d687e30c0e 0x1d343ba883f06e6 0x1a6c35c86c11016)) (q (w 0x1b1418486c9002e 0x130e222807d07b2 0x1b3426187ed002d 0xae443745498142) (w 0x19bc299857f856e 0x17942cec3d507b6 0x1b1c1ad84ad090a 0x152400b845b08be)))) (q (q (q (w 0x1f42ae8613088a 0x69c1bd85508beb 0x210c2d686b511e2 0x1a6c35c86c107ae) (w 0x1e66236848508e6 0x1af43cc85b31015 0xb8c17482ed05ce 0x17d43618413085a)) (q (w 0x1eb43f186210c0e 0x1b243a68775107e 0x1f405086c50612 0x2922d9c4450a92) (w 0xc1448d40a58942 0xd6c39084b1095a 0x1b0424280a50d8e 0x29621485010d72))) (q (q (w 0x12dc21d8357114d 0x16740c9843e860b 0xc14363872105c6 0x143c28b84f9014a) (w 0x99c35b419387ae 0x132410a86b304cf 0x1ad4287851709ba 0x104c23684851086)) (q (w 0x188430381930d86 0x1dd441f86130b7e 0x107c364855d0e9a 0x1f405086c50612) (w 0x64e2d980170a92 0x2244182c3050d8d 0xdd41b986bd014a 0x202c30985bf0f5a))))) (q (q (q (q (w 0x107c364855d0e9a 0x1f405086c50612 0x16cc28784f90326 0x3f2052c549002e) (w 0xa5c2af85990f5e 0xa0c35a81a90b02 0x143c26e84c9041a 0x38c0d181c7006e)) (q (w 0xdec1e0846d08e6 0x202c3d686210c0e 0x104c3a68775107e 0x16cc0c980a50d86) (w 0xc2436480170a92 0xde03e80a10d8a 0x23da050c3731149 0x50435b864f06d6))) (q (q (w 0x116c1d786630616 0x179446686c70d7a 0xf6401b86c9002e 0x4d403540a580fa) (w 0x19bc2bf853081fb 0x19ba0c9c3d507b6 0x6a61ea83db08b2 0x1214337857f0a69)) (q (w 0x179425683d507b6 0x1574363861306b6 0x1114285845b08be 0x294366803700fa) (w 0xf5448b4283802e 0xcc448c43738bca 0x5c1b986c70eb6 0xdce05286cd0506)))) (q (q (q (w 0xd5c1ad875b0d8d 0x198c318873086f7 0xdec00b8037075e 0xb9407d85a288b3) (w 0xe641e180770166 0x188c2e987ad0736 0x233420883d7099a 0x116435e863906ea)) (q (w 0x22e416586b30d6a 0x1b041b98683059e 0x1f419f869b0d72 0xa0c05286cd0d92) (w 0x1c84252830480ef 0x10ec44582e310de 0x29436680170f0e 0x2ce3a685bf0506))) (q (q (w 0xd2436383570979 0x22cc17181910e42 0x16fc059843b087a 0xa0c03b841f0e9a) (w 0x133430f883e80ef 0x1af431c83750822 0xdcc34188b908b2 0xcfc03b83090d8a)) (q (w 0x29436686c900fa 0x125c47240778506 0x1b1c1ab835d0c9e 0x178c1ec85e5080e) (w 0x23a2052c07d0aba 0xebc24c866310b2 0x142c03e855d0bc6 0x5c01b80a50d9a)))))) (q (q (q (q (q (w 0xb9c3cc88e88167 0x104c366842d05da 0x2cc36284c30612 0x1eb42ae85e3088a) (w 0x181c3ba86210fc6 0x1af41d78663107e 0x1b0c3a685d30206 0x5c364807d00ee)) (q (w 0xad433740b3806e 0x101c09e83d50d6e 0x1b3424c837b081a 0x198c2ae85e3014a) (w 0x174c08186bd075e 0x1f403b86c30e9a 0x2cc01b80170d92 0x193c10384be814b))) (q (q (w 0x3ee0a083570d6e 0xf642c1830b080e 0xebc331855d0bc6 0x1d342e981030d7a) (w 0x12140598037002e 0x20fc303841308da 0xc2403b86c30d92 0x2ce03e80a50d8a)) (q (w 0x174c081878b0d79 0x1f403b86c30e9a 0xde00b80370d92 0xc2417682e70f31) (w 0x543cc41038826 0x40c1a4843306b2 0x104c05986cd006e 0x181c05286c50612)))) (q (q (q (w 0x16fc3d687e30c42 0x1b0c3a68775107e 0xde364807d00ee 0x106431c83a1015d) (w 0xd5c25d40778e4e 0x1f6204840707fe 0xd7425d81ff0c9d 0x221c45940a586ae)) (q (w 0x40e1c484da8167 0x64602e82d910f5 0x174141c3e710f5 0xd6c2438728856b) (w 0xdce0ee8530860b 0x1ada1bdc4850a5d 0xffe11d886f0566 0x134c363845b0835))) (q (q (w 0x1b14222850b060a 0xcdc19683c8860b 0x1eaa252c38308b3 0x1804337861b0f4a) (w 0x117c363857f06b6 0x121c46144c388b6 0x116c21a86c709a6 0xcfc22288751176)) (q (w 0xe941ea86cd0d8a 0x198c318830a8a93 0x160e00b855f875e 0x235c31e83591031) (w 0x174c3d68309080e 0x15743a686c50bc6 0xdc34d86c1015e 0x160c35e884506da))))) (q (q (q (q (w 0x2bc01b458387b2 0x1b1a2ccc84506da 0x201c182840701f6 0x15642df89070bca) (w 0x198c2ae874d0bc6 0xe0c1d784a5015e 0xdc2c186bf002e 0x1cdc3dc842c81f7)) (q (w 0x1b0c17483990ba2 0x1741b683190772 0x22f2182c6bf015e 0x1724269459d86b6) (w 0x1b0c20d82e90b67 0x1674363845b0beb 0x15743a686130ba6 0x111428583050d8a))) (q (q (w 0x1af401b8583002e 0xf7c1c0430581f6 0x1d342f285bf0ba6 0x2402300c35b05d2) (w 0x1dc36182e90c8e 0x3ec35e8037067e 0x13bc48d461b860a 0x167430089110962)) (q (w 0x184c2f1835b090e 0x1d342e985bf0aba 0xf2422c89088963 0x1acc058884e89df) (w 0x198c1cd851104d2 0x13bc318836d099e 0x1afc203840d07aa 0xd0447183988c8f)))) (q (q (q (w 0x1214055846d07be 0x10443238357096e 0x130419f86c30c72 0x191e36286cd0d7a) (w 0x14823c3c9110701 0xd5c2ae86370fae 0x1e941ef863e8f4b 0x134c26e878706b2)) (q (w 0xba420d839906da 0x12c436386470852 0x18dc2df85d30c0e 0x15743a6883f0bc6) (w 0x1af4182861b0d8a 0x1b04366858301f6 0x1304280869b0d72 0x198a07dc017006e))) (q (q (w 0x5c1d784991132 0x10b2182c03701f6 0x13542e884110e6e 0xe2c17480930732) (w 0x64405786c306da 0x64635e84f3088a 0x16642df85d311f9 0x1dc36182e90e9a)) (q (w 0x5c07d83b50322 0xc1435e833f006e 0xf543e486c680ef 0x5c279859900ee) (w 0xc1435e803701f6 0x1dc15a86be80ef 0x1de01b80fb002e 0x13cc2f288d50d8d)))))))) (q (q (q (q (q (q (w 0x64601b80fb002e 0x13cc0c888cf05bd 0xad601b80fb002e 0x64c0b288690449) (w 0xdb41c3880b0ffa 0xad420d84d309aa 0xdc07d801709e6 0x17d20c9c0770d8a)) (q (w 0x174c0c986bd056a 0x3ec00b84f30e9a 0xa0a0c9c077006e 0x177c2884283894a) (w 0x21ec29881dd0986 0x3ec279819107aa 0x21e20c8c017006e 0x106c17484d306da))) (q (q (w 0xa0c35e81910d86 0x13cc03b81930d7e 0x1de00b803701f6 0x101c29083570fad) (w 0x3ee1ec85e30c6e 0x116c0ca84dd0aba 0x1dc00b85e50d8e 0x121446e419187b2)) (q (w 0xd6c2ce84ad0d8a 0x1d3436386130f5a 0x5c222845b0aba 0x202a0c9c3d9006e) (w 0x656362841b11d6 0x946128885d0d65 0x74c35a81270c69 0x38c23f87a70362)))) (q (q (q (w 0x1b340c8846283a7 0xa0e00b80770ff6 0x74c0e783310975 0xd0420581350bbe) (w 0x11e423f8411085a 0xdb41df83bd060e 0xa0c0ca80af00ba 0x1dc00b80370a26)) (q (w 0x1eb42ae85e307b2 0x1b0c3ba87e30e9a 0x17622286cd0322 0x2bc1b684cf11b5) (w 0x74e1b68874832b 0x12140ca86c51016 0xcfc02e84dd0a42 0x1af41ec8077006e))) (q (q (w 0x1d343d6855d0c6e 0x1b3202ec6cd0322 0xf640ca419191ea 0x6644764283806e) (w 0xd5c1ae84bf0c9e 0x64436382b5880e 0x137427a8521090a 0x18dc02e850f0a2e)) (q (w 0x5c01b855d0bc6 0x17636683d900ee 0x168a0c8c4110b65 0xddc1ac8031002a) (w 0x202c2f8863d06de 0x1eb42df83d90612 0x12140ca40318e9a 0x1b140c884dd0a42))))) (q (q (q (q (w 0xba421684310062 0x18dc2e987ad0fc6 0x15743a687750d86 0x1ae436084450326) (w 0xc61ec80370d36 0x64603b850f002d 0x137429084850505 0x157431b80310322)) (q (w 0x64e3a687ad07b2 0x1b1424380fb0d8d 0x64426e85210326 0xc41ec855d0c6e) (w 0x1522018c6cd00ba 0x1761c1822b08a6 0xc407dc4530d7d 0x8341284191806e))) (q (q (w 0x1b1c489841b09b6 0x14840c886c5090e 0x143c28b84dd04b2 0xe0c1d3809d00ba) (w 0x1b3403b80170456 0x18dc01b80310d7e 0xd3c458405d8aba 0x111422d86c305d2)) (q (w 0xc435f801711be 0x17435e87750fc6 0xba42d980368323 0x11ac05283488327) (w 0x13d4290886f090a 0xba4216819309ba 0x116c23086c30836 0x644362859d0d8e)))) (q (q (q (w 0x1b3401b8017088a 0x16fc2ae86370c26 0x1dd43f1874d0ba6 0x1772052c05d0d7a) (w 0x177a0c8c2e305d2 0x12e41ab834902e2 0x13742908485096e 0x1794363850f0a2e)) (q (w 0x1b3403b80170322 0x16fc2ae8637006e 0x29402e86bd0e9a 0x121c3ee852080bb) (w 0x18dc3668077002e 0x17436280a50aba 0x148424282b480bb 0x143c28b84dd09ea))) (q (q (w 0x18dc052805d0d8e 0x5c01b855d0bc6 0x1b0a02ec6cd00ee 0x1674362815b0c02) (w 0x1b34260869b0d72 0x8ac35e855d0c26 0xc435f805d07aa 0x2962228077006e)) (q (w 0x130434d86b90701 0x1b0c17486cd07be 0xf5411586bd08b6 0x1d342df85d300ba) (w 0xdc03b80310d7e 0x56e00b80a50d8e 0xba40ad83590c7d 0x294363845b0d86)))))) (q (q (q (q (q (w 0x174c26086b90d82 0x1af436683df0e9a 0x5c02e83d50456 0x1dc01b80310d7e) (w 0x13040c88902814b 0x56c25886c482b7 0x140434d86b90d82 0x1b343a685d30982)) (q (w 0x1741ea822b0d7a 0xdc01886bf002e 0x13ba0adc0a500ee 0x1b0c0b188b3099e) (w 0x1ae43c382e90bbe 0x99c35f84c10d36 0x145c287855d0bc6 0x1af4052815b0d8e))) (q (q (w 0x174c36683d50456 0x1afc02e874d0b7e 0xdc018801700ee 0xba405584b682e3) (w 0xd6417085c508aa 0x56c363817106ae 0xf7c11586bd014a 0x1742e9860707aa)) (q (w 0x1ae4360874d107e 0xc435f86cd0982 0x1a2018c03700ee 0xffc1bd405d80a2) (w 0xd6c2ae8613095a 0x143c22285130ff6 0xc401b807709e6 0x128429740a5802e)))) (q (q (q (w 0x1b1c2ef83ff0157 0x13cc28987fb014a 0x5c01b80770062 0xc632484d2802f) (w 0xe6401bc30701e9 0x1d1a03bc375101a 0x1bec3a840a585ea 0x20441c640f58bb2)) (q (w 0x5c618f835082b7 0x174c203835700ed 0x1af42ae874d0bc6 0x64600b886c80ef) (w 0x1da0c9c2f50875 0x1de00b86bb0abe 0x5c35d83130321 0x178c20383570323))) (q (q (w 0x1b3403b86bf0aba 0xd5c01b40778d92 0x1eb42038399077a 0x15743a685e30ba6) (w 0xdd401bc0170d76 0x1b243c586bd032b 0xf241d087468457 0x5c35d83e70626)) (q (w 0xf9c189838c84a3 0x8ac35f825104cf 0x1de03b80170d76 0x2302115c1d50375) (w 0xc1c191880d0186 0x104c21640c386a2 0x1dcc128c2e30d86 0x9441d242838696))))) (q (q (q (q (w 0x2034128c36d0b96 0x201a15ac283060e 0x1aec15a86c50186 0x1dd43f18445002e) (w 0x30e3f686cd0d92 0xc543b9841d1055 0xc1c12883bc856b 0x162c35a42518506)) (q (w 0xe9c12a86b3042a 0x104c26384c906da 0x145c0c984dd0d86 0x107c12884450a1e) (w 0x5c35d82b50d8a 0x1f8c3a687ad0186 0x30e36487750c42 0x110a128c30706a9))) (q (q (w 0x64c22f83ab0046 0x2194061402385ea 0x8b427840c380ee 0x1b22116c4c7099a) (w 0x24342894195832a 0xad624d852e84ab 0x1af207ac0f50779 0x1aea061c0c3032a)) (q (w 0xa0a0cac0170f7e 0x1f8c318831310a2 0x1dd433184450bc6 0x107c01181930aba) (w 0x1af417a81950d8a 0x8e00b86bb0d92 0xf4c0718415109d 0x2c44554193863e)))) (q (q (q (w 0x1acc0c9836d109e 0x5c35d831f10d2 0x178c3bf85ef0e92 0xe34402884e8327) (w 0xc7c1cb8193032b 0x1afc00b86bb0046 0x102a0c9c0770186 0x5c41ab8193032a)) (q (w 0xe5c00b86bb063e 0x1dc06186bf0046 0x145c13480b28327 0x148426e82548167) (w 0x2cc22d86c7090e 0x18dc40386310cc6 0x99c36686c50aba 0x8c1cb8193083e))) (w 0x1afc03b80170d76 0x238186 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(11,95666102321231),(17,75264561535569521573347420),(18,118761685926023),(24,1099011914909565142),(26,827043686533885362014318616646),(27,52592995943108187360256082),(42,1139505824017891476),(46,6494033124652764766344),(59,75264561472519126790160476),(60,1094503917571096750),(62,871582634145186394437883494431),(63,931043344366755122988932989012),(64,139103993348315),(70,1089990971088363718),(79,4722888963654916227154),(80,2332724719933924086383570313297926),(82,15503909071),(85,1139544862318100653),(87,133606435078318),(97,75264561278839051764072539),(122,515045621722285518474558718026),(124,7084346957107501006992),(125,1094503916497125466),(126,936828446482432033),(129,1094498968963268755),(135,1572959),(139,981886983952629915),(140,117661569892447),(161,968361341596418201),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,8929282601847367581898),(174,14905419600110310195234),(175,95117554827398),(176,99515601338502),(180,194621209362531),(184,129207314809039),(185,1324114368224616454),(191,819750800968704134),(192,1035927981128999046),(200,986402679281418334),(212,9335110942878587396187),(213,1342130966025822218),(221,837765199746654346),(222,1053944578930204810),(223,1053944579064422538),(233,1035946675981107283),(260,9298262528115334783206),(263,16616688732438838669006218255830958086),(265,138555110105277),(274,837769598330101906),(275,1089971177462849682),(276,1089973376486105234),(277,1067455377946534026),(278,921139219441970303187357958226),(282,837771247731761298),(295,1787984033285210178),(296,13893156939),(297,1139540462862180509),(303,1116998264529805337),(307,1139543761330290895),(329,76473229078274415552708782),(330,129206576603275),(333,14020088512500382261301),(336,38689094629932990963384342),(346,1139544861915447469),(364,1094504467595583709),(365,1139540462862188701),(366,194620672491619),(368,1805998431794692162),(375,12027664488512367419398),(376,12027736546106405347334),(377,1139547061006073971),(389,8389353504),(391,896368328807712184897381187659),(392,1486246157188947978),(441,1139544862049927341),(446,12470404365078758055954),(447,34458149440711615975153682),(454,1089992070801309898),(476,1094504467595583690),(483,986404330831208603),(496,1040450275608019079),(498,307039356319764441765111152668),(513,113261375897695),(519,1715941832947007520),(522,10551929453568162258970),(523,27808651491856696322809878),(525,15705358563),(526,16242229475),(527,16242262243),(533,103371828443077428936163415),(548,13577380161132188983369),(552,1139547061341610099),(553,1094503916765896878),(555,297137347494842347175432175656),(556,15906595026),(562,1117025214578606288),(582,174245177351906528020343124732747532861474),(583,1639371844329750572),(584,316941063208379509286795165718),(585,1639378441600868396),(630,13724918087124272185396),(632,13724936103172250435636),(668,28992077918),(675,14351864145614343323654),(677,14499438098204019736582),(678,14315123789751604543522),(679,14942159955973048975366),(680,15089733908562725388294),(681,15089887040847405711394),(682,3449143),(683,3481969),(684,3514655),(685,3547451),(686,27717009502),(688,3547421),(689,3383583),(690,2842911),(691,2547999),(692,1121530462063755417),(693,4722789838828884672534),(694,14499591230488700059682),(695,14647165183078376472610),(696,14794739135668052885538),(697,1769969634775728194),(698,3187043),(699,1139547611231617208),(702,3350823),(703,1139514621251879069),(707,3350833),(708,2332704912893443004169322554933270),(709,1532078),(710,3547447),(712,3383611),(713,3416379),(714,3039547),(715,1121528814205984976),(718,111225898334040836727963727),(719,711649014735487006),(720,3187015),(721,247613397955916365074981273606),(722,3252579),(723,13892198475),(724,3318099),(725,1824012830304174146),(726,1837523629186285634),(727,1035908187906162790),(730,3187019),(731,936860333661888648),(733,3383631),(734,3481935),(735,3514703),(737,9335174032306101125288),(739,576508585757302815),(740,1540347077346385990),(741,1040450275608510671),(742,2842967),(743,104575551798932479471476767),(745,3514711),(746,3383643),(747,1695815),(749,1693419988130340967),(752,8523377662784412475530),(754,576522881019379791),(757,16175161551),(758,10551947470165694996502),(760,826976288808761382545797021775),(761,15975443367817631907869),(763,3383655),(764,139103993290962),(765,594280738511653838059383537734),(766,120960977551443),(767,1058466873409249419),(769,120960977158219),(770,37783396492999086157127754),(771,3416427),(772,3481963),(775,132506923434160),(776,810746350761476242),(778,13651153631026661179442),(779,24764219486),(780,2596428236361126785955893902704710),(782,3039601),(783,3416435),(784,3449203),(788,13960339595),(790,3449209),(791,1117010919182352567),(793,14832763087),(796,1044962122311319758),(797,134156726853715),(798,1558314196654440474),(800,133604756594787),(801,1135043461848514770),(802,28455207006),(816,86871619919896),(832,132505983910064),(846,1585329197549879313),(847,837749804301860922),(849,1053968769527734371),(851,981864992377716826),(852,1139547061341700304),(854,2454431560583631633385445453561890),(856,1135006073687965820),(893,3449175),(910,1639378441399517228),(911,1504246261309063238),(912,1504264403250921542),(913,4722726788434101485590),(914,13893189777),(915,1094503917638443206),(916,4169450606599028310096),(917,38690238422652149052342320),(918,576527280542302264),(919,23690477662),(920,70375053066272),(921,316941063208289452138929848346),(922,20771479616325677961960456857401491490),(924,1914086473058533414),(925,576527279736995896),(926,4722911482203815600222),(927,1058466873409683663),(928,13892149319),(929,1117024664487215302),(930,118211393175687),(931,1695942),(932,3547423),(933,13893156945),(934,28723642462),(935,13960339527),(936,12618509808945588789330),(937,14631026783),(938,1094477525801844870),(939,1085493968060866694),(940,139104596893867),(941,1139543212648366288),(942,1121523864993988761),(943,1139547611231699122),(944,1581086),(945,3514721),(946,119861130018911),(947,707150362641645626),(948,2892123),(949,2842939),(950,16913006721),(951,1134987379708313724),(952,105562915291270),(953,1040449725382910154),(954,28186771550),(955,139102919450778),(956,7505387898412236316570225952514146),(957,2810143),(958,28412966809694823701012506),(959,3383639),(960,3416445),(961,11548112178695171801122),(962,1747451636638875714),(964,1094504467595583658),(966,3416411),(967,127008023118031),(968,1139547611231748312),(969,139104395854000),(970,16644571265),(971,13208413754460270542886),(972,276899940508884174517193856664947793233092460054904838),(973,14362591327),(974,8633787858466026315806),(975,8929278060856559296607),(976,711649014735487071),(977,1058470171138973869),(979,129206173802669),(980,120410080493651),(982,3514715),(984,576522881019273248),(985,9298275992726473170974),(986,14698537158),(987,14020088509750730776605),(989,1058466323385409671),(990,129207784136843),(991,129207314800838),(992,1139543212648317098),(993,13825720415),(994,129206240657503),(995,4722789854223926706202),(996,1139544862318485724),(997,139102919475402),(998,114363102093451),(999,11678236767),(1000,128653464518751),(1001,139104060407989),(1002,7121204408759574691976),(1004,11437373169657520209951),(1005,114852675792884724251983932),(1007,932356734974050438),(1008,1094495120404332698),(1009,3449191),(1010,127008023109834),(1011,864776898751209531),(1013,968389382498336903),(1014,1135044011537268952),(1015,120410416431258),(1016,1121530463741853912),(1017,14698545359),(1018,3023201),(1019,139103993290906),(1020,1058466322915647686),(1021,136905573990569),(1023,139104597278923),(1024,14698561690),(1025,72544035462848368903880798),(1027,70375053164576),(1028,4722789871818260496410),(1029,38689574254288856049926223),(1030,68725584314442),(1031,7505387856700126030729720984199195),(1032,129207784677578),(1033,1085497268139204777),(1034,13356005721448725102666),(1035,1121528813870252208),(1037,594281947437473454887581499466),(1038,12987440181874631884892),(1039,16175136989),(1040,23287824478),(1041,86441664356061815668711446),(1042,1040449725517127830),(1043,2028456387322359815825276063072266),(1044,13960339531),(1046,139103993348303),(1047,576512435524599840),(1048,13577380161132188991567),(1049,576512435457097757),(1050,12987084340326176464928),(1052,4722875441310759247904),(1053,1630433372470599754),(1054,38689094625413994817773590),(1055,27918336094),(1056,108207716328588271648784454),(1057,9335115453625107456091),(1059,594281947437473454887313047612),(1060,25569525854),(1061,4722929496601989464156),(1062,15200693646216236204092),(1063,1425438),(1065,8966176068551625236614),(1067,4722789853673566847002),(1071,113813011087441),(1072,113813010128967),(1074,114907555807324),(1077,1040449725382639694),(1079,98967724851368),(1080,1040455772629418119),(1081,134156726722611),(1082,1035946675981140174),(1083,1121528813870358736),(1084,576512435189071942),(1085,1139547611231781084),(1087,15906496714),(1088,62476312257366017395436925937101897794),(1089,13208413754460270772294),(1091,1121523315976634537),(1093,1121523315976364201),(1094,1121529913046130869),(1095,15772287183),(1097,11677212689),(1098,11678122017),(1102,129758144512221),(1103,7674696811761380884625),(1104,1062977069368328304),(1105,120960977158227),(1108,1121502422503899308),(1112,132506923581659),(1113,8560329705972183711912),(1115,139104597450972),(1122,1139545411738632373),(1123,1139547061408858332),(1124,9298276039463637147858),(1125,901329760961728956335557001259),(1127,1139543208553586779),(1128,139104396050640),(1129,132506923581642),(1136,13466573562360965169186),(1139,972895730301067417),(1140,12987291524601739968537),(1141,134156727894099),(1148,133606434783315),(1154,968389381894381703),(1157,1121523865061171353),(1159,1040450275608289415),(1160,12987084357369613426768),(1161,136905372786909),(1162,139103993299132),(1167,990912328638898323)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce18f887f08f1 0x1d3c2164193883a 0x104c00b86bb088a 0x1ada0cac7750fc6) (w 0x23a433181951216 0x1b24362855d0bc6 0x1aec35f86c30326 0xd5c2034193802e)) (q (w 0x15742f18193032b 0x8e03b80c30046 0x56a03bc8291019 0xfa41e740c3863e) (w 0x95600b886a8327 0xe6c1cc801b05e1 0x101c1ab888e8037 0x1d343b180170d76))) (q (q (w 0xb7e43282548507 0x234a178c49508c9 0x5c435f4305862a 0xbd41b28742867f) (w 0xa0c20f82550046 0x3d212ac0170d76 0x1aec1a88375060e 0xef207ac6bf002e)) (q (w 0x1dfc2ea83990e82 0x3d41ab84070bc6 0x5c35d86bf06ea 0x3d636486bd0322) (w 0x3d20c8c4df0a49 0xbba07ac25510ca 0x10bc2b9801d0b62 0x200c223836109c2)))) (q (q (q (w 0x1ae436086c70bf6 0x1dd43f186c3002e 0xbbe414846c84ab 0x9542328341890a) (w 0x104c00b86bb080e 0x20fc303855d0bc6 0x1b241cb86cb0d86 0x6562ae85e3032a)) (q (w 0x122425781c308dd 0x10bc2d5818702ba 0xd8427084e30a12 0x1b043638803088e) (w 0x184c209869b0d72 0x1dd43f1855d0c56 0x956361883f0c0e 0x11b423780390b45))) (q (q (w 0x111422684b7090a 0x10b41b883790032 0xb8c2198399073a 0x101c1ab8255103a) (w 0x1ae436081950d7a 0x104c00b86bb0d36 0x1d342e9855d0bc6 0x20fc30387750fc6)) (q (w 0x1b2436286cb0d86 0x8e011828301ea 0x3d615982af10dd 0x5b6227816d085d) (w 0x1da0cac0f50a61 0x3ec03bc0af06da 0x5c35d86cd0046 0x2be397840706ae))))) (q (q (q (q (w 0xda07dc31500f1 0x2bc35e833f11f2 0x8c397840706ae 0xef2057c0170d76) (w 0x1e3a141c8150c76 0x20a4141433f86ae 0x16ac31384ec8507 0xe0c14186be869f)) (q (w 0x181c29084dd09a6 0x1d3441f86370f5a 0x1aec3c7841b0aba 0x1b1c3628487002e) (w 0xd3c1c9875086e3 0x18dc2e985210466 0x1b04423855d0e9a 0x121c00b86bb0d72))) (q (q (w 0xdc435e86c70d8a 0x1cbc203835706c2 0x8c26086cd015e 0xc541dc40af8d8e) (w 0xd4419587fe869f 0x1aec203835709e6 0x21e21b8c72f002e 0x5c35d835305c6)) (q (w 0x1b2c1b880ae86f7 0xdb401b40af8046 0xa0a1b8c6bd1192 0x101c290835709ba) (w 0x178c31b87ad0c0e 0x121c2ae874d107e 0x1b3436383710d8a 0x1e2141c0170d76)))) (q (q (q (w 0xc3c40d4079863e 0x1e142ba85b502d2 0x101c290836109d2 0x20fc2f186370c0e) (w 0x1e436284870aba 0x10a416f82830d7e 0x5c35d86b90d82 0x1b3428086c70982)) (q (w 0x7aa03cc023015e 0x121c25781c90316 0x1dc2c386c5108e 0xd5c1b183610b5a) (w 0x184c31584070a12 0x200c2ae84e90bc6 0x5c35d86b90d82 0x1de36386c3088e))) (q (q (w 0x106c26984dd1005 0x1dc35f838308a6 0x1e401180af0d9a 0x149c0e484ae80ef) (w 0x16ac0c3873502ba 0x14242088361085e 0x18dc3f184d3080e 0x13ac2f186130c56)) (q (w 0x1dd41b6836f09ba 0x1b0401b88030aba 0x1b0c223869b0d72 0x10ac1a542838d8e) (w 0x178c2e9840706ae 0x1afc18f855d0e9a 0xc3e26080170d76 0x14240e4818b0aa5)))))) (q (q (q (q (q (w 0x18ac1b085ad095e 0x1ca427584e90c26 0x121c401855d108e 0x1af4141830f0d8a) (w 0x1e4361844700ee 0x1a6c35c86c10d9a 0x1de05786c70046 0x1aea03cc4190e85)) (q (w 0xbba07dc01701f6 0x18940b4807f0956 0xd843c282e10aea 0x18ac303840706ae) (w 0x157441f836f0bc6 0x1b0407d86c5006e 0x146c36384c10d72 0x1af400b86bb0852))) (q (q (w 0x1fe1ab87f2806f 0x1afc39780fb880e 0x5c35d82df006e 0xde0118077015e) (w 0x3dc20888eb077d 0x1adc17187610bf6 0x1d3426e87ad06a6 0xd5c2c586b51006)) (q (w 0x5c35d872f080e 0xb8c42f848c8507 0x106c4208469063e 0x176c26e84d30822) (w 0x178c2f385f70c5a 0x1b0c363869b0d82 0x1afc1c1851b01f6 0x3ee00b86bb0506)))) (q (q (q (w 0xa0e3a687ad0781 0xb7e40186410bf5 0x1d3416f85d30b91 0x101c1ab835305c6) (w 0x1af400b86bb0e5e 0x2bc03b803701f6 0xc5439240238046 0x1dcc19684b6806f)) (q (w 0xe9a03bc36508b6 0x1f442740af870e 0x15742f18351065a 0x8c43280170d76) (w 0x1f605885ec8047 0x1afa07dc3650f1d 0xd943f942e18fe6 0xc3e171874a85df))) (q (q (w 0x15742f1807f0819 0x1b3401183d90d7e 0x11ca03fc0170d76 0xe2448f434b834e) (w 0x178c19f840c86df 0x1af400b86bb0aba 0x2440448824867f 0x5c44786ba86e3)) (q (w 0x15742f1840d06ae 0x10bc00e842c8703 0xedc23687990956 0x146c2098255045a) (w 0x181c3a687ad0d86 0x1dd43f1883f0c3e 0x1b1c1b085ab0c4e 0x8c1eb86b90d82))))) (q (q (q (q (w 0x741c086c4803b 0x1fc2ae85e3081a 0x11ec19181ba803b 0x12540d4884308f2) (w 0x11141a084b68353 0xd5c1a982e3085a 0x178c30387e3081a 0x104c2ae883f0eea)) (q (w 0x107400e81a90d8a 0x1afc364833f0d86 0x5c35d802300fe 0x10341878398803b) (w 0x15743a685e30ba6 0x741ba80170d76 0x1ed200ec6bf0d92 0x5c35d801d05ea))) (q (q (w 0xdb418983c88353 0x1aec00e802307aa 0xdec35e422d802e 0x1cc20d4c22d0352) (w 0x6a60d4822d86ae 0x10b422284ab1141 0xd5c1a9848505c6 0x181c3f1840d08da)) (q (w 0x157441f87750bc6 0x1cfc18386c50826 0x1aec01183d50792 0x6a4361801d002e) (w 0xc7c14942558d92 0x1de41ab83c68527 0x178c303861f081a 0x1b14209855d107e)))) (q (q (q (w 0x1fc01183d50526 0x107400b86bb003a 0x95436481a90d86 0x13cc16f86ca803b) (w 0xd441a987ff05c6 0x741ea80170d76 0x10341ab802300fe 0x11b424282da8353)) (q (w 0x15d41a88169060e 0x10341ab83610f0a 0x1d3441f87630c0e 0x1aec35c86c10d8e) (w 0x7426083d5002e 0xf6c33783d700fe 0x10a446786c50046 0xe0401186bf00fe))) (q (q (w 0xe1c17b87de84ab 0xd4417183990d7a 0x740d4836d06a6 0x10341ab80170d76) (w 0x127c43d84648353 0x1d8c20683570352 0xf5412a874d0ba6 0x76011807f003a)) (q (w 0xc4c3bb83c70791 0x1fc0d4c02307aa 0x8b400b86bb003a 0x1fe3fa84b2803b) (w 0x8c36683d905c1 0x193a116c0170d76 0x8b400b86bb06ce 0xe6a116c01d1126))))))) (q (q (q (q (q (q (w 0x66c2bf425586ea 0xe62149c06f00d6 0xa4c29942db86ea 0xf541a8832d065e) (w 0x8c1ed866f026a 0x5c35d801d045a 0x5c35d86bf06ce 0xd4a011c01d112a)) (q (w 0x6a435d429386ce 0xd9c1168023002e 0x7444a80170d76 0x763b58288802f) (w 0x8e230850b0329 0x21bc07a84f90a61 0x12dc25e84a10406 0xcdc29740238046))) (q (q (w 0x118428580f5032b 0x128445485108353 0x8c0d484b70a52 0x1b1c2a186cb0d6e) (w 0x8e29f86cd0a8a 0x3d40d4c49f0a65 0x13e428c422d88c2 0x128410188a910de)) (q (w 0x170a16fc4b7097a 0x12ec29782e183fa 0x22a4289430f81ea 0x8b418785290942) (w 0x1adc01182df08c2 0x151436385430d96 0x3d2011c53f0d9a 0x8b424f85331026)))) (q (q (q (w 0x150c36586b70662 0x14fc36685450d8e 0xcc429640238046 0x5e011801681eb) (w 0x145a011c55b0511 0x3b41df422d84e6 0xc3e20c848285bf 0x154219fc2f70e8d)) (q (w 0x1e4a1a0c0ef01e6 0xccc23f437b86d6 0xf3c04883c88703 0xf1e10e84d8876f) (w 0x10f21ffc2b70a61 0x1da41de442b82ea 0x17341cc44338812 0x20c095444d8786))) (q (q (w 0x65c0c04083824e 0x86c27a84d488a7 0x11ae0eb84ba88ab 0x1f0a244c3510f85) (w 0x19b2246c7530626 0x1d143cd44a5827e 0xcc41a844ab8f86 0x12241b387c28963)) (q (w 0x130e1e487528913 0x13742c886370f6d 0x10740d184d70512 0xc4c24444d988fe) (w 0x110a244c7c30ea6 0xd4c3e144e182d6 0xd8c20787da89d3 0x1f0c25884c2881f))))) (q (q (q (q (w 0x130e3e187530626 0x1fc2275c2150991 0x12b2104c7ed0412 0x1ecc22384c70c3a) (w 0x18a2276c5370d2e 0x10a417b87a10eae 0x1e6c3a984c3070a 0xd9427444ef8f86)) (q (w 0x1452277c7c309de 0xf8c207451589ba 0x42c342866d053e 0x19843d08141022a) (w 0xf3c10483af0956 0x1f0c29b83130662 0xe1434c84890c9a 0x1a4c3cd87530706))) (q (q (w 0xd8c276842909d2 0x1a6424384890c9a 0x1e7c27786930fa2 0x1e6c3a983830d2a) (w 0x8220a0c4c306da 0x121c27681410742 0x1e7c277869306c6 0x130c1b683830d2a)) (q (w 0x19343a9879b0fa2 0x50634c84290912 0x1e84207c3330529 0x1f0c23c879b05ee) (w 0xccc3fc44898f8a 0xe0c20e84790912 0x1d4c3e1879b070a 0xcc439f44898f8a)))) (q (q (q (w 0x11e2255c7530f86 0x1a1414f845909b2 0x1f343d08113011e 0x38c1f4866d0956) (w 0x122439f874507a6 0x1e6c34c81410f8a 0x44e21487530f86 0x79a0a0c3550f85)) (q (w 0xaec0b181d70302 0xb3416184f90913 0xccc29688c70a66 0x45408587cf0f9a) (w 0x1e841f383cf007e 0x10a43e1814105ee 0x1e6c1c183850226 0x1d4c3e183130ea6))) (q (q (w 0x1d4c24683c8822b 0x1d4c089811507ce 0x44c3f2868e8227 0xfdc3cd848d0f86) (w 0x45604581568227 0x136c26982390449 0xbde24585228283 0x136a246c2ff0759)) (q (w 0x8e426d44ab8706 0x136a261c38309a6 0x130e1c184c3044a 0x10ec221819702fd) (w 0x136608081328877 0x8ae241822b08f1 0x43e08982c5021d 0x14c2089c36d0999)))))) (q (q (q (q (q (w 0x16542654195832a 0x13b630f84ca89d3 0x10f2277c2150491 0xa3c112451988b6) (w 0x14bc19582370902 0x134c04984990a5a 0x120a147c4f309aa 0x1a4a240c47b065a)) (q (w 0x1496380865b00ae 0x1b6432880570d09 0x1bdc29e88568a4f 0x10ec1d082fc8a53) (w 0x14de00181b7052a 0x83429285290a4d 0xd4417d81190346 0x38c0f1802100da))) (q (q (w 0x5ec22185e1079e 0x59c0dd82d102aa 0xb0c0498291044a 0x125c23185370376) (w 0xcdc199832d0676 0xa44112816702ca 0x118a292c0930902 0x78c0f284bb0886)) (q (w 0xca401881bb0742 0x149423c8319063a 0x8d40b281670a22 0xa3c2408291044a) (w 0x59626a84d30126 0xe6a201c403002d 0x4ec32945258162 0x43c00b45278d0e)))) (q (q (q (w 0x8d429bc2c90a53 0x134c04981650a26 0x1514418416589aa 0x20441e780308a93) (w 0x167a2afc043007e 0x15ce00680070016 0x1c005800d0ee1 0x160e20c84428aff)) (q (w 0x161e37682e90dcd 0x110a2c5c4190879 0xdcc296459185c6 0x6b424d847a86e7) (w 0xd741b187008b2b 0x168e24a84b88b33 0x12322d5c3090691 0xcd403845b1870e))) (q (q (w 0x7542b945b380d2 0x172608583ce8b87 0x12ba205c35b0815 0x23143e444af888e) (w 0xcc429945cd892a 0x176e22d84b88ba3 0x1a1a235c4a108d5 0x177625085d10566)) (q (w 0x1a1a2efc6210999 0x1a1a116c461045a 0x15cc27c851304da 0xabc343422d845a) (w 0x142c2b9849f0a5e 0x2342116c22d08c2 0x1a1a2fac22d0662 0x127c25c45f78406))))) (q (q (q (q (w 0x17de11685730bee 0x14422fdc4f90a59 0x17dc27c85310476 0xf02116c22d0bea) (w 0x1417f45f58612 0x1a0a2fbc38f011a 0x16f43904601859a 0x1a3418383fb0c8a)) (q (w 0x150424c80810772 0x16f620c86970c86 0x5d411280090455 0x13d4429857302ee) (w 0x5de20c84d309b6 0x24c268855f0b3d 0xdb408788788abf 0x1a2c20c848102ee))) (q (q (w 0x126434c853d093a 0x186e34983150772 0x157e269855f09a9 0x157c285861b0879) (w 0xbd41718419060a 0x221c2b9455f85f2 0xee230dc41909ea 0x24c2cf8323081e)) (q (w 0x10642af861b09aa 0x7541a7440f85f2 0xd3e20c8481081e 0x15cc207c45f0879) (w 0xc541dc849d02ee 0xd3c26984f50902 0xe621a7c2f90832 0xf7429086370efe)))) (q (q (q (w 0x1a343b281290cda 0xdb434583890122 0x127614a859e87bb 0x137427f824107b9) (w 0x12741c480870062 0xccc24c86990c86 0x150424283370676 0xc1418a86930772)) (q (w 0x22ca043c6970832 0xc160b181ad08ce 0xbd417c834f010d 0xb8c2de408785c6) (w 0x117434980870d12 0x15cc0dd8175087a 0x190a17cc0430832 0xbe40e882d90a66))) (q (q (w 0x11d420c8093043a 0x12ec0eb857285f3 0x6ea1a7c45d0a66 0xd3c2338163059a) (w 0x190c01884f7044a 0x11d416c83290bc2 0xbe42cf82fb0c72 0xc6420c80870086)) (q (w 0x141c542918522 0xe1c2cf42f985fa 0xc6417c434f85f6 0xa4426d834f07bb) (w 0xa4604384190086 0x12761c483250b3d 0xa4620c82910901 0x120c290c1b70d05)))))))) (q (q (q (q (q (q (q (w 0x190a2afc4190522 0x10641a785bd8932 0x16f22f0c2910772 0x157c2f0841905f2) (w 0xbe614883b9010e 0x1b4326835f0c31 0x190c2a0819d06da 0xccc24c869308ce)) (q (w 0x111401088b10676 0x1a2c08c863905fa 0x1a5c043868905c6 0x106414883b9090a) (w 0xfc2f0402185f2 0x120c17c80210fc2 0x170a010c4190522 0x18e424083b908be))) (q (q (w 0x21c20c834f07ba 0x5da08cc02109ea 0x15cc22f843d004e 0x8420c83b903aa) (w 0x5d442981ba82ef 0x15cc22f843d004e 0x1702148c0210832 0x4a4390866d0be6)) (q (w 0xb8c2cf808f010a 0x892094c20d0d12 0x1a1409480050c02 0x1a4c14881d10362) (w 0xcb4197868d0b2e 0xc1c18c83290656 0x13d4043848102ee 0x46420c84db0042)))) (q (q (q (w 0x8640b241198d32 0x5de20c812989aa 0x89416683dd0455 0x106426984d50126) (w 0x6c410f81648363 0x134c26a834f02ee 0x8404384190232 0x126c3ac8788810f)) (q (w 0x135410c888b0ae6 0x46620c84f3051e 0x21c29084190901 0x119a010c0210232) (w 0x135427a8087892e 0xee421d85730432 0xc02181b70366 0x1c9c20c8443032e))) (q (q (w 0x5ec2cf41198042 0x134c26a81bb0126 0x6ea0bbc4f508aa 0x24c10d859f02f6) (w 0x21a0d8c4d309aa 0x65c0ea857302ee 0x8439384190886 0xf641de40878232)) (q (w 0x176431685028433 0xe1c34687650432 0x1a0c0bd859f093a 0x190c34c836d0a76) (w 0x6c434b84dd09ee 0x1064221816702ee 0x4640108727088a 0x21e04383b9060e))))) (q (q (q (q (w 0x12ea08cc3d50a65 0x6b434141778bba 0x110c0cb80870ae6 0x120401087270832) (w 0x10408e40218832 0x104c39c8644810f 0x6c60768282832f 0x8e426880930451)) (q (w 0x86e30984ac8433 0x108c16b82e508ad 0x8a616186b2843f 0x382141c3290701) (w 0xccc2e842918136 0x8a6160822885af 0x184217cc3fd0b9d 0x14ec0c8433b801a))) (q (q (w 0xd3e29e87da8323 0x9521afc4010a49 0xfec2f8425587f2 0xf761f989108703) (w 0x16721f9c5450815 0xba410f43fd8a8a 0x102e2a0873c843f 0x113221ec5450bc9)) (q (w 0x108c356444d87f2 0x11262a284488847 0xb6a1eec53f07b9 0xfd41f942db87f2) (w 0xfe61fa843c87e7 0x19fa21ec3fb1015 0xf541e64455826e 0x119e18f87ee88af)))) (q (q (q (w 0x9e013843908a5 0xd4417183070899 0x15b42c78260889b 0x114e028806e84c3) (w 0x11ec23c80430375 0xbf617e8442893b 0x11ca268c3090785 0x12840bb45218612)) (q (w 0x131e1ba84c682ef 0x562292c4fb0155 0x566003800b001a 0xf3a0a9c00d02a5) (w 0x128c25d410d821a 0x115e1b684568947 0x64629d88490321 0x8634a80210d21))) (q (q (w 0xa2a2afc2150495 0xf24071836d09d2 0x1c007428b879e 0x552274c00d0016) (w 0x12e22b6c00d000e 0x12f2295c5110a56 0xb5e101846105ae 0x127c2b9c5d10975)) (q (w 0x14bc25a85108b1f 0x16760728678896b 0xb0c17084b50b1d 0x21ba16bc58f05ae) (w 0xabc15982e18586 0x13cc28844b585ae 0x167607b859c8b1f 0x12d410184610a55)))))) (q (q (q (q (q (w 0x1284170420385ae 0xb5e101827304da 0x80c139826d05c1 0x12e428680aa84db) (w 0x9b415981fd0406 0x150c39840ab85ae 0x3b407b866c8407 0xb5e1b484bc84db)) (q (w 0x1912170c3831001 0x99406344b58a7a 0x31e004800304de 0x9963b684f90f29) (w 0x82a295c0090449 0x66e037806b0336 0x77e0ef81d900dd 0x16b2105c3d5024d))) (q (q (w 0xc94241459f87be 0x16f60bd8870864b 0x154a00cc01902e5 0x1cea2a9c25d04b6) (w 0x182423745c1888e 0x173e07985468b87 0x1064207c175081d 0x8e01185388bb3)) (q (w 0x177624b831908fd 0x14e22f0c38b09b5 0x2b42a34539821e 0x3941f187328bcb) (w 0xa7e29f83f7053e 0xfdc07b83d90921 0x11742d143f78a7e 0x14fe1ed82de8923)))) (q (q (q (w 0x20fa278c39309e1 0xa1c2c985a3821e 0x8dc11c85308be3 0x14c627985308473) (w 0x17ce35e82c30dcd 0x17922e7c0ef0b9d 0x13c426645e5814e 0x106414744f18992)) (q (w 0x24e0498224851f 0x1fba112c4950975 0xc7c1158483007e 0x73c0ec847e8c03) (w 0x18661b584a28c23 0xc4417383590691 0x14ba173c5b90b5a 0x133211fc23f0476))) (q (q (w 0xfb429843118826 0x124e47084928693 0x40a2d6c4f90329 0x34c03541038442) (w 0x186e18586e88b73 0xf64387461d8dee 0x117416b46278e36 0x19541ad865a8c53)) (q (w 0x117c22045998b32 0x118410284bc8c63 0x97c332463586d2 0x15b6005856c84bf) (w 0x12ca31cc4f30061 0xb8c16d46178c2e 0xd6c03f83f28c77 0x1c0c05886d080ff))))) (q (q (q (q (w 0xda40ff84528c7f 0x1906022815e88a7 0x21a321c0530245 0x362323c33d0106) (w 0x117425e46498136 0x18a61028628897b 0x49a327c04700d5 0x8543e346478c8e)) (q (w 0x19561ac84068ca3 0x2861e080a1077d 0x196e13784f50a25 0x9de13b845f0a21) (w 0x117e10a83750999 0x3a288c05103c1 0x7fc32e46618202 0xaf40ed81228cbb))) (q (q (w 0x12e641d84b883b7 0xf42131c78304c5 0x4dc33a43d186da 0x19be1ed86748cc7) (w 0x15b233fc49f0b2d 0x1a0e0ce81cf839e 0x1332345c2b30a49 0x342f043bb8776)) (q (w 0x4ec32546958676 0xcec2f0464b826e 0x194030833c8bc3 0x115622a869880c3) (w 0x129632584a50c99 0x1782325c1390cc9 0x1a9a2f0c00d02b2 0x1936006800b000e)))) (q (q (q (w 0x1a5e18781d50771 0x51e0a381fb05a9 0x220234dc33b0ebd 0x59c3454395872a) (w 0x1a9e24a849c8d17 0x51a356c32b0089 0xbd43a141478562 0x1ad617a83aa8d67)) (q (w 0x54e005800702a5 0x86a15ac2b30569 0x102c1fc855d0a3a 0xe5210dc35b088e) (w 0x201c205862b06c2 0xd86223855d0406 0x185a1cac02d0fa9 0x17b433c451d888e))) (q (q (w 0x121c42546179046 0x56e18c815a8d73 0x77e253833303bd 0x14fa2d5c3fb0b55) (w 0x2ac34543f187e2 0x1a2e1fa88348a7f 0x1952257c541095d 0x59c29246558a86)) (q (w 0x1006200877c8a4b 0xa7a212c4250925 0x53c107429f826e 0x83e2a1868a829f) (w 0x17d2249c3f50ca9 0x151403f45f587f6 0x195629e872a80ff 0x28230cc1ff0c31))))))) (q (q (q (q (q (q (w 0xfd417340a187f6 0xfd60ea856c85cf 0xf221fdc2cd002d 0x1da42fa468b8706) (w 0x1aee07683db07e6 0xd42325c64b0d0d 0xf5415040438086 0xa861e983cf06da)) (q (w 0x1af604c814501b1 0xc92331c6630d0d 0x5140904325836e 0x19be33786e88d7f) (w 0x1b92360c3eb0799 0x134637786e909a2 0x1492188c3750621 0x1b0e35387c103a2))) (q (q (w 0x1a9e3e081d10d4d 0x5a2c3c5870dc9 0x24426d46c585a2 0x41c3b846c7811e) (w 0x4fc32946cb8216 0xe1c26d413f8cea 0x42402242218442 0x1c0616184028d9b)) (q (w 0x3a607480eb0a8d 0x1852057c0c1015d 0x97c36740c19146 0x185641085f481d7) (w 0x1c0e08780f7077d 0x100a2b2c5ed0aca 0xa041a7440383f2 0x1eb431b84710bea)))) (q (q (q (w 0x12d43a6855d0c12 0xd3e08784870a7a 0x101a238c10f100d 0x1a1c1ad82f90ed2) (w 0x1bbc08783090de2 0x15c32944b58dd2 0x43c36245ed8d0e 0x17b62f686e48e1f)) (q (w 0x185238dc10f07f5 0x1c3c372868701ee 0x43c3b683d50dde 0xcdc16c46158dd2) (w 0x1e340e987028e53 0x43c39483d5107e 0x18543b6870f0d0e 0x1856198868083a7))) (q (q (w 0x5a0e9c1d30dd1 0x1cae08787038586 0x1cbe198833708c9 0x74c380c70f0e01) (w 0xcac308861483a7 0x1cce394872e8c23 0x20fc3c685f50ddd 0xc241a74735821e)) (q (w 0x1cd639a86e4869f 0xf5437283f90de1 0x143c21a84d28e6f 0x50c3434739874a) (w 0x1db439a80e301ee 0xecc39483ef07aa 0x12d20a1c6e903a6 0x50c43b86e50d8a))))) (q (q (q (q (w 0x1db419883d50e52 0x86c3764143821e 0x1db437a84650de2 0xcdc19886e5021e) (w 0xb3436741438286 0x1c3c325880687df 0xf543b68143075e 0x50e380810f03a6)) (q (w 0x1bda0e9c3f90e19 0x19ea0a1c72b0286 0x1e34087843d05be 0x1a2221ec10f107e) (w 0x185a25ac6fd0aca 0xdb434883a7013a 0x1e34136843d0bea 0x43c3a68559107e))) (q (q (w 0x185e087855c8beb 0xfc637e83f10ced 0x1b943ca86630be9 0xdea33bc3d50beb) (w 0x1a3402b86570806 0x1c3c0a186770dfa 0x1bf441c870c8807 0xf5420186630bea)) (q (w 0x100e087870f0f2a 0xe9c0a0808b09b5 0x50c1f684028beb 0x125416c872e8807) (w 0xfc41fc867c85b3 0x43c3a687ad05be 0x1ca443a836d0dd2 0x100c3ca83d505b2)))) (q (q (q (w 0xb660a183ed0286 0xeac11d80bb04f1 0x8d43af8435032a 0x1fec2878577059e) (w 0x13521f8c0af09e6 0xfc420d82cf046a 0x2be2bb84f3015e 0xce413c890f0c81)) (q (w 0x1a4435d869284f3 0x12d437485650cda 0x1d7c21a83ab013a 0x1d6413c8269046a) (w 0xe1c0ca823b0576 0x1fec22d873906da 0x13cc28785770656 0xb64057811707aa))) (q (q (w 0x8d213cc27b0286 0x21d426a838707f6 0x13cc2bb82790836 0x43c13d814305b2) (w 0xb6413d80af0cc6 0x2be0a183ed0286 0xcac11d87a70575 0x15dc279827b032a)) (q (w 0xb3e2a286f084f3 0xb6405783ed04f1 0xa1a057c72b0286 0x197419d427984da) (w 0x136c26e84f70a06 0x111422e843509a6 0xcc434086a9096e 0x10f41ae836d075a)))))) (q (q (q (q (q (w 0x1d8c31584070dca 0xcdc3ca874d0aba 0x50c1d980bb07aa 0x201c331810f015e) (w 0x1ba408783d50f2a 0x1cdc0a183ed0e66 0x1a0205dc10f0e06 0x1d7c11b82bb03ae)) (q (w 0x65413d85970836 0xcdc198814309e6 0xd6c378427b8176 0xb3c20382bb8dca) (w 0x21cc1df42d9821e 0x17bc2ad826d04f2 0xb4408785e30baa 0x9ec13cc2d9002e))) (q (q (w 0x2ec27981950532 0x1c0c08783d50286 0xb66374827b821e 0x1bf416c80ab03a5) (w 0x50c05d83d504f6 0xb7a0e9c14307da 0xdb433a80ed003a 0x5640d1823709ae)) (q (w 0x118423c847f0f4e 0x43c14c84f30eb6 0x43c14c84f304f2 0x1ba400ec10f0e06) (w 0x65419883370656 0xf540a181d309e6 0x3a408f40ed8176 0x15bc01a809705da)))) (q (q (q (w 0x1c74305860d0b6a 0x11142a4807f0396 0x163c2b085bb0aae 0x9cc2f785e30bd2) (w 0x19341ad83f30306 0x2ac15a82af0e1a 0x19e4384813d01da 0x1c1c35286fd0cce)) (q (w 0xcac14c801d0df2 0x1ca40ca8331066e 0x50c279851b07aa 0x11a405780bb075e) (w 0x50c1f6810f03a6 0xd6087882e803b 0x5c164801d0dad 0x5e0878703021e))) (q (q (w 0x110a00ec1750c61 0x183203fc2fb02f6 0x43c40440978b4a 0x2ee0ac869a815f) (w 0x3a600b85f710e9 0xe62076c10f0261 0x43c206411f821e 0x4f608784088263)) (q (w 0xef20a1c10f0781 0x43c2034183821e 0x74e087839c8397 0xe6a139c10f073d) (w 0x43c1e14279821e 0xabe087869c84f7 0x1dd215ac10f0e59 0x43c3a642d9821e))))) (q (q (q (q (w 0xbb6087864485bf 0x15aa19bc10f10ad 0x43c00d4339821e 0xcee08787308037) (w 0x65a0d8c10f0361 0x43c04f4197821e 0xd76087840a813f 0x6421ccc10f1095)) (q (w 0x43c1014191821e 0xe6e08786548407 0x1942011c10f0045 0x43c1b0439d821e) (w 0xe7e08785c086c3 0x86a1dec10f0d71 0x43c268421b821e 0xf0608787b0877f))) (q (q (w 0x20f21e1c10f0a39 0x43c15043f1821e 0xfee08788328543 0x74a087c10f0865) (w 0x13d434a44038ba6 0x1dec13940318062 0x10260238122880f 0x862205c2c30de5)) (q (w 0x8662898257058e 0x150c0e586170bc5 0x102e20586c884af 0x95a206c33100e5) (w 0x18c095443386ae 0x4ac06b806a80c7 0x110e1ba80ae887b 0x15fc0f8c1f10a51)))) (q (q (q (w 0x145c289846104ca 0x127c11f857e84cb 0x1e54132876d0332 0x11ac3198534847f) (w 0x127c25b850d047e 0x1e5413283650eda 0xb3c3b683650f26 0x1db431988b6847f)) (q (w 0xb3c1b284b70a16 0xb3c3b6849f047e 0x10c022423f8f2a 0x8fe11f86e4808b) (w 0x9960e681c70511 0x932144c71b0d9d 0x7e430a4461842a 0xb3c3c9876c896b))) (q (q (w 0x14a432981f906d6 0x1c3c167868700ae 0x13460fc837a859f 0x8fa129c4a104a5) (w 0x12542e8423f859e 0x13561948478859f 0x1f0430881d10a65 0x188416c41d18942)) (q (w 0x155c176450d8992 0x144e2e982728a1f 0x9ca276c4ed0b45 0x12ea139c27b068e) (w 0xac038451786d2 0x3f601580fc80e3 0x1ca28ec23f05bd 0xbb22a1c05306d6))))))))) (q (q (q (q (q (q (q (q (w 0x185c42645498c12 0x1fca2abc4870a7a 0xd6c098455d86ce 0x1316262827a8ac3) (w 0xe2a2b2c5bf05bd 0x9ea1c5c3c50122 0x220c37643c58612 0xe062b283808ad7)) (q (w 0xba4201c40305bd 0xe6626f83988adf 0x11ca2cbc23f0b45 0x85419b44738a92) (w 0x169629e82de8a93 0x10c0ea84750379 0xd441a9802703ce 0xb340fc82d70a2e))) (q (q (w 0x6dc241402786d2 0xca42db40438646 0x75605183f0837b 0x482112c2cf0449) (w 0x19c03142cf820a 0x19e209850c80c7 0x9e216bc35b0735 0xb6437d847108ae)) (q (w 0x115e18e847e8647 0x11d609a80690a4d 0x1b9c37983110dd1 0x1bca188c6ef0dda) (w 0x8fc37786ed00ce 0x14360fc852880cf 0xb522dac6c10cc5 0x134a2dbc20104e2)))) (q (q (q (w 0x5242db45bb89e6 0x15862a285608293 0xf0a1dec53d0779 0x151410d43c38a82) (w 0xe7e2a0839e8437 0xf021ccc53b0731 0x10542f943c18a8a 0x9c413580068a77)) (q (w 0x176c199881684e3 0xbde14e82f68a7b 0x9ec0c180e30415 0xf3c3b386728307) (w 0x82e1da83d507c6 0x135425d8683096d 0x1b421f1c481092e 0x4aa25bc6670146))) (q (q (w 0xee08e81170076 0xf1208bc1db0249 0x14ac0dd41db81ee 0xe1c11184da8377) (w 0x14c40ee887a8447 0x14ae05b86bc878b 0xffa04ac0b70129 0xec09243ff89ee)) (q (w 0x47e174811e8077 0xfd623c83f50905 0xfd227bc3af074d 0x4a22a0c419110e) (w 0xd642cf412989ea 0x6a22a2c13d0262 0x26416741a987da 0x16de015805c859f))))) (q (q (q (q (w 0xeac1d384390431 0x36a10cc0bf04d2 0x19ca06dc0df047a 0x167436d80e704da) (w 0x8f627987fa81cf 0x16c2134c1f50921 0x61c217426d800a 0x8ec05d418f831e)) (q (w 0x8ee2988577047a 0x5a217c4190d8d 0xf1411d44918f1e 0x14c624a889c8477) (w 0x4ca2bbc3d904ad 0x143c25941338172 0x1c4c26387048967 0x131e21384210e0e))) (q (q (w 0xabe32982af0de1 0x198a062c0c50fd5 0x12c022450f8582 0x1462022c7cd062e) (w 0x1242025c15302b2 0xf1a0a9c01706ca 0xac40064317870e 0x10d42fa43c7855a)) (q (w 0x22c1d64491874a 0x22e26984d7086a 0xe9424884350445 0x1aaa045c08b0a16) (w 0x5460a681510a42 0xaa615484a10a65 0x9ca248c3070c79 0x203a054c3770152)))) (q (q (q (w 0x10443a14273860e 0x134e26f855686ef 0x22c228cc5650b55 0x160c20545578832) (w 0x1c7c20281428acb 0x160e1eb8784880b 0x1a42255c4ab0815 0x136c205459d858a)) (q (w 0xafc20c849c89b7 0x16ae00b887a857f 0x102a11fc72b047d 0x7cc2bf426d84da) (w 0x8fc25945b183de 0xdd426f809e8967 0x3c405445c1847e 0x3c62b586f08153))) (q (q (w 0x4a22b5c7890815 0xe0c20545d58832 0x87610e840a8707 0x102a27ac4f50815) (w 0x106420544d789ae 0x13ee26084fa8833 0x102a27ec4c109f9 0x130420f45db8eaa)) (q (w 0x133e267840a883f 0xe3a113c4c1044d 0x8fc098438f8982 0x4f611f813c8263) (w 0x141a279c4f30815 0x8fc2844507847e 0x140e11f85028a13 0x102a282c23f0a09)))))) (q (q (q (q (q (w 0xe1c20543898712 0x12b611f84ac870f 0x72a291c23f0a45 0x130420e41cb847e) (w 0x17a626087ec883b 0x1c8a238c23f08e1 0x8fc2e345f5847e 0x17de464840a8b8f)) (q (w 0x102a046c4c10119 0x8fc30b46098e4e 0xad611f82b48c1b 0xb6229cc23f0a71) (w 0x8fc2d142d9847e 0xb7e11f82de8b47 0xcda176c23f05d9 0x8fc19c4337847e))) (q (q (w 0xee61dc840a8673 0x102a1c6c4c10719 0x1304061407980f2 0xdbe1b7840a8187) (w 0x102a261c4c30815 0x8fc19d416582ca 0x6c611f81b08677 0x27a0cbc23f032d)) (q (w 0x1d7c205409f847e 0xd611f80348c23 0x102a292c4c10a49 0x504205458f8b1e) (w 0x17c611f85f08283 0x102a170c2e10815 0x223420543498692 0xa3e147840a8c2b)))) (q (q (q (w 0x102a187c30f0815 0x8fc01145d98bb2 0x185e34b840a8047 0xd821cec23f0739) (w 0x130429f4361847e 0x56e260815a8a7f 0x102a110c2210815 0x130436141038206)) (q (w 0xfc611f83f08c63 0x43a150c23f0541 0x1b1c205410f847e 0x5e00b840a8c83) (w 0x2ba322c68b0815 0x130410440af847e 0x110e11f84428413 0x102a2f0c5e10815))) (q (q (w 0xc420546398c72 0x16ee2dd840a8063 0x1522326c7910815 0x8fc0ea4549847e) (w 0x162e2c5840a83ab 0x11ca2b7c23f0add 0x8fc1fd4473847e 0xe0611f838087f7)) (q (w 0x100a191c23f0645 0x13041884403847e 0x19e26080668623 0x13b2133c4c104cd) (w 0x8fc17b44ed847e 0xf161e2840a85ef 0x102a05dc0bb0815 0xffc20545418a82))))) (q (q (q (q (w 0x4a6094840a87ff 0x151211ec23d0815 0x88c2054545847e 0x54e0a9840a8447) (w 0x102a18bc3170815 0x1304263442f885e 0x8ee11d840a8983 0x1462045c08b0815)) (q (w 0x155c205423f847e 0xafe15f840a898f 0x102a28cc5ab0815 0x175420545578cb6) (w 0x7cc0f7800a8817 0xbb420985c283e7 0x20c08e812685db 0x1b3c10a80668b57))) (q (q (w 0x1b7c1e086d88b87 0x19ec09b86908bab 0x1d8c24980a08ca3 0xe32050c2df0f5a) (w 0xb62249c31907ce 0x95612a86558df6 0x1912114c2290d9d 0x35402e46578652)) (q (w 0xaf60eb82bc81ab 0x5da32dc3d90069 0xf3c07184150e1e 0x17cc1598253027e) (w 0x11ac1b583290c8a 0x12841f3853303ae 0xf420bbc5390e92 0x8541ce84cb01c6)))) (q (q (q (w 0x137423583290dae 0xa6429f82d90c42 0x5dc15484a10a66 0xcea0bbc3e706e6) (w 0x85427642a986ae 0x14bc26e82b486e7 0xad60fe86f50942 0xad41e8c4a10ae5)) (q (w 0x12840fe8572856b 0xf460ff83d088d7 0xdac265c1d7113d 0xad415c82b3027e) (w 0xd9423242b5826a 0x1494299801702a6 0xf4409f41538942 0x4d4235815f09b2))) (q (q (w 0x19bc18481b087a3 0x14437486ef0cea 0x89437281bf03c2 0x12840ff851705a2) (w 0xb2c36b800902ee 0x3fc02a41b188d6 0x97c0d8813f0132 0x94a02ac46b056a)) (q (w 0x11ac09f81b187da 0x174165811a837f 0x6fc0ff81330056 0x5dc02a83d10006) (w 0xad409a846b04be 0x1242e8806e80ab 0x95a024c4a103fe 0x13409383d500be))))))) (q (q (q (q (q (q (w 0x194c09f86f50202 0x2e405a815f0092 0x11ac15a825f00aa 0x5a42394049826a) (w 0x15bc2ba82550612 0x1a842a686ef0346 0x8940f086e50dd6 0x145c058825d04b6)) (q (w 0x1bd4374805103fe 0x70433185270d0e 0x5dc0a985f30942 0x126024846b056a) (w 0x4fc265866f0865 0xae409a81770dea 0x198a024c0490566 0x12602480ab0e1e))) (q (q (w 0x122026c70f0a4d 0xacc23540498362 0x5dc337803480ab 0xd5c02a81b10092) (w 0x1260f884a10976 0x6612580190491 0x198c252820706f5 0xac070405587da)) (q (w 0x1cac325405d84e2 0x2ae395866280bf 0x2d6261864105c1 0x2e62b185e30279) (w 0xb6200dc3750035 0x1e342d140e18c42 0x4ce1a2833a8237 0x123a09fc51305bd)))) (q (q (q (w 0x1bda04bc2dd012e 0x147c27641538fce 0x8541ba839d0886 0x5a63c085a282bf) (w 0x48a0bbc65504f1 0x102201ec03d0082 0x5dc2f94041828a 0x1b5a0a2c36d013a)) (q (w 0xf4331415382a6 0x8542ef403d826a 0x16bc34f841305b2 0x3343274177801e) (w 0xe8c15483528363 0x1cac29341bf828a 0x6fc0f0c3670383 0x1c3c0a283a306a6))) (q (q (w 0x6fe1c78016828b 0x13e02786ad024d 0x128a0f8c3e9037d 0x51435a41fd83fa) (w 0x1cac37142498b96 0x106416480b484af 0x97e198877284b7 0x11ca13cc3330771)) (q (w 0x12ea159c4690d46 0xdb41d442b586d6 0xb4621684cd05c6 0x17ca16ec38702a9) (w 0xb8617182f50b8e 0xb72040c4190101 0x1bda16ec3a707c2 0x43e374810f07b2))))) (q (q (q (q (w 0x7f624b81fd057d 0x4d40de80f90975 0x135418381fd021e 0x120403c84970772) (w 0x142c0b240f98832 0x14cc14686a6821f 0x43c03c80f9092a 0x5e41b68383037e)) (q (w 0xeb4240817d003e 0x1fc05286090aca 0x106400283e105f6 0x12740ba856c803f) (w 0x3e621c875b060a 0x17bc2ad82850dad 0x24542cc82990262 0x1b624081a300da))) (q (q (w 0x1b2087c1d10609 0x6740cf80d9026a 0x15b4161845d0342 0x3e42c5810f093a) (w 0xeb4106821d010a 0xe1c111822109b6 0x146416e81550766 0xc54197831d0656)) (q (w 0x120424c83b90652 0x1b600f84190102 0x14a2040c3870bed 0x7c0408155036e) (w 0x2a040c4190902 0x21620c888b0c2a 0x5041d081290a81 0x6cc0dc80850876)))) (q (q (q (w 0x7c004831d036e 0x1b404084190902 0x5fc0b181ba810b 0x136c2c5821d03ca) (w 0xe1c11182210116 0x7c040808502aa 0x7e03684190902 0x1442036c5310b99)) (q (w 0x17942c140818572 0xcec238835900b2 0x1b41f1408584ae 0x22e12b882680db) (w 0x3b6125856701d9 0x14a207cc72b0de1 0x4a616a810f83ee 0x1482098c1330805))) (q (q (w 0x13fa099c3091196 0xe1c04a416387da 0x612b800082cb 0x15420bac2570a9d) (w 0x95c1f2417f84ae 0x67e12b824e833b 0x152a0d0c2570a8d 0x95c1a041b384ae)) (q (w 0x6ee12b84228373 0xb9a0dfc2570b3d 0x95c2f241d184ae 0x53e12b814e83cb) (w 0xd820fbc2570b9d 0x95c2a241fd84ae 0x87612b8582841b 0x39a013c2c9004d)))))) (q (q (q (q (q (w 0x4b428740e7825a 0x88e09b83fa8443 0x21fc3e984890a65 0xb0c08582c907ce) (w 0xc843f2871b007e 0xe74367424b8006 0x54c071824f8dae 0x1c6c16182c90496)) (q (w 0xcc432241538216 0x1fbc190835102a6 0x101c20a41538642 0x1a1c125c6cf0162) (w 0xb8c19883c906da 0x1c6c2f9835106aa 0x198c071832102a6 0x1fbc161810b0222))) (q (q (w 0xcc41a641118642 0x44429441538602 0x95e02c817e8223 0x1922146c3830799) (w 0x8040fd86b104e2 0x1bdc015805300d2 0x4d422a813b0cbe 0xf1c04142018d32)) (q (w 0x804034876f005a 0x4e433586f7026a 0x1a6409d865f00a6 0x4d4037833108aa) (w 0x1a6409d865f00a6 0x43c37b420188aa 0x1a6409d865f0402 0x806186834a821f)))) (q (q (q (w 0x118a138c0a50be5 0x153211ec64d047a 0x10640a041a18342 0x16c415b8062857f) (w 0x11c3b840638cc6 0x192c09a806f00e2 0xfd2161c5270cc6 0xdac16142c982b2)) (q (w 0x79410e42c38a4e 0x1c543b18059041e 0x4f2107c3d90d5e 0x6a209ec3db0ec6) (w 0x3dc36b41a9856e 0xf641cc42dd8dd2 0x7bc0f6852685cf 0x2f401580da83db))) (q (q (w 0x7be0fc82c281b7 0xefa0c9c31b0325 0x3f4293411b8236 0x1cac325870f0e56) (w 0x1c3c02f40fd8e1e 0x3f4029852680bf 0x1cac331870f0e56 0x1c3c0e040fd8e1e)) (q (w 0xb0c015864a8587 0x1bba161c70f0e56 0x14cc087839b08fe 0xccc0de83570006) (w 0x1c0eb81cf03d2 0x16cc06d80df0332 0xb0c05e836b0de2 0x1cac29380fd0c96))))) (q (q (q (q (w 0x940f8870f026a 0x149c3318367000a 0x9607e872b0e1e 0x16cc37681e90785) (w 0xb0c1ab813505f6 0xdac37883af0dea 0x3f4293864b004a 0x192a06dc72b0e1e)) (q (w 0x6f6395870f120a 0x2f4001821b021d 0xd9c37283af0dea 0x192c012836b0de2) (w 0x1cac38780fd0a4e 0x26c15e85b2839f 0xb0c09a811d0246 0xc29383350cc6))) (q (q (w 0x3f419883330a5a 0x1cac387864b000a 0x137c1bb809e823b 0x73c376811d0c8a) (w 0x6f41b6852d021e 0xcc405e800301b6 0xccc19483af0dea 0x149c325802506d6)) (q (w 0x36e387872b01fa 0x1114306862b0a05 0xebc37a8179087e 0x1c3c395864b004a) (w 0x1bb417d83ad099e 0x13ec15c800706ba 0x36c26e82410426 0xebc37a80bd0cc6)))) (q (q (q (w 0x192c012836b0de2 0x1cac38780fd0a4e 0xbec0bc802881b7 0x1bd4161821b0dda) (w 0x1b941b586f1075e 0x3f4012852706ce 0x192c05e82ab021e 0xa9415380070006)) (q (w 0x1c3c395866301b6 0xb7c3d681828053 0xe3c13c86ef0612 0x1bb417d83ad06da) (w 0x43408786e90436 0x2f400280030a66 0xccc19483af0dea 0xd9c372836b0de2))) (q (q (w 0x4d419880290a4e 0x9433180fd066a 0x16395870f0c96 0xdb411483730dad) (w 0xbec22081bd02fa 0x86c28186ed088a 0x1834087862b09be 0x16ac32284fb0a6a)) (q (w 0xa4095809b000a 0xcd419986e50de2 0x1bd41b583670652 0x2f40128331075e) (w 0x3f432586630a4e 0x1cac09a80030e1e 0xe1408383ca8007 0x142e48770800b)))))))) (q (q (q (q (q (q (q (w 0xfa439586630006 0x43a002c72b0cc6 0x2dc1c281070b6a 0x1cac331864b0012) (w 0x9418d8770804b 0x96002872b0006 0x104093809b0579 0x8dc08b4029808e)) (q (w 0xe1404a83e9024a 0x4d418d87710132 0x1cac331864b0006 0x1401286cb0a36) (w 0x1c3c001872b0cc6 0xae415b800a800b 0x10611f86ee804b 0x16fc31083bb0e3d))) (q (q (w 0x68c16f82d90a92 0x104420c82150506 0x8fc377833309aa 0xb8c17f871b0452) (w 0x1ba436b83570006 0x25639586e5000a 0xa4205ec71b0451 0x1960f98065018e)) (q (w 0xc240c0856b0ddd 0x38c01f827b03ce 0xb406681230666 0x192c09a806500d2) (w 0x149c33180470dca 0x1a638d824e80cb 0xbfc034842f0081 0x1ba41ab800305c6)))) (q (q (q (w 0x1a1c00282dd0dca 0xcc409582990246 0x192c04c8135066a 0xeb4387872b0cc6) (w 0xcc419a81230122 0x192c09a80b70132 0x106387872b0cc6 0xec29a809b09f5)) (q (w 0xf6412786f70532 0x4d41c783f90c5e 0x1416e86e90cc6 0x1c3c32583af0d0e) (w 0x7cc35b40c78e56 0xec04d80d708ea 0x198c023864b026a 0x1e408d40db8a4e))) (q (q (w 0x70c02d814e80f3 0x17c401184b30316 0x1c6c223839f0452 0x11d207ec6f50dda) (w 0xf6429486f700c6 0xeb406980cf07f2 0xa6407e807906da 0x1b5c1ab80c701b6)) (q (w 0x1416e86eb0dd2 0x1b941b586f10d0e 0x1043b88047005e 0xcc429386630006) (w 0x1c3c3258333075e 0x6dc141402f8e56 0xb8c11f86ef0a52 0x143748357005e))))) (q (q (q (q (w 0xc02087710dca 0xc1c241402f8e56 0x9ec2948419036e 0x1ba416f87ad077e) (w 0x1dc4343800505ba 0x1cac38780030082 0x25401783a506da 0x1bd420880f080c7)) (q (w 0xc1c1a380650906 0xefc13d8529036e 0xb7c16c87ad0fc6 0xeac1d2836d00c6) (w 0x1416e86e9002e 0x1b94293836b0d0e 0x239c00180410ee2 0x1c3c325802f012a))) (q (q (w 0xbc04a808d0e56 0x1c3c0f0402f800a 0x9c294402f805e 0x106029806e804f) (w 0xe9a031c0450ee1 0x18143784065870e 0xadc12083170dee 0x7e40f685ab001a)) (q (w 0x1bbc20d8307005a 0x1c94035806f0c66 0x1143b88529006e 0x1bb40028003026a) (w 0xbc0e080530dea 0x192c387872b0cc6 0x2f2022c70f0e56 0x1bbc20984c9042a)))) (q (q (q (w 0x1bd426f85970c3e 0x7fc24e40798e56 0x111437884bf03f2 0x1074017850306ba) (w 0x1e424284df0a4e 0x18ac37b86f505ce 0x1437486ed0c1a 0x1e6387872b0dae)) (q (w 0xadc19381f300dd 0x12142948647067a 0x1bbc209830908da 0x14c37286e9026a) (w 0xbca04ac6630a4e 0x1e41f680950932 0x198c37685970c0e 0xbc38780050e56))) (q (q (w 0x2dc1364079808a 0x1bdc10d86f0812b 0xc7419e8499092e 0x76c34340c78dea) (w 0xb7c3d680c70dde 0x1cac29380470dda 0x5c017848d06da 0x1b9400286e90dae)) (q (w 0x11402f80950ee2 0x1c3c03c86630006 0x33403540c78e56 0xdb41ec80ae819f) (w 0x36e39586f70dd2 0x9406d80d310e9 0x4ac071806b005a 0x11c06381b10246)))))) (q (q (q (q (q (w 0xc09a85270ee2 0x1c3c3958663005e 0x1e404a8005002e 0xef2022c04500be) (w 0x1bdc3f886f109ba 0xb400583ed08a6 0x4d414a864f0dde 0xf5429386630c96)) (q (w 0x1dc405b806480bf 0xc00b855700be 0x17e395864b075e 0x37430c826f0019) (w 0x18c1d780b70132 0xc1f682090c6a 0x192c1d785270cc6 0x3a402f872b026a))) (q (q (w 0x17e395864b075e 0x2641d380910c85 0xe3c1d34063816e 0x90401282bc80cb) (w 0x34406685690076 0x193c037802d00ca 0xc0318771008e 0x192c1d785270cc6)) (q (w 0x114395813500be 0x1e6002870f005e 0x2c04381d900c1 0x193c037802d0052) (w 0x192c09a8771008e 0x1ba014c5270cc6 0x18c0144061857a 0x17c03c823b0aae)))) (q (q (q (w 0x149c33180050006 0x4d4017864b075e 0xa6022872b0e1e 0xf541fc84b50de1) (w 0x14a4395825f0dca 0xa402fc32b008b 0x11b41c8837e80f3 0x1eb4303814304f6)) (q (w 0xcf424282df0b2e 0x10bc37783270612 0x38c03a80090852 0x66a03ac6e50dd2) (w 0xb3417386f7093e 0x12140ee839d0452 0x21e3958299026a 0xb7c2df87ad0809))) (q (q (w 0x1d4043833d060e 0x1bd41d686e505c6 0x2441b886d70dd2 0x48c09583af01c6) (w 0xe5c03c805300c6 0xbc002872b026a 0x149c04c8029016e 0x1cac331870f0e56)) (q (w 0x16c05040638e1e 0x1bac35086870dea 0x10d423e40758e56 0x12b41d28307090a) (w 0x184c1b686ef0286 0x2bc1a781a30f5a 0x8a42a482df0c1a 0xaec2f484450432))))) (q (q (q (q (w 0xb7403a89130de2 0x5c1f686f70d0e 0x1ba436b866307aa 0x92439586e5000a) (w 0x14a203ac70f0052 0x3341d340798b62 0x192043c38f0c9e 0x1960318005017e)) (q (w 0xec07182990739 0x1409a80870246 0x1dc402386d7005e 0x149c331800300c6) (w 0x8a403a872b0e1e 0x14340ef406580ca 0xc3c0168025067a 0xec01f806b00de))) (q (q (w 0xbc09a8123007a 0x1dc40238029000a 0x149c331800300c6 0x19403a872b0e1e) (w 0xbc09a80ce8077 0xc0318771008e 0x1cac331803b0a4e 0x66406f403f8e1e)) (q (w 0x182032c02d00e6 0x4d401f8065004a 0x18c3b88047005e 0xec04d85270006) (w 0xfe387872b0cc6 0xb400581d90c8d 0x26c01f806b00de 0x1dc402380750076)))) (q (q (q (w 0x1cac09a86630a4e 0xbc38780050006 0x4d421e403b80c6 0x149a01fc5270cc6) (w 0xfc395832b008a 0x1dc40238029005e 0x149c331800300c6 0xfe395870f0076)) (q (w 0xf419e850d094d 0x198c0238017003e 0xb9a00bc72b0a4e 0xf419e4045890a) (w 0x17c2938663008e 0x9437b8017008a 0xb406980d703ae 0xfc052806b00de))) (q (q (w 0x1ba43b886f5008e 0xec1d786630a4e 0xc395813500c6 0xa4017870f000a) (w 0x16395870f0c96 0x176c082809902c9 0x192c00280030ee2 0x1200bc72b0cc6)) (q (w 0x198c00b80470d9a 0x482012c72b0a4e 0x14a2014c09b054a 0x1400b802f836a) (w 0xb4194806a8077 0x2c153804e807b 0xa401d8025007a 0x4d400b8109008e))))))) (q (q (q (q (q (w 0x149c331864b000a 0x89c14b40178e56 0x4240d78025858e 0x14415382cf0ee2) (w 0x14001813502ce 0x1cac29386630c96 0xa4012403b802e 0x150a012c135000a)) (q (w 0x114374403d840a 0x134c377819308ae 0xebc37a803d0de2 0xb40848017026a) (w 0x149c325803b0016 0x1415586f70532 0x148a01fc72b0cc6 0x1bbc22b848502d2))) (q (q (w 0x1bd2022c4df09a6 0x1bc400b80450ff6 0x2c325802d007a 0x4d433185270076) (w 0x5c37b84fd0e56 0xa64155803f0e56 0xa40048017004a 0x1cac32586630212)) (q (w 0x140178135000a 0x14ac0cc840c8013 0xa4091800d005a 0x243b881050132) (w 0x192c0028003026a 0xec39585270cc6 0x1cac331852700a6 0x13a2001c0050596)))) (q (q (q (w 0x1bbc15882ad072a 0x4a2002c053026a 0x4d402884e904d6 0x2637780050292) (w 0x54c005c2e106a5 0x364162802b0d22 0xcac16086d30b72 0x37433080c8801b)) (q (w 0x5e0a382c100ba 0xcc400683f90dfd 0x1afc09583d5002e 0x13a4103809b0e2e) (w 0xc09a814705aa 0x2437780050292 0x2c42af84d6801b 0x42434886dd046a))) (q (q (w 0x5e12c86d30202 0x137400b85b7001d 0x179c2c6862d0a0e 0x1bc1ab81cb0bde) (w 0x1afc09583d50716 0x96400482c1026a 0xc2f982750e32 0x3413584e903f6)) (q (w 0x35437780050292 0x3413584e903f6 0x1bbc0028149026a 0x16240b184d6801b) (w 0x1b4c12c827504d6 0x38c1c583d50582 0x95427a400f8d7e 0x37427483b10486))))) (q (q (q (w 0x1c2c058800f028e 0x41c04780890d22 0x20c35f86dd01fe 0x240068099059e) (w 0x17cc09a80050292 0x1bbc16086d30006 0x19a409c859c800b 0x1672002c6ef000a)) (q (w 0x1bbc00286590276 0x141628650800b 0x16040d540058dde 0x2141f8400982ea) (w 0x3e0718322801b 0x14a200bc05b0371 0x1064036401d803a 0x6c2d0821c804b))) (w 0xcec2e982db0606 0x19aa00dc2df08e2 0x298616 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,1761313),(2,15704342561),(3,98967590600839),(4,32038157726939636452900870),(5,1040445877023858719),(6,247615513834323594056525152287),(7,986336149297651734),(11,15089792469102850465819),(12,93702598165047054264844328),(13,34760380900121621876555808),(14,136904701427881),(15,1058472920454709362),(16,1040418382992457758),(17,32989308600346),(18,1139543212648358002),(19,16174932113),(20,1134990675088244760),(24,75263971181234360897831026),(26,6174670880),(27,15772278929),(32,936845490255011985),(33,1058470171138973835),(36,139104395567159),(37,9187564043223227007144),(38,12886081569),(42,1139543211708235809),(51,8634112159971267207218),(52,864793390754529306),(54,139104396075234),(56,7674638256168789745799),(59,1121528813870309583),(60,105565197312145),(62,86441553801713007995387935),(63,1040455773166362759),(64,76473265746556739791331473),(66,247615513834305568113009352727),(69,247614305093061500953086279690),(70,981903480452595827),(73,950361788171845811),(75,4132561623151285133356),(79,63779392733266),(82,15503909071),(84,104584701379487241093767187),(85,10604478497),(89,129207784661199),(90,8338914727845095194738),(92,19260997664),(93,9335173996571838972018),(94,54),(96,916142128071627735384957280306),(97,8670987648570161225843),(98,968389382498607239),(112,371),(115,981886983817388059),(117,1116998272919207993),(118,16926990841650492131721238),(120,108207716328598167253434438),(122,139104597410001),(124,1966192),(125,132506655056079),(129,1017933924591100018),(136,14698537099),(137,1666447868322136114),(138,98416425255046),(140,139104060145757),(143,1540287703248683087),(152,47834057670678),(153,901329760961728956335557140559),(158,235851351326749),(159,47834259308566),(160,8338874179505261527154),(161,1558296054712582170),(162,14161666199),(168,1630431714076123171),(170,94018043199622),(171,98416089710726),(172,124806650757288),(173,1058470171944599667),(174,14905419600110310195234),(175,37783175023969513712836634),(176,99515601338502),(182,13208413748962376736809),(184,129207314809039),(185,1324114368224616454),(186,1823976541990764550),(187,4746653355892999837050313785360439),(191,1841990940500246534),(199,1612345298024603689),(200,563016481593065532),(201,120407060594827),(202,16980541628),(203,517972787932479526),(206,37480390175752495332655132),(207,218259769688136),(208,247603725516224686323537100806),(212,139104395632797),(217,1769933346462318598),(221,36573880323514956138250274),(223,1837537374155546696),(229,23623073872),(232,8276050094276458866470414835113994),(233,188022327394326),(234,3357573164031870754841),(237,104576031409769848825667615),(242,14351814606019314769930),(247,72844864969722518251380769),(251,14351832620417824284678),(254,37481165033591828967620640),(256,13355924648407215857675),(257,8120827936),(261,66196141946249932333359162),(262,15054128499942016802848),(263,71284962740795834295444790993175699479),(271,36271648796553706618806312),(272,100615783194655),(273,6107160605),(274,1139543212648005808),(276,1490998),(277,8670987639222433071242),(278,9335174030106943537182),(284,139102986346675),(286,9335174029561080512626),(293,475423984420481293668673904666),(295,7084387493898434871322),(296,13893156939),(297,1139543211641249949),(298,63228026216470),(299,15089792455358753685510),(301,71032915284528045936205938),(304,247605237042488134778759692312),(305,297135834677144667480610062360),(306,1414190210337841178),(307,1139531116610969715),(308,9335137998015349252265),(312,15503843414),(313,7505387883296789250697935456788507),(315,1121530463137374361),(324,1572918),(325,544759813427198308464242081834),(326,990912328974418034),(327,9335174026812368273522),(329,13893157009),(333,14020088512500382261301),(335,562982392370028573),(336,8080583716077746520086),(340,1712160),(343,1585399023115829280),(345,8486367028263948730410),(346,132506990280849),(349,131955221332049),(351,71032915243979706371031154),(356,1058456975187476648),(360,61484056442545548688442607980019204146),(363,563012083009577008),(364,420),(366,981890284365537307),(367,428),(368,1040445326731173919),(371,563016481593196635),(374,517973337956999210),(375,16175030479),(376,9335169526511544615120),(377,1139547061006073971),(379,14020088509751536082989),(380,12765561280205473407007),(382,8523413693231168536710),(389,8389353504),(392,916146359718113035517862764594),(401,986372986628210710),(402,1058470171944280203),(411,32438948806682),(412,17594266632214),(413,655392),(415,14430101639),(420,1139547607540146290),(431,1540278906819895327),(439,990912325082046578),(446,12470404365078758055954),(448,3948067152569081397327),(449,120410953375858),(452,120410684416114),(454,990912328907702387),(460,563016481593196636),(462,517946946456313882),(475,120960977551507),(480,7583948832),(482,1139547609687761010),(494,1585335794150318160),(497,132506923581620),(503,12886335542),(504,409860003831472150),(505,1585329197416046624),(507,37782289530698984778358806),(508,7584055375),(510,13577366650333239771215),(511,1139531664151781490),(512,3210048751038095417370),(517,1121525515335147634),(519,1121523315976298665),(522,10551929453568162258970),(523,27808651491856696322809878),(524,129208120270962),(525,15705358563),(526,15436898419),(527,15705333875),(530,37480832969646964994277410),(533,1044962122311000233),(535,1058472916428152946),(548,1657386792527913033),(550,62871780468273592304025626),(552,1139547061341610099),(556,15906595026),(559,111829881506892948957519927),(560,11437499272096353927190),(563,129207314800794),(568,753696),(576,15772434602),(584,1558357079889764378),(585,1139539913039593587),(597,1017933926738837618),(598,1657386792527921232),(599,13577348635934797389872),(600,14832754890),(603,8043600154838469697559),(604,109416679050727388246532170),(606,1085494517749383337),(608,1666451723256750181),(610,104576326593708772664172570),(611,1085496718316494962),(616,139104395583633),(621,124258908258418),(624,127008761233447),(629,13651113095330338922551),(630,63779392602162),(631,11437499272096421175334),(632,921139219441970303187357696050),(633,139104933027954),(635,1121514518809354390),(641,206716307144808),(642,1693419988130267192),(644,206716307046456),(646,16174686353),(650,1121523865061097589),(654,3506368),(657,1711436585663037500),(659,105563720646689),(660,174),(667,187),(668,432),(669,10552501410720838311962),(670,136905372786864),(676,517946396431958042),(678,14315123789751604543522),(681,123617129618052973334986786),(682,3449143),(684,3514655),(685,3547451),(686,14698537105),(687,11437499272096421175318),(688,193521630437408),(690,1058472919313989746),(695,56630687948822),(696,14794739135668052885538),(699,68727597654096),(702,3350823),(703,105565197271208),(707,1035945575865385031),(710,3547447),(711,1139547610493157490),(712,127008760971335),(713,3416379),(714,1139539913509036205),(715,3408064),(721,416),(722,28723617905),(723,13892198475),(724,3318099),(726,139104932561077),(733,1139547610090717298),(734,1040455772629491847),(735,3514703),(736,4612231017210795745367),(737,70730646814520904912887867),(739,47833453879327),(745,3514711),(746,1080977172749303840),(747,1695815),(748,9187537021625127215218),(750,132506923524266),(752,8043744285425212391538),(757,16175161551),(758,113262583857296),(761,1753174),(762,360305564456271894),(764,139103993290962),(765,1139547610761887925),(766,120960977551443),(767,1058466873409249419),(768,8670987648569691291822),(769,120960977158219),(771,3416427),(774,413),(775,132506923434160),(776,1139547610090455154),(779,1058472919582482546),(781,119859653353504),(782,138553096405024),(783,3416435),(784,3449203),(787,1135043460169924701),(788,1085494517682217105),(792,626472622171607639805522198643),(796,9335174021863693795442),(797,1540340481685938263),(798,1558314196654440474),(799,8043744286519219970071),(802,990912328974811250),(805,105563720712225),(810,343),(811,990912328974868594),(813,68725584298016),(817,105563720744993),(823,119859653607517),(831,1139547611097522384),(849,1053968769527734371),(852,1139547061341700304),(857,9150666051479267893455),(864,1139531116342124698),(903,159),(909,183),(912,1504264403250921542),(914,13893189777),(917,193),(927,1058466873409683663),(931,1695942),(932,3547423),(941,1139543212648366288),(942,1121523864993988761),(952,105562915291270),(966,3416411),(967,127008023118031),(971,13208413754460270542886),(974,8633787858466026315806),(977,1058470171138973869),(980,120410080493651),(982,3514715),(985,9298275992726473170974),(989,1058466323385409671),(990,129207784136843),(991,129207314800838),(992,1139543212648317098),(997,139102919475402),(1001,139104060407989),(1004,11437373169657520209951),(1009,3449191),(1016,1121530463741853912),(1019,139103993290906),(1032,129207784677578),(1034,13356005721448725102666),(1039,16175136989),(1046,139103993348303),(1072,113813010128967),(1115,139104597450972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xae0b981750af5 0x5cc2bc80590365 0x8542af824d04ba 0x1182016c5390b1a) (w 0x2c4098402f8162 0xf605882548077 0x168c30f84c10035 0x1c17e401b8be6)) (q (w 0x18fc1118670800f 0x39c2f983390162 0xf6405c807c807f 0x11e0fc82b4808b) (w 0x50a027c0b10451 0x19bc01ac0350686 0x198c2cb878d0dd2 0x562028c0e7025a))) (q (q (w 0x9a41f682530fa6 0x1c42029c49500da 0x21430584210266 0xce402c822903ca) (w 0x146c16e805302a2 0xb342cb86070952 0x83c36a405b80a2 0xce401a862707b2)) (q (w 0x1e3402d82dd05be 0x1ba401ac2cd0b2e 0x1704132809680b7 0x1bbc02986f705ce) (w 0x1bd41ba80f703b6 0xc2f986e90dae 0x144254842900b6 0x14a42cb878d0b26)))) (q (q (q (w 0xd601a852880a7 0x81429484b90855 0x1bbc2f0830908ba 0x15401283ff04a6) (w 0x165c30385270006 0xd0c2bb4025825a 0x165c3c680f70c7a 0x1b5c01286f70dea)) (q (w 0x1ba40298051006a 0x2c400f85f2804b 0xaa43c74035813a 0x9437284290036) (w 0x14622683528037 0xfa029c0250dc9 0x14c38d80fb07da 0x1760fa84bc80b7))) (q (q (w 0x14c38d80fb007d 0x6a412985e0807f 0x3ec02d805d007e 0x14c38d812d05a6) (w 0x6e02983650036 0x1bda01fc0fb00a5 0x17cc00d86cf008a 0x1ba401f86d70e36)) (q (w 0xdd41b480508037 0x1ba416e80030be6 0x94372812d0a4e 0x94c2bf403f8036) (w 0x116314805507fe 0x14743d6849106a1 0xfc16e80450dee 0x149c1b486e90442))))) (q (q (q (q (w 0x9400d86e5025a 0xfc0058228807f 0x6c29386e506d2 0x153200dc12d004a) (w 0x34367402583ca 0x1bac35086e50e36 0xfe36b86e9001b 0x1b3c1f880b104e1)) (q (w 0x1ba436b803f0e36 0x16404581d2807f 0xd6c0e583d7025e 0x1eb4054860d0bc6) (w 0xc2f982df0ba6 0x1ba437586a10dca 0x6e01f801b0de2 0x1c6c11482e10e8d))) (q (q (w 0xfe228801b8036 0x19d2022c0e308cd 0xf9c37b829f07d2 0x14636b86cf042a) (w 0x1772029c49505e5 0x1bdc26f828b0346 0x1bd400d805100a6 0x1c6c36b86cf042a)) (q (w 0x6c263801b0632 0x14e1e086f080a3 0xcea028c6e500a2 0x218420040558576) (w 0x2c415080e30bea 0x1c6c36780a50be6 0x14600d8051063e 0xb3420c83190455)))) (q (q (q (w 0xc7c1f4838c80b7 0xbac1bc802c80bb 0xb605885c706be 0xb7c2e9871b0452) (w 0x1b5c35084290dca 0x14437a80030be6 0x198c001801b00ba 0xd7a02ec12d00a2)) (q (w 0x8a415f836d0caa 0xfa42ff836f00b6 0x17cc09686630036 0x14602e80510006) (w 0x6202dc10b0325 0x154c28284ef0312 0x137c17b820d0afa 0xfc37b4019842a))) (q (q (w 0x155438d86cf0032 0x178c315863705b2 0x1bd437786e50c1a 0x14435086eb0dae) (w 0x6637280530852 0x17cc16f85d30059 0x1b9400c80bd0006 0x10a435086d70dea)) (q (w 0xcec1ab800a8033 0x1c6c36780190017 0xb40138526805b 0xba016c019025a) (w 0x1c6c36782e109c2 0x1acc2f985390b1a 0x107c00c86d7005a 0x38c146401980a2)))))) (q (q (q (q (q (w 0xb6238833907aa 0x2c4007c00f0671 0x1344169403f8be6 0x5e00b833880bb) (w 0x5c05680a702fd 0x1bdc02e8052802f 0x194c1008017041a 0x1a8405a80570822)) (q (w 0x1b3c37786d70dd6 0x1b9409685970c0e 0x17ca029c60d0bc6 0x1b9436780530076) (w 0xf541a281ca80a7 0x1762e3860d0bc6 0x1741b781ef0a51 0x1b3c29386630dca))) (q (q (w 0x1c6c02980030be6 0x6c0288019025a 0x104440a819c80bb 0xdbc1e48141060e) (w 0x1bc41fc83d50722 0x171c1b682e500ba 0x17cc331813706be 0x174c30380530006)) (q (w 0xed437282df0b2e 0x1bac096801b0032 0x1c6c36780510dde 0xeb404e802c80a7) (w 0x6401f82f50706 0x6c029871b0d9e 0x149c2ae801a8033 0x6609680530032)))) (q (q (q (w 0x9ca00dc3570405 0xb34300402d86da 0x7dc2a6403f883a 0x694245846e80a7) (w 0x17e22481be80bb 0x1863e081e30449 0xa64011845105b9 0x18c43e081a300c2)) (q (w 0x8e00c86d7083a 0x982030c71b01d5 0xa040e28339004a 0x63c23682ed0072) (w 0x9611782d90fc6 0x32c01281cd0849 0x1bac350822f00c2 0x63c2cb86070dae))) (q (q (w 0x6437682d90fc6 0x38c30182dc804b 0xf3c16e40618566 0xb34127406381c6) (w 0xc1c23883d500c6 0x165c303846d0a52 0x992032c6ef0d46 0x18636b81c700c2)) (q (w 0x1094271821100cd 0x19423883d500c2 0x1a8c377818f004a 0x1bd436b86a10046) (w 0x1f8c25486f70dda 0x6429c855b05b2 0x5742278508804b 0x4c271807b02ea))))) (q (q (q (q (w 0x9f419c8067099a 0xbb401c8281038a 0x1b5c37586a108da 0x1884306862b0dda) (w 0x1a8c2cb860705b2 0x46423840398dde 0x1bdc14c8039090a 0xf5417986f68073)) (q (w 0xe4032848508e2 0x8c00c80250dea 0x6c1a940238dee 0x1f8c37a80f105c6) (w 0xb7200dc6e505b2 0x67a012c0e308ce 0x1ba42c282f907ae 0xd440b881eb060e))) (q (q (w 0xd4c1718797030a 0x12b40e4835706c6 0x1b5c3758449095e 0x131419b4039888e) (w 0xc7c0d186e905ba 0x1b5c23c847b060e 0x1a2030c2df0f5a 0x1842428039004a)) (q (w 0x10741e086e50036 0x184c37686f50de2 0x1f8c16f87ad0c1a 0x6e00c802305b2) (w 0xfac360802d00c5 0x38c16e80e50cea 0x181c16c86210dae 0xf04372402d8b2e)))) (q (q (q (w 0x19c26e81948073 0x18e14c86d704fa 0x1a2032c2510565 0xb8c01c806500c6) (w 0xb643f186f101e2 0x1bdc35186ef005a 0x6437a80230036 0xf341ea81908037)) (q (w 0x27c264836d04fe 0x38c16c862109be 0xf5413f80c08047 0x38c26f83990a46) (w 0x83400b828880c7 0x121403086e500cb 0x1074079802300c6 0x1bd436b86eb0d42))) (q (q (w 0x183431b85e30036 0x8e00c82d90c42 0xfc37282570419 0x132403d82150d9e) (w 0x1b5c37586a1013e 0x188430685e309be 0x140a01fc01305b2 0xa6c1ef829d0376)) (q (w 0x1b5c35083990a46 0x183431b862b09be 0x16410b817e80c7 0x68c3728337041a) (w 0x18c242847b00c2 0x8c19c8013007e 0x1a8420e830b0dd2 0x6c37686d70dd6))))))) (q (q (q (q (q (q (w 0x6430685e30dea 0x8c38d85c28047 0x1b5c37a801b09be 0xd94354401b8032) (w 0x3140ab84aa8047 0xfe08181110706 0x195a023c0470a51 0x17ca030c2f107ce)) (q (w 0x1b6a027c061009e 0x11420a40618616 0x1ba4011800c80c7 0x3637b80190dae) (w 0xf641fb85a7082d 0x3630d800c8047 0x1bd4375801b03f9 0x6400686f10dda))) (q (q (w 0x1bda006c6e90616 0x3cc3fb806580ca 0x1b5c37586a101c6 0x1bda034c60d0bc6) (w 0x1b3c0278017041a 0xce42948059059a 0x1a8430685e300d2 0x6c00c86d70dd6)) (q (w 0x13e02a86e5001a 0x17cc38d836d0495 0xb8c25886450e7e 0xc7c23387bf01c6) (w 0x3400d804f00ab 0xdb408f85f2809f 0x1941f586c1051a 0x38c07280f30cea)))) (q (q (q (w 0x1bb436b86eb0d42 0xb7c2e9860d0bc6 0x1a616680b480cb 0x1a42f9841507dd) (w 0x6c00680650a52 0x13c16f85590836 0xfc05a40658032 0x3c0588288807f)) (q (w 0x194372803f0be6 0x6420d801b001a 0x4bc2b7400d809e 0xc37285f30dda) (w 0x171a007c00d0032 0x1b3c00185f30bae 0x36006800f0e36 0x3e0fc836b0c1d))) (q (q (w 0x14f200cc811079d 0xdb42fc401b8a1a 0xfe208841f099a 0x13741b684590a59) (w 0xaa027c4c9099a 0x12da015c1870296 0x5a014c3af0052 0xac126406580b2)) (q (w 0xae10a855f01de 0x1a60a2811509b5 0x682035c3eb0155 0xb4403d82330896) (w 0x1f8c14384cd0992 0x14e42ad82d90c42 0xe4c1be406d813a 0xc8a037c4cd0992))))) (q (q (q (q (w 0x11c2039c0e30162 0x1534014816d0c4e 0x794213823300da 0x104c0e281a70992) (w 0x1f8c1ce82150a92 0x28c05682d90c42 0x4f403740298672 0x8cc2cd85c50546)) (q (w 0x69c26481e50002 0x152420981c5029a 0xb64310839d042a 0x29c16f8559082a) (w 0x22000c339015a 0x29c0a68033038a 0x26009839d0a92 0x4e34483c10d25))) (q (q (w 0xce30880930b75 0x1a3c3ce87b309d5 0x6b4294406d8d0a 0x1d60bd852880df) (w 0x14a203dc7a30a51 0xc9429440838bb2 0x21e2078528810b 0x14a203fc07f0a51)) (q (w 0x10c29440898b2a 0x22e21585288087 0x14a2047c5bd0a51 0x9a4294409184b6) (w 0x3e00785288127 0x1a04ac0030be5 0x117c20c400782b2 0xdc29340978822)))) (q (q (q (w 0x1cac00686868133 0x1074416409b8e1e 0x19941d7823c813f 0x1ba403e81d50dce) (w 0x1d2436b809f00aa 0xe404d872b0a72 0x105203ec72b0de2 0x1a1a012c72b004a)) (q (w 0x1b9203ec72b00fa 0x149c05880370ade 0x1a1c376807d012a 0x1a1a03ec70f0e56) (w 0x1322012c72b004a 0x1a1a04fc4270842 0x52c02940a18e1e 0x14e0178415002a))) (q (q (w 0x10c427684450a29 0xeac1d382e306da 0x14e42c6824d013a 0x1b5a053c2d90fc6) (w 0x13743f840a98e56 0xebc1d3836d09da 0x17cc39580a30cca 0x16342af809d0fb2)) (q (w 0x2ae10a809b0a72 0xfc419c80450dd1 0x29c1d78664808b 0x17cc02282470146) (w 0x14e43a48215004a 0x1cac34386ed0136 0x5c0e8402584b2 0xfcc02c865b07be)))))) (q (q (q (q (q (w 0x9400bc6e50576 0x1bc437b86870156 0x11a439586a10dda 0x16fc30685e300fa) (w 0xb64310809f05be 0x9638780a9042a 0x1ba40af80f70d0d 0x17f2022c6f7012a)) (q (w 0x2c4183813f1022 0x16fc37886870e42 0x1b94174805985be 0x25400180450186) (w 0x1f439586ed0dae 0x963878025083a 0x1b843dd820b08e1 0x18c2f940a7863e))) (q (q (w 0x1b842d28559014e 0x1b8403086df00fa 0x18634285d500fa 0x1cac34380550c35) (w 0xb7c2f185bf002e 0x1bc437b86870c1a 0x1cac35086eb0dda 0x184012807d08d2)) (q (w 0x196c37440178e1e 0x262012c6f70576 0x15638780170e56 0x25434380b10add) (w 0x5c39586ed0dca 0x17ac00bc70f00aa 0x1b9401d868680ab 0x2542e386868077)))) (q (q (q (w 0x15c007865280c3 0x15439586e50d0e 0x1a1a007c0170e1e 0x1c3c395800f00a2) (w 0xf0441686e4802f 0x38401f40518e56 0xfe39586d7042a 0xfc16e800901d9)) (q (w 0x1cac36b821508d2 0x1d7421a808c8013 0x7543324055875e 0x17ca02ac6e900aa) (w 0xfc3748055007a 0x1bc4028800904b2 0x5c00786d70d0e 0x126429740098e56))) (q (q (w 0x7201ec4f9056e 0x13e407a401d8c76 0x1254049875b0096 0x5c004845b0092) (w 0x15fa004c70f001e 0x21c0448663007a 0x3c00b872b0e1e 0xc249403f8012)) (q (w 0x126c037808080a3 0x188c2e9801d02b2 0x1e402886e9012e 0x1b5c2938663007a) (w 0x3c00b872b0e1e 0x2601f8009012a 0xedc3de807f02a9 0x12040ad80191022))))) (q (q (q (q (w 0x1ea200ec00f0632 0x8542a484cd01c6 0x68c23b82d90c42 0x7423f80a90822) (w 0x854054403d8632 0xdb416c8621099a 0x74208803d08b2 0x243958024803b)) (q (w 0x24395861c804b 0xdc026803d803a 0x1cac02240378e56 0x94054870f0012) (w 0x149a004c01d006e 0xf400dc70f0036 0x5c00780090e56 0x1bdc01186e88013))) (q (q (w 0x7c03d8030803b 0x20c047804300d2 0x5c00fc4190166 0x17ca011c00f0012) (w 0xfdc37480910262 0x2a437b86e50576 0x11a401080350046 0x3c0048017051e)) (q (w 0x86387872b048a 0x1594217807502c1 0xb8c30b80190592 0x106404280590632) (w 0x2400f86e50106 0x8404a872b001e 0xf641fc4019802e 0x1bdc37880190dd2)))) (q (q (q (w 0x5c00f86e5051e 0x24007872b048a 0x102c1f140198e1e 0x5c00484190032) (w 0xc4c3e54009801e 0xdb41c28176801f 0x41c1e940178012 0xa7c40a8675060e)) (q (w 0x1bdc05086ef0d46 0x3c3b880f90033 0xcfc0548215002e 0x242d186070e56) (w 0x5e133800f8222 0x3e435181130031 0x4442d186070ee2 0x6616c8621042a))) (q (q (w 0x7dc27381870a99 0x17420a802f0fb2 0x28437786a30b86 0x1d2412286a10dee) (w 0x168c30385390b1a 0xb643108215013e 0x7c0088018803f 0x3c2f980a9002e)) (q (w 0x2007c0090e56 0x1bb437786a3005a 0x628d80090e56 0xfca008c0a90026) (w 0x1bbc243806500be 0x1bdc37886e50d0e 0x184c2f186a10dda 0x27c00880138c1a)))))))) (q (q (q (q (q (q (w 0x1cac00780a9042a 0x3e00482d90c42 0x2a439580010d0d 0x1bbc01483108023) (w 0x1a8437686f105ba 0xb6431082450e56 0x2a400782150012 0x3e39586870022)) (q (w 0x1f640a5818704c5 0x25429c858d005e 0xb643108215013e 0x137c02e84e70d0e) (w 0x104c26485a30c0e 0x4610a82d90c42 0x4437b806b009d 0x854065845f0dd2))) (q (q (w 0x1bb4054864b0826 0x1cac00780950dde 0x1c3c00482d90c42 0x6240b781a0801f) (w 0x139c0cb842d06f2 0x161c02e8201099a 0x1b9437786a30b86 0x91435086ed0dee)) (q (w 0x27c2d186070fc6 0x4616c8621042a 0x105407980150055 0x17cc050802f0162) (w 0x16343a48429014a 0x158437240158a72 0x1bc430685e3002a 0x5639586d7001e)))) (q (q (q (w 0xbc0b5859100c1 0x25420f872b0d0e 0x3c00485390b1a 0x3e38780150152) (w 0x184401982370b59 0x5e0078245002b 0xfb4296832d0e49 0x394052853a8033)) (q (w 0xabc01c80190cea 0x183429c85e30e92 0x3c054872b09e6 0x26c00480170836) (w 0x7e07c872b0142 0x10dc15c82b7000d 0xf12003c58f0692 0x1c13780bb07da))) (q (q (w 0x149c325801904ee 0x1c3c00f80030cc6 0x106c00784f30e56 0x1e004809b002e) (w 0x5e39580b50c35 0x2c420a80730039 0x4b400980170be6 0x1bac00780a9048a)) (q (w 0x14e43a4841b0dee 0x3e3958009000e 0x2c007872b0141 0x28439586f10072) (w 0xa4c293400f8e56 0x171c17185870e56 0x3c0018095025a 0x4e39580a10e56))))) (q (q (q (q (w 0x18f418382e106a9 0x1eb42ae86e905ba 0x4c00386f705be 0x3c395812d0a4e) (w 0x63410f85c68027 0xaec16b83fd07ba 0x26c28080130dca 0x25437b86ef0de2)) (q (w 0x3c30686130bc6 0x2843958009000e 0x1c3c11640078e56 0x26c0248001001f) (w 0x106c00a80070152 0x604d8009048a 0x419d83570cfd 0x17ea000c09b000e))) (q (q (w 0x22c025881f093e 0x116c0248009083e 0xa12009c0070136 0x15c40d282ed039a) (w 0x8c4278818f0c4a 0x1bbc03386ed0d46 0x1f8c29c855b0d42 0x5616c8621013e)) (q (w 0x2a410a87d9001d 0x404a85390b1a 0x54003809b0092 0x146c39580a9042a) (w 0x3e004809b0a02 0xcc11c83e70c71 0x91420d800f0c22 0x4001809b0012)))) (q (q (q (w 0x22da007c0130003 0x116c00784f3103e 0x6003809b0002 0x1cac006870f00d9) (w 0x2400082d90c42 0x17cc27b8664801b 0x157c3ec809d0146 0x3bc1be400f842a)) (q (w 0x28c0ea85a90672 0x63c131805302ba 0x174266836d001e 0x1bdc34384e509ce) (w 0x1bbc03386ed0d46 0x14e42c687490d42 0x14042d186070fc6 0xb643108215013e))) (q (q (w 0x439580a90e1e 0x42006c00d0012 0x1cac3878527004e 0x3404a8003000e) (w 0xe05480090002 0xec18582ef0dd1 0x1cac37b80170be6 0xc20d8007048a)) (q (w 0x638780090002 0x116402d83890ee1 0x4d41b5804700e2 0x149c286864b0cc6) (w 0xe041ab8040801b 0x1434372800d0dd2 0x198c29386ed004e 0x1c3c0028095026a)))))) (q (w 0x2400180070e56 0x14342f640018002 0x26c03b853d0e1e 0xe39580070002) (w 0x1c3c343800b0075 0x1cac00080030be6 0x4003872b0036 0x14dc38d82290136))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h23 h32 h44 h48 h55 h59 h61 h95 h97 h102 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u114 := (R u102 (R u98 Z1740 98) 102)
  have u38 := (R u102 Z1905 102)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1225,(R u63 Z2401 63),Z3799⟩,⟨(R u1 Z426 1),Z1455,(R Z2751 u125 125),Z3962⟩,⟨Z646,(R (R Z1796 u97 97) u100 100),Z3071,Z4110⟩,⟨Z967,Z2089,Z3524,Z967⟩⟩,⟨⟨(R u65 Z118 65),Z1277,(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z517,(R Z1521 u32 32),Z2794,(R Z3987 u32 32)⟩,⟨Z718,Z1893,(R Z3198 u61 61),Z718⟩,⟨(R u82 Z1012 82),Z2198,Z3620,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R (R Z2645 u119 119) u123 123),Z3882⟩,⟨Z551,(R u127 (R u95 Z1586 95) 127),Z2912,(R Z4026 u23 23)⟩,⟨(R u48 Z795 48),Z1959,(R u63 Z3269 63),(R u48 Z795 48)⟩,⟨Z1076,(R Z2300 u61 61),Z3688,Z1076⟩⟩,⟨⟨Z391,(R Z1415 u32 32),Z2691,Z3919⟩,⟨Z617,(R (R u34 (R Z1729 u2 2) 34) u38 38),Z2968,Z4064⟩,⟨(R u82 Z903 82),(R u48 Z2028 48),Z3458,(R u82 Z903 82)⟩,⟨Z1126,(R u48 Z2342 48),Z3756,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1229,(R u48 (R Z2458 u44 44) 48),Z3806⟩,⟨(R u65 Z443 65),(R (R Z1471 u31 31) u61 61),Z2757,Z3969⟩,⟨Z652,Z1866,(R (R Z3096 u44 44) u59 59),Z4127⟩,⟨(R u18 Z974 18),Z2109,Z3574,(R u18 Z974 18)⟩⟩,⟨⟨(R Z139 u71 71),Z1286,Z2594,Z3854⟩,⟨Z525,Z1535,Z2859,Z4006⟩,⟨Z722,(R u102 (R u98 Z1932 98) 102),Z3220,Z722⟩,⟨(R Z1044 u23 23),(R Z2220 u123 123),Z3637,(R Z1044 u23 23)⟩⟩,⟨⟨Z276,(R (R Z1363 u31 31) u59 59),Z2653,Z3886⟩,⟨Z564,(R u127 (R u95 Z1594 95) 127),(R (R Z2934 u59 59) u61 61),(R Z4031 u23 23)⟩,⟨Z820,(R Z1979 u55 55),Z3318,Z820⟩,⟨(R u18 Z1087 18),(R (R Z2323 u111 111) u125 125),Z3706,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z400 u71 71),Z1430,Z2700,Z3935⟩,⟨Z624,Z1763,Z2977,(R Z4069 u32 32)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2047,Z3465,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1182,(R u102 Z2364 102),Z3761,Z1182⟩⟩⟩,⟨⟨⟨Z88,Z1242,Z2488,Z3823⟩,⟨(R u65 Z450 65),(R u95 Z1484 95),(R Z2778 u38 38),Z3976⟩,⟨Z659,(R Z1877 u38 38),(R (R Z3119 u123 123) u128 128),Z4143⟩,⟨(R u82 Z997 82),(R u34 Z2122 34),Z3589,(R u82 Z997 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u18 Z1303 18),(R (R Z2619 u55 55) u59 59),Z3863⟩,⟨Z531,Z1540,(R Z2883 u55 55),Z4016⟩,⟨(R Z747 u31 31),(R u102 (R u98 Z1942 98) 102),(R (R Z3226 u125 125) u128 128),(R Z747 u31 31)⟩,⟨Z1058,(R (R (R Z2270 u100 100) u106 106) u112 112),Z3644,Z1058⟩⟩,⟨⟨Z287,Z1370,Z2664,Z3902⟩,⟨Z599,(R u127 (R u95 Z1599 95) 127),Z2948,Z4040⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3327,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1107 82),(R Z2327 u125 125),Z3721,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z404 u71 71),Z1437,(R (R Z2724 u55 55) u61 61),Z3944⟩,⟨Z631,Z1769,Z2991,(R Z4075 u32 32)⟩,⟨(R Z938 u23 23),Z2067,Z3491,(R Z938 u23 23)⟩,⟨Z1212,(R u63 (R u48 Z2385 48) 63),Z3765,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1265,Z2525,Z3830⟩,⟨Z486,Z1500,(R u102 Z2787 102),Z3980⟩,⟨Z668,(R u102 Z1886 102),(R Z3123 u128 128),Z4160⟩,⟨(R u82 Z1007 82),(R (R Z2191 u44 44) u59 59),Z3596,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),Z2630,Z3874⟩,⟨Z543,Z1546,(R (R Z2907 u119 119) u128 128),(R Z4020 u23 23)⟩,⟨(R u48 Z784 48),(R u102 (R u98 Z1949 98) 102),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u48 Z784 48)⟩,⟨Z1069,Z2285,Z3670,Z1069⟩⟩,⟨⟨(R u7 Z315 7),Z1394,Z2673,Z3913⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),(R Z2962 u123 123),Z4053⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2016 48),Z3337,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1115 82),(R u48 Z2332 48),Z3737,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1441,(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨Z637,Z1791,Z3004,Z4083⟩,⟨Z953,Z2080,Z3500,Z953⟩,⟨Z1218,(R u63 Z2394 63),Z3787,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1226,(R u63 Z2402 63),Z3800⟩,⟨(R u65 Z437 65),Z1464,(R (R Z2752 u119 119) u125 125),(R Z3963 u23 23)⟩,⟨Z648,(R u34 Z1800 34),(R (R Z3092 u44 44) u59 59),Z4114⟩,⟨Z970,Z2102,Z3525,Z970⟩⟩,⟨⟨(R u65 Z128 65),Z1280,(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨Z518,(R Z1526 u32 32),(R u102 Z2795 102),(R Z3988 u32 32)⟩,⟨Z719,Z1894,(R Z3199 u61 61),Z719⟩,⟨Z1023,Z2211,Z3632,Z1023⟩⟩,⟨⟨(R u65 Z239 65),Z1337,(R (R Z2646 u119 119) u123 123),Z3883⟩,⟨Z556,(R u127 (R u95 Z1588 95) 127),Z2920,(R Z4028 u23 23)⟩,⟨Z804,(R u7 Z1962 7),(R u63 (R u48 Z3270 48) 63),Z804⟩,⟨(R u18 Z1077 18),(R Z2302 u61 61),Z3697,(R u18 Z1077 18)⟩⟩,⟨⟨Z395,(R Z1420 u32 32),(R (R Z2696 u100 100) u114 114),(R Z3922 u23 23)⟩,⟨Z618,Z1746,Z2969,(R Z4065 u32 32)⟩,⟨(R u82 Z906 82),(R u48 Z2031 48),Z3460,(R u82 Z906 82)⟩,⟨(R u95 Z1157 95),(R u48 Z2345 48),Z3758,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1230,(R u48 Z2459 48),Z3810⟩,⟨(R u65 Z446 65),(R (R Z1473 u31 31) u61 61),Z2762,Z3970⟩,⟨Z653,Z1867,Z3111,Z4128⟩,⟨(R u18 Z981 18),(R (R Z2112 u97 97) u106 106),Z3575,(R u18 Z981 18)⟩⟩,⟨⟨Z172,(R u18 Z1290 18),Z2597,Z3858⟩,⟨Z528,Z1536,Z2871,Z4007⟩,⟨Z723,(R u102 (R u98 Z1936 98) 102),Z3221,Z723⟩,⟨(R Z1046 u23 23),(R (R Z2221 u111 111) u123 123),Z3639,(R Z1046 u23 23)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z1364 u31 31) u59 59),Z2654,Z3896⟩,⟨Z565,(R u127 (R u95 Z1595 95) 127),(R (R Z2935 u59 59) u61 61),(R Z4032 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2005 u111 111) u119 119),Z3319,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1089 18),(R Z2324 u111 111),Z3716,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z401 u71 71),Z1432,Z2706,Z3939⟩,⟨Z626,Z1764,Z2978,(R Z4071 u32 32)⟩,⟨Z917,(R u102 Z2053 102),Z3467,Z917⟩,⟨(R (R Z1203 u23 23) u32 32),Z2365,Z3762,(R (R Z1203 u23 23) u32 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1247,Z2499,Z3826⟩,⟨(R u65 Z452 65),(R u95 Z1487 95),(R Z2779 u38 38),Z3977⟩,⟨Z663,(R u102 Z1880 102),(R (R Z3120 u123 123) u128 128),Z4147⟩,⟨(R u82 Z998 82),(R u34 Z2125 34),Z3591,(R u82 Z998 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1306 18),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z532,Z1541,(R Z2884 u55 55),(R Z4017 u23 23)⟩,⟨(R (R Z772 u71 71) u111 111),(R u102 (R u98 Z1943 98) 102),(R (R Z3227 u125 125) u128 128),(R (R Z772 u71 71) u111 111)⟩,⟨Z1059,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3651,Z1059⟩⟩,⟨⟨(R u102 Z288 102),(R u95 Z1372 95),Z2665,(R Z3903 u32 32)⟩,⟨Z600,(R u95 Z1600 95),(R (R Z2959 u123 123) u125 125),Z4045⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3328,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1108 82),(R (R Z2328 u111 111) u125 125),Z3722,(R u82 Z1108 82)⟩⟩,⟨⟨Z405,Z1438,(R (R Z2726 u55 55) u61 61),Z3945⟩,⟨Z632,Z1770,Z2992,(R Z4076 u32 32)⟩,⟨(R Z940 u23 23),Z2070,Z3493,(R Z940 u23 23)⟩,⟨Z1214,(R u63 (R u48 Z2388 48) 63),Z3769,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1268,(R (R Z2537 u97 97) u114 114),Z3831⟩,⟨Z497,Z1507,Z2788,(R Z3981 u23 23)⟩,⟨Z669,(R u102 Z1887 102),Z3177,Z4167⟩,⟨(R u82 Z1008 82),(R (R Z2193 u44 44) u59 59),Z3598,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1325 82),(R (R Z2641 u119 119) u123 123),Z3875⟩,⟨Z545,Z1547,(R (R Z2909 u119 119) u128 128),(R Z4022 u23 23)⟩,⟨(R u48 Z786 48),(R u102 (R u98 Z1950 98) 102),(R u63 Z3265 63),(R u48 Z786 48)⟩,⟨Z1070,Z2294,Z3680,Z1070⟩⟩,⟨⟨(R u7 Z318 7),Z1398,Z2678,Z3914⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z4055⟩,⟨(R u18 Z891 18),(R u48 Z2019 48),Z3339,(R u18 Z891 18)⟩,⟨(R u82 Z1119 82),(R u48 Z2333 48),Z3739,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1447,(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨Z638,Z1792,(R (R Z3015 u106 106) u114 114),Z4103⟩,⟨Z962,Z2083,Z3505,Z962⟩,⟨Z1222,(R u63 Z2396 63),Z3789,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1227,(R u48 Z2450 48),Z3801⟩,⟨(R u65 Z440 65),(R (R Z1469 u31 31) u61 61),Z2753,Z3965⟩,⟨Z650,(R u34 Z1802 34),(R Z3093 u59 59),Z4116⟩,⟨(R u18 Z971 18),Z2103,Z3547,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1282,(R u34 (R u18 Z2560 18) 34),Z3847⟩,⟨Z519,Z1532,(R u102 Z2799 102),Z3997⟩,⟨Z720,Z1898,(R Z3200 u61 61),Z720⟩,⟨Z1032,(R (R Z2217 u111 111) u123 123),Z3633,Z1032⟩⟩,⟨⟨(R Z244 u71 71),Z1341,Z2647,Z3884⟩,⟨Z558,(R u127 (R u95 Z1589 95) 127),Z2932,(R Z4029 u23 23)⟩,⟨Z814,(R u7 Z1965 7),(R u63 (R u48 Z3272 48) 63),Z814⟩,⟨(R u18 Z1081 18),Z2309,Z3703,(R u18 Z1081 18)⟩⟩,⟨⟨Z398,Z1424,(R (R Z2697 u100 100) u114 114),(R Z3925 u32 32)⟩,⟨Z621,Z1751,Z2971,(R Z4067 u32 32)⟩,⟨(R u82 Z907 82),(R u102 Z2040 102),Z3462,(R u82 Z907 82)⟩,⟨(R u95 Z1166 95),(R Z2354 u38 38),Z3759,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1235,(R u48 (R Z2460 u44 44) 48),Z3813⟩,⟨(R u65 Z447 65),(R u95 Z1475 95),Z2768,Z3971⟩,⟨Z654,Z1868,Z3112,Z4129⟩,⟨(R u18 Z983 18),(R (R Z2114 u97 97) u106 106),Z3579,(R u18 Z983 18)⟩⟩,⟨⟨Z184,(R u18 Z1297 18),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨Z529,Z1538,(R Z2880 u55 55),Z4008⟩,⟨Z724,(R u102 (R u98 Z1937 98) 102),(R (R Z3224 u125 125) u128 128),Z724⟩,⟨Z1053,(R (R Z2222 u111 111) u123 123),Z3641,Z1053⟩⟩,⟨⟨Z281,(R (R Z1367 u31 31) u59 59),Z2655,Z3897⟩,⟨Z593,(R u127 (R u95 Z1597 95) 127),(R (R Z2938 u59 59) u61 61),(R Z4033 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2006 u71 71) u111 111),Z3323,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1094 18),(R (R Z2325 u111 111) u125 125),Z3718,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z402 u71 71),Z1433,(R (R Z2721 u55 55) u61 61),Z3940⟩,⟨Z628,Z1765,Z2989,(R Z4073 u32 32)⟩,⟨Z926,Z2064,Z3488,Z926⟩,⟨Z1210,(R u102 Z2375 102),Z3763,Z1210⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1248,Z2511,Z3827⟩,⟨Z455,Z1490,Z2781,Z3978⟩,⟨Z664,(R u102 Z1881 102),(R Z3121 u123 123),Z4151⟩,⟨(R u82 Z999 82),(R u34 Z2134 34),Z3593,(R u82 Z999 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u82 Z1316 82),Z2623,Z3868⟩,⟨Z539,Z1542,Z2898,(R Z4018 u23 23)⟩,⟨Z777,(R u102 (R u98 Z1944 98) 102),(R Z3229 u128 128),Z777⟩,⟨Z1063,Z2276,Z3661,Z1063⟩⟩,⟨⟨(R u102 Z293 102),(R u95 Z1373 95),Z2670,Z3906⟩,⟨Z605,(R Z1658 u128 128),(R (R Z2960 u123 123) u125 125),Z4049⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3333,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1109 82),Z2329,Z3733,(R u82 Z1109 82)⟩⟩,⟨⟨Z406,Z1439,Z2736,(R Z3946 u32 32)⟩,⟨Z633,Z1789,Z2995,(R Z4077 u32 32)⟩,⟨Z950,Z2076,Z3495,Z950⟩,⟨Z1215,(R u63 (R u48 Z2390 48) 63),Z3773,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1271,(R (R Z2538 u97 97) u114 114),Z3833⟩,⟨Z512,Z1509,(R u102 Z2789 102),(R Z3982 u23 23)⟩,⟨Z670,(R u102 Z1888 102),Z3194,Z670⟩,⟨(R u82 Z1009 82),(R (R Z2195 u44 44) u59 59),Z3601,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1328 82),(R (R Z2642 u119 119) u123 123),Z3880⟩,⟨Z547,Z1548,(R (R Z2910 u119 119) u128 128),(R Z4023 u23 23)⟩,⟨(R u48 Z790 48),(R u102 Z1955 102),(R u63 Z3266 63),(R u48 Z790 48)⟩,⟨Z1074,(R Z2297 u61 61),Z3684,Z1074⟩⟩,⟨⟨(R u7 Z361 7),Z1403,Z2680,Z3916⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z2965,Z4060⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2020 48),Z3341,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1120 82),Z2339,Z3745,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1452,(R Z2749 u119 119),Z3957⟩,⟨Z639,(R (R Z1794 u97 97) u100 100),(R (R Z3016 u106 106) u114 114),Z4104⟩,⟨Z963,Z2086,Z3506,Z963⟩,⟨Z1223,(R u63 Z2398 63),Z3791,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1228,(R u48 (R Z2456 u44 44) 48),Z3803⟩,⟨(R u65 Z441 65),(R (R Z1470 u31 31) u61 61),Z2755,(R Z3966 u32 32)⟩,⟨Z651,Z1852,(R (R Z3094 u44 44) u59 59),Z4125⟩,⟨(R u18 Z972 18),Z2106,Z3551,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1285,(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨Z524,Z1534,(R Z2801 u114 114),Z3998⟩,⟨Z721,(R Z1904 u97 97),(R Z3201 u61 61),Z721⟩,⟨Z1043,(R (R Z2219 u111 111) u123 123),Z3635,Z1043⟩⟩,⟨⟨Z275,Z1349,Z2652,Z3885⟩,⟨Z559,(R u127 (R u95 Z1592 95) 127),(R (R Z2933 u59 59) u61 61),(R Z4030 u23 23)⟩,⟨Z817,(R u7 Z1971 7),Z3317,Z817⟩,⟨(R u18 Z1083 18),Z2320,Z3704,(R u18 Z1083 18)⟩⟩,⟨⟨Z399,Z1427,(R (R Z2699 u100 100) u114 114),Z3930⟩,⟨Z622,Z1752,Z2972,(R Z4068 u32 32)⟩,⟨(R u82 Z910 82),(R u102 Z2041 102),Z3463,(R u82 Z910 82)⟩,⟨(R (R Z1178 u71 71) u119 119),(R u102 Z2363 102),Z3760,(R (R Z1178 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1236,(R u48 (R Z2461 u44 44) 48),Z3817⟩,⟨(R u65 Z449 65),Z1478,(R Z2776 u38 38),Z3975⟩,⟨Z657,(R Z1874 u38 38),(R (R Z3118 u123 123) u128 128),Z4131⟩,⟨(R u18 Z985 18),(R (R Z2115 u97 97) u106 106),Z3582,(R u18 Z985 18)⟩⟩,⟨⟨Z194,(R u18 Z1299 18),(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨Z530,Z1539,(R Z2881 u55 55),Z4015⟩,⟨(R u7 Z729 7),(R u102 (R u98 Z1938 98) 102),(R (R Z3225 u125 125) u128 128),(R u7 Z729 7)⟩,⟨Z1057,Z2259,Z3642,Z1057⟩⟩,⟨⟨(R u102 Z282 102),Z1369,Z2656,(R Z3900 u23 23)⟩,⟨Z595,(R u127 (R u95 Z1598 95) 127),Z2946,(R Z4035 u32 32)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2007 u71 71) u119 119),Z3325,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3719,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z403 u71 71),Z1436,(R (R Z2722 u55 55) u61 61),(R Z3943 u23 23)⟩,⟨Z630,Z1768,Z2990,(R Z4074 u32 32)⟩,⟨Z937,Z2065,Z3489,Z937⟩,⟨Z1211,(R (R Z2378 u106 106) u112 112),Z3764,Z1211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1254,Z2512,Z3829⟩,⟨Z471,(R Z1498 u125 125),(R u102 Z2782 102),Z3979⟩,⟨Z667,(R u102 Z1882 102),(R (R Z3122 u123 123) u128 128),Z4158⟩,⟨(R u82 Z1000 82),Z2170,Z3595,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1319 82),Z2624,Z3873⟩,⟨Z542,Z1545,(R (R Z2906 u119 119) u128 128),(R (R Z4019 u23 23) u32 32)⟩,⟨(R u48 Z781 48),(R u102 (R u98 Z1948 98) 102),(R u63 Z3235 63),(R u48 Z781 48)⟩,⟨Z1065,Z2281,Z3665,Z1065⟩⟩,⟨⟨(R u7 Z309 7),(R Z1391 u123 123),Z2671,Z3908⟩,⟨Z606,(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4050 u32 32)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,Z3335,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1113 82),(R u48 Z2330 48),Z3735,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1440,Z2745,Z3949⟩,⟨Z634,Z1790,Z2998,(R Z4078 u32 32)⟩,⟨Z952,Z2077,Z3496,Z952⟩,⟨Z1216,(R u63 (R u48 Z2392 48) 63),Z3784,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1274,(R (R Z2539 u97 97) u114 114),Z3835⟩,⟨Z513,Z1510,(R u102 Z2793 102),Z3986⟩,⟨Z694,Z1892,Z3196,Z694⟩,⟨(R u82 Z1011 82),(R Z2196 u59 59),Z3613,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R Z2644 u123 123),Z3881⟩,⟨Z548,(R u127 (R u95 Z1583 95) 127),(R Z2911 u128 128),(R Z4024 u23 23)⟩,⟨(R u48 Z792 48),Z1958,(R u63 (R u48 Z3267 48) 63),(R u48 Z792 48)⟩,⟨Z1075,(R Z2299 u61 61),Z3686,Z1075⟩⟩,⟨⟨(R u7 Z362 7),Z1404,Z2682,Z3917⟩,⟨Z616,(R u34 Z1720 34),Z2966,Z4061⟩,⟨(R u82 Z902 82),Z2021,Z3447,(R u82 Z902 82)⟩,⟨(R u82 Z1121 82),(R u48 Z2341 48),Z3749,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1453,(R (R Z2750 u119 119) u125 125),Z3960⟩,⟨Z645,(R (R Z1795 u97 97) u100 100),(R (R Z3017 u106 106) u114 114),Z4109⟩,⟨Z964,Z2088,Z3521,Z964⟩,⟨Z1224,(R u63 Z2399 63),Z3794,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
