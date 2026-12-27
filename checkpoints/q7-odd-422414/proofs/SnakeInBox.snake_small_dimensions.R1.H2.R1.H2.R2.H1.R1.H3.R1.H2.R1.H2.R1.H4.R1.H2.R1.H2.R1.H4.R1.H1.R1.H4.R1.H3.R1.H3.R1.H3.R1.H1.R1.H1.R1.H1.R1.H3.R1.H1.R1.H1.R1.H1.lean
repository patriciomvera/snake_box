import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2517773 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3359063) (lf 141838208024582) (lf 141838208024582)) (lf 1008894837821472912) (lf 127007486189767) (lf 57731273482311)) (node (node (lf 25840603750411) (lf 3473789) (lf 25840603750411) (lf 25840603750411)) (lf 129205167038635) (lf 44535523106831) (lf 132507057873101)) (node (node (lf 117108257235091) (lf 113261375242286) (lf 117108257235091) (lf 117108257235091)) (lf 32439284441139) (lf 6241853525) (lf 13872528070709319761976)) (node (lf 17044376608779) (lf 136901614297241) (lf 9150562459341049888920) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (lf 10846928735012546469894) (lf 7047028807) (lf 1908841)) (node (node (lf 96217938911371) (lf 117657408552976) (lf 96217938911371) (lf 96217938911371)) (lf 12684992683) (lf 1712209) (lf 13577380161131920359472)) (node (node (lf 47830836371475) (lf 138550679928886) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 52232641470535) (lf 14020102025498287898684)) (node (lf 121508719763613) (lf 103366643826858) (lf 12839492372788570325020) (lf 3326251))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 1663051) (lf 136905372803241)) (node (node (lf 82209907429036952849072136) (lf 126454038577176) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11142112670088899674126) (lf 114912858316945) (lf 203417436438578)) (node (node (lf 100615985488019) (lf 2064508) (lf 100615985488019) (lf 100615985488019)) (lf 34638441930803) (lf 53332287348821) (lf 8658067569)) (node (lf 88521357582479) (lf 139100906021037) (lf 139103053652125) (lf 3211577))) (node (node (node (lf 13624500363) (lf 3506547) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 5436448843) (lf 1062978719843958954)) (node (node (lf 3422740499) (lf 136349911810076) (lf 3422740499) (lf 3422740499)) (lf 62125695672337) (lf 8855378520966094717072) (lf 138554908508340)) (node (node (lf 48932092846103) (lf 131956428636256) (lf 48932092846103) (lf 48932092846103)) (lf 12282388631) (lf 119311441764505) (lf 3449251)) (node (lf 53328528744465) (lf 178126521466952) (lf 106390194929469984315408416) (lf 3211591)))) (node (node (node (node (lf 9799024774) (lf 3490135) (lf 9799024774) (lf 9799024774)) (lf 1417385) (lf 127007083520135) (lf 1612345848116297766)) (node (node (lf 43432789794823) (lf 3441023) (lf 43432789794823) (lf 43432789794823)) (lf 129205167022219) (lf 12322848423588720623630) (lf 139104396091597)) (node (node (lf 117108525703317) (lf 131953073193006) (lf 117108525703317) (lf 117108525703317)) (lf 32439284424723) (lf 16443416787) (lf 16712016089)) (node (lf 32437673615379) (lf 1116994424494424216) (lf 14765670602) (lf 3211553))) (node (node (node (lf 13355835527) (lf 3424615) (lf 13355835527) (lf 13355835527)) (lf 127005338443943) (lf 5973286921) (lf 66527500755017)) (node (node (lf 113810124955783) (lf 131951059927056) (lf 113810124955783) (lf 113810124955783)) (lf 15906250925) (lf 53331750412361) (lf 132506789224625)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 7852204085) (lf 12617996333166656798742) (lf 139104127525053)) (node (lf 990879889489035404) (lf 1548349) (lf 15101304989) (lf 3457327))) (node (node (node (lf 900812294652559497) (lf 3285391) (lf 900812294652559497) (lf 900812294652559497)) (lf 3825606697) (lf 58829174300683) (lf 1117020816129196200)) (node (node (lf 114909770817679) (lf 138548666662936) (lf 114909770817679) (lf 114909770817679)) (lf 97318524510351) (lf 132506252353743) (lf 8121131093)) (node (node (lf 118208171532423) (lf 128656685744206) (lf 118208171532423) (lf 118208171532423)) (lf 30239992635415) (lf 53332287348761) (lf 8657969249)) (node (lf 87971601760398) (lf 851282596235411612) (lf 6510338079) (lf 3391803))) (node (node (node (lf 9887797121271134789642) (lf 3252619) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 58827026571307) (lf 7315529805) (lf 68727060930667)) (node (node (lf 5570453523) (lf 102265185058846) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 5704933395) (lf 1892567)) (node (node (lf 84628054252200188107210760) (lf 131956831289446) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772813337) (lf 136903762043081) (lf 3383707)) (node (lf 88521357631633) (lf 14228750536) (lf 123709823844560) (lf 3244363)))) (node (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 1035945575865450695) (lf 128108608643239)) (node (node (lf 96216999387275) (lf 83572547584016) (lf 96216999387275) (lf 96216999387275)) (lf 1053944578930204810) (lf 114912858300559) (lf 1080994218401956012)) (node (node (lf 1237015) (lf 1490998) (lf 1237015) (lf 1237015)) (lf 11289668611578937106450) (lf 14564368533) (lf 2072701)) (node (lf 1286173) (lf 33539064422427) (lf 1810525) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059360903) (lf 13490512009) (lf 13282160193960348811304)) (node (node (lf 7600770206283894702214) (lf 86871619387416) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8707709976289488486540) (lf 53331750412305) (lf 132506722107568)) (node (node (lf 100615582834835) (lf 138550948364346) (lf 100615582834835) (lf 100615582834835)) (lf 12148170901) (lf 119311441748119) (lf 139104060407996)) (node (lf 1302559) (lf 68723570860077) (lf 14832738461) (lf 3162419))) (node (node (node (lf 5033287691) (lf 3457393) (lf 5033287691) (lf 5033287691)) (lf 11879653543) (lf 15772262603) (lf 1630362445917470794)) (node (node (lf 6493974569610265067656) (lf 102265050841116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96768768688294) (lf 123709085556881) (lf 68727597867093)) (node (node (lf 7896026205551489900690) (lf 123159664394326) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 11437260579116744491030) (lf 53332287332377) (lf 3219847)) (node (lf 18144022470673) (lf 4228341807) (lf 1843297) (lf 3547567))) (node (node (node (lf 918828891648401546) (lf 3449251) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827026554891) (lf 15906480331) (lf 68726792478765)) (node (node (lf 12013723795) (lf 123155906297886) (lf 12013723795) (lf 12013723795)) (lf 132503030833297) (lf 118211795902611) (lf 2039929)) (node (node (lf 101715631349909) (lf 136355146301546) (lf 101715631349909) (lf 101715631349909)) (lf 66524279136281) (lf 123709622493337) (lf 3522833)) (node (lf 123705863954577) (lf 56630687948871) (lf 123709555343520) (lf 3440975)))) (node (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (lf 30239724199943) (lf 1035945575865442438) (lf 15504007367)) (node (node (lf 113809185431687) (lf 100065222246416) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 936862535504150670) (lf 62129722695729)) (node (node (lf 47830836387863) (lf 126456051843126) (lf 47830836387863) (lf 47830836387863)) (lf 102816619585683) (lf 1761367) (lf 68726792364093)) (node (lf 51131384569883) (lf 11584834534455803985946) (lf 53332555702301) (lf 3211559))) (node (node (node (lf 110511187370119) (lf 3441003) (lf 110511187370119) (lf 110511187370119)) (lf 819750800968704134) (lf 15638143177) (lf 132506789404873)) (node (node (lf 44532435656719) (lf 1245208) (lf 44532435656719) (lf 44532435656719)) (lf 34637770743847) (lf 62128917192777) (lf 7852417075)) (node (node (lf 118208171548823) (lf 1884262) (lf 118208171548823) (lf 118208171548823)) (lf 16443187381) (lf 14430134423) (lf 1056831)) (node (lf 86441664369572614550798358) (lf 11658617006051033448476) (lf 139103322218701) (lf 3424567))) (node (node (node (lf 11476770955) (lf 3359091) (lf 11476770955) (lf 11476770955)) (lf 12416589993) (lf 13893197963) (lf 130307900137643)) (node (node (lf 7674638256168252850312) (lf 123155772080156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 132505178546321) (lf 139104933028021)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 12416639143) (lf 66526963769369) (lf 3293443)) (node (lf 53328528793617) (lf 4228243487) (lf 106390194929471084095537232) (lf 3260741))) (node (node (node (lf 43431850270727) (lf 3375485) (lf 43431850270727) (lf 43431850270727)) (lf 10994736881380184383498) (lf 14027432077) (lf 13429734148749316948012)) (node (node (lf 1220629) (lf 136350046027806) (lf 1220629) (lf 1220629)) (lf 1080961229026328720) (lf 1744981) (lf 70926621024345)) (node (node (lf 7969822186296669536392) (lf 138555109113976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11511308765289616048152) (lf 136904298930329) (lf 3162395)) (node (lf 123705863905425) (lf 12027664488512367419398) (lf 194620672491619) (lf 3162451))))) (node (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (lf 1008894837687255184) (lf 113812943986823) (lf 57731273482279)) (node (node (lf 43432789794827) (lf 3359103) (lf 43432789794827) (lf 43432789794827)) (lf 102816082649227) (lf 43435743043599) (lf 132507057873069)) (node (node (lf 99516339626131) (lf 117659421818926) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 7852466261) (lf 16712114409)) (node (lf 32437673631771) (lf 136901614280857) (lf 9150593986187843141784) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (lf 10847144907794660253702) (lf 5973352521) (lf 66528037642343)) (node (node (lf 113810124955787) (lf 123154966773776) (lf 113810124955787) (lf 113810124955787)) (lf 11611234445) (lf 53331750412365) (lf 132507057856721)) (node (node (lf 47832446984211) (lf 1523770) (lf 47832446984211) (lf 47832446984211)) (lf 3825639475) (lf 47834326425623) (lf 139104664527069)) (node (lf 121508719730837) (lf 12617998514) (lf 15101305045) (lf 3359023))) (node (node (node (lf 756688309946753158) (lf 3244397) (lf 756688309946753158) (lf 756688309946753158)) (lf 3825541159) (lf 58829174317131) (lf 132506789159081)) (node (node (lf 114908697059469) (lf 128653061865496) (lf 114908697059469) (lf 114908697059469)) (lf 11142112670088899641358) (lf 123709085573321) (lf 203416228479026)) (node (node (lf 118208171532435) (lf 117661569302606) (lf 118208171532435) (lf 118208171532435)) (lf 31339772796951) (lf 66526426882133) (lf 8658067553)) (node (lf 87971601760398) (lf 139100906021021) (lf 9298167940976408625308) (lf 3277113))) (node (node (node (lf 909820592747806859) (lf 3178869) (lf 909820592747806859) (lf 909820592747806859)) (lf 8560118009301034123400) (lf 6241755211) (lf 129758144315562)) (node (node (lf 5570224147) (lf 138548935098396) (lf 5570224147) (lf 5570224147)) (lf 62125695639569) (lf 8855446076609772716176) (lf 2040039)) (node (node (lf 48932092911641) (lf 136354475212896) (lf 48932092911641) (lf 48932092911641)) (lf 12282290327) (lf 123709622509769) (lf 3482023)) (node (lf 10625473221738958618640) (lf 1679561) (lf 123709890961617) (lf 3260743)))) (node (node (node (node (lf 1105927) (lf 3244381) (lf 1105927) (lf 1105927)) (lf 1482921) (lf 127008023109831) (lf 1612345848116068390)) (node (node (lf 43433863536647) (lf 3473791) (lf 43433863536647) (lf 43433863536647)) (lf 837765199746654346) (lf 12322848423588720590862) (lf 139104396091565)) (node (node (lf 954862087250813074) (lf 136351119769646) (lf 954862087250813074) (lf 954862087250813074)) (lf 3959873587) (lf 14295916693) (lf 16712016057)) (node (lf 32437673615371) (lf 1531963) (lf 1802450) (lf 3293473))) (node (node (node (lf 11208417415) (lf 3457383) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 14027399367) (lf 66527500754985)) (node (node (lf 113811198697607) (lf 136349106503696) (lf 113811198697607) (lf 113811198697607)) (lf 12684992653) (lf 62127843434569) (lf 132506990739664)) (node (node (lf 47832446984199) (lf 126456320278586) (lf 47832446984199) (lf 47832446984199)) (lf 7852171285) (lf 12617996332616565440534) (lf 139104597410012)) (node (lf 990895282853224596) (lf 33539064504349) (lf 16980353237) (lf 3506479))) (node (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (lf 7046832169) (lf 1486246156249423882) (lf 1117024664621220008)) (node (node (lf 97316510998665) (lf 86871887822876) (lf 97316510998665) (lf 97316510998665)) (lf 97318524477583) (lf 123709085573265) (lf 8121131061)) (node (node (lf 118209782210711) (lf 131955220676686) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835947558) (lf 66526426882121) (lf 3162371)) (node (lf 10671538318) (lf 1135011022429913260) (lf 6376054863) (lf 3522875))) (node (node (node (lf 86321394720907) (lf 3375481) (lf 86321394720907) (lf 86321394720907)) (lf 58827831877675) (lf 7315628109) (lf 62129722712141)) (node (node (lf 10134659219) (lf 1294366) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 5839151123) (lf 1892535)) (node (node (lf 84628054252200188107194376) (lf 136354877866086) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136309) (lf 119311441666201) (lf 3211529)) (node (lf 123705863954589) (lf 1630279) (lf 1013430876934635680) (lf 3342667)))) (node (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (lf 30239724216359) (lf 963883583378350214) (lf 15638257863)) (node (node (lf 113809185431691) (lf 85771570872336) (lf 113809185431691) (lf 113809185431691)) (lf 3288703019) (lf 114912858267791) (lf 1135037413930401964)) (node (node (lf 17044108140563) (lf 113261912113206) (lf 17044108140563) (lf 17044108140563)) (lf 102816619602099) (lf 16443482325) (lf 68727329366109)) (node (lf 33537319477275) (lf 32439015923739) (lf 68725987057749) (lf 3260709))) (node (node (node (lf 9740205152083657170950) (lf 3342697) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005875364007) (lf 14564335817) (lf 13282196222757367775272)) (node (node (lf 7600842263877932630150) (lf 95667712540696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1433647) (lf 62127843434513) (lf 1085497268139327664)) (node (node (lf 118207768879251) (lf 1687630) (lf 118207768879251) (lf 118207768879251)) (lf 16443154611) (lf 14564384967) (lf 1139544861982818492)) (node (lf 18144022421519) (lf 68723570860061) (lf 16980353181) (lf 3277107))) (node (node (node (lf 2885902347) (lf 3482023) (lf 2885902347) (lf 2885902347)) (lf 12416524455) (lf 13758980235) (lf 1630362445917470762)) (node (node (lf 7674566190327676371080) (lf 1277980) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768768688270) (lf 132505178579089) (lf 68727597867061)) (node (node (lf 7896026202252887867526) (lf 126458199326806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107957927) (lf 66526426865689) (lf 3227907)) (node (lf 53328528793629) (lf 4228341791) (lf 53332555800657) (lf 3178821))) (node (node (node (lf 918828892453707914) (lf 3539321) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827831861259) (lf 13758980237) (lf 68727060930637)) (node (node (lf 14161207443) (lf 126454441230366) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 14295916691) (lf 70926621122649)) (node (node (lf 6789122479188201341064) (lf 138554169589866) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119897) (lf 136903762026649) (lf 3277079)) (node (lf 88521223381137) (lf 47834057990151) (lf 1013430876934635680) (lf 3457359)))) (node (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (lf 56628540203047) (lf 1646665) (lf 15504007335)) (node (node (lf 96217938927759) (lf 102264245534736) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 114363102478478) (lf 13577380161132188991568)) (node (node (lf 47830433718279) (lf 128655075131446) (lf 47830433718279) (lf 47830433718279)) (lf 102266796671155) (lf 52232775721043) (lf 14020102025498824900700)) (node (lf 51131384602653) (lf 11584834533905444192282) (lf 68725987057693) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 3457387) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487942) (lf 14564270217) (lf 132506789404841)) (node (node (lf 44533509529617) (lf 113259898847256) (lf 44533509529617) (lf 44533509529617)) (lf 25841409253391) (lf 62128917192721) (lf 6644457523)) (node (node (lf 100615582834823) (lf 1917034) (lf 100615582834823) (lf 100615582834823)) (lf 12685058197) (lf 14430036119) (lf 778303)) (node (lf 86441664369572614550798350) (lf 103916399665309) (lf 123709890863261) (lf 3473719))) (node (node (node (lf 13624254603) (lf 3391859) (lf 13624254603) (lf 13624254603)) (lf 11879653513) (lf 129206509461643) (lf 129207851638955)) (node (node (lf 7674638256168252833928) (lf 126454307012636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688749) (lf 132506252353681) (lf 139104664330421)) (node (node (lf 31338296188951) (lf 138552827412566) (lf 31338296188951) (lf 31338296188951)) (lf 12416639127) (lf 66526426767385) (lf 3326211)) (node (lf 18143888220177) (lf 630857) (lf 106390194929471084095537184) (lf 3293509))) (node (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (lf 102816082665643) (lf 15906611405) (lf 13429788191944845393964)) (node (node (lf 15944596496403) (lf 138549069316126) (lf 15944596496403) (lf 15944596496403)) (lf 1080961229026295952) (lf 6241820755) (lf 13872528070710125199448)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 136903761928345) (lf 3244315)) (node (lf 725166411895472272) (lf 12027736546106405347334) (lf 1884387) (lf 3277139))))) (node (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (lf 368681) (lf 127008023060679) (lf 57731273252903)) (node (node (lf 43433863536651) (lf 3383707) (lf 43433863536651) (lf 43433863536651)) (lf 129205167055019) (lf 12322848423588720623686) (lf 139104127639757)) (node (node (lf 117110136283283) (lf 123156980039726) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 14564368595) (lf 16712114393)) (node (lf 32437539397651) (lf 136901614182553) (lf 14832787659) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3359079) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 7047094345) (lf 62129454243913)) (node (node (lf 113811198697611) (lf 126453501706256) (lf 113811198697611) (lf 113811198697611)) (lf 15906218155) (lf 62127843434573) (lf 132507057856689)) (node (node (lf 30238650327047) (lf 113262180548666) (lf 30238650327047) (lf 30238650327047)) (lf 4094074931) (lf 12617996333166656897094) (lf 139104664527037)) (node (lf 121508719730829) (lf 12617998506) (lf 15101305037) (lf 3408175))) (node (node (node (lf 900812294115631238) (lf 3309933) (lf 900812294115631238) (lf 900812294115631238)) (lf 2751782921) (lf 43435877294091) (lf 136904835670185)) (node (node (lf 88520417992841) (lf 131951596797976) (lf 88520417992841) (lf 88520417992841)) (lf 11142112669538808283150) (lf 132505178595529) (lf 2007157)) (node (node (lf 118209782145171) (lf 123159127523406) (lf 118209782145171) (lf 118209782145171)) (lf 34638441930775) (lf 53332287348809) (lf 8658034801)) (node (lf 10738720918) (lf 139100905971869) (lf 6510338135) (lf 3309881))) (node (node (node (lf 15944059559947) (lf 3195253) (lf 15944059559947) (lf 15944059559947)) (lf 1400875) (lf 7315497035) (lf 129207784521898)) (node (node (lf 3422773267) (lf 95668115193886) (lf 3422773267) (lf 3422773267)) (lf 11216124826914660876304) (lf 1728595) (lf 2040023)) (node (node (lf 48932092846089) (lf 138553498501216) (lf 48932092846089) (lf 48932092846089)) (lf 828762948696850582) (lf 136904298930391) (lf 3514795)) (node (lf 10625756950164884619280) (lf 1745097) (lf 123709890961569) (lf 3342663)))) (node (node (node (node (lf 2617319431) (lf 3293533) (lf 2617319431) (lf 2617319431)) (lf 1482925) (lf 118211393151111) (lf 1612345298024710182)) (node (node (lf 43433863667727) (lf 3506559) (lf 43433863667727) (lf 43433863667727)) (lf 1053944579064430763) (lf 12322848423038629232654) (lf 132507057627309)) (node (node (lf 954862087519248530) (lf 138550143057966) (lf 954862087519248530) (lf 954862087519248530)) (lf 3691405331) (lf 14832836821) (lf 136905641238745)) (node (lf 10404098780955983101962) (lf 33539064487979) (lf 1802442) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3178857) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 14564270279) (lf 66528037642313)) (node (node (lf 113811198828687) (lf 138548129792016) (lf 113811198828687) (lf 113811198828687)) (lf 15906349229) (lf 44535523123217) (lf 132506990739632)) (node (node (lf 84023517438318590189256710) (lf 128655343566906) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416622771) (lf 119311441748167) (lf 139104597409980)) (node (lf 990895282853224588) (lf 68723570860085) (lf 14832803997) (lf 3522863))) (node (node (node (lf 1812062219) (lf 3408241) (lf 1812062219) (lf 1812062219)) (lf 7046897705) (lf 13893214411) (lf 1925227)) (node (node (lf 114908697043081) (lf 95667980976156) (lf 114908697043081) (lf 114908697043081)) (lf 96218744414351) (lf 132505178595473) (lf 8389566549)) (node (node (lf 118209782145159) (lf 136353267253326) (lf 118209782145159) (lf 118209782145159)) (lf 11437260579666835947542) (lf 66526426882073) (lf 3187075)) (node (lf 1318945) (lf 1135011022027194524) (lf 6376054815) (lf 3178813))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (lf 32438747488267) (lf 14027432139) (lf 62129722712109)) (node (node (lf 12013707411) (lf 113260301500446) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 1522263958689046546) (lf 1761463)) (node (node (lf 84122774184073) (lf 138553901154406) (lf 84122774184073) (lf 84122774184073)) (lf 31339772715033) (lf 136903762043033) (lf 3326221)) (node (lf 88521357598865) (lf 47834058006599) (lf 123709823844512) (lf 3359055)))) (node (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (lf 56628003282983) (lf 1035941177416278150) (lf 15638257831)) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (lf 4094009387) (lf 113813078204559) (lf 1135039063399170220)) (node (node (lf 17044108140551) (lf 117659958689846) (lf 17044108140551) (lf 17044108140551)) (lf 100617462112403) (lf 14832803989) (lf 68727329366077)) (node (lf 51129505521691) (lf 11584834534455804051498) (lf 53332555767837) (lf 3309861))) (node (node (node (lf 84122371432583) (lf 3359083) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 15638077641) (lf 13282196226605859799080)) (node (node (lf 7600842271574514024582) (lf 100065759117336) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 26941189349391) (lf 62128917192781) (lf 7852548179)) (node (node (lf 87421443301511) (lf 1753174) (lf 87421443301511) (lf 87421443301511)) (lf 12685090997) (lf 14430134471) (lf 1139544861982818492)) (node (lf 34636831121431) (lf 68723570810909) (lf 139103322218709) (lf 3359031))) (node (node (node (lf 5033385995) (lf 3506545) (lf 5033385995) (lf 5033385995)) (lf 11342766217) (lf 129206375243915) (lf 1630362445917274154)) (node (node (lf 7674638247921714299016) (lf 113260167282716) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96768768655502) (lf 132506252353737) (lf 13724936103172250435636)) (node (node (lf 7896026205551489900678) (lf 128657222615126) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416639155) (lf 66526963769417) (lf 3260675)) (node (lf 18144022437905) (lf 4228309039) (lf 53332555800609) (lf 3195205))) (node (node (node (lf 918828892453732493) (lf 3187075) (lf 918828892453732493) (lf 918828892453732493)) (lf 10994520702001000833034) (lf 14832771277) (lf 68727060930605)) (node (node (lf 14161436819) (lf 128653464518686) (lf 14161436819) (lf 14161436819)) (lf 797232803100295312) (lf 14430134419) (lf 66528306077785)) (node (node (lf 7969714099905612644488) (lf 136355548954736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 136904298930377) (lf 3375385)) (node (lf 123705863938201) (lf 56630151012359) (lf 1859683) (lf 3490127)))) (node (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (lf 56628003266567) (lf 5436416071) (lf 15503777959)) (node (node (lf 113810124972175) (lf 1179664) (lf 113810124972175) (lf 113810124972175)) (lf 7315365933) (lf 114363102445710) (lf 13577380161132188991536)) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (lf 100067639189650) (lf 48934106587159) (lf 14020102025498824900668)) (node (lf 121506840682645) (lf 103916399648939) (lf 68725718556701) (lf 3244331))) (node (node (node (lf 110511187435657) (lf 3506539) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981128999046) (lf 15638012041) (lf 128108608430249)) (node (node (lf 82209907356971112272592904) (lf 117657945423896) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 34637770711055) (lf 123709085573325) (lf 203417436569682)) (node (node (lf 118207768879239) (lf 1966192) (lf 118207768879239) (lf 118207768879239)) (lf 16443220149) (lf 972895731106496662) (lf 210015311609918)) (node (lf 86441664369572614550765582) (lf 139100906021045) (lf 139103322218653) (lf 3506487))) (node (node (node (lf 11476787339) (lf 3424627) (lf 11476787339) (lf 11476787339)) (lf 15637815465) (lf 15772246155) (lf 129758144512202)) (node (node (lf 1204243) (lf 128653330300956) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 8855446076609906966728) (lf 138555110105268)) (node (node (lf 31337759301641) (lf 126458870415456) (lf 31337759301641) (lf 31337759301641)) (lf 100617327796375) (lf 123709622509781) (lf 3350935)) (node (lf 53328528777241) (lf 696393) (lf 106390194929471084095471648) (lf 3342661))) (node (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (lf 129204361732267) (lf 15906480269) (lf 13429788193594314162220)) (node (node (lf 86321931657363) (lf 102266258800686) (lf 86321931657363) (lf 86321931657363)) (lf 1080961228892078224) (lf 7852433491) (lf 13872528070710125199416)) (node (lf 7969822190145161560200) (lf 136901614297269) (lf 9150593986187843240136) (lf 3359007)) (node (lf 1008894837821505688) (lf 12027736550504451858438) (lf 1917155) (lf 3293523))))) (node (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (lf 160532187676712) (lf 118210990497927) (lf 1612345848116297798)) (node (node (lf 25840603750407) (lf 3408255) (lf 25840603750407) (lf 25840603750407)) (lf 129204361715851) (lf 12322785372643846045710) (lf 139104127639725)) (node (node (lf 99516339658901) (lf 128654538260526) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 14832804051) (lf 16712114361)) (node (lf 32437539397643) (lf 1116994424628740264) (lf 14765670602) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3408231) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 7047159881) (lf 62129454243881)) (node (node (lf 96217938911367) (lf 128652524994576) (lf 96217938911367) (lf 96217938911367)) (lf 12685025453) (lf 44535523155985) (lf 132507057660081)) (node (node (lf 47830836371463) (lf 117660227125306) (lf 47830836371463) (lf 47830836371463)) (lf 4094107701) (lf 12617996333166656897046) (lf 139104664395965)) (node (lf 846764701413179532) (lf 12550815914) (lf 16980386013) (lf 3440943))) (node (node (node (lf 900812294652502150) (lf 3342701) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046766631) (lf 58829040082955) (lf 1080992019110232232)) (node (node (lf 97317584773263) (lf 136349643374616) (lf 97317584773263) (lf 97317584773263)) (lf 97318524510375) (lf 114912858284177) (lf 8389599349)) (node (node (lf 100615985488007) (lf 126457662455886) (lf 100615985488007) (lf 100615985488007)) (lf 34638307680295) (lf 66526963769431) (lf 8658034785)) (node (lf 10738720910) (lf 139100905906333) (lf 6510338127) (lf 3359035))) (node (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (lf 32438747504683) (lf 6241787981) (lf 1941613)) (node (node (lf 5570256915) (lf 100066161770526) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 5839167571) (lf 2039991)) (node (node (lf 84628054252200188107210772) (lf 128658296356966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515577) (lf 123709622509721) (lf 3547567)) (node (lf 88521357631641) (lf 1745101) (lf 123709890896033) (lf 3162443)))) (node (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (lf 12081004712) (lf 127007486173319) (lf 15638257891)) (node (node (lf 87420906365067) (lf 3539327) (lf 87420906365067) (lf 87420906365067)) (lf 1053937981860438154) (lf 114912858300615) (lf 1135039063399416012)) (node (node (lf 954862087519273109) (lf 102266795671606) (lf 954862087519273109) (lf 954862087519273109)) (lf 3959840787) (lf 16443449557) (lf 1121530463204868280)) (node (lf 10404224881745549475850) (lf 33539064487963) (lf 1720522) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 15638012103) (lf 66528037642281)) (node (node (lf 6420178585566483398790) (lf 85772107743256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218125) (lf 62128917192783) (lf 132506990543024)) (node (node (lf 87421443301523) (lf 136351925076026) (lf 87421443301523) (lf 87421443301523)) (lf 12685058227) (lf 14564384979) (lf 139104597278908)) (node (lf 990895282651824268) (lf 33539064438813) (lf 16980353229) (lf 3244337))) (node (node (node (lf 2885804043) (lf 3441009) (lf 2885804043) (lf 2885804043)) (lf 7046766601) (lf 129206509478091) (lf 59930564976683)) (node (node (lf 114910844690577) (lf 100066027552796) (lf 114910844690577) (lf 114910844690577)) (lf 792729753094504590) (lf 132506252353741) (lf 8389566517)) (node (node (lf 7895918115861830975622) (lf 138552290541646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437260579666835849238) (lf 66526963769429) (lf 3195139)) (node (lf 18144022470681) (lf 4228341815) (lf 6375989279) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (lf 58827831894059) (lf 14832738507) (lf 68726792478797)) (node (node (lf 14161191059) (lf 117658348077086) (lf 14161191059) (lf 14161191059)) (lf 132503030849681) (lf 14430150867) (lf 136354878636214)) (node (node (lf 101715631349911) (lf 131957099724906) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136297) (lf 136904298930389) (lf 3490065)) (node (lf 123705863954585) (lf 56630151028807) (lf 123709823778976) (lf 3408207)))) (node (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (lf 56628540153895) (lf 1035945575462789254) (lf 128108608413863)) (node (node (lf 96216999387271) (lf 95667175669776) (lf 96216999387271) (lf 96216999387271)) (lf 7315234859) (lf 114363102478534) (lf 1974385)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (lf 102816485367955) (lf 9003002018649834406036) (lf 68727329235005)) (node (lf 51129237069837) (lf 11584834534455804051482) (lf 68725987057741) (lf 3326245))) (node (node (node (lf 92919001325703) (lf 3391851) (lf 92919001325703) (lf 92919001325703)) (lf 127005875298439) (lf 14027399305) (lf 136905372803303)) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (lf 26941189316623) (lf 53331750395921) (lf 7852548147)) (node (node (lf 100615985504407) (lf 1835104) (lf 100615985504407) (lf 100615985504407)) (lf 12416622741) (lf 118211661586583) (lf 1056863)) (node (lf 17044242358287) (lf 68723570745373) (lf 123709890928797) (lf 3408183))) (node (node (node (lf 5033517067) (lf 3539313) (lf 5033517067) (lf 5033517067)) (lf 15637749927) (lf 15772278987) (lf 1630361895557480490)) (node (node (lf 7674638256168252850316) (lf 117658213859356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96218677297294) (lf 123709085524113) (lf 139104933028053)) (node (node (lf 7896026205551422750854) (lf 131955757547606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107859607) (lf 53332287234073) (lf 3285391)) (node (lf 53328528793625) (lf 4228309023) (lf 53332555735073) (lf 3227973))) (node (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (lf 10994736874783114616842) (lf 15906513101) (lf 68726792233005)) (node (node (lf 945853788350218387) (lf 131951999451166) (lf 945853788350218387) (lf 945853788350218387)) (lf 1080961229026328744) (lf 117661972979858) (lf 66528305946681)) (node (node (lf 7969822190145161576596) (lf 138554572243056) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11511025036863824265240) (lf 123709622395033) (lf 3522841)) (node (lf 123705863938193) (lf 56630687883271) (lf 7181492323) (lf 3539279)))) (node (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (lf 56628540137479) (lf 5973286983) (lf 1044962122311188646)) (node (node (lf 113811198713999) (lf 113259361976336) (lf 113811198713999) (lf 113811198713999)) (lf 11879686315) (lf 113813011087502) (lf 13577380161132188794928)) (node (node (lf 30238650327059) (lf 136351656640566) (lf 30238650327059) (lf 30238650327059)) (lf 102266662445202) (lf 48934106488855) (lf 14020102025498824769596)) (node (lf 103914654638221) (lf 103366643826858) (lf 12839366271999003951132) (lf 3309867))) (node (node (node (lf 110512261177481) (lf 3539307) (lf 110512261177481) (lf 110512261177481)) (lf 1035927981531652230) (lf 8560262142083443769480) (lf 136905372803273)) (node (node (lf 82209907429036952849072140) (lf 123155503644696) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11142112670088899674150) (lf 132505178595533) (lf 203417436569650)) (node (node (lf 118209782161559) (lf 2031736) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 1777753) (lf 8658067577)) (node (lf 86441664369572064459407374) (lf 103916399599773) (lf 139103053717661) (lf 3522871))) (node (node (node (lf 13624270987) (lf 3473779) (lf 13624270987) (lf 13624270987)) (lf 15637881001) (lf 1053955576194228362) (lf 129758144512170)) (node (node (lf 1812127763) (lf 131951865233436) (lf 1812127763) (lf 1812127763)) (lf 62125695688721) (lf 8265082710607389065360) (lf 136355885252788)) (node (node (lf 48929945346057) (lf 128657893703776) (lf 48929945346057) (lf 48929945346057)) (lf 12282388647) (lf 136903762043093) (lf 3416479)) (node (lf 53328528777233) (lf 696397) (lf 106390194929471083827036192) (lf 3162439))) (node (node (node (lf 43433863553039) (lf 3441021) (lf 43433863553039) (lf 43433863553039)) (lf 102815948431499) (lf 1695823) (lf 139104396091627)) (node (node (lf 99516071190675) (lf 1425454) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 5704933397) (lf 13872528070710125068344)) (node (lf 17044376608787) (lf 101717107875993) (lf 9150593986187843240088) (lf 3408159)) (node (lf 1008894837821505680) (lf 118211393167559) (lf 1892455) (lf 3342675))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ee44e82df11fd 0x25f625785c70909 0x126a4bfc43307d1 0x1a824c0c49f0856) (w 0x2214412498392f6 0x1df6442877c930b 0x258a4c3c8710f4d 0x23024c4c95d0c46)) (q (w 0x1564462498b8ab2 0x126a4c6c97512c2 0x262c4ae498f8982 0x21c4437498b92d6) (w 0x21bc438884e9323 0x15ac1f449938d42 0x265e44287a2932b 0x266643788711029))) (q (q (w 0x267637f899b8bbe 0x20424cfc6230df5 0x220c39e49a18efa 0x221443549a38ed2) (w 0x269e4428810934b 0x20444d4c8851105 0x26b62ef89ab8e7a 0x267c303898510d5)) (q (w 0x12ec44a49af8c46 0x1d8c41549b191ee 0x21aa4dac60d1367 0x26de39e89a99352) (w 0x161a4d2c9a50f69 0x17c00449b988ae 0x11b44bf49bb804a 0x212a4dfc49d137b)))) (q (q (q (w 0x270e44189c1910a 0xfa24e2c73d0d42 0x1e1a4e3c4c1098e 0x21a442149c98ece) (w 0x272e1f0867b0fae 0x21543b7c81b0edd 0x273e14282d6939b 0xe924e8c21b057d)) (q (w 0x264c4cf49d384ca 0x265e4cb884a9327 0x223a4eac88d0e79 0x1e1e3c3873d0ece) (w 0x275e3d488530f05 0x23fa4ecc3eb0939 0xf5c47549db87a2 0x127a4efc91113bb))) (q (q (w 0x188c4c149bf937e 0x278613782c09307 0x24a449785471359 0x132c24e49e3924e) (w 0x279e0f881c893cb 0x72a3d8c8750f61 0x185c32449e98296 0xeb438e49eb885e)) (q (w 0x11a4f6c73f0da6 0x12fc1f449ef8042 0x198a4f8c42b082a 0x6ea4f9c2d300be) (w 0x7d449b49f593ae 0x24dc2d3894093ef 0x27ee33f86aa93f3 0x17b42f785051379))))) (q (q (q (q (w 0x1f5a4fec58d0b16 0x167c1f0880b10d2 0x27fe33f865c8b3f 0x248a500c5770be1) (w 0x204a501c9410786 0x17c2502c87b10fa 0xf0c1d14a078992 0x282e09c81c49413)) (q (w 0x22506c0ad038d 0x1da443c4a0f8142 0x284e1bf81729423 0x1fca50ac81b1031) (w 0x13542f847f390a6 0x1fd640d87f4942f 0x1d843dc47ab8f56 0x286e43e87c89433))) (q (q (w 0x287649483c312c9 0x1e5c1f0875d0fb9 0x288626183e8943f 0x17b42f885b90b6a) (w 0x28862d28a209447 0x1cf2512c4f50011 0x12f42f748899112 0x15dc2b883e90b72)) (q (w 0x16d41f44a279446 0x11644994a298b72 0x28b6226858c9457 0x15844ca4a2f8b5e) (w 0x28c63b187a8932b 0x2542519c0a30011 0x241251ac5c70b96 0x163a51bc945015a)))) (q (q (q (w 0x171449a4a39944a 0x2b44814a3b926e 0x240e51b85c51286 0x24cc51ec4bd07d1) (w 0x23ac2e68934947f 0x290e44287b49483 0x245c37f89a5069d 0x21c44024a4592c6)) (q (w 0x14a4523c781100b 0x200644288009493 0x215a525ca190f01 0x23aa526c6a10ece) (w 0x214c4454a4f87a6 0xb0c3d4c73d0f52 0x294e3b387ac94a3 0x14a452ac8050fe1))) (q (q (w 0x16bc1f44a578916 0x296e185835094b3 0x245c48a8547123d 0x297e400881094bb) (w 0x1e12530c87d10f5 0xf3c52d47658eca 0x1f0443b878e8f0b 0x2b40e54a5b840e)) (q (w 0x29962d183e894c7 0xb5a533c7d307c1 0x1d743cb4a6986c6 0x216c360475d840e) (w 0x29ae40187978ebe 0x162a536c4590b19 0x2840e34a6f81e6 0xf54539c8ff14e3)))))) (q (q (q (q (q (w 0x71253ac9110012 0x29d653a8a77825e 0x29e62e685c511e1 0x29ee49485c5124d) (w 0x29f605180a11201 0x72a53fc28505a1 0x28cc4994a818142 0x2a161ea88fe9507)) (q (w 0x2a1e4998911015a 0x22544c2850cc5 0x28443f64a8b88b2 0x71c0a18a0e951b) (w 0x5040e24a0f838a 0x2a462d3858a951f 0x2044549c8850fd9 0x24fa54bc48b152b))) (q (q (w 0xffc24e4a998e7e 0x2a763a2893e9537 0xfa451484cf0bdd 0x1e0a54fc941127a) (w 0x1cfc4b14aa18fe6 0x1d244b14aa38e86 0x1d1c49f4aa58e8a 0x26cc4034aa7926e)) (q (w 0x1ee2554c5290c16 0x68c0864987930e 0x2ba0d1c33b0a2a 0x2aae24e849700be) (w 0x1fc2524ca490379 0x8cc16b4aad90e2 0x23ac1ec88fe955f 0x2ace311860a9563)))) (q (q (q (w 0x295e49a8a571265 0x29e44a885c911dd 0x25742e488f294f3 0x2ade2fb88f4956b) (w 0x172455cc5f712bd 0x16c40d44abb956e 0xb0c4eb81bc957b 0x27c435849d787b2)) (q (w 0x1ab421a864893e3 0xccc18f4abf8d5e 0x23cc0c188da9583 0x206c4464ac39256) (w 0x1e1e3c381bc911b 0x2a944b0874712e9 0x10cc21c86b0954b 0x21463b18850958b))) (q (q (w 0x2b1e2628639087d 0x2b2615082ad0cc5 0x21ac565c8851069 0x2b3e207849c959b) (w 0x14f228dc51b0dfd 0x1aaa568c3eb09ca 0x21c442e4ad3891e 0x11dc152869295ab)) (q (w 0x241435886ad05a2 0x2624108821b12c2 0x1edc37e834b0c42 0x216c3b4875f10d6) (w 0x1cec39b86bf10b2 0x1b1c4af895d0bee 0x34256bc96312ca 0x20d256cc05900ba))))) (q (q (q (q (w 0x2b3437e4adb9382 0x1cdc33489890ca6 0x221442c498992c6 0x2b7633386ac910b) (w 0x1ac435684770d25 0x1ac2570c25f15bf 0xf8c23b8ae38c92 0x712572cabf0d26)) (q (w 0x2ba609c8ae783ce 0xf32575c4ef0a79 0x8341c34aed866a 0x11bc22f4aef8412) (w 0x2b4578c58b0b1e 0x163c29a849e95e7 0x2bd62e485c711da 0x1c7a57bc3190745))) (q (q (w 0x1d7c43d8af98d8e 0x2bf612c82f495f7 0x24cc57fc0a90011 0x24ca580c9370b8e) (w 0x265429e4b038b8e 0x4cc2c7844d092a 0x188c34d4b0589ea 0x23dc4258b078cd2)) (q (w 0xfa442c84c50ed2 0x128427284ef0d7a 0x103409e849d0a7a 0x2c264ca86c70e6e) (w 0xbfc18583a711d1 0x216432b86bf04ca 0x1bfc4358769106a 0x2c24585c8b10ab2)))) (q (q (q (w 0x103424f8441089a 0x239c2e388ed0e6e 0x2c262e486c70dda 0x1944586cacb10f1) (w 0x23dc334871b161f 0xfa41ff849d098a 0x13d42c585910b5a 0x110422c844d0012)) (q (w 0x23b439b8b0915ea 0x1b1c3748ab50b8e 0x2c2a584c5c914f2 0x110422c8009160a) (w 0x239c2e388ed0e6e 0x23da585c5c90dda 0x12841f484c5160e 0x2aaa583c73708ea))) (q (q (w 0x1da44258b070a6a 0x2442c8093014a 0x139427a84ef0d7a 0x23b4585858f0b1a) (w 0x2aae2e486c70b8e 0x2c1c35e88851095 0x163424b84e509de 0x23da583c6c70b1e)) (q (w 0xb6416f86670d5e 0x1e8c41a82c30ca2 0x13bc1f448358e76 0x188429e843f1623) (w 0x21ac37f86fd0a7e 0x113424888350ed2 0x20d603b87370882 0x2c4e42d887d0f6d))))))) (q (q (q (q (q (q (w 0x2c5618586bf0696 0x225410d8835160d 0x26400e802511ca 0x2c24555840d0156) (w 0x1bb447385c711da 0x29e436386e9156a 0x14d42c748358b92 0x2162583cb071557)) (q (w 0xecc35f871f1422 0x2ad2508c7370616 0x23ec53c86e9160e 0x2c2e0028b0a9613) (w 0x12542e1850d0a79 0x13d42c7858b089a 0x97c21f4b178286 0x2c6e43587009633))) (q (q (w 0x2c7634f8adb0ca9 0x21bc38f876110fd 0x5240a1800890ff 0x72c590c459163f) (w 0x128424e4b238b1e 0x1ab425f8692964b 0xcd41d14b278d62 0x29844364b29865a)) (q (w 0x2c8a596c71b1657 0x28ea591c1cb0a72 0x261c1a54b2f8dca 0x1cec185826f058a) (w 0x1b0c290860c9663 0x1d7c3b1885b1056 0x1cec1a587b70f76 0x2cce150828e8a43)))) (q (q (q (w 0x28c59ac3a3074e 0xe9c02e8b32966f 0x21d43a54b338746 0x81c000878d1673) (w 0x2cf613482711677 0x18d259fc6c90dfd 0xee25a0c2070cda 0x1af427f816b03ba)) (q (w 0x19f42c986cd0e3e 0x2d04102824f0c4e 0x111c1f08551167e 0x4b413886530cae) (w 0x21043a787730002 0x1e343e687d3105a 0x1f8c3a687510eae 0x641fc87df0fc2))) (q (q (w 0xd3c304860d0842 0x20dc42d87b91052 0x1d843ba886b10f2 0x1e943d387690ebe) (w 0x171c39d87370f46 0x4b62fb85c90b8a 0xe9a0b5cb2f127d 0xb14491826505fe)) (q (w 0x2cc41868303025a 0x4b649b80770e76 0x252447a8b371259 0x257c2e385c90616) (w 0x4b617f82b3025a 0x2542102c5590dfd 0x2b5c2fb86e50a42 0xb0c16c895f0bfe))))) (q (q (q (q (w 0xd2c3dc87610f4e 0xee639d8077025a 0x163c4ab84910d61 0x182427282df0c42) (w 0x2742fb86c31142 0x25e2223c2d91286 0x1e3410386cb0d9e 0x92c27687f90e9a)) (q (w 0x1b0c35f860909fa 0xcbc18e80dd0bee 0x111c37283a7074a 0x1edc3af885b067e) (w 0x9943dd87631056 0x17142e382c30526 0x1d843d382c50772 0x1cec096834b0f72))) (q (q (w 0x24ec137892300ee 0x1ee43b087a7058a 0x1dc39d812d0696 0x13fe36388f8888f) (w 0x23ec55b86e50d7e 0xee42e4844714f2 0xd2c3db875f10b6 0x2c22096c73b025a)) (q (w 0x29436380091616 0x23d447288f90156 0x171c2e488ed11f6 0xe8a1dcca790dca) (w 0x21e4078871f0752 0x1ed429f87690a7a 0x125408b834f148a 0x162c2c788bf0b22)))) (q (q (q (w 0xcfc39d8737160a 0x251437289630d8e 0x216a223c4f50b9e 0x2c54494452190fa) (w 0x2ac0528009088e 0x258c2e786c7128a 0xee44b2890511e2 0x1cec53c86e51576)) (q (w 0x13d45784447825a 0x28405380090ea3 0x28dc482847f146a 0x2427a8af28eaf) (w 0x1dce53e8901014e 0xbfc37f89a50695 0x67445980f70ab2 0x2c5c582858b038a))) (q (q (w 0x24363814309ea 0x2b4054890d1216 0x240c53e86e50ee6 0x4b422387570b8e) (w 0x21aa096c73b0e6e 0xbfc37f86bf110a 0x67445980f70ab2 0x2c5c582858b038a)) (q (w 0x17dc363814309ea 0x241c486890b0012 0x1b943b980ad0152 0x1d5c2e3890314fa) (w 0x2c4c1a6419d8e6e 0x2582223c73b0d7e 0xa844c486930d5e 0xe8c1d382650592)))))) (q (q (q (q (q (w 0x111c17f830b1252 0x22fc2268491022e 0x257c2ff8b050b1e 0x259437289630d8e) (w 0x294055800909ea 0x241447885cf128a 0x67453c8abb0772 0x24e2096c12d0436)) (q (w 0xb64357419d8dd2 0x4b40ce8a3a8773 0x1b1c3718958825b 0x2442223c95b12a6) (w 0x28ec09687578dda 0x1dce18c8b36825b 0x1e9e42d887d104d 0x22e23dcc43b0089))) (q (q (w 0x1f365418933160a 0x22c45838b051515 0x23aa3e6c7cd11da 0x2a449947df8b92) (w 0x17242e387cd0fbe 0x17dc0968371126e 0xcfc37885ff0dde 0x67449a412d9282)) (q (w 0x4b649b85c5025a 0x6764b586e912b1 0x67437186e512a5 0x4b6096816a833b) (w 0x23ea0b5c6c71281 0x4b449d44ff89fe 0x4b43ab8a3a825b 0x1d343a58000825b)))) (q (q (q (w 0x1d3621584168e97 0x54c24f849b0dd6 0x1f36001800708b2 0x1f8e0a381410011) (w 0x72a3fcca611099 0xb424e484d8f9a 0x22ce53781ca9143 0x126a481c6c70d81)) (q (w 0x195a3a6c49f0e9a 0xa7c14849058bee 0x242e43e87a4920f 0x1f8a4c4cad30c3d) (w 0xb5251ac137109a 0x170a483c2d7120e 0xc2c1a64a378a0e 0x29be1378922948b))) (q (q (w 0x29f651d812d1645 0x2b4e48b85c71225 0x2b5e4b185c71299 0x163a583cb03126d) (w 0x29f45834b0980c2 0x1c7c586865694fb 0xe8c1d383a904ca 0xea44e94b0b8e6e)) (q (w 0x21e441c871f0cae 0x216442e87690ec2 0x110458582ff0d7e 0x1cdc2c5858f0b22) (w 0x2c2e10d834e93a7 0x1782589c44d093d 0x1d842cd81dd102a 0x1bfc41a886f1196))))) (q (q (q (q (w 0x12844ca88b106e2 0x14cc24f849d089a 0x171c47687370a7e 0x23e436386ed11ce) (w 0x23a22f0c5c90dca 0x172441ac30b13a6 0x86c16b88e490df 0xfac29e48e58422)) (q (w 0x209c1a8860d0222 0x216c3af88e50f6e 0x239c39d886f0d7e 0x1b9447c86c70dda) (w 0x110457a486f8b92 0x20e443782650cae 0x17862f086e9156a 0x1d8442e88350d7d))) (q (q (w 0x1b1c37688e70bc2 0x17862e486e511f2 0x1314328866911ed 0x11343b083e91072) (w 0x127c24e885d0882 0x139429a84ef0d7a 0x23d447c86c70bc2 0x171c2e488ed11f6)) (q (w 0x29f455a8abb126e 0x4b451d86e50dd2 0x178626283e8825b 0x13bc23d84970d2a) (w 0x1d862c7858d0a6a 0x1f2a41ac21b0589 0xa943b047678ece 0x115c2fd865d0cca)))) (q (q (q (w 0x4b453c88ed0dd2 0x19723b0c5c90b8e 0x2c8c46b47cb8bf6 0x2a451c486f91aa) (w 0x115c32e48e588ae 0x8161b882049473 0x4b402e88e51265 0x2253cc7610b8e)) (q (w 0x5240a185391612 0x29e63b08a790396 0x28ea53ec0f309ed 0x18642fd4a7994f2) (w 0x11ec23a865d092e 0x7141d181a10b86 0x141c27b80f301ea 0x249c22b858f0b1a))) (q (q (w 0x17142e3812d1286 0x4440e546198ec2 0x2ad610d860c8ec3 0x163443c85910e35) (w 0xc2c35f88590ed2 0x17fc3758447122a 0x198c2fa85fb0cce 0x250c30c84570cca)) (q (w 0x171c096873712b6 0x2c0a223ca790b8a 0x1ba42fd866508ae 0x4b60968a79088e) (w 0x1cdc37e86030695 0x4b449b44478e76 0x1abc21a84de825b 0x17c33246198d5a)))))))) (q (q (q (q (q (q (q (w 0x265c1614a7980ba 0x2aee33f865e932f 0x1caa4e0c9c10fd9 0x115c4994af58d8a) (w 0x2c5e25d86a0962b 0x2392597c67f0e55 0x24da472cb230146 0x239449947df8fbe)) (q (w 0x1f7c49b8a3b0b8e 0x2cc6394865c91cb 0x17ea5a0c0a70011 0x1bac2fd4b438dc6) (w 0x2d1e1d1828a968b 0x161c52cc5ab14b1 0x2d2e29c81ca9693 0x20d25a6c4f50b1d))) (q (q (w 0x143c36f48358e76 0x2d462d9858a969f 0x834197828f0749 0x216a5a9cb35063a) (w 0xf04107485b9216 0x2bd25abc3bd16ab 0x163a57ac6bd0cce 0xffc52c4b5988b2)) (q (w 0x20ea5adc49f0b0e 0xcf4395483b90a6 0xaa416948538e62 0xa9c1694b5d854a) (w 0x2d743988b5f8542 0x2d8612882d296bb 0xac11e4b63847a 0x2d9616982d704a2)))) (q (q (q (w 0x2d6a5b3c3330dbd 0x1b7a5adc49f0a6a 0x2da6398872b067a 0x2dae3ef853b0395) (w 0x1bb43ef8b2315a5 0x93c0078b3c95a7 0x195c306832b01f6 0x59c0b482050e02)) (q (w 0x1dd443588371056 0x1eec3b4875f0ec6 0x86c1a787b50f6e 0x24042fb855906e2) (w 0x2b5c4a489471176 0x171c5918b5110de 0x2394096873b0e6e 0x73422086e50a32))) (q (q (w 0x4e429c8111038e 0x240308b6515a6 0x1f7c0e581490286 0x3e49b86ed0dd2) (w 0x1edc07dc87d106d 0x72c29c858e82d3 0x3c24f8b02840b 0x3e51d893716d6)) (q (w 0x1272127c50909ed 0x1a9c348432b898a 0x1dd609780088ec7 0x21c441c482b826a) (w 0x1af4328885d90ba 0x1af442e865690df 0x24063b3839490bb 0x187a569c6390d55))))) (q (q (q (q (w 0x95430f4ad78422 0x2b1e56386390086 0xb04485c90b106d 0x80a581c73b0cae) (w 0x2bfa582c09d160a 0x2c1422f4b238146 0x23942c7858b08de 0x50c0e28007001e)) (q (w 0x1942472c7df1476 0x199c3554b058cce 0x4b45a888e496d7 0x1cc2096ca3b09ea) (w 0x2c0400748e58a26 0x28c5834b018fbe 0x4b4580800f0fbe 0x4b63108606801f))) (q (q (w 0x22e23efc8750fcd 0x29040e287e783de 0xd3408e8111001e 0x253a580c73b0f6e) (w 0x168c5104b078d8e 0x2db626485e89443 0x1f9c0074b6f8b4e 0x2dc622b858e8fcf)) (q (w 0x54c05680f3166e 0x22dc0e281c7004a 0x940978a3296e7 0x1f9c5b981c5038e) (w 0x10e430f892a8fcf 0x23f42fe83e90436 0x124424a8b330be2 0x163c22b85a30b4a)))) (q (q (q (w 0x54c05680f30b16 0x3c0e281c7004a 0x4741a7821102b2 0x1edc39d833f0fce) (w 0x23f658082ff0616 0x93c105872b0799 0x13243b1858b05fa 0x127c24e844d0bce)) (q (w 0x1bba519c005005a 0x1004594833d0e1e 0x12741f483cd085e 0x179c2d185a70b4a) (w 0x28cc0a988b30bca 0xa7c49183a3050a 0x7c40f582d705aa 0x1632519c1cb001e))) (q (q (w 0x248a599c49b0bce 0x28cc5998457166a 0x1f3600781cb0f9a 0x13243588613092d) (w 0x2cd422b8939127a 0x248c16082d912f6 0x2b405188ff0436 0x23f40f887cd00ee)) (q (w 0x56408e834f0422 0x1e94007873b0fce 0xc2c17f833f0f6e 0x10ec06d47e79602) (w 0x172c3f3893291fb 0x28ce2e688ea8fcf 0x10c6218842f04c5 0x24f23f3c7e71465)))))) (q (q (q (q (q (w 0xb7c3108a338d62 0x153416087011603 0x24fc45c889d11fe 0x1b9c0f781f1015a) (w 0x1cec39b89111482 0x1dc43687a5001e 0x2dd605688fe96e7 0xb641608b779482)) (q (w 0x2dcc03b87a50e76 0x28d40e54b738fce 0x146c42e4b799222 0x2adc47a84ff11f2) (w 0x23cc22b85a70dce 0x1734007873711ce 0x10042f48b790882 0x3c5b9849d085a))) (q (q (w 0xa3a28dc7e710da 0xcbc17e83a505aa 0x115c18e820b041a 0x248c0e58b3301e2) (w 0x24cc42681f10f9a 0x146400781ef0b96 0x1f9e33487208f9b 0x1cdc2c889f90766)) (q (w 0x1954586872090bb 0xe8c33482650752 0x3c42c889f9074e 0x3c2e887371166) (w 0x1a5c3e64b0d8396 0x2c34004802b146a 0x2ccc22084571276 0x72c28c81ef109a)))) (q (q (q (w 0x3c2e589331246 0x1afc59684468f9b 0x197c36383710cce 0x1b9448885fb127e) (w 0x22e42c585910dda 0x24dc49a81ef09ea 0x24cc00485c70b96 0x1cdc05680a70142)) (q (w 0x111e2ff88590f6a 0x19923dac6e51269 0x3d42fd83cd168e 0x8ec2c782090416) (w 0x126c05680a31506 0x169c1f484c30802 0x16342d485a30b4a 0x115c5208a3b005e))) (q (q (w 0x28d649a85cb1266 0x130c25e8a650b19 0x115c51a8b0d892e 0x24d42e589331476) (w 0x24cc5868a3a946b 0x24f2586c9350b96 0x199c3348b2d8d56 0x15344d7893c9667)) (q (w 0x24fc59385f70d8e 0x8ec373820904a2 0x24ec39b80ad047e 0x17144fc83eb146a) (w 0x100449c842f0b4e 0x10b42f881ef1172 0x168c2d283e90986 0x24cc586802f0b1a))))) (q (q (q (q (w 0x290451d89350b96 0x2c9e53e81ca961b 0x16342d1858f161a 0x24fa586ca3b1482) (w 0xac0e54b4786e2 0xf341d14b799482 0x2d94104820b0522 0x127430e823f047a)) (q (w 0x7ac2c585a70bce 0x71c079814101e2 0x28ec5bc80090396 0x2c3422c8a351482) (w 0x2de649a85cb1266 0xea45bdc3a51245 0x19a432a871d04de 0x1caa5bec7370d8e))) (q (q (w 0x27e44a085e9169e 0x1d7c43c883716fa 0xb0c3d187a50ed2 0x1ac449e869112f6) (w 0x82c128893f051e 0x8e430a86e30412 0x28ec108873b047e 0x110451a893b0b8a)) (q (w 0x2b403b844d08b2 0x2ddc520809d0152 0x172c4998b790922 0x24f25a7cb0d126a) (w 0x9bc3588b0305be 0x248c2fb825104ae 0x1bac3b989390476 0x110451a893b169e)))) (q (q (q (w 0x12445bb80ad00ee 0x227458680a91506 0x172c4998b79013a 0xfa251aca41126a) (w 0x2c0e2ae8563089a 0x2c362e781cb11d5 0x265e4bd89971305 0xf325a7c6690d3d)) (q (w 0x21c44144b798412 0x24cc2618a3e90e3 0xfa42d285e8947f 0x125c27783ff0a5a) (w 0x14b649984ef147e 0x17a25bec5a507d1 0x28d25bfc55d0b46 0xecc4694b818dda))) (q (q (w 0x2e1628683e89707 0x125a5c3c0ad0935 0x2a45414b8987fe 0x14b451a4a839266) (w 0x2845a5452d8b1e 0x2e2c374823e9717 0x173c4758b810012 0x28d42c7852d09ea)) (q (w 0x2e2c01382049717 0x28d429685cf11d6 0x2c7c0e5452d801e 0x28d416980611717) (w 0x2dfc1f44b8d8a5a 0x172449b8b7f889a 0x8f41288b8d11d6 0x102c24783ff047e))))))) (q (q (q (q (q (q (w 0xbc2968b81146a 0x2d8e5b1823e971b 0xfa45c7c5a30b15 0x1842298b63080a) (w 0x24dc0e58537163e 0x24cc2e785c711d6 0x14b45c08a35171a 0x1a5432f4b8d805e)) (q (w 0x162c4f885fb0b4e 0xb34165820908be 0x8f41f183e5085e 0x13d424a8415047e) (w 0x27c6017805f0012 0x27c25c8c46f0b15 0x24cc2e389370dd2 0x2e0451a8b8d092a))) (q (q (w 0x1ba451a49f18a5a 0x135c0a180b0971b 0x158c21f853d0922 0x244f88a35001e) (w 0x95412b852d00be 0x13d45c08b8d047a 0x14b402f8009146a 0x24cc2488b7e9727)) (q (w 0x28d42e485cf126e 0x17945074b7f8a5a 0x24dc27a853d0b16 0x2c7c05689330b8e) (w 0x8fc5c98b7f11d6 0x28d402f8009171a 0x8fe4f8852d1702 0x283e11f8b8b1469)))) (q (q (q (w 0x13d424e8b8f147d 0x17242e789371266 0x27c451a8a0f11d6 0x2d8a507c009047e) (w 0x14b450780610dd2 0x8fe51a8b81047e 0x2baa296c20d05f9 0x27c451a8a3f0aba)) (q (w 0x3c23f823f0056 0x8fc01389f1093a 0x27c4586893293e3 0x8fe11f80270056) (w 0x17a24f8c2d711fd 0x14cc24783ff14ca 0x157451f4a0f889a 0x24cc507853d093a))) (q (q (w 0x3c0e588eb0b9e 0x12742778a3e941f 0x283c29a800f1266 0x9743244a0f961a) (w 0x290251ac6ab0d5e 0xfa2507ca0f0396 0x17ba575c55d0ac6 0x15d41f44b0d83d6)) (q (w 0x14f25bfc50516c7 0x199c1dc4b8195d6 0x217439082c1127a 0x1da43af88790f4a) (w 0x1cec39b87c70f92 0x27e41d9826f0b22 0xd9418589108773 0xbfc07b810f066e))))) (q (q (q (q (w 0x9bc1d983b9072a 0x27e449d823f0e76 0x1b8c49f410f91a6 0x20d41b889390773) (w 0x124403b87a516e6 0x24f23d2cb77126a 0x17dc3348939158e 0x1d7c41b86570caa)) (q (w 0x27424a84410f4a 0x1e9645c8a410152 0x19a439087f90d39 0x10fc49e862112f6) (w 0xa9c15680430d5e 0xe941d483cd0412 0x24442fe87a504ca 0x248c3b98b35062e))) (q (q (w 0x1cdc2f881ef021e 0x24ec248805f00ee 0x27e42d4859108ae 0x168c1f485a70ba2) (w 0x2a404e80ad16ee 0x16145c08a411506 0x11fc5078495089a 0x43c2f281c4821f)) (q (w 0x12542c28b811482 0x146a087c44d141e 0x195c1b3883710fa 0x24e437785f706ca) (w 0x17f41f484390c3e 0x162c07a84f316fe 0x24ec24a8441047e 0x11fc541893508ae)))) (q (q (q (w 0x11342f48aeb1482 0x283c248810f0bde 0xe9c07a858a8a37 0x146c132826f1246) (w 0x2bac5208b771506 0x113449d810f0bd2 0x283c248847f08ae 0x23ac27a8a82821f)) (q (w 0x43c007451b8b92 0x1dce1048388821f 0x12cc3d2c6671659 0x1fb443d84870e36) (w 0x21ac43687690ebe 0xe9c49144878e6e 0x111c17f830b0f8f 0x196438d88790ed2))) (q (q (w 0x188c49e86ab0cce 0x1b1c1b884870dfa 0x117c45c889d0166 0x7bc0f8859113f2) (w 0x162c1f1842b085e 0x14d40148415038a 0x1dc220873707d6 0x173c4758a0f00be)) (q (w 0x1bb448885c7126e 0x1ba449c86e5127e 0x43c49985cb126a 0x11bc2c28b80888f) (w 0x24f23e4c58b090f 0x23fc26a821b132e 0x11b406480a707d2 0x17a42f680090942)))))) (q (q (q (q (q (w 0x1f2429784ef09ea 0x24fc49c8447090e 0x1bb437286e91222 0x172c4758937126a) (w 0x43c49985cf0b8e 0x1cdc507807700be 0x111e2c6810f8e76 0x11d451f85071701)) (q (w 0x24cc24b8447001e 0x188c3d24487821e 0x21e437e871b0c42 0x23fa3d2c73710d6) (w 0x19941328285106a 0x17dc185893b1246 0x1e8c42c86bd0d82 0x22e41b887a50ed2))) (q (q (w 0x1dc2f381ef0d8e 0x17ec488893f1272 0x1b943748b4b038a 0x16945c084e50dda) (w 0x171c475893713f2 0x164408784870b9e 0x28fc24b4487888e 0x28ec2e589330b46)) (q (w 0x43c2238487126a 0x1f262d18b7c890f 0xb0c30582d91601 0x1fb639d87a3104a) (w 0x43c2e58aab1269 0xdc43d247f9890e 0x7bc3f688b90ed2 0x17c44a0821b0d8e)))) (q (q (q (w 0x28a449c8911127e 0x102c37686e50a66 0x14ce2c883eb07fe 0xecc3d2c3a31245) (w 0x19a449e48258752 0x199c32e86ab1276 0x20de2a686fe906b 0x24fc1b388598d8e)) (q (w 0x86c48886e706ca 0x1da43af87ed10da 0x20d4390887910f6 0x100449c85fb104a) (w 0x22e407a83e9085e 0x163c2d185a511a6 0x7144fc81eb03de 0x23fc44e8533126a))) (q (q (w 0x1cdc5c3809d1506 0x16442e883eb047e 0x1fe4499849b00ee 0x1f22299c487021e) (w 0x24cc2998a4107fe 0x43c2c684870ff2 0xbec10482f88a67 0x111c23a8a6485f3)) (q (w 0xbee24385330856 0x23ac0e5851b0b1d 0x24dc2e3810f0b92 0x24ea087c2fb1476) (w 0x111e49c82fb8bee 0xb5a243caf50ca1 0x116c58f451b850e 0x99403d866511d6))))) (q (q (q (q (w 0x1da43d182bf0586 0x24f416f89831096 0x1cdc26584c9113a 0x17ec007810f0e76) (w 0x86c15986e5127e 0x1bb448886e91272 0x11742c745338942 0x14e42e788eb163e)) (q (w 0x115c24b45c9821e 0x172449985330ebf 0x248a299c10f0a76 0x1b1c4e988d31422) (w 0x14e42c889f90b52 0x244400785d1021e 0x17dc372893f0dda 0x3e2c586e91272))) (q (q (w 0x14cc49d810f0a72 0x3e007893a8a67 0x2c7c0508b0916c9 0x1ba4376810f0a72) (w 0x3a299c53311fe 0x173c499858f08ae 0x43c29c853311d6 0x1cdc5878720801f)) (q (w 0x3c44128b330bee 0x10bc20080091272 0x11040e0849d005a 0x43c22c84571276) (w 0x17144fc85911482 0x11342d183e9147e 0x16a446985cb1266 0x3c49a858b1476)))) (q (q (q (w 0x220441d86548a67 0x2094491872104de 0x2ddc4dd80f1166e 0x10e424e8b33015a) (w 0x1cdc29985f1085a 0x24ec2208a41021e 0x17144fc859108ae 0x11342d183e9147e)) (q (w 0x16a446985cb1266 0x3c49a858b1476 0x25ec1378b1c8a67 0x1f341c5890711fe) (w 0x132449e8669038e 0x1cdc24e84a10996 0x24ec2208a3b047e 0x54c0168a8308ae))) (q (q (w 0x1f8c415853301e6 0x24d42e5893308b2 0x8fe087800f1482 0x1cac39782ad0d21) (w 0x13244a085090a77 0xb424e823f147e 0x3cc2c281531506 0x116441587e30a66)) (q (w 0x28ec0878457089a 0x24d42e589331482 0x14ce2c6823f801e 0x14cc2d18a7d021d) (w 0x8fc2c7800f1476 0x43e2618a3c801f 0x125a11fc0ad093d 0x29343d645338992))))))))) (q (q (q (q (q (q (q (q (w 0x459c87d28b93 0xc2459d473787c2 0x13541f447698602 0x1eb604781c68f47) (w 0x163a3e6ca1f040d 0x10cc2f647d389ee 0x143c39547ed8bde 0x1fe628284f68a1f)) (q (w 0x71a218c431082d 0xf32412c08f03e2 0xfa241ac727067a 0x1d0c4a0403f807e) (w 0x220625d85de90bb 0x16324cbc81b10a9 0x274e2d789bb88a2 0x1cba507c1ef14ed))) (q (q (w 0x2e442c74a118b4e 0x1cf44d486fe943f 0x176a51dc6c71353 0x1ba42fd4a3d9356) (w 0x2936156872a9483 0x29961a68a4b0379 0x17a42f681f709c1 0x1a4a53ec3e707ca)) (q (w 0xe4c3614aab88f6 0x1b1437d4ac78cae 0x2a542ec4af58c42 0x1942580c4af0912) (w 0x297c2ef4b098cd2 0x15c41f44b0f8a52 0x18843584b1d8aee 0x2cce2b78b62965b)))) (q (q (q (w 0x2aaa3d1c4cf0f45 0x2cde35886ab0552 0x6e24d0c9a10bbd 0x1c021e9c3d30306) (w 0x266e31185591336 0x36c06b801d008d 0x2ce65b082d6808f 0x113c5a5c6850cb9)) (q (w 0x2d8e0f681c896c3 0x2d8a40cc9971031 0x292c1a64997811e 0x2dce257869a9497) (w 0x177a5bbc06b00c5 0x15642ed4b7f8952 0x2e2e128823a9703 0x14a439e888d1011))) (q (q (w 0x2e36443873c911b 0x1cf443d887d110d 0xf8243ec71b10f7 0x21e438e47dd8fba) (w 0x220c4d385d8910f 0x202640d88089107 0x206e09483d71119 0xe6c446c767111d)) (q (w 0x1f443df439b8e7a 0x1cf41a6888f0f7f 0x2e3e08e8371134f 0x125a5c8c4a1092d) (w 0x13245c9c49b0052 0x2e5e0e685ee972b 0x105a5ccc7bf06a1 0x267a5cdc4971726))))) (q (q (q (q (w 0x4a40dc49b7936e 0x270e4e1873c973b 0x149a5cfc6230c0d 0x19925d0c815100a) (w 0x1f5c1f04ba38882 0x1f6e3ed83e08faf 0x1bea4e5c29b1395 0x91c31a4ba59332)) (q (w 0x1cf25d3c6070c1a 0x2a542ee48839106 0x2a5c2ef4ba98912 0x2236446873c952f) (w 0xe5a5d5c1290699 0x2ab4414488d911a 0x17bc28685f09053 0x2eb61f8897c955b))) (q (q (w 0x6ea5d7c6370d55 0x9544f74bb180fa 0x267e3a2899e93df 0x26ba28dc0a10a35) (w 0x28c42649af8e8a 0x22063a48880909b 0x2c025cec3d71739 0x16dc53e4b018e92)) (q (w 0x29d653a89de94fb 0x2c3a532c3d714c9 0x1d1c4cd4b0f8b8a 0x295e0078a569337) (w 0x23acc7590001 0x1d3c000475b8eb6 0x1d4e3a980008e9f 0x81a000c7550001)))) (q (q (q (w 0x1e3c10347558f1a 0x1e3e3c882068f1b 0x81a3c8c793040d 0x1f541f042078f2a) (w 0xf863ec83e08f27 0x1cf23cac88f0e79 0x1f443b8473d9116 0x1dde3e887768ee3)) (q (w 0x1de23e8c875103d 0x21dc432477990ea 0x1d3e43b874e8fab 0x1e4a3c6c8770f19) (w 0x21a43a9479390ee 0x1e3e434878e8ea7 0x23ebc8690fad 0x21243c840019092))) (q (q (w 0xf8642483e08f23 0x1ff23c5c80f0f15 0x203c40647d9901e 0x1d6640787588ffb) (w 0x1db23edc80f0fb5 0x1f3c3d0476d8f9e 0x1d6e3e7875a8f43 0x2d9a3e7c25713d5)) (q (w 0x11dc3b1480d8a12 0x203e2e68b9c8ec7 0x260a40fc5c71601 0x173440d48498e8a) (w 0x219653d89e29037 0x1a4c154820915c5 0x21d623d86ae90d3 0x21de314862b0f99)))))) (q (q (q (q (q (w 0x1a7a445c0071669 0x11345cd488f9386 0x278e3448a349307 0x1aac35882a90d25) (w 0xfcc1f6873693d7 0x3ac19d810a94f7 0x2b8e0e281a9035a 0x1344580c1f70bdd)) (q (w 0x1741474b678b76 0x2ece08881c2973b 0x162a447c669111d 0x1d940dc4bb589ca) (w 0x2b543f841b993aa 0x1e41fa848a976f 0x2eee53088269773 0x17c00184170939))) (q (q (w 0x2efe284872e977b 0x19945e0c2a50d29 0x4742934bc38cba 0x21fe43f86fe978b) (w 0x20ca5e3c7db1061 0x148435e4bc98eb6 0x2f3652a85249797 0x19e45e7c7db1089)) (q (w 0x2540e44679853a 0x267c5668b0897a3 0x2762566c6c70bee 0x127a5e9c52900ee) (w 0x1140bc4bd588ae 0x19d433987cc97af 0x2f6e4e1869a97b3 0x14ea5eec335041d)))) (q (q (q (w 0x11042c64bdf8dae 0x2f8e36b872a97c3 0x2f9627284410b0d 0x1cc25e1c4571785) (w 0x12bc4414be7867a 0x2fa612686309107 0x1f925f5c5f70ca1 0x17041f44bed8eb6)) (q (w 0x1d7442345bf8b7e 0x143e286850e8b83 0x92437e4bef96d2 0x1c6a5f8c62f0d42) (w 0x18845b54bf38cd2 0x2fd62fc86be96d7 0x2fde217842b0d55 0x2fe635784350d59))) (q (q (w 0x2fee23384630909 0x121402880110eb5 0x11c422f4bfd8916 0x1cac2848b6897ff) (w 0x1bec5f486fe9803 0x300e079800897d3 0x1682602c3c5041d 0x1972405c7d71016)) (q (w 0x112a603c68108a2 0x3026245848500a2 0x1a6c350846b1395 0x118c32849cb8c46) (w 0x1d744194c0b88d6 0x1c7c50285da981b 0x2fce3638bf2940b 0x1632607c6f70d81))))) (q (q (q (q (w 0x13e45b44c1188ba 0x305601d82629827 0xa3a60bc0250011 0x176a60cc3a70782) (w 0xcbc18e4ba19742 0xe9c60ec3a51837 0x10cc21c89fa983f 0x308e14483a49843)) (q (w 0x17ba612c5a51375 0x199c3594c278f46 0x222e07a888a9853 0x19cc34d4c2b89ee) (w 0x309c2ae85ec985b 0x30a63108c28985f 0x30c61f1863913d5 0x1c619c45f0b19))) (q (q (w 0x43261ac58b09ee 0x3ae0bd817d01d6 0x30de2d885ad07d1 0x1974332847b1781) (w 0x1e3c3ce82769783 0x1e764d585dc84ef 0x1f7e60487df14cd 0x1caa319cbc70c65)) (q (w 0x110424349ab8d12 0x121e2c5858d09ca 0x14aa61cc4e50b0d 0xfa261dc4eb0242) (w 0x157c1f44c3d8c7e 0x15042ec455f8ad2 0x15cc1f44c3f8b26 0x11d44bf45738af6)))) (q (q (q (w 0x1a04355497f8a1a 0x310e12c820e9883 0x57e060815f0379 0x2d2a3cdc7590f35) (w 0xf043984b4b88a2 0xef43974c458d0e 0x4645874c478db2 0x1d6c3f54c4983ae)) (q (w 0x122c60480830112 0x1af2604c3f11876 0x182a625c88915aa 0xcf43704c4d8c42) (w 0x313e01d817a867b 0x1ac2628c29f05e9 0x1e8c6204c538942 0x315617886b29883))) (q (q (w 0x315e23d84710b0d 0xfa262cca151079 0x1a2c3964c5b88ea 0x2740f481c698bb) (w 0x31865e0858c98bf 0xfa2631c09d038d 0x10b45cd4c659306 0x14144dc4c67892e)) (q (w 0x31ae152828a98d3 0x26e2636c0930011 0x2f124dcc5130a12 0x2f7c1f44bc58a92) (w 0x29645f183e897bf 0x12ec0ef85dc97c7 0x31c622b8c6098df 0x5e2639c6c50e1d))))))) (q (q (q (q (q (q (w 0x31d620b802d0046 0x163263bc8190d3d 0xc0c35f4c79986e 0x641fd4c7b8d9e) (w 0x2da21fdc5270a4a 0x126a342c3e90d0a 0x14346344c7d80ba 0x31fe200849698d3)) (q (w 0x1632399c80d0e65 0x40407b4c8188ae 0x26664cc85da8203 0x1e4c00d87e107f1) (w 0x85c304401b8c12 0x1ae41a647e18c56 0x321609481bc9907 0x2e12643c4410935))) (q (q (w 0x113c4c74c8988de 0x322e23886aa931f 0x27aa2f0c4bf0bc1 0x32361f484c50c7e) (w 0x323e1f1844f1735 0x19fc610850f07d1 0xf8c1f3857c8a1f 0x15f621c857c9843)) (q (w 0x27aa434c47110d1 0x21a451a4c8b9916 0x1ece3d9831090d3 0x324634d88190bbd) (w 0x27aa649c5470bbd 0xfac22686070c42 0x2c9264ac49d0936 0x13cc2c54b2587d6)))) (q (q (q (w 0x32661398656992f 0x1b025d2cba50bbd 0x1a245b44c9b8d8a 0x94411c4c9d87ce) (w 0x327e23b83e88473 0x1a82650c3e70d21 0x206625d88811032 0x28b2651c6230d41)) (q (w 0x16942c64ca58b4a 0x28a43424ca79666 0x32a63628a108d0b 0x17c42f785751451) (w 0x32b6382872a9957 0x200a657c7f51079 0x1d9c1cc4bcb9796 0x32ce282858a9963))) (q (q (w 0x3d427b4cb587d2 0x32e625e8b32996f 0x1a24395870d0d55 0x176c57d88129977) (w 0x12ec63b888095f7 0x32f62cd8a0498ef 0x32fe2cd81df1409 0xc424c9c6231325)) (q (w 0x1af435f84e90682 0x1d5441187b10bf2 0x21fa188cbd90eba 0x194a1a0c7390d8e) (w 0x1b445ec47b184ca 0x11cc038487f8da6 0x18bc316831088e7 0x267c1db83b50766))))) (q (q (q (q (w 0x2fcc38d86ff0df6 0x221439c86c70e3e 0x26444098a611022 0xdd43804311902a) (w 0xe921dac7390c5e 0xa141d343b78506 0x18b43178bd89983 0x18be14483a68c5b)) (q (w 0x1d6a661c6c7123d 0xfa2662c1890316 0x19f2663c5bb0b6e 0xcbc1d34cc988d2) (w 0xb2c11c4ccb874a 0x18541684239804e 0x333e04b82d4999b 0xe92668c2ef05a5))) (q (q (w 0x1aa416a4cd3850a 0x335e17482d299ab 0x335266cc12f0395 0x29424f4cd58c2a) (w 0x2ce411e82d699b7 0x337e197872e99bb 0x29225bec50d16f9 0x31045994a498232)) (q (w 0xbbc16a4c418ade 0x338e0f581c699c3 0x1272672c50d1965 0x200458d4ce7815a) (w 0x15fc1f2858299d3 0x160e1778ac48aff 0xb52675c4cb0bdd 0x187411e4ced813e)))) (q (q (q (w 0xa9c154873099df 0x33ce12b823c99e3 0xb4267ac6f50e35 0xa9c3574cf78452) (w 0x6ac155807099f3 0x10041f44cfb8352 0x1b7a67fca2f19fb 0x84416b4d018a12)) (q (w 0x34160ef88ca9a07 0x1822683ca590b15 0xc2c35f4d0990e2 0x34363d386bc9a17) (w 0x188c32b8adb0d41 0x305e0788c1695b7 0x2afa687c50d0b15 0xb02688c20905d2))) (q (q (w 0x17241614d1394a6 0x345658489648b93 0xfa268bc46d09bd 0x50c0e54d0f9a1e) (w 0x346e19783cc9a33 0x3c40044d1d854e 0x16342838c5a9a3f 0x34862158c5b8b1e)) (q (w 0x712691c6710e39 0xa0c60f4d258286 0x343e50f8d0e9a4f 0x1a52694c30b0695) (w 0x31ac32e4d2b88f6 0x242c32a4c6b8cca 0x127c690849a9a5b 0x34be41d86569a43)))))) (q (q (q (q (q (w 0x2cea698c4570cc9 0x198210ac21d042a 0x294c15f46618bf6 0x209e07d88269a67) (w 0xcf269ac60d0cae 0xab434a433d8e4e 0x34de12d81788e4f 0x72a69cc6c70df9)) (q (w 0x16cc2c64d3b81e6 0x34fe28384f69a7b 0x350e2c78d418b1a 0x30641d14d4588b2) (w 0xc00381529833 0x2cae595871c9a8f 0x1272195c4030655 0x27ae26289eb085e))) (q (q (w 0xf942d58bbf1a0d 0x35262628416977f 0xe52596c4a11659 0x352e1e78301075a) (w 0x194a6a6c0a9159d 0x32aa6a7c26f0bee 0x10bc20b4cab9972 0x105e21684169aa3)) (q (w 0x19603280671675 0x1aaa033c5f70d7d 0x11c43324d538c7e 0x23444a4d558cbe) (w 0x1ec44f4d5780fe 0x122a6abcd5711da 0x12bc44f4d5987e2 0x357625986a09ab7)))) (q (q (q (w 0x3242542ca851221 0x1e1a648c749095e 0x4a42934d5f811a 0x23ac0ec889c9ac3) (w 0x166c2ed4d63926e 0x359e341865e9acb 0x1222532c12914c9 0x12bc4994d69895e)) (q (w 0x2dca6b6c69b1ad7 0x1c9c1d24b738e92 0x1e52393cd550cbe 0x23447549019202) (w 0xaf44d14d6f9266 0x2a4c4c2848b0c16 0x29c0e442bd87e2 0xd026b9c1351ae3))) (q (q (w 0xc741cf4d758a8e 0x35e614180089aef 0x35ee39685130dbd 0x17ec32f4d7d8e62) (w 0x1ce459586fc9aff 0x360613d820e9657 0xdfc6c083550741 0x248c55889df06f6)) (q (w 0x248c1e08d83949e 0xdec1bf820f149e 0x188c5954d8593be 0x2afc49e8b2b8cd2) (w 0x2cac688893c9b0f 0xd9c49c893f0d8e 0x35fc49d4d899282 0x2caa6bfc2331b12))))) (q (q (q (q (w 0xb42595c93d0d8e 0xea415382ad1afe 0x36041078d851b06 0xdec1c0837f1246) (w 0x35fe5278ab113be 0xea449c86c71b0d 0x83c15682a7127e 0x360e19a836706fe)) (q (w 0x96412f8adf1655 0xd9c6c1838715de 0xea432689390e22 0x72a577c93f066a) (w 0xb42595c0a7026a 0xa841538b2b047a 0xe041c28a85041e 0x2bbe6bf833515de))) (q (q (w 0x360448883cf16f5 0x24441e78923150a 0xfbc36887369b07 0x2ee437e84430892) (w 0x2a4c4c88d690916 0x188c5b9884b109e 0x12c439d87390cd2 0x361456f893c9b0b)) (q (w 0x227406e8a0f126e 0x29c04d8a870012 0xb4416a828300ee 0x19343888d7f06ce) (w 0x24441e78923150a 0x24fc12f82590412 0xe8a6c2c939070a 0x36146c1832d15de)))) (q (q (q (w 0x24441e7892315de 0x2d060508b409b07 0x35d26c2c2a5157d 0x234c49b83b30b36) (w 0x24d40f381ef1aeb 0x2bdc49186ed038a 0x35fc09b8aef06ce 0x361e6c18381127e)) (q (w 0x79c0f78d751245 0x1bb449a81c50746 0x2d040e54d75826e 0x166c25885dc9b13) (w 0x7bc469889d126e 0x7140e681e703da 0x218450a81cb1506 0x1ce436385f70d7e))) (q (q (w 0xe0449f81370e76 0x361c6ba82ff1afe 0xd9c6c18381127e 0x218657789391afe) (w 0x35fc5428b2b0479 0x1bfa6bac86104a6 0x4dc0e549999332 0x361e2a389349b07)) (q (w 0x3dc1d984f5197e 0x5c449188d3126e 0x22741cf81e703de 0xb345a0809b14ee) (w 0xd4c6c180270476 0x1ce43638d75026e 0x94c5778d7f0e76 0x36046bb4cbf90c2)))))))) (q (q (q (q (q (q (q (w 0x8f41e780051246 0xe041c18a851222 0x21841298cbf127e 0x12c45d4486195de) (w 0x26c469889d03be 0xe945af83bf00ee 0x83c1e789231b02 0xe041c18a851222)) (q (w 0x94c6bf873b0e72 0xcb419a87a495df 0x24441c383cf0f4b 0xe9c15083a29753) (w 0x83c47f83d11246 0x2ea41bd83530466 0x8d453a435384a6 0x3d42c74cbf950a))) (q (q (w 0x122422083a71aeb 0x12c42ee88111526 0x1dc54382cd1682 0x227449b81cb0b36) (w 0x7bc0b7892311a6 0xf3c0e681e703da 0x1ce45428911197e 0x32fe6bf88610e76)) (q (w 0x218465f838106a5 0x32fe3758a8686a7 0xc26c1c9db1245 0x32fc0e54d8b881e) (w 0x363648388fe997f 0xe9c1d1827b15d9 0x13da576cb4101ea 0x141c576888b0dd2)))) (q (q (q (w 0x2bb66bf858f0b1a 0xf3c6c7c6eb1221 0x364457689229b23 0x72c03b84890882) (w 0x12c42ee88111526 0x227449b859b197e 0x7b40f7816f11a6 0x1cec39c81cd03ce)) (q (w 0x218432687111afe 0x2bb66bf81c510c3 0x4bc65fcb411509 0x2bb66bf8aed026e) (w 0xb5c1e782831245 0x4bc54289110012 0x2bb40e48137026a 0xd4e6bf835310c2))) (q (q (w 0xd5432f82ad0741 0x248c1078281168a 0x2a141e8837b06fe 0x21861a9893b11fe) (w 0x166c576ca0f126d 0x24e41f889349b27 0x199c54489229b2b 0x1b1c57c871b0766)) (q (w 0x2a4c53084890882 0x12c42ee88111026 0x7bc46989371b26 0x1ce40e281cd03ce) (w 0x1dc1a9893b0e76 0x227405689331682 0x2a264308d7f0136 0xb442208d9315dd))))) (q (q (q (q (w 0xefc1538ac911a6 0x248c50783a5126e 0x244410783cf04fa 0x24fc1c08383070a) (w 0x2b45a089331512 0xd4c49d88611afe 0x9f45af8b7a90c3 0xe14488820f079e)) (q (w 0x72a544c3810706 0x2442430cd7f10c2 0x248c10783cf06f6 0xa1413e825915df) (w 0x2bba6c9c2d705aa 0x2ea2577c28504fa 0x2d046c982531512 0x218409b812f150a))) (q (q (w 0xd4e6bf83531276 0x197a430c3350741 0x2bbc3438a89968a 0x25041bd837f041e) (w 0x94c1684aef86a6 0xf041078ba984b2 0x248c14283a5066a 0x25045778911079e)) (q (w 0x35ec6224aef86a6 0x248c10783c10d0e 0xf441bd838106fe 0x250457788ff150a) (w 0x7b45e84aef86a6 0xf041c08d7c9af7 0xdfc10783531282 0xa941d24d9386f6)))) (q (q (q (w 0xd4c4a083c11b26 0x364e1bd837f041e 0x24dc2588547152d 0xfc453b81cd03de) (w 0x1bb437589351272 0x2b404d8933113a 0x3624003890700ee 0x4dc577873b0e72)) (q (w 0x23fc1c0893f1afe 0xd646c9892307a2 0xb5412c8d808703 0xf041d24d8985ae) (w 0x94c1078d811b27 0x187c49c4d979b12 0x2a4c24583eb07e2 0x24d42a385df1022))) (q (q (w 0xe7407b84b109ea 0x24fc0e68171126e 0x4bc507889d05a2 0xe1412f825314ea) (w 0x2d0404d8a8704b2 0x365c1078077014e 0x1cec39c83350782 0x35fc54283531282)) (q (w 0xe0448883cf1246 0x365a0b8caef0bfa 0xcb418e80f515e6 0x5c41d283a30506) (w 0x2a1448883cf1246 0xd4c4a08d7f0702 0x239436f417195de 0xe0609a800886a7)))))) (q (q (q (q (q (w 0x241a472ccd90396 0x122a53ac2d704fa 0x1a2c6884aef979a 0x9f4343865e979b) (w 0x365e05381ca9aff 0x366613d8b5f0749 0x1b72430c32d10c1 0x12ec4a5435386a6)) (q (w 0x7bc0e446dd8962 0x22046ad85de9b37 0x1ac26adc73b0e72 0x12c454b4d9d8f46) (w 0x266a54bc73b0e72 0x24426cfc1e10976 0x368e4918da1879e 0x28426d2c67f0d59))) (q (q (w 0x316432b4da7866a 0x36a607a8af098b3 0x34626cbc1491b2d 0x2427a8dab95e6) (w 0x365e14282831b2e 0x22b26d6c0b30395 0x1741d24daf8d8e 0xc741d34db1838e)) (q (w 0x71c60b83a29b67 0x36d61f88912982f 0x36de1cf80f11aed 0xd026dcc5f71231) (w 0x2e826ddc3710a9a 0x305a6dec73b0e72 0x1fc44c4c179b62 0x36fe23d86909b63)))) (q (q (q (w 0xe7a6e0c3bd0741 0x3cc5784dc3862e 0xa146e3c1c51b8b 0x94c16a4dc9874e) (w 0x37365a081c69b97 0xa143324dcf950a 0x374e2fe861e9ba3 0x2b46e780071b91)) (q (w 0x371a6e4ca85038e 0x3c40e24dc7800e 0x1cba6e4cdcf1b92 0x2b7a6dfc72d1b7e) (w 0x333a6e7c2d1050a 0x37244ef4dd5844e 0x89c04b82ce9b93 0x135c1f44dd785d6))) (q (q (w 0xac16a44d189a2 0xba41074dd9804a 0x1cc26eec2ed1bb7 0x9f46b34ddf94b2) (w 0x10a400680329bc3 0xce1f384de801b 0xa426f1c4af0bb9 0x2ea46f2c2d500ba)) (q (w 0x379e12c82530412 0x5d26f4c6230d39 0xf0c1d24deb807a 0xf943d18c309bdb) (w 0x19fc5f38b2e9bdf 0x37c631b86ac97cf 0x37ce36c83bd0e59 0x1cb26fac7a30bd1))))) (q (q (q (q (w 0x1a8c3954df78cfe 0x37ee36c872a9bf3 0x181a6fec4d907d1 0x34343034dff9052) (w 0x1d043348bda9a1b 0x3806137865297b7 0x1cc2701c7ab0585 0x115c24d4e058b22)) (q (w 0x132c04f849a9c0f 0x382e02c80729c13 0x2a8c4b2874712f1 0x217642e89369547) (w 0x26d62fb89b50e79 0x24d2706c17102ed 0x38464888e0f8dda 0xf3c708854d127d))) (q (q (w 0x1b9c4884e119172 0x192a708c3cf1c22 0x153445f4e13886a 0x15244b14e158a8e) (w 0x22f270ace15118e 0x1b0a70bc9510ab2 0x1f223d3c6070f4e 0xf9c2704e198c7e)) (q (w 0x8fc4994e1b87ca 0x385470b89589c3b 0x22ec2a4894292b3 0x169422985889287) (w 0x2eee5dd86089c2f 0x230e4af85491185 0x24fa70fc05d05a1 0x361e37386ed1b0e)))) (q (q (q (w 0x38861c58da3126e 0x368c711c1370389 0x38441c58e2103de 0xa1c4f94e11949e) (w 0x387e70f82d493e7 0x38861f18b1d142d 0x389626484db1aad 0x95e12e825705a9)) (q (w 0x2b7a4f5c3e313d5 0xb341d34e278c82 0x38a60a083190396 0x347a715c3f1161d) (w 0x38b61d183a50506 0x18ca717c5910b15 0x16a44fe463387da 0x38ce57585f09c63))) (q (q (w 0xfa271ac08d1225 0x28c0e34e378db6 0x1d8e15487629c73 0x11ca19ec5130679) (w 0x2a1c4ef447380b6 0x33be0178cee950f 0x2d3a006c2450019 0x13146a942458e82)) (q (w 0x2be639f8af8969f 0x35823f3c7410fcd 0x4d46bd4d618b9a 0x2ec62e78bb09af7) (w 0x30ea61fc5c5187d 0x17346424c3b8b9a 0x32462e38c90990b 0x31226f1c7491bc5))))))) (q (q (q (q (q (q (w 0x8247134c498a92 0x18ce1f886329c4f 0x28ea4dbc745136d 0xf8c4c14a3b8e7e) (w 0x220e3a488829307 0x31da5f8c74517e1 0x1d246b64c778e92 0x29262e68a489adb)) (q (w 0x21925d2c7471749 0x173c6044865954a 0x5440028154954b 0x55665f89de82a3) (w 0x2f12604c743187d 0xf5c6424bc58b8a 0x32162e38d68987f 0x2fca65fc5c71bc5))) (q (q (w 0x1c6934bf38e8a 0x220e2e388829a4f 0x272a15ec5cb0579 0xa9434849cb8e8a) (w 0x378e1778d9c9ad3 0x122a71dc4571c11 0x1e639d807907e6 0x2a5c58780770ec1)) (q (w 0x17dc30447618e72 0x38fe22b8d209c7b 0xbe017861719e5 0x185e4a784b11159) (w 0x390644984b111a9 0x184721c2a50521 0x2b45c382d30cb2 0xb4470f8e429c8b)))) (q (q (q (w 0x391e4fc858c9c87 0x39262e8871108be 0x284725c3630395 0xe2c6c18da1149e) (w 0x293c72286891c92 0x360c25086af1c86 0x7b44f74e498716 0x35406b843d13df)) (q (w 0x26c169829100b2 0x392449b84b1113a 0x3914721868b1266 0x293c25086af0d62) (w 0x27ba724c38b1b06 0x1a4c06a80d707c6 0xb4c152829100b2 0x192202cce430136))) (q (q (w 0x360c11282330dce 0x2be24f7cda10716 0x234c1d985f71776 0x37d449f81eb0b22) (w 0xf9421c863f0be2 0x2274258893713de 0x844119893900b2 0x18847228e431266)) (q (w 0x12846d086b10d5e 0x24ec1c58d83149e 0x227202cce491282 0x382a4f7c9330962) (w 0x3541f182a303d2 0xb4c324843d01b2 0x24cc258889d0136 0x8cc11287cf19ce))))) (q (q (q (q (w 0x26c4f742a38942 0xa8e15182d5015a 0x1c6c27383b30b3d 0x200453085250e3a) (w 0xfc437d886b10da 0x12b449c89350d8e 0x227437586ed094e 0x1cec39c82d50136)) (q (w 0x24cc3338da11c22 0x19fc4a08a4f1c8a 0xe2c6c184a10d5e 0xfc430544a780b2) (w 0x21e449a8985095b 0x234c1d987210dda 0x17c46fa81eb0b22 0x24e432483e5158a))) (q (q (w 0x129c1088233044a 0x391433f89331282 0xa8c49b86af0cce 0x293c2508da10e72) (w 0x188402c838b1b06 0x368462986e7127e 0x1dc10882d480b3 0x2614245860b0547)) (q (w 0x1b1c37d886b1526 0x1bb449c893507e2 0x2504373893f0dd6 0x1884722867f1266) (w 0x1cec39c86b10d5e 0x293c02c8da11c22 0x3da253c38b1b06 0x367410141038206)))) (q (q (q (w 0x2a3c07f81050136 0x50408180f70396 0xd7c55f820f0d46 0x1bac2538a4f044a) (w 0xe2c6c18b451bc2 0x186207fcda10dce 0x2a3c2c586590bce 0x2b404d8c070b1e)) (q (w 0x293c07f82d505a2 0x2d14253838b1b06 0xfc457740ff9b42 0x72c03b80ad1266) (w 0x24d407f810389ca 0x1cec37586ed1272 0xe2c6c180591c22 0x3fe6d08a4f0282))) (q (q (w 0x360c708873b0205 0x24e452781410716 0x368437689350dd6 0x129e57981ca8207) (w 0xe2c6c180590206 0x36845278141000e 0x72c527405981fe 0x2e1c6a4823e81ff)) (q (w 0xb541b180fe8207 0x293c6c180591682 0x8ea02ccda10716 0x32f2324c20b0dd6) (w 0x22723e7c73b0e72 0x1b9c6d049ef952e 0x2bbe0e681c6957f 0x384439c8111161e)))))) (q (q (q (q (w 0x1d32579c935149e 0x11046a14c5380c2 0x35260ee88d2997b 0x3872554c73b1551) (w 0x188c55483eb07e2 0x84411980611272 0x2d0400482d505a6 0x51c0a58141126a)) (q (w 0x293c6d08e110222 0x24f449f838b1b06 0x72c705cabf00b2 0x19405e4e1d949e) (w 0xed408d832902ba 0x234c45c86fb0e02 0x7ac0f787711322 0x295c49b87f70fe2))) (q (q (w 0x24d41f887610916 0x1ce449c86ed0c46 0x12cc6d08e110e76 0xe2c6c18a631266) (w 0x364452781c5039a 0x2d0404d80dd113a 0x24fc7058e1d00ee 0xe2c527893d1b06)) (q (w 0x163a02ccabf00b2 0x33a429440658882 0x1cec39c83f10c46 0x46e39c8e2a817b) (w 0x1f041bb415d895e 0x188c4bc43b58f1a 0x111433d476192da 0x141c27085e8888b)))) (q (q (q (w 0xa2a270c3e507ce 0xa2e32f865d00c2 0x19ee3aa87d117e9 0xd923e8c0a90655) (w 0x298c4ed4abf862a 0x293c6d087e3149e 0x1845348a6297eb 0x24cc04d8b8717ea)) (q (w 0x276c6d08a4f113a 0x2fd625084bb095e 0x188c674c6e7127d 0x24d449c82111552) (w 0x27a455782d70222 0x2e1c1f5806114c6 0x2274259893319ce 0x384449b8a7103e2))) (w 0x2845fa84a11b42 0x12cc4a24aa993b6 0xaaf9146 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1188999232510689289),(7,95),(13,59485062437019035034756677438475403335),(23,128106460790951),(25,8265100726655300206736),(31,954875282531164297),(35,515043509127709532471063355532),(44,11811676219),(50,1720395),(51,1666395640982986802),(60,100948516031621766676881415),(94,2454451367623817491130021256298518),(117,534854176828936409132123234440),(125,3416427),(127,82472902058043),(128,7859258829188820549779),(129,596756620066319953411897024646),(135,123709286916303),(141,2089328376143321542761969745133590),(150,1612416766616289350),(168,963870386419859607),(170,100065357193279),(174,2292167330180429690711001501270038),(175,3189376806225323373304488776745499767196491790),(180,2974007),(181,16912425077),(184,12416393279),(206,8053899350),(209,121508719665298),(220,38689094494794762149904406),(258,118211057279118),(259,222104838832168),(266,31131758528153741401669642),(284,100067437764751),(287,932356186829086879),(290,13577366650333239574576),(295,134704537428114),(299,128104850071694),(315,32038452888361113923944458),(325,8707921672960638042284),(337,96768767614991),(350,1022577161913338461127598268463),(380,131953275027600),(381,15704318051),(392,874023451131962454419536601117),(405,1085481323139809415),(414,16443482301),(416,37783396389402547879116856),(425,1117027413601517748),(448,716156463526068362),(461,38689094494809606832078874),(474,2103172047373022330904),(475,103366643802251),(476,1892472),(489,86441664356061815668711446),(496,220457719136328),(509,6937391252185562137352696987500616),(523,1035947225669755014),(536,569517102945257209550647640198),(546,901257829322032526695904673803),(547,15705358435),(569,111611974123661),(579,13652221056713162055778),(595,8634022078635756929162),(598,13208337187767973437478),(616,123709286916241),(624,72543851184605551442641040),(639,1135043456143368222),(647,1139543212648243404),(653,1058442130840871051),(656,3416435),(662,1080963428250878096),(665,1085491219147604166),(669,9335151511563212128460),(687,136903762043084),(697,136903761952921),(702,9150634522432981614804),(703,1117015867454570648),(705,1085486820698218641),(719,3542193743102168596508),(735,139103053611165),(736,200664362090536),(740,2596428235151315378489095767769102),(752,132505379938511),(779,9298086833846011830353),(780,72846488503903778604712080),(790,37783396483989687744757812),(791,129205167079563),(793,297137346941367964621597106216),(804,824258249289425030),(816,1062978720112394410),(828,33853944816845430664527933),(829,916110691831119367050493263912),(834,9335169523212338495688),(878,1080977166776803345),(915,9298240006267967332522),(921,76473708738656327737770163),(923,3099395317538511470598),(926,233105055793214),(933,213856219643910),(934,8486466158039661658246),(935,216055242899462),(936,1053960524130312330),(937,218254266155014),(938,213308745809960),(939,1761334),(940,222652312666118),(941,224851335921670),(942,224853617901608),(943,129206576603334),(944,9298276032309361516649),(945,130307833077937),(946,3514655),(947,3547451),(948,17833685210871661313736710),(950,3350797),(951,3514641),(952,3547409),(953,1116994424494465176),(954,716156463526002822),(955,3547417),(956,3186971),(958,3383583),(962,1396148323769171990),(963,38689094494794762149871630),(965,3318049),(966,216057524879400),(967,218256548134952),(968,220455571390504),(969,216059672625224),(970,237503102304318),(971,229255959691314),(973,162179173138438),(974,38689205319407381120532512),(976,3350827),(977,132506252378321),(978,12416622650),(979,3837386691974779158578),(980,166584602312766),(981,2744623),(982,87971601719435),(984,1630397080600928354),(985,14757656497436332810258),(986,2039894),(988,977373487780929670),(991,3547447),(995,11946770490),(996,15101305032),(997,129758144544970),(998,3099395317540793450536),(999,309520072249178594676352221213),(1000,1085481323139948679),(1001,117661972906130),(1002,3219829),(1003,218258695880776),(1004,3318099),(1005,222656742391880),(1006,224306009833544),(1007,6774587279320842596496235353931846),(1008,13208413748962376736809),(1009,100615985488010),(1011,14020088508102268911676),(1014,123709823721632),(1017,3481935),(1018,3514703),(1020,119311374639250),(1022,3318109),(1024,3383639),(1026,3449175),(1028,3514711),(1029,4575211411229903487004),(1030,136355885244595),(1031,10551929453568162258970),(1036,2596428235151942711924780267995153),(1037,4722762847470307696671),(1039,34155733486843123370377230),(1042,123705729622155),(1043,2974055),(1044,2941263),(1045,87421443301514),(1050,1103503417425625244),(1051,113643749955257344492765209),(1053,3481963),(1060,111227595520068409375907920),(1062,963884130382315659),(1064,3481969),(1065,139104060407989),(1068,113643749973274491781316633),(1069,3039535),(1070,16913268865),(1072,102816753819818),(1074,5030631860632213190267166687445024),(1076,623996742093032377856596467912),(1079,4280131072690821414986),(1080,3449191),(1082,1085489020191482032),(1083,36573880323514957748928556),(1085,209465555796030),(1086,38690238436163497690366014),(1087,37783396502006285545832488),(1088,106389641527148872540094481),(1089,4169401060405654708286),(1090,3383667),(1091,15200693646216236204092),(1092,230906032537662),(1093,1053958323832209555),(1094,38689094494810157191938074),(1095,316950433158366405036788400176),(1104,936862532081139847),(1113,120956950569102),(1121,8634085116382599127127),(1138,87421443227786),(1150,65591900464948588764602508),(1152,38689094494810157191938090),(1153,1666400589724663858),(1154,1630361895893024810),(1155,8633913992245169733770),(1157,2973999),(1185,7896134288640320413774),(1196,1117015867252736089),(1213,95667176218673),(1214,12322934001327489499206),(1215,14832836817),(1216,113813011112078),(1217,1035945575999725773),(1218,3383655),(1219,2548015),(1220,596758434119240261596547211430),(1221,9150621011629736509529),(1222,9150666047626010296409),(1223,1058459725644046478),(1224,3449209),(1225,316949224343254281395974570032),(1226,119311441690777),(1227,716156463458951307),(1228,2596448045819348736855267885908000),(1229,2454451367624149564049094705676313),(1230,2596448045819348736853068325781536),(1231,13872496542763753201752),(1232,86745150360733359738060832),(1233,227057741840446),(1234,3088695),(1235,38689094494807957900247062),(1236,38690090862203211029659704),(1237,1139544862318362829),(1238,38689205319405182097276960),(1239,36574286196931022469922886),(1240,8855148803293056737310),(1241,3481959),(1242,38689574294822350798438438),(1243,36574286196931022201487422),(1244,134705946730703),(1245,15772385485),(1246,119311240405195),(1247,977397681265098894),(1248,3023183),(1249,202868486029374),(1250,38689795660254835611516976),(1251,116562259992721),(1252,3547423),(1253,61147003124512628533347499552801423432),(1254,3023121),(1255,1058448728514674830),(1256,91277699689437103546294314),(1257,16980467917),(1258,235304079048766),(1259,232747236229651964539936358414),(1260,114363101986887),(1261,11677458491),(1262,10603716663),(1263,12215107647),(1264,91277847263391892245962766),(1265,76473708761179823231574216),(1266,1013423728900579470),(1267,1013397337400287374),(1268,118209782210702),(1269,9298244509316563935374),(1270,14020088512500382261301),(1271,356556051012297953759012847630),(1272,93469629595694),(1273,1062978716488294539),(1274,91579599102934788543299598),(1275,88521223381088),(1276,14832074848),(1277,1139543212648366288),(1278,15101296800),(1279,1139543212648317130),(1280,1013424278857842841),(1281,103914385932346),(1282,2596457949339663019897467078934560),(1283,1085491219751624864),(1284,139100771729565),(1285,118208238706841),(1286,113811198836895),(1287,123705729687699),(1288,139104597319868),(1289,55314591967526261657600136),(1290,3514721),(1291,1085491219751575712),(1292,3449143),(1293,3416379),(1294,8264992611671437213754),(1295,1720525),(1296,123709890896079),(1297,1139534415280070816),(1298,118211661086854),(1299,1139534414675706009),(1300,139103322218696),(1301,13624238158),(1302,14765646029),(1303,16980238541),(1304,3481903),(1305,127557308907632),(1306,9150670557827942711496),(1307,9298167940976341516444),(1308,129758144512207),(1309,4612231005665252327480),(1310,38689205319407381657403424),(1311,123709286916174),(1312,1859799),(1313,3383607),(1314,11437260581316170539030),(1315,2810143),(1316,217903743633626957657296543758),(1317,10588710352276196573206),(1318,1139544860908822701),(1319,10603716667),(1320,38689094494803559316766734),(1321,3547439),(1322,2810191),(1323,64685131804301781553561614),(1324,16980353224),(1325,172077059768360),(1326,9150593984536427307062),(1327,2892119),(1328,3416445),(1329,113811198828694),(1330,232759023588511171590498803726),(1331,213310893555784),(1332,824254950485975182),(1333,188574029463602),(1334,14765645963),(1335,102261762416683),(1336,96218006151307),(1337,87971601670190),(1338,6862977020473640075402),(1339,87971601784979),(1340,129207784038539),(1341,26297235985448724523532298),(1342,8855450584058294812829),(1343,1058448728581857446),(1344,96217938968715),(1345,87420973473870),(1346,12215238719),(1347,100065155334207),(1348,129758144159914),(1349,113813077770374),(1350,3121487),(1351,100616052662419),(1352,16980386002),(1353,3383631),(1354,2892111),(1355,240186966904296145429062623246),(1356,16644055165),(1357,968388282987126926),(1358,16644055153),(1359,8301989706252201984112),(1360,2744607),(1361,138555109933185),(1362,6937411060435448559937603200712735),(1363,16644833409),(1364,5866690677915685216315),(1365,1135037413930541228),(1366,123709354016928),(1367,8265069165717538734161),(1368,11678236735),(1369,13208413754460270542886),(1370,13208332681418425950255),(1371,1053929181136314398),(1372,1053965465020031072),(1373,1139543212648317098),(1374,923325895078477964),(1375,6789226077373867409555),(1376,134702658117778),(1377,8486340030308973068315),(1378,132505715417264),(1379,916185040805901156987932467227),(1380,129206173802669),(1381,3383659),(1382,37783396483988588098945098),(1383,1040445877024571527),(1384,972895727079022663),(1385,1085497268072218825),(1386,3449203),(1387,1044962122311188519),(1388,6494024117452704669832),(1389,21270102383927487263223519972598087722),(1390,132506721845357),(1391,9298244509318241452204),(1392,76171219020309195453202601),(1393,66498742218955219549749388),(1394,623996742093032377854448730280),(1395,87421711753366),(1396,118208171581593),(1397,123709622509772),(1398,87421443268704),(1399,10671472673),(1400,128656954998922),(1401,529883979003145419990701170747),(1402,13873055053439984148568),(1403,103366643867795),(1404,1711436585998450748),(1405,2596457950850820294415753547317280),(1406,833263249520951440),(1407,932332543839166602),(1408,1013430876397346961),(1409,1013429227600077003),(1410,1630433364417462346),(1411,1135020363916157006),(1412,13356005721448725102666),(1413,93695551328666912121282582),(1414,1013430876397363357),(1415,316941969755201819257287737366),(1416,118211661627592),(1417,113813212414094),(1418,15772246094),(1419,111225898279992692725645329),(1420,65289669010057027776749704),(1421,15200693644016407478328),(1422,123709622419609),(1423,118208171532426),(1424,968387732962533527),(1425,113810124980367),(1426,113808983597127),(1427,963886882651103374),(1428,12550873269),(1429,96217938993287),(1430,132502963167313),(1431,1139544862318485724),(1432,9335110971469111836861),(1433,136904298930380),(1434,1053945129088696458),(1435,9298244509318241820880),(1436,96218677321870),(1437,1918659564040838266886),(1438,32340684347767820887670790),(1439,13872528070708245995576),(1440,96217938935951),(1441,2040035),(1442,1859767),(1443,136343267500057),(1444,139102315430088),(1445,139103993348301),(1446,14430060691),(1447,1121528814205788361),(1448,16980263069),(1449,8633918499693624705162),(1450,1139514622124392616),(1451,139100906021032),(1452,14094557323),(1453,1139528917117911182),(1454,1139531663749259406),(1455,103915594293390),(1456,1139539913509298381),(1457,716156463458951310),(1458,8486322025257252348046),(1459,123708816728209),(1460,1139547061006074068),(1461,132505110683753),(1462,1085491220020134095),(1463,1139543211977146575),(1464,15772303567),(1465,13577312604388730871887),(1466,113810124955694),(1467,7453250304036706566283),(1468,1135011022027169948),(1469,12617859130),(1470,123709890961608),(1471,871548476862227118711013711904),(1472,871548477747684348347361263641),(1473,85770296074299),(1474,121510599164104),(1475,936862535503962271),(1476,968388282987135177),(1477,1035925232752582790),(1478,228707009282110),(1479,316949223531480426020239458329),(1480,113813011087441),(1481,114363102478471),(1482,1085491219147604103),(1483,123709823778849),(1484,15975159621249294188566),(1485,8486466158589753508040),(1486,1053937981860438159),(1487,13208413754460270772294),(1488,2596388618048186536256528225402902),(1489,129207784259659),(1490,299616552193190518950048956448),(1491,891425031574052344718489616454),(1492,101716571013289),(1493,93694961032856553415655455),(1494,100949475365906288218857546),(1495,1121528814205984976),(1496,86441110967250403264249873),(1497,87971601694743),(1498,1802323),(1499,3039567),(1500,100949106390483070995275783),(1501,1715928639545819174),(1502,69521130771167260804972683),(1503,16980287676),(1504,9298240006267967611082),(1505,9298240006267967496396),(1506,12618009843415447429145),(1507,198467486580808),(1508,198463056855046),(1509,188574029594706),(1510,9335169526511208620205),(1511,200666509836360),(1512,720663361621205127),(1513,846813858651195502013163159567),(1514,129206509420686),(1515,4381495706021261461097490666356870),(1516,37783101318056363772248104),(1517,37783101309060161110409278),(1518,103916265373864),(1519,76473745650166570851860680),(1520,1802315),(1521,1139547610761756872),(1522,14764630091),(1523,1139543212648267957),(1524,7627077366491404415415201427030088),(1525,1630362445917511754),(1526,179771359182854),(1527,1139547061006074073),(1528,113652604392412726822567977),(1529,14020088512500718198876),(1530,508960089643147323),(1531,132506990485703),(1532,132506990485680),(1533,12322848430735546228806),(1534,1012735900909727103666564030482),(1535,1067481768373346442),(1536,1139547061006074067),(1537,116008611299462),(1538,1139514621117661341),(1539,132506923581645),(1540,12987070831177098764368),(1541,1630361895557636173),(1542,198465338834984),(1543,13651135599033750855730),(1544,15772385419),(1545,1139547061006073941),(1546,70124486732194071539032209),(1547,846779545021571223),(1548,9335106446426121814154),(1549,103916064104594),(1550,842273197890289810),(1551,102816552403090),(1552,1117015867454570701),(1553,129205234262155),(1554,15772426445),(1555,1085491220020101280),(1556,1085481871217631337),(1557,8634040113378721489070),(1558,111225898334040836526440525),(1559,1085491220020125856),(1560,9298244509318174605513),(1561,1053963272909848714),(1562,8634067136076064604364),(1563,14832697501),(1564,14765604947),(1565,1540278906014392339),(1566,1121528814004502732),(1567,10551929453568162258958),(1568,9187564045425740357849),(1569,101716906614956),(1570,1139539913106481325),(1571,1139547609687875765),(1572,38689205287875585987829785),(1573,4722888954308798857278),(1574,1612416766616059942),(1575,65288783422205408773849233),(1576,797232803033186448),(1577,69521130766643865874161798),(1578,8892393620597372199057),(1579,15906521293),(1580,1589829498911146026),(1581,14027407560),(1582,1139544862318100653),(1583,113810125070481),(1584,1135039063265132746),(1585,113810192195729),(1586,8486466160788843913416),(1587,8486479672687237652682),(1588,129207180632271),(1589,8670987639222433071242),(1590,932325396946477190),(1591,871548477452536443168008413201),(1592,1135039063265132751),(1593,1121523865061097589),(1594,569517707961641409315949715604),(1595,279807093454717274161278091281),(1596,13557629085),(1597,1666400588180938805),(1598,936862535503929483),(1599,1040445877025063113),(1600,15772385487),(1601,93696067932079866765565974),(1602,12322934001327489499150),(1603,114363101986891),(1604,121510599155912),(1605,9298244509318241714379),(1606,76171514199766512648708300),(1607,8671005660219488985293),(1608,34156139369260888915304480),(1609,871548477747684348347026112544),(1610,7261726632733512488302100442046562),(1611,14765695123),(1612,13355924648406880313355),(1613,203426093482034),(1614,1139547061341618381),(1615,130306356682952),(1616,1080994218402029740),(1617,111225898316026437949849648),(1618,15101190349),(1619,136904298930378),(1620,139103321948277),(1621,9335174021313870815392),(1622,1139547610761887961),(1623,2974031),(1624,15975159623998677270554),(1625,14765727957),(1626,120960843350216),(1627,117661972979891),(1628,1121520016837714127),(1629,76473745654662473696542925),(1630,14362493003),(1631,12987016787981905813536),(1632,129205167079599),(1633,1116992771535577142),(1634,1842004685268148230),(1635,123709890822301),(1636,13429788193594314203180),(1637,12550840490),(1638,1049465718582927530),(1639,792729752825897095),(1640,1085463728873414798),(1641,129205234262191),(1642,8892380109248801398926),(1643,1085463729074946190),(1644,87421443268750),(1645,932356186829086859),(1646,8486322025257252274310),(1647,1139544860908757171),(1648,1085463728604979342),(1649,123705729720462),(1650,1777877),(1651,936862535235526815),(1652,1499256),(1653,1013430876330262673),(1654,932341891634348177),(1655,109413622153383),(1656,139102986313901),(1657,1049465169229701254),(1658,940873120095347690419899826265),(1659,1040428282691272873),(1660,1085497266528559277),(1661,66498447071048940081250442),(1662,1040448076048335047),(1663,1139537713546518727),(1664,136355885244596),(1665,96218677100583),(1666,5829873742162616893457),(1667,16980263112),(1668,1896072624640639014),(1669,1666395640378646583),(1670,4280113056093288677446),(1671,14564344008),(1672,9150670557827942441133),(1673,15975159617400802197518),(1674,896344759033901351275193958474),(1675,8265082710607321956496),(1676,118208171499662),(1677,1135011021960085660),(1678,1135011021960126620),(1679,98416425255046),(1680,13893189774),(1681,114852675792886373519163437),(1682,118208238706835),(1683,102816552444043),(1684,11437260581316170539046),(1685,1135039063399309484),(1686,1364650067902414890),(1687,1914088672081821738),(1688,129207784562858),(1689,15975159617400802197542),(1690,32342566145363964701524006),(1691,65288783458239153595138196),(1692,13872528072909483999288),(1693,116009148244110),(1694,16980197533),(1695,121510397894802),(1696,117661905797266),(1697,14362951826),(1698,117661636903051),(1699,963870386017198219),(1700,85768416796697),(1701,11585118260682304167978),(1702,1040445877024710791),(1703,13355929156956256165935),(1704,1049465171377447046),(1705,1121528814205796553),(1706,129207784546474),(1707,927828394320977935),(1708,100949106390486919353589774),(1709,871572052649789120249944596512),(1710,111225898279992691517685777),(1711,316941062728683106823458512918),(1712,12617969311018801094687),(1713,123155906691105),(1714,871548477895258300936769241117),(1715,1085496717980573866),(1716,1080994218401956011),(1717,113257281757265),(1718,13577731441903123890273),(1719,113260301246479),(1720,788217906391597191),(1721,788217906391621767),(1722,13557457043),(1723,6936818044912748806290),(1724,842269349062525062),(1725,87421443252359),(1726,1139547061005811892),(1727,1139539913509036205),(1728,842272098110234792),(1729,12483674175),(1730,74962293182675219765354664),(1731,12281716825),(1732,6899915548466227757198),(1733,69823103782471361639809159),(1734,8633913987295756763182),(1735,1892406),(1736,15502663739),(1737,139100771688618),(1738,126458199138375),(1739,968376735967305887),(1740,102816082665614),(1741,1013397337601654926),(1742,1085495068646342832),(1743,299615645461932319828600889361),(1744,12214329403),(1745,12483739711),(1746,1139543212648366256),(1747,1139544861244334261),(1748,1053955574516048010),(1749,70730093493259641514254474),(1750,62266099893245867210129542),(1751,1134986279055695888),(1752,6715263404610951700495),(1753,842273197957398674),(1754,7600878270131204579382),(1755,6936818044912748806295),(1756,1035927977034801206),(1757,309521583221981168626097905689),(1758,240188176162233725026115518486),(1759,9335151511563211866284),(1760,1139513522210095274),(1761,846779546430947475),(1762,1053955572636999818),(1763,1053955573241077907),(1764,102816552321087),(1765,833262699832221838),(1766,96218006151314),(1767,623994626140594960057253593254),(1768,1058470170803527855),(1769,1053969871657287846),(1770,792729753027223687),(1771,788223404620783751),(1772,96768768532615),(1773,1085466478122492072),(1774,132503232192687),(1775,139104060244156),(1776,1085496717980590253),(1777,8892375602350840471697),(1778,70729023428980979902275750),(1779,1053944579802652841),(1780,111225898316026438285582384),(1781,65289410570967669760229521),(1782,139100771664029),(1783,9298244509318174744777),(1784,1121528814205984944),(1785,1139547610761617589),(1786,1085491220020134100),(1787,1139544862318485692),(1788,9335151512112900833489),(1789,1139547610761887925),(1790,1085484072456257681),(1791,1508763056686776390),(1792,13355929156955920621615),(1793,12359597778953730048014),(1794,139104060145757),(1795,129206576603278),(1796,1013423729169260689),(1798,7969714099905612644415),(1799,1499222),(1800,5973205051),(1801,1117024664621293736),(1802,1117015863091470423),(1803,123709152665739),(1804,1121528814004609245),(1805,1080981022584717456),(1807,96768768655499),(1808,1085491218744606873),(1809,100616052662425),(1810,8892344068353730928655),(1811,9298280541963685331113),(1812,6899906538517657018515),(1814,846779546028138630),(1815,1720413),(1816,15100805277),(1817,1013428127618662560),(1818,7600878243190485016591),(1819,1139545409590984885),(1820,113810192195723),(1821,1058469621383159953),(1822,1612347497450889254),(1823,15772278926),(1824,7600761199081552486428),(1827,13557006432),(1829,100616522424462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2517773,get4 s2517773 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2517773 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x964705c31f06c9 0x7240f882fd0416 0x24118814714ea 0x26c4f34e1d9682) (w 0x12cc531893293cf 0x38740a089e7113a 0x36841c58aa9126e 0x2fd434b89db00b2)) (q (w 0x2fd605588a09553 0x1a52554caa9149d 0x2d0270ec65f1aaa 0x177c49b4e2b9b8e) (w 0x28540e381cd03e2 0x188c04d86a110aa 0x83449c893f05fa 0x384439d87390416))) (q (q (w 0x1a5c4ed805905b2 0x1b9c3758a4f1552 0xf243974e439b42 0x25044fc8cf11c8b) (w 0x267c49b86c703d6 0x213c50a89910bbe 0x24fc31186a110aa 0xe2c39d87391272)) (q (w 0x2aa402c82d91c22 0x368437386eb149e 0x2d0242ace43039a 0x368442a81c7151e) (w 0x24fa42aca4f13b6 0x384439c89391326 0x1bac554805905b2 0x21543628da10dce)))) (q (q (q (w 0xc22d874c90ab 0x264e22c8d2088b7 0x46a554c1410395 0x7340f589370962) (w 0x19843408075038e 0xba46c889391c22 0x215449e82ef113a 0x27a449a805913b6)) (q (w 0x1f8c55f4cf19b42 0x2afe16382870012 0x4443f18cf100c5 0xba41078abf0396) (w 0x40c499805905da 0x24f44ed8da113d2 0x250255fcd9110aa 0x1e342f38671090e))) (q (q (w 0x8845798799126e 0x128403c80ff038e 0x99432986670d56 0x844123862105ae) (w 0x20ec290860d0c0e 0x201c40187f31366 0x38441e8873b0a52 0xc84177889d079e)) (q (w 0x24f417682e9041e 0xfc402c89db10aa 0x17dc6d089e9126a 0x3fa03ccd911272) (w 0x3fe49d80790222 0x276c0818933157e 0x27a46c88855127a 0x44403c42219b42))))) (q (q (q (q (w 0x40c07f893280f3 0x24f46d089e91b22 0x146a07fc9db10aa 0x3fc0e587e306ae) (w 0x3fe6d089db0442 0x36844ed83630a35 0x1e449d41038396 0x36840e587e30206)) (q (w 0x3fc0e587e31456 0x27e439740799b42 0x21ac37f86c71282 0x139454b85251002) (w 0x24fc54780f7039a 0xce419b837d07e2 0xd9449a8367066a 0x50418a86ed1266))) (q (q (w 0x1dc5a080ad0596 0x384439d873900f2 0x22746c889391b42 0xbb4174820f05de) (w 0x1644ed8855127a 0x1e62f4893680b3 0x3fe05381470395 0x293c4ed8da100b2)) (q (w 0x40e13e82d080b3 0x1cba110c46d10d1 0x11f403942cb94b2 0xd8e27280f686af) (w 0x1f321e7c83b17d5 0x1a2c39843d186ea 0x1a2c1a98c5c88fb 0x21562dd8aea86a7)))) (q (q (q (w 0x19a42fb8bbb0e39 0x273406049db8e72 0x293e189820e939b 0x2e7a55fc6c712ed) (w 0x188c37e4af38bee 0x2fae6ba83a29777 0x5fe0c0817f0eb5 0x60639d873918dd)) (q (w 0xe9c52783bf0749 0x31be04b82d698bb 0x2bc2678c3110bb5 0x1ce45c04d7589ca) (w 0x17942bf473b8e76 0x2e0625982448aff 0x36fc6be8ca10dbd 0x328611882d68dbf))) (q (q (w 0x276a6c8c319074d 0x197a4edc6c70c46 0x9126d0ce1d0552 0x139471749c19382) (w 0x1cfc43d8af89c23 0x390e1f888ec90f7 0x2f64316854b0df5 0x1794387454b8e7e)) (q (w 0xef41d1433d867a 0x2f662d28e328c5b 0xe92526ca4d0e5d 0x86c4894e4984f6) (w 0x34b44f04913928e 0x242c1614d2d84de 0x17dc1ea821b0ca2 0x34b2485c90f1256)))))) (q (q (q (q (q (w 0x242e4858d2d80b2 0x216e35f885b057d 0x393602c83d5121d 0x17b2727c4d307d1) (w 0x5a41a54e519452 0xf542fb821b1c02 0x13f45e341698616 0x1084125863508ca)) (q (w 0x183432b86c30d7e 0x9bc0b482bf0c12 0x20ec4d98a310bee 0xd2c3db85210f76) (w 0x5a61ea821b0616 0x1ede09481171179 0x26b245ec7470f39 0x1646944bc78e8e))) (q (q (w 0x9c14882d29a53 0x46448a4e538006 0x228a3dbc7b7116a 0x34a248ac1d503ae) (w 0x9bc10d82bf130e 0x245c494895f12ba 0x86c4eb49879c9a 0x24ac474811700f6)) (q (w 0x1222726c8b71136 0x1e5272ac2c10f56 0x13343584d339a66 0xfc4046848c9caf) (w 0x396e094834e9cb3 0xd42446c0591119 0xca41034e5d8612 0x1b645534e5f8486)))) (q (q (q (w 0x2344eb4e6190ba 0x398e1ec88ea93af 0x259a732c97b1279 0xb0c4f0891b0436) (w 0x34c12d82f69ccf 0x7bc5004e6981ae 0x1dce10687729403 0x39ae3a084b3111d)) (q (w 0x1f6a113c22705a9 0x1b1c38e4e6d8b26 0x39c636389b69cdf 0x30b260bcc170389) (w 0xab41d244b5896a 0x165c2c987dc985b 0x39d622e86649ce7 0x39b25bfc55516fd))) (q (q (w 0x19a47374e6d8b2e 0x39de18b83a29cdf 0x88a73cc2111a51 0x99c3ae4e7b802e) (w 0x33d667a85d89cfb 0x39fe1b7836b0eb9 0x1272740c06b034d 0x2645674e8380ee)) (q (w 0x321e03b8c869d0b 0x194a743c09b038d 0x33140dd4e899076 0x3a3622c849a9d17) (w 0x21865d488610711 0x2e52747c18b0e95 0x32c43ca4b9588ae 0x2b763108adc9963))))) (q (q (q (q (w 0x1342748c4cb0be1 0x3a4e2f885ed0b6e 0x1d2a74ac4bd1305 0x12f458e4e97824a) (w 0x3a6e31d8da49d33 0x3a7621e84370d61 0x296274fc0fd02ad 0x9c6794ea197f2)) (q (w 0x3a9602c89a29d47 0x1b52753c4771639 0x18fc6ce46d589fa 0x309c2b785ec9d53) (w 0x17bc2b884d09d57 0xc2c4464ead8bda 0x3ac61d787549d5f 0x17c25ddc7451775))) (q (q (w 0x108431a4eb383f2 0xfa275ac6090c1a 0x3ade3578ac508f6 0xd2a75cc5a30f45) (w 0xd4275dc36f0426 0x3a3a75ec2c5036e 0x84c747c7550312 0x352c75e83b10432)) (q (w 0x1efc529839b072a 0x3af602c87950ece 0x240274bc11f1d2d 0x2eca480c05904de) (w 0x2ccc50b4ebf80ee 0x3b0e59985f09d83 0x3b162db85bb021e 0x17bc2f885bb1665)))) (q (q (q (w 0x3b1e36b85e08b77 0x1b5635f86d50d85 0x81c2fc86cb0d7d 0xdac3aa48219042) (w 0x2043ac4ec99d2e 0x19fc3574ecb810e 0x3b3e26d8b009d9b 0x3ada477c7b711dd)) (q (w 0x3a9c5f74eb78a1a 0x3a9e2d385ef0bda 0x3482768c4c90d61 0xbbc3574ed394f2) (w 0xa7c15486629dab 0x1ac43468c3c9daf 0x134c6fe468d8d5e 0xe52346c68d187b))) (q (q (w 0x12a42424dfd84de 0x1fac3ee844b07de 0x1fae03680d687df 0x3b6619c83350e59) (w 0x122276dc5911479 0x13645694edd80fe 0x17062e0867c9dbf 0x3b8631c84d90d61)) (q (w 0x2712771c4d317c5 0x3ec32b49c58c46 0x3ad2772c5f7171a 0x16a45804ee79066) (w 0x3ba658e85e89603 0x1952775c64307d1 0x2ccc2f64c87990e 0x3ab60fc8eac9ddb))))))) (q (q (q (q (q (q (w 0xe92777c43702e9 0x1f461f4ef19a3a 0x3bd613d8ade9de7 0x17742a384b11299) (w 0x18ec72b4ef78bb6 0xe9c15083cc9df3 0x1dec0c74efb8746 0x2ac16a418f8ea6)) (q (w 0x3bf616a88fe8ef7 0x1dc1088eff856e 0x292c4074f0185b2 0x29459c4a4b8252) (w 0x3c161f88ab49e07 0x31ba783c03b02f1 0xa9c6f84c6f850a 0x35bc3c34df1855a))) (q (q (w 0xb5a784c8eb11fe 0x1ec4494f0b8156 0x176c2a388aa9e1b 0x39046494ef79dee) (w 0x185c6494f0f91c2 0x3bdc787859b12f2 0x3bde21e80449927 0x1b7444f84af1151)) (q (w 0x166c18881808dbb 0xc46076831c8303 0x1ac244fc5491171 0x3c3e266864105e6) (w 0x239a788c2e705a5 0x2d1c45c4e359c6a 0x1edc08e88b0968f 0x2340de4f138a32)))) (q (q (q (w 0x89416a4f158232 0x86c5284f1785d6 0x3c6625789ac94a3 0x2ffa78dc3c108f9) (w 0x22725ffc0610cb2 0x3a6a78ec93300fe 0x1d2c4204f1f85e6 0x16642ca87dc9e43)) (q (w 0x86c7018d588b2b 0x11f61e3847c8b33 0x1c6c38f84690cf1 0x1c6e17887ea8cf3) (w 0x4ec04c82371b15 0x1b40d64237806a 0x83c527862c8fd7 0x1fae1e387ea9b17))) (q (q (w 0x16b4701c1090351 0x3c9608381729e47 0xb12627c37f189d 0xbcc77c47a98f52) (w 0xbcc3218e569df3 0xa0434182b09e4f 0x86c25642b180da 0xefc1dd820e895b)) (q (w 0x2524334894a9e53 0x3cb64bf81a89e57 0x2b7a0c6c0e70319 0x6a2797c6ad055a) (w 0x312a155c3cb0556 0x296c1bc4f318d8e 0x3cce273873694b7 0x234a79ac5fb14f1))))) (q (q (q (q (w 0xa7c1074f3783a6 0x3cee10d8e3c9e73 0x224e0e981d91125 0x224e4498d051129) (w 0x344236803d09b9 0x74446c4d0581ae 0x3cf60eb88b891b3 0x268678a84af1341)) (q (w 0x268452483f112d1 0x15644a649a1811a 0x15644484f159176 0x177478a84b11156) (w 0x1dc40af4f158bb6 0x1ec44d415f9392 0x23242ac89789e7f 0x23542cd894e9e83))) (q (q (w 0x25dc2cd88de91ab 0x23242a4895a91bf 0x7640f088b09193 0x22540eb889083b3) (w 0x152446041d983b2 0x22c6795894e912b 0x2f4a795c9d90a51 0x2f4e4448787100a)) (q (w 0x75e2a481d71341 0x116a145c67f0515 0x2efc65b49a194f2 0x32de2d9858b0746) (w 0x25da370c5130dc1 0x12bc46a4f439476 0x2c6a46ac5db0bbe 0x3d163118b1b9346)))) (q (q (q (w 0x2b7a7a3c40b137d 0xb6c1034f498c76 0x177c15e881085b7 0x270c6ae42bd895e) (w 0x19a46f449c385be 0x22a645688a71152 0x19e4b78abf00cd 0x25a44b68e6f12cd)) (q (w 0x3d2e16f88189cdf 0x23747a6c5f7090d 0x241246ecac30306 0x237c51e4ac384de) (w 0x23564d1881111aa 0x163a46fc9f50581 0x31824fac58d146e 0x166c7204a3788a2))) (q (q (w 0x230c4aa4c618c2e 0x22bc2a488d69187 0x235e0a38bd0915f 0xd5a4aac0a30395) (w 0xacc73242af855e 0x390619f8f1286af 0xe621cbc059072d 0x1641ca439980b2)) (q (w 0x278602c89e0872b 0x1eb26acc5cb1ab1 0x3c41d14e6583d2 0x172e2e58e589e27) (w 0x12d24ebc5cf13ad 0x171c5bf44b58e82 0x37a63a28de896ff 0xd4a158c2f10561)))))) (q (q (q (q (q (w 0x14142704353841a 0x17362e68a6489c3 0x292a532c3e51d51 0xf545284a4b87ae) (w 0xe6e02c839a94a3 0x399a4cec7471339 0x1d2440c4e5980b2 0x173e2e78d5e9033)) (q (w 0x32da658c0591961 0x17146494cb78786 0x57e0ea815e8b8b 0x3252649c74719e9) (w 0xf5c72d4cf59c0e 0x291602c8a449abf 0x3aea5bfc74716fd 0xf5c5d54e5b87aa))) (q (q (w 0xac61df82b09757 0x223a6fec0591bf9 0xbc4346488f8e82 0x173e1ec85ce8d1b) (w 0x28da2ccc3d50b31 0x171c1f74a37980e 0x171e0308d4287df 0x3562733c4b10911)) (q (w 0x17c6a14ea98962 0xce1f280329d77 0x252c4a38b07133d 0x25d403389689297) (w 0x141c1f38c3280cf 0x20da583caf109ee 0x23144ba8957157e 0x255e75d8008918b)))) (q (q (q (w 0x71c0e28a8f004a 0x3d3e152820e9867 0x14927a8c6231e95 0x390c4794f539796) (w 0x3d562d385e89c87 0x17dc32982b90c11 0x212c4c28acb1346 0x2215cc6691bd2)) (q (w 0x188c15c49859cca 0x17c455685808573 0xcbc3248364955b 0x2c6c51d87608c93) (w 0x17b42b88c269eaf 0x3d662598d58984f 0x11e2f888fd008d 0x17ba47ec2ad1c39))) (q (q (w 0x89453f4f5b8b4e 0x3d7e18c80089ebb 0x1d827a1cf571e85 0x26744c887010d8e) (w 0x3d5e44084bb102a 0x249e49385471251 0x1123d9c0010f65 0x23644784e9d9d3a)) (q (w 0x256a449c8931146 0x17b246cc9650a8e 0x59437d495b8b52 0x1dc44c880c10dfa) (w 0x12cc6ae8857109e 0x1984164849a82cb 0x213e2c8887a8cc3 0x3d861d98183072d))))) (q (q (q (q (w 0xb427b1ca5313c1 0x2fb41fc4de59bca 0x3d962d38c8097db 0x241a493c927125d) (w 0xf4c46d492f8422 0x166c67848db91e6 0x188c58b88a899e3 0x2c5e1128e1e9153)) (q (w 0x263443586231a71 0x3d0c4d1898b1e82 0x26362578d589317 0x399468e85c70749) (w 0xe9a69ccab105f2 0x171e0048d390b8e 0xbda69cce651de1 0xe8c14f83cd0416))) (q (q (w 0xd8461981e9074e 0x252a17cc2f9029e 0x184033874d1e32 0x14844d1886b0512) (w 0xae44a0494b971a 0x19c1d48e6f1276 0x17ec4a58da1074a 0x14844d1887905b2)) (q (w 0x17444ac8009171a 0x30cc47542b985fe 0xae4778c1cd1e7a 0x23fc5c582f906ca) (w 0x23aa15cc9570b8e 0x128449a8f0917a6 0x23aa17ccab1178e 0x50417c85c79e7a)))) (q (q (q (w 0xae418c83650222 0xae62e889591716 0x24e449e8f511139 0x234a5c5c8ff05f3) (w 0x399449e894119e2 0x22725e9cab11716 0x784678c1c7011e 0x22e45588bd3039a)) (q (w 0x351436e4bd38012 0x17444ac8bc70012 0x39946a288d49e83 0x35403581fc9a8b) (w 0x95411d41fd81b2 0x39c673889409ccb 0xe9403383a91cde 0x268c43c85fb0e4e))) (q (q (w 0xbfc4a58b8d0a42 0x3aec0fe8e6506ca 0x35145e3814f0942 0x2f4c15c8f410012) (w 0x2272033c5d112b2 0x3bc403341fd83c2 0x8240f483cc80cf 0x8ec5c583a30416)) (q (w 0x5045478365039a 0x2f1a4a5c3191562 0xa841478c710dba 0x1c2fd83a70746) (w 0xe8c1058b789a8b 0x2a3c1b281e90476 0x35211dc3190282 0x235473280d9033e)))))))) (q (q (q (q (q (q (q (w 0x3cc22b8365016a 0x162c2c683a31116 0x2f1c51e84a10b22 0x351411d80070572) (w 0x17444ac83191296 0x2a3c2e340d980ce 0x19e03380d9039a 0x36649c8e711279)) (q (w 0x7a45c5419f9b06 0x2a3c19a81cd079a 0x1dcc5588bd315ee 0x67c03383671316) (w 0x39ba033c5d112b2 0xb644288a611152 0x356c16788171026 0x116422e83a906ba))) (q (q (w 0x350c1d283a70396 0x256400482830142 0x67e49e80670ba2 0xe9c1ae8d39059d) (w 0x1f8c04d81cb0506 0x19c0cf809b0396 0x1104566893a833f 0x24cc052874d0e4e)) (q (w 0x2504141811902ba 0x2445c8939127a 0x25640cf88eb126a 0x67e03385fb0ba2) (w 0xc640a08e2906c9 0x200404f8f2a8573 0x128425d886b113a 0x1b1c4998ba5133e)))) (q (q (q (w 0x250408c815d0c46 0x24d445c8939127a 0x36bc7ab8abe86bb 0x298c04d86dd133a) (w 0xae40a083670396 0x25641ae88eb033e 0x37320cfc0670ba2 0x171c54785c7039a)) (q (w 0x256406c435d839a 0x19c1ae819f0ba2 0x67e02c892280cf 0x17444ac80d900ce) (w 0x248c02c80d880cf 0x21460f48a8e902f 0x32445d28b911265 0x19e37680669153))) (q (q (w 0x233448681811211 0x6060f382f9112e 0x225e55881c5132e 0x2453b823b0301) (w 0x2ac409b8171112e 0x6040e681c48303 0x22a20c0cab1026e 0x19a44d7844107d6)) (q (w 0x188c3638acd0bee 0x8ee49c89411276 0x8ec44bc2850e4d 0x19c49e81810bf6) (w 0x4dc5a081c88477 0x233615c88a9839a 0x31c42c88bf31275 0x365427289330b16))))) (q (q (q (q (w 0x17ec49a85290a4e 0x200453086ed1282 0x1b1c37d886b10da 0x6d449c89410c46) (w 0x24f411d88cd11d6 0x361c03381710302 0x6060f68a7680cf 0x3620daca771151)) (q (w 0x6d2033cd8700ce 0x151c70740d9839a 0x8ee04d8b62836b 0x19e0da8067102d) (w 0x2240bca2b1a85 0x22a644e886d811e 0x574004884d1265 0x24d449c81110282))) (q (q (w 0xaf4499484d8dda 0x2e2c42681cb013a 0x24e431188ff1562 0x22a2426c6ed126a) (w 0x7340f081c7151e 0x78655888b9109a 0x388c0e681ed05f1 0x361c55888ff03c2)) (q (w 0x24cc781820e83c3 0x5741de83c10506 0x50449a8e2d0012 0x362a17cc1110dda) (w 0x1cea426c3a50782 0x163c2c8844118b2 0xa1449d85f70b16 0x53c07983a704ca)))) (q (q (q (w 0xd7445c836105f2 0x3c0c42642f98dda 0x4640ae873b9266 0x24e41418a8111d6) (w 0x27c49948a9926a 0x266c16a889d095e 0xd941b382591b3e 0x18b46c048cd844a)) (q (w 0xc6446688d5874e 0x1bb417c88a90012 0xbe649c88b906ba 0x240ae82830e75) (w 0x44409f8131126a 0x894426415d9272 0x206444e473b8506 0x387c16b82d90122))) (q (q (w 0x235239dc2830e76 0x2418c8365044a 0x5760b8815d0e76 0xedc39dcaf70011) (w 0xbe2454c3c3076f 0x57649c862302ba 0x57406c81d311d5 0x22a44698d8705f2)) (q (w 0xbe604d820282bb 0x248c033815d03c1 0x24ca0aec93d00b2 0x350c22c81e19e32) (w 0x52c484c009119b 0x3b6c2c6490d8282 0x131c24c494b80c2 0x163c2c6853714b2)))))) (q (q (q (q (q (w 0x444784809308b2 0x23fc3118f4b113a 0x22e42ac8009029e 0x75c5b88932829f) (w 0x5140798c19126a 0x23ac0a780070632 0x22e42ac8939121a 0x23c0e5414591fe)) (q (w 0x24d40eb8816829f 0x53c47586ed11fe 0x3d2c44e81450012 0x22e42ac89390c46) (w 0x2cc42c6414591fe 0x24cc60c83a308ae 0xc643768935057a 0x17ec0a2814f800e))) (q (q (w 0x156449c862311fe 0xf0c60b41459172 0x7340ee85c711a6 0x24220a2c8b9028a) (w 0x5e20ebc13f0262 0x28bc2c689950346 0x198c49d41dd88b2 0xec0ee81e0857b)) (q (w 0x252c1d2884d06fe 0x22740eb8009119a 0x53c49c86231e96 0x24e447f86230bf6) (w 0x75e1bf8f06829f 0x776426827f1b15 0x1b7a0a7cd87029d 0xc4c0048c2304fe)))) (q (q (q (w 0xf0c1d283a30632 0x388c47581d311a6 0x19c0a2814f039a 0x29b20a2c93d02ba) (w 0x2e820a7c9330b22 0x163c2c684e50b22 0xf42df87ea902f 0x53a426c0d31cd2)) (q (w 0x5746c38a3d1e32 0x16fc70183e8829f 0x24c42684c70982 0x7f445c44c180d6) (w 0x73471187ad03fb 0x12bc16c89c4909b 0x1634499805f1a0a 0x234c2d9806b0982))) (q (q (w 0x171c6b188eb03a6 0x7342e88939109a 0x53e0ae8067029e 0x110422b8ac31275) (w 0x20442ed85910b1a 0x7845c680fb1346 0x78649188ff1b0e 0x16fc3f58c050355)) (q (w 0x69a260c03b007a 0xdfc107806d078e 0x3f4260817306f6 0x23ac09881d311a6) (w 0x73454785c71ac6 0x174449c800903c2 0x53c0a2815d00ce 0x3f40f98172828b))))) (q (q (q (q (w 0x74e22b8c6a829f 0x24f20f0cf3711d5 0xa1c73a4145828a 0x1ad42928e0e878f) (w 0x27c24e83eb173e 0x22042508933113a 0x20444db8bc71e32 0x21c44ea88091346)) (q (w 0x69a2dfcd871112 0x16fc49c48cd83e6 0x36422dfc14502ba 0x22a40f04909850a) (w 0x78206cc35d01b2 0xcc40e687ad1d02 0x24ca18fc31f065e 0x18241f882fb1342))) (q (q (w 0x17ec1b282110c16 0x149c2728b5086bb 0x358c18f835d0222 0x24d42a381e10ba2) (w 0x275440481cd14e2 0xd9c311888910e2 0x1bb449a85471e8a 0x366004893901b2)) (q (w 0x53a18fc3c30e75 0x151c7a283670982 0x358c37680fd126a 0x171c09881e10ba2) (w 0x36449c81cd151e 0x16fc0a2815d00ce 0x5dc3dc817280cf 0x19e033893c81b3)))) (q (q (q (w 0x27a20a2c5370b11 0x504531415d8142 0x19e033893e86bb 0x31f2260c1e71c45) (w 0x24466845bf80c2 0x192659486488f73 0x24ea454c9090011 0xfa2486c939136a)) (q (w 0x2bd44fd494b93c6 0x26442c884a1165e 0x262e4448a3d178e 0xd4a4cbc2ed162d) (w 0x266e1458abb0542 0x2676176822505a1 0xa2a4d0c6831a21 0x350a4d7cabb0542))) (q (q (w 0x278e03089c5800e 0x28aa561c3a50e76 0x222c7a9800907e2 0x16442c5858d09ca) (w 0x17dc56183a9140a 0x34ba515c9351276 0x1af44ce885f04ca 0x1634272820f0882)) (q (w 0x16442c583bf0776 0xea43e78a0511a6 0x24ec2fb8a2b076e 0x28f47088c4a9457) (w 0x2bd43768a2a95eb 0x24e4033893b0bee 0x115c0598d3a9457 0x7a4608858d0012))))))) (q (q (q (q (q (q (w 0x281446985910b16 0x30cc56183a90f9e 0x11746a147cf9562 0x2bde48488a9140b) (w 0x1bec27286010a49 0x164443588090b16 0x28f44d189d515ea 0x1b1c49a8af70f9e)) (q (w 0x1b1c49c8a2b0dda 0x1c723e7c9411b0e 0x2812515c6fb1852 0x16ac2434a05800e) (w 0x200c01f883b0a42 0x128417980d5100e 0x365408d82030a52 0x72c4998111026e))) (q (q (w 0x3aec22c845300b6 0x17dc2e880071a86 0x30cc65b89351272 0x2bd67af8c188237) (w 0x2bd40ee86ed0235 0x3b3208dcab11276 0x72c05980c9018e 0xa243f18c3308ae)) (q (w 0x19fc55d86ed0cba 0x46e2fd8ab10236 0x3ec57acf4d1275 0x2e344c5859115aa) (w 0x2c5e49c8a3d1112 0x361c03387cf0236 0x2cc63948ea08237 0xfa42f086430d61)))) (q (q (q (w 0x163464e84f308be 0x265c0048b310b16 0x1bb457b820f05da 0x46c5e683b7077a) (w 0x24d208dc0670f9e 0x24ec292845d144a 0x139462585f70c02 0x1bec2c8858b0b1a)) (q (w 0x3a9443586c7147a 0x24e44ea88091246 0x361c4a0892300b2 0xccc66f46018236) (w 0x19c58b86008667 0x6d60da811b1b06 0x1f3e5408a6308bd 0x24e24cbc11b033d))) (q (q (w 0xf140d74a2595ea 0x6ec239820f11ba 0x1dc04f899d01de 0x116424e82910012) (w 0x3d3449688f51292 0xfac2c6858b07e2 0x1d2c27c8a6695eb 0x2bde003804b09ee)) (q (w 0xfec03b8e8b0fc9 0x2bdc22f847f093a 0xfac49588f30242 0x139429385250032) (w 0x44420e87cf15ea 0x327427285270a4a 0x1284233858b0b1a 0x202456a80fb0b22))))) (q (q (q (q (w 0x262c51e89ad0eca 0x265c4ea8889171a 0x1bb449a8547179a 0x46c03381b50c02) (w 0x6d66ca89328237 0xfee321803f087d 0x234a300c5e1092d 0x248a4c5c9410b36)) (q (w 0x265e49d89391a9e 0x2bd618c888b01ed 0x734547884d0011 0xea44278a02909b) (w 0xe2c27b8ac30b16 0x26542298c78909f 0x1bb44274af78ad6 0x24558806b1e46))) (q (q (w 0x7342e385d11ac6 0x125a427c84d03c2 0xfac0da84cd08b2 0x39cc1d6887a962f) (w 0x1bec126862906ee 0x3a9443586c71476 0x2de65a8894086ef 0x1d3c3ad87c106ee)) (q (w 0x2c5c2948c3b024e 0x12c49a84f70a8e 0x1bb44918889100a 0x564033833f11d6) (w 0x1ac7918ab11272 0x213c0f081cd0b8e 0x17444268d630012 0x2b1462743778236)))) (q (q (q (w 0x4c410783e905e6 0xac451b83bb09e6 0x2bd418f873b01ee 0x17446b181cd0632) (w 0x3f409880070bf6 0xac642681e10b8e 0x17ec2d9899b1449 0x3340658a2a8f83)) (q (w 0x30dc0d581a90752 0x28ec1b3814f007a 0x3ec3e089410d8e 0x2e34435887915aa) (w 0x248c6c38ea51112 0x2ac42e88d63039a 0x7842e380fd0262 0x46c1bb82b1109a))) (q (q (w 0x14141f440cb80ce 0x383437685831842 0x17dc79840cd8262 0x1394066893b1282) (w 0x22a418c831f01ee 0x24e42e88d63039a 0x171c00480fd0262 0x77c44e40cd83c2)) (q (w 0xf472741df91a6 0x24456c8f2301ae 0x35e17787b900d6 0x17446b181e1019a) (w 0x734065884d0b8e 0x83a066c0670236 0x53c49d803b1342 0x28ec35f83670bee)))))) (q (q (q (q (q (w 0xc545bc82ff0d8e 0xac607e813101ee 0x27c18ac4cd0939 0x24d429283eb036a) (w 0x2b5415884e509ea 0x246c38889100a 0x78449c81cd01ae 0x32c2e385d11ac6)) (q (w 0x2134066819f00ce 0x13ac79940cb8236 0x46e2268b32819b 0xd920cfc4e109ed) (w 0x2ac48342b1866a 0x114c2c6431f8462 0x138651485e886ef 0x10fa3dcc5a309ed))) (q (q (w 0x11c42c647c18086 0x15742b1894a909b 0x1aba427c4c90aca 0xd841d3494b9556) (w 0x2c5e27a858a9457 0x23fa5c5c4ef021d 0x11644e24b91850a 0x23be72088ee9743)) (q (w 0x29125d2c5850931 0x5245e849a5934a 0x2f4e6cb83a697a3 0x1ac421f825b0085) (w 0x308e33486548087 0x17b2614c7c90bdd 0x11b422f4c3383de 0x31f61b3870e98b3)))) (q (q (q (w 0x71a648cbb51205 0x2a40e54cdf94f2 0x2f52688c1491a0b 0x3c4d14d2f881e) (w 0x2d1e5a389109347 0x25de3a2873f12ed 0x34e639f874112e9 0x76445f891511e1)) (q (w 0x22e40e788ea83b3 0x52468f41cf91a6 0x185c76e88ac922b 0x1ea26a2c00f129e) (w 0x21d23d4c00f0436 0x1d0449e447588ea 0x25de4bb897890eb 0x24f26a7c4d71d65))) (q (q (w 0x269c4884a9d953a 0x24da6adc00f168e 0x4cc0ba41e183c2 0x19fc5fc4d8381fa) (w 0x367e3a4893c9b17 0x24f20fec1fd126d 0x25026d7c9331106 0x34e44bb4a999532)) (q (w 0x229410d889892ef 0x24e43d489109a73 0x3d226e6ce631ade 0x8d46674e038412) (w 0x1ac036828e999f 0x38a62b385f09c1b 0x247243ac8751281 0x17c2720c9690436))))) (q (q (q (q (w 0x1722727c4d703e2 0x22741ab84b300fe 0x4e45b145c9927a 0x377e33f8dde96c7) (w 0xbe60e282f90395 0x2662731c6410d55 0x3c0de4999801e 0x14960078524837b)) (q (w 0x176a2efc00f0bbd 0x3c0dd45db801e 0x6fe00781be8377 0x17622eec00f0bb9) (w 0x3c29445d9801e 0x14ae007852a8a53 0x1222293c00f0a4d 0x3c2454489801e))) (q (q (w 0x121600784848917 0x1e1a246c00f0919 0x3c51e4787801e 0x22060078880947b) (w 0xf4a51dc00f1475 0x3c4d343d3801e 0x2e3e0078b8e934f 0x1e524d4c00f1351)) (q (w 0x3c4444795801e 0x2e360078b8c9113 0x1cf24eac00f13a9 0x3c5fe473d801e) (w 0xe6e007839a97fb 0x2ee20dcc00f0371 0x3c5fd4bb9801e 0x1f7e00787de97f7)))) (q (q (q (w 0x31da732c00f1d49 0x3c4d64c77801e 0x2f6e0078bda935b 0x312a4dac00f1369) (w 0x3c3ce4c4b801e 0x26de00789b68f3b 0x21f272ac00f1ca9 0x3c726487d801e)) (q (w 0x21ee007887a9c9b 0x223240cc00f1031 0x3c735488d801e 0x2f1e0078bc69cd3) (w 0x240245ec00f1179 0x3c4474901801e 0x39ae0078ebc911f 0x3b92649c00f1925))) (q (q (w 0x3c6994e6f801e 0x29460078a509a67 0x3c222ccc00f0b31 0x3c6584e71801e) (w 0x39d60078f149963 0x3aba0afc00f02bd 0x3c46f4e81801e 0x3a2e0078f4491bf)) (q (w 0x399a4e1c00f1385 0x3c6b24e67801e 0x2c6e0078b1a9acb 0x32a57dc00f15f5) (w 0x3c48640cb801e 0x19e0078066921b 0x205a750c00f1e31 0x3c46d4817801e))))))))) (q (q (q (q (q (q (q (q (w 0x236e0128ca0801f 0x1dc03f82d311fd 0x3a9640485289943 0x1ede3db88ef11cd) (w 0x1594264811b18cd 0x23be15686ae8237 0x1232726ce4d121d 0x37f26ffc3f11bfe)) (q (w 0x24ec46989230766 0xfc42954dfd9282 0x106620c87c09d5f 0x1f06014801d087d) (w 0x254c47985cd1231 0x3ace3e485e88b9b 0x1fc44028bb50a55 0x8f275dc3f11ab2))) (q (q (w 0xb5275ec2d3004e 0x387e11e8e1f0162 0x2464495830b0b99 0x3106620870e8b9b) (w 0x3a8e1688ea305a5 0x6a276dc07d0379 0x155c3ee4edd80d6 0x24c24e45518aa2)) (q (w 0x3b9675b85f08aaf 0x1f9a778c08d0915 0x2a8424547e78b22 0x3c2607781ae9e0f) (w 0x1cda78ac1830375 0x33e278cc4fb01ce 0xdfc60a4cf98d16 0x1762116c22d0c76)))) (q (q (q (w 0x1d1c2a389d5142a 0x5d44bf80da8bb3 0x3cae4e48794982b 0x9bc1cd4f31837e) (w 0x14f437484149e67 0x10cc216875e882b 0x3d060f581c49e6f 0x51c004814b1409)) (q (w 0x361c54b4f438282 0x2a0c04a8d95113a 0x1dc28c83190012 0x2a0c0da89ee9e8b) (w 0x32c00280a9012a 0x7346c386e7127e 0x1bac0e581c500ee 0x27be28c8f430e72))) (q (q (w 0x248c6c480590f49 0x36523d2cab100b2 0x75445c4f438dd6 0x3d2e259889c9e93) (w 0x3c0c7a6cd910011 0x277c55882251e16 0x2e7a781c0591246 0x110449e8657104e)) (q (w 0x2ac1138d2105da 0x24e418c8009127e 0x89437583650dce 0x248c141826513be) (w 0x24f2413cab100b2 0xbb42a689f9159a 0x24e4218893f0196 0x162c37586e70882))))) (q (q (q (q (w 0x4c407988b90b1e 0x89439c802d0012 0x10c649a89df1562 0x1bac41385f71271) (w 0xa0c4ef83eb0862 0x10c655880591246 0x12842208adb1279 0x2fd424f82d905da)) (q (w 0x2ac439c80ab1bb2 0x169c2d48efa904f 0x32c07989370b16 0x1ce41b088270012) (w 0x248c14182650416 0x24fc49c8ab100b2 0xc21b0c9df0dce 0x24055822704b6))) (q (q (w 0x17dc1b083650632 0x24ec21886eb1272 0x248c14189df044a 0x2c1a113cab100b2) (w 0x12cc52b43618632 0x227449e854d00fa 0x4ec78b82ed1172 0x2ac447580251bb2)) (q (w 0x444499893513be 0x1b9c49f8dc50012 0x24cc7a1836106ca 0x2ac41128283044e) (w 0x89e02c892313be 0x2e7c44e88291eb1 0x24fc2fb82eb00ee 0x1b9c49c82d105ae)))) (q (q (q (w 0x24f44998f430dd6 0x24ec113899d1e06 0x24d44ef8ab1044a 0x1a7c3338a88844f) (w 0x12cc2458a931096 0x24f44998f43113a 0x3c0c03b82d905d6 0xa144e78f5d133a)) (q (w 0x1644918739044e 0x1bb44ef8ab1044a 0x1643e3422793be 0x277c37689c486c3) (w 0x2c2466b893c8863 0x20ec218844100be 0x24ec2fb894110be 0x347452782ad13e6))) (q (q (w 0x31741b08003076e 0x248c11381dd0506 0x2ac4375893900b2 0x1b1c674443193be) (w 0x24ec2fb84310d7e 0x250468e82ad13e6 0xc0ee8c5d076e 0x293c17f86eb1272)) (q (w 0x277c558828306c2 0x77602c8923044e 0x3d6449d89c11281 0x24f432f8d7d0966) (w 0xa9c17482a9113a 0xb4403b809705b2 0x2449a8d8105ae 0x1b9c1898319149e)))))) (q (q (q (q (q (w 0x77411383650dda 0x17ec49c80591246 0xaa64ef8ab10dd6 0x24fc57289db1279) (w 0x9ec16383a91276 0xedc48486e71282 0x2418c88d5074e 0x89c15482110462)) (q (w 0x24e402c892303ba 0xaa64ef8ab10dd6 0x35621b0c9091b89 0x1aac44e84a100fa) (w 0x24f4310866705de 0x20ec5cf86070ca6 0x14a440387f31366 0x24fc13285f70a9a))) (q (q (w 0x236c6ec8939036a 0x22e449d86eb0dce 0x8c4012813b139e 0x1bb449a83610012) (w 0x11fc0ee82a90222 0x2ac447580591246 0x177c49b42a993be 0x227417e81d50992)) (q (w 0x328c49e43618942 0x28544258361099a 0x24fc41e8acb0a9a 0x24e42fb86e70cae) (w 0x128445c82d90882 0x99413d849f0dd6 0xb45fa813b1bb2 0x1ce41188f0b0156)))) (q (q (q (w 0xaa4499822711d6 0x277c49d86ed126a 0xd8602c89231562 0x21c4218c4c919e9) (w 0x195c5668839127a 0x17dc220854d126e 0x24e43a6893f0196 0x1ce416486eb0dce)) (q (w 0x24d4154893313be 0x1f1e55882651282 0x89c67486f115c9 0x1bac02c892304f6) (w 0x1f9a413c9df1562 0x2b0c2c587e78752 0x19a43298acb10f2 0x24e42fb8827127a))) (q (q (w 0x277c13287c70dd6 0x248c46a89411276 0x3644558822700b2 0x347c09880f31172) (w 0x16449183610012 0x221b0c9df0dda 0xd841428d9111b6 0x277c55880591246)) (q (w 0x1f1e065893e86c3 0xd8414180a514d1 0x277c55880591246 0x3c2a1b0c2a91266) (w 0xe9c18c800906be 0x2ac40ee82a91266 0x209e4ef80591246 0x12745108c97147d))))) (q (q (q (q (w 0x24dc2208d3507d6 0xb3400480cb0e9a 0x17dc1b282110462 0xa1413d893b149e) (w 0x1b9c49f882704ca 0x1bac49c81dd0dda 0x89c154893306c2 0x2ac402c89230e72)) (q (w 0x3e41b141dd93be 0x1ddc40081670a4e 0x188c380887310d6 0x83c12f8ed1127a) (w 0x27c44e81d51652 0x4643b983670e72 0x1b9c49f854d11d6 0x1e9416481711172))) (q (q (w 0x7741ac86ed126a 0x24e402c89231562 0x1ac207cc9df0dd6 0x201c25089b3025a) (w 0x2f42948a57127a 0x3e405ec933036a 0xa14164893b0bee 0xd9c55880591246)) (q (w 0x153447581191272 0x5c445c86e7127e 0x1bb449a87a500ee 0x7744ef83590dd6) (w 0x3e4065893681f3 0x24fc3758739000a 0x5c44ef86e710c2 0x1644918ab103ba)))) (q (q (q (w 0x2405580bc81f3 0xb2449d85f701f2 0x153403b8861050a 0x24d449f81190f4a) (w 0x1bb437383591272 0x23ac02c89230dd6 0x22e41b389df1562 0x277c1aa81dd02e2)) (q (w 0xd541d340bd83ba 0x77455880bd0506 0xd6c02c892313be 0xe9a05ec9df03ba) (w 0x96416a40f98506 0xe9c5948d8104a6 0x37240e08a8501e2 0x2f402c89230282))) (q (q (w 0xcf42178ce6825b 0x25020b3ca210f92 0x339c38f84c714b2 0x14a432b83eb0d6a) (w 0x204c4008acb14c2 0x15242ed8dbd1022 0x1ce40b389370406 0x16440e688b9017a)) (q (w 0x10fa0b3c3a90342 0x131c3778ced0c3a 0x80c12b803f05d6 0x341c2d388d50b56) (w 0x15fc2a683411282 0x37140b3893f168e 0x99414283a91276 0xe8c2c881a10882))))))) (q (q (q (q (q (q (w 0x162c50f858f074e 0x3c400381110a32 0x4bc45c8a8501e6 0x248c0a08dc90382) (w 0xfe09680bd00b2 0x161461b832b15e1 0xeec1d18331035e 0x164491820f05fa)) (q (w 0x19a4501412d88e6 0xc7449e83a318ee 0xb64096820b05da 0x7340aa8d991bb2) (w 0x372469380091276 0x227454280591246 0x349c00481350406 0x2a1402c89231b92))) (q (q (w 0x13da096c937017a 0x339c578845f07ce 0x205c6ec812d019e 0x146439c89370a92) (w 0x22e401681cd0222 0x37246938009026a 0xfc54280591246 0xc7477d412d817a)) (q (w 0x1424105853b02cf 0x179c51f82fd0b16 0x11fc5fa8ca50992 0x5546cc81eb03e2) (w 0x372469380091bb2 0x2a1405e80591246 0x1464693812d160e 0x1644918a85007e)))) (q (q (q (w 0x334c60d8cc0825b 0x1644918a85025a 0x14644e2412d807e 0xfc0a3800903bb) (w 0x28aa113c0bd025a 0x51c004822700c2 0x164491812d007e 0x17c4e2403f817a)) (q (w 0xe9c18c8956825b 0x1c9a113cac30542 0xa046b383a50782 0xc00280a9160e) (w 0xfc0e58519044e 0x17ec05e80591246 0x67c2c542278dd6 0xf3455d819f8b4e))) (q (q (w 0xc4c7a2893703d6 0x17ec0e281cd074e 0x2c1c04a82270dd6 0xc01f81cb0152) (w 0x1405e80591246 0x36940cf42a98a32 0x24dc12f81eb079a 0x2ca457e89ef0712)) (q (w 0xe741b286e702e2 0x9c11381c50552 0x2a458380a7012a 0x248c001803f0396) (w 0x146400280bd00b2 0x2844127858a82e3 0x240c67442a98b4e 0x139424687ef0a42))))) (q (q (q (q (w 0x1dc2c6858b0882 0xd0605e803f0396 0xd5c49f86c702c9 0x18843218645127a) (w 0x17942f387c9087e 0x22e415489410682 0x293c7a2893703de 0x23fc0b883a305fe)) (q (w 0x7454181b5113a 0x2a404a80a70052 0x146439c8003000a 0x7140e681cb00ee) (w 0x2f402c8923007e 0xae200ec2270dd6 0x2bd20b2c6491652 0x2da432c84710f9e))) (q (q (w 0x16342c58c9701de 0x24dc0f583cd0b4e 0xe9c0b286e70f8e 0x7456189570632) (w 0x72c28c8739044e 0x164491803f038a 0x194a00ec6eb017a 0x5963348f59195e)) (q (w 0x5e423a8df505f1 0x1c2438583bb07d2 0x2b7c74e820f0c7e 0x25040b2893d1c4e) (w 0x22740538a8700ee 0x17dc07784f30136 0x2a1453180a115e2 0xfc0e5801d02aa)))) (q (q (q (w 0x16449180bd1276 0x30d423886ac82cb 0x5c659886410b1a 0x21c436183470c19) (w 0x3d643f787f10a42 0x59446a8171127a 0x139427985f70dde 0x9ec164893b15e2)) (q (w 0xe9c1d18cc104ca 0x2840aa891100ee 0x2a1404d889d14c6 0x2a1c28c8d951272) (w 0x16449181cb003a 0x346a0b2c0bd007e 0x197c0d082ad0e52 0x162c578828519a6))) (q (q (w 0x7140b280f50bf6 0x298c0e580a102aa 0x2f401f801d150a 0x399a0b2c0591246) (w 0x89e25885dd152a 0x36ec49f42a98e72 0x27e40f788b90dc6 0x164422082a9126e)) (q (w 0xea407a858b0b1e 0x73403b8cd31982 0x2a1c0aa8911038a 0x74542809b113a) (w 0xfc02c89230396 0x22e215cc165017a 0x17440f789f91b76 0xe8c1d48911038a)))))) (q (q (q (q (q (w 0x2bc407a86e3127e 0xae40aa8a630142 0xfc02c89230396 0x59400e8a85017a) (w 0x2cfc39b43418b22 0x264400c83ed068a 0x11242218a97102e 0x17741548547102a)) (q (w 0x16141a089370962 0x73403b87390b22 0x3745438911038a 0x24fc49d809b113a) (w 0x298c0508af10dc6 0xfc0e582b902aa 0x59400e8a85017a 0x1c7454684888683))) (q (q (w 0x24f436384b30cd2 0x11b45b486af1282 0x163461a844108e2 0xea4371893f0682) (w 0x13cc1d383a30592 0xae449d8af101ea 0x298c04d889d02ca 0x2a140aa8a870142)) (q (w 0x1ce40e58077003a 0x146405e80591246 0x1bb46e4401d807e 0x59600e8e0e807f) (w 0xae632f86830e4d 0x162c2d38d1b094e 0x349c60d891509ea 0x365c1d283a71482)))) (q (q (q (w 0x7449a803f03d6 0x2a1402c8923017a 0x349c48a434182ca 0x52c54280591246) (w 0xd1600e8935017a 0x163c2c884410551 0x26c07a889d0b16 0x73403b8155150e)) (q (w 0x2a141a08937007e 0x164491801d126a 0xd1405e81cb017a 0x2f4c491403f82ca) (w 0xfc3768a8500b2 0x7605e801d126a 0x292a01fc4d91dc5 0x128424240bd8616))) (q (q (w 0x59617688fe82ab 0x126c1f580771491 0x30ac2c542a98a66 0xd16790867c8683) (w 0x217454c8c251665 0x133c22682a8868f 0x23fc76a889c8553 0x6d4524808d00fa)) (q (w 0x7341548933175e 0x133c2ba87c90bde 0x159449a85791172 0x21d429f8a991666) (w 0x1f24426873910ba 0x217454c8b330aea 0x16243848c8a8553 0x15942b78077164e))))) (q (q (q (q (w 0x15d43e482a911d6 0x21d41a38b33099e 0x1aaa154c85d1532 0x11042388dff0c42) (w 0x24e42fb82a9194e 0xd1c49d8565126a 0x21d454c8b33099e 0x2a64371893310ba)) (q (w 0x217454c8b33194a 0x9643708c408553 0xb2462843478416 0x115c7038665018e) (w 0x3b4459b834706ab 0x1b8c2fd84c9140e 0x2a6443a82a916da 0x21d45b68e1910ba))) (q (q (w 0xd66154885d1532 0x4a445c81ef11d5 0x1f4a1adc85d023a 0x326c6204361800e) (w 0x7ec40183830a42 0xfc42728b270a56 0xd6449986e31272 0x24441ad863f0b46)) (q (w 0x21d42f487c90dce 0x217415485f11532 0x31ac6f1858f126a 0x17ec3328f4f06c2) (w 0xd1c6a985a30dc6 0x248c185863f14ca 0x17a43e486e71222 0x2a6443a82a910ba)))) (q (q (q (w 0x84677843e86c3 0x275c4754363847a 0x23fc17a821b03e2 0x1b8c49c85f1039a) (w 0xb6454c82a910ba 0x273c32c83608713 0xd6c1b1838905ae 0x1b9c34183471222)) (q (w 0x1f2431f8d5314ca 0x17c41ac8933126a 0xaa442e85e90dc6 0x17a42d48a9910ea) (w 0x2cda1b0c2a910ba 0xaa442e85e91c32 0x2c21c4ca9910ea 0xd1c063841903de))) (q (q (w 0x29e431f8a650f82 0x17ec1c483610f92 0x21d42f885e90dc6 0xd64154885d1532) (w 0xd8616188fe868f 0x20242428be50a55 0xe263dd87bd0fe6 0x201c3f98be10909)) (q (w 0x1b9c488835b0a56 0x1f242c585ed09ca 0x24cc49a82a91532 0xd1c26a84a106b2) (w 0x24e2154c85d10ea 0x2a6415483f10dc6 0xaa61ac8933126a 0x1ce403e8f071db5)))))))) (q (q (q (q (q (q (w 0x2a6437282a8868f 0x35402d82ae8553 0x367c49b40d58936 0xd660878f54855f) (w 0x24e449d81691221 0x1cb21adc8ff02d3 0xfb61548df316aa 0x2a9c54e884f16dd)) (q (w 0x11b615486e90dca 0xaa45538b6f1539 0xc0528c52894f 0xfb2146c28d0522) (w 0xc62945338c82 0x83a2bfc28f173a 0x323a2f2c3850706 0x2d3c2f083e9175e))) (q (q (w 0x2f605e89108c3b 0x1bc4373816916f5 0x3af4168416986ce 0x190412c86b08d6b) (w 0xaa467c8bdc8dc3 0x214c67c820e8e4f 0xbf239bc2a90e62 0x32045ef42fd8416)) (q (w 0x169c2f48e950986 0x11b437182a9055e 0x379c1ad4773894e 0x306a1adc3671246) (w 0xb546838b3509e6 0xd6c5d08c5b0922 0x1c3c19a820f04a6 0x1b9c37886a30d4e)))) (q (q (q (w 0x1cbc23686e30d2e 0xf9c1f28be3149a 0x1dcc25386d7165e 0x1b8438742538552) (w 0x1edc29547778c82 0x1e9624e81c707d6 0x358c47587b70379 0x1e9403b80a90f77)) (q (w 0x129c37387390406 0xaa43b98b6f126a 0x7fc0bb47bd88da 0x31d424e80a9004a) (w 0x20e44e488050f7a 0x23fc0048997107e 0x145c75184e509e6 0xcec1e286a5051a))) (q (q (w 0x1c9c107870f188e 0x199c1298a6d0eee 0x2f8c3978a4d165e 0x1b9c1f283e70dae) (w 0x2dbc253846d0dc6 0x1c3a129c2a90ee6 0x1ef6730828d8706 0x1ef410786e11a6d)) (q (w 0xf3c40347cf8d62 0x125459382010f4a 0x1407987cf0086 0x162c27284f701de) (w 0x1b8c49c89350dce 0x115c49d84410bc2 0x2d3c34586670c7e 0x11b42c6844d07d2))))) (q (q (q (q (w 0xaa42538b6f04a6 0x1f0419542538ee6 0x16fc0528062879f 0x2914467406388b2) (w 0x2f43c081831432 0x1edc03b8923037a 0x26045f58d6311d6 0x24d43738739170e)) (q (w 0x1c3c1c183670e52 0x1ac417a80630012 0x11b42d985af00ea 0x1a2c3918777041e) (w 0x129c31f83cf169e 0x2dbc1298a59098a 0x241a05ec7730552 0x18c05e84951652))) (q (q (w 0xd8c17a83830086 0x1d43bb870f041e 0x1c8c33f86b1079e 0x2d3c262863f0d16) (w 0x94c52c85af0b66 0x129c37386e30ee6 0x15d415740438552 0x222c7224063953a)) (q (w 0xbd410580091a02 0x7ec3e880ad0b16 0x1a2c1f289bf158a 0x1d7c03184390d56) (w 0x10cc2f78575085a 0x10c2bb82a90b4e 0x248c1e181ae80eb 0x82c002810b1a5a)))) (q (q (q (w 0xaa447f82f5015e 0x162a05ec07705b2 0xf14004810b9e12 0x2f417680ab041e) (w 0x15dc03a8b0d1276 0xf944df8ac50b4e 0x1104216875f0cce 0x1aac345847308b2)) (q (w 0x18c15484330872 0x34b40b240758086 0xf141e18923041e 0x1cba05ec2d90552) (w 0x2b142d980bd0e0a 0x1a2c22080770cce 0xaa421984390d56 0x1eea05ecaa700c6))) (q (q (w 0x242c47f41af8e72 0x27240d780ad182e 0x24e42fb8651107e 0x1dc33382d90dc6) (w 0x24ec05e82030882 0x10b41f289bf0ebe 0x2a9c373857b08da 0x2b1421986ab00ea)) (q (w 0x2f6021843900c6 0x94e55386e10e4d 0x2b447f83411215 0x194441f89c9035e) (w 0x1b9c37189390bee 0x24ec2bd80bd0e52 0x11b42208075154e 0x1aac3338ac505b2)))))) (q (q (q (q (q (w 0x18c4df80770872 0x10cc3af82a907ca 0x18c3008043085a 0x1d602183e5085a) (w 0xfa405ec5051a0d 0x113415480750086 0xd0652c858c8087 0x10e02182a900ea)) (q (w 0xaa203aca470a4d 0x17a4236cb33145e 0x16040638f4688e7 0xf8c1f386890d5e) (w 0x16fe06389be894f 0x1b861f48ee1085a 0x1b8405ec3e50179 0xaa42398a9d094e))) (q (q (w 0x10c2f781f90bd2 0xaa405e85e888e7 0x10b42df8ac4817b 0x2a7442780bd0b02) (w 0x17bc0fc85e90552 0x17a423684730086 0x1b9c04e87b6817b 0x149429383eb137e)) (q (w 0x162c29f84e50a0a 0x11043288839100a 0x15cc2af893518ce 0x24ec2fb86890cce) (w 0x1cdc37189390cfe 0x10c1578f0f0552 0x1272236c0bd154e 0x2404c80d50046)))) (q (q (q (w 0x2e6c28b8bbd09e6 0x18fc35286e507d2 0xcec371846d0e1e 0x39843978253078a) (w 0x1cdc3458689041e 0x2f455382af1e1e 0xaba05ec2a90086 0x35602184cd0996)) (q (w 0x1c3c47f857f02d1 0x27ec394872305de 0x2d3c34686e30d62 0xaa452c85ab0c7e) (w 0x1a5c55380d50086 0x1b9406a80bd055e 0x370c4914253954e 0x2645ce80091a5a))) (q (q (w 0x26fc2ab844100ee 0xfa449d842d0c02 0x199c344867f0e52 0x1a3410782d90552) (w 0x23fc5538f0f0a1a 0x2f41298eb705de 0x10e157804301aa 0x94c02187090d55)) (q (w 0x169c06a8aa7055e 0x10e06a82a9017a 0x9ac1a240bd9266 0x32ec65a40d584e6) (w 0x3c146d8425394b2 0x20e4529887113c2 0xbb447f8997107e 0xe2c05e82af05e6))))) (q (q (q (q (w 0xb6449d89390bee 0x4c2758bc8868b 0xafc2928ba7010a 0x294c402887113c2) (w 0x9bc4cb883f1072 0x1a5c55386f10e72 0x24ec2fb838b055e 0x11b605e893907e2)) (q (w 0x4443db8e2b0391 0x20bc135878c8393 0x18345d38653048e 0x201c4d9883b0c0e) (w 0x160c10181c90a52 0x1b9c1a2820f0642 0x17dc15786970de2 0x24e41f8857b1276))) (q (q (w 0x10c61a85b3017a 0x23fc15483e507c6 0x2a9c2b4893508da 0x1a2c29f841b05b2) (w 0x94c5628d530cce 0xd161578aa70552 0x19fc65d846f0f95 0x2a9c15483450a1e)) (q (w 0x1c341f64345855e 0xaa433f89fb1cc6 0x14ca1f6c2af154e 0xabc55386ab0e1a) (w 0x20bc134878c88db 0x18345d38653048e 0x11be4d9883b0c0e 0x1edc1d28b9d0395)))) (q (q (w 0x11bc40385290222 0xbfc36a446f91fe 0x20bc13287d50742 0x20ec2908ba70ca6) (w 0x14a440388031366 0x11bc2c182030392 0x14fc02187110642 0xfc415786970de2)) (q (w 0x1b9c20d80bd126a 0x2a9c2fb82a9196e 0x278c14741c99276 0x83c1d282ed08df) (w 0x10c61a87290392 0x157c2b9868b0cce 0x2a9c15482af0d12 0x1c987ca))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,1188999232510689289),(7,708171221535739103332985470998),(13,59485062437019035034756677438475403335),(14,63),(23,128106460790951),(25,1008923428546789520),(31,9335174030111238922385),(33,1695873),(35,557135888315051691075982991500),(44,516155),(49,131955959603329),(50,1720395),(51,74962256289190918019350625),(58,1292581477406097430),(60,120960776274016),(94,1056846),(101,74961887142613322904313953),(102,3210107309380807507974),(106,2515296122368783587787465577086982),(107,72844237712869468430016651),(108,455612715245090992391564951686),(117,534854176828936409132123234440),(124,102816284008587),(125,3416427),(127,100617059295367),(128,7859258829188820549779),(129,1058442681200779430),(133,990895282651816076),(135,123709286916303),(141,9187564042676491460815),(150,14362468491),(162,990910129079115927),(167,55616380669045303061651592),(168,963870386419859607),(170,1504317179809054790),(174,968374536943952011),(175,8782503735888970096005641551355918),(178,132503030800430),(179,9298001286347571298450),(180,616564870210915885059058565167),(181,16912425077),(184,42041886283447102738680549386107617449),(191,1841989291971141638),(192,87421443268753),(198,10404337472835812548618),(199,2139948428184489377798),(206,8053899350),(207,76473413541208253613097104),(209,121508719665298),(215,5801323808466224267489873472004110),(218,126458200178759),(220,4722645723640808816662),(221,10551816850933027127310),(222,10551816850933027094542),(223,10551816850382935736334),(228,4807510499711684139117716391862375),(231,86871888822305),(233,8670987641971212140682),(235,65288746528713412862705809),(236,1008893188151312417),(238,13557129303),(239,85771571437601),(240,123155906789409),(254,123155504037921),(258,118211057279118),(259,222104838832168),(266,31131758528153741401669642),(272,623996742093032377856395141320),(275,316941969902739739748860043278),(278,72846303851798961763590289),(283,8523328107792261324935),(284,100067437764751),(285,788217356233130129),(287,932356186829086879),(290,13577366650333239574576),(295,134704537428114),(297,9335174030109963845832),(299,128104850071694),(315,32038452888361113923944458),(325,76473450479738993033724076),(326,9187577554574280925337),(337,96768767614991),(340,2064513),(341,623988277693617491513454076052),(343,16107962497),(344,6973693518111768363158),(348,9298217483319410794666),(350,129755929460842),(357,139104597115068),(365,14905478146905801613352),(380,8264929562378313597078),(381,15704318051),(382,1080963428250910864),(392,100067639189653),(394,1085481322938507406),(399,70729798237272470224715911),(405,1085481323139809415),(409,139102986346675),(414,75264192573692292235722913),(416,16980197576),(418,8486511199533896048699),(419,319412711566921236721759862801),(425,1139547061341356205),(426,71032730767543314557501601),(427,131951059410991),(428,1139534415280111823),(429,579425458483207871248252993648),(430,932345739924988051),(432,11142617080943813640206),(433,574473699432974587808892387495),(443,14765629579),(448,716156463526068362),(452,94002099434287003884634134),(458,1414163272303001642),(459,1414163272303001626),(460,1414163272302936090),(461,576493191252230170),(474,2103172047373022330904),(475,846779546565206150),(476,1892472),(483,129207784300683),(487,72846340893923491622494343),(488,299606879753503323454850826265),(489,10551803340134145040406),(496,220457719136328),(502,8670978640270992040065),(503,8276050094276458852956317082550282),(509,4888595568657767060404891605606545),(522,65289927305010855409795206),(523,1035947225669755014),(524,315820256189040086022676158314906763001990),(536,886441239347312065718925451362),(546,901257829322032526695904673803),(547,15705358435),(557,8671005660219421343883),(566,8707872128418411143297),(567,1053959972227219627),(570,132505983885488),(574,1139543211641249949),(578,1504246261309063238),(579,13652221056713162055778),(580,1504246261309063182),(581,1504246261309030414),(582,1504245711217672206),(598,108202698242195238399959087),(602,13577366650333038387277),(608,100615985537177),(616,123709286916241),(624,1139534415280079048),(639,1135043456143368222),(647,1139543212648243404),(653,1058442130840871051),(656,3416435),(658,1540279456911474758),(659,1540279456911474710),(660,1540279456911376406),(661,1540278906820018198),(662,1080963428250878096),(669,9335151511563212128460),(677,62476251402708055010567876863376916520),(680,1837521980254421017),(697,136903761952921),(702,9150634522432981614804),(703,70730646913613844503167147),(714,1837521980522823709),(716,255041945181199821217651351566),(719,3542193743102168596508),(733,1121520016233332893),(736,37480832969660159670714408),(738,58491143595836943550005854831098126368),(739,86871619936289),(740,594254744909323559267631226918),(741,100949106358957323512569887),(742,4665484103398464278813431497490446),(743,4722722293080878473238),(748,4464548965584940433470),(749,12987084341976316444704),(750,12987084341976316379168),(751,12987084341976047943712),(752,132505379938511),(754,136901614207129),(768,1085484072322023622),(779,9298086833846011830353),(780,72846488503903778604712080),(782,75264524664632913168072911),(790,139100771754162),(791,129205167079563),(793,297137346941367964621597106216),(804,57128644883333045166456966),(816,584378731421040985658298343599),(828,63140926257732844179407098236942032968),(829,916110691831119367050493263912),(834,9335169523212338495688),(858,8486322025807343861928),(874,112443752373287389384572978),(878,1080977169931051089),(879,76473708756678421285077164),(909,72845455256526777952116878),(921,76473708738656327737770163),(925,846779546564903046),(926,28455206974),(933,213856219643910),(934,8486466158039661658246),(935,216055242899462),(936,1053960524130312330),(937,218254266155014),(938,213308745809960),(939,1761334),(940,222652312666118),(941,224851335921670),(942,224853617901608),(943,129206576603334),(944,9298276032309361516649),(945,130307833077937),(946,3514655),(947,3547451),(948,17833685210871661313736710),(950,3350797),(951,3514641),(952,3547409),(954,716156463526002822),(955,9187577559522083471529),(956,3186971),(957,932341891634348167),(958,3383583),(962,1396148323769171990),(963,4722645723640808783886),(965,3318049),(966,216057524879400),(967,218256548134952),(968,220455571390504),(969,216059672625224),(970,28992077886),(971,229255959691314),(973,162179173138438),(974,4722803382616404246560),(976,3350827),(977,132506252378321),(979,3837386691974779158578),(980,38689426536200734379425806),(981,2744623),(982,87971601719435),(984,1630397080600928354),(985,17531416866987303042629638),(986,2039894),(987,963870386419859479),(988,1013431426556256402),(990,75264192569185943292158081),(991,3547447),(992,8560262142083443318919),(995,9150620989088540393569),(996,15101305032),(998,3099395317540793450536),(1003,218258695880776),(1004,3318099),(1005,222656742391880),(1006,224306009833544),(1007,826975985876267147094949167174),(1008,13208413748962376736809),(1009,100615985488010),(1011,14020520895449146466411),(1013,9335043388333549133969),(1014,123709823721632),(1017,3481935),(1018,3514703),(1020,119311374639250),(1022,3318109),(1024,3383639),(1026,3449175),(1028,3514711),(1029,4575211411229903487004),(1030,136355885244595),(1031,10551929453568162258970),(1036,34155991763778151360233489),(1037,4722762847470307696671),(1039,34155733486843123370377230),(1040,1000367381845491118793814278184),(1042,123705729622155),(1045,87421443301514),(1050,1103503417425625244),(1051,113643749955257344492765209),(1053,3481963),(1060,111227595520068409375907920),(1062,15906603213),(1064,824246153520504977),(1066,1013431426757615773),(1068,113643749973274491781316633),(1069,287231710084410253704163573798),(1074,5030631860632213190267166687445024),(1076,623996742093032377856596467912),(1078,716152614832693382),(1079,4280131072690821414986),(1080,3449191),(1083,36573880323514957748928556),(1085,563016480049315900),(1086,4722929496601989447742),(1087,37783396502006285545832488),(1088,12987016787981636993041),(1089,4169401060405654708286),(1090,3383667),(1091,15200693646216236204092),(1092,28186771518),(1093,1053958323832209555),(1094,576493741612089370),(1095,4612194984014522073136),(1097,1008893188419747873),(1098,8486186877131357364311),(1099,9298240006267967332527),(1103,83569393999959),(1104,936862532081139847),(1108,8670811988390866665606),(1111,7895909108658951888924),(1112,9298240005716868702286),(1113,120956950569102),(1118,4464548965584470523936),(1121,8634085150470546735193),(1122,7626810007715084128178996790558776),(1124,9298122867041077305433),(1126,6936682920978861400204),(1131,824246703410520199),(1132,9298167937122211668057),(1134,4126130632637048820143337672587791002293755931),(1135,153519073715405641344901922830),(1138,87421443227786),(1143,1085481872090595501),(1150,76171182140359338062487722),(1152,4722848401019082522671),(1153,1666400589724663858),(1154,1630361895893024810),(1155,8633913992245169733770),(1158,8634112124783807676454),(1161,8486430115490425069607),(1171,9150593984536695742522),(1175,8633913992243559088167),(1185,7896134288640320413774),(1189,76171219020328988810018988),(1194,113810125013131),(1196,1117015867252736089),(1197,123709554950301),(1211,138555110064257),(1213,95667176218673),(1214,12322934001327489499206),(1215,14832836817),(1216,113813011112078),(1217,1035945575999725773),(1218,716158662213771398),(1219,4746653367379271061052676632870959),(1220,596758434119240261596547211430),(1221,138548934877277),(1222,100949475365906288218857486),(1223,1058459725644046478),(1224,3449209),(1225,13892698251),(1226,119311441690777),(1228,316949224343182217754622492704),(1229,76473708761182573218447534),(1230,1085468127255675049),(1231,13872496542763753201752),(1232,9150670557278186627245),(1233,27717009470),(1234,1697889498870243350),(1235,4722645736836559159318),(1236,4722911482202137542712),(1237,1139544862318362829),(1238,4722803380417380991008),(1239,76473450479738993235148974),(1240,8855148803293056737310),(1241,3481959),(1242,4722848424659320815654),(1243,4464634545523806371902),(1244,134705946730703),(1245,15772385485),(1246,119311240405195),(1249,38689795660246588066226193),(1250,14362951819),(1251,116562259992721),(1252,3547423),(1253,61147003124512628533347499552801423432),(1254,111526358554691710335696904),(1255,1058448728514674830),(1256,91277699689437103546294314),(1257,16980467917),(1258,28723642430),(1260,114363101986887),(1262,10603716663),(1263,12215107647),(1264,11142315338119512449038),(1266,1013423728900579470),(1267,1013406134097330321),(1268,118209782210702),(1269,9298244509316563935374),(1270,14020088512500382261301),(1272,93469629595694),(1274,1135030265091539100),(1275,88521223381088),(1276,14832074848),(1277,1139543212648366288),(1278,15101296800),(1279,1139543212648317130),(1280,1013424278857834649),(1282,15772336267),(1284,139100771729565),(1285,118208238706841),(1286,113811198836895),(1287,123705729687699),(1288,139104597319868),(1289,55314591967526261657600136),(1290,3514721),(1291,1085491219751575712),(1292,3449143),(1293,3416379),(1294,8264992611671437213754),(1295,1720525),(1296,123709890896079),(1297,1139534415280070816),(1298,13652221056714102587612),(1299,1139534414675706009),(1300,139103322218696),(1301,102816619511959),(1302,14765646029),(1303,16980238541),(1304,3481903),(1305,127557308907632),(1306,9150670557827942711496),(1307,138554237534413),(1308,129758144512207),(1309,563016479780880440),(1310,4722803382616941117472),(1312,1859799),(1313,3383607),(1314,1396148323836420118),(1318,139104597278893),(1319,842273747646120104),(1320,4722830383871055749134),(1321,3547439),(1322,2810191),(1324,16980353224),(1325,4427475311459307946008),(1326,9150593984536427307062),(1327,2892119),(1328,3416445),(1329,113811198828694),(1330,1121528813467541680),(1331,213310893555784),(1333,188574029463602),(1334,14765645963),(1335,102261762416683),(1336,96218006151307),(1337,87971601670190),(1338,6862977020473640075402),(1339,87971601784979),(1341,26297235985448724523532298),(1342,8855450584058294812829),(1343,1058448728581857446),(1344,96217938968715),(1345,87420973473870),(1346,12215238719),(1347,100065155334207),(1349,113813077770374),(1351,100616052662419),(1352,16980386002),(1353,3383631),(1354,2892111),(1357,968388282987126926),(1358,16644964481),(1359,8301989706252201984112),(1360,2744607),(1361,138555109933185),(1362,6937411060435448559937603200712735),(1363,16644833409),(1364,100615985455246),(1365,1135037413930541228),(1366,74961702814824861019668632),(1367,8265069165717538734161),(1369,13208413754460270542886),(1370,13208332681418425950255),(1371,1053929181136314398),(1372,1053965465020031072),(1373,1139543212648317098),(1374,923325895078477964),(1375,1135039055613829232),(1376,134702658117778),(1378,132505715417264),(1379,916185040805901156987932467227),(1380,129206173802669),(1383,1040445877024571527),(1384,972895727079022663),(1385,1085497268072218825),(1386,3449203),(1387,1044962122311188519),(1388,6494024117452704669832),(1390,132502963200105),(1391,9298244509318241452204),(1392,76171219020309195453202601),(1393,66498742218955219549749388),(1394,623996742093032377854448730280),(1395,87421711753366),(1396,118208171581593),(1397,123709622509772),(1398,87421443268704),(1399,10671472673),(1400,128656954998922),(1401,13208413754460539248710),(1403,977399327176728715),(1404,1711436585998450748),(1405,316950433453469273120892747808),(1406,833263249520951440),(1407,932332543839166602),(1408,123709018054801),(1409,1013429227600077003),(1410,1630433364417462346),(1411,1053959974374490250),(1412,13356005721448725102666),(1413,93695551328666912121282582),(1414,1013430876397363357),(1415,316941969755201819257287737366),(1416,118211661627592),(1417,113813212414094),(1418,15772246094),(1419,14765711507),(1420,65289669010057027776749704),(1421,4722911475605067776056),(1422,123709622419609),(1423,118208171532426),(1424,968387732962533527),(1425,113810124980367),(1426,113808983597127),(1427,963886882651103374),(1428,12550873269),(1429,96217938993287),(1430,132502963167313),(1431,1139544862318485724),(1432,1139543211708489904),(1433,136904298930380),(1434,1053945129088696458),(1435,9298244509318241820880),(1436,96218677321870),(1437,1918659564040838266886),(1438,32340684347767820887670790),(1440,96217938935951),(1441,2040035),(1442,1859767),(1443,136351656902713),(1444,139102315430088),(1445,139103993348301),(1446,14430060691),(1447,1121528814205788361),(1448,16980263069),(1449,8633918499693624705162),(1451,139100906021032),(1452,14094557323),(1453,1139528917117911182),(1454,1139531663749259406),(1455,103915594293390),(1456,1139539913509298381),(1457,968361341327909006),(1458,8486322025257252348046),(1459,123708816728209),(1460,1139547061006074068),(1461,132505110683753),(1462,1085491220020134095),(1463,1139543211977146575),(1464,15772303567),(1465,13577312604388730871887),(1466,113810124955694),(1467,7453250304036706566283),(1468,14094147708),(1469,12617859130),(1470,123709890961608),(1471,12987052816778052313120),(1472,111225787599529898527817745),(1473,85770296074299),(1474,121510599164104),(1475,936862535503962271),(1476,968388282987135177),(1477,1013428127820030159),(1478,27918336062),(1479,38690090731581227435180057),(1480,129205167022126),(1481,114363102478471),(1482,1085496717913743495),(1483,123709823778849),(1484,15975159621249294188566),(1485,8486466158589753508040),(1487,13208413754460270772294),(1488,14362992779),(1489,129207784259659),(1490,8154411254464099434638),(1491,891425031574052344718489616454),(1492,101716571013289),(1493,11437373169657520209951),(1494,100949475365906288218857546),(1496,86441110967250403264249873),(1497,87971601694743),(1498,1802323),(1499,3039567),(1500,12322888955985366491143),(1501,13872496542763753201720),(1503,16980287676),(1504,9298240006267967611082),(1505,9298240006267967496396),(1506,12618009843415447429145),(1507,4464548963385447268384),(1509,188574029594706),(1510,9335169526511208620205),(1511,200666509836360),(1512,968361891486376071),(1514,129206509420686),(1515,4381495706021261461097490666356870),(1516,1013431426623340704),(1517,4612194984016132833342),(1519,76473745650166570851860680),(1520,1802315),(1521,1139547610761756872),(1522,14764630091),(1523,1139543212648267957),(1524,7627077366491404415415201427030088),(1525,111063292403859),(1526,25994783138088232987738118),(1527,1139547061006074073),(1528,113652604392412726822567977),(1529,14020088512500718198876),(1530,936862533691826311),(1531,132506990485703),(1532,132506990485680),(1533,1504253408134668358),(1534,123624987840968476690931730),(1535,130305953980587),(1536,1139547061006074067),(1537,116008611299462),(1538,1139514621117661341),(1539,132506923581645),(1540,12987070831177098764368),(1541,1630361895557636173),(1542,198465338834984),(1543,13651135599033750855730),(1544,15772385419),(1545,1139547061006073941),(1546,4482848325663525781442146834940040),(1547,103366643679391),(1548,9335106446426121814154),(1550,842273197890289810),(1551,102816552403090),(1552,1117015867454570701),(1553,13356005721448724906026),(1554,15772426445),(1555,1085491220019675289),(1556,123709018407072),(1557,8634040113378721489070),(1558,130304678666410),(1559,1085491220020125856),(1560,9298244509318174605513),(1561,1013430876934234265),(1562,8634067136076064604364),(1563,14832697501),(1564,14765604947),(1565,1540278906014392339),(1566,132505379938449),(1567,10551929453568162258958),(1569,101716906614956),(1570,1139539913106481325),(1571,1139547609687875765),(1572,38689205287875585987829785),(1573,576524530555174974),(1574,1612416766616059942),(1575,65288746528717261354746001),(1578,8892393620597372199057),(1579,15906521293),(1580,1053957225595887754),(1581,14027407560),(1582,842273747042107549),(1583,113810125070481),(1584,76169927396920719559073873),(1585,113810192195729),(1586,8486466160788843913416),(1588,129207180632271),(1590,932325396946477190),(1591,8670811983992216232071),(1592,1135039063265132751),(1593,1121523865061097589),(1596,13557629085),(1597,1666400588180938805),(1598,1121530463204868153),(1599,1040445877025063113),(1600,15772385487),(1601,93696067932079866765565974),(1602,12322934001327489499150),(1603,109415461452963107158966287),(1604,121510599155912),(1605,9298244509318241714379),(1606,76171514199766512648708300),(1608,1666452816795738162),(1609,7708187196958688130282974519984208),(1610,7261726632733512488302100442046562),(1611,14765695123),(1612,13355924648406880313355),(1614,1139547061341618381),(1615,130306356682952),(1616,792726998207307791),(1617,111225898316026437949849648),(1618,15101190349),(1619,136904298930378),(1620,139103321948277),(1621,9335174021313870815392),(1622,1139547610761887961),(1624,576493741612023834),(1625,14765727957),(1627,139102583742621),(1628,1121520016837714127),(1629,76473745654662473696542925),(1630,14362493003),(1631,12987016787981905813536),(1632,129205167079599),(1633,1116992771535577142),(1634,1842004685268148230),(1635,123709890822301),(1636,13429788193594314203180),(1637,12550840490),(1638,1049465718582927530),(1639,1040428282691068039),(1640,1085463728873414798),(1641,129205234262191),(1642,8892380109248801398926),(1644,87421443268750),(1645,932356186829086859),(1646,8486322025257252274310),(1647,1058470167984726155),(1648,1085463728604979342),(1649,123705729720462),(1650,1777877),(1651,936862535235526815),(1652,1499256),(1653,1013430876330262673),(1654,932341891634348177),(1655,109413622153383),(1656,87971601670160),(1657,1049465169229701254),(1659,1040428282691272873),(1660,1139543210836074669),(1661,66498447071048940081250442),(1662,1040448076048335047),(1663,1139537713546518727),(1665,96218677100583),(1666,113810125013127),(1667,16980263112),(1668,1896072624640639014),(1669,1666395640378646583),(1670,4280113056093288677446),(1671,14564344008),(1672,118211392823431),(1673,15975159617400802197518),(1674,896344759033901351275193958474),(1675,8265082710607321956496),(1676,118208171499662),(1677,1135011021960085660),(1678,1135011021960126620),(1679,98416425255046),(1680,13893189774),(1681,114852675792886373519163437),(1682,118208238706835),(1683,102816552444043),(1684,1396148323836420134),(1685,1135039063399309484),(1687,1058472919917772935),(1688,129207784562858),(1689,4722645732437975711782),(1692,8486322008206566809616),(1693,116009148244110),(1694,16980197533),(1695,121510397894802),(1696,117661905797266),(1697,14362951826),(1698,827020116169976890161529176111),(1699,963870386017198219),(1700,85768416796697),(1701,11585118260682304167978),(1702,1040445877024710791),(1703,1013428676904296593),(1704,1049465171377447046),(1705,1121528814205796553),(1706,129207784546474),(1707,927828394320977935),(1708,12322888959833724805134),(1709,74960116115567355374223382),(1710,111225898279992691517685777),(1711,11437373169657520111647),(1712,12617969311018801094687),(1713,123155906691105),(1714,106390195055573522660458525),(1715,1085496717980573866),(1716,1080994218401956011),(1717,113257281757265),(1718,13577731441903123890273),(1719,113260301246479),(1720,788217906391597191),(1721,788217906391621767),(1722,128656686006355),(1723,6936818044912748806290),(1724,842269349062525062),(1725,87421443252359),(1726,1139547061005811892),(1727,1139539913509036205),(1729,65289927079803932852248712),(1730,74962293182675219765354664),(1731,12281716825),(1732,6899915548466227757198),(1733,1139543212648112304),(1734,8633913987295756763182),(1735,1892406),(1737,139100771688618),(1738,126458199138375),(1739,968376735967305887),(1740,102816082665614),(1741,1013397337601654926),(1742,1085495068646342832),(1743,16107184225),(1744,9298240006267967250602),(1745,12483739711),(1747,1139544861244334261),(1748,1053955574516048010),(1749,70730093493259641514254474),(1750,62266099893245867210129542),(1751,8855364950236311781438),(1753,842273197957398674),(1754,7600878270131204579382),(1755,6936818044912748806295),(1756,1035927977034801206),(1759,9335151511563211866284),(1760,1139513522210095274),(1762,1053955572636999818),(1763,1053955573241077907),(1765,833262699832221838),(1766,69520835506141548071215146),(1767,623994626140594960057253593254),(1768,1058470170803527855),(1769,1053969871657287846),(1770,792729753027223687),(1771,788223404620783751),(1772,96768768532615),(1773,1085466478122492072),(1774,132503232192687),(1775,1139543212648104124),(1776,1085496717980590253),(1778,8633913992795529773222),(1780,13577348635934797389872),(1781,65289410570967669760229521),(1782,139100771664029),(1783,9298244509318174744777),(1784,1121528813870096557),(1785,1139547610761617589),(1786,1085491220020134100),(1787,1139544862318485692),(1788,9335151512112900833489),(1789,1139547610761887925),(1790,94909975052706117683920943),(1792,13355929156955920621615),(1793,9298244509318174343337),(1794,139104060145757),(1795,129206576603278),(1796,1013423729169260689),(1797,56221839838157080735432850),(1798,8633859946850014077069),(1799,1499222),(1800,761939),(1801,1117024664621293736),(1802,1117015863091470423),(1803,123709152665739),(1804,1121528814004609245),(1805,1080981022584717456),(1806,9298240006267967209642),(1807,4665464295148688608783003817214086),(1808,1085491218744606873),(1809,100616052662425),(1810,8892344068353730928655),(1811,9298280541963685331113),(1812,1013428127618302105),(1814,846779546028138630),(1815,1720413),(1816,15100805277),(1817,1013428127618662560),(1818,7600878300365559554063),(1819,1139545409590984885),(1820,113810192195723),(1821,1058469621383159953),(1822,1612347497450889254),(1823,15772278926),(1824,8855473083357954695207),(1825,8486430102296889712670),(1827,13557006432),(1828,103366643802285),(1829,100616522424462),(1830,38219077857660543034895253730585075744),(1831,1013428676904345745),(1832,1139534415280013472),(1833,70729023428980979902242951),(1834,198094285300995605387404460046),(1835,1085495067438088337),(1836,747786514375139103323181146126),(1837,11437526291494759424041),(1838,93694038682141518159069203),(1839,1819518574713471015),(1840,134705208270977),(1841,1121528814205796521),(1842,27717009467),(1844,37783101309046415067316241),(1845,316950431165883833704062992415),(1846,1824026575072108616),(1847,4722848424659589251114),(1848,62266099888730167451058198),(1849,1837537373954220104),(1850,7140022261010161706786314215194656),(1851,103366643851411),(1852,1396207697665654839),(1853,10847144907794660253719),(1854,15089702393262884872232),(1855,1842038771873669164),(1856,576493741612130330),(1857,114363102445583),(1858,1040445877024596103),(1859,96218006151313),(1860,1914089222441812010),(1861,38690090848697359949873208),(1862,114363101986955),(1863,17833574498879822037737478),(1864,1013428677307007121),(1865,1013428674152865937),(1866,1035951623716331725),(1867,1751930493697449994),(1868,1013429227197423769),(1869,9335137998015349260457),(1871,529893348768813499840763961478),(1872,38689795628726339617931296),(1873,8597218666330316988586),(1874,1932092624492609558),(1875,1139547060267384985),(1876,100949106403997718168084494),(1877,1121528813467697312),(1878,123709823328401),(1879,12618036865013211848726),(1880,14314948153214964662301),(1881,123709555343560),(1882,891425031574052344718489354278),(1883,1085489020795486384),(1884,132506252452049),(1885,66494720499940942124597262),(1887,87971600719887),(1888,9187564039926302974112),(1889,1121520016233693344),(1890,9187491980133442781341),(1891,9335174032310597722319),(1892,299598718729331563475295723530),(1893,1823983689688825871),(1894,1139543212648169648),(1895,1085491220019650705),(1897,1058470171139195019),(1899,129206173704365),(1900,139104060121269),(1901,86441110967250403264217105),(1902,8117288054694178070667),(1903,1085497268072161425),(1906,8892344074954157195424),(1907,1010267275345448851108805279782),(1908,1013430876397731993),(1909,1085495617529675945),(1910,1121520017038999712),(1911,65289705903524282327285908),(1912,12322785372643577421855),(1913,86441406191729420733243409),(1914,623994626214584604382704558251),(1915,1049431081818857606),(1916,1085494517682217105),(1917,1135009922515615900),(1918,96768164479022),(1919,6494001589552519897103),(1920,3288653839),(1922,108202661326189092844003375),(1925,932341341542989959),(1926,5756032695184325312527),(1927,1121528812259319953),(1928,788225053955334286),(1929,103366643605651),(1930,86440483764441098257408014),(1931,824254950418817166),(1932,28110587807869520008265734),(1933,1139543211641364653),(1934,113259361722383),(1935,9335137998015349203089),(1937,959354692097482892),(1938,55617266144289887205113992),(1939,1085481323140030609),(1940,103916399558813),(1941,19261292606),(1942,8006828268283533361292),(1943,9298244509318241558704),(1944,4722645723090717425678),(1945,4722848400468722704410),(1946,129208052473995),(1947,129207180583113),(1948,98967926169768),(1949,13208350699117684908079),(1950,83569393541151),(1951,6862837345655286128655),(1952,123705729720470),(1956,83565098557457),(1957,79172421165135),(1958,842273747041861766),(1959,130304208887976),(1962,139103322177744),(1964,100949475365900790123339790),(1965,139103322112160),(1967,842273747645841542),(1968,11585118260681968443421),(1969,15975362285431414972430),(1970,139103993340111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2517773 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b12239c7231869 0xfb423682530392 0xaa449c83451246 0x2a9c37182af154e) (w 0x86c185885a8393 0x10c78e42538e72 0xabc6598c3c868b 0x316a1f6c1c912fe)) (q (w 0x10cc1f680431a2e 0x37ec10741c98392 0x2a9c15482e905da 0x178c2c543ed855e) (w 0x1e8c0e444338392 0x11b4282843288db 0x22e408e89108867 0xa7414b839888db))) (q (q (w 0x145e2d38c34894f 0x10c0e482a915d6 0x155e2dc8c9c8a67 0xaa42ab850f0a65) (w 0xaa2299c1c919ca 0x159467280430a2e 0x32ea28bc1c90a66 0x145c15485b90866)) (q (w 0x2cba28bc1c90a66 0x145c4fd870d1452 0x14cc2ba84330552 0x13442f744338392) (w 0x2f2c292451783e2 0x16e44268cac8a67 0x18c54e856f07d2 0x18e21982a90392)))) (q (q (q (w 0x12140e4ca550a55 0x24440da89350252 0x110437386e30dca 0x10c2c5858d09ca) (w 0x27e42f484a1153a 0xabc15487111b3e 0x724244443380c6 0x1b9c03b81b508da)) (q (w 0x1b9449a8b270dc6 0x110470d81ef0942 0x10cc47585ed03e2 0x2a7403185e90086) (w 0xabc2d3858b09ca 0xaa42d3858d0552 0x393c72841c9855e 0x1b646d342af83e2))) (q (q (w 0xd1e09483468867 0x155e2de81eb0bd9 0x2a9a2afca171ca1 0x162a2b4c2a91522) (w 0x7242af84e50bce 0x18c7aa82a900c6 0xd142cc45818552 0x398476c870e8b07)) (q (w 0x24e22dfc0630552 0x1b9437189350b06 0x724176858391fe 0x17dc12945e385b2) (w 0x24ec371826f1272 0x2edc244425391fe 0x17d4220868d8d7e 0x1b141298abb0cc6))))) (q (q (q (q (w 0xa7c47f872d068a 0x178c10782e9054e 0x128426c82d90616 0x1b9c6a98bf91222) (w 0x296431f85bf1246 0x15a42c082a90b16 0x2bc2370c1c909ca 0xf041d280610502)) (q (w 0x1846d947058b1e 0x13642f1470d800e 0x2bc44fd8d8b0942 0x83c37389110e1a) (w 0x16fc370858f0e0a 0x162c52c863f0086 0x72427285690b02 0x2d9447f45818552))) (q (q (w 0x18402f81690396 0xaa42d7804308be 0x1c3c2c786e18dce 0x19fc39487230dc6) (w 0x162c52c863f0b02 0x18c15484e50ad2 0x19722c0c1c90d2e 0x17d434647279686)) (q (w 0x2aec362830b068a 0xa7c396892311fe 0x83c153870505d2 0x128426c89110bc6) (w 0x27ec6c585bf0dce 0x296431f80430cfe 0xaa455381c90b16 0x39522f1c58f0882)))) (q (q (q (w 0x128426c82d9068a 0x248c1378d5317f2 0x2a9c2c58a590e72 0x163c22082a90392) (w 0x1c32346c5e31276 0x83a382caa70dce 0x377447f473785da 0x1c143468bf90ee7)) (q (w 0x117c52c863f0b7e 0x2a9c2c585af0bc6 0x163c02182a90392 0x1b8c370870e8d1b) (w 0x178c34687290e46 0x162c52c863f0b1e 0x72434b80630552 0x1b9427b45e3954e))) (q (q (w 0x117c0038aa707ca 0x10c154867f0d12 0x83c386835a8d1b 0x2efc38783350dce) (w 0x1a341f486d70dc6 0x1bc434b804308be 0x18c33f86890d16 0xaa2346c2a9154e)) (q (w 0x1ef417c43418682 0xd6c0b4820f11fe 0x1c0798beb0522 0x1b9461a84f70e52) (w 0x10c371870f0dce 0x18c33f86f10d2e 0xd041f28d3d154e 0xbe6154868b0d12)))))) (q (q (q (q (q (w 0xf9417c86e508e5 0x2a9c021868d0682 0xbe6154867f0d12 0x248c1f8830b0f4d) (w 0x311c2fb8911126a 0x83c49c86e709de 0x190431b83e914b2 0x24ec17c86210c7e)) (q (w 0x72434586890cfe 0x178c1548aa70b02 0x296438189aa85f3 0xaa4553863f17c6) (w 0xd6e15386ac8683 0xaa42d786378e62 0x18de31b82a88d1b 0xb641748ed704a5))) (q (q (w 0x1b143738bf91222 0x18dc2c2835b0e5a 0xaa4553868d17c6 0x1c9c12946379246) (w 0x2fe436282d905da 0x16142d983c90e5a 0x1b9c488892314b2 0xaa42df8637041e)) (q (w 0xd1447f4253954e 0x128461e83ed0912 0x11043f986ab0d5a 0xf243608d3d10be) (w 0x1cac39886c50dae 0x1b9c488830b04a6 0xd042df89230c6e 0x7242c085e305f2)))) (q (q (q (w 0x160a129c2a9154e 0x128461e82d907da 0x1b5c0e486ab0d5a 0x244455382a90e56) (w 0xbe40e483410dce 0xb241d34345954e 0x13dc5938c2b01ea 0x1ab45a186e50cba)) (q (w 0x94c1a285850b56 0xaa42f182f90682 0x1382129caa70392 0x2c1a17cc63f0d46) (w 0xcd41e4858d0e1a 0x325c2778a110e1e 0x162c6fa86e70dae 0x1a2c33f82f90b4e))) (q (q (w 0xaa403185570086 0x1caa17cc1c904a6 0x169c6fa86d70b6a 0x72412980630552) (w 0xfac56b42f985f2 0x2d1c236852b069e 0x286440287391222 0x994650889c8683)) (q (w 0x20e43f886550912 0xabc2c086eb0682 0x72417c855f03de 0xd0612982a900c6) (w 0x1e4c4d9882f174d 0x1be4213844310be 0x3434299886f0d7a 0x27c21a2c5f707e2))))) (q (q (q (q (w 0x1dc10882650576 0x20ec6ac860d0ca6 0xf261f887f31366 0x201c29286f3127d) (w 0xfc42fb83450792 0x72417c85810d2e 0x24e45f08340868b 0x199c35186a7068a)) (q (w 0x1cac49a893b0bfa 0x13e428484ef165e 0x15a42f48df50942 0x18c0e482f90b4e) (w 0x3d52129c2530552 0x169c55342f989b6 0x13bc68343418552 0xd042f48df509aa))) (q (q (w 0x2a9c15480630392 0xd1637589388683 0x121c48883c98bee 0x272407d8521187e) (w 0x110424487f70fde 0x1424597893b0b1a 0x73412988eb1a0e 0x13542508341126a)) (q (w 0xaa4031855f0bce 0x3d5455381c90f46 0xd061548063154e 0xd0403e82f91139) (w 0x18c1548aa711d6 0x83a17cc2530392 0x31f46af43419b96 0x30f41c486a30dae)))) (q (q (q (w 0xe2609484a1007e 0x33cc1078c471ca5 0xe243588ecd0c82 0x24e449a821107e2) (w 0x1b945ae82d51222 0xbbc03b86e70dc6 0x23447f807d113a 0xaa403182f911d6)) (q (w 0x1ac21c4c1c904a6 0x296461e83ed8c7e 0x227417783890b56 0x23ac046807d11fe) (w 0xbe412981c90552 0x1b9423781688713 0x39842df870f0e52 0xbcc47f86e3041e))) (q (q (w 0x27ec34b82ef05e2 0x16ac1f4863f0d62 0x72417c85a70b5e 0x2fda0b4c2a900c6) (w 0x1c3c21f86e508e6 0x10c17a8afd04b6 0xfa431f86b113f6 0x72417c85af0b56)) (q (w 0x11be0b482a900c6 0x9bc46f818311a5 0xa7c5bd83890e72 0x23fc237868b06b6) (w 0x94c2d981e111d6 0x1ac416c89fb1276 0x16bc2d583e90c7e 0xaa42d381c905f2))))))) (q (q (q (q (q (q (w 0xb5c07d87b086b7 0x10640d787c10efe 0xd8c49c86e50bee 0x199c3de86e70dc6) (w 0xbb41748d53041e 0x24ec358816906b6 0xe24129804313f6 0x16bc2d583e90c7e)) (q (w 0x169c17c80630392 0xfc41a340438552 0x1b944888939126a 0x23ac17c86e70dc6) (w 0x128426c889d04a6 0x16ac0f083e90086 0x7242d385af0b66 0xbe2021c2a904a6))) (q (q (w 0x2f9424641698dce 0x1e0c40287f30a56 0x6be61f81290f02 0xfc40d781691221) (w 0xe2417c86e31272 0x1ed412988eb0086 0x171c49b416985f2 0x5ec0158e9e835f)) (q (w 0xec372826302fa 0x190437382f3070a 0x39841e2872e868f 0x11f40d78347041e) (w 0x5a40e68d6303c2 0xbe412981c900c6 0x83a0b4c0430552 0x1a8c3878433149a)))) (q (q (q (w 0x17a426784d517c6 0x7240318df50dae 0xaa417c81690086 0x24d475d85cc868f) (w 0xe143db81fb0786 0x13bc3738367068e 0x1cbc351858b0e1e 0x73436b86e317c6)) (q (w 0x128426784d509b6 0x5a42f485ed1bea 0x72403182a90086 0x10e1c482f904a6) (w 0x2f2031cdf90e1d 0x294448740438086 0x1e1a05ece591256 0x288c49b41698086))) (q (q (w 0x2f20e4c1cd0b8e 0x1cf439283a51462 0x27447f8afd0e1e 0x10c03b8a87015a) (w 0x1c8c3bb425385b2 0x1dda154c20f1166 0xcac10783e90dae 0x126c22c82a90012)) (q (w 0x1ac2154c6e51306 0x15fc107864104a6 0x1b9437382a9015a 0x325a154c67f0dc6) (w 0x28f217cc3e914b2 0x23fc0e68987113e 0x16441298cdd038e 0x1cbc6d189350522))))) (q (q (q (q (w 0xd9c19a83831652 0x18fc358870f05b2 0x1b9c021800905f2 0x1b8c372898316de) (w 0x94e15486d90cfe 0x72a148c0a31d19 0x94c054849d005a 0x2d3c5f142538522)) (q (w 0x2b5407d8a248523 0xaa60218889171a 0x1b9c52c89df0cfe 0xd1e37289830522) (w 0x1c941adc777041d 0x23740dc43638d16 0x1edc7268ad501f6 0x7fc0758889171a))) (q (q (w 0x15fc47f810b074a 0xbb412d80711ac6 0x1c1c004820f1e1e 0x10c53683630e5e) (w 0x19fc372898316de 0x1a2c47586e713be 0xd6a085c6b105b2 0x42e345810b0e46)) (q (w 0x5a21adc58501ed 0xd6e1ad849b00ee 0xd6c00484f716b1 0x1cbc3db81510392) (w 0xcb419b83350706 0xf3c08586d90e1e 0x23ac1a383e50c7e 0xa44345825313be)))) (q (q (q (w 0x1b8c37386e51306 0x10c3ce89368217 0x13246b184a10393 0x94e085801d099a) (w 0x24d42a483851171 0x24dc02189ad041e 0x358c2508a4d0dca 0xcd400e84cd0992)) (q (w 0x1644763872f00c6 0x2962129c10b04a6 0x5bc6a34291898a 0x1cba196c955038e) (w 0x2bbc0e443479d8e 0x132425f82f915fe 0x1b9c1598a850942 0x28c19641c9898a))) (q (q (w 0x3b1c03186e50392 0xd020e4c2910dce 0x1c1c395868b0d4e 0x2b47638063066a) (w 0x18c0e488fe80c7 0xaa20e4c291068e 0x18c5428ec7165e 0x1b9c0e48591068e)) (q (w 0x7262a489ac80c7 0x1b8c085806304a5 0x1afc56a888880c7 0x18e03189328217) (w 0xa4635089a31095 0xaa62a681190a4d 0x3c4217cc80913a9 0x2024295427d84fa)))))) (q (q (q (q (q (w 0xd0602189d4865b 0x6fa1a3c7971719 0x1fcc39e41bf811a 0xd8e26686ae86b7) (w 0xe0e7108cc7184d 0xde01b813b1425 0x1ac2061c0c31e59 0x134c06d43898c76)) (q (w 0x16440d543cf80de 0x145408644198752 0x82c10682f6821b 0x104e014841285ef) (w 0x221a219c83b0e79 0x11be33487411346 0x289a239c9a31021 0x10c528448783de))) (q (q (w 0x134e04e8e06899f 0x126c24e844d19f9 0x3d418e44e1938e 0x15a625d85dc8a67) (w 0x28a42bfc5771a9d 0x12bc2ef45819d5a 0x16d602189a28b07 0x30e22dfc5bd0bd9)) (q (w 0x2fcc48185c78b22 0x83436c8dbe8b9b 0x1ac4249861e8bc7 0xa1455d449385aa) (w 0x187c21584128c1b 0x18ec114838905aa 0x1ab46168ade8713 0xe0e0fa83828827)))) (q (q (q (w 0x26a231bc9b9165d 0x8e424e468d86e2 0x4940bf42398c3e 0x12220bfc1bb037a) (w 0x3bd420946a38882 0x29742cd8afa8827 0x233c490891f122e 0x1f242f646a79546)) (q (w 0x1b865cf89388d83 0x13c008826b1675 0x1d940dc81bb0732 0x1645c68a1b13aa) (w 0x15042a287dc8733 0x12ac25287dc8de7 0x12ae79581ba894b 0x384a37ccbd5120d))) (q (q (w 0x1b8c30f86a904ae 0x1d0c2cd879c8e07 0x140018b068e0b 0x1c3675289d48e0f) (w 0xecc43d472387e2 0x1c9e0f58e308e4b 0x21f239cc0431359 0x10b464447778d8e)) (q (w 0x16323bfc49b093a 0xd7c1d347818b4e 0x10c00e8b8c86bf 0x10ce21986568f07) (w 0x3a44756857f16f9 0x1e5e79e89368caf 0x18be31782891839 0x1e9615687291555))))) (q (q (q (q (w 0x1afa3d3cb990f29 0xc2c1cd47b18d8e 0x1026204861e8f6f 0x33da3a0c74113a9) (w 0x143c03147bb85da 0x1876340861c8a1f 0x13142f08a590c6d 0x1ef622b8ed28c6f)) (q (w 0x1f06003888b15e1 0x37aa01cc03902f1 0x29f426e47cb83e6 0x3b3412e89fa89bb) (w 0x3cc07781788f9f 0x15cc1c286e509ee 0x1f461f283e30082 0x1fb23e9c4571301))) (q (q (w 0x7d42f747d583d6 0x9444e745bd8b7a 0x197a128c28505a6 0x10ec5c242d39686) (w 0x5da3f6c17302ee 0x1a12062c179018a 0x1232342c5710aee 0x25fc75b47ef811a)) (q (w 0x1fde68488888fe3 0xc4c4ce8ddb05a1 0x42e2fb810a8627 0x149a401c4af111d) (w 0x2ae44ae480794d6 0x28f470885269027 0x3bb240bc889100a 0x209e6638b6703ee)))) (q (q (q (w 0x288a414c6691275 0x10c73848399956 0x744ea483d803a 0x213e752883f8086) (w 0x358a22ac4550cc5 0x214e0e681e11dba 0x1b7636e8aaf12c1 0x250242dc2850cbd)) (q (w 0x20a6021869b1052 0x3cc2245c4b30915 0x14a242ec1b113ba 0x3d6a42fc549023a) (w 0x139429248618992 0x24ec085893890df 0x3bac6ce410b8086 0x21f60bc820290eb))) (q (q (w 0x221e2d38aeb1be9 0x1a4244fc547133d 0xb2a348cd691b26 0x176a165c3e50dae) (w 0x151c2ef46d78a8e 0x21be1f8886e919f 0xe02320c6410d61 0xdfc1b2438199b2)) (q (w 0x72a46ac13b0456 0x2d440f048db9e26 0x23ac0e8889c91bb 0x5643cb41d191a6) (w 0x237e1408d668f2f 0x32723a1c7431ac9 0x16941bb45af8b5e 0x8b6179822c9213)))))))) (q (q (q (q (q (q (q (w 0x15a2485c3d513a1 0x16478a45698e92 0x160e3a4858280b3 0x2132065c7470195) (w 0x1cfc42c447b88f6 0x21660038dc4909b 0x28da32bc1f90cad 0x7448649159696)) (q (w 0x255e3a38998921b 0x1a123e3c0430f8d 0x1a4434746858af2 0x1a464bb88c48d1f) (w 0xfea462c73f15f5 0xf5c0bf43fb87ca 0xe26176838882ff 0x18ba1ebc3e509b9))) (q (q (w 0x7408544dd800e 0x35e0f980d68217 0x1722317c0431ab5 0x27424d45c9803a) (w 0x1bc406549778996 0x1d163a28e8a8197 0x1ea2486c0431219 0x1cfc3bb43d587aa)) (q (w 0x1d263a48ea08e7f 0xf5a1fdc4d907f5 0x10c6e643d787ce 0x18be00e862e8eef) (w 0x1a4a15cc2850571 0x151c4ab47a9855a 0x261e1de820e92af 0x12224cbc1291d5d)))) (q (q (q (w 0x327c24d499997c2 0xec4691499f9302 0x221e27788869357 0xb924dcc44102a9) (w 0x1aca172c78f0f5e 0x1c14457478f8c86 0x3d623d7c9ad1192 0x204c3fb435b86b6)) (q (w 0x318451e47f792ba 0x97c1c348af935a 0xaae15581aa9193 0x26fe6428a95197d) (w 0x270600280070161 0x360a0a7c133029d 0x10c23949d1932a 0x275609980f688e7))) (q (q (w 0x235a4ebc3f10a49 0x1dc1ea49db83d2 0x19944cf88ff04ca 0x113c1f3865d1ba2) (w 0x2a3c54181c6933f 0xdcc1e849dd88fe 0x17a21b9c5530ab6 0x2c2a1e8ca350ac6)) (q (w 0x72c4888b470222 0x336a2a9c01d13d2 0x34640048459028a 0x22e42a489351a22) (w 0x1e74469859103ce 0x7402189ad0e0a 0x51653181cd015a 0x156e5958cd90011))))) (q (q (q (q (w 0x51647f84a10289 0x1d0a2b1c5ad0b15 0x24d42a4885f14be 0x2fd41f580091a32) (w 0x341c4a0814519ce 0x2b415981cd14c6 0x277c2b188d293bf 0x158e1f289371172)) (q (w 0x13bc49a82f91789 0x74021856309ca 0x72a17cc9371172 0x13da2b1c0ad17ea) (w 0x1f8c0a4891105f2 0x2b469d800914c6 0x80c0a28b7885f3 0x33c2c58a21126e))) (q (q (w 0x28342ad8bf51bb2 0x51605682b314c6 0x33e0678a210405 0x10c49b8549102d) (w 0x22e40e68111003a 0x298c68c89350ab6 0x5145068009015a 0x3bec5fb82fc93bf)) (q (w 0x277c2d381f10f92 0x6843d280cf19ce 0xb5446d858b04f6 0x156c50682d7120e) (w 0x240788b71015a 0x33ba067c14514c6 0x288477d8ce70416 0x162c4ef81a10b4e)))) (q (q (q (w 0xd7450680ad11b6 0x514531800901e2 0xc2c3d342fd819e 0x298c088801d0086) (w 0x84417e89231222 0x514004835d019e 0x14ec4478940819f 0x43c2648509127a)) (q (w 0xb642c2893b05f2 0x376411f8b1317aa 0x74531855b005a 0x34ec00485630942) (w 0x2b44c980cf015a 0x2772067c0ad038e 0x1c0a0a2cd63039a 0x23ca11fc65b058e))) (q (q (w 0x27c217cc9190252 0x24da17ec2110436 0x35ac49e41df83be 0x156e176864086bb) (w 0x121624284630fbd 0x14946b08db505f1 0xbe62928e430a4e 0x176c2ef84a91ce5)) (q (w 0x4ac0918b3a8953 0xbac107456386de 0x15fc3e442e785ce 0xfac29246419d5a) (w 0x11be363846e8a4b 0x209a2cfc46b0b3d 0x3222381c5bb09ae 0x38247488ead0afe)))))) (q (q (q (q (q (w 0x1e9e07e81a68f4b 0x132c26884db07ad 0xf5e5b38e3315d6 0x16623efc11b1d65) (w 0x24fa2ccc07f05be 0x10c49e89391946 0x1cf43f9848c904f 0x277e1f88af293bb)) (q (w 0xcde0bd833702e9 0x3a6a4f1c26f1961 0x1bac08549e985da 0xe8417f8c450d8a) (w 0x29341e08731054a 0x6c30349ef8b4e 0x22741ab8b808037 0x7a445549f3927a))) (q (q (w 0x2141ea4a0391c2 0x48c72e408584da 0x290c6418526940f 0x11a43284a139002) (w 0x90c304446988c2 0xf9c30e4a1b849a 0xfa42f083ec8c3b 0x10a44e686a087db)) (q (w 0x36e448d4427884e 0x27362a389ac8853 0xfa2485c26f1215 0x1e52511cc691e6e) (w 0x289e00e8a258086 0x1232514ccc71619 0x1f3c17a4a378fea 0x36544ee4a3f9d9a)))) (q (q (q (w 0x9e24eec01d0086 0xdec10742798f3e 0x290e2d481ce8f3f 0xfc44ee8ba31219) (w 0x291e2ff85fb0a32 0x9bc49187c1183d 0xcfc22086651276 0xf5413285ff0bf6)) (q (w 0x28ca524c2b30086 0x23aa519c6210c46 0x7c441e88b9022e 0x24dc71981cd03f2) (w 0x1284159835d06ae 0x14fc2e980789497 0x1cfc36385910df6 0x199c5258abb1282))) (q (q (w 0x3cec49d865f1aaa 0x292424484a11466 0x291c49a86e5127e 0x294413282d90bf6) (w 0x26cc3f9893307aa 0x744d1886b0e7a 0x1e610d85ff0086 0x24e43728b630aa5)) (q (w 0x1dc6b78f1d0dd2 0x1efc376891100f2 0x10c37489390f2a 0x4e42a945d3803a) (w 0x1ba449c86e50396 0x24da2a9ca270f7e 0x164429f8aeb147a 0x162c22684950a7a))))) (q (q (q (q (w 0x34940e68b4d09ea 0x154c0518a83163e 0x154e23f801d0086 0x2cf44ca899f1275) (w 0xd9c5a3836b018a 0x396c1a8834b024a 0xbfc68f80ed015e 0xe9c002800701ba)) (q (w 0xf543df8265183e 0x290400e80430f2a 0x86c15986e5127e 0x1bb448886e91272) (w 0xd424cfc07711d6 0x9b46948e5b1d92 0xf5452887bf0526 0x10c491830b0f2a))) (q (q (w 0x1e2519c21b003a 0x23ac03b8a33133e 0x1ba449c86ed1222 0x3cea4cfc6e5127e) (w 0x133449e4a338c46 0x3cec1f58623093a 0x24fc00e8043136a 0x1ba449c821b0dca)) (q (w 0x24ea523c6ed1222 0x2c12523ca471c7e 0x188424f86ad0882 0x24342fb8f3b07d6) (w 0xb641ab8d311276 0x1ec1ea8a5104ca 0x26cc41d8a47113a 0x290400e80430e7a)))) (q (q (q (w 0x244437489390436 0x267e4cf88eb0dda 0x24e44cf8d6f00f1 0x1e637689110dd2) (w 0x1e603c85530ba5 0x3d222a9c2611ded 0x38fa2e9c89d0706 0x290661f899f80ee)) (q (w 0x4ec45c81af0391 0x24dc0d88043003a 0x10c3cb81c8948f 0x1a645f188268393) (w 0x194430489410cce 0xc42fb82111612 0x22e411b80351272 0x212c4d9883b0392))) (q (q (w 0x10c00e89a30e7a 0x24f452389370882 0x115c49d41c98132 0x133426384cb0392) (w 0x2c4c24f849d0942 0x19420e4c0090132 0x26cc41d860716d6 0x8de02185f70e7a)) (q (w 0x110411b8e071275 0x26449c84cd1726 0x2647034237803a 0x5e40eb879e948f) (w 0x2d2432e850b0d0e 0x22e41f48c711446 0x132c24789371892 0x10c4c78a470942))))))) (q (q (q (q (q (q (w 0x8dc04c85fb126a 0x103c2018023005a 0x2e7c674402387d6 0x24ec2fb873d1366) (w 0x24e411b893d0046 0x740e483eb081e 0x8e49a80090086 0x23ac0e4c1471a09)) (q (w 0x912011c0090046 0x26b20ebc93d06ae 0x132449b81451b0e 0x8de2508043003a) (w 0x8dc1ab86e7104d 0x268c4258b930942 0x23fa11bc043003a 0x1bac11b8245863e))) (q (q (w 0x9bc1e48432846f 0x7422080431246 0x2411b82451276 0x240558e3e846f) (w 0x2d140e94245846e 0x350a11bc237048a 0x1b3c4fc424588ae 0x14744da85db042a)) (q (w 0x268c40887870a46 0x8562c884eb0086 0x51418fc5a903a1 0x1ec00e88eb042a) (w 0x9c42c581c911d6 0x42c73784e504d2 0x350c17f84410d86 0x2e34290889d166a)))) (q (q (q (w 0x1bac49c85f70086 0x8dc00e88ff0012 0x91449d89350046 0x24e465e8e6e8047) (w 0x8c478582650dd6 0x24122893b0046 0x5d2011c043003a 0x204c68a41458a0a)) (q (w 0x8a10ac96112be 0x255a11bc003000a 0x233c4ae43c98d8e 0x149a201c95312d6) (w 0x1bb411b451d9012 0x1e7e01288a08d0f 0x24f2450c37b1e49 0x233e49b889d1102))) (q (q (w 0x2dc20a2c50b0289 0xba4168498f81e6 0x1b024d6c23104f6 0x346c669457f8afe) (w 0x82c2964a479982 0x10f4130864a8a5b 0x23f647e865e84c3 0x29262f78e990bd9)) (q (w 0x292e4a081d71275 0x2a3a44ac89512b9 0x7c47434a5183d6 0x295e0f78e2294ab) (w 0xf5a534c5530e1d 0x151c3a143d783ee 0x1dae3a7876a8e87 0x29ae71087c9184d))))) (q (q (q (q (w 0x3aac2d28ec10f91 0x74e3de81d28b4b 0x1cf43c3883b190d 0x29f677285ee94f3) (w 0x2a161f885470a51 0x28fe51f8cf906a5 0x18ec11482ed0925 0x2a1e1b8834e8927)) (q (w 0x2cba544c61b1bc1 0x1dfc2f84a8d9662 0x2a566c58dde8eff 0x32a167c265059d) (w 0x1272119c2310466 0x2a5e35882d5005e 0x184635686110cbd 0x2c6a352c6a51d45))) (q (q (w 0x213a54cc01d0086 0x11045634a9d8a9a 0x16cc272858d1547 0x1f9c1d24aa796a2) (w 0x194c22082650b1a 0x1b0a3f3c6691612 0x1d2c3eb830709d2 0x19f42e088411086)) (q (w 0x5414d824b0d32 0xb14699842100a2 0x26cc3ca8a531c7a 0x11945c685210e7a) (w 0x2be2162c5f70866 0x26da183c1950326 0x9bc7354465803a 0xc2c5da834689d3)))) (q (q (q (w 0x22ac03e894c8f2b 0x21065f58d428faf 0x3cfa3a3c7470bbd 0x3c340dc87870306) (w 0x45c45c47878f0e 0x26de264849a9087 0xe8a557c5a717cd 0xb244c04ab185fe)) (q (w 0x3d6255ccd3108ae 0x12cc2cc4ac380fa 0x2b1604d81ca8b33 0x332c1288d99041d) (w 0x4b45834ac7850a 0x24ec237893c9597 0x15e42bf4acd9282 0x73c0e68a6a8aff))) (q (q (w 0x12845f84ad783c2 0x2c742a585eb8bd6 0x309438e85910b3a 0x24fc56686c715f2) (w 0x244437689350afe 0x26444258879060a 0x22244d1888d1d02 0x73400e8ad7127a)) (q (w 0x25041d988eb0306 0x7840e781d10b02 0x5f22a5c04311a6 0x97e130864b04be) (w 0x986021808d0955 0xa42255c54b1245 0xa041d242918086 0x1676370893c8a97)))))) (q (q (q (q (q (w 0x2dda081c2e90205 0x1fc48940918122 0x10c2ef46e19a72 0x176e02185da8bbf) (w 0x1c0237fc0430dfd 0x10c37d47018086 0x1bf602186fc8df7 0x1a6a34fc0430d3d)) (q (w 0x10c390469b8086 0x1a76021869c8e43 0x177238ec0430e39 0x10c38f45dd8086) (w 0x1a8602186a08e3f 0x28f2489c043161d 0x10c4d349a38086 0x28f60218b8e934f))) (q (q (w 0x26a240dc0431035 0x10c5f449a98086 0x2226021888895af 0x1cf256dc0431719) (w 0x10c1cd473d8086 0x6e602181b88737 0x26d2579c0431cc9 0x10c62549b58086)) (q (w 0x2bee0218d5c95eb 0x20da3cec0430f39 0x10c44648378086 0x24060218900911b) (w 0x34ca57ec0431cdd 0x10c33c4aff8086 0x173e02185ce8cf3 0x1712582c0431961)))) (q (q (q (w 0x10c73a45c58086 0x2c360218e809617 0x19a4e1c0431385 0x10c1ea40678086) (w 0x172602185c887ab 0x1eda05ec0430179 0x10c1cc47b78086 0x1c8e02187228733)) (q (w 0x1b5a219c0430865 0x10c40b46d78086 0x2176021885c902f 0x1eba386c0430e19) (w 0x10c3fb47af8086 0x22be02188ae8fef 0xd6a1a3c043068d 0x10c4d5435b8086))) (q (q (w 0x2c3e0218f329357 0x12a2346c0430d19 0x10c21344a98086 0x2160218084884f) (w 0x100a4f1c04313c5 0x10c11344038086 0x29e60218a78844f 0xb124e6c0431399)) (q (w 0x10c27442c58086 0x1e56021879489d3 0xd82021c0430f0d 0x7cc55e436192f6) (w 0x25ee1048ae08f0f 0x2af619f8d97183d 0x216c4fc86670e41 0x16442fd8441044e))))) (q (q (q (q (w 0x227458b86e90b1e 0x73400e85b510f2 0x72c04d80771a4a 0x2af41d283a90286) (w 0x332c19f83a70a66 0x2af40a18a631266 0xa1449d42279276 0x36ac55e4227844e)) (q (w 0x2af427a82270c9a 0x204446742278eae 0x5746934abd8b6a 0x12c43ce415d844e) (w 0x2841438cdc844f 0x89c49942878006 0x1cbc3448e36844f 0x17dc74446898e62))) (q (q (w 0x251c4a4872f8e7a 0x188c71e4ae1803a 0x24ac79d890e9637 0xc2c085490f925a) (w 0x2612593c911125b 0x3cec4884b2f97a2 0x2c3a59fc9391276 0x199c38e4b498616)) (q (w 0x2d3e2cd87249697 0x2d1a5aac7ad0011 0x167c38e4b5983de 0x2b8a2cfc6c715f2) (w 0x33ea23cc3e908f2 0x15742888d470186 0x338c0e2847907ce 0x7ac2d487d50bde)))) (q (q (q (w 0x157640885de8187 0x14561f385150fd9 0xe1a1e5c2a70795 0x7dc74947ed866a) (w 0x2d76389879c95c7 0xbc34984710931 0xb542668e5706c6 0xbc444e402f813e)) (q (w 0x1e7425084b10d66 0x296403189370c7e 0x7434585910b4e 0x14fc2ed893686c7) (w 0x20442c885a706c6 0x31521b1c01d0b6a 0x77c1b1447189b2 0x1a2c52c863f08e2))) (q (q (w 0x248a1b1c5b30b4e 0x1b142fd8abb125a 0x3c6c5268df10542 0xd8e34583630e62) (w 0x248c18589011275 0x17ec5e6899b11fe 0xd8c1a983c10752 0x240466688fe88e3)) (q (w 0xa841d4830b1276 0xa9c34584710d5a 0xf04491836306a6 0x197a496c36306a6) (w 0x1a2c35682a10c1e 0xd4c153892d08e2 0x1ec267435386c6 0x82413d86b486c7))))))))) (q (q (q (q (q (q (q (q (w 0x183e33b872088e3 0xd361a68e7b0695 0x19de178806d01b5 0x2cba345c5470e89) (w 0x352449b46b59a4a 0x169c0ef492d9172 0x2cbe2d381e0949b 0xd8424586050689)) (q (w 0xd041488a530fea 0x1a5c1ab801d144a 0xd1644e84b311fe 0x2a0c04a8b4100ee) (w 0x11043318dd296c7 0x1a7c24482650cce 0x212c3fa86210582 0x16d41a0829114a6))) (q (q (w 0x24442678939144a 0x9c0148077003a 0x2d0447f869706ae 0x2a0c04a889d0966) (w 0x193c15e402996c6 0xb0434f84890cce 0xd04529884b0fea 0xd5c00e8a250b6a)) (q (w 0x227425988ff0d2e 0x2402f805d011e 0x1dc5418b410052 0x16444df89f88053) (w 0x193e54888dc857b 0x2b5a03ac0750379 0x247c7368cc31062 0x26fe12b820e91bb)))) (q (q (q (w 0xe8c0d583310621 0xc6e197831a8623 0xb5a52fca5f0e8d 0x2512541c0a7046a) (w 0xb3446d4b639286 0x244c38b65874a 0x1bac11482351a4e 0x24cc15e893c930f)) (q (w 0xbb42c784410b16 0x3d40e281cd16ae 0x1c441d28cc11a3e 0x2b403b82851a4e) (w 0xa144e78a830012 0x261c3758d2714fe 0x29fe0538d78857b 0x391a541c0ad1265))) (q (q (w 0x12cc24489cd0882 0x1cf43f9889d127a 0xe241074b6b803a 0x18b40e68a8316d6) (w 0x2bc456580f51b8e 0x1dc056809b127e 0x1bac49a8d270e22 0x1ae42924a838bfa)) (q (w 0x18bc6e9854d106e 0x23944df8b471172 0x22240888991100a 0x1b8c69383bd0396) (w 0x261c15e86eb003a 0x149446d8b068a4b 0x1b8c15e8a831a4e 0x1b8c49f86eb126a))))) (q (q (q (q (w 0x16ac27082028a4b 0x336407988b31522 0x384a402c1c70396 0x103c30f86a904ba) (w 0xf0c402425d9a9a 0x9746bc81cb1c5a 0x2a0c16b82d50a4a 0x1b8c4c382bd0bfa)) (q (w 0xcb41a0425d91fe 0xcb62998af0857b 0x1bac1d18acb062e 0x28406782d1050a) (w 0x28416483a48143 0x7140d0858a8143 0x307c1e6853301e2 0x9743758ccb074e))) (q (q (w 0x2bb45a345258142 0x188479486fd1316 0x1b1c6e78e031322 0x2504566888910f6) (w 0x24fc00e8a7f0752 0xa1416486eb0dc6 0x28612e80a10a4a 0xb341148ccb041d)) (q (w 0x34ec58340a18142 0x164407c858b1982 0xcbc4a0893f10f6 0x3e6067801d0752) (w 0x9442fe83891579 0x7a40f3820f12b2 0x73407c83cd19c6 0x3e600e80cf038e)))) (q (q (q (w 0x158a166cacd127d 0x2d94004452580a2 0x171448b4563846a 0x16d450c881106a2) (w 0x7bc0f682ff1112 0xe7c08881cd03ce 0xa0c5408a711a8e 0x7449a82110ac6)) (q (w 0x244455889a6873f 0xa0c00e8381168e 0xe7c0e5811105ae 0x97405080cf01f2) (w 0x28647f86eb0dc6 0x1cba07ccb831281 0x235c004425d8cd2 0xe7e22f89f48703))) (q (q (w 0x2fca1b1c2df06c5 0x3cc59145638b22 0x20de6368d62900b 0x1a7a459c067126d) (w 0x740b448db8942 0x23965d285e882d3 0x261e29c80f30045 0x6a24dfc5a91491)) (q (w 0x11646a0405b80b6 0x261e29c80f3130e 0x1bba15ec01d0579 0x113477449f5930e) (w 0x10a524c4990b0a 0x23ac18e88ff1df6 0x7d410582570a76 0x17b4325824f039a)))))) (q (q (q (q (q (w 0x288474c84cb0992 0x2b3c5898dd30986 0x544088801d13ea 0x940168bd50056) (w 0x27d64c380f302ae 0x16d442588291279 0x5bc387862117be 0x132425e85ed0a12)) (q (w 0x12842618a21021e 0x744fa85791492 0x940168bd502a2 0x130e4c380f302ae) (w 0x33ec77d804311d5 0x1c3c146816f063a 0x5440888b3f0c42 0x222443881570006))) (q (q (w 0xa346c489068087 0x1aa43bd49f58e1e 0x358c02188ff13ea 0x94015800302a2) (w 0x11fc00e806302ae 0x5442b9849f0b0a 0x138c2858bd5049e 0x130c3cf84f707ca)) (q (w 0x55c01680251626 0x191a021c98701e6 0x138e00189f504ae 0xaac0f0898b0bb9) (w 0x5be387828d02de 0x3c4b78e411c79 0x5f40e681f31052 0x1884323890f070a)))) (q (q (q (w 0x138c47f8b5302de 0x212c43880fb042a 0x222456d8765142a 0x13345ef83410b6a) (w 0x93c1f2850b0086 0xc088801d09ee 0x130c5ea801f0056 0x1614220879f0942)) (q (w 0x2c4c0a88573093e 0x3cc0ab802d004a 0x23644bc400f930e 0x24dc4e6893e8087) (w 0x3e4491416f803a 0x12840b7893481f3 0x3cc0ab879f049f 0x130c6b1800f130e))) (q (q (w 0x151c52f8526851b 0x852271c97112be 0x24fc0d583c30a8e 0xd9c522892703c2) (w 0x297449a81cd02fa 0xc2c60f8864842b 0x2bf42fb82650d86 0x297410a84e30806)) (q (w 0x1efc56a80fb0a4e 0x222456d88111012 0x142c2da8341144a 0xa3426689c70a0a) (w 0x1394088801d001e 0x2f5400f8151126a 0x11043cf84a10986 0x94016849f0b0a))))) (q (q (q (q (w 0x3e4c380f302ae 0x224a00fc6e3049d 0x73412f84cd19f6 0x13dc282850b003e) (w 0x3c6e986e3086a 0x1e7c24f8b130b0a 0x2f54015800302a2 0x3cc0ab8025005a)) (q (w 0x3e29c84c3130e 0x7e0e6805b03c1 0x16e277810f11c9 0x1d8c296872b02cd) (w 0x38fc015877b120e 0x30cc0f581531a8e 0x142426484cb0bda 0x2b408785070a0a))) (q (q (w 0x5460798b8b001e 0x55e00781c11c7d 0x16d4425853b1495 0x132426584a102ae) (w 0x43c2838509097a 0x17b400e815111fe 0x54608785050a0e 0x54c0f78a011851)) (q (w 0x70402d415781e6 0x3c29885370be2 0x1fe4472416782a2 0x59c0ab80a9005a) (w 0x5460a8800f01e6 0x52c0798d3f0bd1 0x3cc3fc800f02a2 0x55e00781510296)))) (q (q (q (w 0x59e45c8a9d127d 0x43c2838a6d0011 0x3cc0a8814702ae 0x20042ae4151801e) (w 0x5460a8893682af 0x3a0abc4a102ad 0x55c3cf41c19642 0x24d40a98549178a)) (q (w 0x139445c89110382 0x5460a8898701e6 0x54407981351515 0xb7c4854151801e) (w 0x228c4ae892912c2 0x1e74529891712be 0x5446904157944a 0x29c20a8c00f100a))) (q (q (w 0x2bbc0a841c183ce 0x3c60180a902a3 0x3c0518150842b 0x1b84689400f842a) (w 0x3ac20a8caff144a 0x614480874b0756 0x8645a4830b030e 0x47454341858426)) (q (w 0x8564bd8ae4830f 0x1a2127c6c71775 0x1d9405f81bb032e 0x1f743b683410ede) (w 0x140434f866d0cd6 0x32034c2df084e 0x30400b80df0ed6 0x57c16181bd0376))))))) (q (q (q (q (q (q (w 0x215c52989c90ee2 0xb7c44085dd00d2 0x29aa006c3d908e6 0x26cc39e401783de) (w 0x2fe5fb8a3480d3 0x3a1a060c5ab17bd 0x261c5b8415f83d2 0x6f63fa883e832f)) (q (w 0x97e11883c71151 0x10ca146c3bb1ced 0xb7e326801d088e 0xd0642889db1309) (w 0x1b0a1d5cc3d0d5d 0xe821ecc60715a2 0x16a42f942b18562 0x109e04a81ca8807))) (q (q (w 0x2a4c2ae44738292 0x115c5ad44c38912 0x273c128823c8997 0x406278810084a3) (w 0x22e444e81d511d5 0x102c40d893483ab 0x21446d6440b87d6 0x138e0a08007000a)) (q (w 0x1bea280c6e91269 0x14163148607083e 0x254a283cbff16d1 0x1a43044531912a) (w 0x151c3a34069803a 0x15763b2883e8a6f 0x23122d5c01d0b69 0x1ce22cdc59b0766)))) (q (q (q (w 0xbb435845b5803a 0x30fc03b8ac68c53 0x83c5278dc08c8f 0x6f60de8ef08d3f) (w 0x269a2a5c3bf0a95 0x120439c46e1803a 0x1c12386c01d0e1a 0xd242954705803a)) (q (w 0x25ba1a4c01d136a 0x13cc1f447398bee 0x1d1e61b858b1376 0x61a3b1c01d1345) (w 0x43a0c3c01d0436 0x43e2f885ed0b6e 0x17ba2dbc1f5137d 0xb0a2dcce330b72))) (q (q (w 0x7416042c3803a 0xafe00e82be8583 0xd3a0ddc01d0375 0x741a5434f803a) (w 0xd4600e83508697 0x28f23b5c01d1475 0x744d4476d803a 0x1dc600e88828edf)) (q (w 0x1cf23bdc01d1111 0x740dc473d803a 0x1e7e00e8bb08373 0x26d23fcc01d17b5) (w 0x7457a4801803a 0x1e7600e879c900b 0x21ea414c01d1ca9 0x747344851803a))))) (q (q (q (q (w 0x219600e8bc690af 0x223a43dc01d1179 0x7457e4881803a 0x222600e8afe9107) (w 0x270a3a2c01d0e89 0x743a4488f803a 0x224e00e8dae8e93 0x176244ac01d1db5)) (q (w 0x7439f45d9803a 0x1c8e00e87228e7f 0x1d02219c01d0865 0x7440b4741803a) (w 0x1ebe00e87ae902f 0x22ba3fbc01d0fed 0x741a348a3803a 0xd6e00e835a868f))) (q (q (w 0x1a32454c01d1425 0x74503468d803a 0xa4600e8290915f 0x200a45ec01d14f1) (w 0x741624803803a 0x98600e8260858b 0xd823cac01d0f29 0x744e64361803a)) (q (w 0x239600e8acc91b3 0x542237c01d08dd 0x745a74151803a 0x1a2e00e868a920f) (w 0x972113c01d044d 0x74392425d803a 0x55e00e81568e4b 0x1cba0dfc01d037d)))) (q (q (q (w 0x74166472f803a 0xd3600e834c859b 0x1d2487c01d16b9 0x35fc15c401d803a) (w 0xae6544810280eb 0x23ac49b807b0019 0x162006c89d1276 0x157649188d30aba)) (q (w 0x7420eec45903b9 0x383a2e9cd630ba6 0x12ec49b41dd83ba 0x24f447f889d001a) (w 0x248c5868910801b 0x7443d281ce924f 0x264a3d2c1cd03c2 0x4a448840a5814a))) (q (q (w 0x245c2b4889892a7 0x12c0064569923a 0x12e250879c801b 0x28c0038003106d) (w 0x2e2c2f748379326 0x2e8441b831f0b12 0x28c0498459039a 0x1ee4536431f9326)) (q (w 0x2e2422c858f000e 0x116453687c91442 0x128460f81568f73 0x24c0038601092e) (w 0x17ec3de84ef00ba 0x11642c685910dd2 0x23fc4c9831f0f72 0x320abc1dd014a)))))) (q (q (q (q (q (w 0xc7c4c980a30126 0x2942fd87bd0f72 0x2f416c8474801b 0x3460f8a2714a6) (w 0x1ef40ab83ff07d2 0x1c2c686e90bf6 0x1dc05288ff03ba 0x13bc22c899300ba)) (q (w 0x5a2006c4590b1e 0x346a140938252 0x23ea006c459000e 0x29647888cb0e0a) (w 0x130a05ec30d06a1 0x26cc39e407f80fe 0x2fec37941579c7a 0x776091851f17fa))) (q (q (w 0x1b8441f86b90a39 0xc7e1b8811d0d1a 0xdc620e84671e31 0x20fa22cc70d02d1) (w 0x2b0c44e44759012 0x130e49c893d11d6 0xb4228ec09719c1 0x130c49946019b42)) (q (w 0x29c04b883f0fea 0x1bb449a86eb0156 0x4641c188b88d1b 0x23ac2e981690aba) (w 0x29c376868d126a 0x83a346c077012e 0x26b44ce83130562 0x67c44b42b18462)))) (q (q (q (w 0xac437585fb0dda 0x25c055868d050a 0x382a0cfc005004a 0x2502142c2d51886) (w 0x1a4449c893f049e 0x1bac127c5ab10d6 0xcd419c8a110dda 0xa141b3837b06fa)) (q (w 0x8c4002800314ea 0x20c1ba8b3a8563 0x22e41ca8c3b0762 0x23ac0da894113ba) (w 0x1d9c49a89231266 0x24fc41f8809144e 0x1a5432e8441049e 0xcbc32089151422))) (q (q (w 0x2d1437682ff1582 0xac437583650dce 0xb5c132800b1c76 0xa1429689e70642) (w 0x144e7800314ea 0x93e118819f05aa 0x2ab421d842d0061 0x10e435542b18be2)) (q (w 0x17a42c68659146a 0xd1c0b5893e85ab 0x162c1b284e505fe 0x1044018804906f6) (w 0x82c16b82d509aa 0x1bb437386eb0a3a 0x29d41428aaf172a 0x67c4e780050006))))) (q (q (q (q (w 0xe2024c24f0462 0xdec58e83650662 0x72c0fd40398462 0x1f242d480390562) (w 0x1bb461280491d72 0xa14127851d0dce 0xc4e78a75000a 0x227201cc231033e)) (q (w 0x2254469853f15c6 0x1bac49c83d30e46 0x248c011893311d6 0x272449a80050006) (w 0x5340a38111144e 0x8c40cf89cf0072 0x1bac0da81668047 0x7540e7870313ca))) (q (q (w 0x51c0888023039a 0x53449a813b005a 0x3262011c19f0072 0x14c1cb402d8892) (w 0x41c4664039872a 0x29bc49d404985ce 0x536177893c8277 0x59e1c2857302f9)) (q (w 0x1cba0bec2c50e5d 0x28dc41f419f8cce 0x1efc51341fb87e2 0x93e30186be8463) (w 0x128c24484630f39 0x1d62142c83f0fea 0xbac6b141138226 0x4f401a83368563)))) (q (q (q (w 0xb5e428893e85ab 0xd42118c2311a51 0x56e1858d2902b6 0xcd65e88d2516a9) (w 0x2c14133826d0ed1 0x9b65138767072e 0xce645681db11c5 0xdd647081db1155)) (q (w 0x8c21bdc56712b5 0x8441a842318436 0xe1672d867a86fb 0x289a1cbc6c70df5) (w 0x10464af89291ec6 0x10b60e681490389 0x10e644e81db11a5 0x5ec21f86e51191))) (q (q (w 0x15ac376840705aa 0x358c09e8c37006a 0x10b40e681af03c2 0x2e5c21dc1cd17b2) (w 0x11262378940887f 0x7844dd83c311c9 0x24f2231c3a9085a 0x31e42088441190a)) (q (w 0xf2c41f89d30fea 0xa9c10782f308c6 0x24cc3c381ad020e 0x25c04c82d911fe) (w 0x1bc06980db00ee 0x15b42b58995127e 0xd40f0843b039a 0x10b421f81af1ac6)))))))) (q (q (q (q (q (q (q (w 0x83c2038b18812f 0x266037806d07d2 0x1b9412c86ed070d 0x5ec084809901b6) (w 0xd404b82d502ea 0x6bc0f08d63027a 0x25e21681cd087e 0x73c04cc3d703a9)) (q (w 0x159c66385ec8797 0x7340ea8d6303a2 0x101e04b8437085a 0xd40d783d7039d) (w 0xf2a1ebc42d080e 0x7341bd8407885a 0xdec08685ec86f7 0x4f42b3833702ea))) (q (q (w 0xf5c00281cd080e 0x375403c88fe821b 0x1bb4372838704b2 0x73409e817b05aa) (w 0x4346b181af07ae 0x25fc2c3413d885a 0x6bc09e8561137a 0x14bc2168097021a)) (q (w 0xea42374097827a 0x304449d81ad021b 0x358c0f081cd00d6 0xe541d48048827b) (w 0x23fc048826515b2 0xc2c513876700f2 0x240358923039a 0x6bc01e81e1012e)))) (q (q (q (w 0x163461b87571ac6 0x26543e5404983c2 0x12409980fd186e 0x7840d7858d0b62) (w 0x193c4a040499ac6 0x5ea0bac4f50123 0xf406882590a72 0x1fac4ca83e9041e)) (q (w 0x114c2c581070212 0x16cc035801f00be 0x7340ba89410012 0x358c0f081af012e) (w 0x220449e401f8092 0x3442508c3d05b2 0x24ec1f4803d01a6 0x117402f84531e46))) (q (q (w 0x7840d781cd00d6 0xf44e840d19ac6 0xaaa0bac5b1186e 0x27540ba81ab065e) (w 0x34400480fd09ea 0x7840d78097039a 0x12400f87111ac6 0x7342b385ec803f)) (q (w 0x7c04c801f0b52 0x73c32081d08093 0x7e00f80490133 0x1262d480c30bd9) (w 0x1b9419c885106e9 0x17c42c885a309a2 0x30e45c81cd0bda 0x30c5758e170011))))) (q (q (q (q (w 0x1245488d25012e 0x7340e281390296 0x4e40a5804901f2 0x1260e68a91038a) (w 0x282c45c81db19e1 0x349404b88d30012 0x11e451440c3839a 0x30c50585a90faa)) (q (w 0x1260e6804909de 0x73469280970011 0x1eb40fe40c3803e 0x1240618ae9039a) (w 0x21b40e140c3803e 0x30c49681df0272 0x1240e68d25012e 0x1abc1ab401f803e))) (q (q (w 0x10e445c404985b2 0x50c27884148187 0x5d604f88fe81a3 0x23fa0edc1cd1c51) (w 0xb641738077099e 0x41c0b680db01a6 0xbbc47f416d80d6 0x36c12c817a8557)) (q (w 0xeec0d342d58076 0x31746bb42e7820e 0xefc3d3800904fe 0x734106820900da) (w 0x7840d7801f012e 0x1bb46bb406d9ac6 0x8260e6801f05ce 0x6ba197c2f3079d)))) (q (q (q (w 0x1e0a19bc1e115ee 0x1154333871d14c2 0xce6363846f1276 0xce41bac6e5127d) (w 0x6bc01d832f127a 0x7846b1806d041e 0x4fc627432f839a 0xcbe1978940827f)) (q (w 0x214c0b3859105ad 0x358c0d7803b039a 0xb540b6893882cf 0xfa4488842b080a) (w 0x250409f81670212 0xea41e18337065e 0x1c036820f0412 0x6bc0f082e71ac6))) (q (q (w 0x24f209fc1cd003e 0x4fc1fd8375027a 0x59c08481a307d2 0xf0c4a08337065e) (w 0x1c6b182090752 0x6bc0f082e7041e 0x42603681cd003e 0x220409ecd3d1281)) (q (w 0xbcc49e84a103c2 0x2b6449d80d305b2 0x424144806100ba 0x734173820f0076) (w 0x358c0f081af003e 0x96460a410980da 0x6a4107803b029e 0x2409980fd05ce)))))) (q (q (q (q (q (w 0x7c04b81cd0212 0x1b46b181e1035e 0x83c18b81008213 0x3f43e5803b07d2) (w 0x244ca89d10266 0x1b4084806b00de 0x7340d781e11ac6 0x134200fc01f012e)) (q (w 0x5641e5406b8a2a 0x76c45c406d803e 0x1f22037c01f00da 0x3ab400f806f09ae) (w 0x1b600f806d1172 0x7c0368e3103a1 0x3494004401f839a 0x1b604b81cd003e))) (q (q (w 0x71409c8e310185 0x73400f806d104a 0x73419a81de80db 0x7f2037c06d003e) (w 0x1b40378ae90d6a 0x1ad200fc1cd003e 0xa64390406d83d2 0x1a6c34e82070bae)) (q (w 0x1b4425a887f0fb6 0x1764389869a80df 0xdac37d806f0972 0x2984425886b06de) (w 0x151c3c185ab1532 0x1d4c3f4844a80df 0xec430783e0812f 0x4061bc8a5b0f86)))) (q (q (q (w 0x40419383290e3d 0x1b342a088068203 0x224662410989ce 0x1dc49783508267) (w 0x4e651381690f7e 0x4fe2da8b2d1531 0x53e00980151001 0x59e02980550865)) (q (w 0x5b61248243057d 0x23fa0d1c2e911fd 0xfc429841a984f6 0x7a66cc88fe83b7) (w 0x86c78286bb06a1 0x96632388fe8413 0x16d213dcac711fd 0x13400a876306e2))) (q (q (w 0x202429381b902d2 0x23fa14cc84f107e 0x374447f42d58ab6 0xb9e3cd822285af) (w 0x1d3c041818b10b9 0xd441b782230f32 0x289c3df830b148a 0xcbe09487848447)) (q (w 0x12bc1f88bfb1549 0x3bcc4524335997e 0xba423843379232 0xce63ed8e5e85d3) (w 0x24f21b8c4b90b69 0x26c43ce4345868a 0xdee17783aa86eb 0x24ca06cc1ff01b1))))) (q (q (q (q (w 0x33843eb43ab9006 0x1c6c01743cb80ee 0xbe266809f05de 0x14021e7ce970ea9) (w 0x1d7437943d78a8e 0x128c2cb85dc87c3 0x2a342848d0687f7 0x16bc54a8d8b07d2)) (q (w 0x101e52c8be6880b 0x204466283fb0de5 0x11642d581b90112 0x2964640441182d2) (w 0x151c0948298882b 0x1bac48886e9126a 0x1402215c937127e 0x10b649b835d02de))) (q (q (w 0x10de3e48a2118fd 0x1b1c45c85bd1281 0x17e41fe88050232 0x6466288230fca) (w 0x12243f784a1083a 0x162c2c684e50882 0x157441f85a90fea 0x6c46b785cf04c2)) (q (w 0x248c215864d0bfe 0x2be208cc933127e 0x16a42d389f901f2 0x22721fec5d10b22) (w 0x224111441d8b02 0x4a40dc81690312 0x1bac48886e9126a 0x24fc49185ff0232)))) (q (q (q (w 0x10dc2c640899266 0x226215808908ae 0xaf4293854314f5 0x62c0c4858b09ca) (w 0x20fc4048765037e 0x100426384968233 0x51601a81448873 0x115c21c8c371901)) (q (w 0x44427385268877 0x228443c88090cf2 0x83c579883f0bb2 0x1b1c2a38771045a) (w 0x176443c8678845b 0x42421fc6c715e6 0x8b448881290616 0x250449e84d90cee))) (q (q (w 0x16cc3b8841b007a 0x6bc0e68591186e 0x24dc2a381b11ac6 0x8b6499801f126a) (w 0xf6c1ef8597087d 0x11f478f820e87bf 0x464111441b97ce 0xd1c1ef83f309d6)) (q (w 0xc2c09485471036 0x244420d89410d8e 0x24d42ff86970dd6 0x24cc49b8d63003e) (w 0x24fc0d884ab045a 0x46632680891246 0x26620a2c1450011 0x20fc3fa81b11ade))))))) (q (q (q (q (w 0x13ac11143df9266 0x4a440d8d6107e6 0x20241ef86eb1222 0x8b408c835d107e) (w 0x248c32685ff1266 0x24d449b85470956 0x2240d8893f003e 0x2246b184ab0876)) (q (w 0x2c742f641198362 0x2444094830b0c5e 0x24d449181cd0dd6 0x30940d884ab0b52) (w 0x22608c8089003e 0x12a208cc1290821 0x1b5c280422d8de6 0x1f742a784a887bf))) (q (q (w 0x3a5a208c3fb16fe 0x299c02c83d30106 0x13a404843d39016 0x139427583f30446) (w 0xc2c0948d611036 0x24d441f88090362 0x24d42a38d8f003e 0x24dc499842b003e)) (q (w 0x17fc491893f1276 0x109437d40918112 0x13e4405422391ba 0x8e4358441b89c2) (w 0xfa467f82398c72 0x10ae5a884f30bc2 0x30fc250840b1d05 0x1ba449a816f0a8e)))) (q (q (w 0x24fc0488a271392 0x10aa21dc911126e 0x1bac21d442b8b5e 0xbc27488fe887f) (w 0x2444215830b1282 0x133474280090dd6 0x10fc0e681e11ac6 0x24400685fd0362)) (w 0x10ae044893b1246 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,1695883),(7,14161666199),(11,132506251944089),(13,7261360160768925175141195976376392),(14,26599578134303431016497166),(15,1761313),(17,1058469619772547207),(20,87420973473905),(22,13355924648407215857675),(23,5111763977948954719380881364197521),(25,1008923428546789520),(27,6752269527285920596103),(28,1414163272303001611),(31,9335174030111238922385),(33,9298276029016866521177),(35,557135888315051691075982991500),(36,1062963870932803631),(37,114905475416096),(44,10551803340134145040398),(45,68010047315152665858064526),(49,1139547611097399374),(50,1720395),(51,9150666050926625734753),(52,57181517660198),(53,557139818541522605079736270993),(54,118208171581585),(55,309521583996820999609073983521),(58,1058470169796796589),(60,1761327),(63,240186966941230172021448769553),(66,3800385095994014294027),(68,1117021915707818015),(72,9150625515232988446751),(73,391843406298734606),(75,3911052058430999183366),(76,123705662603297),(80,8523359635189951356974),(82,76170591488721168286089246),(94,1396146123604934675),(95,9150670557827942711495),(96,76473745650166570382098632),(97,85772108693537),(98,65288783350142316842197135),(101,1035928528602734689),(102,3210107309380807507974),(103,13892968607),(104,534855084593329391959903723654),(106,2515296122368783587787465577086982),(107,8892118859784725340299),(108,37222116261340327874500438414266073222),(117,534854176828936409132123234440),(124,138550948626493),(125,3416427),(127,100617059295367),(128,63140865398117378243453527212329074712),(129,1085496714558021798),(132,4612122915425703313430),(133,128658296438834),(134,851249057170858091),(135,1013428677307007133),(137,14942002325038624227334),(140,309514329482560009117576200223),(141,9187564042676491460815),(150,14362468491),(153,15089792469102649106447),(156,4746544413844701197895758948589590),(157,128655343083563),(158,13557276796),(159,72844274430684240670031904),(162,527426233476203905599208038538),(166,97318524297328),(167,58830784421895),(168,69520835506133846121111594),(170,1504317179809054790),(171,58830852251686),(173,11437247068317057032217),(174,118210050777247),(175,96217939026065),(178,132503030800430),(179,58830448975883),(180,17594266599438),(181,16912425077),(182,1360118426701742121),(183,1117015858729320480),(184,42041886283447102738680549386107617449),(186,113809185431598),(190,37480648475195075696345126),(191,123623216840921568749264910),(192,87421443268753),(194,3947868974391583105053),(195,93696215596118192817561625),(198,10404337472835812548618),(199,2139948428184489377798),(203,129206509297815),(206,8053899350),(207,130299309383722),(209,132503030833198),(212,102815948431406),(215,123155906756641),(218,126458200178759),(220,17594266632214),(221,1288047087694594062),(222,360331405596942367),(223,10551893420373029634070),(224,788217356501590155),(228,113811735699591),(231,86871888822305),(232,86871888756769),(233,1058470171139063982),(234,86871620321313),(235,111230030490288337657135151),(236,1008893188151312417),(237,569520125813064405312535650375),(238,6774564996098088503714114320130071),(239,123155772473377),(240,123155906789409),(244,102815948193838),(253,463918595677175822),(254,123155504037921),(258,118211057279118),(259,222104838832168),(260,7261870192064704909931283600498710),(266,623996742093032377855052742828),(272,623996742093032377856395141320),(273,34348054017427171135392282694402146976729989259318),(275,927794855726546961),(278,1010265462141119307110360383520),(280,463903200970727471),(281,824254950284402785),(283,117661637206151),(284,596756922740501221188371529910),(285,788217356233130129),(287,4766938248330156740082952647827598),(290,129206979256466),(295,13651113089833116254247),(296,71032878246906568029356166),(297,76473745654660274001789006),(299,128104850071694),(300,708172733762614003680923615263),(302,563012083009773610),(303,8670987630975894544551),(304,355810211233259546),(310,18136064257743956060880902),(315,32038452888361113923944458),(316,14905446625006609326090),(317,129205166784558),(318,1058442131310518414),(322,436892599731879950),(323,8671005642625087955083),(325,76473450479738993033724076),(326,102816485187731),(328,62129386946608),(332,3579064714897765163030),(337,96768767614991),(340,12618117929806504124441),(341,132503030603822),(343,1139534415279677585),(344,8264938578374533824545),(348,1085496718316134573),(350,47834259308566),(351,1360113478899417126),(352,1360113478899417102),(353,1360113478899384334),(354,307042076919425948391274004518),(357,139104932765884),(358,1135043461647253564),(359,792729752825872427),(361,136905037275306),(362,1121528812326428718),(363,1058470170803527726),(365,14905478146905801613352),(367,126451018448938),(370,4132304886632550826000),(371,30829305680793252013359110),(372,8892366574258851537069),(379,131953543487662),(380,846820507706706249576388157522),(381,15704318051),(382,765690008891220007),(387,14020088512495348850715),(392,8117414171978700685469),(393,72844680538322124993282214),(394,1085481322938507406),(397,103916332564659),(399,544983939262373913),(405,1085481323139809415),(406,8634004068086947668106),(407,11437373171306787553311),(409,139102986346675),(410,479174403896105775818869188520120968019999),(411,5801338654073886930349219314401311),(412,35364179619045444489150503),(414,75264192573692292235722913),(416,100615985537169),(418,8855261409779569516558),(419,7785300018),(420,846783329437295936797848035379),(421,1396146674501828646),(422,767611684168065468537604784168),(423,1396146674501730326),(424,1396146124410372118),(425,139104395567159),(426,71032730767543314557501601),(427,131951059410991),(428,1139534415280111823),(429,4169428079254035374094),(430,131955220553809),(431,102816619511975),(432,11142617126028152455182),(433,4169428061659701960721),(440,508960090112991264),(441,4464512927989814886425),(442,72541378996576721530257438),(443,14765629579),(445,1085497266796880017),(446,1396207697397170198),(448,6752228994339048661130),(449,132506251927705),(450,503669413082284387587133374349276860506156),(452,72846304045474638944657577),(458,1414163272303001642),(459,1693422187489067096),(460,2170366398229017461856369264246802),(461,32438948806682),(463,76170960720867713996783754),(469,7600621570451344990256),(474,2103172047373022330904),(475,846779546565206150),(476,1892472),(483,129207784300683),(484,37783396411922746649804832),(485,614091104867027177328385187855),(487,16624648679265192862998538),(488,614091105974079552172769075408),(489,389303632677960359343425020004397108953119),(490,463901001343385614),(491,127001713975385),(492,7505377983709173423876106913333298),(495,12987548225932410716192),(496,29319735037954830299922472),(502,9187564032779678744752),(503,8276050094276458852956317082550282),(509,12987070831176561827872),(510,1711491568291496057),(513,1013428677374115997),(514,1139547061341741232),(515,1139543212648104117),(516,8560329705973458714759),(517,8523328116583991533599),(520,123323420671536547729367072),(521,76171219020335034714685615),(522,139103993192648),(523,1035947225669755014),(524,720662261974933565),(525,4685749169448600410210350565752860),(526,139103321661456),(531,87421241925767),(532,1053968768856514614),(533,9150670555078760808479),(534,9150666051479133601824),(536,886441239347312065718925451362),(537,58830449360938),(539,1040455223813464266),(540,1040445326933696657),(541,74961924220777645971079199),(546,901257829322032526695904673803),(547,15705358435),(548,1134973634135023676),(557,8671005660219421343883),(562,544999334170386520),(564,1630361895557537869),(566,100065759387671),(567,563016481458970684),(569,118208171483271),(570,343),(573,1941709),(578,826975986208326555370187718726),(579,1139534414675697817),(580,1504246261309063182),(581,12322933991431280402446),(582,1504245711217672206),(585,8892371099300633370793),(594,1837530776011939919),(595,1414190210337841178),(597,102265185861665),(598,108202698242195238399959087),(602,13577366650333038387277),(608,100615985537177),(609,100954161410891702050938959),(613,1139539912771100814),(615,463901001410535438),(616,123709286916241),(617,1058460275534192785),(622,129205167112331),(625,7600882812768327278739),(639,1135043456143368222),(640,1892438),(642,113652235457531251960594505),(643,76473708666594335317909675),(647,9335174030111171772494),(651,1013430876665798801),(653,1058442130840871051),(656,3416435),(658,2454386986278150071790719528525839),(659,1540279456911474710),(660,1540279456911376406),(661,1540278906820018198),(664,8486511197880870289497),(665,116010692018355),(667,12987052816778589241376),(669,9335151511563212128460),(677,129205167038621),(680,1837521980254421017),(681,128102769434758),(683,1139534415279677597),(686,837755294745616398),(687,1139543211977146528),(689,14020520860264505942123),(692,871582331471045670604538036256),(697,136903761952921),(702,9150634522432981614804),(703,1121520013012050065),(704,139103321661585),(705,12987016787981637378080),(714,1837521980522823709),(716,34155954825249060334985233),(717,37783396411920545747304477),(718,13208949747138566045766),(719,940872213253296423671303733276),(722,136905372737696),(725,413),(727,139104865886413),(730,53332220182560),(731,123708950945945),(732,1139534415212970144),(733,1121520016233332893),(735,1139534415279685789),(736,37480832969660159670714408),(738,7140032177226189398194071995605024),(739,13556752467),(740,8855085730906832756774),(741,100949106358957323512569887),(742,940946262948250984382112555058),(743,355810211233259542),(745,1085454381278830623),(748,544988887400505424),(749,1585320401323098144),(750,1585320401323032608),(751,1585320401054597152),(752,132505379938511),(753,9335174029561348718773),(754,136901614207129),(757,62481180285764706409408955042008801321),(768,76171182131347187582714022),(774,9335137998015013806255),(776,72846488553457116522037415),(779,9298086833846011830353),(780,72846488503903778604712080),(782,9187564045424532250829),(788,1085495067505189033),(790,139100771754162),(791,1116992773346967574),(793,297137346941367964621597106216),(795,1139543212648177871),(800,15100747921),(804,57128644883333045166456966),(807,139102315069473),(811,123708950913169),(816,584378731421040985658298343599),(827,72845455256526777952116872),(834,1139539913442271385),(835,13893034119),(836,9335137989766931775669),(837,4464621029226963460152),(839,1080994218401956027),(845,1657386792527921232),(846,1657386792527921200),(847,9334894775044209459368),(848,1657386792259289136),(849,1504313881341321230),(850,72846525437937515333279914),(851,5111781306087448420074736876699680),(864,123709555277984),(874,112443752373287389384572978),(875,12987052816778924843040),(878,1080987069696835665),(879,76473708756678421285077164),(880,30790016974870),(892,62569216913475997873062026),(893,1693419988130267224),(894,1693419988130267192),(895,1693419988130136120),(896,1693419987324829752),(897,1121520013012082833),(898,563003285104230429),(899,128657223434375),(910,1711436585663037500),(913,463919145969901590),(914,563016480049291293),(915,15100797085),(919,59380809392170),(921,76473708738656327737770163),(923,1085466478122492076),(924,1080992560946405475),(925,846779546564903046),(926,424),(927,68727597793372),(928,28723617905),(929,106390084357094681826557981),(930,544997684231733304),(931,129206039322771),(932,508960090113040416),(933,213856219643910),(934,8486466158039661658246),(935,216055242899462),(936,1053960524130312330),(939,1761334),(940,222652312666118),(941,224851335921670),(942,224853617901608),(943,129206576603334),(944,9298276032309361516649),(945,53332488683552),(946,3514655),(947,3547451),(949,68727597629496),(950,544983387359035417),(951,66528238829624),(952,508960090381549647),(953,132503232192558),(954,716156463526002822),(955,8486430115495793778730),(956,3186971),(957,420),(958,3383583),(959,8302030243050049241230),(960,16980385994),(961,416),(965,3318049),(966,216057524879400),(967,8892393607402762928297),(968,220455571390504),(969,216059672625224),(970,120954064166967),(971,123147517157401),(973,162179173138438),(974,53332488618016),(975,10551893412126692425745),(976,3350827),(977,132506252378321),(978,932341340737601569),(980,1135037413930401981),(981,2744623),(982,87971601719435),(983,76170222544830296958304288),(984,1666400589724794930),(985,17531416866987303042629638),(986,2039894),(987,32439284351002),(989,1085494515534741673),(990,129207784562827),(991,3547447),(992,1053955575053140115),(995,1117019163707097185),(996,15101305032),(997,65289410557456870878118033),(998,3099395317540793450536),(999,1139543212648169641),(1000,1121512319182250137),(1001,129206509445262),(1004,3318099),(1006,224306009833544),(1007,75264524637605817443016904),(1008,13208413748962376736809),(1009,100615985488010),(1011,114861309148340994691653730),(1014,1116996623853338792),(1016,132505983983792),(1017,3481935),(1018,3514703),(1019,8634112177562647789606),(1020,563012083009781840),(1022,3318109),(1024,58830784872486),(1025,4612194984015663063088),(1026,7785431122),(1028,3514711),(1030,136355885244595),(1031,10551929453568162258970),(1033,1053968771675086944),(1035,436897548205293590),(1036,34155991763778151360233489),(1037,396364600662482975),(1039,34155733486843123370377230),(1040,1000367381845491118793814278184),(1042,123705729622155),(1043,13577920662914648899632),(1044,24181431311148993462222862),(1045,87421443301514),(1050,1103503417425625244),(1052,1139547610023583904),(1053,3481963),(1054,927837191353401366),(1055,428),(1056,117661301702843),(1057,83566574952471),(1060,111227595520068409375907920),(1062,13872514559909296537625),(1064,68727597662268),(1066,1013431426757615773),(1067,4612194984014454849553),(1068,128656686112915),(1069,1062978719843836079),(1071,12618009843414642122777),(1072,1139543211977072800),(1074,544988887132012576),(1076,623996742093032377856596467912),(1079,12618523262569463603279),(1080,3449191),(1082,8892344070006086434985),(1083,36573880323514957748928556),(1085,544988887400448032),(1086,4543794596931473715751632397009032),(1089,58830784905258),(1090,3383667),(1091,9335137992516717666508),(1092,26391433527334),(1093,1053958323832209555),(1094,32989308665882),(1095,508963937799495697),(1097,1080977166776893528),(1099,9298240006267967332527),(1103,113643491678320666228826199),(1104,55315034689386229911437448),(1105,76169927396920719559032864),(1108,124825907809688310046449686),(1111,11437373171306787553299),(1112,9298240005716868702286),(1113,9150666050929377599622),(1118,515045622238861879591110434838),(1121,8634085150470546735193),(1122,37783396411922746716946464),(1127,12987588814957059964960),(1130,824256599686324359),(1131,824246703410520199),(1132,544988887064903712),(1133,1657439569421631536),(1135,1085496717980688557),(1138,1135039063197163580),(1143,1085481872090595501),(1150,9298240006267967348906),(1152,481918149437308975),(1153,1666400589724663858),(1154,1630361895893024810),(1155,563016480384835613),(1156,15101173899),(1157,91277847448039477437923375),(1158,128658296061990),(1159,4612212999513684181024),(1161,29319698144468883111936022),(1162,15772434637),(1171,102266795687962),(1174,123155772538913),(1185,7896134288640320413774),(1189,76171219020328988810018988),(1193,100061396852759),(1194,113810125013131),(1195,36574286124867380379582496),(1196,1117015867252736089),(1211,1013423729169129617),(1214,12322934001327489499206),(1216,113813011112078),(1217,1035945575999725773),(1220,596758434119240261596547211430),(1221,138548934877277),(1222,100949475365906288218857486),(1223,129206509035667),(1224,3449209),(1227,103366957998188231465033759),(1229,76473708761182573218447534),(1230,1085468127255675049),(1231,15772278799),(1232,9150670557278186627245),(1234,1697889498870243350),(1237,14020088509751536082989),(1239,76473450479738993235148974),(1241,3481959),(1243,1085491219147604110),(1244,1504317188130594886),(1246,119311240405195),(1248,927828394523099279),(1250,14362951819),(1251,116562259992721),(1252,3547423),(1253,61147003124512628533347499552801423432),(1258,7933045805483658739859),(1259,12618036865563303231567),(1260,114363101986887),(1261,824246153520488583),(1262,1035945567341592590),(1263,108203325476540737525571663),(1264,11142315338119512449038),(1265,481918149437284378),(1268,9335137998015349252265),(1269,9298244509316563935374),(1270,14020088512500382261301),(1271,1139534413333717165),(1272,93469629595694),(1273,111230030490288337657126959),(1275,88521223381088),(1276,14832074848),(1277,1139543212648366288),(1278,15101296800),(1279,1139543212648317130),(1281,9150310227519171952656),(1282,15772336267),(1284,139100771729565),(1286,113811198836895),(1287,123705729687699),(1288,139104597319868),(1290,3514721),(1291,1085491219751575712),(1292,3449143),(1293,1612345298024603689),(1294,8264992611671437213754),(1295,1720525),(1296,123709890896079),(1297,129207180583116),(1299,432),(1301,102816619511959),(1302,14765646029),(1303,16980238541),(1304,3481903),(1305,108203325476540737525309487),(1308,129758144512207),(1311,76473708761182572010389648),(1312,86446867004453584793501727),(1313,1013431422797676577),(1314,1396148323836420118),(1315,9298217461878128738460),(1318,1139532212229767201),(1319,842273747646120104),(1320,1013410532143898771),(1321,3547439),(1322,123706803478673),(1323,123707340349593),(1324,16980353224),(1325,4427475311459307946008),(1326,9150593984536427307062),(1329,113811198828694),(1330,1121528813467541680),(1331,213310893555784),(1332,75264635254997320633229446),(1333,132506251952281),(1336,96218006151307),(1337,87971601670190),(1339,87971601784979),(1342,1085491219214500000),(1344,96217938968715),(1346,103367622153040725921095702),(1351,100616052662419),(1352,16980386002),(1354,1139543212648005808),(1355,72845455409661261185933454),(1356,66527433523256),(1357,968388282987126926),(1359,8301989706252201984112),(1360,2744607),(1361,916185044347716560333442605083),(1363,916185046192616152634642358299),(1364,100615985455246),(1365,1135037413930541228),(1367,1139543212648308917),(1369,13208413754460270542886),(1370,13208332681418425950255),(1371,1053929181136314398),(1372,8670987641972218798255),(1373,1139543212648317098),(1375,1135039055613829232),(1378,96217938968721),(1380,129206173802669),(1381,1053959974374490255),(1383,1040445877024571527),(1385,1085497268072218825),(1386,3449203),(1387,931039717331005828323848421448),(1390,132502963200105),(1391,9298244509318241452204),(1392,8634112167667311427626),(1394,623996742093032377854448730280),(1395,87421711753366),(1400,128656954998922),(1401,3383355),(1405,13577312602188029493265),(1408,123709018054801),(1409,1013429227600077003),(1410,32989308600346),(1411,1053959974374490250),(1412,13356005721448725102666),(1413,871584748658467005220858331168),(1415,481917599077490714),(1416,118211661627592),(1418,15772246094),(1419,14765711507),(1421,13208413754460539248678),(1422,123709622419609),(1423,118208171532426),(1426,113808983597127),(1427,1053968768856653883),(1428,12550873269),(1429,96217938993287),(1431,1139532212364083233),(1432,1139543211708489904),(1433,136904298930380),(1434,1053945129088696458),(1435,9298244509318241820880),(1436,96218677321870),(1437,1918659564040838266886),(1438,32340684347767820887670790),(1439,13208922725544895512623),(1440,96217938935951),(1441,2040035),(1442,1859767),(1443,136351656902713),(1444,481917599413035034),(1445,1711498158918238268),(1446,14430060691),(1448,16980263069),(1450,720663361352769670),(1451,139100906021032),(1452,9150598470542459920441),(1455,103915594293390),(1456,1139539913509298381),(1457,8265105228602035347534),(1459,123708816728209),(1460,1139547061006074068),(1462,1085491220020134095),(1463,1139543211977146575),(1464,15772303567),(1465,13577312604388730871887),(1466,113810124955694),(1471,12987052816778052313120),(1475,936862535503962271),(1480,129205167022126),(1485,8486466158589753508040),(1491,891425031574052344718489616454),(1492,101716571013289),(1493,11437373169657520209951),(1494,100949475365906288218857546),(1497,87971601694743),(1498,1802323),(1500,12322888955985366491143),(1501,13872496542763753201720),(1504,9298240006267967611082),(1505,9298240006267967496396),(1506,12618009843415447429145),(1510,9335169526511208620205),(1511,200666509836360),(1515,4381495706021261461097490666356870),(1519,76473745650166570851860680),(1520,1802315),(1521,1139547610761756872),(1523,1139543212648267957),(1525,111063292403859),(1526,25994783138088232987738118),(1527,1139547061006074073),(1529,14020088512500718198876),(1530,936862533691826311),(1531,132506990485703),(1532,132506990485680),(1535,130305953980587),(1536,1139547061006074067),(1538,1139514621117661341),(1539,132506923581645),(1540,12987070831177098764368),(1541,1630361895557636173),(1542,198465338834984),(1543,13651135599033750855730),(1545,1139547061006073941),(1547,103366643679391),(1548,9335106446426121814154),(1551,102816552403090),(1552,1117015867454570701),(1553,13356005721448724906026),(1554,15772426445),(1559,1085491220020125856),(1560,9298244509318174605513),(1561,1013430876934234265),(1563,14832697501),(1564,14765604947),(1565,1540278906014392339),(1566,132505379938449),(1567,10551929453568162258958),(1571,1139547609687875765),(1574,1612416766616059942),(1575,65288746528717261354746001),(1579,15906521293),(1580,1053957225595887754),(1581,14027407560),(1582,842273747042107549),(1583,113810125070481),(1585,113810192195729),(1586,8486466160788843913416),(1591,8670811983992216232071),(1592,1135039063265132751),(1593,1121523865061097589),(1596,13557629085),(1597,1666400588180938805),(1600,15772385487),(1602,12322934001327489499150),(1604,121510599155912),(1605,9298244509318241714379),(1606,76171514199766512648708300),(1608,1666452816795738162),(1609,7708187196958688130282974519984208),(1610,7261726632733512488302100442046562),(1618,15101190349),(1619,136904298930378),(1620,139103321948277),(1625,14765727957),(1627,139102583742621),(1628,1121520016837714127),(1630,14362493003),(1631,12987016787981905813536),(1632,129205167079599),(1633,1116992771535577142),(1635,123709890822301),(1636,13429788193594314203180),(1637,12550840490),(1639,1040428282691068039),(1640,1085463728873414798),(1641,129205234262191),(1642,8892380109248801398926),(1644,87421443268750),(1646,8486322025257252274310),(1647,1058470167984726155),(1649,123705729720462),(1650,1777877),(1651,936862535235526815),(1653,1013430876330262673),(1654,932341891634348177),(1659,1040428282691272873),(1665,96218677100583),(1666,113810125013127),(1667,16980263112),(1669,1666395640378646583),(1671,14564344008),(1672,118211392823431),(1676,118208171499662),(1677,1135011021960085660),(1678,1135011021960126620),(1679,98416425255046),(1680,13893189774),(1682,118208238706835),(1683,102816552444043),(1684,1396148323836420134),(1685,1135039063399309484),(1687,1058472919917772935),(1693,116009148244110),(1694,16980197533),(1697,14362951826),(1698,827020116169976890161529176111),(1699,963870386017198219),(1701,11585118260682304167978),(1704,1049465171377447046),(1705,1121528814205796553),(1706,129207784546474),(1707,927828394320977935),(1708,12322888959833724805134),(1711,11437373169657520111647),(1712,12617969311018801094687),(1713,123155906691105),(1716,1080994218401956011),(1718,13577731441903123890273),(1719,113260301246479),(1720,788217906391597191),(1721,788217906391621767),(1722,128656686006355),(1723,6936818044912748806290),(1724,842269349062525062),(1725,87421443252359),(1726,1139547061005811892),(1730,74962293182675219765354664),(1731,12281716825),(1733,1139543212648112304),(1734,8633913987295756763182),(1735,1892406),(1737,139100771688618),(1741,1013397337601654926),(1748,1053955574516048010),(1755,6936818044912748806295),(1763,1053955573241077907),(1769,1053969871657287846),(1771,788223404620783751),(1775,1139543212648104124),(1778,8633913992795529773222),(1780,13577348635934797389872),(1782,139100771664029),(1783,9298244509318174744777),(1785,1139547610761617589),(1786,1085491220020134100),(1787,1139544862318485692),(1790,94909975052706117683920943),(1792,13355929156955920621615),(1793,9298244509318174343337),(1794,139104060145757),(1795,129206576603278),(1798,8633859946850014077069),(1799,1499222),(1800,761939),(1801,1117024664621293736),(1802,1117015863091470423),(1804,1121528814004609245),(1805,1080981022584717456),(1806,9298240006267967209642),(1807,4665464295148688608783003817214086),(1808,1085491218744606873),(1809,100616052662425),(1810,8892344068353730928655),(1811,9298280541963685331113),(1814,846779546028138630),(1815,1720413),(1816,15100805277),(1818,7600878300365559554063),(1820,113810192195723),(1823,15772278926),(1825,8486430102296889712670),(1828,103366643802285),(1829,100616522424462),(1831,1013428676904345745),(1837,11437526291494759424041),(1841,1121528814205796521),(1849,1837537373954220104),(1852,1396207697665654839),(1854,15089702393262884872232),(1855,1842038771873669164),(1859,96218006151313),(1863,17833574498879822037737478),(1866,1035951623716331725),(1867,1751930493697449994),(1873,8597218666330316988586),(1875,1139547060267384985),(1876,100949106403997718168084494),(1882,891425031574052344718489354278),(1887,87971600719887),(1889,1121520016233693344),(1890,9187491980133442781341),(1893,1823983689688825871),(1894,1139543212648169648),(1895,1085491220019650705),(1903,1085497268072161425),(1907,1010267275345448851108805279782),(1909,1085495617529675945),(1911,65289705903524282327285908),(1916,1085494517682217105),(1917,1135009922515615900),(1918,96768164479022),(1919,6494001589552519897103),(1920,3288653839),(1927,1121528812259319953),(1929,103366643605651),(1931,824254950418817166),(1932,28110587807869520008265734),(1934,113259361722383),(1939,1085481323140030609),(1943,9298244509318241558704),(1946,129208052473995),(1947,129207180583113),(1948,98967926169768),(1949,13208350699117684908079),(1952,123705729720470),(1957,79172421165135),(1958,842273747041861766),(1959,130304208887976),(1964,100949475365900790123339790),(1967,842273747645841542),(1968,11585118260681968443421),(1970,139103993340111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2517773 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1451785b30a75 0x188403786fb1282 0xcbc0f082110c3e 0x1bac488843b0816) (w 0x16ac2a387bf10d6 0x24f43748935144e 0x248c49f89370856 0x2240d885fd0122)) (q (w 0x5a409981b880df 0x49408f875a8123 0x303c6b040918122 0x162c49a84e51756) (w 0x1bc1fe830b0dd2 0x21e4488893f1246 0x286441f88090b56 0x1be375877b15aa))) (q (q (w 0x7342db8ceb03a9 0x10ae36287948267 0xf62167c2cf11fd 0x139455143d98dea) (w 0x153c2aa89ca8877 0x153c4e5443f9096 0x12bc3a48cbf16fe 0x9ac33886528897)) (q (w 0x169c443858a88a7 0x19ac34d44558b5e 0x2ae4113445988d2 0x1cc40a68591113a) (w 0x19fc34b8a951bbe 0x234c1768c04829b 0xea45828183080a 0x2aec4d08265029a)))) (q (q (q (w 0x1bc49185fb1336 0x6e41e783b4829b 0x1cbc02b8391052a 0x1dec4388a1b0ca2) (w 0x2f8416f42ed864e 0x24d43768b26879f 0x248c3b186d70dee 0x163222ec5ab1022)) (q (w 0x110422e84638b22 0x111c3c180fb0ca2 0xa5c1e744719276 0x1b2c182810a879f) (w 0x164460583cf0b82 0x24ec50d847108ba 0x24fc491814d088e 0x21c434b89411272))) (q (q (w 0x1bc3c180fb0ef6 0x2abc39b840488bb 0x1bc2fd899b1342 0x81c08a811288e3) (w 0x15c1c882950372 0x286c328872f05da 0x44e193877b10e2 0x199c08ac9f90e61)) (q (w 0x3ec4a083a90226 0xc141cc42ed8f06 0xc9e0dc888d01c2 0xe663c0843b1521) (w 0x24ec50d82ed064e 0x117449b8471088e 0x21c44a089391246 0x1e0c07d877b15aa))))) (q (q (q (q (w 0x11c449b42ed80de 0x361c380414d829a 0x81c3f0862b1222 0x4436580e30eb2) (w 0x6e40dd810b0d86 0x15c1c88295071a 0x24e449186510e5e 0x20fc3b285ab10d6)) (q (w 0x3ec3bd8ad510e2 0xa5649d84470f06 0x108c664854f179d 0xe463ce876308d2) (w 0xa54333829d1c0a 0x3ec4a086970752 0xa5649d84470f06 0x1bb44888e971489))) (q (q (w 0x108c2a7893514ce 0x1e743b186d708d2 0x1dec50c85ab1022 0x3ec32880571246) (w 0x118c49c872f0f06 0x1e0c07d86510882 0x234a02bc93b088e 0x129c1e781830b66)) (q (w 0x304c2d043cf9246 0x16444a089230306 0x4418780d48847 0x6e4582888d0376) (w 0x19f442287fd0846 0x199c1e783911816 0x24fc491829500ae 0x1d9c41f87650d2e)))) (q (q (q (w 0xbb43c180fb144e 0x53449d806f088e 0x32a408540579282 0x24ec49c872f071a) (w 0x4544a040d58752 0xea406a8667022b 0x25040a6806f1246 0x248a06ac057126e)) (q (w 0x3ec3bd8ad50732 0x340c0ab42958f06 0x23fc13280770c56 0x278c58281bb064e) (w 0x15c49b80d5052a 0x1d940a684471276 0x24e449f8923107e 0x74a02bc94100de))) (q (q (w 0x227406ace3f013e 0x28e4333869b0976 0x17ec49b844b1266 0x24e449f893d0c46) (w 0x15c2d5884b1022 0x15720a6c64d00de 0x12042dc889d03ee 0x1d7c49981b50966)) (q (w 0x24f4037894107d6 0x55e250814d00ae 0x1d940dd80771dfd 0xa5610882d9107e) (w 0x115c5808f4b1265 0xa540c1878111a6 0x1a6c25081571566 0x24f431189231bd2)))))) (q (q (q (q (q (w 0x16ac4258939127e 0x1bc02b877b10e2 0x30020abc941029a 0x55c3338a910b4e) (w 0x234a0a6c941029a 0x2b544918183154e 0x55e3c180fb0ef6 0x1bb42a783d31221)) (q (w 0x6d43a48cbf16fe 0x127a14ac9231266 0xbb603b82df0882 0x34176826f1b19) (w 0x11644088923052a 0x16ac425878301f6 0x1824108859d07d6 0x21c449c893d0c46))) (q (q (w 0x55c0dd80770ef6 0x1d944a084471276 0xb641674295907e 0xb3e6f48e010e5e) (w 0x1b141938a1b0df9 0x169c08a872b0752 0xa5449b82cf0cce 0x8440ab81bb00ee)) (q (w 0x534223893b0c12 0x21ac3b2887101f6 0x1dec3c186231096 0x15c49e85ab107e) (w 0x24e449f89231282 0xe3c648405780de 0x1b1c39f871d0b22 0x2c3e38910822b)))) (q (q (q (w 0x24cc208875b0122 0x62408a86671472 0x24fc49185fb0316 0x16ac43c881100ae) (w 0x536037877b15aa 0x39cc14ace7f0ead 0x1bec2a38555126a 0x164c1d888770dfa)) (q (w 0x1cfc38e89ed0b2e 0x21e443586c71246 0xc3c3ad42cf8b56 0xe6c208808305db) (w 0x197c51c82651266 0x6ec00882cf0cce 0x248c2fd814d0372 0x204449f80571272))) (q (q (w 0x1bc41f87650b56 0x122425083d0829b 0x24cc154807d126a 0x110422b84e51172) (w 0x162c0fa8667113a 0x234c08a8ecf0b1a 0x248c0c183fd13fa 0x1fd42d58879127e)) (q (w 0x1dec56a883f1012 0x3e45a5407d80de 0x136c1778ecf0d5e 0x35bc3cf88ff113a) (w 0x6ec38881b11266 0x7d42648e0683eb 0x1f40dd807707fa 0x15c363814d126e))))) (q (q (q (q (w 0x1d942d58879127e 0xa543ee407d907e 0x153c2aa89350cea 0x212c44f82cf096a) (w 0x16ac4358bbb0c46 0x1bc49c893d08ca 0x53649f80570d8e 0xc144fb85eb0769)) (q (w 0xdcc48188b90616 0x162c339867509ca 0x60c1fe88d3022a 0x21ac42586c71246) (w 0x1dec56a85ab10f2 0x2208ac9370a7e 0xd4268820f020a 0x5ec2f9827d0076))) (q (q (w 0x22741e381f902ee 0x24cc6b7879f11fe 0xee0dd80770362 0xec5e184bd1c0d) (w 0x58403b88b907fa 0x4540dc81bb0222 0x14fc1b3814d126e 0x1f449e84651776)) (q (w 0x1b1c38889390bf6 0x21e4435893f00ae 0x1bc41f87650b56 0x1bec2c988768077) (w 0xb3c3378d870bb6 0x26ac43588111272 0xc142d588790d8e 0x13ec2cf407d9246)))) (q (q (q (w 0x4160c1838f10a2 0xbbc6688d8515c9 0x1e7c47f889d1e2e 0x1dc0d889331ade) (w 0x24dc38884310376 0x1f408281bb00ee 0x21ac282893b164e 0x201449c877b10e2)) (q (w 0x1b1c01d810b088e 0x24fc02b85ab10f2 0x1bc41f87651246 0x2eec334811280fb) (w 0x24ec03e893d059a 0x21ac07d803b088e 0x24e449185ab0f06 0x15c363871100de))) (q (q (w 0x178424e403b927e 0x271c54d83e880af 0x4161bd88fe80fb 0x44e36b85911901) (w 0x13244f58869136d 0x118402a8096822b 0x25e0938d59091a 0x16ac3a4843f10f5)) (q (w 0x162c2d488d2824f 0x195c2e9414d8306 0x38c404c41618362 0x60e4dc858682f7) (w 0x14ac29f84e50806 0x21ba0fac5a90a52 0x110420185870a7e 0x6cc6ac81fb0942))))))) (q (q (q (q (q (q (w 0x24d40e683f103ea 0x20fc40487f5003e 0x1a1c3e341f58b52 0x15f413141f9926e) (w 0xdfc1158c4f0a22 0x2284107803705e6 0x12841ae80350cee 0x6cc4888d590f8e)) (q (w 0x1c8c40d87f50222 0x6bc49c81cd107e 0x24dc2a381b11ac6 0x6d44998935127e) (w 0x6c403784ab003e 0x27c37c40358076 0xcbc108821b11fe 0x6c46b189391246))) (q (q (w 0x2444006801f126a 0xfac037803b03f2 0x151c3bd881b1432 0x7c49a893f126e) (w 0xec01a81f91222 0x111c2ce403580de 0x24cc0fa8938806f 0x6c401d84ab00de)) (q (w 0x16a409941b3806a 0xec25580350366 0xa7c54a40358362 0xee4d78abb0516) (w 0xfe33f803f1d99 0x139429d8c570e55 0x6ce35f86c30d8a 0xa620fac24305cd)))) (q (q (q (w 0x7d41a8422b8a8e 0x7d61858a450312 0x2cba131c9e11275 0x3bc777427d8b66) (w 0x10e45b8875f03b2 0x73461b84011e6e 0xcba0ecc98f08ae 0x13f4276428b8436)) (q (w 0x1fec14ac6c30d7e 0x1edc2fb82730002 0x203c3bd8ad50616 0x49408f883f0eca) (w 0x153c00d40018372 0x5a400a8ab28037 0x1dec4388125043e 0x9ce2aa8370802b))) (q (q (w 0x27e266809f152d 0xa7e18283ad1201 0x28640b482a306a1 0x47c5f642a38ef6) (w 0x2cf2154c129024a 0x21c167c30d0606 0x1dec50c816906a2 0xa4c3ac827885cf)) (q (w 0x6dc1ea84cf00a6 0x3212029c11f024a 0x20e04181bb00aa 0xf7a13cc5910f39) (w 0x2ad2177c83f142a 0x2fdc3af42c5858a 0xc1631b84150cfe 0x12bc65f83f10909))))) (q (q (q (q (w 0x1d22187c5450a82 0x151c2cd43278a8e 0x15140a780cc86e3 0x1b0c3728935131a) (w 0x32fc55b802d1816 0x23cc47b830b0e92 0x28543fa88e911da 0x3ec3bd8ad5107e)) (q (w 0xb1470040cd8f06 0xdce1878748858b 0x132a1bdc2d902a1 0x17ec37781d3015a) (w 0x2f0c23b8b86815b 0xdfe22b81d30cba 0x10ca1c6c9590ed5 0x2b5436184e500ca))) (q (q (w 0xb6456e40658ef6 0x9bc4858f3b0e5e 0x24942588704871f 0xe46498889b11a2) (w 0x1b1c694824f0df9 0x153418f424f8616 0x29dc6b980088733 0x13fc685439b94e2)) (q (w 0xeb647488f3156e 0x30bc42a8a17198d 0x17a431f8b36876b 0xf3e264811b0fbe) (w 0x23fa112c22511fd 0x8d447f40ab8156 0x29e05388fe846b 0x2ba059c2b30165)))) (q (q (q (w 0xb4447f40af8566 0xa3e159828e85a3 0x23fa17ac2b305e9 0x26c47f42838506) (w 0x2d615980b48137 0x23fa164c2c911fd 0xbac47f42298452 0xb1e16388fe85d7)) (q (w 0x23fa1e8c2b31091 0x146c47f43d396be 0x100e59c88fe87bf 0x23fa20ac2b31115) (w 0x337447f442399aa 0x10ee69388fe8863 0x23fa21fc2b31831 0x35cc47f445d99ee))) (q (q (w 0x118e5e688fe88c3 0x23fa238cdd711fd 0x2d0447f44779752 0x11f671688fe88f3) (w 0x23fa240ca6311fd 0x2fd447f448599ce 0x95e12b88fe891b 0x20f2253ce4911fd)) (q (w 0x31bc47f44a98566 0x12e633088fe896b 0x74a25ec2b31335 0x267447f41d38566) (w 0xede1db88fe898f 0x192201dc2b30075 0xf1c47f44cb8566 0x35e06b88fe878f)))))) (q (q (q (q (q (w 0x2cd226bca8111fd 0x333c47f44e18566 0x13c61598e0c89d3 0x23fa27ccea311fd) (w 0x387c47f44fb9d0e 0x13fe66988fe89fb 0x23fa284ccc111fd 0x283447f407580ea)) (q (w 0x145642d88fe8a23 0x23fa28dc60d11fd 0x104c47f43898712 0x147667688fe8827) (w 0xbda294c2b30f81 0x1eec47f42f78566 0x3fe07f88fe8a5b 0x23fa189c31311fd))) (q (q (w 0x2cac47f423b8476 0x33e06788fe8a77 0x23fa11fc23f11fd 0xae447f44938926) (w 0x15061598a3e8573 0x23fa2a1c89711fd 0x295447f454f948e 0x156e35288fe8aab)) (q (w 0x23fa2aecac511fd 0x40c47f4561952e 0xd8615983608207 0x23fa119c23311fd) (w 0x70447f45679af2 0xba617488fe8383 0x23fa143c28711fd 0x379447f415d82ba)))) (q (q (q (w 0x97e12f88fe8ad7 0x138a128c25111fd 0x18a447f44e38566 0x57e0af88fe8adb) (w 0xd122bec7a511fd 0x4e447f42b38566 0xac615888fe8273 0x23fa1a2cd7111fd)) (q (w 0x180447f40238046 0x166e4f488fe8b27 0x23fa04fc09f11fd 0xf2c47f42a38546) (w 0xbe01788fe8797 0x24d21cdc39b11fd 0x2e4161459f803e 0x28c22d40b98176))) (q (q (w 0x356403b81c68147 0x2232161c59f039a 0xe520cac19b032a 0xdac1c282670762) (w 0x1dac3df876715aa 0x66e1858a270ef6 0x64e58781931201 0x49a1c2c5910ee1)) (q (w 0x23aa22dc68b0b3e 0xcfc05645a1806a 0x14944c640ad8b42 0xdac14d8bad150a) (w 0x1fd44048b730b3e 0x49c148845b1096 0x24cc579883f0c46 0x24e449b893d06ba))))) (q (q (q (q (w 0x2b4388864d1246 0xb240e540ad927e 0x2aec1438b1f080a 0x17ec19f84bd0dde) (w 0x2b62d080ad024f 0xa4641f87f50585 0x33c161c5fb03a5 0x20ac573445b8b42)) (q (w 0x241c12788d3168e 0x16ac43589371272 0x1dec56a8a270f7e 0xa1c49180ad1282) (w 0x39f225ec5a1067e 0x4430583d50c56 0x384180875b07ea 0x289c3df834b069e))) (q (q (w 0x21410d877b10e2 0x22c184875a8023 0x99c1d883d5072a 0x12f404280111cfe) (w 0x289c40887670822 0x250422d89330b56 0x2b44918939126e 0x12c411d889c8023)) (q (w 0x1c8c148811108da 0x167c19f80cf1266 0x1dc1ea408b9272 0x78a0e1c3930386) (w 0x1e346498789096e 0xecc38a871710ee 0x4ac0e1826d0762 0x18ac36886d30222)))) (q (q (q (w 0x2a643b7834f0696 0x204410d8547039a 0x1efc0c385ab10f2 0x1bea0e1c59f144e) (w 0x30242cb871710ee 0x1e240f180b90bb2 0x151c1d883b30f1a 0x16ac43588110b3e)) (q (w 0xe5205cca2714a6 0x4ac1a18b3b04ce 0xb0c4998723010a 0x70c1b7836b0172) (w 0x1efc3b38187115e 0x2504045821b144e 0x168401a89231272 0x442cf8547015a))) (q (q (w 0x17b2008c93f126e 0x22e0e685bf165e 0x148443587bf049d 0x2b63c185ab144e) (w 0x1a6c33389f90e55 0x227406789330966 0x2eec29f86c5055e 0x212c38885d10e8a)) (q (w 0x2e631185ab10d6 0x211c3ac84450911 0x366c73f820700ee 0x4bc34d8bb905c2) (w 0x242598afb01ba 0x16042308933113a 0xdbc1b58b59090e 0x24f431180b9168e)))))))) (q (q (q (q (q (q (q (w 0xa1c388864d1272 0x1fd42d5884b067e 0x49c2d08011107e 0x172449940b98b42) (w 0x8c45a384870b02 0x24e449e821b0c46 0x17ec01d4127867e 0x16840088923024e)) (q (w 0x1dd40e240b98172 0xe6a0e1c461024f 0x2b4491423183de 0x2d1a127c941015b) (w 0x4449c824f0462 0x93e05c833f0b42 0x148c29f853d1269 0xd4423284e50222))) (q (q (w 0x1efc18586c71206 0x2acc1f58ad5144e 0x250410d877b10e2 0x93c05c89231272) (w 0xe0c2368934849f 0x24e2136c1eb076a 0x2d1a056c941015a 0x4419f80ad002e)) (q (w 0x2e4127893d0b42 0x2b63bf85ee8023 0x24fa05cc01f0ddd 0x2eac3da40118022) (w 0x29043da424f8616 0x4451389c911d6 0x1b9419a89348523 0x23ac32682911266)))) (q (q (q (w 0x204449e89371272 0x20fc40487f50b56 0x17ec06a42af8022 0x139413e858681ab) (w 0x6d45d682bd0882 0x358c09480d51266 0x1fd4157801f0b3e 0x24e449b893d107e)) (q (w 0x1b9400840d591d6 0x33c1b9893285c3 0x204449c8937127a 0xc0641f87f50b56) (w 0x70a184c77515cd 0x1934180433583ce 0x4406a86e5126a 0xcd411d81de8603))) (q (q (w 0x7342308009025e 0xd0c27d81fc8687 0x73419f80d5050e 0x290447540d58602) (w 0x3545a181d28603 0x7743da43438022 0x86c3a48cbf06a2 0x24f4499835d0616)) (q (w 0x20444918939126e 0x1fd451387bf0b56 0x4406a8343107e 0x1dc5d98d6e83bb) (w 0xc2c10d898d06a2 0x24e449b893d1266 0x1fd451387bf1246 0x73406a8373907e))))) (q (q (q (q (w 0x3561a181dd0b3e 0x289c4e480cf0601 0x77600886e5126a 0xc062bc89f91865) (w 0x29145d5846d11d6 0xc2c2e88711067e 0xaf4272814c8687 0x289c4e48129101e)) (q (w 0x1744180414d9246 0x13940c185e88603 0x1c8c15e89f90a7e 0x534475830108da) (w 0x24cc3728935036a 0x1744388833f1272 0x4441f87f501aa 0x4c747418383ba))) (q (q (w 0x77661f832f101e 0x2ccc0ea8b67039d 0x1c8a045c08b0af2 0xc0423688b902c6) (w 0x1c4449c89330686 0xcfc0e688390b3e 0x289c3df89230116 0x58e06a80110306)) (q (w 0x24d42cc841d08d9 0x24cc10d83510dca 0x1efc19f8939127a 0xb0c491830b144e) (w 0x356008816301aa 0x58e15785fb06fe 0x24cc3a4830f0f69 0x204449c8937127a)))) (q (q (q (w 0x58c41f87f50b56 0x30e20b1c0110c9a 0x4a422082bd1782 0x24dc49e88eb12fa) (w 0x24cc1f8883f0fea 0x35449c859f18e2 0x22e20c1c1630bf6 0x1d04404885f0736)) (q (w 0x24f44a080cf036a 0x11e2157c0d5126e 0xabc0c14301825e 0x58c2cf801f039a) (w 0x17ec0e983728307 0x60c0b1859f039a 0x60e0fb870282c7 0x24cc37289350986))) (q (q (w 0x23ac7b088d30522 0x1fd4491830b02c6 0x3544a0893d0e82 0x7de0088a270ece) (w 0x9941ca872701f1 0x11b41a882110b26 0x1efc491830b0462 0x289c3b386e5126a)) (q (w 0x4406a81630bf6 0x16dc4994231867e 0x12ac38181d50986 0x8c40fb81cd0b3e) (w 0x24f44a087410fea 0x356008816301aa 0x4ce0e68ec50265 0x168c118c4d103a1)))))) (q (q (q (q (q (w 0x2ccc76185ed0b52 0x440b181cd184a 0x43c65c85ba855f 0x1ac2f8410f83d6) (w 0x15e461981ef113a 0x1b9449a846d0b32 0xd9c08881d31266 0x24f410d8d2906a2)) (q (w 0x248c18581f71272 0x1efc0b185fb067e 0x1ae00880d5144e 0x7de49c828b11d5) (w 0x1f32145c2af00d5 0x1d3c3c442af8c4a 0x2142cc812b03ca 0x24cc0ad88af06a2))) (q (q (w 0x24e449e81d30436 0x289c3df85d10bf6 0x248c18581b10b3e 0x58c06a806b0516) (w 0xa440e980ce80d7 0x12e435740d58bf6 0x56e34084bf089e 0x58e38e855b18e5)) (q (w 0x74e0e685111ac5 0x74c04fc2ab013d 0xcfc03580d50586 0x1f7c1aa8a6481ab) (w 0x13240ad8ec305aa 0x1ac06a80110bf6 0x1b646fb40d58586 0xe540b28f390752)))) (q (q (q (w 0x2aec5f182651b16 0x25020adcc070cfe 0x24dc49988eb0232 0x1d9c0ad86e5126a) (w 0x46618585fb144e 0x9dc32f829702c5 0x193401c839504ca 0x4408c892282c7)) (q (w 0x40208cc06b01aa 0x4242ea85450486 0x4a440d832f1756 0x5642cf893711d6) (w 0x1efc2d58879035e 0xfc4a0830b144e 0x358c49983f10556 0x4642cf89391246))) (q (q (w 0x35403580110de2 0x11040aa8d52807f 0x301c33f89ff17c6 0x2b9c11d83908203) (w 0x217c45b81011056 0xfc441f87f51012 0x354494892b124a 0x1b9449a82870bf6)) (q (w 0xcfc0358011007e 0x262c113889c8203 0x20ac573823b0213 0x24dc0da885f1172) (w 0x7b427d4119926a 0x20240ad811882ab 0x17ec513883f0ece 0xc2c19f86e5050e))))) (q (q (q (q (w 0x35403580110202 0x70c45c4101807e 0x73449b81b510be 0x20fc404859f003e) (w 0xcfc01f82870202 0x1d6c116403f81aa 0x1ed41fd88af0256 0xc2c10d808506a2)) (q (w 0x24e449b89331282 0x1efc2d588111246 0xec00880d5144e 0x40601f806b0bf6) (w 0x18d41ed83dd07dd 0x934095875b1066 0x12b46948351115e 0x24cc185821b010a))) (q (q (w 0x1efc4918939126e 0x21c441f87f5144e 0x1934080859f0ef6 0xfc03586970de2) (w 0x58a01fc01101aa 0x29141b3836d06d2 0x7ac45c846d01f2 0x53459988eb03de)) (q (w 0x21e401f85a5184a 0xcfc49a87bf0b56 0x56c4a082e1036a 0x248c1858a270ece) (w 0x4403580d50bf6 0x7dc00b846c810b 0x86c1a886e5126a 0x1ac01f833f1272)))) (q (q (q (w 0xc2c0088a270f7e 0x1692042c0851246 0x1ac01f8085039a 0x33c47540118022) (w 0x23ac5ba8e3e807f 0xcd2035c0110112 0x35645c80858382 0x24ca080c6e90021)) (q (w 0x24fc49b893d064e 0x40449a806b0233 0x4404488ea80d7 0x7bc08881c4829b) (w 0x8441ef812682b7 0x7bc230815b06a2 0x289c3b687bf1172 0x49e49f830b126a))) (q (q (w 0x248a08ec11d118d 0x404035814d024e 0x56e0ec8c8080d7 0x6544698a730669) (w 0xd743b685d91172 0x73449f8937019e 0x534491830b0b3e 0x1a142ab416380d6)) (q (w 0x1ac00f81268383 0x1ae4918163029a 0x1a142c08a4d1865 0x37dc3628956824f) (w 0x24d45f383c50b22 0xd4c2cd86e9041e 0x291419a846c82c7 0x1bfc43987bf140a))))))) (q (q (q (q (q (q (w 0x250449a86c70a8e 0x58e19f81630dd2 0xcfc0b18085168d 0x1e6c1a64163927e) (w 0x1c041d482470072 0x37dc09581231a52 0x22a43df87671322 0x207440888150d8a)) (q (w 0x151c2c885db12ae 0x1ba4107893517ce 0xc2c2ff83530b36 0x262c1e489348247) (w 0x48e09186e91282 0x242c2812f01ed 0x99429d8a050cc6 0xea418d833b072a))) (q (q (w 0x2fdc164823e81ef 0x29644ff8abb13f6 0x1afc37d85f50c42 0x3dc6fb8a950d8a) (w 0x20543b388851322 0x16442ed881d1022 0x83c49a8be70a8e 0xd4c33f859b0dd2)) (q (w 0x3de1858011067e 0x1ba44a083711269 0x234c0918b4701ee 0xcfc49f893702c6) (w 0x534491806b0022 0x214236862e81ef 0x24b2091c59f067e 0xc2c09181df02aa)))) (q (q (q (w 0x3de0a680f71246 0x1c4410789f917cd 0x48e2e8859b06a6 0x22e423689a51099) (w 0x1ba449a8017168e 0x48c097c33f1282 0x53407b89230022 0x462035c93f00d6)) (q (w 0x3de49b893f0226 0x204407b81011269 0x162a07bc92315e6 0x250448184e50b52) (w 0x24d43b688b90382 0x3dc18588eb0202 0x248c3bd8ad5127e 0x240a089c0110112))) (q (q (w 0x3a9c4a087251c22 0x24d43b688b903de 0x2b5408988d30202 0x224475893f0ef6) (w 0x3dc491830b0022 0x149c75f8c8481ef 0x110422b84e51266 0x44e69e85b30b16)) (q (w 0x176444984a109a5 0x151c46981df032a 0x66a091c59f126e 0x58e4a0814d8d8e) (w 0x24dc2a381230226 0xc2c49e859f0c9a 0x73441f88090fea 0x48e0e081268227))))) (q (q (q (q (w 0x250436383fd0f29 0x21e445c81130246 0x24fc1858af30eda 0x1ac47585ff1246) (w 0x3dc2cf80110112 0x1f3c5f3820e81ef 0x12842c8816306a6 0x24d40b785470dae)) (q (w 0x193457988110202 0x248c07b806b0bfe 0x44e49b8011127e 0x48e3b680171171) (w 0x24fc07b8101126a 0xc2c008808911d6 0x40608980899246 0x132443081f10a81))) (q (q (w 0x4ac10c83508227 0x24fc72d8820824f 0xe413381270eb2 0x1b146fb83a9072a) (w 0x2b5436186bf09d6 0x289c3bd87bf0ece 0xc2c2cf85ff0c9a 0x248c035803b0bea)) (q (w 0x3de00880f70202 0x24dc4a085470299 0x3dc49f859f0c9a 0x1ac00885ff1246) (w 0x351a035c0890202 0x1b8c035408983da 0x4cc2be40118022 0x386c4de8ca680d7)))) (q (q (q (w 0x16a438185bb0bda 0x406094813881ef 0x44491803f0616 0xf94060412b801a) (w 0x40600881008183 0x1684372812b1269 0x23c406688f48257 0x27c2066c5a10022)) (q (w 0x8440038d4300c2 0x5a4197810100ee 0x248c18580cd0252 0x1efc37289350256) (w 0x2066c5a1144e 0x24e449d844702ae 0x90c52d40018022 0x289c3df832f1756))) (q (q (w 0x1b3c475830b0b3e 0x1e0c07d86c708a6 0x1dec56a85f70d7e 0x9f40d941018616) (w 0xc2c0ac81011282 0x24e449181af0bee 0x1dec56a80cd1276 0x16440d940cd8022)) (q (w 0x24dc1ae84470f3a 0x259a080c77b15aa 0x25bc4b889490896 0x16ac425881112be) (w 0x4418581008257 0x4060668923019e 0x12046c6811106f9 0x4ce0088b75001a)))))) (q (q (q (q (q (w 0x32fc36184410b8d 0x24cc49d84471612 0x204449b8941127a 0x3ec3bd8ad50b56) (w 0x289c3df81330f06 0x248c18580cd0022 0x11e40e341018202 0x4e60e681339b8e)) (q (w 0x71c0e2830103f9 0x144409c414d89f6 0x3340808157839a 0x1ce44b440cd8022) (w 0x169c22381b28203 0x334008877b15aa 0x16220acc9230616 0x110446984e50b52))) (q (q (w 0x111c5848f610d86 0x250449e803f1276 0x1dec56a8a270ece 0x334008878301f6) (w 0x58e0ac89230616 0x1f7425286250ff1 0xb436684430122 0x24ec2238b271612)) (q (w 0x250449e893311d6 0x1e0c07d833f1272 0x58c0ac89230022 0x1fe417182ae8123) (w 0x1b3425988570886 0x22742298b090d9e 0x24cc49d8447164e 0x3ec49c8941127a)))) (q (q (q (w 0x58c04885550f06 0x4419f892302b2 0xd41d64091819a 0x734288801100d6) (w 0x91c10f8b3a80d7 0x1b3c400860709d6 0x6d4229802d0d86 0x24cc49d8447164e)) (q (w 0x21c419f89391282 0x2b54185878301f6 0xd6c45341638ef6 0x58a0cac94912ce) (w 0x1dec56a80cd00d6 0x7c2cf81591246 0x3802048c0110122 0x111c59f890b0d32))) (q (q (w 0xcfc49c893d1276 0x21c45138a531246 0x443c180fb0ef6 0xfc21640918122) (w 0x22e40f78ea6819b 0x33437489350eda 0x244037893f11d6 0x7d2066c9230616)) (q (w 0x30fc407818b0026 0x332009c32f0252 0x4e2066c0910dc6 0x4403788eb007e) (w 0x1be04880cd0dc6 0x3365178a5917bd 0x17fc47580130a01 0x289c3df89c90122))))) (q (q (q (q (w 0x35407c40139246 0x4449f82cd0eda 0x24d4037c6e300de 0xc2c00980910dd2) (w 0x1b8c01a40139246 0x53206ac09111d6 0xc2c03740f9839a 0x3542cf80911246)) (q (w 0x27420d40138026 0x219446784670332 0x16ac40883d705de 0x24f449b893f04e6) (w 0x2d2406a8091085a 0xc2c008893b1202 0x24437180131246 0x10ac508406f8e22))) (q (q (w 0x24041d4806f0b4e 0xc2c00880131276 0x13dc5a8406f9246 0x12ec0eb40918596) (w 0xf8209cc93d113a 0xeac1fd858305ba 0x1b449a8c5f1266 0x212c40889370272)) (q (w 0x1d9c6fe80d50b56 0x24041d8829f144e 0x24f403789410616 0x4c00889231276) (w 0x56622085cc829b 0x43c38189f31265 0x7ac0ac893f0317 0x9bc3348655029a)))) (q (q (q (w 0x24f449d89411bfa 0x1d9c2d588791096 0x3ec3bd8ad5144e 0x35400880130f06) (w 0x1be03789230616 0x6ac28580fd09ed 0x22e40a6c5b316a2 0x6aa0cdc30b0eda)) (q (w 0x16cc5a8809101de 0x66c46983a9127e 0x24040c983a911a6 0x4c491893b0616) (w 0x167c00f81cd0022 0x1e2c0f1409180de 0x92c319820710be 0x35b440184431812))) (q (q (w 0x19a42cf893306ba 0x317c09c80b7127a 0x16ac42588110272 0x4e60d8883f1012) (w 0x24fc09c818b126d 0x37f41d8865502b2 0x24040c9829f0cd2 0x3544a0830b04de)) (q (w 0x212c491893d1276 0x289c3b385ab10f2 0x1e0c07d877b15aa 0x1bc0e680110026) (w 0x227c49b40138122 0x15ac5a38e7880df 0x4419f82ab02aa 0xd447580131246))))))))) (q (q (q (q (q (q (q (q (w 0x9ac1d783948123 0x24e422383d881ab 0x24d429f86e90216 0x24cc25885370b6a) (w 0xc2c52281110902 0x1efc4918af31022 0x1dec56a8871144e 0x1ba459341398022)) (q (w 0x14dc2da89350dee 0x4e401f89330962 0xd4475893f067e 0x22744918af31022) (w 0x4451387bf0122 0x440ab801306a6 0x24649b803511d6 0x2274258803f1265))) (q (q (w 0x24d201fc8eb02aa 0xc2c49f876d08aa 0x23ac04880171172 0x2460098923006a) (w 0x157c7108571153d 0x4e6388869703de 0x234c37481e70299 0xe3c49c82ef0332)) (q (w 0x294c01a88eb127e 0x2d243bd8871144e 0x4c18589010752 0x4449d80911246) (w 0x64c0a688d282af 0xea40ab81cd003e 0x244491830b1202 0x24d20abc0111276)))) (q (q (q (w 0x22e43b6815980f2 0x24fc491830b02ae 0x234a0abc9370122 0x2914694826d030a) (w 0x61651387bf067e 0x2440ab8139168e 0xcfc491893b11d6 0x24600980350022)) (q (w 0x1ed209ccc0d0c69 0x21419f8a4508da 0x1edc0b3818c82af 0x219c3bc879104d6) (w 0xda41b686d510c6 0x64404288b902ae 0x289c3df86f10e22 0x111c36188eb1276))) (q (q (w 0x1dec56a830b0022 0x218c36a40858122 0x83c01683210e96 0x15ac24081651266) (w 0x84410f811101c6 0xd4c3888d29148a 0x3ec51387bf0de2 0x1b0c008893b0f06)) (q (w 0x4c3bd8ad50616 0x3543c841578122 0xca450d86d510ce 0x23ac04288d302ae) (w 0x42c49c84470002 0x1bc438880111276 0xc2c4388a270ece 0x248c048877b15aa))))) (q (q (q (q (w 0xb12000c0910dc6 0x24e4223826f0436 0x1e0c07d88711276 0x1c4400880858ef6) (w 0x24437180011246 0x291408884808003 0x55e371809081ab 0x9ac397829d0729)) (q (w 0x1b5450d88670f22 0x42c49c84470652 0x21c451387671276 0xe6a0c5c77b15aa) (w 0x7343888011010a 0x23ac19f86e108da 0x1efc491830b1756 0x62c000859f144e))) (q (q (w 0x1bc438889230616 0x60ab80110122 0x24649f816b0215 0x4400089230616) (w 0x6e40c484ec82af 0x77410381170fb2 0x1b0c1278a1b14b6 0x23ac36686cf08a6)) (q (w 0x42c49c84471282 0x289c3df89c91276 0x1bc43c180fb10e2 0x45e3bd8ad50616) (w 0x85c071802d1675 0x34a45228933043e 0x24ec4a0845301aa 0x1d6206ac0110002)))) (q (q (q (w 0xcfc493803901ce 0x11a42a840398616 0xe438b87630bba 0x1d744178eb5043e) (w 0x286c52d82070f1a 0x1b3c22986c301aa 0x42c49c84471282 0x204434b893b126e)) (q (w 0x289c3b387bf0b56 0x1bc43c180fb10e2 0x45c3bd8ad50616 0x4c00081571246) (w 0x1c5470040398022 0x42c22380851202 0xc2c3c180fb1276 0xe406ac923010b))) (q (q (w 0xbc0b140398022 0xcfc07c81e11ac6 0x167c00f81cd0026 0x248c00880010072) (w 0xbe0088923010a 0xe637281631269 0xe403580cf022d 0xbc491830b0122)) (q (w 0x44000877b15aa 0xbc00880d4805f 0xfac6268c8a805f 0xe62f080570936) (w 0x15e2f089831919 0x1ae26d82ab14f9 0x24cc258815f1139 0x5bc36b80cf1316)))))) (q (q (q (q (q (w 0x24fc2d58811126e 0x214097893e810b 0x248c47586e9126a 0x40098035005e) (w 0x1bec2128ad6810b 0x1d7441983d710ca 0xc2c3638e5b1356 0xbc2ff80130d2e)) (q (w 0x1efc2d5887910d6 0x289c3b3826f1a96 0x35600089411246 0xc2c5a383831bf9) (w 0x44000833f030a 0xd447589230026 0x24fc06a8937022f 0x4449d8a270ece))) (q (q (w 0x3e44754085810a 0xc2c09140d5806a 0x248c475893f01aa 0x2142cf8013006a) (w 0x3561c181d08027 0x78c38c80bb0bb1 0x1343c5865504c6 0x26ac59d820700aa)) (q (w 0x39c4808e5b024e 0x1b1c4818907063e 0x21e401a8b490616 0x2b543df8a530b56) (w 0x352c3c180fb0ef6 0x1d9c009893b04de 0x25044918011144e 0x24fc49b85470002)))) (q (q (q (w 0x24ec08b80850b3e 0x4c0088a270ece 0x2444000c02f0dc6 0x4e0008d8e8023) (w 0x24ec4a084471611 0x1f8c240402f927a 0xf9c0604035801a 0x4437385a0809b)) (q (w 0x21401a8010810b 0x194433380be8177 0x13244db849d0882 0x2b626480ac817f) (w 0xf42060c2c30175 0xfac4bb84990942 0x9bc441859d0882 0x24ec49c893f088e))) (q (q (w 0x212c0608923127a 0x2ec3bd88710b56 0x4403385a1126e 0xd5c09d82c0822f) (w 0x30408b8077013a 0x2ec5138a530b42 0x48e3438010822f 0x111c05f4117822e)) (q (w 0x2fe49d878301f6 0x2744f0819f0091 0x24ec09d80bf00ee 0x289c2648a530182) (w 0x248c49c87c7126e 0x168400881170176 0x2205dc0130246 0x10e405740bf951e))))) (q (q (q (q (w 0x115c6408a590fa6 0x3400440c1801a 0x48e3738010822f 0x361c3a440bb8176) (w 0x449e89331222 0x182a093c9370176 0x212c4d986a11e02 0x1cf431184b306b6)) (q (w 0x24fc44e81b515e6 0x2ec49189331272 0x44376812f926a 0x24f42d081270aaa) (w 0x51c1a241578246 0x44159893282bf 0x60c05d81571aae 0x234a0b1c5a1024e))) (q (q (w 0x248c4758d6f00b2 0x20fc3b281630176 0x1814245405982ae 0x1eb41c0416386c2) (w 0x223a0b5c1f1151e 0x5ac44e8f1d02c6 0x2ec49e89331272 0x49c39e8a310fe6)) (q (w 0x1bac008805902ae 0x393c36040598022 0x1f2428b412783e2 0x49e093856f0aea) (w 0x7f20abc8d71165 0x24440ef81638982 0x7340ab800100b2 0x1642d080011222)))) (q (q (q (w 0x40b5891082af 0x4ba0abc1570b42 0x1bac02c8157003e 0x1b9c49e80011222) (w 0x4fa02cc0011222 0x247c5a388b50ab2 0x4be02c8001122e 0x26c1558e4b1df9)) (q (w 0xaac097808500b2 0x4be02c808502aa 0x16ac40885c5126d 0x12c4501413f8176) (w 0x72c05380cb129a 0x177c40b8111038a 0x29e2d588110322 0x24d449b803f02dd))) (q (q (w 0xfe00881b10dda 0x80c0af8a73017d 0x256449b80bb014e 0xfc00886ed126a) (w 0x1d8a01fc085025e 0x32c4ed8d871316 0x24fc2fd80590076 0x2b9c09f8e0e814f)) (q (w 0xec49b80a7026e 0xfc00885fb00b2 0xd9c1c640bf810a 0x72c01383650dda) (w 0x32c481814705fe 0x11042728d45127e 0x2c2c2c8858d0b16 0x2b5449b80a7017e))))))) (q (q (q (q (q (q (w 0x20fc3bd87f5142a 0x2ec2fd80590076 0x9e042803f0022 0x24fc0658147084d) (w 0xb6433386188077 0x4ec49d89e10e5e 0x16449189391e3a 0xec5138a530176)) (q (w 0x1642d78011126e 0x104401682ec8077 0x250422380911276 0x20ec05d89231266) (w 0x32c01d800b0e7a 0x20fc50a8937127e 0x21401f8011004e 0x212013c0110dd6))) (q (q (w 0x2ed44eb402d8e4e 0x1bb449c89350a9a 0x22e405d89330026 0x20240428059002e) (w 0x2bcc43c83fd107e 0x9c008893f1246 0xd0401681628023 0x4404280011222)) (q (w 0x214711892c8027 0x440008911039a 0x5c02c40278026 0x2d52016c027010a) (w 0x448881cd151e 0x44042802d0186 0x5c061402d8026 0x24440e6805911ae)))) (q (q (q (w 0x9c01680850002 0x2302000c0110026 0x4645d88911d52 0xe2c000c1230001) (w 0x2e4458a86648027 0x1ca458b40178002 0x7ec49a8009074a 0xf1c28a825100ee)) (q (w 0x2e442fd86650882 0x37a449f40278002 0x1460f402d927a 0x5c5c88543004e) (w 0x5e49c80010bf6 0x227416c8d871031 0x8cc25a82d11ac6 0x24dc49c862300ce))) (q (q (w 0x2e4400b893d127e 0x17ec16b40178002 0x2eb2013c00108ae 0x24dc49c82591542) (w 0x24cc488893d11d6 0x307c000403b8002 0x3d4394858a807f 0x166000803f074a)) (q (w 0x784372803b1269 0x150c3328ded0882 0x9c00b8b910bf6 0x5e00b86e70002) (w 0x12840b7801b0b69 0x11041f58459092e 0xb7c2ce82730c46 0x24f449b8939088e))))) (q (q (q (q (w 0x16ac425893b127e 0x11fc39e883b1366 0x16cc19986de8037 0xee00083c31412) (w 0x5c00dc2650035 0x20343478734810b 0x28242d98b51145e 0x1652053c0010786)) (q (w 0x2dfc65f848302fe 0xb7c49988d30b3a 0x24f44758937088e 0x16ac408893f1222) (w 0x1cf44d98a271392 0x4ac132803b0177 0x2ffc399403b8e22 0x34f450485b316a2))) (q (q (w 0xea05fc0010786 0x40d48017010a 0x78405380be8077 0x5fa01dc0170076) (w 0xfe417e87e500ee 0x167400a82731636 0x24dc49c844711a6 0x24ec488893d11d6)) (q (w 0x1cf44d98a271392 0x11fc377851903c2 0x1e8413a4015927e 0x209c34d85950536) (w 0x20c1398623197e 0x24cc1ae80bb11a6 0x24f447589371272 0x16ac4258811127e)))) (q (q (q (w 0x1cf43f98a271392 0x1c44095801303c2 0x540008ded03c2 0x400b803b1bda) (w 0x25ac12e8978802b 0x20e05c801a8077 0x24e201dc03b12e9 0x29e4a0808584ba)) (q (w 0x29c0808abf1009 0x24ec01d8af109ca 0x413282830106 0x23941d483a48107) (w 0x5400b8083127e 0x10ec19640158002 0x20e0008ccb074e 0xe8c17582ff0545))) (q (q (w 0x162c075883503fe 0x17943e880410e1e 0x4a414c853f1186 0x1b9449a891b11ea) (w 0x6a4107864503c2 0x30fc2b440418002 0x26042c8807702ea 0xb7c05dc4410b1a)) (q (w 0x289c4e485ab1022 0xdd205fc1e1126a 0x26042c681750b22 0x2fc47988830882) (w 0x33402682650082 0x1a3c6f98cb703c2 0x5400b86e5145e 0x2ec44140418002)))))) (q (q (q (q (q (w 0x104478895d12be 0x24d465b80cd03c2 0x27242d588110dca 0x99400a8017144e) (w 0x97447d40418002 0x2fe2fb896c8177 0x10449e80a71275 0x2020c265002e)) (q (w 0xef400040a7862e 0x3361dd80008187 0x2075c2810001 0x2e4400041018512) (w 0x4ae1d080008247 0x2097c3a50001 0xf0c00041378746 0x4fe1d380008277))) (q (q (w 0x20aac1a90001 0xc6400041578506 0x58e1ce800082bf 0x20b5c27f0001) (w 0xefc000417f8782 0x6260098a1c830b 0x20c5c4150001 0x10ec000418d988e)) (q (w 0x66e21f80008327 0x20cfcdb70001 0x7a400041a99aee 0x6ce6f980008363) (w 0x20e0cded0001 0x11f400041c39652 0x75e527800083a7 0x20eccbeb0001)))) (q (q (q (w 0x129c00041dd8c5a 0x63e009818e83c7 0x20f2ccb70001 0x132c00041e9876e) (w 0x7d639d800083db 0x20fbcefb0001 0x13fc000421789c2 0x87e28480008433)) (q (w 0x203ac0750001 0x317400042279456 0x8ee60b8000845b 0x211fc5150001) (w 0x104c00042438a36 0x93e2948000848f 0x2128cf130001 0x1374000425986be))) (q (q (w 0x99e347800084c7 0x2135ca090001 0xc4c000426d96ae 0x9ce46f800084df) (w 0x213acd930001 0x3d34000427793de 0x9fe00987b284fb 0x2140c5430001)) (q (w 0x1f9c00042838a9e 0xa266658000850f 0x2145c8410001 0xc4400042918ace) (w 0xa661748000852f 0x20aec15d0001 0x97c00040a18142 0xa6e7af800084bf))))) (q (q (q (q (w 0x2146c28d0001 0x1a7c000427b84f6 0x62a58000853b 0x24ea009c01300a5) (w 0x32fc4994053802e 0x10cc220858d0b22 0x9942d588110bee 0x14e02080531272)) (q (w 0x4a41f88d750a55 0x25744a286e5126a 0x24f4029891711e2 0x5400b883f1012) (w 0x4f2020c04102ae 0x24e4441825d0882 0x10449e893b03c2 0x83a020c01704ca))) (q (q (w 0x30fc47540538806 0x6cc02980771222 0x1b9449a8a2f04ce 0x4f613a8a271392) (w 0x38407184290d85 0x4f404140e1823e 0x14a071c1c103c2 0x1dc09ec2890362)) (q (w 0xa1a0d9c911187e 0x24ec49c89410bee 0x5402080e3127a 0x16ac39e88791076) (w 0x308c4bc4015802e 0x308c48d404192e2 0x10411581291242 0x2c1a020c73d1076)))) (q (q (q (w 0x140ab80e38dda 0x1bb44a841c180ce 0x26cc4af895d13be 0x7044b189450e7a) (w 0x5449e80170036 0x34343827c8037 0x256436e85b48383 0x19c37688d508e2)) (q (w 0xb340bf829c84fb 0x9f609583a904fa 0x2bc427284470d85 0xbfc143c77b15aa) (w 0x24dc033800304fa 0x5c00a801b0382 0x250200dc0150dce 0x24f41358137021a))) (q (q (w 0x702086c93f03c2 0x277c032893304ca 0x24fc08682ff0bee 0x1cf44d9893b127a) (w 0x5400d89390b3e 0x5600a86e7002e 0x83c58b81651661 0x5e14c80c30dde)) (q (w 0x30dc26286430ad9 0x13cc775401b962e 0x12842c58a2d0ada 0x24fc36b88d90b22) (w 0x334107801b126a 0x16ac40882910532 0x22e42ac893e8037 0x13d471789d50ec6)))))))) (q (q (q (q (q (w 0x6c0fb833b0dde 0x5409b8291002e 0x162c2508278802f 0x1bbc20684ef093a) (w 0xcac690844d07d2 0x5400b801b8156 0x25ac4cb894c802f 0xbe452e854711f2)) (q (w 0x2cc42c6410d926a 0x16bc107845f02ca 0x7060ab81230186 0x190c63c822107d1) (w 0x3341078165048e 0x55c0918af109de 0x88614c81370382 0x1af2084c2ab0211))) (q (q (w 0x9e621489211986 0x9f6091810915c9 0x88413e820b0799 0x20fc404810d0382) (w 0x24dc00b8af109ca 0x55c00a8299026e 0xcac63240178246 0x1582086c0ab0bc2)) (q (w 0x1fc429e8495091e 0x162c57887730dde 0x347c07a80a703b2 0x58c0ab80150522) (w 0x5400d8123002e 0x257c40980648037 0x88400d82868443 0xbfc0ab812304ca)))) (q (q (q (w 0x42449b4017802e 0x6940d080da8037 0x16b414140db879a 0xb4412a80db187a) (w 0x3d43b9820f0b16 0x86401f82891382 0x90c06dc13f04f6 0x5c00a82990bf6)) (q (w 0x12442b64109804e 0x83c029858f09f2 0xa2409f80f50ee6 0x14e14c803f0106) (w 0x2e40848017002a 0x90c09180da802f 0x2d0c14c802701b7 0x1272084c017002a))) (q (q (w 0x4342f082c9082e 0x28bc1298ce507da 0x1fda086c47f0dca 0xcec0ff81770f5e) (w 0x69c3d74177819a 0xcc411081790402 0x840bb813705fe 0x3bf4108823d0056)) (q (w 0x316c310870b0922 0x1abc356820f0942 0x27c37282991c4e 0x24ea010c05304ca) (w 0xb24690844105be 0x339434980710042 0x43402b83e507ce 0x1b9414c805304ca))))) (q (q (q (q (w 0x5c04f800d0212 0x5404f8d63002a 0x83c0b281708043 0xae09b86e503ba) (w 0x18fc082847b07d1 0x14713824709fa 0x2bc407a84f30056 0xa643728193160e)) (q (w 0x3ce4146801a80e3 0x13cc015807102ca 0x14c5788b0701ea 0x5437282990326) (w 0x4160848021002e 0x4146b182ab00e1 0x5400b81090042 0x9bc2fd825e802f))) (q (q (w 0x24da010c123043e 0x7e2065c93f0196 0x2c1a082c0170dce 0x55c0e0845f03b2) (w 0x96416841098b5e 0x118c376810902e3 0xd920bbc0210dce 0x69e5728215044a)) (q (w 0x1bb4583815f10b2 0x1b9c010815502ae 0x1ec44b241f982ee 0xb4411982ff1026) (w 0x5dc0fc893f027e 0x84373877b15aa 0x704066801a83f3 0x75c09f81371e72)))) (q (q (w 0x1b9c0fc81a302ca 0x250436388048037 0x17dc578817709ca 0x358c49c80d70556) (w 0x24fc49d81af03c2 0x8437381050036 0x248200ac017002a 0x5a200bc91904ba)) (q (w 0x20b45d3402192a6 0x2b8206bce970552 0x17dc64a41059162 0x83c0bf81e282ef) (w 0x3c7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15772000413),(6,1695883),(7,14161666199),(8,6774894322303017365448324221698062),(9,32040334496790677406572567),(10,126458870874158),(11,76170812957712806169722922),(13,72846267142974892679741472),(14,26599578134303431016497166),(15,1761313),(16,819702963084976142),(17,1058469619772219438),(19,129208052998190),(20,87420973473905),(21,5132066196709851399519840832421934),(22,13577920662906461806640),(23,13356577748428913426506),(25,1008923428546789520),(26,113811735699502),(27,13208949749344904355910),(28,7261726632733512506316498951528486),(29,76171477301772560404144170),(31,12215206034),(32,343045836670709795147665844251237298733087),(33,9298276029016866521177),(35,557135888315051691075982991500),(36,1062963870932803631),(37,114905475416096),(38,1139547611030438101),(41,8892384612296860975150),(43,623997044324487281514292871375),(44,1139541010067906730),(45,68010047315152665858064526),(49,1139547611097399374),(50,58830449164330),(51,9150666050926625734753),(52,57181517660198),(53,1085491215993020462),(54,118208171581585),(55,113647291730119498471891031),(56,5050916749138848366426670671052846),(58,129207784284206),(60,1761327),(62,7933054828629254611086),(63,240186966941230172021448769553),(65,1053955574717562926),(66,1035896641356128298),(68,64684246689392452439253131),(69,1139547610023182369),(72,1135043461244567602),(73,391843406298734606),(75,454634856566621551944209781992469311930382),(76,123705662603297),(77,87420906364974),(79,1085481321864765486),(80,1040449173210783790),(81,8671005660219421483147),(82,76170591488721168286089246),(83,12148170899),(85,113809051148334),(86,1085491219147260046),(87,5829819724262903169071),(89,7600707155339020124207),(90,7600770205733803311151),(92,136354878373921),(93,76168156315814518902308894),(94,1396146123604934675),(95,1135033558256935011),(96,76473229100785262769782831),(97,16980091061),(98,65288783350142316842197135),(101,1117019166458962054),(102,12685058205),(103,13892837422),(104,534855084593329391959903723654),(106,8892344040315849670689),(107,487304290122605574296286467690242938953738),(108,37222116261340327874500438414266073222),(109,596758131666311814872449663022),(112,111834272426507666664382483),(113,1053955574784475274),(117,15772000427),(123,9187559536326809485469),(124,123155972997153),(125,3416427),(127,100615985356846),(128,15771984011),(129,1085496714423746606),(130,76171182126845789058220074),(132,5132063720829772837766489886253102),(133,128658296438834),(134,626472924403040015018311794734),(135,1121520016166215837),(137,626472622171607639257175547951),(138,623996742093032377857737351310),(139,13892731014),(140,9150666047629633970208),(141,9187564042676491460815),(142,9150269673679834505239),(145,15771983918),(147,136904298455185),(149,12617924778),(150,14362468491),(151,1540266),(153,1053955573241077806),(155,1540274),(156,36271907132028932963270696),(157,16980091037),(158,11409670190),(159,1458346),(162,527426233476203905599208038538),(166,9335016374982122119321),(167,58830784421895),(168,69520835506133846121111594),(170,11611234350),(171,11476754478),(172,704559),(173,581901642195285151054128373793),(174,14429708334),(175,12282388627),(176,8892344067253883641887),(177,12685041835),(178,132503030800430),(179,58830448975883),(180,17594266599438),(181,11611234443),(182,1360118426701742121),(183,1117015858729320480),(184,100617126494254),(186,113809185431598),(187,7261726632733512488302100442079335),(189,123705796837409),(190,37480648475195075696345126),(191,16980091053),(192,87421443268753),(193,136904298438801),(194,12684992669),(195,93696215596118192817561625),(196,1008910230916923488),(197,128657021624367),(198,139104932823221),(199,126115634181390342),(201,12214951982),(202,579425459220892948674533580814),(203,129206509297815),(205,1139539360531693615),(206,8053899350),(207,846776797584769175),(209,132503030833198),(211,343045836812815443501566690359688878538798),(212,846776797584769170),(215,123155906756641),(216,11610996782),(217,86444911482948584764342303),(218,126458200178759),(220,17594266632214),(221,1288047087694594062),(222,360331405596942367),(223,10551893420373029634070),(224,626472622171477015074423791662),(225,1515701),(228,113811735699591),(231,86871888822305),(232,86871888756769),(233,103364227547182),(234,86871620321313),(235,100617327837352),(236,13557530771),(237,569520125813064405312535650375),(238,16980025522),(239,123155772473377),(240,123155906789409),(241,139100301885486),(242,16980295837),(244,103366375030830),(246,6973693518109889052719),(250,103366375063686),(251,138550546153628),(253,463918595677175822),(254,123155504037921),(258,118211057279118),(259,222104838832168),(260,7261870192064704909931283600498710),(267,128654806958127),(268,15772123182),(271,15772041262),(273,34348054017427171135392282694402146976729989259318),(275,12282314903),(276,127004935774254),(277,4464548962832469975062),(278,100616723824797),(280,8301989711199870353441),(282,127004801294382),(283,117661637206151),(284,596756922740501221188371529910),(285,12617777311),(287,129758144512046),(290,129206979256466),(295,128656686080047),(296,12617703571),(299,128104447197230),(302,563012083009773610),(304,355810211233259546),(305,15772074123),(307,131957302051020),(309,16980000925),(310,16980091048),(313,132506923581613),(314,16979959978),(315,139103321907373),(316,916151800548456154392152391734),(317,15771746350),(319,1992482575180009390086),(320,1135039063265132590),(322,436892599731879950),(324,1482922),(325,14362951868),(326,12147990675),(327,1053936882281431087),(328,94018043166766),(330,13652112885100960956434),(331,990895284329644189),(332,1085493966248714286),(333,100617327558790),(341,132503030603822),(344,8264938575075259826209),(348,1085496718316118062),(350,47834259308566),(351,1360113478899417126),(352,1360113478899417102),(355,97318256042030),(356,97318255845422),(358,1135043461647253564),(359,32340795046248860879224838),(360,96768433111086),(361,136905037275306),(362,1121528812326428718),(365,14905478146905801613352),(370,4132304886632550826000),(371,2170354015201515107819704578990102),(373,97318121644078),(378,797231703320035375),(379,131953543487535),(380,846820507706706249576388157522),(381,15704318051),(386,139104396075215),(387,14020088512495348850715),(388,716158662683476102),(394,1085481322938507406),(411,5801338654073886930349219314401311),(412,35364179619045444489150503),(414,75264192573692292235722913),(419,7785300018),(420,846783329437295936797848035379),(421,1396146674501828646),(423,1396146674501730326),(424,1396146124410372118),(425,139104395567159),(427,131951059410991),(428,1139534415280111823),(430,131955220553809),(432,11142482000992471924750),(433,4169428061659701960721),(443,14765629579),(445,69520835506151994505420842),(450,995357646566129743),(452,72846304045474638944608302),(459,1693422187489067096),(460,66526292402201),(463,76170960720867713996783754),(476,1892472),(485,614091104866986619638005358607),(487,76171514199766513856815311),(489,103915459821614),(490,463901001343385614),(514,1139547061341741232),(515,1139543212648104117),(516,8560329705973458714759),(517,8523328116583991533599),(524,720662261974933565),(529,8892380109248801128494),(531,87421241925767),(532,1053968768856514614),(534,9150666051479133601824),(536,8486322022506594091054),(537,58830449360938),(539,1040455223813464266),(540,1040445326933696657),(547,15705358435),(548,1134973634135023676),(554,1139547061341659351),(558,1040428282355720238),(566,100065759387671),(567,563016481458970684),(569,118208171483271),(570,343),(571,101716235460654),(572,87420973473838),(576,113810125013038),(578,936862535235395630),(580,1504246261309063182),(582,936862532081082414),(585,8892371099300633321518),(596,927828387811295254),(611,1085468126920122414),(615,463901001410535438),(616,123709286916241),(619,87421241876526),(625,7600882804521855770671),(628,1040428280677720110),(632,8633846428353745231919),(640,1892438),(642,113652235457531251960594505),(643,76473708666594335317909675),(647,9335174030111171772494),(648,113810192195630),(654,932341891030196270),(656,3416435),(659,1540279456911474710),(661,1540278906820018198),(662,1085494515199189038),(664,8486511197880870289497),(665,116010692018355),(672,76473708761182572010143791),(681,128102769434758),(682,123705729622062),(686,87421241925678),(689,14020520860264505942123),(697,136903761952921),(702,932331994753646625),(703,1121520013012050065),(704,139103321661585),(719,704545),(722,136905372737696),(725,413),(738,7140032177226189398194071995605024),(741,100949106358957323512569887),(743,355810211233259542),(745,1085454381278830623),(748,544988887400505424),(753,9335174029561348718773),(754,136901614207129),(776,72846488553457116522037415),(779,9298086833846011830353),(780,72846488503903778604712080),(782,9187564045424532250829),(800,15100747921),(807,139102315069473),(835,13893034119),(836,9335137989766931775669),(845,1657386792527921232),(846,1657386792527921200),(849,1504313881341321230),(851,5111781306087448420074736876699680),(875,12987052816778924843040),(878,1080987069696835665),(879,76473708756678421285077164),(880,30790016974870),(899,128657223434375),(910,1711436585663037500),(915,15100797085),(919,59380809392170),(926,424),(929,106390084357094681826557981),(931,129206039322771),(933,213856219643910),(934,8486466158039661658246),(936,1053960524130312330),(940,222652312666118),(941,224851335921670),(943,129206576603334),(944,9298276032309361516649),(946,3514655),(949,68727597629496),(953,132503232192558),(954,716156463526002822),(955,8486430115495793778730),(957,420),(958,3383583),(960,16980385994),(961,416),(967,8892393607402762928297),(969,216059672625224),(971,123147517157401),(977,132506252378321),(980,1135037413930401981),(981,2744623),(986,2039894),(990,129207784562827),(991,3547447),(995,1117019163707097185),(996,15101305032),(997,65289410557456870878118033),(999,1139543212648169641),(1000,1121512319182250137),(1008,13208413748962376736809),(1009,100615985488010),(1014,1116996623853338792),(1016,132505983983792),(1018,3514703),(1024,58830784872486),(1026,7785431122),(1028,3514711),(1031,10551929453568162258970),(1033,1053968771675086944),(1035,436897548205293590),(1037,396364600662482975),(1039,34155733486843123370377230),(1042,123705729622155),(1044,24181431311148993462222862),(1053,3481963),(1055,428),(1057,83566574952471),(1064,68727597662268),(1068,128656686112915),(1080,3449191),(1082,8892344070006086434985),(1086,4543794596931473715751632397009032),(1089,58830784905258),(1092,26391433527334),(1105,76169927396920719559032864),(1113,9150666050929377599622),(1118,515045622238861879591110434838),(1121,8634085150470546735193),(1122,37783396411922746716946464),(1127,12987588814957059964960),(1132,544988887064903712),(1133,1657439569421631536),(1143,1085481872090595501),(1150,9298240006267967348906),(1153,1666400589724663858),(1154,1630361895893024810),(1156,15101173899),(1158,128658296061990),(1159,4612212999513684181024),(1161,29319698144468883111936022),(1162,15772434637),(1174,123155772538913),(1185,7896134288640320413774),(1189,76171219020328988810018988),(1194,113810125013131),(1196,1117015867252736089),(1217,1035945575999725773),(1220,596758434119240261596547211430),(1221,138548934877277),(1223,129206509035667),(1227,103366957998188231465033759),(1231,15772278799),(1241,3481959),(1248,927828394523099279),(1250,14362951819),(1252,3547423),(1260,114363101986887),(1262,1035945567341592590),(1273,111230030490288337657126959),(1276,14832074848),(1279,1139543212648317130),(1282,15772336267),(1287,123705729687699),(1290,3514721),(1292,3449143),(1293,1612345298024603689),(1295,1720525),(1296,123709890896079),(1297,129207180583116),(1299,432),(1304,3481903),(1305,108203325476540737525309487),(1313,1013431422797676577),(1320,1013410532143898771),(1321,3547439),(1323,123707340349593),(1324,16980353224),(1326,9150593984536427307062),(1331,213310893555784),(1332,75264635254997320633229446),(1333,132506251952281),(1351,100616052662419),(1352,16980386002),(1364,100615985455246),(1365,1135037413930541228),(1370,13208332681418425950255),(1371,1053929181136314398),(1373,1139543212648317098),(1380,129206173802669),(1381,1053959974374490255),(1383,1040445877024571527),(1385,1085497268072218825),(1386,3449203),(1391,9298244509318241452204),(1395,87421711753366),(1400,128656954998922),(1409,1013429227600077003),(1411,1053959974374490250),(1416,118211661627592),(1419,14765711507),(1422,123709622419609),(1426,113808983597127),(1433,136904298930380),(1435,9298244509318241820880),(1437,1918659564040838266886),(1438,32340684347767820887670790),(1439,13208922725544895512623),(1441,2040035),(1442,1859767),(1443,136351656902713),(1446,14430060691),(1456,1139539913509298381),(1457,8265105228602035347534),(1460,1139547061006074068),(1462,1085491220020134095),(1463,1139543211977146575),(1464,15772303567),(1466,113810124955694),(1471,12987052816778052313120),(1485,8486466158589753508040),(1506,12618009843415447429145),(1515,4381495706021261461097490666356870),(1520,1802315),(1521,1139547610761756872),(1527,1139547061006074073),(1529,14020088512500718198876),(1532,132506990485680),(1535,130305953980587),(1539,132506923581645),(1552,1117015867454570701),(1554,15772426445),(1560,9298244509318174605513),(1563,14832697501),(1565,1540278906014392339),(1567,10551929453568162258958),(1580,1053957225595887754),(1585,113810192195729),(1592,1135039063265132751),(1596,13557629085),(1597,1666400588180938805),(1600,15772385487),(1602,12322934001327489499150),(1604,121510599155912),(1605,9298244509318241714379),(1618,15101190349),(1625,14765727957),(1630,14362493003),(1633,1116992771535577142),(1644,87421443268750),(1647,1058470167984726155),(1649,123705729720462),(1666,113810125013127),(1667,16980263112),(1671,14564344008),(1672,118211392823431),(1676,118208171499662),(1677,1135011021960085660),(1678,1135011021960126620),(1679,98416425255046),(1680,13893189774),(1682,118208238706835),(1685,1135039063399309484),(1687,1058472919917772935),(1693,116009148244110),(1697,14362951826),(1699,963870386017198219),(1704,1049465171377447046),(1706,129207784546474),(1711,11437373169657520111647),(1712,12617969311018801094687),(1713,123155906691105),(1716,1080994218401956011),(1719,113260301246479),(1725,87421443252359),(1726,1139547061005811892),(1733,1139543212648112304),(1748,1053955574516048010),(1763,1053955573241077907),(1769,1053969871657287846),(1783,9298244509318174744777),(1786,1085491220020134100),(1793,9298244509318174343337),(1801,1117024664621293736),(1802,1117015863091470423),(1804,1121528814004609245),(1806,9298240006267967209642),(1810,8892344068353730928655),(1816,15100805277),(1818,7600878300365559554063),(1820,113810192195723),(1823,15772278926),(1825,8486430102296889712670),(1841,1121528814205796521),(1849,1837537373954220104),(1866,1035951623716331725),(1867,1751930493697449994),(1875,1139547060267384985),(1882,891425031574052344718489354278),(1893,1823983689688825871),(1894,1139543212648169648),(1903,1085497268072161425),(1907,1010267275345448851108805279782),(1916,1085494517682217105),(1918,96768164479022),(1927,1121528812259319953),(1932,28110587807869520008265734),(1934,113259361722383),(1939,1085481323140030609),(1943,9298244509318241558704),(1946,129208052473995),(1949,13208350699117684908079),(1952,123705729720470),(1959,130304208887976),(1964,100949475365900790123339790),(1970,139103993340111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2517773 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x540fcc15d0ddd 0x8066e3847883ff 0x3fc01a801b1165 0x5407c81ff002a) (w 0x230c48285308037 0x24d439e88171076 0x10c4004826519b2 0x444013800d02ba)) (q (w 0x12045ba8d210882 0x12c2464035802a 0x3c2c58591006a 0xb5201ac0150902) (w 0x6842e18e1d0066 0x162c10781c50e52 0x14cc03a823f01e2 0x17ec48a803f0136))) (q (q (w 0x9ec10f82190512 0xce00a801b0246 0x11042448883128d 0x1f440ca8a590b1a) (w 0xac0f186dd127a 0x1574279801b0186 0x1dc07a813710b2 0xe7a025c0151a76)) (q (w 0x14fc0bc804507c6 0x12c0fb88a30416 0x2f140088ae70bca 0x34ec2ae80771222) (w 0x216427280f501de 0x9940aa829115e2 0x24d400d80830326 0x57441f88090fea)))) (q (q (q (w 0x4601a8033002a 0xaf440b81db1285 0x145834045926a 0xcc38380108097) (w 0x4600a815d006a 0xd2201ac0cf0029 0x9940328af109ca 0x245c04188130326)) (q (w 0x24d44a283f112be 0x57441f880912ba 0x4400a80350066 0xd653481788023) (w 0x14440e380330401 0x1b9c00881cd002a 0x5a447d40118036 0x44412883a910a2))) (q (q (w 0x127429e8077127e 0x164451087c907fe 0x2d3458b8a911606 0xa44377801109ea) (w 0x14cc5488090802b 0x54144813f05fe 0x162a00ac0270022 0x103424e805b1442)) (q (w 0x2ac3778d211606 0xa4200ac011002a 0x21d200dc1230ea2 0x2a442d18d2b05d6) (w 0x13d458b820f0162 0x9ec6aa823f00ea 0x6c041803f0512 0x17ec00886ef0326))))) (q (q (q (q (w 0x141c2c6401b802a 0x240c05f40338b4e 0xea409b82ff00ca 0x99449d803b059a) (w 0x139400884ef0066 0x2c1c578877b15aa 0x540c9803f0246 0xc201dc01b000a)) (q (w 0x2fe421e82c9058e 0x37d43e48aab166e 0x14bc29a803b0f46 0x13bc01981550a72) (w 0x64c0918b0715e2 0x5400d8005007e 0x8447540158022 0x163462c85e88037))) (q (q (w 0x1e8c4a58df48043 0xee0b186de8063 0x16e47980bb11e9 0x247200dc0770035) (w 0x23da00bc91b002e 0xea4166405b80b6 0x96c12a82d080cb 0x5605c80148123)) (q (w 0x73471882310be1 0x1ac06a81d48137 0x6d401b406b839a 0x8fc02c8280806f) (w 0xd62058c123043e 0x1104017404d809a 0x5c61f80771a42 0x24d441f876504ca)))) (q (q (q (w 0x1b9474a8b33009a 0x6cc00885fb0162 0x1b9449a883f0eca 0x543c180fb11d6) (w 0x24d44cb8336805f 0x169c00b81050dca 0x1d942bc86410042 0x2bc4272883f1012)) (q (w 0x2c404182650326 0x24d2026c0110bf6 0x2ee29f856505f2 0x1b9449a81b50a55) (w 0x169c00b804d1086 0x2ec010808304ca 0x20fc4048af109ca 0xbc2fd80b10326))) (q (q (w 0x169c02d8011002a 0x139413280bb0042 0x20240178af10106 0x4400a80b1107e) (w 0x14a00bc1930bf6 0x5401383cf021a 0x17ec06d40278022 0xcf2017c0270532)) (q (w 0x4dc0e18df51c32 0x3d410788090176 0x59441f84e509e6 0xbc0388af1160e) (w 0xa642d286e5004e 0x4400a8193002e 0xf3c08d8b6e802f 0x17b42d1809a804f)))))) (q (q (q (q (q (w 0x15e40e7402f839a 0x5c0e68e31005e 0x7e400ac011002a 0x1c9c02c8d1a802f) (w 0xb4c03a821f0432 0x5c00a80111686 0x70c19e402f8246 0x123421781d3079a)) (q (w 0x2a4451087c9090a 0x120400781b10b16 0x440878b750a22 0x4ca026c017002a) (w 0xbc00a801103de 0x24cc7ac889c80b3 0x34ec49e80771272 0x15540c98af1160e))) (q (q (w 0x57449a883f0fea 0x5746a384d680b7 0x13402d801080e3 0xc202dc015005e) (w 0xac1648adf0e12 0x2c1c07a8d3b09e6 0x5c0ae829900a6 0x1640388af10022)) (q (w 0x16c026802f002a 0x87c79a829a802b 0x54008802304f6 0x2a442798b68802f) (w 0xea416680238b4e 0x4474a8d6903d2 0xa6c09f82910dda 0x5c00a8687001a)))) (q (q (q (w 0x21d2015c0150dce 0x30c0f184f302ca 0xb24357402f9522 0xa4401781150f52) (w 0xa6c376813f1d2a 0x54343800d03d2 0x52017c0110992 0xac01780318dce)) (q (w 0x1bb400a402b802e 0x845ff8bee805f 0x55c00885a70b1a 0x5403281e88043) (w 0x12c00b802b0042 0x5c015802f02ae 0x2c1c02f813c8097 0x12c09f815f1a86))) (q (q (w 0x5400b802b005e 0x9dc0eb813e8097 0x54373804a809b 0x5c01580208097) (w 0x83c0e183648043 0x57c0d382c702ca 0xbc5788b0701e6 0x840ab8155002a)) (q (w 0x5e00b802b0096 0x4bc09f8d1d02e1 0x5c263804d045a 0xc400a80110096) (w 0x1bb401b893e8023 0x5ba00ac73d1366 0xbac44e89370976 0xb3200bc2291dfa))))) (q (q (q (q (w 0x6c00b820f03ba 0x44374893502aa 0x5e09b83a9043e 0x78449f826b0891) (w 0x4dc1d480171276 0x4da00bc21f127a 0x99c011821f00ca 0x5e00b821f194a)) (q (w 0x860e68e310af9 0x187c21a82570c95 0x8d420780ab093a 0x442fe80170522) (w 0x1ba45834017843e 0xae0ab80110047 0x42017c21f002e 0xca018c017085a))) (q (q (w 0x87c0ab8af109e6 0x87c00b83a9059a 0x5e09b802f0062 0x24f4237841917e5) (w 0x24fc07e826b1282 0x87c49d81af03c2 0x7340bd4031839a 0x21e401780170062)) (q (w 0x374a00bc13f0b56 0x2ac567820b1c26 0xa4418e8235081e 0xea017c1230022) (w 0x5c01780a70246 0x1104020403182aa 0x99449b81d9127a 0x48c374893511d6)))) (q (q (q (w 0x100431e8dd28067 0xee3e4858a806f 0xcc07a8123006e 0x29c10782290062) (w 0x5c0b1802f02aa 0x55c01180318022 0xc46d480110246 0x8e091801702ae)) (q (w 0xc66b182b10a39 0xc2019c17303a9 0x29c10782290042 0x860aa8011005e) (w 0x250449e8563052d 0x73449d81e1127e 0x7c0ab8b06805f 0x8c0108da90246))) (q (q (w 0x8600b81570246 0x8e153861b05a1 0x1ba449a801b0279 0x83a00dc0210022) (w 0x742018c2750512 0x4f41078175030a 0x8400d812f0512 0x3142bb8d0e806f)) (q (w 0x3c400081e1039e 0x1fb4107853301da 0x864144803f1382 0x194097400184f6) (w 0x5c01880370002 0xca000c01b0042 0xc7417580ed01e2 0x82c22e84770122))))))) (q (q (q (q (q (q (w 0x4400d81cd0002 0x1272000c021002e 0x103c055861f0846 0x20443a14017846a) (w 0x1df44a088d3126e 0x1dc49f88eb187e 0x6e79786151dfa 0x24dc4c585471189)) (q (w 0xa3400d40219282 0x48c2fe8493041e 0x184c24e403182aa 0x11343d489890d52) (w 0x4416482c71a42 0xc435340338246 0x17f4249820f051a 0x24d41d481550246))) (q (q (w 0x32943d486ae8063 0x1ba401980310992 0x48c2fe80170522 0x77409b80110002) (w 0x17f40088493041e 0x29c0aa80010246 0x124c10780170522 0x17f40aa80010022)) (q (w 0x59470140178246 0xae091802a8063 0x256400e80210795 0x6c16382ab01b2) (w 0xea447586a70252 0x83c19d80cd0fda 0x24d40aa81230062 0x244423a8d608037)))) (q (q (q (w 0x37bc3e48df50a7e 0x13cc27a89350036 0x1394015800510b2 0x40088af10382) (w 0x5c475815702aa 0x42200dc1370246 0x55400080110dd2 0xaa00ec0170246)) (q (w 0x74018820f014e 0x400880170036 0x83a00bc12302aa 0x13a41c48291051a) (w 0x7846b182ab013e 0x17f400b801f00d6 0x4008812302aa 0x40c3418610802f))) (q (q (w 0x14b4144820f0ee6 0x6e00b80110002 0x4fa00ec1a311dd 0x124400e4021802e) (w 0x4f4299820f0b1e 0x14b4041812f0512 0x5c00880010042 0x1b8c00886eb0036)) (q (w 0xf4c0cf40018022 0x4ba00bcb750902 0x28413a82810046 0x55400b808302ba) (w 0x40ae80a1041a 0xae4050401b8022 0x83400b808302ba 0x440ae80a102aa))))) (q (q (q (q (w 0x44375801b0002 0x25cc3b08f3a8003 0xd2008c92112da 0x267c1ea40178ae6) (w 0x449c89110eee 0x343bb401b84ca 0x76132817f051e 0x746be82a50dbd)) (q (w 0x1dda00ec0010036 0x99400085fb18e2 0x24f404280108043 0x439e89b31276) (w 0x4600e82650042 0x1a6a009c0130375 0x86c03b860b164a 0x24fc48883d50c46))) (q (q (w 0x26cc2d5884b1272 0x76333893d0e7a 0x5a2011c7770cbe 0x199c01640138026) (w 0x244400982b50cbe 0x1d94475864d1272 0x8c2d5884b107e 0x14cc09f40238bf6)) (q (w 0x4401180008057 0x2444519893a8047 0x26cc016c939127e 0x4011893d0e7a) (w 0x1adc2c0806e8047 0xd4444e80691172 0xd8c10d8623030e 0x23ac49c893f0252)))) (q (q (q (w 0x1dec50c85ab10d6 0x24442cf80318002 0x8c015864e8067 0x23f4095402b8022) (w 0x4a410d835105fe 0x17ec4758939005a 0x286449e873d1366 0x8c2cf89110ef6)) (q (w 0x4600080110056 0x4c03b8e3f1add 0x8e41f87650c9a 0x4488893911d6) (w 0xb609487b48057 0x2434313817d05ce 0x86c015893b167e 0x4447589391222))) (q (q (w 0x439e89b30e22 0x31c46b74011927a 0x19342fd89390026 0x244401ac83f0eca) (w 0x1ffc14a403791d6 0x4a459e875b0606 0x9c417380e1024a 0x111c10d825d0c4e)) (q (w 0x24e44a0893b167e 0x2444020c73d1366 0xdc47587830a42 0x460008011127a) (w 0x78401bc13b0299 0x22c0e681af003e 0x5b476582da8097 0x1cf451883d51112)))))) (q (q (q (q (q (w 0x99409f404d8436 0xc34181804d00a7 0x86c6af835105fe 0x4a43bd8a191272) (w 0x23ac00089110b3e 0xfdc167404d927a 0x974400862706a2 0x250449d8b3f0436)) (q (w 0x13400840599272 0x403c86ee8023 0xc0c365810a809b 0xb9c0708125167a) (w 0x86c315880102fa 0x24fc488893b167e 0x1cf44d988eb1272 0x2aea02dc77b15aa))) (q (q (w 0x3a5c416401b8036 0x90417382711d6a 0xd4c55a820f02fa 0x244449d84470436) (w 0x1c4434b88eb1272 0x1bc400d873d1366 0x442fd8001009a 0x20fc3b280128037)) (q (w 0x8e01180008027 0x136181836b0695 0x17dc3ac87e1040d 0x384092827104d2) (w 0x26cc0b483d50026 0x86c0268ad50e7a 0x3b9a026c77b1432 0x49412582710eb6)))) (q (q (q (w 0x5a426783d501c2 0x86c304877b15aa 0x276202fc73d1366 0x22744868065899a) (w 0x13403b807b1ade 0x449c893f0436 0x19c40288b3a809b 0xf543978433029e)) (q (w 0x13602688ea80a3 0x214438e846b1e31 0x1a6074827f064a 0x1a410e80191001) (w 0x1d940b481bb02ce 0x2b5435f8879107e 0x1cf44d985050ef6 0x214200cc5ab10d6))) (q (q (w 0x1d6c48b83251ce6 0x20471a811504fe 0x3a400c8077010e 0x330c48d86bf0a0a) (w 0x9e44908429123e 0x2b54026891911ce 0x1cf43bd886b1366 0x44000802b0b56)) (q (w 0xb41a840698036 0x43bd8a190436 0xfe41268d5e80d7 0x2ad43048eb50842) (w 0xaf43da406f8436 0x1d9461f87b480e3 0x3c3c4524075907e 0x20e046807b128e))))) (q (q (q (q (w 0x4011820f00ea 0x17ec008806904e6 0x17dc02f402391d6 0x194038405f8026) (w 0x1bc2fb86bb114e 0x3b2c3ad88310fca 0x1a5c016806b061a 0x286439e89b30de2)) (q (w 0x23404380770ef6 0xb6000807b0102 0xc8c50d8b3d00a1 0x6e41a7835101ca) (w 0x3cec400842101ae 0xb44a4894f0bee 0x17c043808d0102 0x26cc37886970436))) (q (q (w 0x43bd8a190e7a 0x1463108b3e805b 0x1d943788c3f0339 0x4ba032c02d107e) (w 0xbc435782ad1e9e 0x251c452820f099a 0x194046807b0106 0x4e2016c001005a)) (q (w 0x133c1ea824b04d2 0x162c272880480cb 0x29432885ad121e 0x1284712844111e2) (w 0x26cc01c8177093e 0x23d4000873d1076 0x1dc4798ab711f6 0xe472187b48073)))) (q (q (q (w 0xfac2108c7b00ca 0x2adc10d8f3b156a 0xb447988f511f6 0x1cf43bd89b315aa) (w 0x6c34b80010046 0x6e00880690de2 0x2442011c4cd02ed 0xa4c172401b8036)) (q (w 0xb626783d50492 0x24ca01cc05307a9 0x1c41f585d3062a 0x20c43f2806f0d76) (w 0x2340408ecb0eb6 0x1bc401c8077010e 0xd4417f830d0172 0x1cf43bd89b31432))) (q (q (w 0x4a434b80010436 0x4400d859f1222 0x2dc01640119272 0x23aa00dc6970ba6) (w 0xb6441440118022 0x398c2208d8b0942 0x27fc5f18265041e 0x455d867f0a1e)) (q (w 0x74396402d84e6 0x1ddc5b0807d0db6 0x30c0008357056a 0x994144401d80ee) (w 0x17ec00e88890073 0x1934009821b0022 0xc449e40138002 0x4e49c8013126a)))))))) (q (q (q (q (q (q (q (w 0x24e403582ff03b9 0x24f2009c0110026 0x76109888905ba 0x23ac00080130069) (w 0x178c02d40139222 0x102018c7110186 0xc449e877b15aa 0x4009891111d6)) (q (w 0x86c44440138022 0x1cf451882c08063 0x10608f80bc806b 0x3b2a01cc0390061) (w 0x1ba029c2b70082 0x1d6c3f2883305f6 0x1a5c0208087011a 0x23ac02786f10436))) (q (q (w 0x24ec011889c809f 0x17c03d80771ade 0x23ac39e89b30d2e 0xac009804d0de2) (w 0x16a011c0011272 0x26cc01884cf009e 0x1c443bd8a190e7a 0x2343f880628063)) (q (w 0x1bc4475818d00be 0x16c16c86970002 0x24e401187110062 0x401580130022) (w 0xe449c40139222 0x8e00889110002 0x2b43e2879706f1 0x6c03b80531ade)))) (q (q (q (w 0x1bc450c8d5f0492 0x24e410d80b90ef6 0x24442cf83210002 0x23ac0088013039a) (w 0x84144401b8046 0x24f2010c01b0022 0x4c01080238066 0x4c010804b0036)) (q (w 0xae02c893c8043 0x26cc488859f0252 0x23ac3bd8a190e7a 0x400d80210026) (w 0x30c2f180228063 0x4c00d80210062 0x203c28040118022 0x9b2009ca271392))) (q (q (w 0x994173812b0482 0x289c3df835105fe 0x7416d82be8043 0xd3c76583230042) (w 0x294c3df804106a2 0x236c45e401d944e 0xee2010c5ab1096 0x2cec18186e106d6)) (q (w 0x84c0db80870102 0x107c19c40238002 0x1b8429383470a06 0x8c07280e71876) (w 0xaec010866d0cd6 0x20fc404801d056e 0x24d449e81b70002 0x7600880130dd2))))) (q (q (q (q (w 0x24ea010c08d1265 0x760008021003a 0x24d4344854713f1 0x30c37484010816) (w 0x3be4266820f093a 0x1dc388889d127e 0x4371835300f6 0x44000801d0042)) (q (w 0x5a40948500803b 0x23ac008801d0047 0x34bc060401d9222 0xce37480108063) (w 0x23ac01980931269 0x8600088eb0042 0x404980770061 0x24d40108011003a))) (q (q (w 0x7648888eb0066 0x41c07e84f10351 0x234c0f981ab035a 0x2fcc1d485910332) (w 0x24f445c89f3059a 0xc64a0893f1276 0x44010899f0045 0xd3c126869c8067)) (q (w 0x195415d82b505ce 0x348449d84410cd2 0x212c51387bf00ee 0x43c180fb0b56) (w 0xcc00981b7127a 0x7401089410046 0x8ac49b40138022 0x1ba449a8129127e)))) (q (q (q (w 0x32cc5b640238dc6 0x37bc65287c907d2 0xcc00e80130046 0x4e47580110042) (w 0x244200ec4a10d45 0x88c36b40138026 0x24d448b8a5d11b2 0x4a010ccc3123e)) (q (w 0x1bb400940238dd6 0xe65f085ca8067 0x6d41308121012d 0x24cc6b789350952) (w 0x10641f87f51272 0x8c32680010066 0xddc588404d91d6 0x4a027c7c90b16))) (q (q (w 0x8c00a40538dce 0x56026801300a6 0xb0200cc0191009 0x24d416c85cb0f56) (w 0x1bb42208265080a 0x24cc00089ff1576 0x299c364810a809b 0x2c0cd874b05fe)) (q (w 0x1f1c1428b7f0006 0x2e41f8a15127e 0x11542d380391269 0x37c00589371266) (w 0x173c13081670fea 0x13449d8447107e 0x24cc00085fb1282 0x1bb4020400b9272)))))) (q (q (q (q (q (w 0x111c00c40398c9a 0x2c36380391276 0xcfc6b78939127e 0x8c00080150026) (w 0x85a005c8eb00a6 0x56000800d0536 0x31c4640871113f1 0x5434385fb00ce)) (q (w 0x4c00580530046 0x66009800b0d0e 0xe649f83971281 0x7b45cd8f27041d) (w 0x2405781d9099a 0x422b81970e9a 0x1bb43de823704e6 0x2c01185fb0032))) (q (q (w 0x8dc00a40198026 0x2c00980190066 0x350c06e818e8017 0x6f4220805507e6) (w 0x24dc0c884af190a 0x4e2cf801f03c2 0x3a9c00cce31039d 0x6fa011c00b039a)) (q (w 0x24cc6b7893d0026 0x4e41f87f50eca 0x2c2cf89110252 0x742c640338002) (w 0x234c58e85a90be6 0x6fc1cc83071172 0x24cc6b7893f1282 0x1d9409481cd0002)))) (q (q (q (w 0x16ac43c883f0fea 0x3094011800b0b3e 0x7637189110066 0x8c0f08037035d) (w 0x8e005801f039a 0x27cc07b857f039d 0x12c49d80131282 0x16ac42581cd1266)) (q (w 0x244409480010016 0xce00e800b0b3e 0x8c0df83990061 0x24440948933127e) (w 0x21e4425883f0eca 0x4005859f0b56 0x8a00ec01d0066 0x1762011c00b0096))) (q (q (w 0x20bc2c887930946 0x139427386310b16 0x358401c842106de 0x24dc2a3881b0ed6) (w 0x24fc1cc88b914d6 0x16ac404886b0dc6 0x24cc0118941107e 0x17fc005859f039a)) (q (w 0x4400e89110d2e 0x147c1c2858c803b 0xd7464281bd0882 0x35bc4998013126e) (w 0x167c41f87f5127a 0x38c404c800a8027 0x400581cd0026 0x76375801c8027))))) (q (q (q (q (w 0xf405a81a501a5 0x271463c800503b2 0x1284220858d1a86 0x7840d781bd03f6) (w 0x167c1f8801f039a 0x29ac00c4031811a 0x24e40e680010062 0x4c49985d3003a)) (q (w 0x10e463c40138016 0x13cc00781448033 0x73461b83e90b16 0x6bc0f08d63001a) (w 0x16ac43c802e801f 0x24fc23783a90dd6 0x115c49d86e3127a 0x25046b180130032))) (q (q (w 0x7600581e10046 0x4463886870029 0x8c009801d0bf6 0x38c400580990023) (w 0x46008800b039a 0x2c00f815b0489 0x1134618800e803b 0x13340118019003a)) (q (w 0x78400880130ba6 0xbcc35940198016 0x4400c801a803b 0x4c407e87ca8037) (w 0x54122800f1446 0x6bc266801f1306 0x78400c80110ba6 0x2c009801b0d0e)))) (q (q (q (w 0x58452185ee801f 0x7342e984cd001e 0x23ac00980110016 0x71401280b28017) (w 0x3c7401a400f838e 0x2cc68f81ca8023 0x152448940138002 0x6d445c846d06ba)) (q (w 0x60400cc519126e 0x98c37187b50012 0x35ec00c401b8016 0x1b8c3da800b0036) (w 0xfc13281508037 0x72c04481c68047 0x834147402f811e 0xc610b803f063a))) (q (q (w 0x34640044033800a 0x2c13180010166 0x1b9400c8934806f 0x1b9401740198302) (w 0x1b8c00580190012 0x142398b068033 0x2c00d80190006 0x4fc00380128033)) (q (w 0x2c0a88265007e 0x400c83570dc6 0x141ab80228037 0x437180190036) (w 0xa449e40198dce 0x6200dc1470396 0x152440b4023822e 0xa649b846d1172))))))) (q (q (q (q (q (q (w 0x60466c807706c1 0x24e4488821b0052 0x1b9449a8a2714a6 0x2c0008023127a) (w 0xa449a40238dc6 0x341468881350053 0x1b9c00c800b0046 0x8e4ee89328033)) (q (w 0x1b8c079858f0882 0x1dc00f812d0012 0x7340e281c7004a 0x7f201cc0190016) (w 0xf671c809d0eea 0x7140e380250072 0x6600c81cd0016 0x2cc66c40398232))) (q (q (w 0x562020c0070302 0x201cc0010072 0x604467404b80f2 0x20fc1cc8a151172) (w 0xe4005800d0012 0x12c49a85471222 0x13649b8019127e 0x24d470a8817126d)) (q (w 0x34146888111026a 0x640058039009a 0x6437580ca8073 0x1400d404d8072) (w 0x6e01c800b009a 0x207c4b188510311 0x162c22085911266 0x3cc49689590b1e)))) (q (q (q (w 0x4b41d480090082 0x7c00c80010476 0x7140e3802500ee 0x24f4005801b039a) (w 0x7140e38025007a 0x6600d81cd0016 0x18402e82051a85 0x6e005803f0012)) (q (w 0x6c37280410051 0x22014c0010016 0x1434068403984c6 0x2c5c60385c307ca) (w 0x1ba42fd824f1d9a 0x1b469280c9018e 0x50c0e580070166 0x24d42368816807b))) (q (q (w 0xa400c803d12b2 0x4005801b0082 0x245c1cc88be809b 0xf449a804d12c6) (w 0x4014801b0082 0x22d200dc0190016 0x2d8c29885490412 0x1efc49a8045102e)) (q (w 0xa63bd8871144e 0x444213837b0c31 0x1b8c13280010052 0x350c32c8b43180e) (w 0x1401f80190dca 0x7da014c00b0036 0x1dc105802d063a 0x2b9c30c81cb05ea))))) (q (q (q (q (w 0x19640148d7b026a 0x3ac0008d43180e 0x1b9400d8005007e 0xa600580191686) (w 0x2444016c3d51271 0x5240e580770dd2 0x1401f82650002 0x101c107403d8016)) (q (w 0x1022022c2f31dbe 0xbd435484df045e 0x101437780450a82 0x114407580190002) (w 0xfc6a186590cb6 0x256440b4045800a 0x24d42138d7b0222 0x22b430b807e809b))) (q (q (w 0x472021c043129e 0x2d1c4ac88170ed6 0x21ac2e2802103ce 0x10c41f85ab142a) (w 0x24d4001804d001e 0x860028d430882 0x11401085ff0ddd 0x1a5c0058001007a)) (q (w 0xc401480190036 0x6c00280030002 0x86376801b926e 0x83c0fb80c90f9d) (w 0x7b415081cb0406 0x5042718041027e 0x2414d81f5151e 0x1bac01140298002)))) (q (q (q (w 0x350c0e5844100ee 0x28140148005028e 0x6c00c800b0042 0xa43768a048043) (w 0x32a014c0190016 0x38a01ec6eb0dce 0x93c00d803d0006 0x2f5a00dc0010042)) (q (w 0x1874610820b0386 0xc142e183cd07c6 0x71456481a10406 0x27427a84f301de) (w 0x263c22b8c8103b2 0xe4010ce3f16e2 0xf600d80190016 0x2c01e80a91c7d))) (q (q (w 0x347c0cd403d8036 0x27401781cb0087 0x10c000402f8002 0x10e01e801b001a) (w 0x1bba022c57b00c5 0x131424a80450472 0x794683858f0406 0x240c5801908fe)) (q (w 0x10c4aa81cb038a 0x6c0058001005e 0xbe01e804b0bfa 0x40068d1f042d) (w 0x80a006c03d0036 0x144c2d6870b002e 0x5e37180571916 0x322461b838710f9)))))) (q (q (q (q (q (w 0x322c618863b0aa6 0x287c24880170dde 0x29c076858f0b16 0x401882170316) (w 0xbc025803d0032 0x72c04e81c512aa 0x36005801b001a 0xf400680030065)) (q (w 0x1bac051400d8002 0x2c0a581410012 0x25540108008802f 0x5400c800b002e) (w 0x340e4801b001a 0x83a006c00b0036 0xa3426c8639003a 0x163c07586590e8e))) (q (q (w 0x104079813f125a 0x281401c800f1a3e 0x7c00c80010052 0x7340e281c7004a) (w 0x1e3a00bc00b001a 0x163c3a3865909b2 0x24b4146820f05e6 0x4fc004804101e6)) (q (w 0x9cc66f800f1a3e 0x6400080170bf6 0x7340e281c7004a 0x2b2a00bc00b001a) (w 0x17401f4019849e 0x71c00b80188037 0x7c0e6800b0002 0xc240fe4017801a)))) (q (q (q (w 0x71c012809d03be 0x5c0e68e39038a 0x71a006c00b001a 0x6c0184017812a) (w 0xdc0f88d248037 0x76006800b0072 0x7c40e2401f8dda 0x34ec07980218166)) (q (w 0x2b4c17b8046804b 0x196403986ef0416 0x347c09f81f701d6 0x7c409384d1038a) (w 0xec1f28a91184a 0x281401c80250b1e 0x2c000800d003e 0x196402480108053))) (q (q (w 0x3c09f85e704ca 0x163c2c580290026 0x340008039004a 0x3e005801f140a) (w 0x3c3f180210395 0x2c000801f140a 0x2cc0e5400f801a 0x22e41cc893e8023)) (q (w 0x244405981830027 0x4131801d126a 0x3c006800b19c6 0x240808226803b) (w 0x7ac7a0801d151e 0x3e006800b001e 0x3200ec1f118c5 0x354419e401f9eca))))) (q (q (q (q (w 0x7dc377875f0386 0xa2c21b8a21038a 0x115c640898f01ea 0xe4006800b16e2) (w 0x7e007804b003e 0x244469280131269 0xe400f81eb021e 0x7e005800d001e)) (q (w 0xd2010cb450f79 0x7b40fb811306ae 0x29440a0826500ee 0x7d4004813f1552) (w 0x7c37380210536 0x2c000800f003a 0x1843c0400f801a 0x760068009007e))) (q (q (w 0x3400588250011 0x24cc4f98940803f 0x14435940219276 0x13540a8869305b2) (w 0x2424027826502d6 0x21c4018803f0dd2 0x8400680010ef6 0x3c00f85ab1096)) (q (w 0x72a00ec01d0002 0x2c00e81530032 0x4200cc001001e 0x93c00c401183e2) (w 0x8a00cc001001e 0x7678e86eb197a 0x643768009104a 0x7e000800b001a)))) (q (q (q (w 0x1c54781410021 0x2c0008019003e 0x25540044007801a 0x2c003804b02a6) (w 0x40c58a908013 0x26004800f001a 0x437180270055 0x1dec4388a270f7e)) (q (w 0x24d42368911001a 0x12c0078009000e 0x4600989108013 0x5402589350012) (w 0x5a003c00f000e 0x3c74016400983e2 0x1b8c00480011222 0x1401f8265001a))) (q (q (w 0x14122800b000e 0x4018804b000e 0xe00380050006 0xc02580111269) (w 0x14376801c8007 0xc0a38d050012 0x4005800d000e 0x4d401c801a8007)) (q (w 0x7bc0e38a0f038a 0x4005800d14ae 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h77 h95 h96 h97 h109 h111 h119 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2517773 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3716,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z828 u96 96),Z1778,Z2597⟩,⟨⟨Z314,Z3877,Z314,Z314⟩,Z1058,Z1965,Z2782⟩,⟨⟨Z489,Z4022,Z489,Z489⟩,Z1236,(R u34 Z2128 34),(R Z3096 u59 59)⟩,⟨Z620,Z1430,Z2273,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z938 u17 17),(R u34 Z1802 34),Z2647⟩,⟨⟨Z340,Z3907,Z340,Z340⟩,(R u82 Z1107 82),Z2011,(R Z2884 u55 55)⟩,⟨⟨Z525,Z4049,Z525,Z525⟩,Z1288,Z2181,(R Z3201 u61 61)⟩,⟨Z713,(R (R Z1495 u95 95) u125 125),(R Z2354 u45 45),Z3525⟩⟩,⟨⟨⟨Z187,Z3810,Z187,Z187⟩,Z970,Z1852,Z2691⟩,⟨⟨Z378,Z3934,Z378,Z378⟩,(R Z1153 u55 55),Z2041,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z550,(R (R Z4078 u32 32) u96 96),Z550,Z550⟩,Z1342,Z2224,(R u63 Z3266 63)⟩,⟨Z755,Z1535,Z2375,Z3582⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3840,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),(R u34 Z1906 34),(R Z2749 u119 119)⟩,⟨⟨(R u1 Z420 1),Z3959,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1198,Z2060,(R (R Z3016 u114 114) u121 121)⟩,⟨⟨Z575,Z4137,Z575,Z575⟩,(R u123 Z1383 123),Z2253,Z3333⟩,⟨Z795,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2461,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3722,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z906 82),Z1782,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z318,Z3883,Z318,Z318⟩,Z1069,(R Z1982 u55 55),Z2793⟩,⟨⟨Z498,Z4030,Z498,Z498⟩,Z1247,(R u98 Z2151 98),(R u123 Z3105 123)⟩,⟨Z630,(R Z1446 u96 96),(R (R u109 (R Z2324 u77 77) 109) u111 111),Z3470⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3787,(R u65 Z127 65),(R u65 Z127 65)⟩,Z950,(R u34 Z1814 34),Z2655⟩,⟨⟨Z344,Z3914,Z344,Z344⟩,(R u82 Z1115 82),Z2016,Z2904⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,(R u18 Z1303 18),(R Z2195 u59 59),Z3223⟩,⟨(R Z719 u77 77),Z1500,(R u109 Z2359 109),Z3540⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3823,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z981 18),Z1868,(R Z2697 u114 114)⟩,⟨⟨Z388,Z3939,Z388,Z388⟩,Z1158,Z2045,(R u57 Z2968 57)⟩,⟨⟨Z556,Z4109,Z556,Z556⟩,Z1355,Z2230,(R u63 Z3272 63)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1547 u96 96),(R u63 Z2392 63),Z3591⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3854,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1027,(R u34 Z1917 34),Z2755⟩,⟨⟨(R u1 Z426 1),Z3965,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,(R u57 Z2074 57),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z590,Z4154,Z590,Z590⟩,Z1397,Z2257,Z3341⟩,⟨Z805,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2482 u111 111) u128 128),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,Z917,(R Z1793 u97 97),Z2624⟩,⟨⟨Z329,Z3895,Z329,Z329⟩,(R Z1074 u81 81),Z1988,(R Z2802 u114 114)⟩,⟨⟨Z512,(R (R Z4035 u32 32) u96 96),Z512,Z512⟩,(R Z1256 u17 17),(R u98 Z2158 98),Z3177⟩,⟨Z671,Z1455,Z2329,Z3491⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,Z960,(R u98 Z1829 98),(R Z2670 u50 50)⟩,⟨⟨Z348,Z3919,Z348,Z348⟩,Z1126,Z2020,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z541,Z4064,Z541,Z541⟩,(R u82 Z1322 82),Z2200,(R (R Z3227 u125 125) u128 128)⟩,⟨Z724,Z1509,(R u109 Z2364 109),Z3553⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3829,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z997 82),(R u109 Z1886 109),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z400,Z3945,Z400,Z400⟩,(R (R Z1177 u95 95) u119 119),Z2052,Z2977⟩,⟨⟨Z561,Z4115,Z561,Z561⟩,(R Z1367 u59 59),Z2236,Z3320⟩,⟨Z779,(R u63 Z1568 63),Z2435,Z3620⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3861,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1039,(R u98 Z1937 98),Z2762⟩,⟨⟨(R u65 Z446 65),Z3972,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1224,Z2094,Z3071⟩,⟨⟨Z603,Z4160,Z603,Z603⟩,Z1404,Z2262,Z3399⟩,⟨Z812,Z1763,(R (R Z2486 u111 111) u128 128),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,Z934,(R Z1798 u97 97),(R u123 Z2634 123)⟩,⟨⟨Z333,Z3901,Z333,Z333⟩,(R u18 Z1087 18),(R Z2006 u111 111),Z2872⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,Z1273,Z2170,Z3197⟩,⟨Z681,(R Z1471 u61 61),Z2344,Z3500⟩⟩,⟨⟨⟨Z176,Z3805,Z176,Z176⟩,(R Z964 u81 81),(R u98 Z1839 98),Z2679⟩,⟨⟨Z362,(R (R Z3925 u32 32) u96 96),Z362,Z362⟩,Z1140,Z2028,(R u57 Z2922 57)⟩,⟨⟨Z545,(R (R Z4073 u32 32) u96 96),Z545,Z545⟩,(R u82 Z1329 82),(R u123 Z2212 123),(R u63 Z3236 63)⟩,⟨Z747,(R Z1521 u32 32),Z2369,Z3575⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3833,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1007 82),(R u109 Z1893 109),Z2736⟩,⟨⟨Z404,Z3952,Z404,Z404⟩,Z1182,Z2056,Z3004⟩,⟨⟨Z565,Z4122,Z565,Z565⟩,(R u123 Z1376 123),Z2242,Z3325⟩,⟨Z786,(R u63 Z1573 63),Z2456,Z3637⟩⟩,⟨⟨⟨Z307,Z3873,Z307,Z307⟩,(R Z1048 u17 17),(R u98 Z1944 98),(R Z2776 u50 50)⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,(R Z1232 u96 96),Z2117,Z3088⟩,⟨⟨Z615,Z4167,Z615,Z615⟩,(R Z1420 u32 32),Z2268,Z3441⟩,⟨Z821,(R Z1768 u33 33),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z829 u96 96),Z1779,Z2598⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,Z1063,Z1971,Z2783⟩,⟨⟨Z491,Z4023,Z491,Z491⟩,(R u57 Z1239 57),(R u34 Z2131 34),(R u123 Z3099 123)⟩,⟨Z621,Z1436,Z2274,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z940 u17 17),(R u34 Z1810 34),Z2652⟩,⟨⟨Z341,Z3909,Z341,Z341⟩,(R u82 Z1108 82),Z2013,Z2897⟩,⟨⟨Z528,(R (R Z4050 u32 32) u96 96),Z528,Z528⟩,(R u18 Z1290 18),Z2185,Z3220⟩,⟨Z716,(R (R (R Z1496 u77 77) u95 95) u125 125),(R u109 Z2356 109),Z3536⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3813,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z972 18),Z1855,Z2692⟩,⟨⟨Z383,Z3935,Z383,Z383⟩,(R Z1154 u55 55),Z2042,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z551,Z4103,Z551,Z551⟩,Z1344,Z2226,(R u63 Z3267 63)⟩,⟨(R (R Z772 u77 77) u111 111),Z1536,Z2381,Z3585⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3842,(R Z244 u77 77),(R Z244 u77 77)⟩,Z1021,(R u34 Z1910 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z421 1),Z3960,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1201,Z2063,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z584,Z4139,Z584,Z584⟩,(R u123 Z1387 123),Z2254,Z3335⟩,⟨(R Z798 u32 32),(R u98 Z1735 98),Z2472,Z3647⟩⟩⟩,⟨⟨⟨⟨Z88,Z3745,Z88,Z88⟩,(R u82 Z907 82),Z1789,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z319,Z3884,Z319,Z319⟩,(R Z1070 u81 81),(R Z1983 u55 55),Z2794⟩,⟨⟨(R Z509 u66 66),Z4032,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u57 Z1248 57),(R u98 Z2152 98),(R u123 Z3106 123)⟩,⟨Z632,Z1447,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3473⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3789,(R u65 Z128 65),(R u65 Z128 65)⟩,Z951,(R u98 Z1826 98),Z2656⟩,⟨⟨Z345,Z3916,Z345,Z345⟩,(R u82 Z1119 82),Z2017,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,(R u18 Z1308 18),(R Z2196 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z720 u77 77),Z1506,(R u109 Z2361 109),Z3542⟩⟩,⟨⟨⟨Z194,Z3826,Z194,Z194⟩,(R u18 Z983 18),(R (R Z1877 u33 33) u45 45),(R Z2699 u114 114)⟩,⟨⟨Z391,Z3940,Z391,Z391⟩,Z1161,Z2046,(R u57 Z2969 57)⟩,⟨⟨Z557,Z4110,Z557,Z557⟩,(R Z1363 u59 59),Z2231,Z3317⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R Z1548 u96 96),(R u63 Z2399 63),Z3596⟩⟩,⟨⟨⟨Z275,Z3858,Z275,Z275⟩,Z1032,(R u34 Z1922 34),Z2756⟩,⟨⟨(R u65 Z434 65),(R (R Z3966 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,(R u57 Z2080 57),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z591,Z4156,Z591,Z591⟩,Z1398,Z2258,Z3352⟩,⟨Z807,Z1746,(R Z2483 u111 111),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,Z922,(R Z1794 u97 97),(R u123 Z2628 123)⟩,⟨⟨Z330,Z3896,Z330,Z330⟩,(R u18 Z1077 18),Z1991,(R Z2804 u114 114)⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,Z1262,(R u98 Z2160 98),Z3194⟩,⟨Z674,Z1464,Z2341,Z3493⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3800,(R Z165 u2 2),(R Z165 u2 2)⟩,Z961,(R u98 Z1836 98),(R Z2671 u50 50)⟩,⟨⟨Z349,Z3922,Z349,Z349⟩,Z1129,Z2021,(R Z2911 u128 128)⟩,⟨⟨Z542,(R (R Z4067 u32 32) u96 96),Z542,Z542⟩,(R u82 Z1323 82),(R u123 Z2204 123),(R Z3228 u125 125)⟩,⟨Z729,Z1510,(R u109 Z2365 109),Z3559⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3830,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z998 82),(R u109 Z1887 109),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z401,(R (R Z3946 u32 32) u96 96),Z401,Z401⟩,(R (R Z1179 u95 95) u119 119),Z2053,Z2978⟩,⟨⟨Z562,Z4118,Z562,Z562⟩,Z1369,Z2239,Z3321⟩,⟨Z781,(R u63 Z1569 63),Z2446,Z3632⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3864,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1043,(R u98 Z1938 98),Z2767⟩,⟨⟨(R u65 Z447 65),Z3975,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,(R u109 Z2097 109),Z3083⟩,⟨⟨Z612,Z4161,Z612,Z612⟩,Z1410,Z2265,Z3427⟩,⟨Z814,Z1764,(R Z2487 u128 128),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,Z935,Z1799,(R u123 Z2635 123)⟩,⟨⟨Z334,Z3902,Z334,Z334⟩,(R u18 Z1089 18),(R (R Z2008 u111 111) u119 119),(R Z2880 u55 55)⟩,⟨⟨Z521,Z4045,Z521,Z521⟩,(R (R Z1283 u81 81) u121 121),Z2171,(R Z3198 u61 61)⟩,⟨Z687,(R Z1473 u61 61),Z2345,Z3505⟩⟩,⟨⟨⟨Z184,Z3806,Z184,Z184⟩,(R Z966 u81 81),(R u98 Z1840 98),Z2680⟩,⟨⟨Z373,Z3928,Z373,Z373⟩,Z1141,Z2031,(R u57 Z2932 57)⟩,⟨⟨Z546,(R (R Z4074 u32 32) u96 96),Z546,Z546⟩,(R u82 Z1331 82),(R u123 Z2216 123),(R u63 Z3246 63)⟩,⟨Z748,Z1532,Z2370,Z3577⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3835,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1008 82),Z1894,Z2745⟩,⟨⟨Z405,Z3955,Z405,Z405⟩,Z1186,Z2057,Z3010⟩,⟨⟨Z571,Z4123,Z571,Z571⟩,(R u123 Z1377 123),Z2243,Z3327⟩,⟨Z788,(R u34 Z1719 34),Z2458,Z3639⟩⟩,⟨⟨⟨Z308,Z3874,Z308,Z308⟩,Z1051,(R u98 Z1948 98),(R Z2778 u50 50)⟩,⟨⟨Z460,Z3980,Z460,Z460⟩,(R Z1233 u96 96),(R u34 Z2122 34),(R Z3092 u59 59)⟩,⟨Z616,Z1423,Z2269,Z3445⟩,⟨(R Z824 u96 96),(R Z1769 u33 33),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z890 18),Z1780,Z2604⟩,⟨⟨Z316,Z3881,Z316,Z316⟩,Z1064,(R Z1979 u55 55),Z2787⟩,⟨⟨Z495,Z4025,Z495,Z495⟩,(R u57 Z1242 57),(R u98 Z2145 98),(R u123 Z3100 123)⟩,⟨Z624,Z1440,(R u109 Z2307 109),Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3784,(R u65 Z125 65),(R u65 Z125 65)⟩,Z948,(R u34 Z1811 34),Z2653⟩,⟨⟨Z342,Z3912,Z342,Z342⟩,(R u82 Z1109 82),Z2014,Z2898⟩,⟨⟨Z529,Z4053,Z529,Z529⟩,(R u18 Z1293 18),(R Z2191 u59 59),Z3221⟩,⟨Z717,(R (R (R Z1497 u77 77) u95 95) u125 125),(R u109 Z2357 109),Z3538⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3816,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z973 18),Z1856,Z2693⟩,⟨⟨Z384,Z3936,Z384,Z384⟩,(R Z1155 u55 55),Z2043,Z2965⟩,⟨⟨Z554,Z4105,Z554,Z554⟩,Z1347,Z2228,(R u63 Z3269 63)⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z1545,(R u63 Z2388 63),Z3586⟩⟩,⟨⟨⟨Z249,Z3843,Z249,Z249⟩,Z1023,(R u34 Z1911 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z423 1),Z3963,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1208 u32 32),Z2064,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z585,Z4140,Z585,Z585⟩,(R Z1388 u95 95),Z2255,Z3337⟩,⟨(R Z802 u32 32),(R u98 Z1736 98),Z2474,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3747,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z910 82),Z1790,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z320,Z3885,Z320,Z320⟩,(R Z1071 u81 81),(R Z1984 u55 55),Z2795⟩,⟨⟨(R Z510 u66 66),Z4033,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u57 Z1251 57),(R u98 Z2154 98),Z3111⟩,⟨(R Z640 u45 45),Z1452,(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R u65 Z129 65),(R u65 Z129 65)⟩,Z952,(R u98 Z1827 98),Z2664⟩,⟨⟨Z346,Z3917,Z346,Z346⟩,(R u82 Z1120 82),Z2018,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z534,Z4060,Z534,Z534⟩,(R u82 Z1316 82),Z2198,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z721 u77 77),Z1507,(R u109 Z2362 109),Z3543⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3827,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z985 18),(R u109 Z1880 109),Z2700⟩,⟨⟨Z392,Z3943,Z392,Z392⟩,Z1167,Z2047,(R u57 Z2971 57)⟩,⟨⟨Z558,Z4112,Z558,Z558⟩,(R Z1364 u59 59),Z2233,Z3318⟩,⟨Z777,(R Z1552 u96 96),(R u63 Z2401 63),Z3598⟩⟩,⟨⟨⟨Z287,Z3859,Z287,Z287⟩,Z1037,(R u98 Z1932 98),Z2757⟩,⟨⟨(R u65 Z440 65),Z3969,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,(R (R Z2086 u33 33) u45 45),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z593,Z4157,Z593,Z593⟩,Z1402,Z2259,Z3380⟩,⟨Z808,Z1751,(R (R Z2484 u111 111) u128 128),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,Z924,(R Z1795 u97 97),(R u123 Z2629 123)⟩,⟨⟨Z331,Z3897,Z331,Z331⟩,(R u18 Z1081 18),Z1997,(R Z2805 u114 114)⟩,⟨⟨Z517,Z4039,Z517,Z517⟩,Z1264,(R u98 Z2161 98),Z3195⟩,⟨Z675,(R Z1469 u61 61),Z2342,Z3495⟩⟩,⟨⟨⟨Z172,Z3801,Z172,Z172⟩,Z962,(R u98 Z1837 98),(R Z2673 u50 50)⟩,⟨⟨Z352,Z3923,Z352,Z352⟩,Z1132,Z2025,(R u57 Z2920 57)⟩,⟨⟨Z543,(R (R Z4068 u32 32) u96 96),Z543,Z543⟩,(R u82 Z1325 82),(R u123 Z2210 123),(R Z3229 u128 128)⟩,⟨Z730,Z1519,Z2367,Z3572⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3831,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z999 82),Z1888,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z402,Z3949,Z402,Z402⟩,(R (R Z1180 u95 95) u119 119),Z2054,(R Z2991 u50 50)⟩,⟨⟨Z563,Z4119,Z563,Z563⟩,(R u123 Z1371 123),Z2240,Z3323⟩,⟨Z782,(R u63 Z1571 63),Z2448,Z3633⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3866,(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1044 u17 17),(R u98 Z1942 98),Z2768⟩,⟨⟨(R u65 Z452 65),Z3976,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1229 u96 96),(R u109 Z2103 109),Z3085⟩,⟨⟨Z613,Z4163,Z613,Z613⟩,Z1414,Z2266,Z3432⟩,⟨Z816,Z1765,Z2488,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,Z936,(R u34 Z1800 34),(R u123 Z2640 123)⟩,⟨⟨Z335,(R (R Z3903 u32 32) u96 96),Z335,Z335⟩,(R u18 Z1094 18),(R (R Z2009 u111 111) u119 119),(R Z2881 u55 55)⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,(R (R Z1285 u81 81) u121 121),Z2174,(R Z3199 u61 61)⟩,⟨Z710,Z1478,Z2348,Z3521⟩⟩,⟨⟨⟨Z185,Z3808,Z185,Z185⟩,(R Z967 u81 81),(R u98 Z1841 98),Z2683⟩,⟨⟨Z375,Z3929,Z375,Z375⟩,Z1146,Z2039,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z547,(R (R Z4075 u32 32) u96 96),Z547,Z547⟩,(R u82 Z1332 82),(R Z2218 u111 111),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z749,Z1533,Z2371,Z3578⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3837,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1009 82),(R u109 Z1898 109),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z406,Z3956,Z406,Z406⟩,Z1189,Z2058,(R (R Z3013 u114 114) u121 121)⟩,⟨⟨Z573,Z4135,Z573,Z573⟩,Z1381,Z2250,Z3328⟩,⟨Z790,(R u34 Z1720 34),Z2459,Z3641⟩⟩,⟨⟨⟨Z309,Z3875,Z309,Z309⟩,Z1053,(R u98 Z1950 98),(R Z2779 u50 50)⟩,⟨⟨Z486,Z4018,Z486,Z486⟩,(R Z1234 u96 96),(R u34 Z2125 34),(R Z3093 u59 59)⟩,⟨Z617,Z1424,Z2270,Z3460⟩,⟨(R Z826 u96 96),(R Z1770 u33 33),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1781,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z317,Z3882,Z317,Z317⟩,Z1065,(R Z1981 u55 55),Z2788⟩,⟨⟨Z497,Z4029,Z497,Z497⟩,(R u57 Z1245 57),(R u98 Z2148 98),(R u123 Z3101 123)⟩,⟨Z626,(R Z1442 u96 96),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3786,(R u65 Z126 65),(R u65 Z126 65)⟩,Z949,(R u34 Z1813 34),Z2654⟩,⟨⟨Z343,Z3913,Z343,Z343⟩,(R u82 Z1113 82),Z2015,Z2901⟩,⟨⟨Z530,Z4054,Z530,Z530⟩,(R u18 Z1299 18),(R Z2193 u59 59),Z3222⟩,⟨(R Z718 u77 77),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u109 Z2358 109),Z3539⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3817,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z974 18),Z1862,(R Z2696 u114 114)⟩,⟨⟨Z387,Z3938,Z387,Z387⟩,Z1156,Z2044,(R u57 Z2966 57)⟩,⟨⟨Z555,Z4108,Z555,Z555⟩,Z1352,Z2229,(R u63 Z3270 63)⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1546,(R u63 Z2390 63),Z3589⟩⟩,⟨⟨⟨Z261,Z3847,Z261,Z261⟩,Z1025,(R u34 Z1916 34),Z2753⟩,⟨⟨(R u1 Z424 1),Z3964,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,(R u57 Z2067 57),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z588,Z4153,Z588,Z588⟩,Z1394,Z2256,Z3339⟩,⟨Z804,(R u98 Z1739 98),Z2476,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1791,(R u123 Z2622 123)⟩,⟨⟨Z328,Z3886,Z328,Z328⟩,(R Z1072 u81 81),Z1985,(R Z2800 u114 114)⟩,⟨⟨(R Z511 u66 66),Z4034,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u57 Z1254 57),(R u98 Z2157 98),(R Z3123 u128 128)⟩,⟨(R Z643 u45 45),Z1453,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,Z953,(R u98 Z1828 98),Z2665⟩,⟨⟨Z347,Z3918,Z347,Z347⟩,(R u82 Z1121 82),Z2019,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z539,Z4063,Z539,Z539⟩,(R u82 Z1319 82),(R u123 Z2199 123),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z722 u77 77),Z1508,(R u109 Z2363 109),Z3547⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3828,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z986 18),Z1881,Z2710⟩,⟨⟨Z399,Z3944,Z399,Z399⟩,(R Z1176 u95 95),Z2051,(R u57 Z2972 57)⟩,⟨⟨Z560,Z4113,Z560,Z560⟩,(R Z1366 u59 59),Z2235,Z3319⟩,⟨Z778,(R u63 Z1566 63),(R u63 Z2402 63),Z3613⟩⟩,⟨⟨⟨Z288,Z3860,Z288,Z288⟩,Z1038,(R u98 Z1936 98),Z2761⟩,⟨⟨(R u65 Z441 65),Z3970,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1218,(R u109 Z2091 109),(R u123 (R Z3068 u121 121) 123)⟩,⟨⟨Z597,Z4158,Z597,Z597⟩,Z1403,Z2261,Z3397⟩,⟨Z810,Z1752,(R (R Z2485 u111 111) u128 128),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,(R Z1796 u97 97),Z2630⟩,⟨⟨Z332,Z3900,Z332,Z332⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),Z2859⟩,⟨⟨Z518,Z4041,Z518,Z518⟩,Z1267,Z2166,Z3196⟩,⟨Z680,(R Z1470 u61 61),Z2343,Z3496⟩⟩,⟨⟨⟨Z175,Z3803,Z175,Z175⟩,Z963,(R u98 Z1838 98),Z2678⟩,⟨⟨Z353,Z3924,Z353,Z353⟩,Z1135,Z2026,(R u57 Z2921 57)⟩,⟨⟨Z544,(R (R Z4070 u32 32) u96 96),Z544,Z544⟩,(R u82 Z1328 82),Z2211,(R u63 Z3235 63)⟩,⟨Z735,Z1520,Z2368,Z3574⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3832,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1000 82),(R u109 Z1892 109),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z403,Z3950,Z403,Z403⟩,(R (R Z1181 u95 95) u119 119),Z2055,Z3003⟩,⟨⟨Z564,Z4120,Z564,Z564⟩,Z1375,Z2241,Z3324⟩,⟨Z784,(R u63 Z1572 63),Z2450,Z3635⟩⟩,⟨⟨⟨Z300,Z3868,Z300,Z300⟩,(R Z1046 u17 17),(R u98 Z1943 98),Z2773⟩,⟨⟨(R Z455 u77 77),Z3977,(R Z455 u77 77),(R Z455 u77 77)⟩,(R Z1230 u96 96),(R (R Z2114 u97 97) u121 121),Z3087⟩,⟨⟨Z614,Z4164,Z614,Z614⟩,(R Z1415 u32 32),Z2267,Z3439⟩,⟨Z818,Z1766,(R u57 Z2499 57),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,Z937,(R u34 Z1801 34),(R Z2643 u119 119)⟩,⟨⟨Z336,Z3906,Z336,Z336⟩,(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),(R Z2883 u55 55)⟩,⟨⟨Z524,Z4048,Z524,Z524⟩,(R (R Z1286 u81 81) u121 121),Z2179,(R Z3200 u61 61)⟩,⟨Z711,(R (R Z1494 u77 77) u95 95),(R Z2351 u45 45),Z3524⟩⟩,⟨⟨⟨Z186,Z3809,Z186,Z186⟩,(R Z969 u81 81),Z1850,Z2690⟩,⟨⟨Z377,Z3931,Z377,Z377⟩,(R Z1151 u55 55),Z2040,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z548,(R (R Z4077 u32 32) u96 96),Z548,Z548⟩,Z1341,Z2223,(R u63 Z3265 63)⟩,⟨Z750,Z1534,Z2374,Z3579⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3839,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1011 82),(R Z1901 u97 97),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z417 1),Z3957,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1192,Z2059,(R (R Z3015 u114 114) u121 121)⟩,⟨⟨Z574,Z4136,Z574,Z574⟩,(R u123 Z1382 123),Z2252,Z3331⟩,⟨Z792,(R u34 Z1723 34),Z2460,Z3642⟩⟩,⟨⟨⟨Z310,Z3876,Z310,Z310⟩,Z1057,Z1958,Z2781⟩,⟨⟨Z488,(R (R Z4019 u32 32) u96 96),Z488,Z488⟩,Z1235,(R u34 Z2126 34),(R Z3094 u59 59)⟩,⟨Z619,Z1428,Z2272,Z3462⟩,⟨(R Z827 u96 96),Z1777,Z2594,Z3706⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
