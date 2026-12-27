import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 963883583378350214) (lf 132506990543024) (lf 119859250413626)) (node (lf 127005875364007) (lf 132505178595473) (lf 1056865) (lf 127005875364007)) (node (lf 132504104607919) (lf 1008925627905638600) (lf 3408207) (lf 132504104607919)) (node (lf 1116994424628740264) (lf 57731273252903) (lf 3506559) (lf 1116994424628740264))) (node (node (lf 1695889) (lf 58829979639883) (lf 2007157) (lf 117661569302606)) (node (lf 32438747504683) (lf 63228026216531) (lf 3514795) (lf 32438747504683)) (node (lf 11289668611578937106450) (lf 53332555817037) (lf 3490145) (lf 11289668611578937106450)) (node (lf 4094124061) (lf 66527500755017) (lf 136349106503696) (lf 4094124061))) (node (node (lf 47832446984199) (lf 14027432139) (lf 13872528070710125199448) (lf 126458467762266)) (node (lf 11879686315) (lf 14832804051) (lf 3440943) (lf 11879686315)) (node (lf 16443154611) (lf 1008927827197329564) (lf 3285391) (lf 16443154611)) (node (lf 4228341807) (lf 1630362445917470794) (lf 102265050841116) (lf 4228341807))) (node (node (lf 160532187676712) (lf 1712209) (lf 1925307) (lf 133057014022256)) (node (lf 1450033) (lf 14497276102) (lf 3522875) (lf 1450033)) (node (lf 12282380454) (lf 123709890961617) (lf 3424633) (lf 12282380454)) (node (lf 178126521466952) (lf 13429734148749316948012) (lf 131953073193006) (lf 178126521466952)))) (node (node (node (lf 2617434119) (lf 5973286983) (lf 64329148555315) (lf 131953878499386)) (node (lf 1035927981128999046) (lf 132506252353737) (lf 8658034753) (lf 1035927981128999046)) (node (lf 106114751733905) (lf 12765570287955625001034) (lf 3424599) (lf 106114751733905)) (node (lf 1414164371881812018) (lf 1612345298024710182) (lf 95667175669776) (lf 1414164371881812018))) (node (node (lf 1695919) (lf 12175328513094859710474) (lf 7852679221) (lf 128656685744206)) (node (lf 58827831861259) (lf 118211795902611) (lf 3490077) (lf 58827831861259)) (node (lf 133603213631667) (lf 6241869901) (lf 3260771) (lf 133603213631667)) (node (lf 4094074909) (lf 136905372803303) (lf 1523770) (lf 4094074909))) (node (node (lf 12550643859) (lf 15906513101) (lf 136905641238745) (lf 136354072559706)) (node (lf 11879686285) (lf 16443482325) (lf 3162419) (lf 11879686285)) (node (lf 1499191) (lf 6510338135) (lf 3457393) (lf 1499191)) (node (lf 35738222010417) (lf 15906726115) (lf 119857237147676) (lf 35738222010417))) (node (node (lf 12081004712) (lf 62127843434513) (lf 7852630077) (lf 12081004712)) (node (lf 62126769446959) (lf 66526426882133) (lf 3440961) (lf 62126769446959)) (node (lf 66524816023607) (lf 15101264080) (lf 3187075) (lf 66524816023607)) (node (lf 14228750536) (lf 130307833036972) (lf 105565330604086) (lf 14228750536)))) (node (node (node (lf 1630343) (lf 14564270279) (lf 1666395641519685682) (lf 117660629778496)) (node (lf 7046897705) (lf 8855446076609906966728) (lf 3162371) (lf 7046897705)) (node (lf 7084346957107568115856) (lf 121510733439179) (lf 3391835) (lf 7084346957107568115856)) (node (lf 1532083) (lf 127558852821158) (lf 113259361976336) (lf 1532083))) (node (node (lf 1204243) (lf 128657491853515) (lf 13724918087124272185396) (lf 119861129461846)) (node (lf 128655344107691) (lf 981902380739747986) (lf 3309861) (lf 128655344107691)) (node (lf 3825639475) (lf 6510321693) (lf 3408231) (lf 3825639475)) (node (lf 106115557187741) (lf 136905372803273) (lf 1785946) (lf 106115557187741))) (node (node (lf 119859250954386) (lf 12322848423588720623686) (lf 136905574121688) (lf 133055940280416)) (node (lf 1433647) (lf 52232641470487) (lf 3424567) (lf 1433647)) (node (lf 31339772698647) (lf 6376054863) (lf 3391859) (lf 31339772698647)) (node (lf 96718788228421268288176160) (lf 1062978719843958954) (lf 131951865233436) (lf 96718788228421268288176160))) (node (node (lf 30239724199943) (lf 62127843385361) (lf 1711438234930348092) (lf 30239724199943)) (node (lf 35737416572945) (lf 66526963769417) (lf 3547567) (lf 35737416572945)) (node (lf 11511056563710617616424) (lf 194621209362531) (lf 3416479) (lf 11511056563710617616424)) (node (lf 47834057990151) (lf 13577380161132188991568) (lf 126456051843126) (lf 47834057990151)))) (node (node (node (lf 5033517067) (lf 15638143177) (lf 16309313715) (lf 128655746220096)) (node (lf 12416589993) (lf 50033618231379) (lf 3350935) (lf 12416589993)) (node (lf 32439150206995) (lf 14832853195) (lf 3375457) (lf 32439150206995)) (node (lf 35738222026781) (lf 1908841) (lf 126453501706256) (lf 35738222026781))) (node (node (lf 14161436819) (lf 6241787981) (lf 136355885252788) (lf 131955757547606)) (node (lf 3020251149) (lf 7852433491) (lf 3162411) (lf 3020251149)) (node (lf 7852204085) (lf 123709890977997) (lf 3391851) (lf 7852204085)) (node (lf 4362592315) (lf 1117020816129196200) (lf 1966192) (lf 4362592315))) (node (node (lf 35736342732817) (lf 14027448523) (lf 1990891) (lf 133056342933606)) (node (lf 1360121175547961382) (lf 12617996332616565440534) (lf 3391803) (lf 1360121175547961382)) (node (lf 11437260579116744491030) (lf 106390194929471084095537184) (lf 3342709) (lf 11437260579116744491030)) (node (lf 106115490054320) (lf 7315742797) (lf 119858445107246) (lf 106115490054320))) (node (node (lf 100617059377319) (lf 123709085573321) (lf 778303) (lf 100617059377319)) (node (lf 132503030849709) (lf 136904298930391) (lf 3342661) (lf 132503030849709)) (node (lf 136902151184567) (lf 16242229475) (lf 3383707) (lf 136902151184567)) (node (lf 127007486189767) (lf 132507057856689) (lf 136351656640566) (lf 127007486189767))))) (node (node (node (node (lf 1204359) (lf 1035941177416278150) (lf 132506722107568) (lf 123157785346106)) (node (lf 127005875298439) (lf 132506252353741) (lf 1056833) (lf 127005875298439)) (node (lf 132503030849681) (lf 1117012018962530504) (lf 3440975) (lf 132503030849681)) (node (lf 1116998273120764072) (lf 1612345848116297798) (lf 3539327) (lf 1116998273120764072))) (node (node (lf 13892968593) (lf 50033081278475) (lf 8121131123) (lf 119860592590926)) (node (lf 58827831877675) (lf 63227757748243) (lf 3547567) (lf 58827831877675)) (node (lf 100617462112403) (lf 6510321755) (lf 3514795) (lf 100617462112403)) (node (lf 4362575925) (lf 66527500754985) (lf 1277980) (lf 4362575925))) (node (node (lf 1286291) (lf 14832738507) (lf 13872528070710125199416) (lf 128657491050586)) (node (lf 12684992683) (lf 16443416787) (lf 3457327) (lf 12684992683)) (node (lf 12685090997) (lf 1008927827197264028) (lf 3375473) (lf 12685090997)) (node (lf 4228309039) (lf 1630362445917470762) (lf 105563585773596) (lf 4228309039))) (node (node (lf 1417385) (lf 53331750412361) (lf 1794235) (lf 136355548954736)) (node (lf 35737416622125) (lf 14430126278) (lf 3350935) (lf 35737416622125)) (node (lf 1515577) (lf 123709823844560) (lf 3449251) (lf 1515577)) (node (lf 1679561) (lf 132507057873101) (lf 133052584837166) (lf 1679561)))) (node (node (node (lf 4764917767) (lf 5973352521) (lf 64329148424243) (lf 133053390143546)) (node (lf 3288670247) (lf 123709085524113) (lf 8657969249) (lf 3288670247)) (node (lf 132504104607913) (lf 1558297154291458130) (lf 3473751) (lf 132504104607913)) (node (lf 1414164371881812010) (lf 128108608413863) (lf 100065222246416) (lf 1414164371881812010))) (node (node (lf 113261375783046) (lf 120410416455883) (lf 8121131093) (lf 131955220676686)) (node (lf 10994520702001000833034) (lf 133605361377491) (lf 3178789) (lf 10994520702001000833034)) (node (lf 133602945163411) (lf 6241869853) (lf 3309923) (lf 133602945163411)) (node (lf 4094009373) (lf 132506789404873) (lf 1572928) (lf 4094009373))) (node (node (lf 1532051) (lf 14027432077) (lf 136905641238713) (lf 126458870415456)) (node (lf 15906250925) (lf 1761367) (lf 3391797) (lf 15906250925)) (node (lf 34638441930803) (lf 6510338127) (lf 3482023) (lf 34638441930803)) (node (lf 35737953509409) (lf 130307900334251) (lf 123155772080156) (lf 35737953509409))) (node (node (lf 1368103) (lf 62128917192781) (lf 7852499005) (lf 1368103)) (node (lf 62125695688721) (lf 66526963769431) (lf 3473729) (lf 62125695688721)) (node (lf 66524279136297) (lf 1859683) (lf 3219847) (lf 66524279136297)) (node (lf 1630279) (lf 131957301805228) (lf 113261912113206) (lf 1630279)))) (node (node (node (lf 13356032135) (lf 15638012103) (lf 1666395090623021106) (lf 119859653066816)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 3195139) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 14832853203) (lf 3473755) (lf 8855234388183685070992)) (node (lf 1532075) (lf 1044962122311188646) (lf 117657408552976) (lf 1532075))) (node (node (lf 1220755) (lf 1679437) (lf 136905641320661) (lf 123159664394326)) (node (lf 1417261) (lf 1089990970819895442) (lf 3326245) (lf 1417261)) (node (lf 4094074931) (lf 6241820701) (lf 3424615) (lf 4094074931)) (node (lf 106115557138589) (lf 136905372803241) (lf 1835104) (lf 106115557138589))) (node (node (lf 10478164998020239958036) (lf 1504253957957607498) (lf 136905574121656) (lf 136354475212896)) (node (lf 34637770743847) (lf 12617996333166656897094) (lf 3522871) (lf 34637770743847)) (node (lf 11437260579666835947558) (lf 1843297) (lf 3424627) (lf 11437260579666835947558)) (node (lf 96718788228421268019740704) (lf 1941613) (lf 136349911810076) (lf 96718788228421268019740704))) (node (node (lf 56628540203047) (lf 62128917192721) (lf 1711438234393477180) (lf 56628540203047)) (node (lf 62126769446953) (lf 123709622509781) (lf 3178821) (lf 62126769446953)) (node (lf 106115288719541) (lf 194621209395299) (lf 3441021) (lf 106115288719541)) (node (lf 56630687883271) (lf 13577380161132188991536) (lf 128655075131446) (lf 56630687883271)))) (node (node (node (lf 42333143965709) (lf 1663051) (lf 16309182643) (lf 131954281152576)) (node (lf 15637815465) (lf 63227757764691) (lf 3416479) (lf 15637815465)) (node (lf 63225878454323) (lf 1794259) (lf 3408225) (lf 63225878454323)) (node (lf 4362575931) (lf 66528037642343) (lf 128652524994576) (lf 4362575931))) (node (node (lf 46732801122323) (lf 7315529805) (lf 2039929) (lf 133055269191766)) (node (lf 4094042157) (lf 5973385237) (lf 3326251) (lf 4094042157)) (node (lf 93091568025198314593337364) (lf 123709890928797) (lf 3457387) (lf 93091568025198314593337364)) (node (lf 4362592311) (lf 1117024664621220008) (lf 1982578) (lf 4362592311))) (node (node (lf 53328528777233) (lf 14027448519) (lf 1990875) (lf 136354877866086)) (node (lf 1360121175480811558) (lf 118761685926086) (lf 3440955) (lf 1360121175480811558)) (node (lf 101167352135846) (lf 106390194929471084095471648) (lf 3252619) (lf 101167352135846)) (node (lf 12953551032) (lf 7315742765) (lf 123156980039726) (lf 12953551032))) (node (node (lf 127005338443943) (lf 132505178595529) (lf 210015311609918) (lf 127005338443943)) (node (lf 106114751783081) (lf 136903762043081) (lf 3162439) (lf 106114751783081)) (node (lf 136901614297257) (lf 16242262243) (lf 3408255) (lf 136901614297257)) (node (lf 127008023109831) (lf 132506789224625) (lf 105565599039546) (lf 127008023109831))))) (node (node (node (node (lf 1196166) (lf 1035945575462789254) (lf 1085497268139327664) (lf 126456320278586)) (node (lf 819750800968704134) (lf 123709085556881) (lf 8658034801) (lf 819750800968704134)) (node (lf 106114751766673) (lf 1117015867454554312) (lf 3457359) (lf 106114751766673)) (node (lf 1531963) (lf 1612345848116297766) (lf 1179664) (lf 1531963))) (node (node (lf 1433735) (lf 58829174300683) (lf 66528306159669) (lf 123159127523406)) (node (lf 32438747488267) (lf 120410953392339) (lf 3383707) (lf 32438747488267)) (node (lf 133602945179827) (lf 53332555816989) (lf 3539297) (lf 133602945179827)) (node (lf 4362575917) (lf 66528037642313) (lf 1425454) (lf 4362575917))) (node (node (lf 1532061) (lf 15906480331) (lf 13872528070710125068344) (lf 131956025983066)) (node (lf 15906218155) (lf 14832836821) (lf 3506479) (lf 15906218155)) (node (lf 16443187381) (lf 995415378645057692) (lf 3408241) (lf 16443187381)) (node (lf 1581121) (lf 1630362445917274154) (lf 113260167282716) (lf 1581121))) (node (node (lf 1482921) (lf 62128917192783) (lf 133056612221114) (lf 136355683172466)) (node (lf 35737416622121) (lf 1777753) (lf 3375425) (lf 35737416622121)) (node (lf 66524279136309) (lf 15101296856) (lf 3473785) (lf 66524279136309)) (node (lf 1745097) (lf 132507057873069) (lf 136351119769646) (lf 1745097)))) (node (node (node (lf 1122439) (lf 7047094345) (lf 1666395641519816786) (lf 136351925076026)) (node (lf 3825541159) (lf 132505178546321) (lf 8657969217) (lf 3825541159)) (node (lf 132503030800529) (lf 1558297154291458122) (lf 3490135) (lf 132503030800529)) (node (lf 1414164371814629418) (lf 127008828350631) (lf 102264245534736) (lf 1414164371814629418))) (node (node (lf 44533509529617) (lf 129206509478091) (lf 8121131061) (lf 133054732320846)) (node (lf 10994736874783114616842) (lf 120410953375891) (lf 3195173) (lf 10994736874783114616842)) (node (lf 837769598330101906) (lf 6510321749) (lf 3342691) (lf 837769598330101906)) (node (lf 106115557187765) (lf 132506789404841) (lf 1687630) (lf 106115557187765))) (node (node (lf 1794195) (lf 15906611405) (lf 136905641107641) (lf 128657893703776)) (node (lf 12684992653) (lf 52232775721043) (lf 3359031) (lf 12684992653)) (node (lf 31339772796967) (lf 6376087639) (lf 3506545) (lf 31339772796967)) (node (lf 96718788228421268288241712) (lf 15906726059) (lf 126454307012636) (lf 96718788228421268288241712))) (node (node (lf 30239724216359) (lf 62127843418129) (lf 1711438234930479196) (lf 30239724216359)) (node (lf 35737416605713) (lf 66526426882121) (lf 3506497) (lf 35737416605713)) (node (lf 66524816023605) (lf 63229100089443) (lf 3375485) (lf 66524816023605)) (node (lf 47834058006599) (lf 1974385) (lf 119858981978166) (lf 47834058006599)))) (node (node (node (lf 109962438189190) (lf 14564335817) (lf 16443662563) (lf 123158187999296)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 3293443) (lf 12416524455)) (node (lf 1466419) (lf 14832853203) (lf 3490139) (lf 1466419)) (node (lf 1548349) (lf 127558852591782) (lf 119856431841296) (lf 1548349))) (node (node (lf 1466515) (lf 5436448843) (lf 136905641320629) (lf 126458199326806)) (node (lf 3288703019) (lf 1744981) (lf 3162407) (lf 3288703019)) (node (lf 4094107701) (lf 6241755165) (lf 3457383) (lf 4094107701)) (node (lf 106115557073053) (lf 1117024664621465768) (lf 1884262) (lf 106115557073053))) (node (node (lf 10478164998020239958028) (lf 1504253957957607494) (lf 136905573990584) (lf 128658296356966)) (node (lf 11142112670088899674150) (lf 12617996333166656897046) (lf 3211577) (lf 11142112670088899674150)) (node (lf 11437260579666835947542) (lf 53332555735073) (lf 3277173) (lf 11437260579666835947542)) (node (lf 106115557171377) (lf 7584194667) (lf 102266258800686) (lf 106115557171377))) (node (node (lf 56628540137479) (lf 123709085573325) (lf 1056863) (lf 56628540137479)) (node (lf 62126769446929) (lf 136903762043093) (lf 3195205) (lf 62126769446929)) (node (lf 136901614297269) (lf 133606435250403) (lf 3539325) (lf 136901614297269)) (node (lf 12027736546106405347334) (lf 13577380161132188794928) (lf 131953610063926) (lf 12027736546106405347334)))) (node (node (node (lf 1187975) (lf 50033081294923) (lf 133605898215603) (lf 133053792796736)) (node (lf 15637881001) (lf 63228026200147) (lf 3449251) (lf 15637881001)) (node (lf 32439284424723) (lf 1810525) (lf 3440993) (lf 32439284424723)) (node (lf 4094124085) (lf 62129454243913) (lf 131951059927056) (lf 4094124085))) (node (node (lf 116560313360530) (lf 5436448781) (lf 66528306077753) (lf 136353804124246)) (node (lf 3288702989) (lf 7852499029) (lf 3359023) (lf 3288702989)) (node (lf 12416622771) (lf 123709890863261) (lf 3244397) (lf 12416622771)) (node (lf 4362592303) (lf 1925227) (lf 2031736) (lf 4362592303))) (node (node (lf 53330676293661) (lf 13893198023) (lf 1990843) (lf 131957099724906)) (node (lf 11879702695) (lf 118761685926086) (lf 3473723) (lf 11879702695)) (node (lf 12349530290) (lf 106390194929471083827036192) (lf 3375481) (lf 12349530290)) (node (lf 12953551024) (lf 7584194637) (lf 126455514972206) (lf 12953551024))) (node (node (lf 127005875314855) (lf 132506252353743) (lf 1056889) (lf 127005875314855)) (node (lf 132503030849705) (lf 136904298930389) (lf 3342667) (lf 132503030849705)) (node (lf 136902151184565) (lf 1892455) (lf 3441023) (lf 136902151184565)) (node (lf 118211393151111) (lf 132506990739664) (lf 113262180548666) (lf 118211393151111))))) (node (node (node (node (lf 1105927) (lf 5436416071) (lf 1990771) (lf 128655343566906)) (node (lf 1035923583082487942) (lf 132505178579089) (lf 8658034785) (lf 1035923583082487942)) (node (lf 132504104607917) (lf 1794139) (lf 3490127) (lf 132504104607917)) (node (lf 11584834534455804051498) (lf 1612345848116068390) (lf 85771570872336) (lf 11584834534455804051498))) (node (node (lf 1695879) (lf 58829979607051) (lf 7852679253) (lf 126457662455886)) (node (lf 58827831894059) (lf 133605092925651) (lf 3391773) (lf 58827831894059)) (node (lf 102816619585683) (lf 6241869909) (lf 3162467) (lf 102816619585683)) (node (lf 4362575901) (lf 66528037642281) (lf 1490998) (lf 4362575901))) (node (node (lf 1794205) (lf 14832771277) (lf 13872528070709319761976) (lf 133055537627226)) (node (lf 12685025453) (lf 16443449557) (lf 3522863) (lf 12685025453)) (node (lf 16443220149) (lf 6510338139) (lf 3441009) (lf 16443220149)) (node (lf 35738356260921) (lf 1630361895557480490) (lf 117658213859356) (lf 35738356260921))) (node (node (lf 1482925) (lf 53331750412305) (lf 7852630109) (lf 1482925)) (node (lf 35737416622097) (lf 53332287348821) (lf 3408193) (lf 35737416622097)) (node (lf 35737953558569) (lf 15101296848) (lf 3506553) (lf 35737953558569)) (node (lf 1745101) (lf 132507057627309) (lf 102266795671606) (lf 1745101)))) (node (node (node (lf 1368199) (lf 14027399367) (lf 1666395641519816754) (lf 113262583201856)) (node (lf 3825606697) (lf 132506252353681) (lf 8657838145) (lf 3825606697)) (node (lf 132504104607889) (lf 1558297154224275530) (lf 3359067) (lf 132504104607889)) (node (lf 12685107371) (lf 127558852821190) (lf 105562780467216) (lf 12685107371))) (node (node (lf 936845489248239752) (lf 119860593524939) (lf 66528305913909) (lf 136353267253326)) (node (lf 129204361732267) (lf 133605092909203) (lf 3227941) (lf 129204361732267)) (node (lf 1089973376486105234) (lf 6510321741) (lf 3359079) (lf 1089973376486105234)) (node (lf 106115557187757) (lf 136904835915945) (lf 1753174) (lf 106115557187757))) (node (node (lf 1794235) (lf 1695823) (lf 136904835801273) (lf 131956428636256)) (node (lf 15906349229) (lf 52232775720983) (lf 3408183) (lf 15906349229)) (node (lf 31339772796951) (lf 6376087631) (lf 3359091) (lf 31339772796951)) (node (lf 96718788228421268288241696) (lf 15772442795) (lf 128653330300956) (lf 96718788228421268288241696))) (node (node (lf 56628540153895) (lf 62128917192777) (lf 1711438234930479164) (lf 56628540153895)) (node (lf 62126769446957) (lf 66526963769429) (lf 3522881) (lf 62126769446957)) (node (lf 66524816023593) (lf 194620672491619) (lf 3391869) (lf 66524816023593)) (node (lf 56630687948871) (lf 62129722695729) (lf 123157516910646) (lf 56630687948871)))) (node (node (node (lf 2885787659) (lf 15638077641) (lf 16443662515) (lf 126456722931776)) (node (lf 15637749927) (lf 1728595) (lf 3326211) (lf 15637749927)) (node (lf 32439284441139) (lf 14832853195) (lf 3318163) (lf 32439284441139)) (node (lf 35738222026805) (lf 127008761233574) (lf 123154966773776) (lf 35738222026805))) (node (node (lf 1728659) (lf 6241755211) (lf 134706416484532) (lf 128657222615126)) (node (lf 4094009387) (lf 6241820755) (lf 3211559) (lf 4094009387)) (node (lf 3825639445) (lf 123709890978005) (lf 3359083) (lf 3825639445)) (node (lf 851282596235411612) (lf 1080992019110232232) (lf 1917034) (lf 851282596235411612))) (node (node (lf 990895282651824268) (lf 1504253957890457670) (lf 136904768684216) (lf 131956831289446)) (node (lf 1360121175547961386) (lf 12617996333166656798742) (lf 3359035) (lf 1360121175547961386)) (node (lf 11437260579666835849238) (lf 106390194929471084095537232) (lf 3309941) (lf 11437260579666835849238)) (node (lf 106115490054320) (lf 62129722712141) (lf 105564793733166) (lf 106115490054320))) (node (node (lf 10846928735012546469894) (lf 132505178595533) (lf 1056831) (lf 10846928735012546469894)) (node (lf 106114751783085) (lf 123709622509769) (lf 3293509) (lf 106114751783085)) (node (lf 106115288719529) (lf 15705358563) (lf 3359103) (lf 106115288719529)) (node (lf 118211393167559) (lf 13577380161131920359472) (lf 133053121708086) (lf 118211393167559)))) (node (node (node (lf 1433745) (lf 58829174317131) (lf 1099011914909499570) (lf 136352327729216)) (node (lf 1400875) (lf 63227623530515) (lf 3482023) (lf 1400875)) (node (lf 63225878470707) (lf 53332555817045) (lf 3473761) (lf 63225878470707)) (node (lf 4094124077) (lf 62129454243881) (lf 133050571571216) (lf 4094124077))) (node (node (lf 47832446984211) (lf 7315628109) (lf 66527500640313) (lf 123159932829786)) (node (lf 7315365933) (lf 14564368595) (lf 3408175) (lf 7315365933)) (node (lf 12685058227) (lf 1008927827197329612) (lf 3309933) (lf 12685058227)) (node (lf 4228341815) (lf 59930564976683) (lf 100066027552796) (lf 4228341815))) (node (node (lf 53330676293649) (lf 114363102478534) (lf 1925339) (lf 136355146301546)) (node (lf 96768768688294) (lf 14497276114) (lf 3506491) (lf 96768768688294)) (node (lf 12349530278) (lf 106390194929469984315408416) (lf 3408249) (lf 12349530278)) (node (lf 12953518256) (lf 7584194605) (lf 128654538260526) (lf 12953518256))) (node (node (lf 100617059360903) (lf 123709085573265) (lf 1056881) (lf 100617059360903)) (node (lf 106114751783057) (lf 136904298930377) (lf 3359055) (lf 106114751783057)) (node (lf 136902151184553) (lf 57731273482311) (lf 3473791) (lf 136902151184553)) (node (lf 127008023044231) (lf 132506990739632) (lf 117660227125306) (lf 127008023044231))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x199e2cb80eb0bb5 0x19a607580f50bad 0x19a42c480e90b1d 0x19a610a81e88b13) (w 0x1302297c5790a5d 0x194a335c5330ac6 0x1392336c64b0736 0x128c277466f8af2)) (q (w 0x19c62b1856089df 0x158c2a344e989d2 0xdd41c746738ac2 0x19de15780048ceb) (w 0x147225ec5790979 0xd742b0c5610ac6 0xe6c2204679888a 0x12942bb847a8cf7))) (q (q (w 0x19fe2bc855c8cfb 0x15da340c5790a31 0x11ec28c86838af2 0x1572343c35d0d0b) (w 0x15e426b46898a5e 0x195c139859889af 0x14d624f85348d17 0x1a0c2ae468d8712)) (q (w 0x19ec347c47b0d07 0x133633f84cc8d23 0xeea33fc16302b9 0x15e42a14693812e) (w 0x2cc03046958aee 0x159a34bc4b100d2 0x1cc06a46998942 0x1a7625e85428d37)))) (q (q (q (w 0x175a34fc58108f5 0x6ec2f346a18382 0x29c06b46a38372 0x6f40dc85d48d4b) (w 0x13262b484c88bab 0x1a9e109838b0771 0x10e2354c19b0399 0x9241ff4439828a)) (q (w 0x85417046ab8806 0x4f409646ad841e 0x1ac604083908d5f 0x1ace2b785710a35) (w 0x15b235ac27d06d1 0x6e40e846b7894a 0x1aee29185208d73 0x141235ec35b09da))) (q (q (w 0x42c0ef45058a96 0x1b0614483688d7f 0x1314283c5230a0d 0x127624e84d08d87) (w 0x13462b7857109cd 0x137a287c5790a1d 0x15c426c46c58942 0x1b1636285148d8f)) (q (w 0x12364c50f0ad9 0x31c0db46cb8086 0x13e2366c1db03be 0x1b3e25981e10932) (w 0x97a368c27903d1 0xce436846d383f6 0x15f62be847a8da3 0x37a36ac0cb03b9))))) (q (q (q (q (w 0xa431146d78102 0xd4431845d98bb2 0x127c26146d9869e 0x15b236ec0d90db7) (w 0xa42ed46df897a 0x9d40f445db8c4a 0x1b8e02680048dc3 0x142234cc6990889)) (q (w 0x152c2bf45098ac6 0x364261c47b0986 0x131e25184c68dcb 0x77234cc6990a19) (w 0x2040b046e781ee 0x1bae2b8856e8dd3 0x1286250852106b5 0x7a2376c0fb00d1))) (q (q (w 0x3dc03446ef866e 0x1bce27981e08de3 0x126603084990965 0x4de0f0813709f2) (w 0x182259c0fb0de1 0x12c00244ad895a 0x1bd608081d88de3 0x13fa37bc45b0b75)) (q (w 0x1be628c84ff8af2 0x15c428846fb84aa 0x120c23e861e8a23 0x120423e86528dfb) (w 0x1ec1d683948dff 0x1c0e08381dc8e03 0x1a9a382c47f0b71 0x90c0f446a7812e)))) (q (q (q (w 0x56a383c36704be 0x1c2604084b3027e 0x1964385c2a10c81 0x74433785768e1b) (w 0x1c3e0d3866f88f6 0x1c4630281990b99 0x116430982a10c39 0xe6c1c3471388be)) (q (w 0x1c5e1b6864c8e2b 0xee238cc2a905bd 0x1c6e20083ff042e 0x100a2c0c5230b01) (w 0x152238ec2150432 0xcac31f471f893e 0x9241f547218b96 0x14de2bc85368e47))) (q (q (w 0x1c960d080a70315 0x1c9e03180670301 0x153a2a9c5630aa5 0x9241f445798af2) (w 0x274394c40307fe 0x1cb61dc84028e57 0x1c6c1f481e30492 0x1cc604c81108e5f)) (q (w 0x1902399c0270009 0x153a39ac5ed00e6 0x50c0db46b78d6e 0x1ce62ae84468e6f) (w 0x1a239dc6eb0abd 0x15a4248473d8132 0x18400084ab0923 0x1d062b885508e7f)))))) (q (q (q (q (q (w 0x15723a1c0290b49 0x5523a2c40f0af2 0x15742678445059e 0x153c2a884a50936) (w 0x1112167c47908ea 0xb441668155099a 0x11e423a82cf0822 0xb3e05380da859b)) (q (w 0x1042168c6eb0a89 0x15c425f449b8846 0x5a42de44a589b2 0x42c0db81d8899b) (w 0x13660318065099f 0x153e30680a70bc9 0x16c22a8c0a70b51 0x7a23a3c5b3068e))) (q (q (w 0x128c270474984f6 0x138621184708947 0xb323a5c0730711 0x3ac1fb42cd8846) (w 0x127c275474d84e6 0x24c043449f8a92 0x1526084806889d7 0x14ea3a7c0250009)) (q (w 0x47c0c4453b8a96 0x1d4605383c48a97 0x61a29cc5710a71 0x1a7406b47538946) (w 0x1d5637186488d3b 0xda4368c3370da1 0x9f41b1475786ca 0x1784073859c8eb3)))) (q (q (q (w 0x11ca3adc0d101d2 0xbcc0f4475d87aa 0x1d7e17182df03ee 0xb7c3b0c2110405) (w 0xdc002476385c6 0x1d9e1ea83f48ecb 0x572299c5630a65 0xce40f44563825e)) (q (w 0x1dae0d085c28ed3 0xee23b6c2c503d1 0x1dbe1fe84010136 0x1dc617982f703d1) (w 0x10023b9c1fd05c5 0xbfc0f4477584fa 0x1de605385fa8eef 0x10da3bdc2c103d1))) (q (q (w 0x1df62288457028a 0x18623bfc3370ed1 0x115a3c0c61706da 0xeda3c1c1630732) (w 0x1e162288455013a 0x11ca370c2790dc1 0x29c1ea80d70dbe 0x1b5236fc47908ea)) (q (w 0x97a36ac723019e 0x254043472384fa 0x1e260b0815d0f0f 0x7723c5c34f0b61) (w 0x44c3c6c1df0286 0x16b23c7c06500ce 0x1244279478b8f16 0x76a248c1e10002))))) (q (q (q (q (w 0x4b6357812d027e 0x13ce08b811d0e7d 0x1abe16f82c106c9 0x6023c8c76505bd) (w 0xa240f447938132 0xda412383648f2b 0x78c0f383030f2f 0x188c1a686208f33)) (q (w 0xd342d846218db2 0x1e6e14581e88db3 0x1e762d683510b5d 0xd92367c6cf00c1) (w 0x16ba3cfc367042a 0x79c1a147a18db2 0x9cc1ae43418682 0x1536291854c8687))) (q (q (w 0x5723d1c1730965 0xa141b347a58246 0x11ec34184448f4f 0xd623d4c4230d07) (w 0x14442bd47ab8d0a 0xc8c23d83090f5b 0x12423d7c3470902 0xe5210ec21d0446)) (q (w 0xb7a111c217041e 0x33c03447b185f2 0x1ed612683e88f67 0xf023dbc10b07fd) (w 0xea420147b987aa 0x1cf621a873c8f77 0x3843dec3990805 0x1dde17e87768f7f)))) (q (q (q (w 0x1ed2141c2830f29 0x1e5620183fd0196 0x1f0622f84590565 0x36017800d0029) (w 0x14823e1c1fb05c5 0x5fc03445218a9a 0x1f41d683908a9b 0x1f1e131835c8f8b)) (q (w 0x160623d85810a19 0x1eaa3e4c57b08f5 0xc8c3d547cb8662 0x15bc2b8857a8f9b) (w 0x11b42bdc47b0adf 0x13e627c81e08f9f 0x11ba3e8c17700d1 0x134423947d38ada))) (q (q (w 0x15dc340835689a3 0x1436291850c8aef 0x15be23d856f08e5 0x634340c4a30b05) (w 0x13c426947d588f6 0x11ec0aa858309a7 0x15be0d0856e89e3 0x6223ebc01104bd)) (q (w 0x58c0ef47d98342 0x97c3eb82048fb7 0x1f7e17c87848fbb 0xd8a3f0c2f906c5) (w 0x11ea3f1c24d0492 0xe6c1c146958d2a 0x1f9e03e83908fcb 0x4c10047e9875e))))))) (q (q (q (q (q (q (w 0xe5a3f5c38f0722 0x1142349c38f0d26 0x8b43ee47ed8752 0x1fc621084708fdf) (w 0x10c227bc4f703c1 0x15dc23d45578aae 0x1fce1d980688aef 0x11ea28ac5230a29)) (q (w 0x1a2340c1890d02 0x1eb418547f5820e 0xb141b447ad88f6 0x7bc12847f786ce) (w 0x1fee0fd82da8ff3 0x11523fec3a907f9 0x121433d47ff82f2 0x1aa60dc86a88cf7))) (q (q (w 0x1c221a1c48b0685 0xcec1b241d583aa 0x20061a387cc8e13 0x2387c4830e1d) (w 0x125c0004495892a 0x62498000892f 0x182249c4ab00c1 0x12c403044ab895e)) (q (w 0x4ee265813a80c3 0x11ea0f0c4f503c1 0x15fc23d44af8b06 0x129e2b884a688f7) (w 0x12a209dc5710275 0x15a429344a98a46 0x132e2b484fa8963 0x12e225ac5690969)))) (q (q (q (w 0x15ac00044b98ad2 0x12b62b584ac8003 0x12aa0f0c56b03c1 0x150429444ab8ab6) (w 0x125628b849489eb 0x12ea27bc51709ed 0x138c24b44bb89c6 0x138e24186a8892f)) (q (w 0x200227dc1c10e49 0xba427b45178902 0x8843fc452385da 0x140628885008a4f) (w 0xfa406580630e59 0x72422145298ede 0x1bac2ae83f308de 0x11ec3e4867d0e3e))) (q (q (w 0x150606380688393 0x1b3a2adc199039d 0x1e221d1c3a10746 0x19f427245698006) (w 0x15c634a83f48ad7 0x97a2bfc10b00d1 0x32c1f445838462 0x1262354c3fd0806)) (q (w 0x1b2418641a5834a 0x1c960d0832b08e6 0x1242396c4330fd9 0x120f8c1f103da) (w 0x6d40ee47f98106 0x200e28887c89003 0x14b2268c4d103a1 0xcf43d34805892e))))) (q (q (q (q (w 0x2026168846e900f 0xe640e984e9088d 0x202e20083fd01c2 0x572406c0a30d9d) (w 0xea43ca480f8256 0x19fe08a867e9023 0x100c1e980e109a1 0x15c2268c3a907fa)) (q (w 0xabc171457187aa 0x20560ff82e29027 0x77240bc2fd0e59 0x14c240cc0e1032a) (w 0x1b2418545318dd6 0x206e0b181da8d93 0x10022a6c17d0a99 0x2076070847307a6))) (q (q (w 0x11c23edc0e10fb5 0xc2a364c1a10d92 0x102e23887d90816 0x1a240fc3e50801) (w 0x740024821820a 0x2096210840c9047 0x2fc1f084f70a7d 0x209e402836e8a7f)) (q (w 0x1a2364c32b0d91 0xf7436748298366 0x3841fb482b87be 0x20b60b1843d03be) (w 0x77c0ed80c70225 0x15744168446905f 0x20b62ae84410a86 0x20c608381af03b9)))) (q (q (q (w 0x1faa419c69507e1 0xa5c16f48358752 0x20e61f283fe906f 0xfda205c32b0815) (w 0x15a224fc1d1093e 0x7ac17145698072 0x20f600882e29077 0x11b22bbc2650aed)) (q (w 0x14f41f0483f87aa 0x14f608781dc87c3 0x2106109820f07f9 0x210e200821707fd) (w 0xc12422c12500d1 0x8dc1e048478422 0x1acc1ac4237847e 0x20fe211883e8d67))) (q (q (w 0x21261cb82130721 0x74a425c1ff05c1 0xd40ae484d89ca 0x21461418366909f) (w 0x15ae0cd856b0d71 0xb4a429c3d30809 0xf741f8485583de 0x2144179836490af)) (q (w 0x78c1d586a890b3 0x21761b7840c90b7 0x114a094c12902b5 0x73c23881630842) (w 0x149428d84ef0dd6 0xea4268826106b6 0x1286250869e89a3 0xe441c780130109)))))) (q (q (q (q (q (w 0x57c09e812e90bf 0x218e041886182c2 0x7a2432c3b103d1 0x1faa17ac2fb05ea) (w 0x1df23f5c38f0422 0xea43f688678592 0xb14123866890d3 0x7941d8877c8cd3)) (q (w 0x21b61f183fc90d7 0x1ae2437c19b039d 0x85c3be46b98336 0x12e4055421783ca) (w 0x154c20640ab8926 0x5ec22b44b98afa 0x21ce060811090e3 0x100a43ac17500d1))) (q (q (w 0xfc10e487784c2 0xa8442a41ed83da 0x21b6141886c90ab 0x13422c0c58110a9) (w 0x85442d44d18336 0x15a180c4330602 0x68420540c98192 0x21560fd838e8817)) (q (w 0x21e612f82110fb9 0x21a43dc1fd05c1 0xd6a43ec3b30752 0xfd243fc27300b6) (w 0x2c0fa48818a42 0xc2a005c2d505a6 0x15841ac41f58542 0x3bc07984988ac3)))) (q (q (q (w 0x21600780849107 0x155a442c17903b5 0x90c3b6455789ee 0x1a7c28a830c910f) (w 0x222e15782de9113 0x1b4c446c24507f9 0x97a447c2770752 0x9dc3a44891845a)) (q (w 0x1fbe0f187ee8e93 0x1b4a449c0990805 0x33c0ee48958462 0x223644686a8912f) (w 0x11642c182130d51 0x1aa613d81e308b6 0xd6428c850f03e9 0x226605483c683eb))) (q (q (w 0xb8244dc2bf0565 0xdc3e1489d83f6 0xe3c10c8692913f 0x2a6054873e9143) (w 0x9cc1a1852107ed 0x229615082d49147 0xb6a453c2a105a5 0x62a454c1f7055e)) (q (w 0x8442c148ab8d8a 0x22be08a815a915b 0x15fa458c2c903d1 0x128c0c548b3820e) (w 0x7a412683fc916b 0x22e613a8776916f 0x1a245dc17f08ad 0xb1c21b48bd835a))))) (q (q (q (q (w 0xd0a460c453117f 0x20821a1c2731102 0x52c09048218212 0xdbc206840f053e) (w 0x1264249852d0992 0x10ac41541219056 0xe94090414b885a 0x6ac0d481a1074e)) (q (w 0x11b422284410cf6 0x11dc2118471107e 0x146c37585190af2 0x4da090c51d0ce2) (w 0x23c05e823d0576 0xd5a029c05500a6 0x1af435c40bd8df6 0x68423941378646))) (q (q (w 0xe941d3882a8353 0x8f61ce84f88357 0xa7e0b681a3039d 0xaee19e833b03d1) (w 0x132607180e500c1 0x1a228dc2af0f85 0x1af60d98579836a 0xd5a158c2bf0561)) (q (w 0xb143b446fb8646 0x20ae05880de8ed3 0x20fe17e886d0eed 0x2002440c3cd0801) (w 0x6cc0ed4801820a 0x111c34483869187 0xce01980568d13 0x37a462c01105c1)))) (q (q (q (w 0x6bc45e407b80f6 0x219e4338450917b 0x231e03180f90e35 0x1a763b380a70d39) (w 0x11ba464c89b05c1 0xab43b148cb87b6 0x2336040815e855b 0x62a402c80506e5)) (q (w 0xafc17048cf894a 0xf1a0fec1fd0ee6 0x7ec1cb48d186d6 0x2356026873291a7) (w 0x16cc1a585ad0e8e 0x19404a85628e8f 0xd7a2b1c861010e 0x16321afc7670a42))) (q (q (w 0x47c208452181d6 0x23663a0841091af 0x54a46dc4c701a9 0x84c1704153823e) (w 0x443b042138432 0x21823b0c2e305be 0xe5a46ec563001e 0xb7a46fc00f0022)) (q (w 0x66c0e848e1858a 0x47c16648e381ce 0x284052873e859b 0x61c03588ae8e7f) (w 0x239626384a301aa 0xe5a39dc73b08dd 0x1cc32548e786f6 0x23ae1d4839091d3)))))))) (q (q (q (q (q (q (q (w 0x6fc08b819d030d 0x1ece3d9840091db 0xd94477c8b906cd 0xf5423748f18e8e) (w 0x23d61b6840e91e7 0x95247bc3b107f9 0x9a41fb48f983de 0x130e26180da91f7)) (q (w 0x17ba372c0730dc9 0x70c2d348e991d2 0x23fe19185b091fb 0xfc2480c2730b09) (w 0x1d4c25743f188fe 0x2c2481c19b0ea7 0x94a482c0df0186 0x6bc03445018a02))) (q (q (w 0xc5416082b2920f 0x1d163a28442862b 0xe6c23b873b0885 0x1584222473b87aa) (w 0x9c01480868ac3 0x1a8635085fa9213 0xe5c0b0812b06f5 0x7042f485d70e9e)) (q (w 0x212410045d7837e 0x185c0f786109217 0x243e15086c8921b 0x26604c809501bd) (w 0x18aa488c03502c1 0x180a489c26704e6 0x20543b049158de2 0x24661558050922f)))) (q (q (q (w 0x246e2d281c10b51 0xaa48ec17300d1 0x242248fc7610102 0x7042d249218f86) (w 0x1d84040891a9247 0xd40b080951242 0xc12490c005006e 0x17543504925857e)) (q (w 0x1a8614184028bab 0x246a493c57903b9 0x17a248dc921004a 0x1a8e35185fb037e) (w 0x246c0dfc1bf0b4d 0x25404449218b52 0xdc2494c0df004a 0x9421b8c4990a5a))) (q (q (w 0x92c02b492b8442 0x1d8a02bc33d06ce 0x12c3a7492d855e 0x24c603f8160925f) (w 0x1694499c1bd0b55 0x444648916926b 0x13c00288c9804e 0xafc22e82b2926f)) (q (w 0x12c00882e305c2 0x5dc48e493988c6 0x23f647e85a49277 0x24f619183310b91) (w 0x24fe31782670b41 0x16ea4a0c4230c59 0x108c2cf49438846 0x11e423b8560928b))))) (q (q (q (q (w 0x24e649c89208ac3 0x251e1b287970689 0x248649089390de1 0xd1249cc36d0be1) (w 0x11742dd4949858a 0x25360d681da9297 0x26247ec02511f9 0x23f4378494f831e)) (q (w 0x78c0f2834491fb 0x1c8649e872092a3 0x77a3cfc9510f3d 0xb941b2495382fe) (w 0xdec1c84955863a 0x1e6a4abc46108ba 0x3e40344959850a 0x11641bc495b81fa))) (q (q (w 0x9841b4495d87a2 0xa4e0f3829292bf 0x2624b0c26506b5 0xfca04cc0630162) (w 0xa0c42d49638736 0xea41ff485b83ca 0x259e141836292cb 0x251a4b4c2210619)) (q (w 0x80a4b5c3650592 0x25b615982e10006 0x20ce23f83d51065 0x113c04e82190775) (w 0x139425e80d692df 0xf0a25ec0a7039a 0x84433a4971814e 0x1b0c06c42118432)))) (q (q (q (w 0x81412185828ceb 0x1a3423d42058fba 0x704444468d86da 0x57c06e81de9113) (w 0x33c38d491b9236 0x58439b808112e7 0x5e400280350086 0x7c14a810103be)) (q (w 0x1e5c1b480250052 0xa414a497585ca 0x25d40ee810101fe 0x1e5c1b481bf030a) (w 0x5e422b497585ca 0x10c026879e92ef 0x25d4012800512f3 0x77c0a3854092eb))) (q (q (w 0x15060bc845503b6 0x16f44bdc2eb0b65 0x25fe48d863c92fb 0x15044be891b0b5d) (w 0x6fc0c282e512ea 0x246e0bb81de8a83 0x6fc2a0897581f6 0x16aa2a0c1b90b56)) (q (w 0x25f42d749818372 0x260e0a0815a92fb 0xe1235bc6b708dd 0x9841b145318a62) (w 0x37c040871a930b 0x261e03180c3019e 0x15060e085410b49 0x5724c4c3b30e51)))))) (q (q (q (q (q (w 0x12ec27e498b824e 0xd9c17986e08977 0x26363b8836889fb 0x169a18ac0370629) (w 0x25ec2d741bb8376 0x1ae624186b892f7 0x23da3b3c47f0ecd 0x11f4270427b84f6)) (q (w 0x263e23f875c89c3 0x149a452c34d1149 0x11f414f4527869e 0x25862458960853f) (w 0x1602431c00310c5 0x6f44714581869e 0x2626031898891c7 0x1ea2348c4850d21))) (q (q (w 0x122c2bb47a988fa 0x4de1a381368aef 0x15aa1a1c48b0685 0x6e4481456b8372) (w 0xd7e23f835e9207 0x20b248fc00f123d 0x11f40e4482d890a 0x202e244880a8393)) (q (w 0x1342472c1c111c9 0xd1c0fa44d18372 0xd361a688a683eb 0x238a453c34b12c1) (w 0xd2c2bb48e38906 0x4de24781368aef 0x240a2b5c4830ad5 0x11fc34e49038906)))) (q (q (q (w 0x134624784d08d3b 0x9524b0c1990cdd 0xd261a481ef04ce 0x1a624c8c07f10c1) (w 0xe1234cc34d0846 0x1c9c0ec499386da 0x1e340bb87b2932b 0x9840df81df03ba)) (q (w 0x265e06280b08f67 0x884392499981be 0xee40ba815c9337 0xfa403481e30246) (w 0x26763bb836887d3 0x175403c80810772 0xda24cfc1bf030a 0xfa41f3899f0432))) (q (q (w 0x163c1338615000a 0x20403c807f003e 0x100401489990c1e 0x175413081bf0806) (w 0xfa63d981b9030a 0x183c133801f0b1d 0x220406f499f8052 0xfa40c285d504c2)) (q (w 0x7bc1c348818f66 0xda24d1c52f1343 0x20403c83b90e3a 0x6fc4cf86151102) (w 0x1ecc0c285d504c2 0x207c03448818372 0x1e940af8079103f 0x267c1f28874933f))))) (q (q (q (q (w 0x21dc44083b30802 0x1ecc2ea83e90e9e 0xfa60df818504c2 0x100c1d98875133d) (w 0x185a3d9c40107ca 0x58403580811342 0x18442ae81230a5e 0x248404e8447103e)) (q (w 0x150423b899f02c6 0xa430784030732 0x6142ea87b30c3e 0xffa091c1b9037e) (w 0x4f4034809d079a 0x37c0af8161015e 0x1ece0df81850baa 0x1a440fc3991071))) (q (q (w 0x187c29a8175070e 0x11dc16986990a16 0x1e4035854108f2 0x17540df80810c2e) (w 0x24843088163030a 0xa4307450b8372 0x184c30e850b03de 0x184422f84590e26)) (q (w 0x6fc04086171242 0x142e0dc81850baa 0x25740148241045d 0x1a41f280af08be) (w 0x20403c850b0f4a 0x6fc0c285d50f66 0x26641ff41238246 0xe241c1806b0732)))) (q (q (q (w 0x14cc091861906da 0x7bc1f482550a06 0x6142ea80290c1e 0x1852285c4790372) (w 0x10cc22586a10df6 0x51422d81830c26 0x203c095841f0132 0xb4c14b850b0c3a)) (q (w 0x140c27f85090a32 0x185c1bb81ef04aa 0x6fc2a0847908ee 0xa4307812307d2) (w 0xb4e0dc81850baa 0x804095837b1091 0xb4c04085d702c2 0x17540dc82cb0052))) (q (q (w 0x48c0df8003030a 0x1844490884e8247 0x1d3c0df81b90246 0x572091c1850baa) (w 0x1e9403441b9827e 0x7740da893a8597 0xc04342d383be 0x48a1f4c15f025e)) (q (w 0x5e40ef44338f1a 0x210c04083b90897 0x30c06780df07fe 0x48c2198069037e) (w 0x6fc48d812303ba 0xb82091c9230246 0x112c4c044338406 0x4ac0b0444b837e))))))) (q (q (q (q (q (q (w 0xe4442483ba8a07 0x175606181dc8a17 0x6fc49d80df1302 0x175e0df815f1302) (w 0x5c625684d502e1 0xda226ac1df1301 0x1e6414a83671292 0x268c416461192f2)) (q (w 0x192c32986330c4a 0x1504308864f0cda 0x10c026890900d6 0x1fc0408921000a) (w 0x48c225898100f2 0x6fc2eb84d5003e 0x187619186308c23 0xd5c30e81ef0b59))) (q (q (w 0x159c29786bb070e 0x11dc1cd8447105a 0x23e431c456788f2 0x18ba30ec4790c56) (w 0x18742b3897f11f2 0x1ac2a0818508f2 0x1402686111212 0x1fc04081631242)) (q (w 0x48c225898100f2 0x13562eb81bf09aa 0x13fc28c872106ad 0x150423c847709aa) (w 0x10c026861106a6 0x175c0df807f000a 0x6fc2eb80810b6a 0x9a400f85a089ab)))) (q (q (q (w 0x1a2227fc6630c5e 0x1db41b4456788ee 0x25e4308c79906ce 0x99c00f859c8c3b) (w 0x984315861d0c9e 0x1a6630e86248d13 0x1a640f7861d0c65 0x9cc00f85908d33)) (q (w 0xe6c2b3869904ca 0x1ac2a080050d12 0x24840b1826100fe 0x20403c890909fe) (w 0x13540df85d703be 0x13fe091844b1302 0x189c30e82650c95 0x242400284ff0d12))) (q (q (w 0x135413081df1242 0x1e44c0844b0246 0x6fc2eb808100fe 0x112e22d86488247) (w 0x79c160829506c5 0x48c2d244d583ca 0x24c0af41238382 0x57c03f80048383)) (q (w 0x1d3c06e891089ff 0x48e4918123037e 0x6fe2cb82690c49 0x1506229814102b9) (w 0x19922b3c1a109c1 0x185a2ebc6590736 0x242c1cb461d8f46 0xd0e1ea83428d13))))) (q (q (q (q (w 0x51e229814703b5 0xf1a34cc4230c75 0x98429446fb8442 0x1db6490815c8e27) (w 0x16a23d9c0af01bd 0xc4416d482d8246 0xdb4298846e8623 0x24ea298c47707aa)) (q (w 0x20e60ef81dd035e 0x11742dd84230b79 0xb0e16184369087 0x192221bc4230cc1) (w 0x2aa424c5d30656 0x108c2fc40b7816e 0xe6c22148758bee 0x11e423b887e90ef))) (q (q (w 0x6bc0d6854890ff 0x11522a4c1db03be 0xb443b347f18fe2 0x11dc3a242d1931e) (w 0x2206007815e8e8b 0xe6c2984909800a 0x15ec27045318846 0x23044bb490b88fa)) (q (w 0x1ee07d807a9183 0x22fe22988bf08ad 0x5521d7c17f075e 0x1adc2074155823e) (w 0x1a7c28382568d6f 0x48c47e85a89247 0x27c46780d691fb 0x68436f85b712ba)))) (q (q (q (w 0x161402580eb0b52 0x1dbc01085b9000a 0x169436984790fae 0x93419e85a30052) (w 0x1e8417b8771110e 0x10ec1b0831d0f16 0x16b418c88788dbf 0x1e8218cc5af06a2)) (q (w 0x1b4433482c10ff6 0x22723ebc7470dc2 0x1b4c12187fb8ee2 0x97a4a4c7d70e8e) (w 0x7e60f481f9062e 0x25243d083370672 0x1d1a18bc7470fae 0xc5c18c87d786d2))) (q (q (w 0x1dc4188825e8633 0xcdc0f4831903ee 0x16a20fbc7470672 0xbe41b4431188ba) (w 0x7dc3d087470633 0x16f436f83689293 0x7de0fb89490e8e 0x1640d380f5093d)) (q (w 0x16ea23cc47908ea 0x1b7e2db849f88b2 0x252a168c2d109c2 0x16a40b184430846) (w 0xb440ca81a103b6 0x15142a386eb0ce2 0x1d0a168c47507ee 0x11e42d582d101d6)))))) (q (q (q (q (q (w 0x1f7c2d185bd0736 0xb2419d85850f42 0x1b8413f86d10b72 0x7dc130827904fa) (w 0x1d1c18e83170b6a 0x16bc3b882da83ef 0xcdc0f4820f0626 0xd443c587470672)) (q (w 0x1dc43eb81f70b5a 0x16bc3a3878b0672 0x7de0fb85ad06a2 0x17aa107c4230ded) (w 0x217a164c62700e6 0x131c35242d18752 0x1ac04f80de8627 0x11e63bd82de862f))) (q (q (w 0x1a1a02dc05b0b09 0x48c0a9477b890e 0x35c361825282a7 0x1f5e46d84ae8d87) (w 0x1f7e2fc80730cb5 0x11ea189c313095d 0x1a0246dc12308fe 0xb1c21c46818246)) (q (w 0x25e607481d09293 0x235a08ec11d02b1 0x162430d41598542 0x1cc32a475b8eb6) (w 0x25fe07f81dc91af 0x15c24c0c10503b9 0xc324ccc47f04d2 0x1a3c22148ab9156)))) (q (q (q (w 0xcb619684f68d1f 0x215a0d1c1a30349 0x220c2ac41a584d6 0x1f1a135c1390862) (w 0xcbc19647c785e2 0x5ac0b28498865b 0x12664be8682865f 0x11ba055c0190155)) (q (w 0xfca21ec3f3087a 0xf0a234c44308d2 0xc8c1ad48578a76 0x268e46f8688933f) (w 0x114a4d2c97d0f55 0x12ac1f049a78752 0xf5442b88da87c3 0x22d645a84ae8957))) (q (q (w 0x23ea4d4c3a30709 0xefc18649ab81ea 0x205c14143bf88e6 0x10d40be8454902f) (w 0x11fc139899e935b 0x9cc19884a0933f 0x18ce23f87470c66 0xc2a4d7c1230cf9)) (q (w 0xec435049b1864a 0x214417e83648d43 0x12663a384989367 0x7a22a5c1230a95) (w 0x26d6200871d049a 0x1dda4dbc7f706ce 0x1b427949b98672 0x26ee05080a500e2))))) (q (q (q (q (w 0x26f6034817d03b5 0x1d4a4dfc32308e1 0x1cda3a9c123014e 0x1ddc36049c18e4e) (w 0xcf4370899c9387 0xcf43bb49c58676 0x1ad24e3c36706d2 0x103a4dbc27d136e)) (q (w 0x14ac030836f084a 0x27261478366884b 0x13224e5c2c51369 0xf9c43249cd865a) (w 0x62a1f3c4010806 0xdb4255418b8246 0x21961b684128957 0x100a3f3c09d0fcd))) (q (q (w 0x56a146c3ab051a 0x15aa1d5c13f0286 0x26d41b449cf81d2 0x1d424dac3670fee) (w 0x1e40af47518442 0x29c46786a493a3 0x274e0bc815c919f 0xe524eac3230c91)) (q (w 0x3c40e949d783d6 0x1d2e0f7874a93b3 0x276e06780c712c9 0x244c2c882650b39) (w 0xcc4090887e9227 0x277623f864e90ff 0xa041d9810d0805 0xa0626685a6821b)))) (q (q (q (w 0x16524efc4cd0b55 0x19d447c49e18646 0x1f40af467580e6 0x278e0b1815e80fb) (w 0x74e06c81d300d6 0x14fa4f2c3a908ad 0x14fe23684710476 0x128428882350619)) (q (w 0x197a4f3c3210f92 0x8342ab454f8a9e 0x27a608f86808aaf 0x199419282a10f59) (w 0x26824f5c63d0ba6 0x7bc1c449ed80e6 0x18a41ea862a93df 0x47c150841293e3))) (q (q (w 0x123c02e896093e7 0xffc0678728891f 0x27d6191864292c3 0x12424fbc43508a5) (w 0xc942e144918536 0x27ee06783fe93f3 0x166a4fec0731325 0x16324ffc6550692)) (q (w 0x280630283498692 0x181430488770c19 0x1834053865e90ef 0x197c27d85d29407) (w 0x29c32e4a058c1a 0x14843044a078c12 0x28260d789808a43 0x16b4505c2670b09))))))))) (q (q (q (q (q (q (q (q (w 0x16c2d14a0d86b6 0x283e19885a280b7 0x1742508c3310ba5 0xc8c5064a138662) (w 0x285e0848952942b 0x24c04d81291181 0x16e2094c17700ca 0x28661ad85ad04ca)) (q (w 0x15e24d2c7211349 0x77250dc1db1186 0x1a250ec6bd0fea 0x5dc35f4a1f9062) (w 0x198c1af865e8d7f 0x2116422815c86bf 0x28862d685770b71 0xd0a0ebc10503ad))) (q (q (w 0x27844fa864501d6 0x99434343438646 0x285650a85b093eb 0x5720ebc1b503ad) (w 0xe2c1714a238836 0x105c229815f0717 0x76220bca2302ba 0x107a511c10713f6)) (q (w 0xd0c1ac42c7858e 0x289641481da8687 0x228417041d783ae 0x5e42a088c0944f) (w 0x7a415482e29453 0x10041ff82870d4e 0xa34002806907ca 0xa1e08781730106)))) (q (q (q (w 0x18e431a86990d21 0x1982146c63d12fa 0x1ea431642a98f52 0x18b60fd8a2687ff) (w 0x197c2a784ab0cc5 0x12ae30686650cb6 0x18ba2a7c7f910c1 0xaa433143ff87fe)) (q (w 0x16744a2867a8553 0x1f22cec5a10d16 0x994154469982ee 0x19f439c47f987fe) (w 0xb7c42382e28e73 0x289e1cd8738908f 0x1ca220bc179082d 0x28ae031810b075a))) (q (q (w 0x25da516c0cb0225 0x1a5447d49778752 0xe6c3a6469581d6 0x28be22f85b08e9b) (w 0x23d21f4c3e902b9 0x28c6330865d086e 0x1954479c42311e5 0x1a232cc6570cb2)) (q (w 0x9cc5094a339002 0x15743d586870b3a 0x18cc2e34a138cfa 0x284c17585930c72) (w 0x286a319c43b06a6 0xc02509c4591456 0x11644bb89a7082e 0x105e1a989a48603))))) (q (q (q (q (w 0x57c511841b0715 0x105a1c5c84502ba 0xe2c22d8a1300b6 0xd4c18084591456) (w 0x6d42bf4301905a 0xe2e46181db03be 0x105e0af8881010d 0x133a180c30101a2)) (q (w 0x574092830100c6 0xea451443018716 0xe2c22f89a48717 0xe43e0438b86a6) (w 0x7ec3e182e1057e 0x106c3428a0c8837 0x1c8402d838b02ba 0xc0422f86991436))) (q (q (w 0x1b8a1c5c82d06a6 0xe2c20dc46510c6 0x42c1f4438b8602 0x105a267c8c303be) (w 0xc0406884cf09b2 0x283c50643018716 0xe2e33e851900b6 0x105e2c382730ba1)) (q (w 0x133e2ff8a010bf9 0x105e34387cb082d 0x7060ef81c1105d 0xc06180868581a2) (w 0x15da3e0c07d105d 0x572422c3530e42 0x25de0db8125824a 0x2696002808302bd)))) (q (q (q (w 0x25f42dc88450b59 0x1a42422c82d06a6 0x743654a018846 0x6da509c301141f) (w 0x77c0828a1b8372 0xc061808a1303b6 0x18a220cc41911bd 0x63405385af13fe)) (q (w 0x12bc28284a3099e 0x116420c882d08f6 0x3c0b08115004e 0x3240ee44198d96) (w 0x78c19f8069036a 0x20f41538305007a 0x5cc1a9841905c2 0x11c021817702f2))) (q (q (w 0x32618086cb0022 0x16c2d48123082d 0xd4c4be80c90833 0xb1a267c30102f2) (w 0xb1e1718847071a 0x7721c9c41d0725 0x1a420ec10713f6 0x2814223839913f7)) (q (w 0x149428e84a30ce2 0xd4c390897d06b2 0x284e001802a93ff 0x116c4ff8051113e) (w 0x5cc0b180d108b2 0x32402d817702f2 0x12267c4cf0602 0x2052015c02b113e)))))) (q (q (q (q (q (w 0x133c01580031232 0x2442267c0c901a2 0x1424ffc003010e 0x27fc0648a2388b6) (w 0x3441808177099e 0x133e4ff8a228193 0x128c33884471409 0x9841ab85250a3a)) (q (w 0x107406783990802 0x25f435e87370e42 0x43c29e816306a6 0xb8c353841c9447) (w 0x208c157891100d2 0x5cc22c845b1446 0x324180817702f2 0x28a600e86e29447))) (q (q (w 0x283c51480211089 0xc040bc8a230192 0x222c1638910908b 0x2114411812b055e) (w 0x324180817906a6 0x21164ff8004858f 0x344064801d058e 0x111a064c30102ee)) (q (w 0x157450882610f7a 0xb1e33e87ab0d0e 0x2872381c1b50e05 0xb1a3dec17702e6) (w 0xd4c4be8069020e 0x16c416817702e6 0x1ef4180816302f2 0x324431802b0602)))) (q (q (q (w 0x1b2c20c42c781a2 0x218c015897d058e 0xc040bc835301a2 0x27fc46e42c78192) (w 0x5dc06882c70833 0x1d52163c0c90602 0xd4c4be873913d6 0x244414384648eab)) (q (w 0x20b43aa8823009a 0x1ef439b841d0732 0xc040bb817902c6 0xb1c29e801d0192) (w 0xc040bb80d1108a 0x28823aac2c7003a 0x20b402687210042 0x25f41638755141e))) (q (q (w 0x14180817906a6 0x2f23dec2c7003a 0x7ac17283ff0ff2 0xdc44f82e305be) (w 0x208c02687210832 0x1d54507882d0f7a 0x5e40bb80c9058e 0xd4c068830102c6)) (q (w 0x326068875a817b 0x6320c4c1230311 0x48c0c3418d8246 0xb1e09187d8830f) (w 0x23e2180c1230d49 0xd3c495435186a2 0x1a9624689aa87ff 0x15023aac3471361))))) (q (q (q (q (w 0x1941d7454182ea 0x69623f81a4875f 0x258a1a5c34b0f8d 0xd1c4cf475b890a) (w 0x1ef609188ce868f 0x13523a6c4850e99 0x48c34e44d5857e 0x1f1e09188aa8d3b)) (q (w 0x1b92350c1e50d41 0x48c3ea46e58386 0x19e624386788fab 0x22d23ecc48b1145) (w 0x5e446047f98246 0x102e091840a908b 0x1eaa44fc34f1245 0x6f425e48a38902))) (q (q (w 0x5560918154897b 0x26fa1a5c4870695 0xd3c4b448ab8902 0x85610a8216869f) (w 0x19d210bc47f0ae1 0x237c00245718386 0x79414946758096 0x77c0d6857e8527)) (q (w 0x20c449d883103b6 0x24da45ac0bd0aff 0x250433d48c18096 0x195a467c62b0c4e) (w 0xd7a46fc6631462 0x16721afc5a104e6 0xe6c32a459d84e6 0xd7c2ce876707ee)))) (q (q (q (w 0x167c09085a086bf 0x1c7c1af80eb0b46 0x48628e86710a3e 0x1bc21afc8b50d09) (w 0x4a4034451d803a 0x14741af4129835a 0x20c378435f817a 0xd0c2dc81210a16)) (q (w 0x25f402d84170e42 0x22d4022837b06a6 0x118c1af817902ee 0x118405e851d017a) (w 0x48605e845d017a 0x117409088c10179 0xe6c3ec40bd817a 0x426084891a8243))) (q (q (w 0x19121a1c6bf00d1 0x19042ca86490e9a 0x23740bb884e86bf 0x213c48444178832) (w 0x14761ea864c8833 0x38413083990809 0x167605e85b28a3f 0xe122cfc90f0b61)) (q (w 0x34e1b683c301a6 0x166a3a6c31d1309 0x1f660538a0701d6 0x14bc29b80d30cf9) (w 0x34e1ea875b0a86 0x34a45ac84f1349 0x16e42db88c18736 0x143c18548f98b6a))))))) (q (q (q (q (q (q (w 0x1fdc13083f50a86 0x197c0f482a107aa 0x23e433186491092 0x1e7c3cc81dd01c2) (w 0x11842ce8463008a 0x1a140b98177120e 0x118431b49078b76 0x18e4075839b01a6)) (q (w 0x18f431d85930c6a 0x96c1c74593920e 0x1e7c1dd8611052a 0xdec0e08177008a) (w 0x1e64231859308c2 0x18420e0c59d01a2 0x12aa1ddc799052a 0x1ea22c9c0d111f2))) (q (q (w 0x48c0ca890b12aa 0x18d6070852103ba 0x167434281630b26 0x164e0e080d10956) (w 0x30431bc25907a1 0x30c31b463b8226 0x1b5431d81dd0e6e 0x1e643cf8611052a)) (q (w 0x1ccc117463782ee 0x44c51680c107a2 0x18dc02186bd03ba 0x7042ce87990b26) (w 0x1a140bb80d106f2 0x181446086068183 0x16dc4af87668227 0x236c341871f05ca)))) (q (q (q (w 0x18d421181130246 0x117c06885b90956 0x58c0e0859d0182 0x168a060c5bb0d0a) (w 0x44e21185a90b3e 0x183415081230f59 0x44c255c6491092 0x7042a780c08b27)) (q (w 0x48c36e88da8b3b 0x44e08986630c1a 0x6842cfc32b1215 0x17fc31885c70246) (w 0x10c03581130c7a 0x774070859d1222 0x704060841b08be 0x167636585928227))) (q (q (w 0x167e2e381230b3d 0x18f42ff86310d7a 0x167431ac1950b8f 0x1f040bb88630226) (w 0x30420d845f01a2 0x1522060c5bb0382 0x3045048109123a 0xeac35e81b68227)) (q (w 0x42400e80d1010e 0x76c0ef80c70226 0x7720e0c8b50182 0x20042c9441b9042) (w 0x5cc20d863500d2 0x30408981090382 0x3060608a290b76 0x76c0ee81730fe9))))) (q (q (q (q (w 0xd0a084c0c10d7e 0x18c2089c1df018e 0x164c31e85ff0b3e 0x4240ca81131186) (w 0x44e2dd80c10afe 0x171c03487030b25 0x1afc0b985bb032a 0x44c08480c10afe)) (q (w 0x44e19b82828213 0x134002886311b9 0x344060857f0212 0x4263d485ba8183) (w 0x242a0e0c32b0b45 0xd0e32986510e42 0x2112094c0c70251 0x6da032c0650136))) (q (q (w 0x213c00241d783ae 0x20bc0dc81d68837 0x221409480c701a2 0x3040bc81df00ca) (w 0x152609f89d283af 0x152442283a907d1 0x77c094806503ae 0x3440608179110a)) (q (w 0xda4456861080cb 0x16a418985b68183 0x75e13483508253 0xc4e2d0865b0c5e) (w 0x38441684590251 0x4a603281dd08ba 0x1a72060c7990181 0x29c0c5454984d2)))) (q (q (q (w 0x1f2436385b70b27 0x1ce22cec1950246 0x1922cfc97b0cda 0x11642ce45c78622) (w 0x19609485c700ca 0xdb403588af0d6d 0x4a6298842307aa 0x108c3ad86730cf5)) (q (w 0x193c326864b07aa 0x20428545318ca2 0x163409086028b3b 0x48609186090c0a) (w 0x19443278a010c95 0x17fc17586028b8f 0x18c6230882c8bff 0x175e39c87a90bad))) (q (q (w 0xe6c31ac9430885 0x18ee0d086588c6f 0x19ce2d185670b75 0x9841b18683863a) (w 0x19f42a1856d07ee 0x1a1617281230736 0xe6c33e855d0c69 0x163443f85c08c6b)) (q (w 0x48c30586090c06 0x170431985b28b83 0x12aa34ec97d117a 0x18f631e866508be) (w 0x168a35bc8cd0b49 0x76a36ec5a90342 0x20e407d88bd0f46 0x14c23e0c0650b4a)))))) (q (q (q (q (q (w 0x16f44be869d00b6 0x171c02d86328a63 0x14c431e85c18b82 0x3ec07087a303b6) (w 0x76a298c97d01fe 0x1a40ea85c782e6 0x14c40eac0f701f6 0x197c508875c8a63)) (q (w 0xaa42b685d70ca6 0x7c2e042a98cfa 0x12ac33245c192fa 0xa34154845f0b82) (w 0x1b5c4be882d032a 0x77c0db81630186 0x6de298878d03ba 0x3ec0db87a31449))) (q (q (w 0x1f040db82d301ee 0x233a0dbc0650b4a 0x150c1cd88fb0052 0xc74270428d8aba) (w 0xb9434283650cc2 0x1a4414689448553 0x1b8c322428d8cfa 0x19842e886090816)) (q (w 0x15b43638511051a 0x20b407f867d0f92 0x7543d1888101c2 0x16d43e080650b4a) (w 0xa3603285a503aa 0x16d42bd82a90b51 0x3840db882d051a 0x7543d181db032a)))) (q (q (q (w 0x16f403287c10b4a 0x3ec3d181db0d7a 0x16a2146c0650b4a 0xd9418e857b0ce6) (w 0x16f4416810905ca 0x1f040db87d1036a 0x77c0b181dd0f1a 0x1e3403441b7851a)) (q (w 0xa3635f85a50202 0x41c0ee89870b49 0x6de03281b7051a 0x116c39087ab0b65) (w 0x25f42d280ff0242 0x38403281b708ba 0x20cc3a6898e81ff 0xe6c2db82e50dba))) (q (q (w 0x11744164121944e 0x9c427b42a9836e 0x3fe07f81de85a7 0x289c2cf87cb0b99) (w 0x25f415480ff02c6 0x194c50887aa81ff 0x3fe4be82a901fe 0x76c07d80f71051)) (q (w 0xcb434b44ab83be 0x10b41d383a50f56 0x5dc24c84470b3e 0x1574255816302e6) (w 0x112a196c97d0cfa 0x3fc19686530a2e 0xaa40db80650b4a 0x16a07fc5b912fa))))) (q (q (q (q (w 0x58c2cf432d803e 0xfcc07081df0ca6 0x150c326866d07aa 0x187449343a78cfa) (w 0x58c0b98177144e 0x16f44be81c50956 0x1942d283a7065a 0x3fc15481b708b2)) (q (w 0x116c42440ff8b72 0x197c2e983d50352 0x4842da43a78c1a 0x5dc3d189268243) (w 0x1b9a216c4ab02e6 0x112e0348447836a 0x77c0ed80f712ed 0x6dc032845d0b4a))) (q (q (w 0x116409083a68933 0x1174154867d0ada 0x12640b180ff036e 0x1942d2842d0b72) (w 0x20448281dc81ff 0x116407f812183aa 0x6dc032845d0b4a 0x13644b9872e81ff)) (q (w 0x1c6a154c1010dea 0x5cc0bb8069112e 0x20aa154c1010552 0x1ca43978097812e) (w 0xe9c38182a8874f 0x19422e85a50202 0x3fe0db80ff08b2 0x169404085030e9d)))) (q (q (q (w 0x1960db806501fe 0x194c326866d01a5 0x34e328864f0c96 0x1e7c3cb847906c9) (w 0x2484084804f05ca 0x2f4069806502c6 0x3fe20c85bd01c2 0x23400c8135016d)) (q (w 0xf041e1846f0886 0x14dc3758671070a 0x150c2a285470a5e 0xf541b6842307e6) (w 0x17742f185df0736 0x7a200cc5e10bca 0xda41b2833b0d5a 0xf402b40b78f2e))) (q (q (w 0xbcc17b81e90092 0x6c40ed8173016e 0x6405e80ff01a6 0x660c2806501c2) (w 0x1932024c6670c9d 0x34e328864f11e6 0x1a3a00cc0191071 0x193c32984230cda)) (q (w 0x135415940ff8ca2 0x12c4118761009e 0x58c032892101fe 0x662308018830b) (w 0x6c632b80eb0b31 0x13fa00cc45d0031 0x49e3b68921024e 0xa4022838b0309)))))))) (q (q (q (q (q (q (q (w 0x49c20c804b1046 0x6622e801900ca 0x49e0af809307d1 0x6160ef81db0372) (w 0x6de302863b0b99 0x12cc0ed80dd0755 0x18120c2c019030a 0x182c30486070252)) (q (w 0x20ec1c341298246 0x57c097806b0072 0x14cc1cd815d027e 0x4be0ca81290afa) (w 0x56c15b806b1351 0xdb408a811b0972 0x242c23783d907b6 0x10dc32e88df0c12))) (q (q (w 0x14cc32c812f0cc2 0x1f242be856d0e82 0x4a60ca81290cfa 0xe141cf839d0d9d) (w 0x8dc051815f00d6 0x11cc1e18429084e 0x15b429a853b08de 0x26bc46d83d506da)) (q (w 0x198c32d860d0cbe 0x7640ca81290cca 0x4a60c280650032 0x2dc0db86370b71) (w 0x3fc2ae856d05ca 0x2f4490867d0212 0x58c00c80650b4a 0x22c055412f8252)))) (q (q (q (w 0xe141e083c30eb6 0x4cc29785370e3e 0x21dc3a2855d0aca 0xf541b6873b0166) (w 0x181403484230736 0x48c30586090c0e 0x5dc09780d10c6a 0x4a40b1801902e6)) (q (w 0x1b3a045c5b50b72 0x11bc11b82bd0852 0x16f2055c1a10352 0x64416408b8116) (w 0x1d6c07081de8167 0x9cc4f0412987aa 0x150c09485b6825f 0x16e42da80b30cfa))) (q (q (w 0x9841b4851c8167 0x289c3ad83f705ca 0x16d433e85430736 0x12cc2d28921017a) (w 0x3840b9816300ca 0x9b416941298166 0x56e00c85a88267 0x6544c785790e41)) (q (w 0x98422d81dd06d2 0x289c419856d05ca 0x22c0ad81230cfa 0x2cc0bb817302c6) (w 0x16d42db839b0252 0xda2045c5bd0b72 0x31c50d40b3852a 0x4a600c81db03be))))) (q (q (q (q (w 0x21dc2ae89210cf9 0x56e0b1860b0846 0x2f407f868306c9 0x15b40b1810905ca) (w 0x4a40ad81230cfa 0x189a0c2c0650032 0x7ac12e82570e2a 0x1ac1e882e10436)) (q (w 0x2bc0ee80df019e 0x14d40c285a501ee 0xb941bc88db0a0a 0x56c09180690212) (w 0x5cc00c80650116 0x16e4094816302ee 0x49a084c08b08b2 0x77c0da81b30dda))) (q (q (w 0x49e00c810903b6 0x2f4094c44b0b49 0x3fc17280b682b7 0x56c2d481230bae) (w 0x58c03280190212 0x16e4093817702e6 0x662de808b08b2 0x180c0d0857b01a5)) (q (w 0x6841a1408b8b96 0x22c22f85cb0c06 0x2de07585488117 0xac48b889b1095) (w 0x18b40258823009e 0x64230804f86f6 0x13423240d380ca 0x3fe431802b1046)))) (q (q (q (w 0xa144ac87710d5d 0x19407f80188213 0x334006412781a6 0x1a408289810212) (w 0x218c015808b0f3e 0x1064490817702e6 0x117c06985a5017a 0x3609380650032)) (q (w 0x22e00189191079 0xe3405ec949083d 0x2444445812b05c6 0x22e0458005055e) (w 0x3422e80d38832 0x1cda006c01900ca 0x77406f818f0186 0x3404081d503be))) (q (q (w 0x1174027400d8032 0x13e00c806508c2 0xc02082c8630d95 0x4140064109898e) (w 0x1a2027c019009e 0x582082c6bd0b8e 0x20c0ff896f0726 0x10c002883d1096)) (q (w 0x13c00c80650832 0x5dc466400d801a 0xf3c0ea80de809f 0x204027859d06f6) (w 0x482093c00d0032 0x1674093837508ba 0x16f400c800d009e 0x66431802a801b)))))) (q (q (q (q (q (w 0x412015c57f0019 0xac20b41058e06 0x48619585668057 0x49e230837b0ce9) (w 0x642a782871221 0x1a6420c812701fe 0x6600680650056 0x77c20080cf0e6d)) (q (w 0x117435f84ce8057 0x1afc0828019001a 0x287404540ff801a 0x1164515841902e6) (w 0x19400c80ff08ba 0x225c1464019801a 0x40406889750e36 0x1a2032c00d0032))) (q (q (w 0x23340b9808b8baa 0x19404080df009e 0x3600680190202 0xd4200cc5ff0c19) (w 0x273c2d5404f84ca 0x108c33d40658b72 0x15742dc85b50b76 0x48c1a9897d0cfa)) (q (w 0x117407fc6f10b52 0x169403285a8820b 0x16b2032c00d020a 0x27d422d812f0046) (w 0x414416877b0f56 0xd4c4be80ff00ca 0x1e1c48840238b72 0x3fe0028065909e)))) (q (q (q (w 0x41600280430659 0x1d82011c02301fe 0x3fc014874f006e 0x1acc45540238046) (w 0xe443041278646 0x101c2b1412f82c2 0xbac16f85ae82b7 0x184a0b9c76505ca)) (q (w 0x8c2de417793f2 0x61617282de8047 0xacc0f282bf0865 0x6ce1508864831f) (w 0x27620c7c18f0ec5 0xc400241b782de 0x49c0e385608373 0x17ec30584230646))) (q (q (w 0x9143b741278246 0x71e2c1825f03c6 0x1e607e807901bd 0x16a20eac3e5118d) (w 0xe40ae41d98336 0x9b6486860e8073 0x49e09181270c01 0x170a142c6f108c9)) (q (w 0x1b8c14242878662 0x16c2146c461050b 0x3414681270f9a 0x49e142845f02e6) (w 0x19e40f281e70e25 0x57421081630872 0x1401a8037083e 0x49c01185af05d6))))) (q (q (q (q (w 0x2f40ae417386ee 0xd401b888b017b 0xddc0938173000a 0x96612c822e82e7) (w 0x49e093845902e5 0x49a02fc05f0b09 0x16f407fc0ff020a 0x49e1518490820b)) (q (w 0x137c0e7867f0311 0x118c430417389da 0x1fe03f800308b6 0x1e72115c22b0eed) (w 0xc46e4285804e 0x1fe231807f08b6 0x20540ff82ab11cd 0x117c142807f0106))) (q (q (w 0x1dca03fc0270f16 0x7f600181fd0566 0x1d7a0ffc0031191 0xa1613a86e1054e) (w 0x107c17c82f30871 0x4ac157888b101e 0x11641bb80050e8e 0xa3622d87a100fe)) (q (w 0xa52154c07f0dc5 0xa40324295842a 0x63a155c07f000a 0xaac3108763006e) (w 0xa3603f828d0552 0x17142fe832b0351 0x3642d242ab8c46 0xafe1b387468567)))) (q (q (q (w 0xcdc19c81f90519 0x1e743d082bf0e8e 0xdec409800483f3 0xafc42c8692857f) (w 0xbdc3b888871122 0x1b4c0fd889d05f2 0x7e4146807f0e8e 0x7e64f882aa80ff)) (q (w 0x1fc155c2a90f15 0xaac13a87fa80ff 0xafe03f828d0e8e 0x7a417e825b0d25) (w 0x9d413c828d04fa 0x1fc22f837b0556 0x1f9c03e425b8e8e 0x1d1c12d836480fb))) (q (q (w 0xaac13a82790dde 0xafc3d0874700fe 0xaac14285ae84b7 0x1fc12d82a90db2) (w 0x8b43b8407f8e8e 0x1dbc1f1877084b7 0x1d6417b825b0da6 0xa363688746850b)) (q (w 0xaa636982431129 0xd8a155c0590b09 0x7dc1b342bf8efe 0xaae15585a285a7) (w 0x1faa196c6a50b35 0x24c4c443378752 0xe2e16883a90722 0x1d1a169c2d30e8d))))))) (q (q (q (q (q (q (w 0x1d1c13a877106ca 0x16bc0fb878b05a6 0x9f42dc438d8db2 0xa243bf88588727) (w 0x66c07a858c873f 0x1bac38f846f0ece 0x108c222855f0aca 0xf54169826108ea)) (q (w 0xe9e03f82810b7a 0x1c7c23788190ecd 0x11d42af85650dd6 0xeae1ea82d304c2) (w 0x3840ca88090ecd 0x11140b181df03b6 0x98423a83d50756 0x20f400243ab85a6))) (q (q (w 0xc6e1c6831b009a 0xf3e0ef89c103b9 0x1d1a146c28d05a5 0x1e721c9c2d30726) (w 0xe4e1c983d98636 0x16ec1d382cd0c0d 0xb4c3a383d904fe 0x5a418d85af0726)) (q (w 0xb941c6846308b6 0xb360fb874706ca 0x16dc2dd84230755 0x116c16685ab0726) (w 0x1d1c1b282e5071a 0xeac2d542cd83ee 0x17cc2fb8875074e 0xf6413f807f059a)))) (q (q (q (w 0x118c22d839305a6 0x1d1c1b282e5071a 0x23c203fc5bd03ee 0x1fc1c683d9051a) (w 0x1e344a9806880ff 0x29405084f283ef 0x1fc22f838c8143 0x29c23e87f880ff)) (q (w 0x277c2f4428d8342 0xb4e05385b6859b 0x183c23e8803069d 0x1a8c30f86130c32) (w 0x1fc2b5431b80fe 0xe4e24181ce871b 0x183c1ea847f1335 0x186c2e186130c32))) (q (q (w 0x11fc33143a780fe 0x11fc31543ab88fa 0x1fc1d5857b03f2 0x15b440e84e283f3) (w 0xf6633e819b09ca 0xf96462867705bd 0x21ba20bc8c50009 0x20644c744278246)) (q (w 0x150c2b683f5085b 0x1bf41ec43f587aa 0xc6c140807f0246 0xaec1fc876f01a6) (w 0xbe417b87951396 0x117422c831d06c2 0x200a069c5b307ca 0x263c2dc431b80fe))))) (q (q (q (q (w 0xd3c287856d07b3 0x10ce18e85b10336 0x16da21bc2bb074d 0x10ce17b84370866) (w 0x263c2b6850f069d 0x193430a864f0336 0xc7406984330c7e 0x34e1f285ad08b2)) (q (w 0x18a4317828d0b89 0x6843e3428d80fe 0x16c4219c22100fe 0xa342db80a70b46) (w 0x272c15d81010b4a 0xc741b082f905ee 0xc12146c3e508b2 0x42c03488c3089e))) (q (q (w 0x78c12387951396 0xa341a0833f0e06 0x34c1f282c508b2 0xeac091831a851b) (w 0x17241ea856e860b 0x1fc1d581230c8a 0x7e42db8305069e 0xbe417b82bb0246)) (q (w 0x14541a741f9863a 0x16940ca897e860b 0xfd43a8898f037e 0x144c287853b0ada) (w 0xd3c1ea847f0c4a 0x18fc312864d0c9e 0x116418e828d03f2 0x34e06983e508ba)))) (q (q (q (w 0x14542d8834f0b6d 0x1204091831d0d3e 0x34c22c85ad00fe 0x7e62aa843081a7) (w 0x1d9a146c17d1185 0x34c188433f885a 0xc4607c85a481a7 0x1fb21a0c0a70865)) (q (w 0x17c2d943e5886a 0x10b6085895280bf 0x1cc261443580d2 0x58c3f8443780fe) (w 0x91c126876e8873 0x11d61d98870888b 0x26ba145c28b06d1 0x1474327447980fe))) (q (q (w 0x3ee07d89528923 0x28ca24cc3d50ea1 0x12ce14684ab942e 0x8843dc44c38b32) (w 0x13561cd86a4899f 0x124a26fc07f1431 0x1642ca44ed82da 0x144e02f85aa89e7)) (q (w 0x133a28ec0e90399 0x6f44bc452f86d6 0x14de23e85bc8a63 0x15162cc80730b15) (w 0x151e31489f10785 0x7740ed878f0f25 0x153e16088e08a93 0x155632b80730be9)))))) (q (q (q (q (q (w 0x15f22afc48113b9 0x1fc33e456180fe 0x159603f87ac8ac7 0xc222b3c3b307f9) (w 0xc2603f82210a02 0x34c16f854f12d9 0x153e4a0862e8a03 0xd621aec07f06b9)) (q (w 0x1fc186435980fe 0xc2e03f830a861b 0xd5a1adc07f06b5 0x1fc16b435780fe) (w 0xb6603f82d885af 0xc3a16ac07f05a9 0x1fc129430f80fe 0x95603f825484a7))) (q (q (w 0x95a128c07f04a1 0x1fc387425780fe 0x15be03f87a88ad7 0x1b22278c07f09e1) (w 0x1fc0e4457980fe 0x12be03f84ae8393 0x1a7a2bdc07f0f91 0x1fc23d457d80fe)) (q (w 0x15fe03f87d488f7 0x1c92205c07f0815 0x1fc268458b80fe 0x2e03f800a89a3) (w 0x240a2cec07f0d0d 0x1fc444459f80fe 0x171e03f88328b83 0x12e22eac07f0d19)))) (q (q (q (w 0x1fc25044b980fe 0x175e03f86908943 0x1f3a2eec07f0d85 0x1fc48545df80fe) (w 0x178e03f86808bc3 0x236a2f2c07f1331 0x1fc1df45f780fe 0x17fe03f8752877f)) (q (w 0x273a10bc07f042d 0x1fc337460b80fe 0x188603f88a28c3b 0x1b92319c07f0fad) (w 0x1fc2b8463580fe 0x18de03f89e68ae3 0x283231dc07f0ff1 0x1fc247463d80fe))) (q (q (w 0x194603f89e8891f 0x1a5232cc07f144d 0x1fc1a1466580fe 0x19b603f8a148687) (w 0x1f2a337c07f0e71 0x1fc006467380fe 0x3fe03f80fe801b 0x27d2011c07f0045)) (q (w 0x1fc082467580fe 0x1f74122823080ff 0x1402082c27d0802 0xecc45d42318efe) (w 0x19de24185aa8a03 0x21e233cc50d05ad 0x8ae17c827d0456 0x1a233dc1010b49))))) (q (q (q (q (w 0x1cf422b43e587ca 0x23dc1d880cb08a2 0xa262dd82890d42 0xddc20f80350259) (w 0x251c3ff87ed0582 0x11644d9867712d6 0x19dc38185bb08ba 0x19dc4d6850100d2)) (q (w 0xa244d9877f0b76 0x107c50982b0806b 0xaec0ed86cd027e 0x113c0ef810f0202) (w 0x221c43c83770892 0x116422e88110f2a 0xbfc17c85bb0cee 0x1da44d9803506c2))) (q (q (w 0xd64d9803505fe 0xb0a007c00f0111 0x2263f689e5028a 0x1772096c1eb04a9) (w 0x1ada09fc221014e 0x14c40e7814582c6 0x84e10983b68513 0xac60ba8983134d)) (q (w 0x32e3fe80cb0f75 0xede00185690ec5 0x74e27784c703a5 0xbac2be86bb06ad) (w 0x1bac2bd4449890e 0x1406053857e88a3 0x952096c12d05b9 0xb76132835d0df2)))) (q (q (q (w 0xe5a120c24104b1 0x9f406542598102 0x14c6150856486bb 0xba187c2a1061d) (w 0x1fb2017c0c7019a 0x1fba063c3a9107e 0x9ec3a481e90ffa 0x9ee06f85a4819b)) (q (w 0xb322b2c11f0c11 0x1ac42d242818502 0x15a64ad85a4859b 0x21322eec28307f9) (w 0xa84185467d8ac6 0xb6615082d88d03 0x1a0e0e7856309c9 0x11ea342c00310c1))) (q (q (w 0x12ec05646878e3e 0x23642bd40ad8452 0x12ee19183588453 0x1f4a346c17d13ed) (w 0x1a3e1ea847f0ac6 0x229a007c00f01bd 0x25442f46918646 0x256230895706f6)) (q (w 0x15f234ac1eb0ba9 0x22f44de46978a0e 0x11ca34ec42d0d33 0x90c12f445188a2) (w 0x36c3ec85208d3f 0x1a5c29340db81b2 0x120419884a08a4f 0x66433b861c8663)))))))))) (q (q (q (q (q (q (w 0x15e2350c1c500b2 0x19e42be45798846 0x3d41c6467983de 0x11460cd84508d47) (w 0x13b2356c4230bbd 0x7440e780ed01e2 0x25622e809481e3 0x73e3f082f90461)) (q (w 0xc2a0e8c2ff06d1 0xcac2e744ed906e 0x8fe11f83e08d5f 0x1692358c0cf0f69) (w 0x47c2bf46b3801e 0x1afe07480d48aff 0x10c2066c3e30199 0x66c228846f057a))) (q (q (w 0xa42218c5630ada 0x19a44e542918e12 0x1b2638b864a8d87 0xfda16cc1ef05b1) (w 0x23d432146878d0e 0x24cc2be46478c8e 0xa8432346cd8cee 0xc9425044118822)) (q (w 0x244c0df864e8c8f 0x18941a085ca837f 0x1c84301863f0c9a 0x1b3e24085b28683) (w 0x1b4619d8959138d 0xd941b382fd0f35 0x32a368c8070da2 0x9a412a46d7902e)))) (q (q (q (w 0x4960ba812484ab 0x106236cc14911f9 0x11dc006817982f2 0x1b642d285a71266) (w 0x169220cc5ad0052 0x11f431746dd8102 0x3629b800c8dcb 0x100a373c2eb06b1)) (q (w 0x79c43644038766 0x74613c81d08ddb 0x109a156c0030559 0x153433b44278906) (w 0x1a6e0e1869a8ddf 0x3fa25dc4810975 0xcac21940ff890e 0x121e091855a8867))) (q (q (w 0x6da2adc1bd0d7d 0x11f42bc41b78912 0x123e091848e8913 0xa12032c00300c9) (w 0x78c222428584fa 0x4fe091813e83c7 0x1142222c1230d41 0x120433944518246)) (q (w 0xa2624682888af3 0xfd2148c1e50521 0x121423443f588fe 0x5ce091817288d3) (w 0xeaa0dec1bd03a5 0x10ec07f41d38dde 0x11fe45e867681ff 0x10da246c4850cb1))))) (q (q (q (q (w 0x122c16e41c38386 0x10de23e86ac85bb 0x19d2228c48308a1 0x79c14844838916) (w 0x122e38085a48523 0x192232cc19f1195 0x11f4306467388fa 0x199e33380d88ceb)) (q (w 0x75a198c3310b45 0xd442d746a18d2e 0x360bc800c8d5b 0x165a0bcc0e70b09) (w 0x117c12046bf81ce 0x1044386424192ba 0x16aa208c2290e82 0x23fc1ad46ef801a))) (q (q (w 0x1be6057800e8deb 0x17d430d81690cc5 0x1c060b484268dfb 0x1872384c0a70df5) (w 0xbdc1b1470d81ea 0x22c41b1470f8ede 0x1bb4063883f03a2 0x49a063c3a904fa)) (q (w 0x19a445b4127873a 0x1ddc22b4669858a 0x1c5e13286088e27 0x159a07ec0fd0805) (w 0x82c029440387c6 0x2564147829080a7 0x201c4c6877104fe 0xa4611582be84ff)))) (q (q (q (w 0x4ac407844d083d 0x146c1bb80bd1116 0x2f6445812b055e 0xabe1d4866910d1) (w 0xafe18586c50a95 0xdde17c86b50461 0xd3a20fc00d0b4d 0x884129431b8636)) (q (w 0x7bc1b687e4889b 0x17140cc860e8acf 0x1c6e053863a8d8b 0xf02392c1d70b71) (w 0x6cc32b47398a76 0x18e433086450cba 0x19860cc863a8c73 0x21aa39dc0031259))) (q (q (w 0x5f44a6473d880e 0x70e05281c28e8b 0xf0208ec03f0239 0xe1211ac2350476) (w 0x1eea046c091011a 0x33211dc9650492 0x53427140cd83ce 0x158c2ff863309ca)) (q (w 0x16aa0a6c19b014e 0x79e2d185b300ba 0x1a6a124c9390be5 0xaec1b34385814e) (w 0x178c4dd863a8783 0x1a2e34584a08c67 0x11220acc42302b1 0x86435a47478646)))))) (q (q (q (w 0xd921dac3b50772 0xee64e389c51172 0x2642208c4110af5 0x106425747498006) (w 0x1d360068677049e 0x12098c1310849 0x1862212c0270a36 0x234a28dc59b01ea)) (q (w 0x8444434085810a 0x7ec12f889d0552 0x224c22b421181a6 0xc8c19f43b38766) (w 0x6ee0dd85aa88af 0x20412c80110d11 0x64449886f08023 0x64649a882d0376))) (q (q (w 0x6460c8800d11f9 0x6ee326831b0c49 0x96624083230941 0x102418dc5590861) (w 0x23b41e1859f1106 0x128c2fb853b07aa 0x48c0cd868f095e 0x48c441831a8863)) (q (w 0x10242ab83f28637 0x23b41e1859f0862 0x128c2fb853b0e3e 0x66c34782bd095e) (w 0xf5422882390246 0x813 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(5,846849518089030855946956030024),(6,1581239),(7,8486322025807343861928),(8,8523413693231168676015),(12,9150593984536695742522),(17,74962256289190918019350625),(21,72845455346614715364540572),(23,936852637952909448),(25,990895282651816076),(26,1121528813466951794),(28,116010826260627),(36,8855446057364291846193),(39,12322934004627232448591),(41,5760432135305891039584357900877853),(43,1013422628717961364),(45,85771571437601),(47,123154966519841),(48,222104838832168),(50,126456119541907),(60,1085468127255675049),(61,1040437628540108969),(62,127008761110697),(63,9150620989088540393569),(66,69823804979453883109982376),(68,9187568552323835429075),(69,869293695941566632),(70,1612345298024603689),(74,8560329684531908362414),(75,70730757467960454830981289),(76,1053944579802652841),(80,17833685210873310782750726),(84,264937001981570260300321669126),(85,4237634337858100592877346213997377552313024541),(86,262466865186225998015146319882),(89,72543851184601702682132624),(91,4169446089253156413457),(94,8966171580347039801491),(96,74962034905763282190729423),(99,9187564045425673248975),(100,1080969473349263407),(101,1121528813870252205),(102,9187564045424532250829),(105,1094496220117393614),(109,747788327911460538985312804902),(120,7870367246532081400369504906903569),(125,136902151102633),(126,1121528812326477993),(127,1035928528602734689),(130,4888640139939974774716667598012592),(132,1950117466483327023),(134,1121528812259319953),(137,1085491220087267537),(142,93694961032858202682998803),(144,14020070494802197045277),(145,516155),(146,136905506611381),(147,2332756910606923780718063517777926),(148,869293695404580910),(150,12323397936969086009423),(151,1089987120784138406),(152,67133518578307852735244206269549346856),(153,1824019977129828369),(155,29319808793399880902377504),(157,126034796609696959604080660),(159,32342123342444150420537391),(162,127005874397230),(163,1121523863517593781),(165,4464639049123836264488),(166,316944991221088026903022272559),(169,11437499272096421175334),(170,11437499272096421175318),(172,111830102944383027137437751),(173,69520097640890996618215539),(184,2361439976303886696488),(185,129361814783592789847793696),(187,8043645193034236928064),(188,79169199677487),(194,14430126169),(195,1414163272303001642),(196,172627352576050),(197,172627352576042),(198,172627285393450),(199,73148498570861901555843206),(200,63),(209,224854490456104),(210,1657386792259428429),(212,14020102016151365050397),(213,4464621032526035189812),(216,8855473062466562695215),(217,111829881547431942942285874),(219,96718529974004235079254033),(220,1097747),(221,579423645832091459789945266238),(222,130872972058111075510771744),(223,1080987069696835665),(224,10469744731),(225,4722830386070548766731),(227,614091105900292572028834799814),(228,36574286196933771651457086),(231,75264118786712700137881800),(232,136904298848457),(233,131953811882113),(234,9150670557278186627245),(235,12322934004626561294353),(236,12482781245),(240,216059672625224),(241,1117025214175879373),(243,123158188490785),(246,1845914700889494800026899499376646),(248,26297235985448724523532298),(250,316947410253454002462005059616),(251,136902151110828),(252,14757935755252007075892),(254,1089990971021189255),(255,133055538454663),(258,4746653366473757432139193024839814),(263,14697832565),(264,8966158072847431033040),(265,1080992019110355112),(266,136905439715529),(267,508965587134169136),(270,27506161805062804009533446),(273,127007620407462),(276,4722888963653842223154),(277,75264524637605818181296335),(280,69521536658088626178605256),(282,1630361895557537869),(283,1630361895557636173),(285,1121528813870227632),(286,15053052128636160344140),(287,33853944816850376856010792),(288,1062978720112451754),(292,8634112154473641828406),(296,1504246261309063238),(297,183623811194954),(298,1504264403250888721),(299,183623744045126),(300,436899197003218976),(301,8670983143871089336523),(309,297140974715081595626671513649),(310,8486466157489234174016),(317,96768433111086),(319,123709487816849),(320,136352328237113),(321,132506252378321),(322,74962293205220159091564751),(323,864776896872423488),(324,792351447360743394244156686368),(325,123709555286161),(326,136902151151773),(328,616566985831266862540575596744),(329,1008923428546789520),(330,75264561576121164908560528),(335,11806461178467313950752),(340,70730683838633239379574991),(341,85771571175457),(342,1035948325248549011),(343,9187568552323835470024),(344,9187564043223428407462),(345,1360182749138649126),(349,123709890822301),(351,34760011924702801424769079),(353,134706416476340),(355,172627285393437),(356,8486430115490425069607),(357,828762948294213779),(358,1044962122311065646),(359,11142315339769518088230),(360,75264524642109965081100456),(361,128646820257835),(362,1540279456911474710),(363,1540279456911376406),(364,103367400792108542871592982),(366,4169401058206027399200),(378,136903762043084),(384,1360145915297792047),(386,1932103070188789839),(388,3948017612972844777551),(389,190221686366290),(390,190221686366282),(391,1558308699096408138),(392,132503030833198),(393,827018908129880225243970019415),(394,16242155731),(395,96768767647783),(396,136904298914000),(397,2596445569335397615133311635980337),(406,911194596387658596399815712833),(407,1842038771873669164),(408,702614873552961568),(411,75264524642109967430238414),(415,114861530536284879497953360),(416,579423646275164647812227661871),(417,614091407762758516924031156284),(419,12987016787981838319633),(420,827000166606372321211361910842),(421,12987052816778052313120),(422,12618090910408166268998),(423,1558304301117038671),(424,1504258906229702735),(427,12987084341976316444752),(428,12987084341976316444704),(429,12987084341976316379168),(430,9187564043226247192749),(431,7464540824947335925644485429248047),(440,4206317070397085155368),(443,75264524637605818315497672),(450,91277847448039477437923375),(453,75264524655623515695136942),(454,35738087718944),(457,11806208975238779568160),(463,1085491219953017041),(465,36573880323514957748928556),(467,594281949061138250982488539195),(469,16644964481),(471,1121529363625943209),(473,1121528812863619241),(474,9150634525732053311656),(475,8486470661088258408595),(476,136904298848413),(477,74962256266689967145156752),(479,940939006663134092960362627115),(480,123709018407069),(487,9150454357554816745628),(492,1711499806977523772),(496,33853944816841031007174696),(498,75264598474125007253766312),(499,9187564032779745624237),(500,599232499111769452597506064552),(504,1657386792527921232),(506,15200986373594341408848),(511,12322906976431257542726),(513,9187564045424129581225),(516,2596445569032944677703579888705578),(517,940939013525417476616874319901),(520,40213893525859268897552254628077748274),(523,14497276050),(524,639039),(525,12349530246),(526,132506721984685),(527,1581110),(530,133606166683855),(531,1441187618846343200),(534,136905372475561),(537,3948013102774603825181),(538,1121528811319885996),(539,544998784078938174),(540,114857140314786373384503353),(542,7708226811946639649682388093968432),(546,292766414593564689),(547,106114617548957),(548,4464548965584940433470),(549,869293695874433181),(550,1504261105521393743),(552,59379802447931),(555,940945658153245732847569559632),(564,931042135182631542382517485616),(570,1121528812863414441),(572,27717009467),(573,28455206974),(575,103916399558785),(577,4169401058206027333664),(579,96718788228419618752167965),(580,4464630029828141572125),(581,1085494517078237230),(582,4464621029226359275576),(583,436884901942657053),(584,1080992568462647392),(585,213308745809960),(586,222652312666118),(587,224851335921670),(588,109411956121219791879364655),(589,1666398390298755122),(590,3449143),(591,1925234),(592,4722803382616404246560),(593,3547451),(594,2580783),(595,3416349),(596,3514653),(597,1121502422168215697),(598,216057524879400),(599,28992077886),(600,3187043),(601,136902150955153),(602,3186983),(604,4722888963654916128830),(605,1585320401255989280),(606,316944991221079019703834640431),(609,9187514482735060926480),(611,3547439),(612,1819489987075645487),(613,3187015),(614,136343804387383),(615,13355951674954057736271),(616,616566985867583820107105132576),(617,3547447),(618,111225640025575109828288529),(619,3383611),(620,8892199940523017183388),(623,106394327491054646451732512),(624,1711434386572542012),(625,1441187618846343216),(628,3088705),(629,1035925232752582790),(630,1558364232755150939),(631,3547457),(632,4722645736836559159318),(633,8043428983966091452445),(634,3285347),(635,222656742391880),(636,224306009833544),(637,1414189110826229789),(638,1013430877001801935),(639,101167352111250),(640,576519580135342127),(641,133602945056915),(642,3481935),(643,3514703),(644,3449175),(645,9150666051479267508390),(646,3514711),(647,3383643),(648,3416411),(649,123158188392481),(650,3514715),(651,436899197540089888),(653,8633940996796946661425),(654,792320314938127972792055300143),(655,1085497259615461425),(656,8855274904080005603375),(657,1824024375511933004),(659,316944992623171196288982704190),(660,74962293200719307437867208),(663,13356465088610716835919),(664,4722884447410435317822),(665,3449191),(666,3481959),(667,2031745),(668,3416427),(669,3481963),(670,132504104698001),(671,7707632597100673135379230344486984),(672,136904768413877),(674,8486322008206566809616),(675,109416642166234889975349290),(676,74962256122560483807314064),(677,1414193508939948087),(678,136902151184556),(679,1117025762320228430),(680,102261762416683),(681,3449203),(682,8855473083357954695207),(685,11142342363015744405542),(687,16107962497),(688,28186771518),(689,27717009470),(690,8855274888140710928435),(691,886401642377635721902182555727),(692,132503232192558),(693,292768063861030941),(695,544998782736515128),(696,31133049948876931300982831),(699,4169401060405654708286),(700,436897546527571997),(701,27918336062),(702,28723642430),(703,576523978181894186),(704,316947410474810426097557692478),(705,8634058125577939419334),(708,864786795631353905),(709,4722852921662146830365),(713,1414189110893436975),(718,4722803380417380991008),(736,4722780864068108902447),(739,508965588744929342),(746,38689869460746876463071270),(747,4464634545523806371902),(748,119852807864366),(749,123151745400878),(750,1085497268139466964),(751,576524531226345534),(752,544998783004950588),(753,70372771192882),(754,4169446089253357748241),(763,28455084091),(767,4722848401019082522671),(773,508942495980576800),(776,1117016417009008840),(782,4722659250934311682080),(784,436899747295903776),(790,9150666051479267893455),(792,1925183),(793,4722636731286571835431),(794,576517380843634735),(795,4722803382066447106080),(796,7505090788874315469965556129333298),(797,70372771192874),(798,106393072833234457305251872),(803,38689205305889983960449053),(808,576523978249035831),(812,14020102020550418194477),(816,576496490391093277),(818,38689795660246588066226193),(819,6125842350033990642884360758747174),(820,1085495068377948360),(821,2941231),(822,106393515834324201404899360),(823,4722911475605067776056),(824,3449209),(825,136354072633434),(826,136351925149754),(827,1572993),(828,38689426653311919024750614),(829,132504104607790),(830,4722659250934043246624),(831,12281389107),(832,1558308699163549783),(833,4722659250934311747616),(834,1089973376687325319),(835,4722875446807511941168),(836,8523413693231168536710),(837,4868347800820524508703808320684064),(838,1121529913448865973),(839,522479686363103292),(840,12987016787981838704672),(841,9150666051479267770566),(842,60148782410283459019259942),(843,22482518078),(844,1121502422638100648),(845,11142297321521979711530),(846,1121528811319943340),(847,995409880751382726),(848,38689795655747387626340369),(849,508942495980453905),(850,13577312602188029632529),(851,136355079839911),(852,133606837706953),(853,132506722082992),(854,1504319930198786127),(855,1053928081825964123),(856,130307833176253),(857,8486322025807008301102),(858,132506252411087),(859,127005942538286),(860,1441187618846277664),(861,3514721),(862,106115557032093),(863,8264789916149141086255),(864,132506252411081),(865,132505983983792),(866,7600923335263932358715),(867,3416379),(868,8634112177563386011744),(869,1286278),(870,28724166703),(871,1835137),(872,136904298438801),(873,1040449725382910154),(874,131957301846209),(875,9187573055923462873261),(876,516151),(877,3481903),(878,127005875298350),(879,933994),(880,123709286916303),(881,1794182),(882,136353267327054),(883,106390195037559124419862560),(884,127005875388591),(885,3416445),(886,1085496718383653069),(887,1499200),(888,1532038),(889,213310893555784),(890,12987489682985545498656),(891,1794162),(892,71032878224385271357874344),(893,13355924648408021327914),(894,9150666030035837517881),(895,16644833409),(896,11806461178467112640544),(897,132504104575133),(898,1966209),(899,8301989710653403234502),(900,109411734719758510718410799),(901,8486484121853924925523),(902,38689795484596856615600145),(903,614091105974079552172769075408),(904,8486340029205837258813),(905,1121523865665241272),(906,13208413754460270542886),(907,8855274878243026100282),(908,118761685950611),(909,576519580202524719),(910,132505715417264),(911,3481969),(912,123159933321309),(913,1085491219147604166),(914,12323505961779237347345),(915,136351858475181),(916,1085496168627437740),(917,8892384587557446713513),(918,9187573055923462799573),(919,74962293200719305290121384),(920,7084382987553988771984),(921,1695890),(922,8486484158686758821927),(923,851282596570955932),(924,1914089222441812042),(925,1094501167718318227),(926,1121528812863561843),(927,17833574512392270791196678),(928,3416435),(929,1695790),(930,136902151200949),(931,4464548965035184619582),(932,1089973376687399047),(933,108202661326189092844003375),(934,28992725175),(935,1433746),(936,109411771653779054783848495),(938,1558298803491717149),(939,123709756735695),(940,1085491220020134095),(941,13577348635934797389872),(945,1035946125889749126),(949,864776894657568827),(951,9150670557827942711496),(952,123709622509772),(954,1085497267669557424),(955,136904298930380),(956,7084387452663326171179),(958,1121529363693240532),(959,123709890977992),(960,8634112159971199967296),(961,136903694032953),(962,9187577558973267247304),(964,1035928531555958918),(966,12953493680),(968,14497276038),(970,1085496168627806416),(971,15101264077),(972,136354543091917),(975,123709689503900),(978,101167352160403),(979,123709823754385),(983,436899197137535038),(984,136904298914002),(985,1058442681200779430),(987,1085497268139204777),(988,1630365194696540234),(989,1121528813870252208),(990,481918149437292591),(991,132505110650929),(993,127008023134415),(994,1085494518957400233),(1005,12952477745),(1006,8486466158589753508040),(1007,9150620988537844391975),(1009,130307229155533),(1010,13208413754460270772294),(1012,1121523315976364201),(1014,1121530463808970968),(1015,8671005660219488985293),(1017,1121528814004240556),(1019,15101239504),(1022,1121528814205984976),(1024,106114483200145),(1026,4206335084793312657414),(1029,4888645085047202400040100240490528),(1030,264944558653512676857186967592),(1031,133603012305043),(1032,9187564044875917402320),(1035,9187573055923462873297),(1037,12953550905),(1039,1085496714625130601),(1041,1196177),(1042,1666466560019808338),(1043,3911169165215450349574),(1047,8855306451275415355536),(1048,132504104689837),(1050,75264524642109967228846280),(1054,14430126215),(1056,132506990485703),(1057,16644530293),(1059,1117015867320336594),(1060,1117012564825276509),(1064,132506252443860),(1065,1085495067505197165),(1066,1044962122311327951),(1067,1914089222441812010),(1068,132506252443863),(1069,1085496168560730313),(1070,111838699131638170830815314),(1071,8560329705972183711912),(1072,1089973376687325330),(1073,1089998115900416135),(1075,1121529363693281496),(1076,9187568552323835470040),(1077,1121529364297220297),(1081,7084346957107501006992),(1084,8486479672687237652682),(1085,118761685901447),(1086,9187564044322335940742),(1091,121510599155912),(1094,1085496168627699915),(1095,9187564043225576104141),(1096,1058460275534569670),(1100,13355924648406880313355),(1101,1089990971155439762),(1102,127008090284239),(1103,4722776353871411855422),(1104,9150666051479267909830),(1106,12618090910408166268950),(1107,12987016787981905813536),(1108,8966090515553747280019),(1113,132504104632497),(1114,15503655095),(1119,1121529363692978356),(1122,14497276039),(1126,127005942538415),(1128,1630427866859126826),(1130,1794255),(1131,8634112112688173015079),(1134,8929260061856581927058),(1135,916150591401302634678472015922),(1137,11806208973588639514641),(1138,1072111691360620170398830813226),(1140,8486511180284925698087),(1141,1121528813870399654),(1142,1414162722278776874),(1143,1121520017039106255),(1149,111225898279992691517685777),(1150,1491007),(1151,14630527069),(1152,79172421296209),(1156,12349530258),(1162,123154295685178),(1167,7933045820878834950288),(1170,1117015867454546120),(1172,8486335539904828006570),(1175,1532079),(1182,119857237205085),(1183,9150512881256066981969),(1189,1532018),(1190,106115422945461),(1191,851283146326794409),(1192,121510666248348),(1198,1062978720112394410),(1200,1085496168627544240),(1202,1121528814205984944),(1203,1085491220020134100),(1207,131957033476281),(1208,13355929156955920621615),(1214,136354475982937),(1221,102816686727315),(1222,123709488234700),(1223,1711429987989159996),(1225,13208386729564038815782),(1226,9150454358654328373421),(1227,130307832889515),(1230,136904298856652),(1232,13208337187767973437478),(1233,1040455773099507878),(1235,1121530463808970936),(1238,1121529912375124149),(1241,136905372737756),(1242,132506252345520),(1243,132506252337328),(1244,1121520017106231513),(1245,2176963526717933445159),(1249,1121528813467566281),(1251,136904298856605),(1252,132506252443793),(1254,29319882544347378251866159),(1256,101167352111273),(1258,1117012562409168989),(1259,127558852329543),(1261,1121528813870096557),(1265,12282282041),(1270,108202698242195238399959087),(1271,13208332681419566997542),(1272,1080992567254687822),(1273,111829881506892948957519927),(1277,1085495066498597032),(1278,108203104088588605979025455),(1281,9150639005135377129515),(1282,94909827478753528008081455),(1283,8855491099955487432747),(1284,106115422855313),(1285,79171347423311),(1287,1286289),(1291,136902151053457),(1294,1085473625149341853),(1295,1085473625619202216),(1296,8855364950236311781438),(1300,1794193),(1301,1085496168560468137),(1303,1925210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e4204820d1019 0x138c10b83f302ce 0x12bc27785f70e3e 0x48c0cd868f057a) (w 0xc6a0b3c3d508a2 0x12bc25181670a96 0x48c0cd83ed0756 0x59e306865f07aa)) (q (w 0xeac0b381170bc5 0x59e306819b07da 0x8361b287a70eed 0x18cc27881951035) (w 0x131c06b80d91376 0x18cc0ab4217895e 0x7740ef819502c6 0x12bc269821701c2))) (q (q (w 0xce44e1877e842f 0x6c05642399366 0x62c18680b9002e 0x129c363851100aa) (w 0x6e0318096802f 0x191a02ac13d0dd1 0x9d4448405d80ba 0x253c0c040978ee2)) (q (w 0x7743c681df079e 0x1b0415d40ad801a 0x4f606483008173 0x16f413ac4230bad) (w 0x8b436985b5093e 0x106417c877105ca 0x1e9c2c2430d8b5a 0x23c05a80610266)))) (q (q (q (w 0xfcc1e281390856 0xf542eb848d0b8e 0x158c2a182e50736 0x16dc23e847b0a76) (w 0x86c17c85bd0832 0x16e2047c7710486 0xbe4122808f0ede 0x16b4370877105ee)) (q (w 0x2162047c5b505e6 0x1dc417b876f049a 0xbe417985ad0dc2 0x57c0ef8280816b) (w 0x16f40f5871500d6 0x97c0b185b505f2 0xf5424683f301c2 0x23c05a85b90736))) (q (q (w 0x158c23d85430a6a 0x1b8420c82e508fa 0x16d42db82f30b5a 0x2162047c2f90b7a) (w 0x1b8404786d30486 0x2d63b885ad05e6 0x16e4450836b0f71 0xbe423d853b016a)) (q (w 0x86c0fd85b70832 0xbcc370808f0da6 0x23e17c85370b5a 0x16e205ac1e30509) (w 0x8b436980b5061a 0xbe42d686e1011e 0x175a047c2f30ee2 0x16f42dd84230c62))))) (q (q (q (q (w 0xbe42da82e508b2 0x78c1f1870e816b 0xbe405a85b90506 0x16a205ac2f30ee2) (w 0x11042ae846108f2 0x11642dd842308fa 0xe6417c85bd05ca 0x2172099c7710dda)) (q (w 0x6ac249829d0962 0x16aa09cc423017e 0xc9c27c81a303b6 0x65409a8139086e) (w 0x12142b0855302c6 0x4c209ac3a50122 0xc9c1ef81ab09ee 0x108c09a847108de))) (q (q (w 0x15842a985630ada 0x28bc1d28091090a 0x15bc2b1855d0882 0x8cc17285bb0846) (w 0x2d41be83bd0ee2 0x16e417c85bd090a 0x16a2048c4590266 0x18c404840b588c2)) (q (w 0xe3c0f5889e8123 0x158c2ae84410732 0x16c4211847d0442 0x117423185bb06f6) (w 0x16dc17c85bd05ca 0x4c60c8808f0122 0xe642dc83d30bb9 0x83c220868f08de)))) (q (q (q (w 0xbe42de82f305ca 0x6442b1856d0aba 0xf2099c0910b6e 0x179401980e10f1a) (w 0x21441b385b90496 0x16ac13f80570b0a 0x6540d0819b0b46 0x23c17987710266)) (q (w 0x16a40c880910b6e 0x11f417b877f0262 0xffa019c2f90b7a 0x1a4c23d81eb0a0a) (w 0xf61f6848504d2 0x16ec02bc1a10bc1 0xc7415d82110b46 0xbcc17b828310b2))) (q (q (w 0x16a40c882f90b7a 0x14ba099c0330262 0x11f423d803d0a76 0x162c2d1827f0b0a) (w 0x11f409985b907aa 0x16a401985b10442 0xbe42de82f70262 0x64404780910b6e)) (q (w 0x116c06987a68067 0x1dc42e382690b0a 0x24404785b7049e 0x16d417c85bd0736) (w 0xf60c885b90066 0x16e4172819104e9 0xf42dd82f90b7a 0x11c201ec0330b6a)))))) (q (q (q (q (q (w 0x5c41d1819b056e 0x234207811f0236 0x14cc2a984410cb2 0x158425c855d0ada) (w 0x11f42b784230ac6 0x16d411985bb06da 0x2162046c1230b7a 0x93c22d813181a6)) (q (w 0xcc01e85a9011a 0x1dc404885b7011e 0x1ce2046c2e505f2 0x11ec1e9836d0442) (w 0x6443b785bb0b62 0x16dc2da845d08c6 0x1692099c5bd08fa 0x169c07081010c6a))) (q (q (w 0xbdc0994135801a 0xf41418033011e 0xbe4048808d05e6 0x11f409a81de8067) (w 0xf60b185bd0b6a 0x4044b089950e51 0x1a542dd408d801a 0x1694039845d05c2)) (q (w 0xf42218399011a 0x169c36c85630aba 0x16f423e8033001a 0xf642185b50b6e) (w 0x168c15d884105c1 0x11b423883d3034e 0xd9423e8033063a 0x16ac01985630ada)))) (q (q (q (w 0x16f423e8843007a 0x168a01ec4610322 0xc7423881a10172 0x158c2b683650066) (w 0x48c2de847d0066 0xb7a01ec03d0b52 0x14a2047c967054e 0x9f43b787e308b2)) (q (w 0x16ec047845b01a6 0xcc2de803d0846 0x24445480048123 0x23c22d80d310f6) (w 0xcc01e84230b76 0xcc1b2403d8b7a 0x21ac22d80d2811f 0xf4019808f0462))) (q (q (w 0xda201ec0330d6a 0x1a5c1ff408f8066 0x17840d080b48123 0xb6c0f580910b6e) (w 0xc7419d82c10b46 0x16b42de847d10b2 0x984019803d113a 0x6442dd808f0506)) (q (w 0x2d44348364816b 0x16c205ac033007a 0x2d604780b5073e 0x16dc22d80910b61) (w 0x64422c847d0b5a 0xa9c2de82db03d6 0x98414180b50e5a 0xf601e889d011e))))) (q (q (q (q (w 0x23e01988c50f21 0x2460cd8439084d 0x61a05ac2470529 0x128c05cc153062e) (w 0x1bca099c11f09a6 0x79a09ac31f0642 0x4e602f81c5141e 0x1a20b8c01f0b49)) (q (w 0x2660ef878d0132 0x16cc0238a2900b5 0x88432886de8347 0x169c29e85c1032a) (w 0xb9409641a7801a 0x9942be8a210a0e 0x16942d681a70b72 0x16a400f8021006e))) (q (q (w 0x168c19288230096 0x16ac240800d11fa 0x68c2d885b30272 0x69e0068548825b) (w 0x6ae19d8283138d 0x16dc05384810c05 0x78e1508308838b 0xc0c0f3c2190f29)) (q (w 0x83e1d58361058a 0x84638288b30ced 0x74a10cc67703be 0x7740d786b1080a) (w 0x19dc10c844f0422 0x1d14019820f06c2 0x83e0198677041e 0x17e431785710cb5)))) (q (q (q (w 0x9f41fd809508fa 0xd9c0be81d304c2 0x6b43c681db01c2 0x34433b800d00ce) (w 0x1a4085872a80cf 0x74e33b83ab1062 0x5fc3828a1f0ced 0x16bc107806703a6)) (q (w 0x1c120e9c6770066 0x16bc10780671166 0x19dc0e981df0066 0x42c39581de8067) (w 0x78c2dd41d38cee 0x984089845d0ce6 0x1b940338369063a 0x1ad433b883100d2))) (q (q (w 0x20c42db81d30d32 0x16ba033c0330cee 0x1c140198067007a 0x1a72019c5b70aa2) (w 0x157c37f86771062 0x27f2019c033038a 0x17e201ec69b0cd6 0x3ac2dc406788fa)) (q (w 0x74e0ee8676838b 0x19e33b800d00cd 0x127434d87db02a5 0x61c26e84db0db6) (w 0x78e0398677023e 0xea41c5868d06f5 0x1c9c395420f801a 0x84633b800d0302))))))) (q (q (q (q (q (q (w 0x17b421987750bd5 0x1af411c80cf0b7e 0x5fc2db81e300d2 0xcc0068211006a) (w 0x50c33b81950d9e 0x33e33b81df0b52 0x11fa0a1c6c31365 0x33c0d781df0e56)) (q (w 0x11f432d40cf8cee 0x19dc23f8a2b02ff 0x19dc0d781ad086a 0x78e3c68676835f) (w 0x10120a1c1430d69 0xf4c13081b50fe6 0x10cc3a8844d0b9a 0x14ec0f181430c4e))) (q (q (w 0x19040c384dd0a0a 0x17c432a8239023e 0x101c1bd838b0c0a 0xcc33b800d006a) (w 0x1b3c06781af032a 0x33e0e9853701a2 0x18140ed81950f79 0x42c034817d0caa)) (q (w 0xe2c06780e1020e 0x1b3c01a840706f6 0x25340688677001a 0x42c0a1c06902fa) (w 0x6be33b80cf020e 0x6540d687bd0bcd 0x17cc459817d03b6 0x33c07081af00e6)))) (q (q (q (w 0x17aa0d6c677001a 0x86c11081eb0e46 0x8e41e383890bda 0x342f985f10492) (w 0x51a0d7c0350cee 0x1a433b814782fa 0x50c01a803d0732 0x14e429981af0b6e)) (q (w 0x6b406a84bf0982 0xd4203837b0716 0x42c068800d08ee 0x33c36780e1020e) (w 0x197a01ec0330cee 0x14441a740d588fa 0x21437280d7097e 0xfec1b38611063a))) (q (q (w 0x3423b885b012a 0xcc07081db01aa 0x19cc22e837b0d9e 0x33c085847f08c6) (w 0x21601e80d10cee 0x1b940f5827d038d 0x14e429986fb0712 0x1a6c1b684bf0982)) (q (w 0x19cc042817f00e6 0xcc22e84630b76 0x19c06780e10d9e 0xd9a042c03d01aa) (w 0x41e13e83b50f2a 0x7bc2dd81310b5d 0x88437d825706da 0x9843564131860e))))) (q (q (q (q (w 0xda20a1c36710b2 0x50c089877f03ce 0x41c37281310ce6 0x12fc26285390a0e) (w 0x384085817f0d36 0x33c03380330d9e 0x19e01e80d50cee 0xc743bf834f0ce5)) (q (w 0x4fc1308366820f 0x116c1bd885e8227 0x44c339836707f6 0x35c25f8511020e) (w 0x42c068800d08ee 0x19dc067803301c2 0xf4042867501aa 0xce367806710b6))) (q (q (w 0x7a43bf82a90f31 0x1b9413e87f706ce 0xf4033885b0066 0xafa019c7050d9e) (w 0x6ac2d485a30342 0x169c4d98461063a 0x16bc11c85b10542 0xd433b800d011e)) (q (w 0x1b3c29b87050066 0x15344ed800e8067 0x4040ef81dd085a 0x19dc01985a5001a) (w 0x1532007c7050a6e 0x14dc0ef81dd0186 0x169433b8101001e 0x16ea007c7050066)))) (q (q (q (w 0x32c1f240338e76 0xf607e85a4806b 0x17ea033c1390b55 0x3c28e4085874e) (w 0x356007857c819f 0x12e207ec00f0d0d 0x41e00782a10846 0x3c19483dd0bbd)) (q (w 0x3e607c87b28227 0xdea098c3750b75 0x10542dd4139880e 0x50e00781cc827f) (w 0x11020bec00f06b1 0x3c239417f801e 0x6be00783f2835b 0xd6a0dac00f08dd))) (q (q (w 0x3c1ab41c7801e 0x74e0078470839b 0x16ea0f1c40708c9 0x3c1fb412b8256) (w 0x86620383788423 0x158a118c4070ef9 0x3c2574233801e 0x91e0078560848b)) (q (w 0x11ea125c00f0af5 0x203c2dd4257801e 0x9d6007840a84bf 0x218a13fc40710d1) (w 0x101c10a4281880e 0xa160078580842b 0x16ea14ac00f08f1 0x3c0fa429d8d52)))))) (q (q (q (q (q (w 0xa9e203886083eb 0x2372154c00f0b39 0x101c43342bf880e 0xb1620383148583) (w 0x12e216dc00f0ba9 0x3c47d42f3801e 0xc2600784bc860f 0xeba186c00f0941)) (q (w 0x3c2f14315880e 0xc6e007889e862f 0x17fa18fc00f077d 0x3c30e4321801e) (w 0xca6007853e864f 0x18ea19dc00f0c6d 0x3c31e4357801e 0xd6e00784de86b3))) (q (q (w 0x2aa1b0c00f0ca1 0x101c1f440ab801e 0xde6007866486eb 0x19b21a1c4070685) (w 0x101c46f437b801e 0xe2e007866e8713 0x8a0d4c00f0351 0x3c0b94023801e)) (q (w 0x7fe20381fe82e7 0x7f2097c407025d 0x101c0c741fd880e 0x1fe007807e831f) (w 0x153a069c0d30b75 0x101c044438f880e 0xe7e20386848113 0x19f21d2c00f0a61)))) (q (q (q (w 0x3c0de43a7801e 0xeae4d685ba837b 0x15fa161c4070585 0x3c24343af801e) (w 0x3c600780f0877f 0x16ea1e2c00f0cf1 0x3c29343dd8d1a 0xf9600786e687bf)) (q (w 0x22fa1f4c00f0de9 0x1b5c2dd43f3880e 0xffe203889a87ef 0x1a82114c00f0451) (w 0x4942dd4409801e 0x102e2038638824b 0x1c3220ac00f0cc1 0x3c3414419801e))) (q (q (w 0x10ce00785008863 0x70a05ec0bd0b75 0x101c15741c3801e 0x10d6007871a855f) (w 0x16ea21cc00f0c65 0x3c0dd4425884a 0x1106007868a8377 0x1046203800f0821)) (q (w 0x16ea221c4070e91 0x3c10b4451902e 0x536007814c842f 0x17222cc5030b75) (w 0x3c21e405d801e 0x3e0078090887b 0x16ea048c4070169 0x16241594035806a))))) (q (q (q (q (w 0x190c053855a816b 0x1932159c6010c8a 0x193c16d8387103e 0x95c20481ef0a6a) (w 0xb2c48f81230b5e 0x192c301806b01ba 0x97c0af89d10072 0xa42cb88cd1316)) (q (w 0x9400280d10bb6 0xe001891481bb 0x58c30a819b0861 0x37402f80030246) (w 0xe0068615003e 0x1caa02fc1910685 0x8cc2b640dd80c6 0xcac18280d48247))) (q (q (w 0xc7c0c542cb8322 0x1fb2182c32b0342 0xdb442b431f85ea 0xf340f1434384ae) (w 0x118c05841938326 0x31606283cd0326 0xf34062894b132d 0x173c16d85cc818b)) (q (w 0xe1e1cd89928327 0x20430982b30b49 0x6a159c06b001a 0x27f42f3401b8136) (w 0x10ca04dc6070c0a 0x142412343cd823e 0x13f41b24407914a 0xcf413c898c8867)))) (q (q (q (w 0x139213cc4330576 0xa8411442bb8466 0x10ce0708964867b 0xa6e14d82bd05e5) (w 0x4d426582a10015 0x2e608f80b88017 0xc1a09ac26107d1 0x39c22242f38732)) (q (w 0x116e0b48392888b 0x1cf215dc2bb0285 0x169219bc835066e 0x7643b5445d925e) (w 0xcae195868088cb 0xd841d2846b0451 0x263a114c11f0542 0x65405c41238246))) (q (q (w 0x7642fd40b982c6 0x47c24d41d988ca 0x11ae1bd85b288cb 0x10f2236c7030131) (w 0x77c0ed80e1032a 0x374397446f82c6 0xc9c15e826a88e3 0x48e34781230862)) (q (w 0x9ae44782f51139 0x1b4a15ec2e5001d 0x18c37c425b84b6 0xfa448085b880c7) (w 0x5fa239c2330a32 0x8261d083830412 0xbb4174821d0635 0x282c19842e98322)))))))) (q (q (q (q (q (q (q (w 0x64406a42ed8322 0x9160c8824481ab 0x62a10ec2e70439 0x20422c418b8946) (w 0x2f624f80bc8637 0x35a06cc19101b1 0x6440a140d78322 0x55e0c881568287)) (q (w 0x15aa198c1910725 0x64431043938322 0x11de0c887ae8743 0x145a23cc1910add) (w 0x644119447b8322 0x7260c881c88467 0x91a23ec1910aed 0x64412542478322))) (q (q (w 0x95e0c882568497 0xa1223fc1911015 0x64414f42858322 0xaa60c882a8853f) (w 0xb6a240c1910b8d 0x64418642db8322 0x12160c885e0861b 0xc9a243c1910bc9)) (q (w 0x64419d43278322 0xde60c883788677 0x15e21c5c1910715 0x644241448d8322) (w 0xe960c883a48907 0x1122144c1910511 0x6441d344498322 0x36e0c880da874f)))) (q (q (q (w 0x6da21bc191086d 0x64407841b78322 0xf160c883c481e3 0x199a1efc19107bd) (w 0x64420444938322 0x10660c884188813 0x472218c1910861 0x6440dd411d8322)) (q (w 0x11060c884408377 0x1d1a208c1910821 0x64407e449d8322 0x85e0c8821681fb) (w 0x1720a6c1910299 0x644089405d8322 0x41e0c881068227 0x33a05ac1910169))) (q (q (w 0x6440c940cf8322 0x116e0c8845a8327 0x101a02bc19100ad 0x64412c44078322) (w 0xd0e0c8834284b3 0xaea167c191059d 0x64411442bb8322 0xa6e0c8829a8453)) (q (w 0x11ca091c1910245 0x64419e44738322 0x6ae0d589b28323 0x1f0a19ec00d079d) (w 0xc9a1e7c89d07fe 0x6a430144a181c2 0x13620d4c4910b96 0x39c06b40dd81ba))))) (q (q (q (q (w 0x20604082b0894f 0x110a019c0bd0065 0x2262158c49f08c2 0x46409d44af844a) (w 0x65c0b6842f0076 0x12dc00081e1095a 0x1de430c400180ee 0x6b404e88528077)) (q (w 0x7743c681950302 0x99c2c2810f03be 0x1aec2b681cd04c2 0x11f42dc80d50466) (w 0x16c4191835300ce 0x27e04f83ae8233 0xc7a09dc5650be9 0x15446641818476))) (q (q (w 0x65e191843680ab 0x1a20f0c10f0679 0x4b402d431f851a 0x10c20b412d86a6) (w 0x143c1854417825a 0x16c447f81cd0a32 0xb94002883d052e 0x99c1a981a3082e)) (q (w 0x161402187330b5a 0x16ca096c12d141e 0x10c39941a3811e 0x42c36983b4839b) (w 0xbdc17c8669110e 0x9f435a8859136a 0x62405083568217 0x1212050c2450946)))) (q (q (q (w 0x4b40d141c18382 0x6160c28478825b 0x193430181090489 0x68e47484928213) (w 0xbde17083ff05c5 0xb7a1abc2e51139 0x15c30f42c5858a 0x9121dac5fb0b86)) (q (w 0x66c30a43ff89de 0x65e2118197036a 0x6b2081c1030b49 0x6bc03083550176) (w 0x6940a584f707e2 0x119c1f840618856 0x5fc030826f0892 0x150c2ae816b02ca))) (q (q (w 0x92c119838b0dd6 0x58c218406185d6 0x52e142864a8177 0x2a0b2c19b0511) (w 0xaa4286834d040e 0x18a005c0d50742 0x13da031c00d01ee 0x27cc1b7852b0676)) (q (w 0xd8207bc24b0e82 0x6423d416b832a 0x52c31f41a58c02 0x6b6175847a8297) (w 0x92c3a0813b0815 0x6be15084888277 0x182091c19b0245 0x9941ef40618736)))))) (q (q (q (q (q (w 0x1924331865b0cbe 0x66c21a42078c5e 0x58c0ec843084df 0x227219dc6ef119a) (w 0x16ba12dc27d04b6 0x1a7c2c1435586ae 0xe5c03582ce86af 0x1ae4274817e872f)) (q (w 0x10041fe80e10732 0x1efc0bf43fd8846 0x15cc27786710d72 0xff41e981b50aea) (w 0x620bfc4230336 0x16ba00cc2e5113a 0xbae17282eb113a 0x25e44e81fb012d))) (q (q (w 0x62a00cc01908f5 0x1824503818b8336 0x5a40b343fd848a 0x6ec31f41678dfa) (w 0x102e22185a48377 0xca2011c4430045 0x96423d834b05de 0x18042fe84230646)) (q (w 0x8cc2b685190c1a 0xbbc1788328882f 0x15b4191825908f6 0x6b42d842f18466) (w 0x28c1ed83c2835b 0x10fc00483c48147 0x7bc16d838300ee 0xf5c1f8407786da)))) (q (q (q (w 0x82c1944235846a 0xd20e3c1c702fa 0x96430040358766 0xca638b85fc85b7) (w 0x1e92144c3ff0511 0x314200417582ea 0xf0e19482da8767 0x60417a82c305bd)) (q (w 0xbec39e41818476 0xb0e0bd89d08477 0xb7c3c282971049 0xd94145877e85f7) (w 0x18a418285c48517 0x180c2488970878b 0x103c211864887af 0x1c7449287c287e3))) (q (q (w 0x9f406043ff913a 0x144436383c48183 0x1dfc47743c58dd6 0x26e4106442b8eae) (w 0xe644eb428b8516 0xc1c12a806b085f 0x1842d7443781b2 0x6741904061825a)) (q (w 0xb642fe411b8236 0x18420cec6050c02 0x1d5c11c836703ce 0xcf20f3c27d0216) (w 0xf1431143218202 0x6ac13c80c0867b 0xd5c12e8878878b 0x9f408586b506ce))))) (q (q (q (q (w 0x10441389f284bb 0x110e05283ae887f 0x6630180190c01 0x1aec1d083e506a9) (w 0xf342d4435581aa 0xa42d283e58b6e 0x11f637b845f08cf 0x1e42178c42305e1)) (q (w 0x86c23b4489804e 0x12242d787dd0542 0xb94178860d0e7a 0x98413984bb0c12) (w 0x1aec300858d05b6 0x1552244c3bd01aa 0x76a1a3c545068e 0x54e0a9816302d6))) (q (q (w 0x1f7c1a383ed05e1 0x35435d800d0b62 0x76e12284d302a6 0x10b42e68703063d) (w 0x76c39a834704ea 0x34244815300e6 0x134c06a86bb0a2a 0x8cc2b682450946)) (q (w 0x1ff20edc3bd0b4a 0xc5430482d10792 0xb6c00c826104e6 0x3da00cc00d0b1a) (w 0x82c44e85af05ce 0xc8c1d0830d05ca 0x76c00c837d0b62 0x8423e83bd0052)))) (q (q (q (w 0x9d40e685ca8033 0x145400c86030c7e 0x15b412284a301aa 0x66233847d0466) (w 0xd1c06d40f7893e 0x35435d800d06be 0x8cc2a18245098e 0x1c9c23841db8b4a)) (q (w 0x341c280e103be 0x131c0ed85a90b6a 0xa42d285b7048a 0x10b41d58a1c83b7) (w 0xc1422082e50b9a 0x181432083230976 0x9ce06d85a48417 0x82c03982cf0b51))) (q (q (w 0xa42d285b303b6 0x131c06a86bb0a2a 0x8cc2b682450946 0x73449e41db8b6e) (w 0x12ea168c64906aa 0xb4406a86bb12fa 0x91426382ce85a3 0x76c21282d0859f)) (q (w 0x8423e801901ee 0xea44fd42d18b66 0xa4239820f085a 0x3dc0ed82d10b66) (w 0x107c010847d0032 0x13e02785b48033 0x120a07bc07302a5 0x4040fb41db92fa))))))) (q (q (q (q (q (q (w 0xdc3b141f780c6 0x24f2107c1ff000a 0x1cd40a942d18d96 0x914269800d0c02) (w 0x7c0df83e885cf 0x6422f80d50d76 0xb243488554861b 0x35435d815305ce)) (q (w 0x341e1824509a6 0xd1c18685a4868f 0x1692186c01908be 0x283c021874f0346) (w 0x145400682750b96 0x91425184c701aa 0x193c31f82330ada 0x68e22f830d0c06))) (q (q (w 0x77c0ee80b9082d 0xfb41de810103ee 0x2e612284a309a6 0x10c186c74f0b49) (w 0x54c17887de868f 0x914269800d034a 0xfc10e41a585ce 0x98c23d84770082)) (q (w 0x14342fe82db033a 0x9620cec2a101aa 0xb242e684c304ce 0x6740a9875500e6) (w 0x169417382a1034a 0x91405c851509a6 0xfb41de800d01aa 0x18fa05cc20f0b5e)))) (q (q (q (w 0x16bc05c86030452 0x6422f81a3041e 0x16c4191835a8173 0x6406a86bb033b) (w 0xcbc0c241a388be 0xa5c2d7836f0a5a 0x126c0c8840f033e 0x47c1be842306c2)) (q (w 0x9520c2c2470aa6 0x165c02480fd085e 0x1ac2238801037e 0xc54146815300d2) (w 0xb1c2e581850ca6 0x91428384d30946 0x193c312811f01aa 0x640d186030c7e))) (q (q (w 0x12622f80b9077a 0x192421182ef038d 0xb441d082e509da 0x15b406a86bb0a2a) (w 0xef41f681ff0466 0x47c4f983f081fb 0x6141b589a2830b 0x54c03580fd0b5e)) (q (w 0x91c20b84d30aa6 0x641f683bd048a 0x3f605c804908be 0xea420e814700d1) (w 0x3f42d94147885a 0x12605c8049028e 0x16a43a783cd0b49 0x1aec0ce85b7009a))))) (q (q (q (q (w 0x2e6024801901aa 0x151c05184290151 0x1d420784130546 0x47c0a9836d00de) (w 0x91426985fd0c4e 0x92c29c82470aa6 0x2e42d940a98b5e 0x40449481de8173)) (q (w 0x1e3404540fd801a 0x262045c10101fa 0x30c06f40998202 0x1ac080809903ba) (w 0x16a41e681530b4a 0x1242db824509a6 0x2e624f80498172 0x6fa061c0490ded))) (q (q (w 0x188c19e8259141e 0xdea06fc24b0bfa 0x229c390819d941e 0x37c2dc80d50d76) (w 0x16cc05c80190186 0x67e03982ce81bf 0xcf42fe41a38b4a 0x6740f0837a834b)) (q (w 0x6762d980d50d76 0x82c27d84b30b99 0x128c2b682cf00e6 0x145435d85a50b52) (w 0x35404582450466 0x30c0ce842d028e 0x2e42db80df0b66 0x342d380490032)))) (q (q (q (w 0xb9444e85b48033 0x3ac03980d88093 0x2e62e885870b9a 0x30e2d182750b61) (w 0x37e2c383050b29 0x16a2024c04912f9 0x914269807302a6 0xf3446b815281d7)) (q (w 0x19520cec24509a6 0xe6c04d41c7869e 0x67430486050c1a 0x26e1238533001a) (w 0x78612284c701b5 0xb9a0e3c1c70c81 0xe6c4f641ff874a 0x1824302860d0bfa))) (q (q (w 0xe6c18385848417 0x206c234420f8b72 0x14840e0839b032a 0x1cc0a986090c1a) (w 0x1814090865a8383 0x150c2ae856d0382 0xb9c122823309a6 0xa401085a30b4a)) (q (w 0x56432d412184f2 0x16bc17380eb0c0a 0x91c2a985a50242 0x64075c49f0052) (w 0x9d4324412188be 0x1c2c23241598c1a 0x25720e0c6050cb6 0x1e6404f83eb045e)))))) (q (q (q (q (q (w 0x82a10ec0630b52 0x70410e85a501ee 0x914269808f0b5e 0x127c12385530a66) (w 0x6422f812101ef 0x1cc16785b68243 0x19540d883008417 0x16942d480210416)) (q (w 0x6c612284c70052 0x78210ec2690901 0x26c18641e180e6 0x49a026c6f7009a) (w 0x12bc2098383043e 0xdb41c480750f72 0x914269811f02a6 0x14cc12585390aa6))) (q (q (w 0x26e0f785b7048e 0x83c33184870b41 0x17f410e858c824f 0x2ce3cb80b2841f) (w 0x111c0ef80b11251 0xeec093879f01c2 0x16dc0268543003e 0x23c11981b10b5a)) (q (w 0x16a42db81a3001a 0x64090804d8b6a 0xc6404883648163 0x1b54120409185f2) (w 0x93412183d08243 0x27c090899d06ce 0xd92090c2190b52 0x127a093c2f901a6)))) (q (q (q (w 0xbfc21541218242 0x2a431441a38eae 0xd9c13083508153 0xce410a899c8363) (w 0x16bc05481b10efe 0x68c06a85070122 0x1bdc2da81210516 0x91426382728363)) (q (w 0xc142e642198052 0x1cc39a86050caa 0xa401085a50432 0x35428a800d0772) (w 0x8cc2b682450946 0x169210cc1b10242 0x4842d4801f0416 0xdfc1348250803f))) (q (q (w 0x83c2c68221099e 0x182430085fd0c0e 0x3ec146844a841f 0x88616385ce843b) (w 0x17241ea839d0155 0xdb40d980a30706 0x1bc0f7821d0442 0x16bc09d80a90b4a)) (q (w 0x2440ce811f02a6 0x91425184d3001a 0x154c29982330ada 0x86400f820f048e) (w 0x141c12585390362 0x37a037c12101aa 0x8740d285b70e4a 0x49c2d781e10b4a))))) (q (q (q (q (w 0x141c00f820f00de 0x91425180d50a2a 0x92c29c82330ada 0x7e10c81b10242) (w 0x1734037c21d0b49 0x189c32a83050932 0x7c30286570c82 0x35428a81b10432)) (q (w 0x8cc2b682450946 0x7e090824b0a72 0x16a2058c0190162 0x7341a2413b8416) (w 0x42c3fb83670fde 0x1eda085c45f04fa 0x22c0ef809d018a 0x127a04ec10101fa))) (q (q (w 0x31603985a902a6 0x27412284d30b4a 0x40605880fd8b6a 0xe2a0d8c1e704b9) (w 0xd3c30341b38732 0x6c04641e18c02 0x16d409d85a50116 0x23605881010037)) (q (w 0x25441bb81ff0b5d 0x8e424f85a5063a 0x27604e81ab1366 0x13d40e9829903f1) (w 0xdcc0d0830b022e 0x1d2c2e786430442 0x7840e3819f033a 0x128c2b68533034a)))) (q (q (q (w 0x92c28a85a50b5e 0xddc1228233048e 0xc744a880d50116 0x26cc0d88239085a) (w 0x27621d809d0356 0x23600c80b1011a 0xa42d4816b034d 0x2292014c49f0042)) (q (w 0x14ac2918479029e 0x41c089819106de 0x182430686010846 0x268a058c0d50a1a) (w 0x6140a9836b00d6 0x154c04785af0162 0xdf4122824709a6 0x127c22f8029077a))) (q (q (w 0x2be05785a48163 0x442012c0250b49 0x344043410181a2 0x41e0688730810f) (w 0x56a088c0d1105d 0x3443c4411381a2 0x4ee06882be822f 0x21f20a7c4ff0b49)) (q (w 0x3441ba415b81a2 0x196068806482d7 0x169203cc0790b49 0x344275419183aa) (w 0x71e0688872833b 0x2520eac0d1076d 0x442d2409581a2 0x69e06881a68023))))))))) (q (q (q (q (q (q (q (q (w 0x1692056c0ad0b49 0x3e42d241338266 0x2d606880b481f3 0x1692001c0030b49) (w 0xc6c2d240d188da 0x20604085a483c3 0x169203dc07b0b49 0xac42d2405580aa)) (q (w 0x18e03185a483f3 0x16920ffc3210b49 0x2642d240238046 0x82e19d85a48133) (w 0x1692107c2c30b49 0x22c2d241f783ee 0x3ee07d85a48117 0x36210cc12d0b5d))) (q (q (w 0x1cc0e0421d805a 0x154c24f81c182a6 0x864122824709a6 0x16a400c845f0e86) (w 0x183403086088443 0xd4410c422f8c06 0x18ac030862e8483 0x201402082168487)) (q (w 0x91c29981c30e96 0x9142698073023a 0x70e1218624823b 0x91426981c10239) (w 0x90208ec2470aa6 0x70c08e8171037e 0x35428383bd045e 0x88400c821908be)))) (q (q (q (w 0x189c132849c8383 0x192c32d86570c82 0x6410c845f0382 0x134c06241c18442) (w 0x1cda062c171048a 0x6440ef81dd068e 0x87424e41918cf6 0x86431785910c46)) (q (w 0x70c08e83488387 0x141c12284c700e6 0x18920e1c21901aa 0x6440e18603023a) (w 0x6410c845f018a 0x16d411081c1077a 0x47618f805a818b 0x189432581d70431))) (q (q (w 0x141c08e864f0b2e 0x3ec0b8874301aa 0x31400c806303ee 0xb9c11485a880c7) (w 0x18c22f80190432 0x26c2da4063893e 0x1d0c09685a90152 0x26e00c821900c6)) (q (w 0x19ec04580d101b9 0x31404d86f6818b 0x125c11e409b80c6 0xae415185b9043e) (w 0x103c209838304a2 0xdb40f78075095e 0x14e412385530a66 0x47c06a85070496))))) (q (q (q (q (w 0x91426980a902a6 0x6fc2da86f70e86 0x3ec04585a902e2 0x16dc10c812d0136) (w 0x1d603180190e86 0x127432080610c89 0x16cc1038171037e 0x31410c874300ea)) (q (w 0x4a2030c01900c6 0x3ec0b8805b051a 0x18600c85b300c2 0x1842db819f0b69) (w 0x16b2030c5a900c6 0x16a031c97d0232 0x642d98171068e 0xb6016830080eb))) (q (q (w 0x22e01f84430929 0x8642d482290b61 0x26e24f845f0032 0x2a637b807507ca) (w 0x4b4006802100c5 0xf62062c0190152 0x15b40d388ff032a 0x1d404d85b70466)) (q (w 0xe42062c0c50152 0x11bc1b5897d0366 0x194c24883d70c9e 0x150c030812d018a) (w 0x92c29c82330ada 0x16dc2d482cf00d6 0x31600c80750136 0x342d981cd00c5)))) (q (q (q (w 0x18e00c80a9025a 0x37c29e810f0055 0x16cc2248261005a 0x18c5028721018a) (w 0x128c28880a90b52 0x914125856d098e 0x26c2db82190466 0x115a015c01900ea)) (q (w 0x180c30086090652 0x161405b85b880c7 0x73403184ab0b5a 0x1840a385b7051a) (w 0xac119856d0a86 0x18e05480750136 0x1c840d4802100b5 0x8cc2b68061028e))) (q (q (w 0x2a400c809b0056 0x99419f401980c6 0x16e40d283410e42 0x15b405480630032) (w 0x51c119824b0a86 0x1d404d85b70056 0x27cc098401980c2 0x614098402b86d6)) (q (w 0x642d3405b86d6 0xee40614019801a 0x1454119856d0162 0x127c12284a301aa) (w 0x16a423e8019011a 0x22940a8847880c3 0x35428686010c1a 0x125415182d480c7)))))) (q (q (q (q (q (w 0x2941b7852b0116 0x35c0388063030a 0x18e17280e101b2 0x1ad44db87430b5e) (w 0x154c030825b028e 0x914123850d098e 0x641de849f01aa 0x18623e808d06fa)) (q (w 0x10e406d407588ce 0x173c35781a1002e 0x190c12284c70496 0x1842db40178b36) (w 0x69c0ca84348137 0x8404d80a98e86 0x54406c409b8b52 0xe640f5838b05ae))) (q (q (w 0xd5c50282e501c2 0x1ad44db83670f2a 0x26c1e2827d0e86 0x128c26380d50a1a) (w 0x1d421285af048a 0x64046806108fa 0x37c0e2830080eb 0xee400b87430137)) (q (w 0x131c2518075028e 0x354122856d0a2a 0x11f412785a90466 0x64046802100c2) (w 0x117c08580ea802f 0x27409040618032 0x18600c806100eb 0x1d0c35a8063136d)))) (q (q (q (w 0x35428683bd0052 0x91c2a98245098e 0xdf400b821908be 0xa600c8061093e) (w 0x1c41b7808b0a55 0x16a40a989f302aa 0x16c43a1811102c6 0x127c01480c7062a)) (q (w 0x841de806106fa 0x91c2a9824509a6 0x5c10c801908be 0x1861e685b68053) (w 0x640d8801f0099 0x16a405485b680c7 0x302045c0290042 0x64096808b03ce))) (q (q (w 0x16da00bc0170052 0x51c3a185a90136 0x8400b83b90346 0x1454119856d00c6) (w 0x91425184c701aa 0x3da00bc0190052 0x3f400c801708be 0x18e04780188053)) (q (w 0x18c2d7805b1345 0x117c2d4815300d6 0x91412384d30aa6 0xa600b8029093e) (w 0xd9202dc0750031 0xe52031c2f9058a 0x8042ca862305e6 0x16e4070879f0056))))) (q (q (q (q (w 0x9413d806f0d12 0x16bc0a3845f02e2 0x68439f818680eb 0x103c2e480310852) (w 0x268c1b5802b000a 0x47c22f86d1003a 0x16bc00c805b093e 0x29421f85b08057)) (q (w 0x58c0aa83af007e 0x1c4036802b0222 0x1ac03185af00ea 0x154c2d4809f02a6) (w 0x91c2a184d30946 0x51c18a8233048a 0x16c1be849f08be 0xef400b80190052))) (q (q (w 0xa400d804c8053 0x1ec285401b8032 0x18401481390036 0x134c0a9809f00d6) (w 0xae2d48029048a 0x1bda01fc0290b6d 0x121c2dc404d8056 0x37c0d280ad01c2)) (q (w 0x5c0b88347007e 0x1454119856d0496 0xa412284a301aa 0xdc202dc04d0b52) (w 0x16c43a886fb07b6 0x91425185ad11da 0x1b4053824b0a72 0x13402d803f059e)))) (q (q (q (w 0xdf400b85a90056 0x1c0c0ff401b8036 0x384180402b8132 0x13621a819503ba) (w 0x6c2d4803f0056 0x6e0148245098e 0xf3403580250d11 0x24412284d302a6)) (q (w 0x6c01480170272 0xfc37b802b8032 0x6400d801f0516 0xcfc2dc405b8b52) (w 0x77c39b802f04c2 0x131c18080e103ba 0x91400a85430ada 0xc744a8801d0466))) (q (q (w 0x8343688171142e 0x16c2d480190036 0xccc0f84015807e 0x87c11283f50062) (w 0x113412985c9000a 0x942dc826904aa 0x16bc03781a501be 0x141c119856d0496)) (q (w 0x91425180d50a2a 0x49c12284c7009a 0x16c01f80150056 0xa400b801f0b52) (w 0x1a200ac01b0032 0x5e1d483f707ba 0x216c00b82af1365 0xa400a809d1456))))))) (q (q (q (q (q (q (w 0x5620f801b0032 0x5403340178b56 0x55c02080a08033 0x39412284d300e6) (w 0x28200dc1690576 0x55c15d804101ca 0x166200fc24509a6 0x38407389b5051e)) (q (w 0xa626684e2804b 0x11ea015c0210555 0x15b42728323057a 0x1454061402f8466) (w 0x91406a856d0946 0x622018c5a90466 0x16a408f80170336 0xaaa01fc2450946))) (q (q (w 0x16ac1a3804182e2 0x13cc2e4404d802a 0x4cc070814280b7 0xb941d0406189de) (w 0x16c419184d080c7 0x1be0b8851280db 0x1662038c03f093d 0x116c2de40758d46)) (q (w 0x197203dc23309ca 0x54037408b8c16 0x16ac0b3842680df 0x16a40a4823309ca) (w 0x16da046c01500e2 0x2662dc843b0246 0x23204dc14d0b6d 0xfc2d480170132)))) (q (q (q (w 0xf7c2c8408d80e2 0xf7c2e640998b32 0x86404c80590b8a 0x2661a382aa80b3) (w 0x26a046c04d0119 0x23403885a901d2 0x1ea046c5b9002e 0x542d485ab0336)) (q (w 0x26e18883e680f7 0xf601e83b30d65 0x1bdc2d9802f0b61 0x16a401f801700f6) (w 0x9f41ef85ac813b 0x16d42db85b104c2 0x23c37b803d0b5e 0x1c041c680e10b7a))) (q (q (w 0x2340a4809d002e 0x1c411984e5007e 0xbc321403d8b52 0x10d42db409f8c9a) (w 0x5c052c19b0143 0xf603885a9007a 0x72c00f40a980de 0x16a413780a8803f)) (q (w 0x2a603885b7002e 0x2b614781031369 0x1bdc1a3805900b5 0x16dc3a189b504c2) (w 0x3840144059815a 0x16a411984e500b2 0x2a400b8071007e 0x102014c08d007a))))) (q (q (q (q (w 0xa401e80170356 0x6a014c08d0152 0x7a00dc65f0336 0x1cc00d83850336) (w 0x940a6401b8432 0x914263801b0caa 0x1c404680170b52 0x6e01480a9007a)) (q (w 0x6ac0ec80a10b51 0x6c038808d002a 0x16a00dc0a90052 0xd1c03881a5089a) (w 0x2b44da82610b6e 0x1d0c06a85070496 0x8cc27284e301c2 0x66c0b480610dee))) (q (q (w 0x1ec00b806f0b52 0x16f4038808d048a 0x7c05285a8803f 0x27200fc071002e) (w 0x1142012c01500ce 0x216c4d98811055e 0x6c038801f004a 0x7e2d3801b811a)) (q (w 0x9606a8515061d 0x7a2014c51b0719 0xf611d82f50e32 0x5c01080c90379) (w 0x1d0c00f8015048a 0x1060958116807f 0x9c02cc0650009 0x18600f874300b7)))) (q (q (q (w 0x4f201dc0150075 0x14c0be406f8042 0x123c1df832500ba 0x35435d84a90332) (w 0x8fa029c23309ca 0x65c242816f01c6 0x66c21386b9053e 0x194c1de83ed002a)) (q (w 0x1c635f810880bb 0x1ce50184a70b41 0x3a412284c701ad 0xe5c10d88d080f7) (w 0x23605381fb0da6 0x1843e18037079d 0x6b42d7409d88be 0x2862d9845f013a))) (q (q (w 0x7d2052c51502e5 0x192432989d50092 0x117c04e85af0142 0x12624f806106fa) (w 0x18404ec2810dc5 0x2c15940a1803e 0x142c12285af098e 0x1f41be824f0c5a)) (q (w 0x28400f80490272 0x23203ec06105d6 0x16bc263853904c2 0x2c122824b0552) (w 0x542fd86190c26 0xbac1be8743049e 0xfec0b1847e811b 0xf3c1ff83f90072)))))) (q (q (q (q (q (w 0xe60fd885505c6 0xe42d7800b0b61 0x1f409c837d049e 0x7c02480a1011a) (w 0x174a005c06105d6 0x187c32480530d96 0x54050800b0c1a 0x16cc00f80610502)) (q (w 0x29c03d400b8dee 0xd540e687208073 0x62a005c00b00c2 0x9bc30a407b814e) (w 0x1f600a86030c9a 0x187c501818b0489 0x5403e800b0c1a 0x168a005c0490e86))) (q (q (w 0x1262d485b1035e 0x96c2d780050086 0x2c140803f08be 0x1f624f8061003e) (w 0x1d0c00a806f0c31 0xff401c808a811b 0x91426385a9011a 0x186201cc07d0e86)) (q (w 0x3844da408b886a 0x7642d4808b064e 0xe413e885b0782 0x1843a1801500fa) (w 0x29419540398016 0x192400280430ba6 0x66c24f845f0502 0x183400580970b5e)))) (q (q (q (w 0x17e403080150c3e 0x1ca005c01b0072 0x2c12284c70042 0x1d0c00a80390c3e) (w 0x127c02482188017 0xe600581cd11aa 0xe432488490749 0x235424f8219039a)) (q (w 0xf5421e40398016 0x17ec30480e9019e 0x16da039c0150c0e 0x131c0ec807300de) (w 0x91427285430ada 0xe43a180150466 0x1162037c5bd039a 0x1dfc00286a703c6))) (q (q (w 0xd9c3fb87070cd2 0x1bc13e86b510b6 0x169c01380670072 0x6c00a80610016) (w 0x91403d809e8017 0x8ac39e82908073 0x71c4ae406184fa 0xf8c13b84030802)) (q (w 0x44c010803d045a 0x9c3a1801504d6 0xe9201ec00b093e 0x16bc22f86010646) (w 0xfc00f849f007a 0x1ce07381bc80df 0x16543d2810d02d5 0x10c400280e702c6))))) (q (q (q (q (w 0x66c013802f071a 0xfc00f845f093e 0x5c03787430016 0xbc03685a8805f) (w 0x2c01f845f002e 0x9d402185ca805f 0x139c26b850f0dd6 0xfcc0b1842709ca)) (q (w 0x16c1d480050a82 0xbc30186150c7e 0x1d0c00a845f093e 0x2c00f8027007e) (w 0xbc46a81e2805f 0x9c05e800480b7 0x1d0c020873280db 0x10602d801f004e))) (q (q (w 0x17ec30c84fb0b85 0x128c02181d90662 0x32c09a852509de 0x97c0b1817b00d2) (w 0x1bdc09280410e66 0xfc3a1801500b6 0x106017800b003e 0x5430a802100e1)) (q (w 0x8601787430082 0x1b34251851504e9 0xa543a685c30ada 0x17ec2f486130772) (w 0x117c005801b002a 0x57a017c1e30e86 0x1ddc23a80870176 0x5401e81d9019a)))) (q (q (q (w 0xbc01381ab0e86 0xfc005801f00c2 0x2c03081e30042 0x57a017c021007e) (w 0x22343ac819d089e 0x1b43ee8205020a 0x9c24f86f7053a 0xfc13e802f003e)) (q (w 0xbe00580210e86 0x1fa408087951391 0x6c00a81390b4e 0x31c1ae83a90e86) (w 0xbc010827d0f76 0x23aa01ec03f0016 0x4044d38093027e 0xd433489c9020e))) (q (q (w 0xea41ae87bb007a 0xbc0e8803f04fa 0x2c3a180150042 0x1bbc1dc802a8043) (w 0x8400d85a700ce 0x16b2005c0150016 0x16e417281eb05ba 0x1b7409782df05c6)) (q (w 0x16b2010c00b0046 0x840ed80238016 0x8c2010c5b9003e 0xb94170820303ca) (w 0x83c109800b0552 0xae00f840b0042 0x3842fe81370bb1 0xb940f5827b05ba)))))))) (q (q (q (q (q (q (w 0x117c16f82e3015e 0x1b7402a812f00d2 0x83c00b800b0056 0x6fa015c01f0042) (w 0xae005802b02e2 0x354283804f0b59 0xbc0b285a8805f 0x16bc005823309ca)) (q (w 0xae00f80170056 0x1d8c3718037031d 0xd600f840b0016 0xb34097844f05bd) (w 0x7c01a86dd0d6e 0x8601581390042 0x842d78011005d 0x7c005802b0272))) (q (q (w 0x1b74371818e8023 0x86005840b054e 0x462d980110b71 0x3a400f81bd0489) (w 0x4401ac0170057 0xcc18640118b72 0xc32019c011003e 0x7c019803783c2)) (q (w 0xbc2d740338022 0x7c01b80330016 0x16cc2dc80350022 0x2c15680208023) (w 0xce204858e805f 0x2c00a860f0c2e 0x27c40e440378b5e 0x14d41cd8567071e)))) (q (q (q (w 0x1a8c2d0403d84ae 0x117c03a8029007a 0x2c00a80370b52 0x5c400f802f0b5e) (w 0xfe0478010807b 0x163201bc171006d 0x18342fe860509aa 0x6e417440418016)) (q (w 0xb6414287150012 0x3d42c8859503de 0x35428681f9071a 0x2004c2570a6a) (w 0x2fc138822703e6 0x84401287e5046a 0xdb41c3875b064e 0x18a431180f5036e))) (q (q (w 0x92c005801b0b22 0x914277853b0e3e 0x612b85350736 0x2400085670659) (w 0x14d438f800b0736 0x10242d0400184ae 0x5c400580010c5e 0x1c7c0b880410b6a)) (q (w 0xfc2d7803704ae 0x62dc801f007a 0xbe417d821506c5 0x3a004c2470aa6) (w 0x24272856d063a 0x17a42f38249052a 0x5417c802f08be 0x2600880010036))))) (q (q (q (q (w 0x3e00586a30b21 0x161c1ce83ef0155 0x3cc07780f50706 0x764014832706da) (w 0x5c400781ef008e 0x542d4845f002e 0x95c29d85350b5e 0x2600482330ada)) (q (w 0x11c07a8711064d 0x2430b81710b32 0x84c1184009802a 0x83c17c80210e32) (w 0xb943c183a6801f 0x163414280f50d4a 0x542fd85fd0c02 0x9611985430016))) (q (q (w 0x2c00a80330c1d 0x164436284188053 0xc5a019c00b002a 0x161c0cc83bf0cfe) (w 0xcc11984e50812 0xa420586cb004a 0x7c0b8800f0b5e 0x16d400480110002)) (q (w 0x2637b80018b72 0x3e0b1825f029d 0x214008c1d90862 0x424f8015068e) (w 0x6005801f0012 0xde405a838104a9 0x7402c40098b1e 0xa60008025803e)))) (q (q (q (w 0xbdc0c78013054d 0x2009c00b03aa 0xe34304402b8056 0x5c01480c90056) (w 0x185a000c001002a 0x5430d860f0012 0xe0406c40098016 0x18142c686a504aa)) (q (w 0xa22014c00b0bfa 0xd1c377801503b2 0x62dc801f0002 0x163430380f5090d) (w 0x1b2a015c00b0bfa 0x163a019c6dd073e 0xd40004037886e 0x9d430940018b72))) (q (q (w 0x17ec3688a290b86 0xd1c0184035802a 0x9601281708063 0x41a382ab002d) (w 0xe6c1bc403d804a 0xc4c2da85850b5a 0x2c10c82570a0a 0x9601e80250002)) (q (w 0x56201ec2d311c9 0x1b1c37585a30092 0x127c06a824b0a2a 0x28a400e86cb0432) (w 0x58c01e403f8002 0x76401ec2450576 0xfc00b80e90b52 0x5400e86cb02e2)))))) (q (q (q (q (q (w 0x1bba01fc01b0b4e 0xdc30740418132 0xaaa01bc00b002a 0x1b6c28280370d96) (w 0x32414082570e3e 0x6c2d380250082 0x9600a803f0002 0x127c015819b0079)) (q (w 0x1040648025002e 0x42d38015007e 0x106a012c5b90036 0x194028402b803a) (w 0x6c2d3828b02e2 0x401280190da2 0x33c0b188b4807f 0x1b1c37584e5006a))) (q (q (w 0x35412582330a2a 0x76400d85a702e2 0xd600a80190da2 0x16a407483090b6d) (w 0x127c015808502c6 0xfc0b881d9006a 0x5414586d10b72 0x6400d85a70016)) (q (w 0x2422012c001004a 0x66c01440358086 0x5406480090286 0x6c2d3803502c6) (w 0x141436d871f004a 0xd1c11984e504ae 0x138c01b40098b72 0x13942a186db0a0a)))) (q (q (q (w 0xcc064829504ae 0x58c2d480150b72 0x6c2d38025006a 0x12940c640298012) (w 0x20c0b081150602 0x3242db80a7000a 0x24014849f061a 0x169c2d480150086)) (q (w 0x16aa004c0250036 0x9400480298556 0x1382000c001002a 0xe3414f819b139a) (w 0x960a284308013 0x2c2fe89a10c09 0x73c1d882c08067 0x2c152828312ce))) (q (q (w 0x1c4a01ac2f90002 0x3e403440378d56 0x20436e820f0272 0xea400d85a7059a) (w 0xe942d8403f8002 0x2c28c846a8083 0x117c027c2330093 0x5fc49f405182e2)) (q (w 0x16a415485ab04c2 0x2c000801512fa 0xe0a02cc01f005e 0x28c11b829b0746) (w 0x66c14f81ef09c2 0x194c32586c90c9a 0x16430186150c4a 0x7c00a802f0b5e))))) (q (q (q (q (w 0x14d4119856d09ca 0x12400582570a76 0x1460b880510466 0x14642b6834b0011) (w 0x17ac2fc829509ca 0x542f485e70bde 0x3fa004c00b0036 0x13da02cc5bd003a)) (q (w 0x103410484c9056e 0x108c1c6819b03a6 0x29c1e3821f0236 0x194c32586c90c9a) (w 0x5430186150c4a 0x14d4119856d0aba 0x91c2a982570a76 0x11142e7405b8016))) (q (q (w 0x19fc0c340618b36 0x129c2c38199077e 0x8cc2728061014e 0x19e12284a3098e) (w 0x16400b85a9008e 0x144004845f00b6 0x16602c800880b7 0x17436487090c99)) (q (w 0x180c30a86250c7e 0x15b42728001002a 0x2c12b853b0466 0x17402c804e80bb) (w 0x60a028c05100b6 0x4e43e286b700aa 0x88c423820080b3 0x1f141e584050526)))) (q (w 0x15a403c848b075a 0x3e402a812f00d2 0x1b7414080010016 0x540b8801f00b2) (w 0x2ac00100a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966266),(1,1008906931710722094),(4,74961665795221624677851168),(5,1695930),(6,1581239),(7,100612964818990),(8,475425196888409061013978464288),(9,69521278376633501658013743),(10,1581242),(11,1523776),(12,15033909281),(13,1523767),(15,1523894),(16,7932937721840910884910),(17,1523790),(18,8523219956523776458784),(20,105563586428961),(21,12349530257),(22,91277847348960285098778641),(23,69521315270121649077116974),(24,119859250618414),(25,108207347195509928664449062),(26,616563661100768457776663314547),(27,9187564043776002818224),(28,616564869989689998185217777696),(29,1053944571681431595),(30,70728912248553749503934511),(31,1121523313291452462),(32,119854485700695),(36,15201126042912452378656),(38,12482625569),(39,1008926175781847072),(40,9150621011632018317344),(41,3579078213603831316509),(42,9150593969138767872032),(43,544998783004925981),(47,74961665939322519102947388),(48,70727916480183428920598575),(49,119303521927200),(50,126456119320623),(51,579411252497838043019342110752),(57,15975704562301562781713),(59,3992233582707386744269500476126972255016435752),(63,1117019163707097185),(68,9187564043225643245683),(71,1843415),(72,75264487721594174194188403),(74,8560329684531908362287),(77,9187564032779745599534),(78,1040451922929574003),(86,132506251829294),(89,8855450584057825001616),(92,747788327763751478406345515036),(105,995415378846400626),(106,428),(107,166029477404714),(120,117277610963797497126060049),(136,8855306451275012505647),(137,69520097640875602649964591),(150,1761313),(157,8486340044052197433391),(165,569520125960471728564357226575),(172,7708172398804647650946117236842525),(173,9187564044321865908271),(181,569508639911113083534466506799),(184,1187886),(186,136901480063123),(187,8043645193034236928064),(188,79169199677487),(192,75264524642103917632946291),(201,70730646652354481600380956),(213,136905372737693),(218,208914994790460),(221,8634085152673193787484),(234,8486470661088258187311),(236,105565599793213),(241,128657491705971),(246,1845914700889494800026899499376646),(254,981902930159394931),(261,69822550470239285781315616),(263,136901479964718),(268,704545),(281,413),(284,136905372737755),(290,432),(299,424),(310,8486466157489234174016),(319,9187564043225978830963),(320,1040433780785995891),(321,132506252378321),(323,864776896872423488),(325,136904298946705),(341,85771571175457),(357,58829979639837),(374,702640713217204256),(391,1558308699096408138),(394,1121523313761656947),(395,4027015218),(403,35738154827808),(405,1558308699096408093),(411,75264524642109967228846195),(416,579423646275164647812227661871),(417,517973337956999210),(419,1286190),(422,12618090910408166268998),(424,1504258906229702735),(428,12987435648586110173216),(457,35737349390365),(464,53332488683552),(466,63228093358167),(474,74960485203586613615755328),(496,33853944816841031007174696),(515,517963990832963606),(517,837770145065492526),(520,70730646931578211273465906),(522,35738087669789),(531,1441187618846343200),(534,136905372475561),(536,35738154893344),(537,1121528814205984817),(550,1504261105521393743),(558,1531950),(570,1121528812863414441),(582,53332219789341),(591,1925234),(592,97311141625888),(593,3547451),(595,1360122824748253201),(602,3186983),(611,3547439),(624,1711434386572542012),(630,1558364232755150939),(642,3481935),(643,3514703),(646,3514711),(650,3514715),(655,1085497259615461425),(666,3481959),(672,136904768413877),(713,1414189110893436975),(776,1117016417009008840),(820,1085495068377948360),(861,3514721),(868,8634112177563386011744),(869,1286278),(870,28724166703),(881,1794182),(888,1532038),(891,1794162),(908,118761685950611),(912,123159933321309),(930,136902151200949),(955,136904298930380),(960,8634112159971199967296),(970,1085496168627806416),(972,136354543091917),(975,123709689503900),(984,136904298914002),(1019,15101239504),(1041,1196177),(1048,132504104689837),(1137,11806208973588639514641),(1189,1532018),(1192,121510666248348),(1207,131957033476281),(1241,136905372737756),(1252,132506252443793),(1265,12282282041),(1271,13208332681419566997542),(1284,106115422855313),(1287,1286289),(1291,136902151053457),(1300,1794193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x5430a82870769 0x14404e801e80b3 0x26004805480b7 0x16a42d880530b45) (w 0xa04365805900ab 0x16602d800900a2 0x18542e5819900bd 0x5436580590c06)) (q (w 0x144004828100b6 0x540ec84e08013 0x8cc507856d063a 0x2600480011392) (w 0x283c00481590ba5 0x3542b684a30a2a 0x265148233048a 0x6d419a807707c1))) (q (q (w 0x3b42118057096a 0x16b42c285af01e2 0x16a42d1802f0b6a 0xc9c012816d02de) (w 0x15b429a81d90862 0x54119825709ca 0x241f6800b0036 0x400f8347002e)) (q (w 0x7640bc8326804b 0x11c00b8009002a 0x9601885bd004a 0x8cc27288e30b09) (w 0x9400480170b52 0x129c20a85868013 0xaaa012c245098e 0x134004402f815a)))) (q (q (q (w 0x11e00c80088063 0x6c2d380430275 0xa0400240318062 0x6c2d380430062) (w 0x1844371879e8063 0xa4000812d051e 0x11c0188009002a 0x5400e80288087)) (q (w 0x240188043008f 0x7c20586ca8013 0x5c03985848063 0x7c365801d048a) (w 0x6ac00c80310087 0xbb2018c0090002 0xd4c00c802302e2 0xc00240238062))) (q (q (w 0xe011801f0816 0x1c6403482830135 0x401082f902ea 0x16004801f041e) (w 0xc00482390001 0x170c19586128043 0xc5c0194023802a 0x5740358399022a)) (q (w 0x3840b1815f006e 0x76401183270862 0x4018801f002a 0x145412b85350b5e) (w 0xc002800901aa 0x2b401440058042 0x400a8003000a 0xe004803f0062))))) (q (q (q (q (w 0x18942e280530c45 0x5aa002c00b0bfa 0x11d422a815d0282 0xe840a540218002) (w 0x58c002802105ca 0x4c2d780230862 0x5422f872103b2 0x4ea002c0d50a2a)) (q (w 0x2c001801f03aa 0x192c36489ee806f 0x189424685c4807f 0x17340f78192809b) (w 0x144246803e80a3 0xb9402689e300d6 0x76421881630042 0x14d400a80370b5e))) (q (q (w 0x1400b800b04ae 0x240188003003e 0x2401a87b0800b 0x35c1e9851e806b) (w 0x9b41a1838306a2 0x185c01d87810c32 0x131c00080150c1e 0x95c29a8505048a)) (q (w 0x163201bc5af0016 0x76419380e700ce 0xa2c22f8035006e 0x1400f8031002a) (w 0x16ba01ac0030012 0xf8c20040238046 0xcc00e8066806f 0x1084229839902b6)))) (q (q (q (w 0x57408a80370822 0xbf43bb806b0506 0x3840b1802102be 0x8c0ec83270862) (w 0x145401a80130b5e 0x5412b80d50a6a 0x2400180310002 0x44a002c005003e)) (q (w 0x7c0028065008e 0x274001c0030062 0x5dc03184ec800b 0x145400a86150c26) (w 0x12840c0401381aa 0x542a0801303b2 0x7c00280010752 0x4e00480310006))) (q (q (w 0xcdc19383c90865 0x5401181d903c6 0x35428a80010016 0x1ec417c80888043) (w 0x1400080210026 0x240188003003e 0x9fc4a88668800b 0x1400c89b30472)) (q (w 0x2401880030752 0x1637b80038002 0x1403f801d0091 0x262d9801f0466) (w 0x42009c043068d 0x7c0098017002a 0x29c01240118006 0xc0a010c5a900c2)))))) (q (q (q (q (q (w 0x34c1b487f712a2 0x4401089c9051e 0x2c0028013002e 0xc0048013893e) (w 0x283c02740098002 0x541054021800a 0x26010801f0012 0xd02011c003093d)) (q (w 0x84005802300aa 0x4c00b8009000a 0x64004c0030002 0x131c016844c8027) (w 0x163c36682450a0e 0x5430786130c32 0x5e401e400b8016 0x16a40cd801b0b4e))) (q (q (w 0xd1c50785a90016 0xc004849f000a 0x4b414786108017 0x14004800b0f3e) (w 0x5c15580010026 0x109a004c0090016 0xc00b8019001e 0x16a411984e5003e)) (q (w 0x2c01c85a88017 0x2400c8003093e 0x42002c005002e 0x140d58017005e) (w 0x164a005c0090002 0x3e12280610946 0x10c400781630055 0xda42278794801f)))) (q (q (q (w 0x26cc155828f0056 0x127c00b85a9001e 0x764001800b003e 0x400480050356) (w 0xe2318001802a 0x2002c4610001 0x12c0004009808a 0x3e4a580008017)) (q (w 0x2008c6f10001 0x282400040139062 0x5e04a8000802b 0x200cc7450001) (w 0x1c84020400188ba 0x184c16585c28037 0x6ea00fc6190c1e 0x74002872106b2))) (q (q (w 0xc00480d50d76 0x7f4008401d8022 0x6a00ec01d0006 0x742d780030012) (w 0x285c00a80688037 0x10410c40158032 0x6c00180090e42 0x168c0bc83928037)) (q (w 0x2e0058822803b 0x24014801d003d 0x4002800b0006 0x2e419585b0800b) (w 0x3404885af0b4e 0x91426380d50a2a 0x10b400980688017 0x4444b780168027))))) (q (q (w 0x4059800b062a 0x3400a80090f3e 0x4c002801b0006 0x16b2000c0050032) (w 0x169c203834d03da 0xe9418e836505ca 0x143428a85b1061e 0xad400685af01aa)) (q (w 0x6c3cf879903d2 0x4400380010012 0x6c0478003000a 0x401380108003) (w 0x1e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h12 h55 h59 h61 h75 h76 h79 h80 h95 h123 h125 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1794 u97 97),(R (R Z2909 u119 119) u128 128),Z4055⟩,⟨Z961,Z2047,(R u63 (R u62 Z3267 62) 63),Z961⟩,⟨Z1217,(R Z2271 u76 76),Z3682,Z1217⟩,⟨(R Z1444 u76 76),Z2604,Z3885,(R Z1444 u76 76)⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),Z1866,Z2965,Z4103⟩,⟨Z1025,Z2076,Z3337,Z1025⟩,⟨(R Z1256 u17 17),Z2331,Z3762,(R Z1256 u17 17)⟩,⟨(R u62 Z1510 62),Z2655,Z3916,(R u62 Z1510 62)⟩⟩,⟨⟨Z532,(R u98 Z1932 98),(R Z3092 u59 59),Z4127⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3539,(R u82 Z1103 82)⟩,⟨(R u82 Z1323 82),(R Z2378 u126 126),Z3823,(R u82 Z1323 82)⟩,⟨(R u63 Z1568 63),(R (R Z2721 u55 55) u61 61),Z3945,(R u63 Z1568 63)⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2011,(R u127 (R u125 Z3165 125) 127),Z4162⟩,⟨Z1182,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3596,Z1182⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2472,Z3860,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2776 u50 50),Z4030,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 Z1801 34),Z2921,Z4061⟩,⟨(R Z967 u81 81),Z2054,(R u63 Z3271 63),(R Z967 u81 81)⟩,⟨Z1225,(R Z2297 u61 61),Z3719,Z1225⟩,⟨(R (R Z1470 u13 13) u61 61),(R (R Z2620 u55 55) u59 59),Z3900,(R (R Z1470 u13 13) u61 61)⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R Z1875 u33 33),(R u62 Z2972 62),Z4109⟩,⟨Z1043,Z2094,Z3456,Z1043⟩,⟨Z1274,(R u62 Z2337 62),Z3771,Z1274⟩,⟨(R u62 Z1519 62),Z2678,(R (R Z3924 u12 12) u76 76),(R u62 Z1519 62)⟩⟩,⟨⟨(R u77 Z650 77),(R u98 Z1943 98),Z3111,Z4131⟩,⟨(R u82 Z1114 82),(R u98 Z2160 98),Z3553,(R u82 Z1114 82)⟩,⟨Z1341,(R u63 Z2388 63),Z3829,Z1341⟩,⟨Z1617,(R u125 Z2731 125),Z3951,Z1617⟩⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2021,(R u62 Z3195 62),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1191,Z2226,Z3616,Z1191⟩,⟨Z1401,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3866,Z1401⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2804 u114 114) u126 126),Z4035,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),Z4068⟩,⟨(R u18 Z985 18),Z2058,Z3317,(R u18 Z985 18)⟩,⟨Z1229,Z2307,Z3735,Z1229⟩,⟨(R u125 (R u77 Z1492 77) 125),(R (R Z2642 u119 119) u123 123),Z3906,(R u125 (R u77 Z1492 77) 125)⟩⟩,⟨⟨Z406,(R (R Z1903 u69 69) u97 97),(R Z2989 u50 50),Z4114⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2112 u97 97),Z3495,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1290 18),(R u62 Z2345 62),Z3786,(R u18 Z1290 18)⟩,⟨Z1529,Z2690,(R (R Z3930 u12 12) u76 76),Z1529⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R Z1979 u55 55),(R (R Z3118 u123 123) u128 128),Z4138⟩,⟨Z1129,Z2183,Z3575,Z1129⟩,⟨Z1349,(R u63 Z2399 63),Z3835,Z1349⟩,⟨Z1630,(R Z2749 u119 119),Z3957,Z1630⟩⟩,⟨⟨Z934,Z2030,(R u62 (R Z3200 u61 61) 62),Z934⟩,⟨Z1199,Z2240,Z3620,Z1199⟩,⟨(R Z1415 u12 12),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3875,(R Z1415 u12 12)⟩,⟨Z1764,(R Z2880 u55 55),Z4044,Z1764⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u98 Z1839 98),(R u125 Z2956 125),Z4074⟩,⟨(R u82 Z1007 82),Z2065,Z3328,(R u82 Z1007 82)⟩,⟨Z1241,(R u77 Z2311 77),Z3758,Z1241⟩,⟨Z1503,Z2647,Z3912,Z1503⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1916 34),(R (R Z3017 u114 114) u126 126),Z4120⟩,⟨(R u18 Z1082 18),(R u34 Z2125 34),Z3517,(R u18 Z1082 18)⟩,⟨(R u18 Z1303 18),Z2357,Z3803,(R u18 Z1303 18)⟩,⟨(R u63 Z1557 63),(R Z2697 u114 114),(R (R Z3936 u12 12) u76 76),(R u63 Z1557 63)⟩⟩,⟨⟨Z791,(R u71 Z1988 71),(R u127 (R u125 Z3161 125) 127),Z4155⟩,⟨(R (R Z1154 u7 7) u55 55),(R Z2196 u59 59),Z3591,(R (R Z1154 u7 7) u55 55)⟩,⟨(R Z1367 u59 59),Z2458,Z3849,(R Z1367 u59 59)⟩,⟨(R (R Z1654 u95 95) u128 128),(R u62 Z2761 62),Z4024,(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z948,Z2042,(R u63 Z3246 63),Z948⟩,⟨Z1212,Z2255,Z3641,Z1212⟩,⟨Z1427,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3881,Z1427⟩,⟨Z1778,Z2898,Z4048,Z1778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1795 u97 97),(R (R Z2910 u119 119) u128 128),Z4056⟩,⟨Z963,Z2051,(R u63 (R u62 Z3268 62) 63),Z963⟩,⟨Z1218,(R Z2273 u76 76),Z3683,Z1218⟩,⟨(R Z1446 u76 76),(R (R Z2615 u55 55) u59 59),Z3886,(R Z1446 u76 76)⟩⟩,⟨⟨(R u71 Z336 71),Z1867,(R u62 Z2966 62),Z4104⟩,⟨Z1032,Z2080,Z3339,Z1032⟩,⟨Z1264,(R u62 Z2332 62),Z3763,Z1264⟩,⟨(R u62 Z1513 62),Z2656,(R (R Z3918 u12 12) u76 76),(R u62 Z1513 62)⟩⟩,⟨⟨(R u79 (R u77 Z645 77) 79),(R u98 Z1936 98),(R Z3093 u59 59),Z4128⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3540,(R u82 Z1107 82)⟩,⟨(R u82 Z1325 82),(R Z2379 u126 126),Z3826,(R u82 Z1325 82)⟩,⟨(R u63 Z1571 63),(R (R Z2722 u55 55) u61 61),Z3946,(R u63 Z1571 63)⟩⟩,⟨⟨(R u82 Z906 82),Z2016,(R u127 (R u125 Z3166 125) 127),Z4163⟩,⟨Z1184,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3613,Z1184⟩,⟨Z1394,(R (R Z2482 u111 111) u128 128),Z3861,Z1394⟩,⟨(R u98 Z1735 98),Z2782,Z4031,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 Z1810 34),Z2922,Z4062⟩,⟨(R u18 Z971 18),Z2055,(R u63 Z3272 63),(R u18 Z971 18)⟩,⟨Z1226,(R (R Z2299 u13 13) u61 61),Z3721,Z1226⟩,⟨(R (R Z1471 u13 13) u61 61),Z2630,Z3901,(R (R Z1471 u13 13) u61 61)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z1880,(R u62 Z2977 62),Z4110⟩,⟨(R Z1044 u17 17),Z2102,Z3488,(R Z1044 u17 17)⟩,⟨Z1277,(R u62 Z2339 62),Z3773,Z1277⟩,⟨(R u62 Z1520 62),Z2679,(R (R Z3925 u12 12) u76 76),(R u62 Z1520 62)⟩⟩,⟨⟨(R u79 (R u77 Z656 77) 79),(R u98 Z1944 98),Z3112,Z4135⟩,⟨(R u82 Z1115 82),Z2170,Z3564,(R u82 Z1115 82)⟩,⟨Z1342,(R u63 Z2390 63),Z3830,Z1342⟩,⟨Z1623,Z2733,Z3952,Z1623⟩⟩,⟨⟨Z917,Z2025,(R u62 Z3196 62),Z917⟩,⟨Z1192,Z2229,Z3617,Z1192⟩,⟨Z1403,Z2488,Z3868,Z1403⟩,⟨Z1746,(R (R Z2805 u114 114) u126 126),Z4038,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),Z4069⟩,⟨(R u82 Z997 82),Z2059,Z3319,(R u82 Z997 82)⟩,⟨Z1231,(R u125 Z2308 125),Z3738,Z1231⟩,⟨(R u125 (R u77 Z1493 77) 125),(R Z2644 u123 123),Z3907,(R u125 (R u77 Z1493 77) 125)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z1905,Z2994,Z4115⟩,⟨Z1076,(R Z2115 u97 97),Z3496,Z1076⟩,⟨(R u18 Z1293 18),(R u62 Z2348 62),Z3787,(R u18 Z1293 18)⟩,⟨Z1538,Z2691,(R (R Z3931 u12 12) u76 76),Z1538⟩⟩,⟨⟨(R Z694 u13 13),(R (R Z1982 u7 7) u55 55),(R (R Z3119 u123 123) u128 128),Z4139⟩,⟨Z1140,(R Z2191 u59 59),Z3579,Z1140⟩,⟨(R Z1363 u59 59),Z2435,Z3837,(R Z1363 u59 59)⟩,⟨Z1631,Z2753,Z3959,Z1631⟩⟩,⟨⟨Z935,Z2031,(R u62 (R Z3201 u61 61) 62),Z935⟩,⟨Z1200,Z2250,Z3632,Z1200⟩,⟨Z1421,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3876,Z1421⟩,⟨Z1766,(R Z2881 u55 55),Z4045,Z1766⟩⟩⟩,⟨⟨⟨Z262,Z1852,(R u125 Z2957 125),Z4075⟩,⟨(R u82 Z1009 82),Z2067,Z3331,(R u82 Z1009 82)⟩,⟨Z1242,(R u125 (R u77 Z2321 77) 125),Z3759,Z1242⟩,⟨(R u62 Z1504 62),Z2652,Z3913,(R u62 Z1504 62)⟩⟩,⟨⟨Z469,(R u34 Z1917 34),Z3071,Z4121⟩,⟨(R u18 Z1087 18),(R u34 Z2132 34),Z3525,(R u18 Z1087 18)⟩,⟨Z1311,Z2368,Z3806,Z1311⟩,⟨(R u63 Z1560 63),(R Z2699 u114 114),(R (R Z3937 u12 12) u76 76),(R u63 Z1560 63)⟩⟩,⟨⟨Z792,(R u71 Z1991 71),(R u127 (R u125 Z3162 125) 127),Z4156⟩,⟨(R (R Z1155 u7 7) u55 55),(R (R Z2217 u111 111) u123 123),Z3593,(R (R Z1155 u7 7) u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2459,Z3854,(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R u62 Z2762 62),Z4025,(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z950,Z2043,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z950⟩,⟨Z1213,Z2257,Z3642,Z1213⟩,⟨Z1429,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3882,Z1429⟩,⟨Z1789,Z2904,Z4050,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R Z1796 u97 97),(R Z2911 u128 128),Z4059⟩,⟨(R Z964 u81 81),Z2052,(R u63 Z3269 63),(R Z964 u81 81)⟩,⟨Z1222,(R Z2275 u76 76),Z3684,Z1222⟩,⟨Z1447,(R (R Z2616 u55 55) u59 59),(R (R Z3895 u12 12) u76 76),Z1447⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z1868,Z2969,Z4105⟩,⟨Z1037,Z2091,Z3341,Z1037⟩,⟨Z1265,Z2333,Z3764,Z1265⟩,⟨(R u62 Z1515 62),Z2664,(R (R Z3922 u12 12) u76 76),(R u62 Z1515 62)⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R u98 Z1937 98),(R Z3094 u59 59),Z4129⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3542,(R u82 Z1109 82)⟩,⟨(R u82 Z1329 82),(R Z2380 u126 126),Z3827,(R u82 Z1329 82)⟩,⟨Z1606,(R (R Z2724 u55 55) u61 61),Z3949,Z1606⟩⟩,⟨⟨(R u82 Z907 82),Z2019,(R (R u125 Z3175 125) u126 126),Z4165⟩,⟨Z1187,Z2223,Z3614,Z1187⟩,⟨Z1398,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3862,Z1398⟩,⟨(R u98 Z1736 98),Z2783,Z4032,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),Z4063⟩,⟨(R u18 Z972 18),Z2056,(R u63 Z3273 63),(R u18 Z972 18)⟩,⟨Z1227,(R (R Z2300 u13 13) u61 61),Z3722,Z1227⟩,⟨(R (R Z1473 u13 13) u61 61),Z2636,Z3902,(R (R Z1473 u13 13) u61 61)⟩⟩,⟨⟨Z373,Z1881,(R u62 Z2978 62),Z4111⟩,⟨(R Z1046 u17 17),Z2103,Z3489,(R Z1046 u17 17)⟩,⟨(R Z1282 u81 81),(R u62 Z2341 62),Z3774,(R Z1282 u81 81)⟩,⟨Z1527,Z2680,(R (R Z3928 u12 12) u76 76),Z1527⟩⟩,⟨⟨(R u79 (R u77 Z657 77) 79),(R u98 Z1948 98),Z3113,Z4136⟩,⟨(R u82 Z1119 82),Z2171,Z3572,(R u82 Z1119 82)⟩,⟨Z1343,(R u63 Z2394 63),Z3831,Z1343⟩,⟨Z1628,(R u125 Z2735 125),Z3955,Z1628⟩⟩,⟨⟨Z922,Z2027,(R u62 (R Z3198 u61 61) 62),Z922⟩,⟨Z1196,Z2231,Z3618,Z1196⟩,⟨Z1407,Z2499,Z3873,Z1407⟩,⟨Z1751,Z2859,Z4040,Z1751⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R u98 Z1836 98),(R u125 Z2943 125),Z4070⟩,⟨(R u82 Z998 82),Z2060,Z3325,(R u82 Z998 82)⟩,⟨Z1235,(R u77 Z2309 77),Z3739,Z1235⟩,⟨Z1500,(R (R Z2645 u119 119) u123 123),Z3908,Z1500⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),(R u34 Z1906 34),Z2995,Z4118⟩,⟨(R u18 Z1077 18),Z2117,Z3498,(R u18 Z1077 18)⟩,⟨(R u18 Z1299 18),(R u62 Z2349 62),Z3789,(R u18 Z1299 18)⟩,⟨Z1540,(R Z2695 u114 114),(R (R Z3934 u12 12) u76 76),Z1540⟩⟩,⟨⟨(R Z695 u13 13),(R (R Z1983 u7 7) u55 55),(R (R Z3120 u123 123) u128 128),Z4153⟩,⟨(R Z1151 u55 55),(R Z2193 u59 59),Z3582,(R Z1151 u55 55)⟩,⟨(R Z1364 u59 59),Z2450,Z3847,(R Z1364 u59 59)⟩,⟨Z1643,(R u62 Z2755 62),Z4018,Z1643⟩⟩,⟨⟨Z937,Z2039,(R u63 Z3235 63),Z937⟩,⟨Z1202,Z2252,Z3633,Z1202⟩,⟨Z1424,Z2525,Z3879,Z1424⟩,⟨(R Z1769 u33 33),(R Z2883 u55 55),Z4046,(R Z1769 u33 33)⟩⟩⟩,⟨⟨⟨(R u79 (R u71 Z331 71) 79),Z1854,Z2958,Z4076⟩,⟨(R u82 Z1011 82),Z2070,Z3333,(R u82 Z1011 82)⟩,⟨Z1247,Z2329,Z3760,Z1247⟩,⟨(R u62 Z1507 62),Z2653,Z3914,(R u62 Z1507 62)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R u34 Z1918 34),Z3086,Z4122⟩,⟨(R u18 Z1088 18),(R u34 Z2134 34),Z3536,(R u18 Z1088 18)⟩,⟨(R u82 Z1316 82),Z2370,Z3813,(R u82 Z1316 82)⟩,⟨(R u63 Z1562 63),Z2700,(R (R Z3938 u12 12) u76 76),(R u63 Z1562 63)⟩⟩,⟨⟨Z793,(R u71 Z1997 71),(R u127 (R u125 Z3163 125) 127),Z4158⟩,⟨(R u71 Z1161 71),(R (R Z2218 u75 75) u111 111),Z3594,(R u71 Z1161 71)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2460,Z3858,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R u62 Z2767 62),Z4028,(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z952,Z2045,(R u63 (R u62 Z3265 62) 63),Z952⟩,⟨Z1215,Z2261,Z3670,Z1215⟩,⟨Z1433,Z2594,Z3883,Z1433⟩,⟨Z1790,(R (R Z2906 u119 119) u128 128),Z4053,Z1790⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R u34 Z1800 34),Z2912,Z4060⟩,⟨(R Z966 u81 81),Z2053,(R u63 Z3270 63),(R Z966 u81 81)⟩,⟨Z1223,Z2276,Z3686,Z1223⟩,⟨(R Z1469 u61 61),(R (R Z2619 u55 55) u59 59),Z3896,(R Z1469 u61 61)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1872,(R u62 Z2971 62),Z4108⟩,⟨Z1038,Z2093,Z3452,Z1038⟩,⟨Z1273,(R u62 Z2335 62),Z3765,Z1273⟩,⟨(R u62 Z1516 62),Z2665,(R (R Z3923 u12 12) u76 76),(R u62 Z1516 62)⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),(R u98 Z1942 98),(R Z3096 u59 59),Z4130⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3543,(R u82 Z1113 82)⟩,⟨(R u82 Z1332 82),(R u63 Z2385 63),Z3828,(R u82 Z1332 82)⟩,⟨Z1607,(R (R Z2726 u55 55) u61 61),Z3950,Z1607⟩⟩,⟨⟨(R u82 Z910 82),Z2020,(R u62 Z3194 62),(R u82 Z910 82)⟩,⟨Z1190,Z2224,Z3615,Z1190⟩,⟨Z1399,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3863,Z1399⟩,⟨(R u98 Z1739 98),Z2795,Z4034,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z4067⟩,⟨(R u18 Z981 18),Z2057,(R u63 Z3274 63),(R u18 Z981 18)⟩,⟨Z1228,(R (R Z2302 u13 13) u61 61),Z3733,Z1228⟩,⟨(R u125 Z1482 125),(R (R Z2641 u119 119) u123 123),Z3903,(R u125 Z1482 125)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1900 u69 69) u97 97),Z2981,Z4112⟩,⟨Z1053,Z2106,Z3491,Z1053⟩,⟨(R Z1286 u81 81),(R u62 Z2343 62),Z3784,(R Z1286 u81 81)⟩,⟨Z1528,Z2682,(R (R Z3929 u12 12) u76 76),Z1528⟩⟩,⟨⟨(R u79 (R u77 Z660 77) 79),Z1958,Z3117,Z4137⟩,⟨(R u82 Z1120 82),Z2177,Z3574,(R u82 Z1120 82)⟩,⟨Z1344,(R u63 Z2396 63),Z3833,Z1344⟩,⟨Z1629,(R u125 Z2744 125),Z3956,Z1629⟩⟩,⟨⟨Z926,Z2028,(R u62 (R Z3199 u61 61) 62),Z926⟩,⟨Z1197,Z2235,Z3619,Z1197⟩,⟨Z1412,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3874,Z1412⟩,⟨Z1763,Z2872,Z4041,Z1763⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u98 Z1837 98),(R u125 Z2945 125),Z4073⟩,⟨(R u82 Z1000 82),Z2064,Z3327,(R u82 Z1000 82)⟩,⟨Z1236,(R u125 Z2310 125),Z3756,Z1236⟩,⟨Z1501,(R (R Z2646 u119 119) u123 123),Z3909,Z1501⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R u34 Z1910 34),(R (R Z3016 u114 114) u126 126),Z4119⟩,⟨(R u18 Z1081 18),(R u34 Z2122 34),Z3500,(R u18 Z1081 18)⟩,⟨(R u18 Z1302 18),Z2356,Z3801,(R u18 Z1302 18)⟩,⟨(R Z1551 u126 126),(R Z2696 u114 114),(R (R Z3935 u12 12) u76 76),(R Z1551 u126 126)⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z1984 u7 7) u55 55),(R (R Z3122 u123 123) u128 128),Z4154⟩,⟨(R (R Z1153 u7 7) u55 55),(R Z2195 u59 59),Z3589,(R (R Z1153 u7 7) u55 55)⟩,⟨(R Z1366 u59 59),Z2456,Z3848,(R Z1366 u59 59)⟩,⟨(R (R Z1653 u80 80) u95 95),Z2756,Z4019,(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨(R Z938 u17 17),Z2040,(R u63 Z3236 63),(R Z938 u17 17)⟩,⟨Z1210,Z2254,Z3639,Z1210⟩,⟨Z1425,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3880,Z1425⟩,⟨Z1777,(R Z2884 u55 55),Z4047,Z1777⟩⟩⟩,⟨⟨⟨(R u79 (R u71 Z334 71) 79),Z1855,(R Z2962 u123 123),Z4077⟩,⟨Z1023,Z2074,Z3335,Z1023⟩,⟨Z1248,Z2330,Z3761,Z1248⟩,⟨(R u62 Z1509 62),Z2654,Z3915,(R u62 Z1509 62)⟩⟩,⟨⟨Z528,(R u34 Z1922 34),Z3091,Z4124⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3538,(R u18 Z1094 18)⟩,⟨(R u82 Z1319 82),(R Z2376 u126 126),Z3816,(R u82 Z1319 82)⟩,⟨(R u63 Z1566 63),Z2710,Z3944,(R u63 Z1566 63)⟩⟩,⟨⟨Z797,(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3164 125) 127),Z4160⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3595,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2461,Z3859,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R u62 Z2768 62),Z4029,(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z960,Z2046,(R u63 (R u62 Z3266 62) 63),Z960⟩,⟨Z1216,Z2266,Z3680,Z1216⟩,⟨Z1438,Z2597,Z3884,Z1438⟩,⟨Z1792,(R (R Z2907 u119 119) u128 128),Z4054,Z1792⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
