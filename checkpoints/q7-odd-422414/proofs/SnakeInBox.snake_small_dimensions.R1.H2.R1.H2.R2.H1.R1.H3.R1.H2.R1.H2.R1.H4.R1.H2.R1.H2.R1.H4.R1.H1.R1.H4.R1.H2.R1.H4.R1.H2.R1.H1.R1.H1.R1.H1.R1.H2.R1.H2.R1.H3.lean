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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 105564793733166) (lf 141838208024582) (lf 141838208024582)) (lf 132504104607917) (lf 132505178595529) (lf 66528306159669)) (node (node (lf 113811198697607) (lf 128658296356966) (lf 113811198697607) (lf 113811198697607)) (lf 66524816023605) (lf 66526963769431) (lf 3326211)) (node (lf 12953297041) (lf 11806208975238779568176) (lf 106390194929471084095537232) (lf 3211591)) (node (lf 1053944579064430763) (lf 129206509478091) (lf 15906726115) (lf 3424633))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 63225878470707) (lf 50033618231379) (lf 66528305946681)) (node (lf 5570256915) (lf 1531963) (lf 1117015867454554312) (lf 3227941)) (node (lf 10846928735012546469894) (lf 1630279) (lf 15705358563) (lf 3473751)) (node (lf 15906218155) (lf 5436448781) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 10403045515) (lf 119859653066816) (lf 10403045515) (lf 10403045515)) (lf 4094107701) (lf 1089988771796639890) (lf 1990843)) (node (lf 1269787) (lf 35738222026805) (lf 1810525) (lf 3506479)) (node (lf 3825541159) (lf 127008023044231) (lf 127008761233574) (lf 3539297)) (node (lf 97318524510351) (lf 12322848423588720590862) (lf 13577380161131920359472) (lf 131951059927056))) (node (node (node (lf 43431850270731) (lf 123159664394326) (lf 43431850270731) (lf 43431850270731)) (lf 31339772796951) (lf 9003002018649834406036) (lf 1056889)) (node (lf 14698373275) (lf 106115557138589) (lf 121510733455517) (lf 3522875)) (node (lf 32438747488267) (lf 14564335817) (lf 136904835915945) (lf 3244397)) (node (lf 62126769446957) (lf 44535523123217) (lf 1666395641519685682) (lf 2031736)))) (node (node (node (node (lf 9799024774) (lf 123156980039726) (lf 9799024774) (lf 9799024774)) (lf 132504104607889) (lf 132505178595473) (lf 8121131061)) (node (node (lf 44533509398543) (lf 131957099724906) (lf 44533509398543) (lf 44533509398543)) (lf 106115288719541) (lf 12691900403601495457864) (lf 3514795)) (node (lf 123158188490896) (lf 11806492703664705568816) (lf 12987084341976450662480) (lf 3342667)) (node (lf 1417261) (lf 120410416439435) (lf 130307900137643) (lf 3539321))) (node (node (node (lf 109962438189190) (lf 105565599039546) (lf 109962438189190) (lf 109962438189190)) (lf 102816619602099) (lf 63228026216531) (lf 13872528070710125068344)) (node (lf 14161191059) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 3162407)) (node (lf 127005338443943) (lf 56630151012359) (lf 57731273482279) (lf 3391835)) (node (lf 15906349229) (lf 15906480331) (lf 131957302051020) (lf 1179664))) (node (node (node (lf 13624369291) (lf 131954281152576) (lf 13624369291) (lf 13624369291)) (lf 93091568025198314593337364) (lf 7852433491) (lf 133056612221114)) (node (lf 10537361555) (lf 4094124085) (lf 53332555816989) (lf 3309875)) (node (lf 11879653543) (lf 1646665) (lf 62129454243881) (lf 3359079)) (node (lf 96768768688294) (lf 114912858267791) (lf 132506789224625) (lf 1425454))) (node (node (node (lf 9731956875) (lf 136353804124246) (lf 9731956875) (lf 9731956875)) (lf 11437260579116744491030) (lf 12617996333166656897046) (lf 8658034801)) (node (lf 10478164998020038606868) (lf 864795044787617948) (lf 1008927827197329612) (lf 3408193)) (node (lf 10994520702001000833034) (lf 8560262142083443769480) (lf 1117024664621465768) (lf 3457393)) (node (lf 62125695639569) (lf 62128917192781) (lf 16443662515) (lf 105563585773596)))) (node (node (node (node (lf 4764852231) (lf 133052584837166) (lf 4764852231) (lf 4764852231)) (lf 8855301943827497287824) (lf 132505178546321) (lf 136905641320629)) (node (node (lf 11879456911) (lf 136355548954736) (lf 11879456911) (lf 11879456911)) (lf 136901614297257) (lf 136904298930391) (lf 3277077)) (node (lf 1482921) (lf 12953526449) (lf 15101272273) (lf 3457359)) (node (lf 4094042157) (lf 1053955576194228362) (lf 1941613) (lf 3391869))) (node (node (node (lf 2885804043) (lf 123157785346106) (lf 2885804043) (lf 2885804043)) (lf 102816619585683) (lf 133605092925651) (lf 136904835801273)) (node (lf 945853788618653843) (lf 12685107379) (lf 14832853195) (lf 3244331)) (node (lf 127005875364007) (lf 118211393167559) (lf 1612345298024710182) (lf 3539291)) (node (lf 26941189316623) (lf 15906611405) (lf 1974385) (lf 102264245534736))) (node (node (node (lf 24740957921293) (lf 119860592590926) (lf 24740957921293) (lf 24740957921293)) (lf 12685090997) (lf 14564368595) (lf 1711438234930479196)) (node (lf 102814874558611) (lf 4362575917) (lf 6510321749) (lf 3473719)) (node (lf 12416589993) (lf 5973352521) (lf 66528037642281) (lf 3506535)) (node (lf 1450033) (lf 114363102478478) (lf 132506722107568) (lf 1687630))) (node (node (node (lf 11745239183) (lf 131956025983066) (lf 11745239183) (lf 11745239183)) (lf 12349530290) (lf 118761685926086) (lf 8657969217)) (node (lf 1269903) (lf 4362592303) (lf 6510338139) (lf 3522881)) (node (lf 96218878664843) (lf 58829979639883) (lf 1925227) (lf 3359091)) (node (lf 97318524526737) (lf 62127843385361) (lf 16309313747) (lf 123155772080156)))) (node (node (node (node (lf 9597689991) (lf 113261912113206) (lf 9597689991) (lf 9597689991)) (lf 63225610018867) (lf 8855446076609906966672) (lf 134706416484532)) (node (lf 1204243) (lf 1116998273120780468) (lf 1008925627905638600) (lf 3490077)) (node (lf 56628003282983) (lf 1679561) (lf 194620672491619) (lf 3342675)) (node (lf 90673421238059478307651596) (lf 6241755211) (lf 7315742765) (lf 3539325))) (node (node (node (lf 5033517067) (lf 133053390143546) (lf 5033517067) (lf 5033517067)) (lf 1089973376486105234) (lf 133605361377491) (lf 1121530463204868280)) (node (lf 98966516703378) (lf 12550824091) (lf 120410684874907) (lf 3359023)) (node (lf 1035923583082487942) (lf 118210990497927) (lf 127558852821190) (lf 3440993)) (node (lf 11142112670088899674126) (lf 43435743043599) (lf 62129454063665) (lf 119856431841296))) (node (node (node (lf 918820095555379338) (lf 131955220676686) (lf 918820095555379338) (lf 918820095555379338)) (lf 16443220149) (lf 16443449557) (lf 1056863)) (node (lf 12550627475) (lf 106115557187765) (lf 6241755165) (lf 3359035)) (node (lf 1400875) (lf 14027399367) (lf 136905372803303) (lf 3342697)) (node (lf 35737416622097) (lf 53331750412365) (lf 64329148555315) (lf 1884262))) (node (node (node (lf 13892706443) (lf 128657893703776) (lf 13892706443) (lf 13892706443)) (lf 1515577) (lf 1777753) (lf 3195139)) (node (lf 1843357) (lf 11732417495893935570990) (lf 6376087631) (lf 3227973)) (node (lf 102816082649227) (lf 12175256455500821782538) (lf 1630362445917470794) (lf 3342709)) (node (lf 132503030849705) (lf 123709085573325) (lf 1099011914909499570) (lf 133051376877596))))) (node (node (node (node (node (lf 1138823) (lf 113261375242286) (lf 1138823) (lf 1138823)) (lf 132503030833297) (lf 114912858284177) (lf 7852679253)) (node (node (lf 13892968591) (lf 131956831289446) (lf 13892968591) (lf 13892968591)) (lf 66524816023593) (lf 66526426882121) (lf 3350935)) (node (lf 15100780689) (lf 96718788228421268288241712) (lf 12986944728738600517712) (lf 3342663)) (node (lf 1053937981860438154) (lf 113813212455051) (lf 130307900334251) (lf 3449251))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 63225610002451) (lf 63227757764691) (lf 66527500640313)) (node (lf 5570453523) (lf 34638576115755) (lf 1794139) (lf 3260709)) (node (lf 10847144907794660253702) (lf 56630687899719) (lf 16242229475) (lf 3490135)) (node (lf 12685025453) (lf 7315628109) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 11476787339) (lf 123158187999296) (lf 11476787339) (lf 11476787339)) (lf 3825639445) (lf 1089990970819895442) (lf 1925339)) (node (lf 50031738724379) (lf 35738222026797) (lf 53332555817045) (lf 3522863)) (node (lf 3825606697) (lf 963883583378350214) (lf 1908841) (lf 3162467)) (node (lf 97318524477583) (lf 12322848423038629232654) (lf 132507057856721) (lf 133050571571216))) (node (node (node (lf 43431850270727) (lf 128657222615126) (lf 43431850270727) (lf 43431850270727)) (lf 11437260579666835947558) (lf 1761367) (lf 1056881)) (node (lf 8043618171440365453450) (lf 106115557073053) (lf 121510733389981) (lf 3162431)) (node (lf 58827831894059) (lf 15638077641) (lf 136905372803273) (lf 3375473)) (node (lf 62125695672337) (lf 62128917192783) (lf 1666395090623021106) (lf 95667980976156)))) (node (node (node (node (lf 2617319431) (lf 126455514972206) (lf 2617319431) (lf 2617319431)) (lf 7084346957107568115856) (lf 132506252353741) (lf 66528305913909)) (node (node (lf 10035389090457605750796) (lf 133056611369066) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 136901614297269) (lf 123709622509781) (lf 3547567)) (node (lf 434217) (lf 11806492703664571351088) (lf 12987084341976316444752) (lf 3359055)) (node (lf 3288703019) (lf 129206509461643) (lf 15772442795) (lf 3187075))) (node (node (node (lf 1138699) (lf 113262180548666) (lf 1138699) (lf 1138699)) (lf 100617462112403) (lf 50033618214931) (lf 13872528070709319761976)) (node (lf 12013756563) (lf 11584834534455803985946) (lf 12765570287955624935450) (lf 3211559)) (node (lf 100616656707719) (lf 56630687883271) (lf 1612345848116297798) (lf 3440987)) (node (lf 8707709976289488486540) (lf 13758980237) (lf 131957302050988) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 133053792796736) (lf 13624500363) (lf 13624500363)) (lf 12416622771) (lf 6241853525) (lf 7852630109)) (node (lf 10537361547) (lf 4094124077) (lf 6241869909) (lf 3391797)) (node (lf 12416524455) (lf 5436416071) (lf 66527500755017) (lf 3408231)) (node (lf 96768768688270) (lf 113813078204559) (lf 132506990739664) (lf 1490998))) (node (node (node (lf 96216999387275) (lf 123159932829786) (lf 96216999387275) (lf 96216999387275)) (lf 101717107957927) (lf 12617996333166656798742) (lf 8658034785)) (node (lf 10478164998020038606860) (lf 851282596235411612) (lf 1008927827197329564) (lf 3440961)) (node (lf 10994736874783114616842) (lf 1663051) (lf 1080992019110232232) (lf 3482023)) (node (lf 62126769446929) (lf 62127843418129) (lf 134706483716307) (lf 113260167282716)))) (node (node (node (node (lf 2617434119) (lf 136351119769646) (lf 2617434119) (lf 2617434119)) (lf 8855301943827363070096) (lf 132506252353681) (lf 136905641074869)) (node (node (lf 14026940559) (lf 136355683172466) (lf 14026940559) (lf 14026940559)) (lf 136902151184565) (lf 136903762043081) (lf 3162395)) (node (lf 1482925) (lf 106115490054320) (lf 123709823844560) (lf 3490127)) (node (lf 3288702989) (lf 1053962173263995018) (lf 7584194667) (lf 3416479))) (node (node (node (lf 5033287691) (lf 126456320278586) (lf 5033287691) (lf 5033287691)) (lf 133603213631667) (lf 118211795902611) (lf 136905574121688)) (node (lf 46732801122323) (lf 12685107371) (lf 121510733373595) (lf 3309867)) (node (lf 127005338427527) (lf 127007486189767) (lf 128108608643239) (lf 3318163)) (node (lf 34637770743847) (lf 8707854109071898132620) (lf 62129722695761) (lf 105562780467216))) (node (node (node (lf 42333143965709) (lf 123159127523406) (lf 42333143965709) (lf 42333143965709)) (lf 12416622741) (lf 14832804051) (lf 1711438234930479164)) (node (lf 120407060603027) (lf 4362575901) (lf 6510321741) (lf 3522871)) (node (lf 15637815465) (lf 7047094345) (lf 13282160193960348811304) (lf 3539303)) (node (lf 35737416622125) (lf 114363102445710) (lf 1085497268139327664) (lf 1753174))) (node (node (node (lf 13892722831) (lf 133055537627226) (lf 13892722831) (lf 13892722831)) (lf 101167352135846) (lf 14497276114) (lf 8657838145)) (node (lf 1261710) (lf 4228341815) (lf 6510338135) (lf 3547567)) (node (lf 129204361732267) (lf 50033081278475) (lf 59930565173323) (lf 3391859)) (node (lf 132503030849709) (lf 62128917192721) (lf 16309313715) (lf 126454307012636)))) (node (node (node (node (lf 11208302727) (lf 119858981978166) (lf 11208302727) (lf 11208302727)) (lf 32439150206995) (lf 8855446076609906933904) (lf 136355885252788)) (node (lf 5570207763) (lf 1116994424628740264) (lf 1117015867454570708) (lf 3522845)) (node (lf 56628540153895) (lf 1745097) (lf 194621209362531) (lf 3359063)) (node (lf 11879686315) (lf 7315497035) (lf 7584194637) (lf 3359103))) (node (node (node (lf 9597722763) (lf 136351925076026) (lf 9597722763) (lf 9597722763)) (lf 1482805) (lf 120410953375891) (lf 136904768684216)) (node (lf 116560313417877) (lf 12550758555) (lf 14698569883) (lf 3408175)) (node (lf 1035927981128999046) (lf 127008023109831) (lf 127558852821158) (lf 3473761)) (node (lf 11142112670088899641358) (lf 12322848423588720623686) (lf 13577380161132188991568) (lf 123154966773776))) (node (node (node (lf 918828891648401546) (lf 133054732320846) (lf 918828891648401546) (lf 918828891648401546)) (lf 9002857885867424759956) (lf 14564368533) (lf 1056831)) (node (lf 14698111123) (lf 106115557187757) (lf 123709890978005) (lf 3391803)) (node (lf 32438747504683) (lf 14564270279) (lf 132506789404873) (lf 3359083)) (node (lf 62126769446959) (lf 62127843434573) (lf 64329148424243) (lf 1917034))) (node (node (node (lf 113811198697611) (lf 131956428636256) (lf 113811198697611) (lf 113811198697611)) (lf 35737953558581) (lf 53332287348821) (lf 3227907)) (node (lf 1581201) (lf 1581121) (lf 6376054863) (lf 3293509)) (node (lf 129205167055019) (lf 12175328513094859710474) (lf 1630362445917470762) (lf 3252619)) (node (lf 106114751783057) (lf 132505178595533) (lf 2007157) (lf 136349911810076))))) (node (node (node (node (node (lf 1204359) (lf 117659421818926) (lf 1204359) (lf 1204359)) (lf 132504104607913) (lf 132506252353743) (lf 7852679221)) (node (node (lf 7600842263877932630150) (lf 133056342933606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11511056563710617616424) (lf 66526963769429) (lf 3449251)) (node (lf 15101075613) (lf 11806492703664705601592) (lf 12987084341976450695256) (lf 3162443)) (node (lf 1053944578930204810) (lf 120410282221707) (lf 15906726091) (lf 3473785))) (node (node (node (lf 891803995215036551) (lf 133053121708086) (lf 891803995215036551) (lf 891803995215036551)) (lf 11289668611578937106450) (lf 63228026200147) (lf 13872528070710125199448)) (node (lf 10403094675) (lf 32439015923739) (lf 51133398278219) (lf 3309861)) (node (lf 10847144912192706764806) (lf 56630687948871) (lf 16242262243) (lf 3211609)) (node (lf 11879686285) (lf 14027432139) (lf 130307900154029) (lf 3506559))) (node (node (node (lf 13624270987) (lf 126456722931776) (lf 13624270987) (lf 13624270987)) (lf 7852204085) (lf 1744981) (lf 1925307)) (node (lf 10404224881745549475850) (lf 35738222026781) (lf 53332555817037) (lf 3211569)) (node (lf 7046832169) (lf 1035941177416278150) (lf 66528037642343) (lf 3309923)) (node (lf 96218744414351) (lf 114912858300615) (lf 132507057856689) (lf 136349106503696))) (node (node (node (lf 43433863553039) (lf 131955757547606) (lf 43433863553039) (lf 43433863553039)) (lf 11437260579666835947542) (lf 48934106488855) (lf 1056865)) (node (lf 1286173) (lf 864795044787683500) (lf 123709890928797) (lf 3350935)) (node (lf 58827026554891) (lf 15638143177) (lf 136905372803241) (lf 3408241)) (node (lf 35737416572945) (lf 53331750412305) (lf 16443662563) (lf 100066027552796)))) (node (node (node (node (lf 1543626759) (lf 128654538260526) (lf 1543626759) (lf 1543626759)) (lf 8855234388183685070992) (lf 132505178579089) (lf 13724918087124272185396)) (node (node (lf 10035389090457605750792) (lf 136355146301546) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106115288719529) (lf 136903762043093) (lf 3383707)) (node (lf 160532187676712) (lf 12953559225) (lf 15101305049) (lf 3408207)) (node (lf 4094009387) (lf 1053962173398221003) (lf 15772246187) (lf 3219847))) (node (node (node (lf 2885787659) (lf 117660227125306) (lf 2885787659) (lf 2885787659)) (lf 133602945179827) (lf 12470404365078758055954) (lf 136905641238713)) (node (lf 14161240211) (lf 11584834533905444192282) (lf 12765570287405265141786) (lf 3309863)) (node (lf 127005875314855) (lf 12027664488512367419398) (lf 1612345848116297766) (lf 3473755)) (node (lf 1433647) (lf 14832771277) (lf 130307833036972) (lf 95667175669776))) (node (node (node (lf 7453250302387237781643) (lf 136352327729216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685058227) (lf 5973385237) (lf 7852630077)) (node (lf 12550643867) (lf 4094124061) (lf 6241869901) (lf 3408183)) (node (lf 11342766217) (lf 5973286983) (lf 66527500754985) (lf 3424615)) (node (lf 96768768655502) (lf 114363102478534) (lf 132506990739632) (lf 1523770))) (node (node (node (lf 9731956871) (lf 126458467762266) (lf 9731956871) (lf 9731956871)) (lf 101167352135846) (lf 12617996332616565440534) (lf 8658034753)) (node (lf 14832345243) (lf 4362592315) (lf 1008927827197264028) (lf 3473729)) (node (lf 10994736881380184383498) (lf 50033081294923) (lf 1117020816129196200) (lf 3506545)) (node (lf 91882494582086001678942224) (lf 62128917192777) (lf 134706483716275) (lf 117658213859356)))) (node (node (node (node (lf 4764917767) (lf 102266795671606) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 8265082710607389065360) (lf 136355885498580)) (node (lf 14027202705) (lf 136902151184553) (lf 136904298930389) (lf 3244315)) (node (lf 12081004712) (lf 630857) (lf 1859683) (lf 3244369)) (node (lf 7315267629) (lf 1679437) (lf 62129722712141) (lf 3441021))) (node (node (node (lf 2885902347) (lf 128655343566906) (lf 2885902347) (lf 2885902347)) (lf 133602945163411) (lf 120410819158163) (lf 136905574121656)) (node (lf 1243039680132456466) (lf 102816351084699) (lf 14832853147) (lf 3326251)) (node (lf 127005875298439) (lf 113812943986823) (lf 128108608413863) (lf 3375457)) (node (lf 11142112670088899674150) (lf 1695823) (lf 62129722695729) (lf 113259361976336))) (node (node (node (lf 95118293049483) (lf 126457662455886) (lf 95118293049483) (lf 95118293049483)) (lf 16443187381) (lf 16443416787) (lf 1711438234930348092)) (node (lf 102814874558603) (lf 4094074909) (lf 6510321693) (lf 3211577)) (node (lf 12416524425) (lf 7047159881) (lf 13282196222757367775272) (lf 3211625)) (node (lf 26941189365777) (lf 113813011087502) (lf 1990771) (lf 1785946))) (node (node (node (lf 113811198713999) (lf 136354072559706) (lf 113811198713999) (lf 113811198713999)) (lf 12349530278) (lf 14497276102) (lf 3162371)) (node (lf 1286289) (lf 4228341807) (lf 6510338127) (lf 3178821)) (node (lf 102815948431499) (lf 58829174300683) (lf 59930564976683) (lf 3424627)) (node (lf 106114751783081) (lf 101553310987325458780586000) (lf 16309182643) (lf 128653330300956)))) (node (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (lf 63225878454323) (lf 8855446076609772716176) (lf 2039929)) (node (lf 1812127763) (lf 1116998273120780456) (lf 1117012018962530504) (lf 3178789)) (node (lf 56628540203047) (lf 1745101) (lf 194621209395299) (lf 3408215)) (node (lf 12684992683) (lf 6241787981) (lf 7584194605) (lf 3383707))) (node (node (node (lf 10403029131) (lf 113262583201856) (lf 10403029131) (lf 10403029131)) (lf 3825639475) (lf 133605092909203) (lf 1990891)) (node (lf 47832446984211) (lf 846779546229620890) (lf 14698504347) (lf 3440943)) (node (lf 1035927981531652230) (lf 118211393151111) (lf 1044962122311188646) (lf 3490145)) (node (lf 11142112669538808283150) (lf 12322785372643846045710) (lf 13577380161132188991536) (lf 126453501706256))) (node (node (node (lf 918828892453707914) (lf 136353267253326) (lf 918828892453707914) (lf 918828892453707914)) (lf 1499191) (lf 16443482325) (lf 778303)) (node (lf 12550627467) (lf 103916399665309) (lf 123709890977997) (lf 3473723)) (node (lf 58827026571307) (lf 15638012103) (lf 132506789404841) (lf 3391851)) (node (lf 62125695688721) (lf 53331750412361) (lf 1666395641519816786) (lf 1966192))) (node (node (node (lf 11745222791) (lf 133055940280416) (lf 11745222791) (lf 11745222791)) (lf 35737953558569) (lf 66526426882133) (lf 3285391)) (node (lf 1843345) (lf 35738356260921) (lf 1843297) (lf 3342661)) (node (lf 129204361715851) (lf 12175328519691929477130) (lf 1630362445917274154) (lf 3375481)) (node (lf 132504104607919) (lf 114912858316945) (lf 8121131123) (lf 100067235512366))))) (node (node (node (node (node (lf 1204363) (lf 119858445107246) (lf 1204363) (lf 1204363)) (lf 132503030800529) (lf 123709085573265) (lf 8121131093)) (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 11511308765289750364200) (lf 66526963769417) (lf 3482023)) (node (lf 15101075601) (lf 11806492703664705601584) (lf 12987084341976450695248) (lf 3244363)) (node (lf 1053944579064422538) (lf 129207314800843) (lf 15906726059) (lf 3506553))) (node (node (node (lf 92368641532038) (lf 136351656640566) (lf 92368641532038) (lf 92368641532038)) (lf 11289920813158069854226) (lf 63227623530515) (lf 13872528070710125199416)) (node (lf 12013707411) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 3326245)) (node (lf 100617059377319) (lf 47834057990151) (lf 1892455) (lf 3359067)) (node (lf 15906250925) (lf 14832738507) (lf 132507057627309) (lf 3539327))) (node (node (node (lf 11476885643) (lf 128655746220096) (lf 11476885643) (lf 11476885643)) (lf 7852171285) (lf 6241820755) (lf 1794235)) (node (lf 10404368996933625331722) (lf 4362575931) (lf 6510321755) (lf 3162419)) (node (lf 7046897705) (lf 1035945575462789254) (lf 62129454243913) (lf 3342691)) (node (lf 792729753094504590) (lf 114912858300559) (lf 132507057660081) (lf 1277980))) (node (node (node (lf 43433863536651) (lf 133055269191766) (lf 43433863536651) (lf 43433863536651)) (lf 11437260579666835849238) (lf 12617996333166656897094) (lf 1056833)) (node (lf 51131384569883) (lf 864795044787683484) (lf 123709890863261) (lf 3375425)) (node (lf 58827831861259) (lf 15638012041) (lf 1117024664621465800) (lf 3441009)) (node (lf 62126769446953) (lf 62127843434513) (lf 16443662547) (lf 102265050841116)))) (node (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (lf 8855301943827497320592) (lf 132506252353737) (lf 136905641320661)) (node (node (lf 9731956873) (lf 133057014022256) (lf 9731956873) (lf 9731956873)) (lf 136902151184567) (lf 123709622509769) (lf 3490065)) (node (lf 1417385) (lf 12953559217) (lf 15101305041) (lf 3440975)) (node (lf 7315234859) (lf 981897982156300426) (lf 1062978719843958954) (lf 3375485))) (node (node (node (lf 1812062219) (lf 119859250413626) (lf 1812062219) (lf 1812062219)) (lf 102816485367955) (lf 120410953392339) (lf 136905641107641)) (node (lf 14161436819) (lf 103916399648939) (lf 121510733439131) (lf 3162411)) (node (lf 100617059360903) (lf 12027736546106405347334) (lf 1612345848116068390) (lf 3490139)) (node (lf 26941189349415) (lf 15906513101) (lf 131957301805228) (lf 100065222246416))) (node (node (node (lf 1155085) (lf 117661569302606) (lf 1155085) (lf 1155085)) (lf 16443154611) (lf 7852499029) (lf 7315628093)) (node (lf 14698127515) (lf 4362575925) (lf 6241869853) (lf 3424567)) (node (lf 15637749927) (lf 7047028807) (lf 66528037642313) (lf 3457383)) (node (lf 96218677297294) (lf 936862535504150670) (lf 132506990543024) (lf 1572928))) (node (node (node (lf 113809185431687) (lf 128657491050586) (lf 113809185431687) (lf 113809185431687)) (lf 101167352135846) (lf 119311441748167) (lf 8657969249)) (node (lf 8117414155484147122316) (lf 4362592311) (lf 995415378645057692) (lf 3506497)) (node (lf 102816082665643) (lf 58829174317131) (lf 1117024664621220008) (lf 3539313)) (node (lf 106114751783085) (lf 53331750363153) (lf 134706483585203) (lf 119857237147676)))) (node (node (node (node (lf 4765048839) (lf 105565330604086) (lf 4765048839) (lf 4765048839)) (lf 32439284441139) (lf 8855378520966094717072) (lf 136355885498548)) (node (lf 7674638247921714299016) (lf 864792845495992488) (lf 136904298930377) (lf 3293467)) (node (lf 1368103) (lf 178126521466952) (lf 63229100089443) (lf 3162451)) (node (lf 7315365933) (lf 5436448843) (lf 7315742797) (lf 3506557))) (node (node (node (lf 5033385995) (lf 131953878499386) (lf 5033385995) (lf 5033385995)) (lf 1089971177462849682) (lf 133604958691475) (lf 136905573990584)) (node (lf 99516339626131) (lf 12550824107) (lf 14698569931) (lf 3391789)) (node (lf 819750800968704134) (lf 127008023060679) (lf 127008828350631) (lf 3408225)) (node (lf 11142049619144025096206) (lf 44535523139655) (lf 62129722499121) (lf 117657408552976))) (node (node (node (lf 774704907479523466) (lf 128656685744206) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685058197) (lf 14832836821) (lf 1711438234393477180)) (node (lf 120407060603019) (lf 4094009373) (lf 6241820701) (lf 3326265)) (node (lf 15637881001) (lf 5973286921) (lf 13282196226605859799080) (lf 3309929)) (node (lf 35737416622121) (lf 1712209) (lf 64329148555347) (lf 1835104))) (node (node (node (lf 11745222795) (lf 126458870415456) (lf 11745222795) (lf 11745222795)) (lf 12282380454) (lf 14430126278) (lf 3187075)) (node (lf 1581213) (lf 4228309039) (lf 6376087639) (lf 3195205)) (node (lf 129205167038635) (lf 58829979607051) (lf 58830516477995) (lf 3309941)) (node (lf 97318524493969) (lf 101553901283135817486237712) (lf 133605898215603) (lf 131951865233436)))) (node (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 32439284424723) (lf 1728595) (lf 66528306077785)) (node (lf 3422773267) (lf 1116998273120764072) (lf 1117015867454570696) (lf 3195173)) (node (lf 56628003266567) (lf 14228750536) (lf 133606435250403) (lf 3424599)) (node (lf 11611234445) (lf 7315529805) (lf 13429734148749316948012) (lf 3408255))) (node (node (node (lf 11476770955) (lf 117660629778496) (lf 11476770955) (lf 11476770955)) (lf 4094074931) (lf 1089990970954121427) (lf 1990875)) (node (lf 47832446984199) (lf 1548349) (lf 990912328639266970) (lf 3457327)) (node (lf 3288670247) (lf 127007486173319) (lf 127558852591782) (lf 3514795)) (node (lf 97318524510375) (lf 12322848423588720623630) (lf 13577380161132188794928) (lf 128652524994576))) (node (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (lf 34638441930803) (lf 16443416725) (lf 210015311609918)) (node (lf 14698111115) (lf 103916399599773) (lf 123709890977949) (lf 3506491)) (node (lf 58827831877675) (lf 13490512009) (lf 136904835915977) (lf 3457387)) (node (lf 35737416605713) (lf 62127843434569) (lf 1666395641519816754) (lf 1982578))) (node (node (node (lf 13892706439) (lf 136354475212896) (lf 13892706439) (lf 13892706439)) (lf 66524816023607) (lf 53332287348809) (lf 3293443)) (node (lf 1843393) (lf 35738222010417) (lf 53332555800657) (lf 3162439)) (node (lf 837765199746654346) (lf 120410416455883) (lf 1630361895557480490) (lf 3408249)) (node (lf 132503030849681) (lf 123709085573321) (lf 66528306159701) (lf 102266258800686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22563dd81dd1011 0x225e0ee81eb1001 0x225c3d681db0f65 0xf8c27a83ba912f) (w 0x226e1b0831e9133 0x22761ea835907a1 0x1d2244fc3210a55 0x1e0c35e48a18f3a)) (q (w 0x21dc2a2887e9147 0x229e2a287d8914b 0x1bc2454c79d0dcd 0x1e0c3c046f18d16) (w 0x1d9a456c6eb1157 0xc22457c7810f06 0xd8425048b183d6 0x22d628f85389167))) (q (q (w 0x1ff245bc79d0d71 0x1ce245cc2f105de 0x14243c0c7810f06 0x151431248bb8c52) (w 0x1a343cd865e917b 0x23063ce877c917f 0x1cd4461c79d0f35 0x231e28488c58cbe)) (q (w 0x1b62464c8a10ef9 0xfcc3de46d98f3a 0x1a1c3a748cb9106 0x22466c5310e9f) (w 0x230c3be48cf846a 0x22f4468c65f1187 0x1ae645486b891a7 0x15ba46ac27904e1)))) (q (q (q (w 0xe9444d48d7829e 0x1d8a46dc3d311b3 0x237e3cd88dd8f3a 0xc7a470c3190725) (w 0x1e1a201c3fd0806 0x1cfc34748e38d12 0x73a472c76d0d1f 0x4740da48e782f6)) (q (w 0x23ae45b876291d3 0x76c18448ed836a 0x23c63d2865e91df 0x4ea479c32107a5) (w 0x23d60e581cf0292 0x205247bc2f51001 0x217a47cc2ed05de 0xf5247dc4f109e6))) (q (q (w 0x58c0dc48db91b6 0xbc417687fe91fb 0x142424087d291ff 0x240e31185c09203) (w 0x1cd43b183090a12 0x1e2c36349058dce 0x434113869d0d8f 0xd7429a856c920f)) (q (w 0x242e16383029213 0x173230dc2550c35 0xa2486c5d1075e 0xd8423a401b8036) (w 0x23743a4490f86b2 0x151429785bb0e93 0x16f2488c6610b26 0x164c2a2862b115e))))) (q (q (q (q (w 0xfec18f49138cc2 0x1b9a48ac359068a 0x1a8c08649178db2 0x236233ec6910cfa) (w 0x1dec37c469188a2 0x2366098853a8d47 0x1cda48cc1790011 0x206248dc7910f26)) (q (w 0x1e3a48ec7fd0106 0xbb4183468d8d1a 0x248639f873c923f 0x249628389238dde) (w 0x1c4a388c76b0e21 0x1a1436747138e7e 0x1e443c986e88d0b 0x22494c307124f))) (q (q (w 0x22069c0d301ae 0x1c9a06bc0d101aa 0x24ae39a87278f3a 0x1b6a496c6890dbd) (w 0x24b4397492f8f26 0x35c069882e925b 0x35e393878e81a7 0x24c606480cb0011)) (q (w 0x1bf205ac67d0169 0x19f635383170d06 0xf32499c3ff063d 0x137449949358676) (w 0x24de21d80089267 0x11c23d0c7a10cbd 0x20c42849398872 0x13ec42f493b900e)))) (q (q (q (w 0x1a1c35f493d89f2 0x250637681bb127f 0x250e004807910a5 0x20224a2c0790011) (w 0xc7a4a3c8530106 0x252e41e894987f2 0x253606d80df0011 0x18a2471c8e30c51)) (q (w 0x1e0c38f494f915a 0x1c6e3ce871a8e3f 0x197c35f876b0f45 0x1b0a4a8c1bb0d7f) (w 0x238c39146c38d16 0x254e38f870e91c7 0x1cd24aac13104ed 0x1e4c3c849578e36))) (q (q (w 0x210c13f887e92b3 0x1e3434f495b903a 0x141a4aec10d0daa 0xc7a344c6890e7a) (w 0x7bc08a495f89b6 0x258e04181ca92c3 0x1a9a4b2c6f5062d 0x1bf4341c10d0d06)) (q (w 0x2582353c3170486 0x1a7c086496183ea 0x248e49183068d3f 0x259e41884f31059) (w 0x224b4c43b08e5 0x25b606e896b81b2 0x3744b7c07701e5 0x25ce4a2883c92e3)))))) (q (q (q (q (q (w 0x20c4bac2f71001 0x24724bbc83d102e 0x24764bb82f105de 0x25de42182ef1039) (w 0x224bcc08301e5 0x7f4189497b8156 0x25fe31f87de92fb 0x142a4c0c1fd0fb9)) (q (w 0xe2400449839236 0x261e27a87d0930b 0x224c4c0470011 0x20c3e8498b8462) (w 0x263e06d8008931b 0x1c2a4c8c4f30a0d 0x265639a89938f3a 0x1e4c39449978782))) (q (q (w 0x21fa38ec71d0e53 0x14fa4ccc6650cc2 0x1b3a4cdc1290aba 0x198c3ee46cf9146) (w 0x24260a789089147 0x203c40689111015 0x1e0c38749119026 0x267e09881ce933b)) (q (w 0x2686442842910d9 0x197c18388a90f35 0x1fca454c2d30f37 0x212a4d1c833058a) (w 0x1f8a4d2c8410852 0xb4c3fa49a785a6 0x173c0d081c89353 0x26924d5c40503e6)))) (q (q (q (w 0x14ba4d6c6430c7a 0x257414349af8a8a 0x26c628b887892bb 0x17424d9c1790395) (w 0x16942c749b5922a 0x26de21984728b4b 0x173c2e683630ad9 0x93c2f482389373)) (q (w 0x49c0fa81cc9377 0x1e9639f87a4937b 0x26fe1b083650ba1 0xf541b083a50839) (w 0x1a1c3b449c187a6 0x201424088129387 0x1fc4267886a938b 0x10042ad8368938f))) (q (q (w 0x272e1d785ae9393 0x107618d831d0839 0x1df44e6c79d0eb5 0x16ec457862a939f) (w 0xcfc1e949d1914a 0xb340b182aa93a7 0xa74088829893ab 0x43c089829a8533)) (q (w 0x275e0ec8308853b 0x19640ec89410611 0x1e0c3ba49418cba 0x27661d283928eeb) (w 0x1d6a4edc3d307aa 0x1e743b8475b91ba 0x27762c885cc8f3b 0x17344efc3af0b59))))) (q (q (q (q (w 0x15b42e849e18ba2 0x16b418c83af13c7 0x54410549e59372 0x27a6493830493cf) (w 0x27ae40d811d10d9 0x1d8a4f6c11d1281 0x1a343b849ef8f3a 0xb342ef86550d1b)) (q (w 0x25123b8c6590442 0x1df431549f180fe 0x16fc3ad857c93e7 0x27d62e788888eb7) (w 0x19444fbc9590efd 0x27ee0cd811493f3 0xc144fec9170551 0x28060a8811493ff))) (q (q (w 0x58c0de86cf04c5 0x19d2367c65d0442 0x434e8a038f16 0x5740b28a05821a) (w 0x20ac03987b0940f 0x1dce3c987729413 0x1df2505c0830f91 0x173a506c5df0f3a)) (q (w 0x58c0de4a0f83a2 0x6e435c83069423 0x19640ec82c71427 0x8541364a158cba) (w 0x19dc33a8000942f 0x19de1ac83468ceb 0x1d9250cc92f0e95 0x17f42f0476592b2)))) (q (q (q (w 0x19de33b83d09437 0x287e1c48a1d87aa 0x1aea510c19b0309 0x73236dc6db0f26) (w 0x1f82511c1cf1442 0x245c1554a2584fe 0x8141758312944f 0x28ae08781111453)) (q (w 0x28b641d81631025 0x1f5a517c1630f99 0x13c43ea4987930e 0xc7a519c7d71463) (w 0x4740de4a358802 0x1a2e34586e0946f 0x1952370c5910cad 0xb3432a4a398bfa))) (q (q (w 0x14c251dc65909aa 0x1b643c74a3d823a 0x29061c383d4947f 0x18aa521c27f0611) (w 0x7742e04a458f02 0x15143154a4787e6 0x237646e870a9493 0x27fa343c6870dd9)) (q (w 0x27fe32e8659058a 0x422343c6870ed1 0x8844ff4769819a 0x292e0a4813893ff) (w 0x178a526c07d0011 0x197451b4a4f93de 0x29463b5875e946f 0x68c0e546dd8dba))))))) (q (q (q (q (q (q (w 0x5240e54a53833a 0x295e11082a894ab 0x1d7252cc1630af9 0x296e366875d8f26) (w 0x1b7615586dd0af5 0xc4a52ec4550881 0x10041e94a5f851a 0x298e127823694c3)) (q (w 0x6e2532c68b054d 0x13c441848eb91d6 0x13c44364a67905e 0x13c44374a6990ee) (w 0x1e2c38b4a6b90f2 0xc5c21686f50e2f 0x1c163c5870494db 0x24ca4c7c98f10e9))) (q (q (w 0x1014289493389b6 0x197432c88b094df 0x203c0ec87c09163 0x29ce0d681db14e3) (w 0x2922538c89714e1 0x164c32b4a498cb2 0x29de07f87ce94eb 0x2ea53cc21504e1)) (q (w 0x29ee058825308b6 0x11cc198848b063d 0xd6c1a24a7d88ee 0x2a0623b847314ff) (w 0x11d2541c0ad0011 0x2a1e2478a858662 0x114c28983c508e9 0x2a1c53e831f08a2)))) (q (q (q (w 0x2a2e2c985be9513 0x9c23c1c7830e99 0xcec1ea4a8d8472 0x20f41ff894a951f) (w 0x2a4626e831e9297 0x11da549c2cd0fd1 0x115c18f4a958046 0x2a6604183d0952f)) (q (w 0x2a6e00f8023079d 0x25ca54ec3310799 0x1c2a4b9c83d00fe 0xdfc18f470b9182) (w 0x2a7e08982129183 0x15b2348c69108e9 0x2a862e585cf02a6 0xc7a551c459063d))) (q (q (w 0x11da552c48b091e 0x125c18f4aa7867a 0x2aae087829e9553 0xc7a556c1631051) (w 0x95430c4aaf88a6 0x2a42558c6330c76 0x43c1074ab389b6 0x197436e420f8422)) (q (w 0x211428b88468423 0x9e42a1863a8dbb 0x18dc0ab856a956b 0x54c31d4ab78c66) (w 0x73c0b8821302a2 0x5f40e74ab9839a 0x2af6528857c9577 0xf524a4c3ff1291))))) (q (q (q (q (w 0x10141e64abf8106 0x2b0e0a581389583 0x2b1e13b8ac584e2 0x2b263e884f90fa9) (w 0xc5c0008a030de9 0x217427c88749407 0x2b36207831e9597 0x9da108c1630421)) (q (w 0x13dc4274acf8466 0x9ba49ec93d10a2 0x13dc3ea4ad184f2 0x9e42a1863495a7) (w 0x1f4427d87d295ab 0x19f633e810c95af 0x2b6642b84fb10c5 0x2b6e3db84fb0f69))) (q (q (w 0x2b7643284fb10b1 0x195a56fcad30fa5 0x2b8632c8593099e 0x13b2491c9230a09) (w 0x1422275c4eb063a 0x1cfc3b644ed87e6 0x10400f80088edb 0x27f64fe891e95c7)) (q (w 0x18da572c3870799 0x148a573c63302ae 0xa244b04ae98a6e 0x2bb6115827095d7) (w 0x230e32f88c30c51 0x23142824aef8bfa 0x2bce394879e95e3 0x131c57ac65f094e)))) (q (q (q (w 0x280a57bc4f10cca 0x14fa1b6c36d06e6 0x11ca1b9c36306b2 0x6a408a4af98922) (w 0x199c169830495f7 0x19b44a7830495fb 0x2bfe1d885ac929f 0xa962bf82a50bc5)) (q (w 0xa2580c5930af1 0x760aa801d06be 0x1c52014c5590ba1 0xd7e1fa83170d46) (w 0x7441fac5430ba1 0x2aa624a8aa88d47 0x2bfa566c40b1599 0x2c0e2e885cb034e))) (q (q (w 0x129c3af876b0e59 0x4523afc3710afe 0x169c18f476b82e2 0x110a582c9bf0b9a) (w 0x11da583c6430c7a 0x131c2554b098676 0x295652a81ce9617 0x2c36024804107a1)) (q (w 0x2c3e254892b0a09 0xdec34086e50e11 0x1db439e4b118002 0x1e3439284888e7b) (w 0x3ca244c3170dee 0xfb42dd4725929a 0x26541dd476d8a8e 0x168c08a4b138a12)))))) (q (q (q (q (q (w 0x2c5e14a8114962b 0x14ea58cc3e30b75 0x142258dc12d0aba 0x1e943914b1d87ba) (w 0x1e7c32f47a58cbe 0x2c8626a8af0963f 0x1e7a591c4c715e1 0x1e4632f87910f26)) (q (w 0x1bf418b479f8ca2 0x2c963c786528dfb 0x18ca593c9270cad 0x1d2429545c38b86) (w 0x1cfc39147498b76 0x2ca634587a68e47 0x1b4a595c65f055a 0x841e646d38de6))) (q (q (w 0xb341544b2d87a2 0x2cc62028b2c965f 0x2cce1e68b2d068d 0x144a59ac491156d) (w 0x24ac2834b378922 0xec41d785129673 0x237e46f865e9677 0xc5c3a1878b0de9)) (q (w 0x151429546f58a3a 0x2cfe0a88274967b 0x158429d814b0c75 0x2d0e12581149683) (w 0x15845a2c12d0a75 0x1be637c8316968f 0x14e429d80230685 0x2d2e19f85409693)))) (q (q (q (w 0x235e29c88d70a81 0xf4a5a6c5590c65 0x1cd42834b4f803e 0x2d4e1c08b3296a3) (w 0x19525aac14f0ad5 0xcc1be4b578bf6 0x11ac4ab850086fb 0x2d6e250847296b3)) (q (w 0x183237dc6fb062d 0x265428347778eee 0x10841b64b5d877e 0x265c284442b8856) (w 0x1cbe39f872e932f 0x2d0a594cb290cbd 0x2ca41544b438336 0x1d364ce874c9653))) (q (q (w 0x4524cec2010229 0x12a25afc2070406 0xeea579c65f15e6 0xc9444c4b61864a) (w 0x2d8e19d84709133 0x14b25b2c5590b95 0xc841e04b67822e 0x2dae147863696d3)) (q (w 0x29c200dc14d0035 0x19a445e414d85f6 0x272619989c8917b 0x2c2a538c0771575) (w 0xbb44854abb89e2 0x13b633784ec9217 0x248a47dc8fb1201 0x13d458949018ce6))))) (q (q (q (q (w 0x2c2e2788b229247 0x2c3a589c4f316b1 0x199c4544b0f89e2 0x241633689049153) (w 0x142a55cc0771571 0x19fc0004b5987e6 0x1a0634080008cff 0x233cc6790001)) (q (w 0x1a7408640018cf6 0x1a76350810c8cf7 0x662086c6a50219 0x1b2c12441998d6e) (w 0xbe637182f88493 0x197a18bc6f7062d 0x1e8c32f46a18f4e 0x6663c981988cbf))) (q (q (w 0x1a62124c7930491 0x1bcc34d46998e7e 0x1a963c587428d37 0x1a4a35bc78b0dfd) (w 0x1e2c35446938f16 0x1abe3c586ae8d53 0x19e217cc78b05f1 0x1e3434f46798f1a)) (q (w 0xc5e3c683168d3f 0x1a72000c77b0001 0x1dec37c469d8ef6 0x1a5e39986968d97) (w 0x1bea33fc7330cfd 0x1b9435a46e38e66 0x1b5e37286d68d6b 0x242a340c6e50d01)))) (q (q (q (w 0xbd44ea46e58cce 0x1bde33588fa8de7 0x1b8a37cc6651615 0xf3237dc48308fa) (w 0xdc45b046ff8642 0x1cfe394870c8e67 0x16b40d3810f13c5 0x2cba3bdcaa10e87)) (q (w 0xbfc313478b8186 0x25643be85bd0ca6 0x197c58f88bf1386 0x1e4e16283048f1b) (w 0x19f23d1c3b10b9d 0x153433e47a786a2 0x1456348fb8a96 0x275645f86e69217))) (q (q (w 0x2cca4f1c8df0b7d 0x254c1e14b0b86fe 0x2d860228392965f 0x16b25b6c3d3079a) (w 0x2dbe2e585d1034e 0x225b8c2d10d05 0x35c2554b7381ba 0x133c061865716eb)) (q (w 0x183c5a64b77859a 0x2dee3948b1e96f3 0xc1a5bec9c30b7d 0x10c0c14b27964e) (w 0x2e064ea830896ff 0x2e0e18488ad0c55 0x173c2e581d10a86 0x2e1e00280e2970b)))))))) (q (q (q (q (q (q (q (w 0x9c25c4c15f0cf9 0x2e361478b8b846a 0x2c9a5c7c21511a9 0x172c2e8859103a2) (w 0x164c4f14b278ab2 0x2e4621e847693c7 0x2de25c9c34108ed 0xca41e04b95892a)) (q (w 0x1cfc253432980c6 0x2e5e4ac874a8e7f 0x19525ccc0d70951 0xa4c58b4b9b8f1e) (w 0x30c5cc8654973b 0x15cc3284b99859a 0x15ce4ac84a70bba 0xc2a5cfc7110785))) (q (q (w 0xf4a185c7990de2 0x2e860228003068e 0x176c2544ba38726 0xeea2edc6550f16) (w 0x173a5d2c5bb11ba 0x24a432a4ba78b46 0x24a62fe84cf05a6 0x2ea603680690011)) (q (w 0x1d5a5d5c5fb0bb9 0x254c23347578dc6 0x1a7c3aa8552975b 0x22f44e78b008aa7) (w 0x2e623aac5fd0a2e 0x166c33e49cf899e 0x253425f4b998b3a 0x2ec646f85ba975f)))) (q (q (q (w 0x2d225d9c5930b75 0x107c2394bb58ab2 0x2ee62d185cc976f 0x176e26780c30bb5) (w 0xc245ddc6870b81 0x2eee5dd8306977b 0x242a5dfc4cf0951 0x2f06221890b815e)) (q (w 0x2bd25e1c32108ed 0xc742504af586e2 0x2f1e2c98650978b 0x129c190841f08e1) (w 0x167e3b0859e9793 0x1d8619b855b0a71 0x172a5e5c3370a71 0x17325e6c35d06b2))) (q (q (w 0xeea5e7c5cf06c6 0x1a025e8c39d0732 0xf041dd8033001a 0x2f4e11681148067) (w 0x177c2ee80a30859 0xf041be83ba8147 0x2f561ad84a086fb 0x15e25ebc32108e9)) (q (w 0x1d625ecc3a30732 0x246c28247598d06 0x2f1a5eec65517b7 0x93c08a4bc78bfa) (w 0x15041ae853a97bf 0x2f8e1a0847497c3 0xc225e2c3191789 0x2ac1384be58dce))))) (q (q (q (q (w 0xb1c4ea891e97cf 0x2fae2c885d297d3 0x19525f6c32508cd 0x166c2dd4bef8c42) (w 0x2fce1ac847497e3 0x156e18c855b16dd 0x17725fac41f0bc1 0x138418f4bf78a32)) (q (w 0x17ec31a44e189c6 0x2564182865504f2 0x141c3a087370de2 0x5aa271cb2707ae) (w 0x5ae0c5869d0d62 0x138a358c35d1561 0x1c144b244e38ab2 0x1a24478437d86fa))) (q (q (w 0x2c9e14783128d13 0x141c48dc91b0cad 0x4da5fcc4d5059a 0x2fee29d85390046) (w 0x9dc13a824b0471 0x18da5ffc13517fb 0x17c5b44c0188f2 0x18d25b4c0f308ea)) (q (w 0x158c18f4c0384f2 0x124c246831e980b 0x30262af8538980f 0x2d225e5c55f1795) (w 0x2ac2605c53906b6 0x15645a68c0d88ba 0x115c1d6889a981f 0xc6c2b18ab09137)))) (q (q (q (w 0x304e2d085ca9823 0xc1260ac6190c6d 0xb1c48f4c17858e 0xc6c1b18ab09833) (w 0x19ec35781689837 0x1e843ba85dc983b 0x30861188276983f 0x1222611c2590c31)) (q (w 0xa4431d4c25888a 0x30a60cd820a984f 0x30ae1d283a7166d 0x30b62b581110c31) (w 0x452617c5d70ca1 0x30ce0968c318452 0x12aa61ac28b0229 0x174261bc5051256))) (q (q (w 0x10a45f64c3987ae 0x304e5668c1297db 0x173a3d2c7a517d9 0x80c2e94c3b87ae) (w 0xb1c2714c3d8b4e 0x30fe1b0855a89c7 0x1262620c60f0932 0xf8c5d94499863a)) (q (w 0x310e16d83129767 0x2f2a622c23304e1 0xb342ed4bcb8a3e 0x311e05780088bb7) (w 0x14e2624c5a1063d 0xd6c5994c4b8676 0xc541974c4d879a 0x2743408b110e06)))))) (q (q (q (q (q (w 0x129c2548015006e 0x14aa381c46908ce 0x24d4190880b0a2e 0x184c31b4b11879a) (w 0x7b434f86c4989f 0x1b1619e847483db 0xdea628c455063d 0x4e21bdc9650e0a)) (q (w 0xdea382c5650ab2 0x9e431c4c53806e 0x1cf42df4c558bf6 0x181410c85de98af) (w 0x119c00a832e8433 0x10a4381432f88d2 0x316602183d08e07 0xcb23c0c7810a09))) (q (q (w 0x14b418b80170e02 0x1c0618b870098b7 0x31760f081e70d05 0x46e2a6811b0a59) (w 0x1dda2a6c23d120d 0xe9c54b47778dc6 0x317e1ae83cc920f 0x11ca630c38b07a1)) (q (w 0xea42e54c63887a 0xfec2ac893518cb 0x31a61c083cc98cf 0x2dba51ac3fb1469) (w 0x31ae18f84010ac6 0x2d4a54ec4011539 0x5442e84b538632 0x24d45b083d298db)))) (q (q (q (w 0xcc45b64b618676 0x1d0e1d4874298df 0x2a82632cc6516dd 0xd745b747438e86) (w 0xc6431f863d16da 0xe9c5574c718802 0x1c6c3938702955f 0x1422381c5050e6a)) (q (w 0x1422639c5bb0e7a 0xf2c25f4c758902 0xf2c0794c7788ee 0x15fa63dc4bf18f3) (w 0x4d45a54c7d82ce 0x4d419f853e98ff 0x320e22884429903 0x32161b0841d0941))) (q (q (w 0x2c22643c33b08e9 0xd9446b4c89815a 0xccc6044c8b8a72 0x32360a481369813) (w 0x323e2b082910c69 0xc22648c3a90799 0x1b9c284862b0b72 0x1e8445f89211156)) (q (w 0x1cf42e04c9391e2 0x325e1f984ed192b 0x119a234c42908d1 0x17f44a74c998852) (w 0xcc421e84709937 0x327e49682aa993b 0xaaa650c45d063d 0xec42e54ca38d16))))) (q (q (q (q (w 0x156429c4ca5863e 0x32a614a863a994f 0x141222ec45d1845 0x32ae26a891b9236) (w 0x1862656c2d90229 0x32c631a8caf88b2 0x315e1f98c5709d9 0x8925eec4d517b9)) (q (w 0x17742ef842704be 0x19ec3a386c70a32 0x2e62112cb990d06 0x89212fc6090c0e) (w 0xb5416685510a9e 0x18a431288bd05ae 0x17f432a8bc70ca2 0x256439a879d0cb6))) (q (q (w 0x89639c88ab0e6e 0x5b2213c0c30951 0x2d2357c67b0d5e 0x64c22682430136) (w 0x3ac07484a90286 0x1a6c3938305123e 0xb143a087350de2 0xe8422686a68137)) (q (w 0x3ac07481430326 0x64e4c983c0816b 0x90e26389251831 0xf521d0c2cd0cad) (w 0x1136553833d0972 0xcf423a845111b5 0x15445cc46a7954e 0x1a1c54545518a9e)))) (q (q (q (w 0x1b1e03d83d08d0f 0x249616f82dd0229 0x2e6614082cf0609 0xb3c18282450ca9) (w 0x74c0eb867a9967 0xb1c5138c18996b 0x139c272831e944f 0x74c0eb810c89cb)) (q (w 0x7c0e18c8c996f 0x32e62648b0e991b 0x32ee17082e30229 0x72a65ec5c70395) (w 0x2040044cbf83e6 0x131c2804cc180f6 0x2a4622b8a909987 0x2aa2662c1850391))) (q (q (w 0x173a663c4951826 0x22ac3124cc98b0e 0x142c2c88c3a9997 0x1e1c4ac89210ca2) (w 0x20c1e9477f8efe 0x248e1f289229877 0x2cbe1928b2f17d9 0x1c76256871d08cd)) (q (w 0x127a666c995077d 0x2e0a24dc49b0636 0x14ba24fc1db0a8a 0x1514464c62b1192) (w 0x333e0a7813a9707 0x32b2668c1290391 0x30c3794cad85b6 0x846166821099a7))))))) (q (q (q (q (q (q (w 0xb343798a3f14e9 0xcf403783d2947f 0x335e3c1852c99ab 0x260e1f9898314e9) (w 0x173c1d981a500ad 0x696606863280af 0xece5588c2d156d 0x18e2606c4010799)) (q (w 0x16442df46398bf6 0x43c0f989b8985b 0x336e36181b899b3 0x23ae545816311d5) (w 0x33762e8890d0829 0xe4266fc3a50829 0x36c0794ce18c86 0x3396641847499c7))) (q (q (w 0x23d409d810f0309 0x190c5114ce79446 0x27641e94ce98542 0xa3c08449d9957e) (w 0x33b60d0811499d7 0xf4a677c3110211 0x166432946918d22 0x33ce21d8a8099e3)) (q (w 0x1a1e0f586871831 0x42267ac13104e9 0x25e44c34cf789c2 0x33ee25e8abe99f3) (w 0x244b38ce90046 0x33e407080df01b6 0x2afa4b3c9870106 0x259c19e8aa70972)))) (q (q (q (w 0x33e406f80db0012 0x1f5c27887d5130e 0x128404b8cea8973 0x9c418e83ab003a) (w 0x163467383931442 0x4da4b3c331078a 0x288629c8541029e 0x245455083a907a1)) (q (w 0x33a62a2887499cf 0x21ea675c6db0555 0x114423a4cf9914a 0x1eea67ec33d154e) (w 0x76c0ec887b0812 0x340628a857e99ff 0x6e436dc6db054d 0x341619d85409a07))) (q (q (w 0xc7a683c9f1130d 0xcec5104d09866e 0x286650c85309a17 0x4e4088814b1519) (w 0x3ec3e74a8d97fa 0x13c44a687d49a1b 0x4645024d0f8fae 0x1cf42854119823e)) (q (w 0x7743d8411f9516 0x343c2268a30940b 0x1c04196444d8fae 0x1c0632387cc865b) (w 0x6d2518c7730bc1 0x13c43dc4d0f8d86 0x13c44034d118f76 0x8841314d139012))))) (q (q (q (q (w 0x2074278881a9a2b 0x344e25c8d129a2f 0xcec54786911611 0x114423788da8d23) (w 0x21ec27888709a33 0x1ae635c81b49a37 0x347643e84f110e5 0x347e3eb84f110e9)) (q (w 0x1f3a690c2011885 0x17f468e4d2381ee 0x28641534d258c7a 0x28b416685170442) (w 0x20ca50cc88d1126 0x11340794d27823a 0xd941ae8474889b 0x113622689869a53))) (q (q (w 0x2b9c128830d052d 0x8453f4d2b8c6e 0x2ff253fc47708e6 0x6f2696ca8d003e) (w 0x11e45eb46db8db6 0x7c01085409a5f 0x34ce19b84749a63 0x1d4a681c65d1a05)) (q (w 0x341c2264d3599b6 0x28560b18a149a0f 0x2c0c28583f3111d 0x145c2a1887d0f86) (w 0x1e0c49085310a5e 0x58c51b86bd0d82 0x261c039805f0cb2 0x28de08e84c1089a)))) (q (q (q (w 0x14bc2fd8ad51431 0x1e0c51d8a3904c6 0x1aec35e89590d0a 0xb34110865d0cb2) (w 0x7440ee89f49433 0xec43fa8a190376 0x21e43df831f09c2 0x12e432e8a371116)) (q (w 0x11344c3807300be 0x474260863f0c8e 0x7742e7883693eb 0x1d4c36181bb03a2) (w 0xc7c28b83b10a62 0x27d441a8a091072 0x113402f865d023a 0x18fc3238987076a))) (q (q (w 0x178c1f78a6c93eb 0x1d2c49087730a16 0x2c0c2a18b110ea2 0xb343018983101e) (w 0x8841ca87e30ee2 0x1eb418f84e10a2e 0x20243ff880d1022 0x118c25c865913ea)) (q (w 0x128c226898700e6 0x12c4260863f0c8e 0x340c50788828a17 0xec43f982cd1306) (w 0xc7c27081630442 0x20cc3de8881110a 0x196428588771016 0x264039805f0972)))))) (q (q (q (q (q (w 0x115c260863f0c8e 0xcc419080f118ee 0x11e44c384770792 0x1134683843b08e6) (w 0x74469a852a8a17 0x208c58185cf0a86 0xec43f282cd1306 0xc7c27081630a2e)) (q (w 0x208440a8825103a 0x19643fe87af103e 0x1cc02f84b90cba 0x115c260863f0c8e) (w 0xcc419080f118ee 0x11e44c384770792 0x1134683843b08e6 0xa3c67b450b8a16))) (q (q (w 0xcc428582750942 0x31dc23b847308ae 0x261c03980f10876 0x11ca285cd07089a) (w 0x27d6219877188ae 0x283e18c890f18dd 0x173a285c50b1465 0x77468d83fb1922)) (q (w 0xc7a50ccd1303a2 0x77450c8d1b137e 0x1cc6888d1303a2 0x11d423b8451130e) (w 0x190c5194a19889a 0xb1c183450b8a16 0x293c2e04a3383b2 0x299c68b8d1b0442)))) (q (q (q (w 0x286468e83d707f6 0x10ec634864504ee 0x34a418f8525015e 0x17c428a80090a86) (w 0x14fc23a841f08a2 0x142c19d8b090a82 0x261c03f80790cb2 0xcec50c450b889a)) (q (w 0x19145334a19930e 0x145429285e30442 0xcec25c825d1442 0x2c2421e8d1d083e) (w 0x261c03f80790012 0x28640dd86bb0ee6 0x1974689850b022e 0x283a51bc44d00be))) (q (q (w 0x347c25086291a4a 0x9e44a087cf051e 0x22ac51b8d1704e2 0x11e450c81bb0d7a) (w 0x2c246438451015e 0x45c02f865d0cb2 0x1fc03c850b0012 0x261c0398d111a26)) (q (w 0x186431a4a19889a 0x16bc2a2831d1a3e 0x29ac2c785d11a36 0x45c298852f0a2e) (w 0x53c0a5822b14d2 0x43c118817f0292 0x8d468e85230272 0x11dc1e583c90642))))) (q (q (q (q (w 0x286409e8ac7015e 0x1e428580090972 0x5fe226898700fe 0x6ec0ee85d11a35) (w 0xf240bf87530d86 0x53c0a480af08ee 0x286409e8139158e 0x12e432e8d131a22)) (q (w 0x2408b807300be 0x261c03f80790a16 0x2854444417f889a 0x16be41b87c1101e) (w 0xb1c4188b591411 0x22dc49086e7060e 0xed432e86590d82 0x53423984790982))) (q (q (w 0xbac18987cf0b5e 0x8ac087833109c2 0x26d40a5813d158e 0x11dc0a48c7713ea) (w 0x10ec5848139029e 0x240bf86470c86 0x3c403f80790a16 0x113402f898700e6)) (q (w 0xfcc48846c18972 0x1b040dd88090f5a 0xc4c3e7814d0b5e 0x1864270863505d6) (w 0x52c0a78149136a 0xcc4563822b021e 0x4f409c89f50642 0x18fc5848c7708ee)))) (q (q (q (w 0x5fc21d86470c86 0x1fc28581170012 0x3c44c3807900e6 0x12e432e844d00be) (w 0x4f63eb84f30fa6 0x15020bfc9f70ca5 0x47443b444d8a4a 0x138619a8a608973)) (q (w 0x10045b7835d07a5 0x1b062ac853a8a17 0xbcc10b82c9054d 0x203e03f89d2842f) (w 0x3122488cafb0b9d 0xe9c1c94987937e 0x27de1ae834693a7 0x194a504c1ab0229))) (q (q (w 0xd6c1a34a198b26 0x28ee28b85de946f 0xf02527c5630b95 0xf8c3da4a61864a) (w 0x29a61f385c094cf 0x205a35fc6bf0379 0x31ca45cc8b912ea 0x25424bac66f07c6)) (q (w 0x1be44204951823a 0x12e625c881c94d7 0x1422536c2f70f95 0x2b5633783e3199a) (w 0x1fc257dcb210fed 0x131c3ea4b1185a6 0x312626a850496b3 0x16ea637c3f30f51))))))))) (q (q (q (q (q (q (q (q (w 0x3b42774c738cc6 0x19bc58c40ed8a26 0x299653286a09633 0x2ce42554c91858e) (w 0x33de32e865b0992 0x5a60b4867f0d65 0x1ace0e58ae30391 0x8da571c429161d)) (q (w 0xefa11bc2bd0c82 0xf9c1b88a8b11ba 0x133c1858a7491bb 0x2dd453a430b85a6) (w 0x2dd632e865b06e2 0x189a506ca0d0c4d 0x1aca0bfc65b02fe 0x196c46e4d0383e6))) (q (q (w 0x15140bf48dd8cba 0xf9467b417f8b26 0x1dc5264d0786e2 0x7340b88a4c9a23) (w 0x341a689c1f30392 0x1e043144d178186 0x7c04181388f03 0x25b417a88289a37)) (q (w 0x347609881351002 0x4cc179896d1051 0x22e668e88b9102e 0x196c1f2837116b9) (w 0x23dc4144b5d8cba 0x9dc11a852491ef 0x205c4008d110a82 0xd0a400c2f305ea)))) (q (q (q (w 0x147c2a04d1d97c2 0x2114192883e9a3f 0x5440a581c89a4b 0x34de05582769a6b) (w 0x34e60e781731445 0x2d725d6cbad0781 0x7ac46e4d3b8992 0xf941f988589a7b)) (q (w 0x1f9c683882e9a7f 0x350641a882b0f62 0x350e06080dd01be 0x30406c80db1a81) (w 0x20c26a0cd430012 0xbd43e64d4392da 0x107454c4d458f92 0x3fc4dc84a112ce))) (q (q (w 0xd140df814b051e 0x6841ad82770262 0x424248829e92cf 0x9dc0a589671a8f) (w 0xff460349678226 0x259c07d8097053e 0x740a58113033e 0x9dc0988345037e)) (q (w 0xe0454c401d86b6 0x11cc0848a7d0a22 0x259e144811487fb 0x740c28d0d07fa) (w 0x3246a28131068a 0x11dc239835b01b6 0x9dc0a580f1015a 0x1f3200ec0090156))))) (q (q (q (q (w 0x7600e83fd85da 0x33bc53e848b19cd 0x11cc1ad834503fe 0x2e0c4244ce788ee) (w 0x454145884d19ce 0x9e432d83fd108a 0x11e40a581170192 0x2b423b832108e6)) (q (w 0xc4405582770262 0x44c0f88d469707 0x3240e583111706 0x11cc05582770296) (w 0x2e0e00e8009015a 0x196c2768a670a11 0xbd46a14a678cba 0x77462b4ce79012))) (q (q (w 0x20dc677c65d0cb6 0x339c3e482f50f62 0x1640d585d10b22 0x128418e8115082a) (w 0x3fc18880fb061a 0x322429a828f0512 0x2e0c47f8ac71172 0x2ac13b814b0192)) (q (w 0x11dc239835b08f2 0x7600e8009015a 0x22e653f81310109 0x1f225c1cb091a35) (w 0x4c46a24c8985ea 0x740a58b8314fe 0x2405680ab04ee 0x32e632d8cb8803b)))) (q (q (q (w 0x12821fec3fd0f9d 0x15144ba4ce788a2 0x1fcc3fb87eb12eb 0x25d44364d0d8ff6) (w 0x32e443a885110e2 0x21724bac65d1a1a 0x14bc283854507c6 0x1cb4393874f0e6a)) (q (w 0x132432e865b0952 0x11c0e58d449a93 0x7402083fd0622 0x4c454c8a80803b) (w 0x352e683880c87fb 0x2ac247bc8ff11ed 0x351c23a83451a52 0x34a42b648ff853e))) (q (q (w 0x353e56685d09a9b 0x197432d83e5132d 0x1324674852e932f 0x17443e387d90fba) (w 0x141c6918109051e 0x1c3c4c987830e6a 0x197432d83e516d2 0x45c23a83210876)) (q (w 0x33a623980af04ee 0xf9c297874d16d1 0x174443f887b0a8a 0x33a443b8843051e) (w 0x45c23a83210cba 0x1f4423980af04ee 0x1f040618d488e9b 0x3dc14785d10f56)))))) (q (q (q (q (q (w 0x1ecc3dd87b90f7a 0xd145f98d290e9a 0x9dc08b81310386 0x107c21d80af0642) (w 0x20c038847308ea 0xbb407980770012 0x1ee40618cb88e9b 0x1922674c41f0876)) (q (w 0x35261c88d23897e 0x35460b9831d08ae 0x9dc0e484a1046a 0x33a423b88b906b6) (w 0xa3418887ab022a 0x1eec07b828f0512 0x2404180710f66 0x11e417680f300ee))) (q (q (w 0x33a600e87cd0e9a 0x128408a8d510391 0x20f4147828d0622 0x11dc190835b132e) (w 0x9dc1258235015e 0x1f526a8c4790262 0x16444ba8d0d0186 0x174402c81150356)) (q (w 0x197407b8289061a 0x353445983190f9e 0x107c23c82ed0942 0x9dc0a584330876) (w 0x25d60798a7f015e 0x2b54324836b0b49 0x454582831f1092 0xa2c3188493107a)))) (q (q (q (w 0x7140e18975051e 0x2bc29182770296 0x29fc21d843d0866 0x1c402f865d1aa2) (w 0xbb407980770106 0xf9c4e845a588f2 0x17440d5887b0b22 0x9dc18c81c500b2)) (q (w 0x10cc05784a11166 0x9e432d8a7f1a9a 0xa3c43f885308f2 0x25d61468289022a) (w 0x274618e84150b9d 0xd6c29d84a10ade 0x6840b984770a4a 0x9dc0e48235015e))) (q (q (w 0xc3408a89750262 0xa3c144828d0622 0x33a42d2884301ee 0x2404180710e9a) (w 0xbb400e80f300ee 0x162c0c245a58f9a 0x5440ab8cd10a76 0x9dc125829f021e)) (q (w 0x1c9c5df474d8262 0x21242a2862b0efa 0x52c0e18d4d1a9e 0x2bc42082770186) (w 0x29fc422841f0876 0x122c248884d0e9a 0x9e432e865b08f2 0x1fa4079808300ee))))) (q (q (q (q (w 0x25d617680f901fe 0x1514396874f0a5d 0x353c26088490952 0x30c176865d0a26) (w 0x213414588fe95ab 0xd145f98d2915aa 0x52c09881c3108a 0xc844208277022e)) (q (w 0x107c21d8433015e 0x25d4239847518c6 0x169407c80ff0fd2 0x1dc00487cd05da) (w 0x7407980710106 0x16961e48476803b 0x9da00ec01d1a89 0x23dc14f812f0496))) (q (q (w 0x2b5603e81cc92eb 0xa340a8814b11ee 0xbd456a87c8977f 0x2efc4ba87cd0622) (w 0x4bc6a24975803a 0x4524bac01d12ea 0x4bc03e8ad59a72 0x25d4147828b11ee)) (q (w 0x7600e8003177e 0x23e441482f3102d 0x20745ae87ae91f3 0x1f9a4bac8211032) (w 0x265a5dfc8310992 0x11cc23b84790642 0xbce17987ca97e7 0x4ea00ec7cd003a)))) (q (q (q (w 0x72c0e4807d0296 0x34361b883ba99d3 0x33926a2c43d1501 0x73c672ca950046) (w 0xaec07980e10c82 0x344407980dd0012 0x3ec3d44d51803a 0x23fc16f81149aa7)) (q (w 0x10cc21e830d04a2 0x4c40e288b9057a 0x1411882770296 0x29ec23948ff800e) (w 0x3cc03887a894f7 0x355600e8d5101b2 0x216a6abc07d01e5 0x21cc3fc887d1a76))) (q (q (w 0x356e5ae87d49ab3 0x355c00482b714f5 0x22426aec01d02f2 0x15ec2ee85930bfa) (w 0x215469d87f29abf 0x1e746af851710da 0x34fc2848735139a 0x1d7a6afc65d0cb6)) (q (w 0x21dc43589c70a2e 0x35646af875f90a6 0x11e425089bf0fb6 0x19743af4d5f8cba) (w 0x1d24453885c8ebf 0x145c26a85931ab6 0x34fc3ec87c70fba 0x26d43ed8d590ebe))))))) (q (q (q (q (q (q (w 0x14ec6af84750642 0xa6414d80ff02ae 0x2c5c08447498cb6 0x2c5e58b8976936b) (w 0x3fc2488ae7052d 0x21c30c8749136a 0x211c17788208e93 0xf9c2c98ba4936b)) (q (w 0x196c420884906e2 0x34f44114ae78cba 0x26d457382ef1036 0x34a41908345169a) (w 0x124431984750a86 0x21c149891d0212 0x1f42573c25500be 0x1cb269ec4c716ba))) (q (q (w 0x15042538321173e 0x214c4e3875f06e2 0x17c3ea865d1a7a 0x3fc3ed805f1ab2) (w 0x35543a48ae70532 0x191c0bd816f02b2 0x704041805f003a 0x3cc0e28277038a)) (q (w 0x149421980af083e 0x355c0048d5d087a 0x1cb600e817b02f2 0x20623a4c12f04ed) (w 0x1f9440d88211a0e 0xaec396475f903a 0x131c5ae472d803a 0x131c4ba4ae79082)))) (q (q (q (w 0x247457382ef1036 0x17c0438c2112ee 0x7140048c21136a 0x3dc6ab80f30106) (w 0x355439680f9019a 0x74323817b02f2 0x3644c680f28e5b 0x2c024bacd51003a)) (q (w 0x1d744ac84a7185e 0x21ec38685930e52 0x271c1b88b050786 0x2fcc43c8b1710fa) (w 0x190432e865b12ea 0x3dc079805f01fe 0xc846aa86450c8e 0x12340e484770a6a))) (q (q (w 0xc446748cd10536 0x2bc23982310496 0x1cb418680d9057a 0x21aa4bacd51003a) (w 0x2bc4ba893b17e6 0xc3407f82bd0c8e 0x17c3968d55035a 0x354400e80d901e6)) (q (w 0x24745f9897692eb 0x22e4610491d80be 0x124448e4977800a 0x21c23989770532) (w 0x3cc04189711aaa 0x25d46a8801d01b2 0x34d447f8296923b 0x247405782bd04a2))))) (q (q (q (q (w 0x364079808312ea 0x3554043872d1aa2 0x10cc18f472d803a 0x247617887ce91ff) (w 0x25de39689758f92 0x10c4c6c0210011 0x2454a8276936b 0x26d407980dd056a)) (q (w 0x3d445c49b588ee 0x29ec079814b1706 0x1c06c82311842 0x110a4dac9b5000a) (w 0x2bc11b4ae78c82 0x164c6774b17857a 0x1ebc410881d1046 0x24345c1c7c905ee))) (q (q (w 0x11e43188c070c8a 0xc44396828f003a 0x2e7e4bb80ff01f6 0xf2c55b8057063d) (w 0x18642758a850792 0x3cc29280851a16 0x14219843d08ea 0xf2e01080f280af)) (q (w 0x5d402b800908ea 0x15e58b81770342 0x200c3f18d4b1011 0x1eba0bbc7ad100e) (w 0x19140bb82f70ebe 0x36423a8009067a 0x2e7c02b80c101ba 0x2e74149828f003a)))) (q (q (q (w 0x3fc18680fb0e5a 0x15e00e864712ee 0x2e0a0bbc08501e5 0x11e42468631160a) (w 0xa3c00e864508e6 0x3ec188872d173a 0x15e02b897701fe 0x11dc23a845115cd)) (q (w 0x25dc07b8056891b 0xc742218b5a80af 0x34f442b475f8632 0x2c5e5f9885115cf) (w 0x131c31585fd0efd 0x2c5c3dc87c30f8a 0x11cc23c82790cb6 0x18ac38583c28eff))) (q (q (w 0x214c435887f06e2 0x14ec2a1877f10f2 0x11dc53f84790642 0x9e432e865b08e6) (w 0xf0a385c52500be 0x271c1b8873f8e7e 0x197443c885310d6 0x1cfe32e873e8eff)) (q (w 0x2c5e39f83710fb5 0x131c58b8ae70f69 0x11d4190877f0faa 0x1c2c20f844308a2) (w 0x19140d5875f0b52 0x17c01d807904d6 0x3cc32082bd0c8e 0xa7400480dd02ea)))))) (q (q (q (q (q (w 0xc4407b8057003a 0x25dc07f830d01f6 0x201c17b881a8e17 0x259e14689668eff) (w 0x1cb4573ca6d0f91 0x1c2e4bb870b12ce 0x2c5e40482f71039 0x321c2198a0f0941)) (q (w 0x19145638a7b0c8e 0x21457380d90462 0x1c2c00380d901e6 0x3dc02b872d003a) (w 0x1c2e4bb80ff01f6 0x1fba53dc72d0f91 0x1f12573c4c709aa 0x216a5c1c85d07ca))) (q (q (w 0x17f43ef4b9f8bfa 0x9e432d862917e7 0x33a60328d3c985f 0x1f0a677c5fd1115) (w 0x196c3c04d078bfa 0x33a43d447818cba 0x191c3e887d50fb6 0x25dc53d80fb0c8a)) (q (w 0x3842214a7b803a 0x2a9c03f8cfd01e6 0x1400e864114f6 0x191c00e4a7b8e16) (w 0x1cac3ba85e099d3 0x30413b84a9042a 0x114423a83cb0046 0x1432e841f0886)))) (q (q (q (w 0x18a42c889f88e57 0x11cc4da84790356 0x21ac4e380590e56 0x21f42fe8ce90ebe) (w 0xa341448641022a 0x196c53d887f162e 0x15c396801d04f2 0xc3407d831101ee)) (q (w 0x14001897701fe 0x5444fd401d8e16 0x1c2e28b881e80af 0x2e72395c6410fbd) (w 0xaec0e7497782de 0xdc41f3875a936b 0xbbc420475b8cb6 0xc6c27749f99036))) (q (q (w 0xf9c4244a7b8632 0x271e57389c6962f 0x33a669881330399 0x191432085250a75) (w 0x352e0f981149a7b 0x18f42914d5183f2 0xd945aa4d558b1e 0x18ea6acc6350c6e)) (q (w 0x186422c831b16aa 0xe743d34d5b9ab2 0x16ec0c881430482 0x198c2de86530ca2) (w 0x106418c841a8323 0x106e18e84148833 0x141a3d3c1bf04dd 0x10c0c24d5d87c6))))) (q (q (q (q (w 0x52c0878d35039a 0x15142de4d3582a2 0xeea6b0c1db1abf 0x156a4a9c46712a6) (w 0x17326b1c31b159a 0x2b342894d658ab2 0x35a61b884aa9acf 0xd12208c411063d)) (q (w 0x35ae2218475000a 0x2ec633185931761 0x18c40ab83650add 0x49408582269adb) (w 0x27c33f86ad0d92 0x6e415382ab001e 0x1b9c45b86d9036a 0xaaa085c1630606))) (q (q (w 0x22dc36c81b9005e 0x58c181810b0dce 0x89e0b1857a8217 0x1ab61b2835b1169) (w 0xf42364c5610a75 0xfc02e48b5870e 0xb9c08982e89adf 0xba61478c4285cf)) (q (w 0x2ccc1a383a716d9 0x199433388429ae3 0x145c466865e9ae7 0x27164e28808919b) (w 0x26e26bac02308e9 0xa3c31d4d778352 0x35ee24087d69af3 0x2bc11c4d7d8fc2)))) (q (q (q (w 0x26ea2f7c24f0bde 0x26b44234d7f8542 0x1dcc2ef85e10a2e 0x20f4192852f0e96) (w 0x2ac42580f30106 0x4c44228d7f1716 0x9c413a8215022e 0x2d526bfc5fb05da)) (q (w 0x36062898d6706c6 0xd8c2b585c90395 0xbb46bf883e9b07 0x35fe31d85430c6e) (w 0x21026c2c12704e9 0x196c4d68643139e 0x105a6c3c2ed0cba 0x144c20bc31b063a))) (q (q (w 0x2a626c4c1a51562 0x20f44a58d8b86d6 0x133c2c98b7516ee 0x18f442088470186) (w 0x197432d860f0c7e 0x3ca4a5c2cd05da 0x20c324834719f6 0x2ac46c48d870636)) (q (w 0x20fc15088491296 0x64a4a5c2ed0bf6 0x72c192878f00be 0x16440d0883d0ca6) (w 0x17442e683d7080a 0x196c166894b03e6 0xbb4422883f0cba 0x15aa0c9c62d0bf6)))))))) (q (q (q (q (q (q (q (w 0x20c1e98363080a 0x2b405284609297 0x360c07981710012 0x143c1e08d8100be) (w 0x1dda5bac65d07ae 0x91c02984a90852 0x12d407480eb1082 0x2c5a029c4c10182)) (q (w 0x17c0e183c10b9e 0x195c2c8805301e6 0x2dd428984c10caa 0x1a6c389872f12b2) (w 0x14bc3a987510e96 0xb344a5883d064a 0x64c319854313ee 0x213441f865d0cb6))) (q (q (w 0x3f43d980f90fd2 0x14e1768845022e 0x38a074c2ed0f9d 0x2b4359804701ee) (w 0x91e6be87d28327 0x2ac13884b5851e 0x72c239804701c6 0x11e407b80ff01e2)) (q (w 0x2ce421341938326 0x1fec43f84c907e6 0xd123a9c65d0cb6 0x110c18d841d1532) (w 0x1f4c23984750bea 0x26ec0248b6b1afa 0x4c409780ab01c6 0x3dc07f827504e2)))) (q (q (q (w 0x64c18881fd08f2 0x21c07482a105e6 0x252c0fd87a89297 0x3a417982a10326) (w 0x252e127826e8327 0x9d425ac72d0969 0x36c06f8009025e 0x3a4179819301fe)) (q (w 0x1a3634686528327 0x1cb626e8385097d 0x356c30c856313a1 0x14b24ddcb6b1af2) (w 0x1dc62349d1972e 0x3cc6ab847304e2 0x17a40d489ba962f 0x4c41278313022a))) (q (q (w 0x9c404181c3024e 0x26ee5b580f304ea 0x64c58b824701f6 0x3a417980ff096a) (w 0x10c0e4419388f2 0x2c5e0938114896b 0x64e17a81930f91 0x261a25ac4b50399)) (q (w 0x18ec4f0863508b2 0x54c0a781cc930f 0x2dd64b680f29673 0x2e5e4fb8d8307a5) (w 0x1922285c3190a15 0x10c4623c08316ea 0x33ee1fc894914fa 0x227618c83931139))))) (q (q (q (q (w 0xf5c255892b1321 0x20c55f83d306d6 0x15944f0492b89ee 0x360611882709323) (w 0xc7a4d9c0771365 0xbbc3e54d878c26 0x35ee6bd87d29b1b 0x30f260cc6671831)) (q (w 0x198c5454c3d881a 0x10062008a4e9517 0x29d251cc6611471 0x13dc2344a4f8cc6) (w 0x29d60b98cbe88d3 0x2fb2399c4f90e65 0x19845cc4bed89f2 0x35763378d5c9733))) (q (q (w 0x2ffa6b0c6691ac1 0x19bc5d94bff800a 0x1e9627c87a49767 0x28fa513c2ed144d) (w 0xbc45194a3f8cc6 0x1a1e33886869467 0x234a4c8c10f1321 0x198457748d38cd2)) (q (w 0x2c2e18c8b0a95df 0x90a494c6611251 0x13dc38e424389e2 0x315e3378c568e3b) (w 0x2f72659c6671965 0xbc45094d8f8cca 0x36461768be89427 0x260a648c2ed1921)))) (q (q (q (w 0x198c08f49838cde 0xc2e338830a823f 0x127a4a9c4fb12a5 0x7c45c449f85e2) (w 0x1e36330878c9173 0x138a5c2c66d1709 0x64c04d44e385da 0x1c0e27887028137)) (q (w 0x32623b6c66f0ed9 0x124c5424c9989ee 0x1236323848c9b27 0x2f1a6aec4f51ab9) (w 0x199c5134bc78cd2 0x28ce3338a32944f 0x2fe257ac4f915e9 0x19cc1214bf98cca))) (q (q (w 0x2cbe27d8b2e8487 0x36424ecc08313b1 0x199c6484d918cce 0xc2e0f5830a9923) (w 0x23aa24fc671093d 0x33841c748eb8cc6 0x2e5e52a8b9699c3 0x26a271c67309c5)) (q (w 0xb143cd409b8186 0xf9403283c09b2b 0xe4a279c4f3064a 0x2ff2259c0490966) (w 0x17f44714d97825e 0x10a465c48e39932 0x18c19383c09b33 0x17c07943278cba)))))) (q (q (q (q (q (w 0x12aa6cec9971b37 0x7f466e442b8856 0x367e0cb867c99bb 0x64c32d80c315c5) (w 0x368628b852c95c7 0x19f25c3c003170d 0xa741894da38b2a 0x8c29a8cce9b4b)) (q (w 0x135449085049b4f 0xa3c409862b0f0e 0xbd432e865b04f2 0x32aa6d4c2f30326) (w 0xafc655c65d0cb6 0x20243f18da90626 0x17442a180f70326 0xbd407f85cf0b22))) (q (q (w 0xf943f5480987ae 0xb346554da98f56 0x36b60c98da91b57 0x12c6d7c1a10309) (w 0x20c54c81cb0b12 0x36c602380f28b13 0xc4c6d9c24d04e1 0x68408a8db58512)) (q (w 0x36de17981cb1672 0xedc3c788a10a5d 0x4c45bb865710ee 0x72443589c7022e) (w 0x197432d8cc90c86 0x16443f882cd05e6 0xf5c2e885430b9e 0x218400e8b8a876f)))) (q (q (q (w 0x14bc28b832510fa 0x107c25f4db98a5a 0xa8c1b585e31b77 0x21f428b857b0af2) (w 0x195c26089c70c7e 0x1d2c3ae877312b2 0x45c09888771b72 0x1fc416682f30cb6)) (q (w 0xa8c6d781c88547 0x1dc00483b710f2 0x214c6db80f100fa 0x164440485891b5a) (w 0x3dc2e885cf0a86 0xf5c15080fb01fe 0xede0c98daa8547 0x1d2e0e484b51b5d))) (q (q (w 0x2dda404c2890625 0xc6400d4dab86e2 0x61401f85ad012e 0x1d2c03881cb0342) (w 0x1dc6d881ca9b5b 0x15b414582709b6f 0x16b408a83190456 0x11d40298d7e9b73)) (q (w 0xd1430e8aa9088a 0x49c098856d063e 0xbcc15088f7025e 0x145c4e88a389aff) (w 0x2e2c3f4884b059a 0x213414f80f90982 0xc6c1b285631ace 0x36e408985a71afe))))) (q (q (q (q (w 0xf844218db70012 0x21146d687b307ca 0x45c0988127025e 0x150c2c4874b107a) (w 0xf5c17985d10b9e 0xbb442382a111ee 0xf943d943e18546 0x3d46b74d7f907a)) (q (w 0xd9c04b8319033e 0x1ecc03881cb0ada 0x242461d883d07ca 0x67e1eb8131024e) (w 0x73404180711afd 0x33240e4419f833e 0xf8415088f707ae 0xc9429743678546))) (q (q (w 0x3e43218a7a9993 0x15b418d89bf1ace 0x210c1b38131024e 0xa8447b82f3033e) (w 0x67e17682a307c2 0x72c097817d0011 0x4521b3cd11039a 0x9d40938ba7974e)) (q (w 0x168c61a4d6f95da 0x67c2b285cf1ade 0x23dc1f083671872 0xbcc15083d70546) (w 0x159461a8d6e833f 0xa8e2e785a30ba2 0x45c0988cc91089 0x1df411588a104ee)))) (q (q (q (w 0x55c3158ba7107e 0x196c6b78279003a 0x20f42e885430326 0xa8c42685cf0b12) (w 0xbb417982a111ee 0x55c2c385cc8547 0x9dc0b9824b022a 0xa8447b81c904ea)) (q (w 0x1d1c28e436785e6 0x22840198bed0a62 0x2c4c39a89930e36 0xce32e865b0a02) (w 0x4541f0c5431771 0x21343a7828b0a5e 0x196c23388e30e42 0x49c08b81930cba))) (q (q (w 0x23dc1798131108a 0x7441f82790542 0x16340e5451d85da 0xc9441e808307aa) (w 0x2104425851d0642 0x20fc321863d135a 0xbcc0988845003a 0x147617682a111ee)) (q (w 0x355404183a5071d 0x168c0b986430396 0x49c28e8aed022a 0xa8447b83670262) (w 0xa8e15182f3000e 0x1cca1b3c3251759 0x27643a8883d0e26 0x211c2a189f70a5a))))))) (q (q (q (q (q (q (w 0x1734420884508c6 0x211c00380050a2e 0x147642281cd022e 0x18b42fc80ad01e5) (w 0x2e2c11a829f0b9a 0x212c392851c8b13 0x148408981a10b12 0x72c0988127030a)) (q (w 0x23dc0cf82ed039a 0xbcc00380050542 0x1d2c2e6451d8546 0x14c429581170a86) (w 0x1e0c15188470a2e 0x67c02f83c10e1e 0x1474041883d064a 0x197417682a111ee))) (q (q (w 0x353c66188428b13 0xa7c420860f0c5a 0x17e469a82550c7e 0x16244258b8b046a) (w 0x1c7c39a8467083e 0xc941e0870f1326 0x197432d88450a42 0xa8c0cf82f30326)) (q (w 0x1474041883d00be 0x162617682a111ee 0xd0c11a852517c1 0x1624098880104ee) (w 0xbb4231851d0106 0xbcc00282a111ee 0x20c54042a38546 0x2bc055813101e6)))) (q (q (q (w 0x20fc00e827104ea 0xbcc17680050546 0x22151c2a111ee 0x72c0e6812f1b62) (w 0x23dc1518d1105e6 0x2c9c4dc42a38542 0x26f40e581a114a6 0x10aa28ec1cd0262)) (q (w 0x10ae32e80c30992 0x259c2c4caed0229 0xa8c28e89bd0012 0x11c17981cd025e) (w 0x218228ec0f30396 0x2a02316c7ed17f2 0x741388009015e 0x200605582388e8f))) (q (q (w 0x4e228ec51d1911 0x238e13a8239000a 0x36d41794b13849a 0x12644dd4ba78546) (w 0x3fc07884150e8e 0x2f3c098856d051e 0x6740d481c90b9a 0x1f404182f31222)) (q (w 0x45428e807100ee 0x149224cc2a3174e 0x7242a081730be6 0x33641a1813104ee) (w 0x15b466e4911979e 0x1fcc19287ea9377 0x1cd438d8467076e 0x64c32e865b0a12))))) (q (q (q (q (w 0x251c1b38876876f 0x2ec058841f076e 0x9ac4dd831b0012 0x168c316874b0262) (w 0x7414789110b22 0xc4c07f80f701e2 0x19745d381150932 0xbcc0c982f50542)) (q (w 0x20c151805f033e 0x1474038807700fa 0xd9e1468d84833f 0x322415182f3033e) (w 0xa8e1a28474833f 0xede09881271371 0x126632e865b17b9 0x1f241758d1114a5))) (q (q (w 0x1bd2175cb8d01ee 0x19542c9859b088e 0x14c42a3865b0ca6 0x1c7c3c184670a5e) (w 0xf04386870f12b2 0x74422883f064a 0x2e2c08b813107ce 0x34440e4883d0f66)) (q (w 0x67402f808300e2 0x212447b82e514a6 0x19742fd825905d6 0xbb40c982f50542) (w 0xafc2ea819f05e6 0x1cdc4ac8a4e85d7 0x18b60988d588a3b 0xa3c3e486f584ea)))) (q (q (q (w 0x67c17a82eb01d2 0x2c9c3e742eb85e6 0xbae17682f305d6 0x2002386c23504ed) (w 0x1c3e0798271049e 0x2764400c89d068d 0x26ee0258a1c9223 0x18b409882591ab5)) (q (w 0xa3c5938c8904ea 0xbcc0cf82eb01d2 0x2b8e2648ae285d7 0x2ac09789890d65) (w 0x262600e827104ea 0x14925c6c0470d65 0x2f842b74ba78b16 0x8d4526456f8a76))) (q (q (w 0x15bc4b381730a4a 0x67c13a8277051a 0x72417980e905d6 0x29325d6c1cd096a) (w 0xbcc25a81cd0e1a 0xf0419288609773 0x299c3dd894707ce 0x64c17a865d01fe)) (q (w 0x248400e80e900be 0x18ac3be87871326 0x9e40c9865b0a8a 0x1ce44558c2e8f0f) (w 0xf9c07f88770a12 0x196c3c387bd10aa 0x1f8407481930cba 0x265c43d478785d6)))))) (q (q (q (q (q (w 0x2194441832501fe 0x743c387c110b2 0x67c0c980710106 0x73402f8bad01d2) (w 0x1e1e17982751772 0xa1634f86d50509 0x197442c8a6110c9 0x232632d88c88dab)) (q (w 0x36c4308c9910d5 0x1c8c43e89791312 0x2413c87511716 0xc8402588c90a5e) (w 0x251c61d8a990396 0x21dc3dd83e710a6 0x64c17a887f114a 0x4c4097811705d6))) (q (q (w 0x3ec07f82f30f0e 0x1ee24cbc3d701d2 0x25e428280db0992 0x14bc00487511242) (w 0x2a640e583210096 0x1eac2a280831876 0xf8c1f987c50f6a 0x197432d89971196)) (q (w 0x45c175819f0326 0xbcc3c38131025e 0xf5c07480fb01ee 0x223c4b38b8a8ea3) (w 0x21c444e8ae302e6 0x262406d834710ca 0x72c025800912f2 0x34fc0418c3b1532)))) (q (q (q (w 0x1d443fb887b0f82 0x4c4097819f07ae 0x3dc07f82f30f0e 0x19da3a8c0e901f6) (w 0x132467b892b06d6 0x262406d886510e2 0x196c04189790182 0x219419280328cef)) (q (w 0x33dc20f836b07fa 0x345c0618cb90992 0x220c09781170326 0x1b52019c2f30262) (w 0x36c079874700be 0x106442c803310e2 0x4bc00380990cee 0xbcc3c381311106))) (q (q (w 0x3ec3e080f70fee 0x21ec28487351326 0x64c0cf80e901fe 0xce3a8865d0cb6) (w 0x4bc0198db70011 0x2272019c2f30f0e 0x287406d83470b1a 0x36c400480f31312)) (q (w 0x4bc09880830396 0x27620cfc2f30f0e 0x36c50e819f0b1a 0x36c400480f31312) (w 0x4c409780830396 0x1d1a0cfc2f30f0e 0x367442a4419800e 0x26bc3de89a101b6))))) (q (q (q (q (w 0x1cd4450871b08ce 0x19de32e865b0a12 0x197416685fd1b1d 0x214236ac8850326) (w 0x145c57188570c86 0x1514192852d10b6 0x1cd445086770daa 0x197432d81930a12)) (q (w 0x2fb44c78d9c8cef 0x21743e28893064a 0x3ec0038677110e 0x1f5c28487350e36) (w 0x3fc019819f025e 0x45c179813101d2 0x196c0c982eb0f0e 0x21d233bc7510cba))) (q (q (w 0x14bc2a3842b0c7e 0x1f14192832908ce 0x64c32e888710ba 0x30c2158cb88dab) (w 0x1ef4193863f10da 0x18ac2a2854f10aa 0x19dc5c582790daa 0x1c9c38d899301f6)) (q (w 0x1ce445587351142 0xcc0cf87d70a12 0xbcc09880e901fe 0x64c1758787022e) (w 0x1f4c3a8865d0cb6 0x1e1c098812f0832 0x3ca0cfc19f05e6 0x50c12f43279312)))) (q (w 0x17042dd862b0646 0x196c2a289af117a 0x22844e188ab0fb2 0x142439a873b0e72) (w 0x64c32e865b0fae 0x3fc0198751022e 0xbcc3c3813101d2 0x19c2eb0fc2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(13,13423141001),(14,14429921343),(20,1121528813870252208),(25,792729747523625019),(41,11551246600748210706652268498372425493479450140638137706602555),(43,101716906614955),(77,7160007531152248088733600763568157),(81,916177787583101432530488442964),(90,47189460052425859839010432891090083866),(105,707150362641645626),(107,3121499),(116,12885418043),(118,68010121106633110146613403),(133,1427402879245769239351393209920640575772950575),(134,222104838832168),(140,31131758528153741401669642),(141,13208413748962376736809),(143,34156102444244795325546544),(158,1835103),(166,1080959577744744497),(180,17531121683048928624328710),(181,32038452901873012317683722),(187,7600842269375557877894),(191,299616552525276953219219030072),(200,7708226808319567020413126003294265),(201,5973205051),(204,126034501461787381667807244),(207,6494042124698884988957),(210,1121529363693281496),(246,33851841631294956146851856),(263,1080969475564880016),(264,267427390867306543559053910042),(267,1414162722278776874),(268,1666395090622799925),(274,874022241984781910905847275549),(275,13355929156955920621615),(283,56826413423925238221193362),(289,3579078221850571399216),(291,136354475982937),(292,126034796609696959604080660),(322,2361439976303886696488),(332,136352328261814),(334,136351858475181),(337,8486475169637231820934),(338,7505387856700126030729720984199195),(371,105565801365660),(372,9187347846252058771629),(377,12214329403),(380,14351855154360691900462),(389,34156102417208352006447121),(395,216059672625224),(403,7932924207195684454463),(404,100949106390483070995275783),(406,25995004526041467670028294),(407,6937391252185562137352696987500616),(431,29017319088589939268976656),(435,106115154436265),(438,27506161805062804009533446),(441,127007620407462),(445,32039633624114613744893962),(446,55497418992198156086805039802011418694),(464,14020102016151365050397),(473,75264561576132710451806408),(475,74962293209700666021634215),(485,13355925639),(496,1085496714625130601),(506,132505111232617),(510,532377693172998648643257163910),(512,1121528814205788361),(513,116562259992721),(520,1085484072456257681),(523,1080981022584717456),(525,8265100726655300206736),(526,1080987070167130256),(531,104575551798932480008347677),(550,1089999768187879590),(558,134706416558269),(564,12618090910408166268950),(580,4427619445341766123592),(582,118210789073042),(588,4280081522647210885149),(589,136354476007638),(591,36574175471422335386845231),(601,1053963822531436699),(602,96768768655499),(604,8486511180284925698087),(624,1085481323139809415),(625,616566985867583821208428748859),(626,123709890822301),(629,123160135155868),(630,12987016787982040104977),(633,100949106403997718168330257),(645,1085496166949920910),(654,1589832798050156604),(678,34456489031063754745643026),(680,4464621032526035189812),(681,33853797224871843798024232),(685,1085496168560591049),(695,9150666051479267508390),(697,567652471836961079992657672206893076668498),(708,828762948294213779),(719,14610325769466728251436),(722,968389382633021583),(727,4868357717036257187313826014961678),(737,9187577559523492823249),(749,63145348290971401981518527232611934237),(759,134704335896755),(781,136355885252793),(790,75264635363083714307678375),(796,1121523865061097589),(815,233105055793214),(826,213856219643910),(828,216055242899462),(829,213308745809960),(830,3099395317540793450536),(831,222652312666118),(832,224851335921670),(833,224853617901608),(834,3449143),(835,4169446089803314978833),(836,4722803383716721328190),(837,3547451),(838,1670905838284144700),(839,3514641),(840,127008023109774),(841,3186971),(843,3318043),(844,3514653),(845,3547421),(846,218256548134952),(847,216057524879400),(848,237503102304318),(849,132505110650929),(850,3187043),(851,118211392684167),(852,3186983),(854,1094503917571219657),(855,32038674276311596202786826),(856,9187568538578664890567),(857,792729753094414482),(858,3350827),(859,3187015),(860,11843088944889862635558),(863,38689094494803009225408526),(864,1121528813870399654),(865,3547439),(866,118761685901447),(867,936862535503962251),(868,1121523315976249510),(869,218258695880776),(871,2332742052302514354012721793777678),(873,3547447),(875,3350841),(876,3383611),(877,153522700935622380045549748238),(878,8634112159971199967296),(880,1711498159119368252),(881,222656742391880),(882,1441187618846343216),(888,3547457),(889,11585037195888474431514),(890,9187577558970179969199),(891,12987489730266156245072),(892,53332421574718),(893,1824024375511933004),(894,224306009833544),(895,114363102478407),(896,1794106),(897,21269980672137193424543189720009203790),(898,9187564044322335940742),(901,8486321992267675230262),(902,133602945056915),(903,9039994569494434865294),(904,3481935),(905,3514703),(907,3187027),(909,3383639),(910,27506309415048039130251290),(911,3449175),(913,3514711),(914,14698004614),(915,3383643),(916,3416411),(917,1532018),(918,8302021236950171861131),(919,3514715),(921,100949254004974105169363023),(926,3023201),(927,227808473316528056540720521230),(929,74962293200719307437859016),(932,100617260753031),(933,8744810635517526139046),(934,614088082036018856737071554698),(935,3481959),(937,41210611515357174235194101005401153553),(938,36574249303445074409619530),(939,198467486580808),(940,198465338834984),(941,2292179712603247737977171568050193),(942,3416427),(943,74962330049164861983269010),(944,1085494518957662409),(946,3121521),(948,1008911882197885072),(949,810744151671111819),(950,13577312604388663763017),(952,121510465020114),(953,3416435),(954,3449203),(955,36272091640008665385730100),(957,74962293200719307437867208),(959,981884786002575423),(960,36574286124867380446748728),(961,3449191),(963,792729752825225275),(965,11584965139944509423645),(966,299616552525281457370682630206),(968,209465555796030),(969,96718788228421268221132829),(973,4722789856972907184176),(974,3383667),(975,4722888959806357078078),(976,230906032537662),(977,1085489020191482032),(978,316947410474810426097557692478),(979,6789226075725338370219),(1024,4746653365566915461945481910894726),(1028,869298094457921712),(1031,127007553347719),(1098,8264925050529462878257),(1099,864786795631353905),(1100,100949475365906288218857546),(1101,14832836817),(1102,8634058125027780444298),(1103,1612398074985767010),(1104,3383655),(1105,1966209),(1106,9150621011627119288416),(1107,126451958292585),(1108,423374103261872157),(1109,3449209),(1110,3088705),(1111,3088753),(1112,11806425166163170754577),(1113,1117015867454554321),(1114,1058466322915647630),(1115,3383599),(1116,532377693099126095157325324426),(1117,316949224343182218854134317112),(1118,13872496542763753201752),(1119,227057741840446),(1120,986404880519880904),(1121,38690090862203211029659704),(1122,194072393007166),(1123,4722803383716452892734),(1124,299612925378797641322641948710),(1125,8855473062466563088465),(1126,316947410622438425180156444710),(1127,1094475326778589318),(1128,207266532540478),(1129,36574286196931022201487422),(1130,12282380345),(1131,9150666051479267770566),(1132,1044962122311065775),(1133,977397681265098894),(1134,279806791001833873881163767822),(1135,202868486029374),(1136,1053962173196869770),(1137,4908912632723615355678770016403624),(1138,3023121),(1139,1058448728514674830),(1140,91277699689437103546294314),(1141,279806790595928940866865324046),(1142,13613976375965979590694),(1143,96718788444595699803684911),(1144,235304079048766),(1145,114363101986887),(1146,8486322025257252274310),(1147,105565599940671),(1148,105565600006207),(1149,36573880323514957748928556),(1150,91277847263391892245962766),(1151,968389932053233811),(1152,240188780772721979184090939440),(1153,911162559004888571988586995760),(1154,8356652372349728772538716756885552),(1155,121510599155912),(1156,136355079839911),(1157,1035943925054292115),(1158,132506722082992),(1159,14430118089),(1160,4746653365566915461932287771361414),(1161,36574175489444981777039408),(1162,8892366588004559020166),(1163,2629947),(1164,842269349062525062),(1165,38689611161288901929926716),(1166,12885418031),(1167,11806492703664571375664),(1168,3514721),(1169,38689205292378636128141329),(1170,103916399558813),(1171,3121473),(1172,36574249204342790111494173),(1174,2842939),(1175,3416379),(1176,10537361542),(1177,1013431426891784399),(1178,1040449725382910154),(1179,986406530055225478),(1180,1094495120471548102),(1181,981863339888590894),(1182,119861130412127),(1183,3481903),(1184,28714386544804445347258382),(1185,8264798949191549976654),(1186,113809252540550),(1187,1008884938055467054),(1188,123709286916303),(1189,1103483076057931942),(1190,14698111110),(1191,36574286084320138648584248),(1192,316943783365179566349508534286),(1193,26599578134329822517215302),(1194,127005875388591),(1195,2892119),(1196,3416445),(1197,9150593972441799458873),(1198,4427475312559356477480),(1199,1013431426891743432),(1200,106114953126063),(1201,113811266068650),(1202,213310893555784),(1204,120411020517523),(1205,102814740201606),(1206,12550627462),(1207,11745312907),(1208,12550791307),(1209,864771402401169472),(1210,12886327359),(1211,9187347846252192981163),(1212,13892968602),(1213,98416693690502),(1214,1085473625686343855),(1215,1794162),(1216,106114751783024),(1217,34156102444244795325382673),(1218,986402131471908998),(1219,75264524669134861514440876),(1221,842273747645841542),(1222,109411206029450),(1223,9150283194377475915866),(1224,1121528814071316649),(1225,3383631),(1226,2892111),(1228,16644833409),(1229,1085494517078286505),(1230,1085473625149415592),(1231,1040432130981970062),(1232,8929260079443331440723),(1233,8486340029205837258813),(1234,8929206021953145167936),(1235,783712101432008750),(1236,1053928081825734717),(1237,8892344067255361183910),(1238,1058451471387484224),(1239,13208413754460270542886),(1240,8634085096041432768608),(1241,102816149790859),(1242,842269348727054478),(1243,118761685950611),(1244,9150670557827942449320),(1245,69521130766643865874161798),(1246,869295345141883022),(1247,132505715417264),(1248,72543814295617704243101838),(1249,3481969),(1250,9150593984535890436142),(1251,123159933321309),(1252,8892371093803075444872),(1253,131957301846188),(1254,3383659),(1255,38689906295681632461873181),(1256,1715928639545819174),(1257,1053963823470960778),(1258,176480206962750),(1259,96718788228421268019732497),(1260,8634058125027579388042),(1261,8634058125027579117706),(1262,132506721845357),(1263,130307833077932),(1264,1085496168627437740),(1265,38689795673765634493628464),(1266,74962293200719305290121384),(1267,7084382987553988771984),(1268,14056995480657270898744),(1269,8486484158686758821927),(1270,255044362479333145473217339406),(1271,3039601),(1272,13892731023),(1273,15200693644016407478328),(1274,121510465020051),(1275,1049465171377447046),(1276,981890284097585215),(1277,98967926169768),(1278,316932297389292601654840262682),(1279,284754923422195783419971215386),(1280,101716906614956),(1281,3099395317538511470598),(1282,6862837375892594237487),(1283,32340684347767820887670790),(1284,71333560143779537458888844),(1285,13892706350),(1286,316949224343263289145656016946),(1287,1053962174002225353),(1288,91277847263391892178780174),(1289,38688024574640084908064782),(1290,32342270848831749764554766),(1291,101167352037427),(1292,14020102020550821240892),(1293,1666398390298755122),(1294,8486466158039661658246),(1295,69521315265629591570571398),(1296,8523413684433464967302),(1297,8633913992245169733770),(1298,136343804387383),(1299,292766414593671194),(1300,596745436469367255078037430428),(1301,8892199940523017183388),(1302,9150422825756194070571),(1303,102261762416683),(1304,1878064824006098994),(1305,1441187618846269457),(1306,132505379938511),(1307,1035947225669755014),(1308,1711434386572542012),(1309,13651113095330943262770),(1310,13208332681418425950255),(1311,34156102421708652494954522),(1312,1058466322848465038),(1313,96718788480624496822640688),(1314,13023977843318680387640),(1315,111225898279992692725637137),(1316,113643491664804369251631160),(1317,1035925232752582790),(1318,96217066496138),(1319,1711429987989159996),(1320,3481963),(1321,103915594293390),(1322,96218677321870),(1323,94904919870141509616984090),(1324,13355929156954310008879),(1325,2974007),(1326,1103514963975757970),(1327,869298094457880745),(1328,100949106390486919353589774),(1329,1103514961828012178),(1330,38689094494810157191938090),(1332,111225898279992691517685777),(1333,8043645160598039691326),(1334,12214329391),(1335,1085491220020134095),(1336,129204361674891),(1337,1080943079768596527),(1338,1085496714558021774),(1339,1843264),(1340,12349530163),(1341,121510666248348),(1342,1013428127752904908),(1343,1035946125889749135),(1344,1035946125889749126),(1345,116008879734918),(1346,118761685901513),(1347,123709488226505),(1348,1013428127551553739),(1349,1657386792460615728),(1350,73148498426729119146459270),(1351,1040449725315760270),(1352,1013431426891849928),(1353,864776894657568827),(1354,118211594215559),(1355,121510599164104),(1356,114363102478511),(1357,936862535503896711),(1358,1085485721589465289),(1359,8855301946026721869968),(1360,9150670557827942711496),(1361,134704738697416),(1362,123709622509772),(1363,118211594543239),(1364,136904298930380),(1365,1116998273120764077),(1366,7084387452663326171179),(1367,121510196502728),(1368,1121529363693240532),(1369,123709890977992),(1370,136903694032953),(1371,9187577558973267247304),(1372,616566683083154481839636349067),(1373,1558298803491651610),(1374,1914089222441615402),(1375,113813011087535),(1376,1085491219147604166),(1377,1035929630799093894),(1378,8486326530506415726726),(1379,1035928531555958918),(1380,14631419999),(1381,1117012568180719711),(1382,132506252378321),(1383,133603213631654),(1384,100617260679225),(1385,14630510679),(1386,56221692228169096970223754),(1387,14362984543),(1388,1053959974374162527),(1389,963883579619401744),(1390,1080981572138434655),(1391,14631485535),(1392,114852122309487822994112541),(1394,1058466322915647686),(1395,119857237205085),(1396,133056142303399),(1397,869296445190447279),(1398,101167352160403),(1399,4464630031477811691576),(1400,4722803383716721393726),(1401,38689094629935189986885658),(1402,38689574245281106435366974),(1403,436899197137535038),(1404,136904298914002),(1405,594258371686818441849926778942),(1406,1441187619047669789),(1407,130307833176236),(1408,1630365194696540234),(1409,1085496168627806416),(1410,8892375597952793968813),(1411,129206845071506),(1412,127008023134415),(1413,8486488679886492393677),(1414,114363102093451),(1415,38689205310399632647012378),(1416,1008892084880941117),(1417,4908912633630383511871285630451880),(1418,1085497818096238760),(1419,824257699600760999),(1420,13577312604388730871887),(1421,1085494518957400233),(1422,106390194929471083827028041),(1423,228707009282110),(1424,4722803383716452745245),(1425,4722803383716654284862),(1426,1855553423006335036),(1427,1121502422705299632),(1428,38689094494810157191938074),(1429,38689094494809606832078874),(1430,114363102478471),(1431,284757342233196325944452268046),(1432,1085491219147604103),(1433,8486466158589753508040),(1434,75264635363109005894017224),(1435,1121520017039089872),(1436,128104850071694),(1437,130307229155533),(1438,13208413754460270772294),(1439,100617193595046),(1440,1121523315976634537),(1441,833264349233897640),(1442,1044962122311065769),(1443,1121523315976364201),(1444,8560329705974331457736),(1445,1040455772629418119),(1446,1121530463808970968),(1447,936862535235461255),(1448,15200693630821596889168),(1449,8671005660219488985293),(1450,1080992019110232231),(1451,1711502557165879356),(1452,14630527069),(1453,9150593985088197378248),(1454,264948488252807814149484716046),(1455,132503232192657),(1456,70730683825120790760251596),(1457,1040450275608510671),(1458,1121528814205984976),(1459,1612380482799722594),(1460,100953275899619967203147855),(1461,1121530462130938039),(1462,8634058125577939419334),(1463,1085496168627699916),(1464,1842007985816502312),(1465,102814740267142),(1466,12550520966),(1467,38689611147776452572176413),(1468,9187573055923462799573),(1469,190773858123838),(1470,15680308985535077679152),(1471,1053937981860438159),(1472,4722789856972907151408),(1473,9150512881256066981969),(1474,596758433233301074223645048888),(1475,981886983818403975),(1476,264944558653512676857186967592),(1477,133603012305043),(1478,792729752087707787),(1479,12281389107),(1480,133605092802707),(1481,127008023134343),(1482,9187573055923462873301),(1483,576949579437753854169768378502),(1484,1441218405574623285),(1485,1855553423006203964),(1486,136902151184556),(1487,1089984367642452046),(1488,69521130771167260804972683),(1489,4746653365566915466453483746058440),(1490,2596428236361126785952045410631750),(1491,16242204843),(1492,9799082127),(1493,1666466560019808338),(1495,990912328639266950),(1496,4169446102999400841278),(1497,13577312603838975057999),(1498,75264524642109967228846280),(1499,14497275987),(1501,316946806048744554688426770480),(1502,316946806048744554688426737712),(1503,8264979100320718872634),(1504,73148498570860252624249006),(1505,14430126151),(1506,136354476007629),(1507,14020070494803673833564),(1508,856719797112265680849350508615),(1509,9187573052624927908041),(1510,132506990485703),(1511,132506990485680),(1512,12322848430735546228806),(1513,1094475326778867880),(1514,1117015867454554311),(1515,14497275975),(1516,1630361895557636173),(1517,14056995498251604688984),(1519,134702188298408),(1521,127008090284167),(1522,15200693613227263066160),(1523,101167351947411),(1524,4722789856972907175984),(1525,1085495067505197165),(1526,103367400792108542938767439),(1527,114852675774858779662188601),(1528,13577380161131920359501),(1529,16241336437),(1530,1666447868389384242),(1531,111838699131638170830815314),(1532,3984933620767533785117),(1533,8560329705972183711912),(1534,1089973376687325330),(1535,1089998115900416135),(1536,136905573728345),(1537,136905574121529),(1538,1121528814004502732),(1539,136903762043084),(1540,1121523315976560841),(1541,8560329705974532849870),(1542,1085481323207401670),(1543,9187568552323835470040),(1544,1121529364297220297),(1545,8892389116998885998797),(1546,9187568538578664751284),(1547,11806492703664705593400),(1548,175926223003696),(1549,1121529362619441353),(1550,17531343052985563827470346),(1551,38689906390261073732845630),(1552,102816619479187),(1553,134706416484541),(1554,7858853456289592868936),(1555,1121523865061089449),(1556,7084346957107501006992),(1557,1121520016703463627),(1558,13577871061738244931632),(1560,842273747646120104),(1561,8523238035801458966695),(1563,316941969976585272188461465626),(1564,132506721845329),(1565,114363102445743),(1566,1085495067303846033),(1567,1085496168560664777),(1568,5050926655379651698099137940234454),(1569,869297544769175725),(1570,133603213639863),(1571,8929278093848888074374),(1572,12987084341976450662429),(1573,1044962122311327951),(1574,8486479672687237652682),(1575,1121515068766748853),(1576,134704336044232),(1577,32039633624114613744893979),(1578,1121523865060548665),(1579,34156139337734042256015377),(1580,936862535503929483),(1581,59485062437019035034756677438475403335),(1582,1842034374364004401),(1583,1049453076279804105),(1584,1058460275534053515),(1585,133605160050835),(1586,1085496168627699915),(1587,9187564043225576104141),(1588,1058460275534569670),(1589,9187564044874642219212),(1590,1085495067505270953),(1591,79172421296209),(1592,133606837706953),(1593,1657386792527921232),(1594,106390195037559124554080336),(1595,66499000721098271890817167),(1596,113813078204570),(1597,8117553796213210931354),(1598,13355924648406880313355),(1599,1040455772629557383),(1600,1044962121035997319),(1601,1089990971155439762),(1602,9150666047630373167248),(1603,127008090284239),(1604,11677458491),(1605,9150666051479267909830),(1606,100067437764751),(1607,1121530463137489065),(1608,423374103060561962),(1609,2596448044912654372142095438168120),(1610,13023977838920633810992),(1611,316946806048821131826755403793),(1612,12618090910408166268998),(1613,36574249190831991229481016),(1614,8966090515553747280019),(1615,12802319643320634392602),(1616,134705007132872),(1617,15975159623998677270554),(1618,8892375600151817486536),(1619,1121528813870399686),(1620,1121523865061171369),(1621,3984933617467858059293),(1622,106115557187752),(1623,134706416525492),(1624,9187568547375093317812),(1625,14020966698481915248693),(1626,1747432393037717551),(1627,1819489987075645487),(1629,106115557032093),(1630,8892398111550401233038),(1631,1085463729074946190),(1632,113811198722191),(1634,70729023428980979902234762),(1635,9187564045425740357849),(1636,13208337187767973437478),(1637,15532735037343984844888),(1638,13023824698389683585038),(1639,1049465169229701254),(1640,1040428282691272873),(1641,11585037213481465929757),(1642,968388282986668167),(1643,1896072624640639014),(1644,9150670557827942441133),(1645,15975159617400802197518),(1647,8265082710607321956496),(1648,113263389532298),(1649,14698045582),(1650,8929206034602898112647),(1651,1117015867454546120),(1652,1040455770549117063),(1653,11179006164834193850394),(1654,130304208887976),(1655,1089999760805240938),(1656,14020102020550418202669),(1657,8486488680436113498246),(1658,127005942538415),(1659,29319808793404828972982298),(1660,9150666050929376960608),(1661,579423948506660096513974591622),(1662,118211795869831),(1663,67707557569739948162424879),(1664,1630427866859126826),(1665,8892118868581959295122),(1666,1040455773166624934),(1667,1089950282781990928),(1668,1040449725651321031),(1669,69823804979453883109982342),(1670,100949253964441708053258310),(1671,15975159617400802197542),(1672,11745247375),(1673,1085463729074913426),(1674,93695994050526330485137446),(1676,977399330801049742),(1677,1035941725024346255),(1678,69823804974949734867583110),(1679,1094503917571063974),(1680,1085473625619234989),(1681,73148646153818941439819930),(1682,8486466149785069477952),(1683,8486339975326613233703),(1684,15638126793),(1685,1121530462130905270),(1686,73148498426729119146459279),(1687,14429134919),(1688,127008760782983),(1689,127008090284233),(1690,1053944579802652841),(1691,100616455282835),(1692,6862977020473640075402),(1693,264948488215860274008162443278),(1694,127558852501670),(1695,1080977166776803345),(1696,4746593925704502560102323145138234),(1697,1008891537675518010),(1698,8966153565948462915718),(1699,537330963897042314827213799568),(1700,4908922546520758439733136129736842),(1701,1085466478122492072),(1702,1117020816129319080),(1703,1085495068646342832),(1704,132503232192687),(1705,1581072),(1706,1062978720112394410),(1707,11745312903),(1708,9187577558973266985127),(1709,75264561576132708304060583),(1710,1585329197751697487),(1711,111225898316026438285582384),(1712,111225640025577860217970735),(1713,1085496168560730313),(1714,1121528814205984944),(1715,1085491220020134100),(1716,104576031423286146071388186),(1717,4908912642396202648349303235002568),(1718,131957033476281),(1720,4746653366473757432139193024839814),(1721,15033958529),(1722,118761685573767),(1723,74962293182682366792278184),(1724,1121523865061171383),(1725,123159664599129),(1726,136354474958935),(1728,102816686727315),(1729,70428415436174596618125454),(1730,101167352111273),(1731,1121531011081502901),(1732,616567288431688176168523645072),(1733,114363102257227),(1734,12214345791),(1736,51681409065008),(1737,136903627759817),(1738,38689094508322055585660957),(1739,8929061901823173083271),(1740,284755528844466903999616098330),(1741,1261583),(1743,32946327979816186408239144),(1744,13208386729564038815782),(1745,279807396055062014500664606760),(1746,9150454358654328373421),(1747,128106460790951),(1748,7600761199081552486428),(1749,316945295002213565533790887965),(1751,1067481767030907018),(1752,11476779147),(1753,103916198355125),(1757,990912328102002771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4c03b832705e5 0x4bc0cf80090066 0x3dc3e382f30f0e 0xce17a87c901d2) (w 0x15520cfc6ab0241 0x1fc270425f8eb2 0x9d4097800885d7 0x30c2648c3685eb)) (q (w 0xbd41c48841064f 0x196c57680f50fd2 0x20f417981930cba 0x32240fb81f1022a) (w 0x10661b582ed0066 0x2322215cb0d12f1 0x1d3408b88450a8a 0xbcc0c982a104ee))) (q (q (w 0xbb442682791912 0xbcc145824b0856 0xcc0fb81f1022a 0x10646448c3b0642) (w 0xbb43d9883d1532 0xc9c3dc44199912 0xbd407b83890f56 0x64c32e865b0b12)) (q (w 0x1ed40fa81ef05e6 0xdac644803303f6 0x7ec3da8a990622 0xcc1f983e30832) (w 0x1eca193c3d71912 0xbd220cc7bb01fe 0x7d418884e18b12 0xe1c511455583de)))) (q (q (q (w 0x19de00480e3025e 0xa7c210861d00a5 0xd1c089871d06b6 0x740988213107e) (w 0x9c413b88410296 0x19dc00280ab01b6 0xdac4bc80f90182 0x20c61d8a990642)) (q (w 0xfc42aa883d1086 0x64c150841907ce 0x322401982f305da 0x14e19383d70b62) (w 0x14c0fd80fd1085 0xc9c644803305da 0xf9c215883c80a7 0xbb442180fd0f66))) (q (q (w 0x1066644832707ae 0x1062210c2590c69 0x214a2aac05301fe 0x15543dd83e70856) (w 0xcc029841903f6 0x14e19383d71912 0xc9e3dd83e710a5 0x106631a824f04e1)) (q (w 0x1d9a215c2cd1471 0x190c43a45559996 0x22142a288928cef 0x32244b080328dab) (w 0x196c2aa85c08e3b 0x14c01981d10326 0x1d1e097826c8aab 0x1f3a3a6cd1d0a81))))) (q (q (q (q (w 0xcc17982ed15d6 0xe2c50e47519912 0x2f9c4bc47678006 0x69c4e5478785ea) (w 0xe2c6aa8a991193 0x422495c0831b62 0x2c340658cfb012a 0x24ac041800301e6)) (q (w 0x270431d49678f0e 0x25464480830b62 0x144431d49898066 0x18ea4c4c3c51312) (w 0x26245b68ba106b6 0x259c50e8b970706 0x1e1c0018db11256 0xcc179883d0106))) (q (q (w 0x24ae17685b11912 0x1ccc4c987631515 0x259e029803303a2 0x4bc54085ef0c59) (w 0xbcc150827104ea 0x9d22f7c5b11912 0x270c6164989837e 0x119c1b587210b1e)) (q (w 0x18f44d6852312a6 0xc944b388471312 0x24ac1da85ef107e 0x64c32e865b0a4e) (w 0x322401981d105e6 0x17be176884100a6 0xbb42f78cf51089 0x3ca2f7cc8905e6)))) (q (q (q (w 0x1c86644807701be 0x24ae13a81c30e49 0x24ac4b3c00505e9 0xbcc01985ef0e42) (w 0x1d44176884d1912 0x17be2c98c5685db 0x1d44179872109c1 0x322417681f503de)) (q (w 0x138417947218066 0xbb40fa81ef0ea2 0x11ca270c0331912 0x21a41b583fd190a) (w 0x107c21480c319ee 0x16c407b87530ff6 0x1f1413a800300a6 0x21fc390887503f6))) (q (q (w 0x454116889301fe 0xbb40fa84e103de 0xbcc13880331912 0x2f7c31643fd8ea2) (w 0x7d413a827107fa 0xbcc3a882ed03de 0xbb62d88c890066 0x21f445285fd0aa9)) (q (w 0x1922176c2ed0c3a 0x16fc2c883fd9aaa 0xbb4284873b1386 0x8b407980df0092) (w 0x33d413a8271037e 0xa8432e865b0512 0xcc0e882f30326 0x322403b80ff00a6)))))) (q (q (q (q (q (w 0x32240fa81ef022a 0x2bb417a40538066 0xbcc029871d0512 0xdc425640539912) (w 0x14e02980e88327 0x219a176c5f90fbd 0x172454c42f38bfa 0x15fa270c53b0e9a)) (q (w 0xf5c3bd455586e2 0x1c7606581088c5b 0x3a2390c01d04e1 0x14c0198c891302) (w 0x14e157826c8067 0x25a074c1730391 0xcc3e6409780ea 0xba610082e8855f))) (q (q (w 0x2c3a3a8c20514bd 0x194a3a9c41f0182 0x196c2c9851713a2 0x16a402c81aa90cf) (w 0x1f7c2fe87e080b3 0x2394046492b8c82 0x26060f78c4291cb 0x216a4c4c4550c31)) (q (w 0x223a4cbc7c307ce 0x133c43a49ad8bfa 0x27bc2de49d18ff6 0x196c28b85450bbe) (w 0x297e0c68c1c93df 0x317a533c5d71601 0x189a571c56b06c6 0x8c1e94aeb8a8a)))) (q (q (q (w 0x2d5e5ab8636961f 0x1d9652787651515 0xaf25d6c1ff0395 0xaf216ec2dd0452) (w 0x30c413840d181a2 0x2a2a5eec12b1773 0x2f7e1f985070e7a 0x2a5a506c65b1419)) (q (w 0x2a5e239847706b6 0x9d201ec03d0355 0x35416e4be1803e 0xb76096811481ab) (w 0x219e2fe854510cd 0x30b61388c3304e9 0x30be33087911471 0x1594619ccb11af1))) (q (q (w 0x30de0fa8cd0986b 0x18ea5cdc8bf1735 0x321631a8c5f995e 0x30da644c2950ac2) (w 0x12c2704caf82f6 0x20c4cf81cd1446 0x14945ff81310e9a 0x1a3634685de89c3)) (q (w 0x32e647887130785 0x226c2298b6315bd 0x24ce09e89491266 0xe9c5b1caa5190d) (w 0x330e499813d126a 0xc7c19984b10799 0x2b7c26d84dd1997 0x24ce09e89331986))))) (q (q (q (q (w 0x35543ee85930fb5 0x256432b85910b96 0x284c18381590dd2 0x3fc3e782d303b2) (w 0xd7402f80730f52 0x2a641e683d10f92 0x197432c84c10962 0xc7c26f87c71266)) (q (w 0x330e09e84dd09b6 0x1b9c4508bd70a55 0x311c3e481d9060e 0x175428b81a50a86) (w 0x24cc3ec865d0cb2 0x1f3c362857105a6 0x1f1c07e87a901fe 0x330c56f849101f2))) (q (q (w 0x19043e64bd7827a 0x1b9c36c8cd3188f 0x197432c81d9060e 0x3ca668c7cf05a6) (w 0x20c54c83a70966 0x2f5c3ef8cd10f92 0x1ea407c87c70ae2 0x1f5409e80ff01fa)) (q (w 0x2abc54b4bd79986 0x1b842c74cd1874e 0x284c374815912b2 0x1f2402f81d91466) (w 0x1f346688a9907a2 0x1f6c31e86450a46 0x1ea43e782d317ae 0x3f407f87c714f6)))) (q (q (q (w 0x4f432c84c101f2 0x1b866618adf1266 0x1f3c3e381d91251 0xc7c3ef80ff09ce) (w 0x2423989f5087a 0xcc403980790f52 0x2a641e683d10f92 0x2b7c36287d50cba)) (q (w 0x330c37087e10a1a 0x2a1c66844e7827a 0x4f46618adf09ce 0xb4c0f58bba89cf) (w 0x1f7a370c65d0cb2 0x143c27349338c7a 0x249c51c44e7827a 0xb4c0ec87e1060e))) (q (q (w 0x1f3c3d487c9034a 0x3cc07f806900ee 0x130419c835d0012 0x137c3e3865d0cb2) (w 0x137455284db063e 0x1f7c21d84af027a 0x13ec3e98ac90872 0x2a9423a84e70fa2)) (q (w 0x1f4c09e8ac909ba 0xce627387d109f6 0x11ca257c5fd12fd 0x13743e98aa50672) (w 0x139c3e88ac909f6 0x47440c4339827a 0x333428144df90aa 0x2fea273c06506e2))))))) (q (q (q (q (q (q (w 0x132427345038ab2 0x20c441787b11056 0x139e09e88350fce 0x21aa493c51710d9) (w 0x98a4fac85306e2 0x145c08e822714b6 0x1d5a52dc22105ee 0x5142ab839b0892)) (q (w 0x15fc2f185df069e 0x296c0da852d0a62 0x1d3c49f851702c6 0x1b343b986d114a2) (w 0xbdc08e822104c6 0x1b36032885a8737 0x1a22368c2550229 0x19ac46347578cd6))) (q (q (w 0x2eee0198d1494b7 0x1a82589cb1304e1 0x4744434bd79a1e 0xf942734cc3904e) (w 0x139e3d884fd1056 0x33361ae83651271 0x334601986630cbd 0x186a594c0331651)) (q (w 0x76c1834cdd88b2 0x87e10f826899ef 0x2822600c5fb1801 0x220201dc0430076) (w 0xf041df832506e2 0x29cc44b88489413 0x208408e888099f7 0x2242687c1bb11fa)))) (q (q (q (w 0x2e0268ac6710cda 0x360417a4d1784fe 0x2eb26b7c9b31a3b 0x44c5554d7f80e2) (w 0x198c1f389e29557 0x327e64f84aa9b1f 0x1b8a468c8d10c4d 0xb3c5b84d9d89a2)) (q (w 0x2fc61f48bf096e3 0x4526d6cc5d0ef1 0x1bf26dac1f103ee 0x1832268c4d309a2) (w 0x194a6d6c2451b5a 0x121c58e4db796e2 0x36762698d9c963b 0x97a5a5c1331695))) (q (q (w 0x3c0924db9828e 0x48a007c1b50372 0x2ce42b741238026 0xe460e41258a76) (w 0x19ec354800e8073 0x3076528857a801f 0x72a6dec4c70a0d 0x34c43a64dbf80f6)) (q (w 0x370e09781cc9b83 0x2fbc5784dc58102 0x1a0c26888bf0f1e 0x1cd45cc8305163a) (w 0x2fbe45f86e7117e 0xf426e3c24715e1 0xe1c5984dc98712 0x37362ac86349b97))))) (q (q (q (q (w 0x167a364c1290d91 0x6844f0459f8d3a 0x30746684dcf9aca 0x328c3504dd18b26) (w 0x374e47d852c9947 0x12724eec54313b9 0x8c1ea4dd588a2 0x37660f58a689baf)) (q (w 0x1fb426a83e50d11 0x195c2ba84aa9bb7 0x2e565ca8acc8aeb 0x432585c3f91615) (w 0xfcc6de4ddd9b3a 0x74448f4dbd8cc6 0x934125897c9bbf 0x378e00f8cce9bc3))) (q (q (w 0x144a6f2c033117d 0x13242134de79292 0x37ae354867a9bd3 0x353a5fac5fb17e9) (w 0xcc52b4ded8ac6 0x37be2c985bc94af 0x29926f8c4c70ca9 0x177a532c03302c6)) (q (w 0x1d1408685190c02 0x37d60e881ba9be7 0x144a0adc15b0369 0x10142e84df788f2) (w 0x37ee6ce8cb69bf3 0x173c2e885a71809 0x30142068410980b 0x37f60b182a68823)))) (q (q (q (w 0xaac153809f0a99 0x1dac0e5409f8066 0x1dae28b8dd08a9b 0x35666ac824f1ab5) (w 0x33126ffc5170bc5 0x13045784cc5896a 0x2d160ab8b449c03 0x2962701c1db1b21)) (q (w 0x33ac47e4a5986e2 0x261c2e64ceb82c6 0x38162fe87f8930f 0x21d2703c4291435) (w 0x7645214e09898e 0x12041f2885c9c17 0x2232706c5050a0e 0x1f22707c325119a))) (q (q (w 0x45c0d88e11839a 0xc220d8c1d100be 0x385613e8e1383ca 0x1faa01fc03f01dd) (w 0x68c6b24e1785a6 0x2040e74e198352 0x141424087c49c37 0x36a463a4e0d9c1a)) (q (w 0x31d670684d50ff6 0x34fc3da83e30f81 0x36a61f986889a7f 0x2142706c66310f5) (w 0x141428484c707ca 0x387e2638b9a9c3b 0x10242b282070ba1 0x38860f881ca840f)))))) (q (q (q (q (q (w 0x28943e54e2382de 0x389e51287ce9c4b 0x7de0fb81270399 0x1702714c1db0f35) (w 0xc9446648df91be 0x1945094e2b823a 0x9fc3d74e2d83b2 0xc140ec8e2f8f8a)) (q (w 0x1943d94e31860e 0x383c4434e33907a 0x2fb44054e0f9126 0x201e40388031022) (w 0x1cf66ae873d1631 0x2c661f18c951ab9 0x1fda5f6c4c70f71 0xa0c5b84c9585a6))) (q (q (w 0x214406187ea9c6b 0x38e609682749c6f 0x45c71dc27904e9 0x18ea71ec1bb0612) (w 0x23bc64a4e3f8ab2 0x2dc42684e41860a 0x361e6c386369c87 0xfda722c14f04e9)) (q (w 0x22321fbc6cb0e2a 0xe5c62946cb945a 0x28b616287aa8e2b 0x345a3bbc3530eed) (w 0x38a2629c66d03b6 0x8845944e298ce2 0x434a80c49c8f 0x1fac1b887f48003)))) (q (q (q (w 0x1a562798886818b 0x2162724c3250a61 0x2172725c8570b26 0x3652726c81904fe) (w 0x6a44f04d958ce6 0x131c4374e4f8b9a 0x394e3cc86549ca3 0x1fa272ac6110c69)) (q (w 0x6a42e64e578992 0x383e707885c9cb3 0x20ea72dc11d1b41 0xe6e44688930736) (w 0xab23dbcddb0f6d 0x13cc3df42ad8d16 0x13cc3d84ddb9102 0x2bac41d4e5d9066))) (q (q (w 0x2232575c833106e 0x21d272fc83b02c6 0x20ec44687fb19a6 0x20dc0b188889cc3) (w 0x1ede3db884e9cc7 0x1eec193806511d5 0x44c1064e6590a6 0x58c36d420d8222)) (q (w 0x281650288368db7 0x1ea2733c517044d 0x141c3e88e6987ca 0x39b603287a89cd7) (w 0x1fea737c4d50f8d 0x13543f54e7189aa 0x39d626a87f69ce7 0x2bc273bc4c71cd5))))) (q (q (q (q (w 0xf8c3ee4e79938e 0x39f62838e7b8fa2 0x223273fc9c71b8d 0x260e3e288911306) (w 0x47e448811f1119 0x9c273cc4fd1cf1 0x1943dc4e8197a6 0x7740dd4e8390a2)) (q (w 0x3a1643887b91d06 0x1fac4288d9910b5 0x8944394d99909e 0x3a1e43a87ef10e2) (w 0x1a563e2869510d1 0x22ac3cf85b30c49 0x7742f745b38f42 0x131c5f68e5110e2))) (q (q (w 0x3a2622c84728bdf 0x9d423b80231501 0x3a361f188c69d17 0x9c2747ce770fa9) (w 0x14d423b4e918bea 0x17a431a82751d27 0xc4a748ce9104e2 0x243272cc2011cb2)) (q (w 0x128418f84750a6a 0x17e274ac7610402 0x17bc282445988b2 0x24d41d485ce8bdf) (w 0x322c23a4e9796c2 0x3a6e1d684e89d33 0x235a02ac05501dd 0x2c2419d8a0f0be2)))) (q (q (q (w 0xb844044a0f8c7a 0x3a7e1b584be9d3b 0x3a8614784191865 0x20b4431816317ad) (w 0x24d42e48c4a9d47 0x3a9609a80090712 0x3a9409c8d2d0d4d 0x8ac40481d11d46)) (q (w 0x149408b81ad049a 0x14946828d489d47 0x3a961e284be9a93 0x2a046a685d10c92) (w 0xc7408a82011a92 0x11cc1ad84a108ae 0x1c05580af08ee 0x12865fe8277000a))) (q (q (w 0x13f412386f910bd 0x3a9e577888e9a93 0x381274cc33b1d31 0x1fca754c8c309aa) (w 0x39c2755ce05117a 0x2242754c5051d52 0x221c44686cb0ed6 0x2a323b5c83b1126)) (q (w 0x2c3e5fe8d2d161e 0x1f0c3d885931ccd 0x2ee2733c7bf0f82 0xc4a5dcc28f05d2) (w 0x3a646a44df59bea 0x352632285250c8e 0x15ac18d83651829 0xa3c13882291866)))))))) (q (q (q (q (q (q (q (w 0x1f0468388bc982b 0x38e2465c7c51196 0x44461a4ead851a 0x14742824c35851a) (w 0x147644587f909aa 0x11da4f9c8bf13e5 0x27ca5eac47317aa 0xcec46d4eaf8a8a)) (q (w 0x2efe5df882e9d63 0x2782748c28f1d21 0x43c1028eb38aba 0x3ade21c8b089d6b) (w 0x23c449085b30a01 0x3ae661a8bb88a03 0x1f542fe84c70a01 0x14063f087dd0fbe))) (q (q (w 0x30ba6bcc5591af1 0x9645934ebb898e 0x36a43e24ebd841a 0x9d26d4c8911ce2) (w 0x15145234ebf9ab6 0x3b0632187d4948f 0x237a761c0230271 0x238c13848df8a8a)) (q (w 0x1f042c98d5e91c7 0x26b451d4ec58f7e 0x33ba763c88f1112 0x17f450c4cef8b26) (w 0x220c44288811433 0x3b2e1f98a8a9d93 0x1e7a766c1dd192d 0x54c29d4ecf8b26)))) (q (q (q (w 0x31d43db4153825a 0x39d23dbc8bf0e6a 0x2bc446388cb07e6 0x310273ac8bf0efa) (w 0x18f46bc8dcd1d22 0x35e627e8e7e9883 0x9d472c85f51d25 0x35e2748ce8104e2)) (q (w 0x3ad4748863f01ee 0xabc27e8c410c7a 0x271c1eb86889883 0x2c9c0d4863f0b9e) (w 0x8b427e81150402 0x3ca748c0f704e2 0x4e40018be101c6 0x2e2c74582750872))) (q (q (w 0x39647404e938f6e 0x3a447498c710ada 0x310662080f7035a 0x3102514c10f1451) (w 0x9c41168a29055e 0x15647504c4181ee 0x39fe3218e7e9d03 0x2c1a748c4fd1d02)) (q (w 0x2c2423a8451015e 0x23147354b078676 0x271c7488271160e 0x13f4620864301ee) (w 0x25141e848c5855e 0x230425f4985930a 0x185c05380af08c2 0x261406d8aed04e2))))) (q (q (q (q (w 0x2bc44e483d70982 0x91c24d87b7118e 0x192407b8bff004e 0x31044628e811d5a) (w 0x9346fa461789fa 0x1d0411c88c18d86 0x6b40428e6b000e 0x10ec11c498580be)) (q (w 0x118c7568b091d46 0x8e446086a09393 0x17c4e48085000e 0x9d408b894d01e6) (w 0x2ffc0d6861704e2 0xabc62088c50c92 0x1cd47378e6a8c2f 0x39bc34448c1917e))) (q (q (w 0x230458783d7118b 0x28ac4718aed055e 0x185c62081ad01ee 0x1eac1f987f68c2f) (w 0x18fc5078d789393 0x77426a8bde9883 0x1ec441a87e7106e 0x39744154bdf8066)) (q (w 0x2c844e44df5905a 0xb345cd4e5d918e 0x17ec46284ff1392 0x397423c87cd0c6e) (w 0x397227fc0f70c2e 0x1e2a462c4fd048e 0x10e43ea8de9125a 0x11e43e38473083e)))) (q (q (q (w 0x13fc46287cd1cba 0x3dc13882150c2e 0x185c07b863d17be 0x8543c587d489ff) (w 0x19543cc868b04e2 0x17ec3e387cd059a 0x271c73c84790c6e 0x2302496c0f709fa)) (q (w 0x371c07b8271160e 0x13f432189c7125a 0x934189492d81ee 0x272675f8271041a) (w 0x1f744e18a470f51 0x2c1e32f8da90fb2 0x185c0d6892d1392 0x18d2496c0f709fe))) (q (q (w 0x1fda5cdcc331d7a 0x2f7e59087ab1d9a 0x1e5c4908c6f0a0d 0x1f1c26a82cd0caa) (w 0x18dc2fd87cd0fba 0x2e6c2a18bdf08f2 0x185c07b82af035a 0x2614392479789fe)) (q (w 0x11d408b833b0c92 0x91c26a827104ea 0x1e5c72e84790f8e 0xabc49684fd17fe) (w 0x1e5e30b84ff01ee 0x270c5288a471ccd 0x1dac32f87d90fba 0xabc49687971392)))))) (q (q (q (q (q (w 0x13fe0d6861709fe 0x13fa30bce991181 0x4d413a44ff81f6 0x17f4469476b8012) (w 0xdcc230831e8f2f 0x14ec48685d10be2 0x18ac31485430bf6 0x1ce434588ab1cc2)) (q (w 0x271c27585050e82 0xc4407b82790c7e 0xa3c27e849b048e 0x35e2496c63d09fe) (w 0xcc72e4985855e 0x13f412380f70f9a 0x1fd24e4c4ff051e 0x1162523c83517f2))) (q (q (w 0x9dc23b8bd50a6e 0x2411a843d18c6 0xa3c27e863f130a 0x9da22cc4ff01ee) (w 0x6b422c8139119e 0x118222cc4ff051a 0x1e451a80f30ea6 0x22fc019882f09ce)) (q (w 0x18a42a185fb0ba2 0x1a2c4558e610c56 0x14143a087350e72 0x9e431f89c709d6) (w 0x116400380b90622 0x91c31e828901ee 0x13fc14784fd0936 0x1fd452c87ea8937)))) (q (q (q (w 0x1cd44e683a10fde 0x3a5229bc73712b2 0x173420a8533063a 0x14dc2c885cf179e) (w 0x1e43484753938e 0x105418e8bd4919f 0x9dc2e78bcf0bea 0xa3c29b87530b22)) (q (w 0x18fc4e3863d0622 0x4544678e8f0f9a 0xa3414484fd0c7e 0x126c22c84ff01ee) (w 0x245445984748ea7 0x14dc21885910ba6 0x271c6a68a811d1e 0x58c156498589fa))) (q (q (w 0x16442838a470e82 0x3cc4dc83d70182 0xc444c280790ba2 0xa346a6801d0c7a) (w 0x271c0d68ac7042a 0x116424d87530c7e 0x3dc27e84ff051e 0x11c01e42ad8f9a)) (q (w 0x164408a803b01e6 0x18fc4e38e8f0a6e 0x27243e6801d1882 0xa3c14484fd0c7a) (w 0xc4418680f7051a 0xf6156845909fe 0x2a0224dc3a10f8d 0xb3459447538bea))))) (q (q (q (q (w 0x1e407980c10f8e 0x1f3401988c50ea6 0xf409c8277042a 0xa3c0d68459055a) (w 0xf627f80f7051a 0x2e449685f51725 0x13fc14480f7000a 0x2e601e813504ee)) (q (w 0x2e4c6b685f70a79 0x2e44e48be30682 0xf427f813504ee 0x3cc31f80e28173) (w 0xab6002800300fe 0x20b46fa899518e9 0x14da22cc7b70066 0x10c427388b317d6))) (q (q (w 0xf2c23a847708f2 0x35344e380e31d1e 0x18f415684590c7e 0xab6002800309fa) (w 0x11dc00f85f504ed 0x18fc07183cb01e6 0xab43e68033118a 0xf400180050172)) (q (w 0x13fc146828f0622 0x18aa01ec0fb01ee 0x1df473883d707ea 0x2e645f8af1118e) (w 0xabc18884fd048e 0x13fc13c828f01ee 0x12fc0228084855b 0xc742178a971612)))) (q (q (q (w 0xfd474a811487eb 0x1494250894d01e6 0x1f7a1facbff0c86 0x1f1c3e687d50bb6) (w 0x1cdc345872712b2 0xf5c28387410e6a 0xabc08a85a30b9e 0xfd432484fd138e)) (q (w 0xa2427e81ad055a 0x13fc188828d051e 0x185a22cc03d01ee 0x116446286430a4a) (w 0xa3c01e80f7055e 0x1cd474744e789fe 0x107c213833b0e4e 0x1f343ea847308ea))) (q (q (w 0x271c72e84790f8e 0x13f422c88c509ce 0x13fc14780f7055e 0x346c68c8d7488b3) (w 0x12844608ac3152a 0xa3414484fd035a 0x3dc1578459055a 0x2c5427f828f007a)) (q (w 0xc4414682891372 0x2c1c27f828f08b2 0xa3c07b82af08b2 0x217201ec0fb09fe) (w 0x1f0a156c7c500ca 0x348461644598d9a 0x45229bc03d09cf 0x3cc15e808502ea))))))) (q (q (q (q (q (q (w 0xa843a68d4104d6 0x150c31587e082eb 0x36415e81a10b9a 0x1e4079453d8462) (w 0x5d400480dd0c2f 0xae407941758a4a 0x1b3609a8d3104ee 0x454366853d02e9)) (q (w 0x9e4144830d0622 0x1ce445588bf0a6e 0x3ae412385050e6a 0x190432285251d5a) (w 0xf432389c7035a 0x230229bc0f709fa 0x2bc423c84750676 0x271c29b84e7003a))) (q (q (w 0x13f401e80f70c8e 0x12ce1d384b28a6f 0xaa229ec1ad19f5 0xcc15542a98066) (w 0xa9e01982a68557 0x1e2a17cc03305f1 0xcc47e47538066 0x1ede27d8a608f17)) (q (w 0x3762459c4f91a19 0x13c46f448c18ce2 0x10661458418918b 0x23ba47ec1111911) (w 0x198c5f848ef8ce2 0x13d627a8b1c925b 0x36f24c2c6691abd 0xcc67549c989e2)))) (q (q (q (w 0x275e17889d6948f 0x36ca52cc2ef1c29 0xcc4754a6184a2 0x2b0e0198c9e91d7) (w 0x382a583c31b1bd9 0xbdc4a84b1585e2 0x2c7617b8c5292a3 0x22ea595c0331655)) (q (w 0xcc68748bb8cd6 0x2fc63378c9697bf 0x345a27bc4f71411 0x199470f4a0985de) (w 0x31060198ca297f3 0x30ca629c4fb1c55 0xcc2ed4c33851e 0x31d60198d408bb7))) (q (q (w 0x2bc2644c4f91971 0xcc7324c978cca 0x42e178810a993f 0x13d2477c2f111dd) (w 0x19946f844f58cd6 0x32e627c8d689947 0x306a675c0331bf9 0x19bc58c4c1b86c2)) (q (w 0x2c563368b149633 0x278a504c66d1411 0x80c20849e38cc6 0x13c62788bf88823) (w 0x14da5fcc2f718a5 0x1a5442e453781f6 0x314e1f287b68d2b 0x21b220dc31b0835))))) (q (q (q (q (w 0x19467dcb5d09e6 0x1e041798d071bb6 0x13f44e38d990d2a 0x2f8410281389a1b) (w 0xae415880f30626 0x376a687c27504e2 0xbcc6838b9f19f6 0x8c44f886950f02)) (q (w 0x91c07982bd00be 0x375c13b42f389fa 0xae468680090726 0x30407880dd01b2) (w 0x4542d381a105e6 0xa24188830d1372 0x264c6878279051a 0x271c57885050e6a))) (q (q (w 0x14dc12386450c8e 0x13f401e86411d72 0xbce07d80f7035a 0x746a68c390d11) (w 0x343c4e3828d0622 0x14dc07b82f30c8e 0x13f401e86411d72 0x2e7c45e42f3835a)) (q (w 0x26b229bc85910aa 0x260c32a865719de 0x224476388828d2b 0x1f141f9811e93e3) (w 0x232e1f988ca823f 0x2a2c2e085451101 0x1f7461cc11f1196 0x1a5415f831303a2)))) (q (q (q (w 0x1ce44e189591156 0x91c282873b0e6e 0x305234ac4fd138e 0x3dc34a8b9b1c8a) (w 0x6b4179864101f6 0x1a5601e86470c8a 0xb6c16c82dd04e9 0xc841e08e4a85bb)) (q (w 0x17042df85430a72 0x22245ae8858982b 0x251469f8c150f82 0x3604079805f16bb) (w 0x7440a9856f026a 0x264c4e182dd0626 0x397439a873b1d0e 0x149407d82470a0a))) (q (q (w 0x191c4e386450c82 0x1efa0a9c4fd01ee 0x17042de83f30b26 0xb745ae887085bb) (w 0x1b0c4c989c30376 0x14143a087350e76 0x10745b64b5d80be 0x2c6430c87d1063a)) (q (w 0x2d7423c87dd16d6 0x45c29a8c4303a2 0x1b3461682290462 0x150c079827104ea) (w 0x149407d81531736 0x6b417986410c8a 0x3dc01e8647138e 0x9c20a9c69509fa)))))) (q (q (q (q (q (w 0x54e01e81530572 0x1f1c3e182250f89 0x1cec4e18c3903ba 0x39743ee87391156) (w 0x1efa112c4fd048e 0x7743e187c5178e 0x17c0ac81b6883b 0x36420e80f3057a)) (q (w 0x9ac09a81750fba 0x2564112856f022e 0x39743a087370d86 0x191c29289c70bde) (w 0xa3c18682470c8a 0x19040a9828d0512 0x13f40d680f701f6 0x21620a9c2f3007a))) (q (q (w 0x5241e08139182a 0x1234189832103a2 0x1cec4c989c30562 0x34fc02f85250e6a) (w 0x8c45f0800900f2 0x3ec079827504e2 0x5d43238e8e82eb 0x3cc5f0800900f2)) (q (w 0x5d6138823101f6 0x3c40708ce516e9 0x6dc3228174836f 0x5d613a82710462) (w 0x16a41e5803b0011 0x3cc27e875f091a 0x2146a48ac68077 0x6b400280070462)))) (q (q (q (w 0x191c01d422588c6 0xa2414680f3044a 0x45201dc28f003a 0x1d7c13b82b500b2) (w 0x38406e80d9036e 0x3ec07b84fd0076 0xa3c1888289051a 0x6b40ba8645061a)) (q (w 0x19040a982f3007a 0x13243d5403b807a 0x315c3d8403d8f72 0x15145f84153906e) (w 0x220c279885882eb 0x66e0cd8182836f 0x8966a6828d1c89 0x21e2179c0c30fe9))) (q (q (w 0x18fc435441d8b26 0xcc350868b19a6 0x21ac4fa8b2e8b53 0x1dcc2b945ef90a6) (w 0x150c2e945738e52 0x1f5a30cc1d107ae 0x6cc29646958076 0x1a520d9c5170af6)) (q (w 0x7743df469581fe 0x22fa366c1631cc6 0x1d8c45089cd0366 0x2dea0d9c593130a) (w 0x133c3f3475f8066 0x1d7c2134b19905e 0x21d44e8883b0852 0x133c3e3475f8ff6))))) (q (q (q (q (w 0x21f44e38c2e965f 0xf9c3db4b5d90fe 0x23ae1f388ea96d7 0x2e6e43c8a651061) (w 0x27ca5e3c0c3147d 0x21b25f8cd7b114a 0x1f2260ac7f30186 0x30e614686951b0a)) (q (w 0x145c08b8a170d19 0x1a3643385fd0b26 0x219e4c288af1179 0x70413682b501e5) (w 0x4bc5ba48af837e 0x360468881cf1887 0x22be1578311115e 0x21e44f185fd0b65))) (q (q (w 0x22bc73a87df10f6 0x3dc4e380fb03a2 0x262c15e45b3848e 0x72c03b80f100fa) (w 0x2fc475348af82de 0x45445782af1cea 0x16cc404831304f2 0x3ec34a87c91872)) (q (w 0x19ea2d9c24701ee 0xb5c16a81e905f2 0x1f1408f8e5d1306 0x16cc43f88910ff6) (w 0x3dc07d89c7048e 0x47e34a82fb04ba 0x21dc2c985fd10cd 0x7a643e887b10f2)))) (q (q (q (w 0x54c41a8593106d 0xb5e37c87d482a7 0x22ac31585fd0da9 0x13b41f987391176) (w 0xcc323815285f3 0x1df446587dc82a7 0x7a40a988bf118e 0x47c0fd81d1048e)) (q (w 0x54e34a87c90626 0x1f142c98d7d18ad 0x21fc4348891111a 0xc4c0e881fb02a6) (w 0x4520a9c6950f92 0xcc38041e9915e 0x3a9c3be88ca8b67 0x9e42d988bf118e))) (q (q (w 0x1cd475446d5848e 0x1b5408085b3117e 0x20c22d9c24704f2 0x21f457780330c8e) (w 0x16ce12382790b66 0x1df473881011195 0xcc6f28af1118e 0x21fc44886471076)) (q (w 0x47c0a982470b66 0x54e098856e823f 0x1f2461c8525023e 0x5d4418411f8d2a) (w 0xcc41b88330f62 0x131c465887082eb 0x22fc57888c70efa 0x1e5c43b45b3848e))))))))) (q (q (q (q (q (q (q (q (w 0x5d42d9887d10f6 0x12044184175848e 0x7440ba46d5905a 0x231a0bac6430626) (w 0x1f1401983f31afa 0x20ec43f88691122 0xc4c0fd864502ea 0x1c0632282ae82eb)) (q (w 0x21f22d9c6430b65 0x40473f473995de 0x9e438087390b66 0x1f2408f8175048e) (w 0x1be433b41758d2a 0x5d441d887f0066 0x5d608f82470c8a 0x162c0e4831119e9))) (q (q (w 0x5d4098856f0b17 0x30e434a87c9023e 0x5d65f98626823f 0x1f743ec85b38a8a) (w 0x1e5e1668ec88cef 0x19de45f877d0ced 0x1f743ec8bf311a5 0x1f1c21587de9013)) (q (w 0x22fc3be81748857 0x3fc08f48678a8a 0x12042c98caa823f 0x20b441b88310fce) (w 0x21f2457c033106a 0x147646985fd0a3a 0x91c28e8afb10f5 0x22bc45f878f1d92)))) (q (q (q (w 0x147615f8cad1976 0x1e3c45f8d7d1955 0x21fc73887fb0cae 0x224444685931976) (w 0x147615f851d10d2 0x1f9c24085fd0931 0x32b441688391062 0x1f5a24cc2bf0066)) (q (w 0x1df4755882d9642 0x126412387dd117e 0x190c3af44999976 0x126465d88691126) (w 0x1f2467a851d0c8a 0x47c1868c390d2a 0x126667a87c8823f 0xaf208fc0ff023d))) (q (q (w 0x7240e5826b01e2 0xa244dc81150342 0x14763a8897d03fa 0x1d7e08f86950f92) (w 0x21a239cc0b90e71 0x346c15787391c1e 0x72c08b824701ee 0x4540d085a30392)) (q (w 0x7f413c82891372 0x1d443af87c912fa 0x1d3239cc695023e 0x34c42e785410792) (w 0x73408a81a1174e 0x4c40fe82890392 0x1d4439c87c912fa 0x72239cc11f0d2a))))) (q (q (q (q (w 0xc34656812700a6 0x1ce434a87c9061e 0x21fc738891a80a7 0x1e3c70286528ea3) (w 0xabc3eb88bf1642 0x26e42c887510b22 0x28ac123830f057e 0x47c39c830d00a6)) (q (w 0xb8c6c2811480a7 0x1f2467a805305c2 0x3fc39c830d0d2a 0x14c32082ae80a7) (w 0x20c459087e6823f 0x1ce641687c6861f 0x1ea23a8c3f10dc5 0x1f5c45f873509da))) (q (q (w 0x1f7412387390202 0x279208fc11f01fe 0x25f451587399aee 0x34ec415475f83fa) (w 0x3fc04187b11062 0x20d43f3882f01f6 0x1fc2416c05f0066 0x271c18780b90742)) (q (w 0x3fc45f878f048e 0x6840e581fd105a 0xa3408a89b90b22 0x7f43af82790512) (w 0xc3e0a78cc48173 0x2e2416c9e113ca 0x19043e4863f01ee 0x14c08f863d0d2a)))) (q (q (q (w 0x22be3868d128173 0x4c40e484b5030a 0x2e432087c903fa 0x14c08f863d0d2a) (w 0x1d7c171882c80a7 0x19043e481fd12fa 0x22940d940b98c7a 0x21ec43b887f10f2)) (q (w 0x47e01d80ff10fa 0x8544508b6704dd 0x225443d41b38ec6 0x225607d80ff0ebf) (w 0x21f443d8a1910f1 0xec44a811e9197 0x246e07f887e823f 0x234208fc11f0f91))) (q (q (w 0x21ec43f85fd114a 0x191408f48d190fa 0x220c0ee87bc9307 0x260e32089829433) (w 0xbd4097807716e9 0x1c8400e823104ea 0x9d41148b1695f7 0x7a258bc98104e2)) (q (w 0xa241468311061a 0x26120f4c983162e 0x15142c989ef0366 0x20d441985fd0a2e) (w 0x6ce0198839106e 0x15144c282dd0839 0xb7645f87630fb2 0xc3641987970fe5)))))) (q (q (q (q (q (w 0x170472583d71b91 0x3b142a2898514d2 0x1d8c16e8105061a 0x2432488bf0f1e) (w 0x27c45fe812f0386 0x7ec0e882150456 0x7a458f877312c2 0x7440d9811f04e2)) (q (w 0x128c1bc41b383d2 0x152434e86490e0e 0x15e41f5815f02ce 0x37443b18a510b7a) (w 0x164c4f18d8f0476 0x145c6f2803319a2 0x20ec44681150f8a 0x6cc4498891110e))) (q (q (w 0x7440fa81fb03de 0x20ca08fc1e9023e 0x20e441b88350d1a 0x2f0c29741b38066) (w 0x9d411c8117015e 0x1e0c2a28271049a 0x7d615f81b30f42 0x9bc22381171ba5)) (q (w 0x145c10a821d183e 0x30bc32985970b32 0x26b444489f1106e 0x1e0c76481f5111e) (w 0x2c7c3d0878f0ee6 0x6ce15f81b3117e 0x14b42a485470cf9 0x2f640af8275022e)))) (q (q (q (w 0x195c2bd86050c06 0x1e3c3a78a510ca6 0x379466885930a2e 0x2244443883b111a) (w 0xc4c15f81b31126 0x47e08f805303d2 0x41418685b30fb9 0x22fc468877d0f1e)) (q (w 0x14c3e4803b003a 0x6ce08f827903d2 0x15ec4c2813f0071 0x27344e1852d0af2) (w 0x1df43c2823f1142 0x5fc0c48aeb141a 0x17f42a285930a2e 0x20dc41a8833022a))) (q (q (w 0x6b443380331072 0x7a4144828d0366 0x1f643ee811f04f2 0x113c302867c8073) (w 0xb341d0865317b2 0xe601c87e0823f 0x1f2401d80ff1061 0xfcc5f6417f8066)) (q (w 0x7d61f587508367 0x126a0fdc1e90f99 0x164c07f80f7138e 0xcc45f878f0c7e) (w 0x1f743ed803903f6 0x72c0ac82aa8073 0x35540e083d08477 0x190c4e3842a847f))))) (q (q (q (q (w 0xcc45f878f0072 0xe431e80ff03f6 0xb8c0f7831283f7 0x74463785c085bb) (w 0xb7408a82e10626 0x151427f87c91b0a 0x33443ec89c30fae 0xb7608281010f9a)) (q (w 0x15143be827902e9 0xcc3ec88bf05ba 0x1f740f481fb0f9a 0xe63f080390c7a) (w 0x33d20bac6950f91 0x5d40a981e9851a 0x5d601c86450a4a 0x20c416687911195))) (q (q (w 0x7ee01d80ff0fe2 0x1fc441882cd16b9 0x7ec32180ff05bb 0x5d43e4803b02fe) (w 0x5fe0ee88ea82eb 0x4c40a9858b0a49 0x5d601c8ead02ea 0x1fc441885a910f1)) (q (w 0x327c75b8a0e83bb 0x225443d883110f2 0xec31e80ff01f6 0xe40ba86410f92) (w 0x17cc13b41fb80a6 0x4c467a828d02a6 0xe601c817503f6 0x1f5a0baccdd0bf1)))) (q (q (q (w 0x1b0c3c541fb820a 0xc36699831e85c7 0xe63f080f70071 0x307c188c479176d) (w 0x343c13c801d1186 0x21f443c85fd0a2e 0xe4322803b10ee 0xfae07f87c900a6)) (q (w 0x15fc060841f1d3d 0x145c0b186f3183e 0x2c7c3ae86a10d16 0x190c43c442b8066) (w 0xb7461784c10856 0x1fc401985fd059a 0x3dc418887710fa 0xfac3e4803b01fe))) (q (q (w 0x7427342dd8fc2 0x11e45db857287d7 0x9e42fe88c3163e 0x21f443c886b138e) (w 0xfac01d80ff09ce 0xe416e86450c8e 0x1f2401d81fb00a6 0xa2453c8b9a87d7)) (q (w 0xb7475683f50c86 0x1f2401d80530072 0x1fc401982cd16ba 0xec07f80fb1062) (w 0xec0fd83eb0f92 0xec48d41fb8f92 0xc7a0fdc1fb1026 0x190c26d84dd1ac6))))))) (q (q (q (q (q (q (w 0x1f2401d81dc85bb 0x4441468a2883bb 0x18f407f81dc87d7 0x77607b81fb0c82) (w 0x35bc1468cad0a39 0x7ee01c81dd03fa 0x72c02385871b5d 0x243c20a89790106)) (q (w 0x3ec11285d1121a 0xfac4dc81fd01fe 0x14c01c81dd03fa 0x10bc2d243f583f6) (w 0x1744487831f082a 0x6842d381cb044a 0x7f4324882d19b2 0x168c74e8114844b))) (q (q (w 0xfd40828101044a 0x14c0fd83671372 0x7ee01c81dd03fa 0xc7c2188e890bf1) (w 0x9ac6a685d1121e 0xa3466c85a70e96 0x190405c8521105a 0x6b402981fb0c7a)) (q (w 0x2e601c81dd03fa 0x2c220fdc0ff0941 0x22bc0fd4225887a 0xa2408a816f02e6) (w 0x4c40e481e919ea 0xe40ee81fd0172 0x58c595403980a6 0x2e6097894c80a7)))) (q (q (q (w 0x20ea0eec1f70229 0x25842a641e98daa 0xd9e09384b483f7 0x13f412386470a01) (w 0x25d21fac03912ea 0x23dc404442b8072 0x13f4123803907ea 0x126e4b8800887eb)) (q (w 0xbe44d644a187ea 0x1c469f88bb1a0e 0x36413c80f312f2 0x13f412384a11b02) (w 0x17f445e42f987ea 0x1df43ee87d90fbe 0xcc27e8247117e 0x2b3a17cc2f90f9a))) (q (q (w 0xbe21fac233158a 0x3d44e344a18c82 0x18fc0d984fd15e2 0x12841578a5b15e2) (w 0x1f7427e824705f2 0x6cc57d842a8367 0xbe61188ac68367 0x1f743ed85930321)) (q (w 0x1e3c3118621090a 0x22fc33b88090ec6 0x19040d986450323 0x355446483d08367) (w 0x5f41c5807b0396 0xb1c2fe84f08857 0x1f343ea87df0f9e 0xe415781910c86))))) (q (q (q (q (w 0x2bc431f8b588323 0x6460d98191055e 0x1bf46c88b9918b9 0x22fc4e186e7125a) (w 0x1f7445387cf19a2 0x64424284870f9a 0x64601c81b3055e 0x36745b88cb70f35)) (q (w 0x328a0d9caf109a2 0x2ff2250c4c717b6 0x422273c277015e 0x1a407944f180e2) (w 0xc1a280c96d09ff 0x1754546451d8d72 0xa0c1408d9e8a9b 0x120423987d28ae7))) (q (q (w 0x165e541858b88f2 0x20f22d2ce571081 0x64e42388410326 0x8ea2d4c9950f6d) (w 0x6443f0423b8d16 0x2bc418884a88323 0xa7a188c8f10e5e 0x9dc058812704a6)) (q (w 0x16ce11a843d1716 0x1e44b984f3100d 0x25c44c9871b0f66 0x141439a850101e6) (w 0x210442280070992 0xf941b8895289e7 0x10a430b883d1a4a 0x211c07a87b3107e)))) (q (q (q (w 0x120427987e90c8a 0x13ce4258841107e 0x20142828957100d 0x371a280c4fd138a) (w 0x13f430b850105e2 0x5e46bf81088a03 0x326403c88f28c07 0x1e9439183d70fd6)) (q (w 0xbc424088f114b6 0x1f8c3f987ed0ff2 0x190428087d50992 0x140601c84fd0c06) (w 0x1eb419283711245 0x271440688051006 0x2c8c27e82f11016 0x35452a8d4a8c07))) (q (q (w 0x180c0bc80771366 0x140412380f50c2e 0x64401c864109e6 0x275a06ac64509fa) (w 0x1f52279c2f113aa 0x114415140d581aa 0x29fc151c4430636 0x3cc4b7807907ea)) (q (w 0x316206ac0d5000e 0x1ac5d643f58096 0x140617c800880d7 0x1402301c4291bfd) (w 0x13c4079450181aa 0xaf40df89e489e3 0x49c555811504a2 0x2461082311b02)))))) (q (q (q (q (q (w 0x64428080d50072 0x152c0d940d58c8a 0x2bbc5cc86250506 0x1b9c3d088ab0bfa) (w 0xa8c54041b3917e 0x14060038a8c8547 0x163a33bc2831c25 0xe2c03d83d1197a)) (q (w 0xb1c75d468d82fa 0xabc3e687cf0fbe 0x1e2a34ac0d50072 0x23dc37c469d83b2) (w 0x1f6a35cc03901aa 0x2b1a36ac7d115ea 0x1ae434a858b0bea 0x1bce01986f88d73))) (q (q (w 0x2bdc36a836b0d8d 0x1a241eb858b083e 0x1f3437984c70066 0x1a5431e80d50d72) (w 0xd9e0fc83668b17 0x1ea2363c0990011 0x318a34ec7db0d3a 0x2e2c11a890b02ea)) (q (w 0xbf43c046d58012 0x20e42fe84c70942 0x2a8217ec0331052 0x2db41e683190752) (w 0x35437987cc8943 0x16ce2d9800881ab 0x16cc3e9848101a9 0xe42c586b90d2a)))) (q (q (q (w 0x7e409381c881ab 0x35606a87d48b17 0x2e6461784871bf5 0x1b9c16381b31b22) (w 0x2e7a0d9c033117e 0x150c5f545b397de 0x25d234ac6250ca6 0x191c06a46b995f6)) (q (w 0x1f640d987de8de7 0x1bcc3e487cf0f9a 0xb1c3e641b38072 0x13442c88db68e0f) (w 0xa0c2a183530b96 0x1e3c2fe8aef0c4a 0x1c6e45f877d07ae 0x1d2c48483cd0b65))) (q (q (w 0x173c2e886950312 0xc140e88283105a 0x1c6c41c82c71b22 0xf5c578878f0dce) (w 0x62645f877d118e 0x13442be815f0d05 0x17f41a488391116 0x18943a182830c96)) (q (w 0xdac632854313e6 0x1d741eb8b990312 0x2bc446386e70efa 0x9c20c4c8bf163e) (w 0x6243e745b3815e 0x1bcc0d982af0c86 0x62601c819101aa 0x25a434ac96f0011))))) (q (q (q (q (w 0x62424087d308f2 0x20f20c4c0d50366 0x18fc0c441b39a4a 0x3744b580d581aa) (w 0xbf4417418981aa 0x62432442fd8066 0x1c6e26a87e88de7 0x1bce06a894d0de5)) (q (w 0x2c8c3ea47518c8a 0xbf601c875105fa 0x1402346c68d0545 0x12043e9868d0ea2) (w 0x1bcc291800705fa 0x165c17e45018322 0x2217ec0d50a02 0x190c17e450192d2))) (q (q (w 0x10450e42fd8de6 0x14c3fa45978092 0x23dc16b4053977e 0x31d216bc7d30902) (w 0x32c023806b0b2e 0x18b2035cb230012 0x186c45d831b063a 0x17e413885fb04f2)) (q (w 0xb5c03580ab015a 0xe43ea87d30902 0x148417e80d50322 0x854029406b8312) (w 0x30436a8ac70196 0xc4426487c90a42 0x13f403580d50182 0xbf43ea803911ee)))) (q (q (q (w 0x8b439040538312 0x131c18842d7822a 0x21046c8882e8623 0x74416b80390622) (w 0x11c1b381cb1a06 0x35406080090082 0x64417e805300d6 0x5d413840418312)) (q (w 0x2ac0568c6300a7 0xbf406a806b0082 0x18f417e863f0a42 0x145c2aa404185fa) (w 0x35602087e080d7 0x1b7c1828b8f0551 0x11e423941758dde 0x18fc3238bfc8313))) (q (q (w 0x3e407142d7800a 0xb5e09782d685fb 0x162188c4bd07a9 0x8c188405985ce) (w 0x27f2188c00517fa 0x4f2316c65d0cb2 0x1a36002800305fa 0x9dc36c821519d5)) (q (w 0x147418381170dce 0x14760b1865d0cb2 0x147236ac37f1551 0x245c15546df858a) (w 0x1d4616287c68de7 0xc4228ec7cd0a3a 0x1fc07980e10c7e 0x544109431195ae)))))))) (q (q (q (q (q (q (q (w 0x4bc0408a228f03 0x1e4625d80f28f0b 0x2ff46968797952a 0xb4c64d47ad800a) (w 0x116450a87c28fc7 0x1f9a22cc8391116 0x116464d82c705a6 0x269c64d47f98cba)) (q (w 0x18fc3d648039022 0xb5e323831105ae 0x2e4c1a084390899 0xb5e18882d7026a) (w 0x341a188c2c70c59 0x14dc31481bb00ca 0x22ac37388b71006 0x197432c83090dd6))) (q (q (w 0x190c16b4537829a 0x1a32316cadf05af 0xb5c03f80f30c82 0x21b427c88548d1b) (w 0x1a3416b8ac88f5b 0x33f42218aa68d1b 0x18b45648805800a 0x216216bc68d05ae)) (q (w 0x1ee2316c87109f2 0x35b4139468d89f2 0x9ce68285f70a7e 0x185a2fbc3390a25) (w 0x1141e9480781be 0x25242188a7c9013 0x122c30d480d87f2 0x318c5c585f90922)))) (q (q (q (w 0x219e09e8235087a 0x20ec44686df0ff5 0x3cc4068b0c8dbf 0x1484433800900f2) (w 0x2b7c16b813d0c7a 0x28b43d848938c7e 0x2b2244ac3051162 0x4f2449c63f1126)) (q (w 0x23fc53e48a78bee 0x10bc23948af950e 0x230e0e587c89177 0x23260e881cb0299) (w 0x202c40987551021 0x1f6c289851d08f2 0x16bc0a6836b078e 0x242c02f87cf097e))) (q (q (w 0x3cc07f80f901fa 0x190c09e80db12f2 0x287a28ec6471126 0x1474405c00900f2) (w 0x31da28ec33905ae 0x2448589690a1a 0x2534403897901e6 0xb5c09e851d1197)) (q (w 0x2a32468cad70a3b 0x23ae004896f0c8e 0x23444a68a810876 0x147644982d70a3a) (w 0x452405c2d71015 0x3afc1488b0b00b2 0x3f40c3820f0456 0xbe456380ff01f2))))) (q (q (q (q (w 0x202c00380db12f2 0x1474321889305ae 0x201c2804059827a 0xb5c09e80590922) (w 0x152408f40598a3a 0x270c2bd85bd02be 0x1bb41f889cd12b2 0x306434386e70dd2)) (q (w 0x1fac41585171c96 0x2b6427d885510b6 0x196432386430fa6 0x2b6c56e87cf03d6) (w 0x224c07f80f901fa 0xd120c3c059027a 0x2a0423a842f0d62 0x147402c81870922))) (q (q (w 0x16644982d7027a 0x3fc09e418795be 0x13ee36f8812841f 0x1f1c3ea89290fbd) (w 0x1fec06183108a03 0x326a188c8751076 0xc4228ec8851346 0x3e40a682150a02)) (q (w 0x25e403982f9158e 0xb5c09e865d01e6 0x83c3e780591126 0xf442c681848623) (w 0x2aac10985110396 0x9dc04180fd024e 0x2ac5f38473158e 0x4f418880d9015a)))) (q (q (q (w 0x61c16b8009041e 0x2adc22a83b28623 0x2a1c188849108e6 0x61e09e8893030e) (w 0x1acc10981a707f9 0x11c54680fd14aa 0x3cc5ba80ff0092 0x4f40c3800700f2)) (q (w 0x61e02c889305ae 0xc4632e86591129 0x15142978d2f1491 0x1bac45586e71142) (w 0x362469483b287fb 0xc42280c13d0922 0xa7c1fe8251057a 0x3e43e785011596))) (q (q (w 0x3fc08b8127038a 0x9dc07e827901e6 0x2bc48585b3015a 0x18b454082a30866) (w 0x1640c3893d0f5a 0x16616b813d1126 0xcc455083b10ef5 0xd9463241878942)) (q (w 0xff662683870e86 0xf342588a6f1552 0x2c2c3218b6f13ee 0x16409e840505ae) (w 0xb5c465450195be 0x1922358c501027a 0x1e400482f910ce 0xea42908a9907a2)))))) (q (q (q (q (q (w 0x12445528aa10b42 0x2a1c20286b105ae 0x1ac602c8501027a 0x2a641e8890b1289) (w 0x1ac45378473155e 0xb5c2028501150e 0x2b5c02cc13d00b2 0x1ac6169894e8a03)) (q (w 0xd12359caff0b9d 0x10e4475435d86ba 0xb5c540894d19e6 0xe82280c0590a02) (w 0x21443f5882b099e 0x1642808ac88dbf 0xe2458684be80b3 0x2406d8c7a8a03))) (q (q (w 0x1dee1998dd50a02 0x6ec3e447ad9916 0xc2437388b71017 0x16cc2738279022e) (w 0x17c07884bf0882 0x1b5454c83d1029a 0x1f3c07e865d0cb2 0x3fc3d684950c8e)) (q (w 0x149416b813d0a26 0x110602c86430c7e 0x19743e682c70db5 0x2405882150fb6) (w 0x140425e805f022e 0xf4c2a0845b0f92 0x1dec24e8dd51582 0x191c2708a6f05ae)))) (q (q (q (w 0x190c2ad863f0a4a 0x110407f87cf00b2 0x69c1054501827a 0x14045b285590ba2) (w 0x138429280ff1636 0x3f4323863f0c86 0x110602c813d0882 0x136c26e8ccb00b1)) (q (w 0x110656f8441027a 0x2b5a270c07918c1 0x2e4400444418882 0x2aac2d945018a4a) (w 0x2407f84770416 0x2c6c0988e970122 0x31a428088d71a0a 0x12442478aa506fe))) (q (q (w 0xcec1e98045190e 0x16416b813d126a 0x149446b45018882 0x16f221cc43908de) (w 0x34d40a9455b83b6 0x12fc022808519ea 0x190c2928c8b08de 0x3f4289863f0c8e)) (q (w 0x11044a680f3027a 0x1dee16b80590a02 0x137426d850d0619 0x110402c813d0ef6) (w 0x157c49c81a4861b 0x137426d831f066e 0x4f41868491166e 0x1ed2186c44100b2))))) (q (q (q (q (w 0x392c36f468d8d1a 0x21bc343882e8dbf 0x1b7e36f84f907ce 0xc36280830d1591) (w 0x18b631686590dbd 0x13e63f584f90fdd 0x1eaa36fc5011591 0x1e244a086f115fa)) (q (w 0x197432c862b1006 0x85416986da8ef7 0x1f1c3e687db0f92 0x19743bd827904e2) (w 0x204c0ec84fa8ef7 0x14e42a1877b0f8a 0x1dc5fe846f022e 0x3f459b80070e5a))) (q (q (w 0x144c552847901f2 0x149432380ff0f9e 0x4f402c86430c7e 0x1b7c4a680f300be) (w 0x351a27dc44105ae 0x4c467a82770496 0x3cc58d84fb010a 0x18fc4a686430a4a)) (q (w 0x144c07c80ff0dbe 0x110428082d701fa 0xce4186813d00b2 0x17d429a8276861b) (w 0x2a2a220c47308ea 0x13ee517865d11da 0x1ffa280cd670279 0x1bc43618c190376)))) (q (q (q (w 0x2a2c3ed45358cba 0x16bc0a685350ede 0x190c5fe81170a02 0x24217896f0c8e) (w 0x143c3e7896908e6 0x3fc02f80930a22 0xb5c09e894d01e6 0x4f2280c30d07ae)) (q (w 0x2b2229ac30d0a22 0xfe45b145018a02 0xc3402c813d0a02 0x38e22d7cad70a03) (w 0x45c27d46df968a 0xf5c3ee87db0ade 0x10140a687c900b2 0x13ee186813d080e))) (q (q (w 0x150c13c8bbd0fb9 0x53427d86330c6e 0x10141eb865d0cb2 0x1b7c09e830d080e) (w 0x13ee02c85af0a4a 0x13ec0988ab902a5 0x37c1c484bf14ba 0x1f3c1868407080a)) (q (w 0x140409e853501fe 0x191c32185250dbe 0xb5c00480590b5e 0x12fc21a894880b3) (w 0x16406d80f3078e 0x257c2d7830d027a 0xc342d783f907fe 0x1662808adf027a))))))) (w 0x1538c7e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(7,50180425800181033961131493015947657256),(13,13423141001),(14,14429921343),(20,1121528813870252208),(25,516155),(28,1116998822741934174),(29,7121267441558950232111),(30,8043483056850581823504),(31,66497856824778177679360139),(32,614087779472288341232139903070),(41,74962366951659658565574834),(42,66497856833785376934101131),(43,101716906614955),(44,16241844319),(53,109412029908202684592807978),(75,62871780364736984255660168),(77,7160007531152248088733600763568157),(79,6368958884011645846577117779017768),(81,916177787583101432530488442964),(90,47189460052425859839010432891090083866),(92,986388935453499547),(98,8634004053787322966044),(104,6936818042713054355603),(105,707150362641645626),(106,74961887142613322904117342),(107,3121499),(116,1058442681200779430),(118,68010121106633110146613403),(133,174243515532930815350438074963846827999279),(134,222104838832168),(140,31131758528153741401669642),(141,13208413748962376736809),(143,4237634337858100592877346213997377552313024541),(145,10847144907794660253719),(146,74962256293718159898493070),(158,1835103),(166,1080959577744744497),(169,14698340447),(173,91276187042908412123127846),(180,17531121683048928624328710),(181,32038452901873012317683722),(186,1059731986707192135532704915482),(187,7600842269375557877894),(191,34156102363161857339039758),(195,5030634339535196763576511657279695),(196,14430126169),(200,614090803521052000414520320094),(201,7018293144695921616952871096942618),(204,126034501461787381667807244),(205,1053939631262097546),(207,14462490573459618586630),(210,1121529363693281496),(216,3288653839),(217,8486466157489234174016),(219,6774919088359350094986369808326673),(238,6752319075129433923726),(244,9150593984536695742522),(246,33851841631294956146851856),(250,1824019977129828369),(251,824254950418817166),(253,7121253956603356496011),(259,1121528812259319953),(262,1080963428250927248),(263,1581151),(264,267427390867306543559053910042),(267,1414162722278776874),(268,1666395090622799925),(271,93694038682141518159069203),(274,1094501717474140307),(275,13355929156955920621615),(283,56826413423925238221193362),(285,130872714015405558066536474),(287,584378731421040985658298343599),(289,3579078221850571399216),(291,136354475982937),(292,126034796609696959604080660),(303,36271648864101102147436584),(313,40380168722265586348964992461672210598),(322,2361439976303886696488),(332,136352328261814),(334,136351858475181),(337,73148498570861901555843206),(338,7505387856700126030729720984199195),(339,1414163272303001642),(340,1414163272303001626),(341,1414163272302936090),(342,9150512881256066572303),(343,1523775),(366,1085494518890602715),(369,15975362285431414972430),(371,105565801365660),(372,9187564022332975931565),(373,132505044328583),(374,1099002567986659442),(377,8633778846318163615771),(378,828762948495360138),(380,8486344547653704114310),(382,8302016720153049448586),(389,34156102417208352006447121),(390,13960142943),(391,70730757467960454830981289),(392,792337845949288187664567640120),(395,216059672625224),(403,8265069165717538734161),(404,100949106390483070995275783),(406,25995004526041467670028294),(407,6937391252185562137352696987500616),(412,1810527),(430,1049465170840576134),(431,29017319088589939268976656),(435,1085468127255666827),(438,27506161805062804009533446),(441,127007620407462),(445,32039633624114613744893962),(446,55497418992198156086805039802011418694),(461,41210976791868633628153700490081132591),(464,14020102016151365050397),(473,75264561576132710451806408),(475,74962293209700666021634215),(485,13355925639),(496,1085496714625130601),(501,8892199940522950074524),(506,114363102224523),(507,33853022367048455967801360),(510,614091105752669079293904158927),(512,1121528814205788361),(513,116562259992721),(520,1121528812594897041),(523,1080981022584717456),(524,136904768413877),(525,1008923428546789520),(526,1053965465691201632),(528,1121523863249158325),(531,104575551798932480008347677),(533,8855495627750747005067),(540,5030631863655155077296360267604168),(544,8966167085544109695159),(550,1089999768187879590),(556,4908922542288632348093734931931183),(558,134706416558269),(564,12618090910408166268950),(580,4427619445341766123592),(582,118210789073042),(588,127005942538286),(589,102816082444422),(591,36574175471422335386845231),(592,614091105900292572028834799814),(599,14697832565),(601,128657693171867),(602,96768768655499),(604,8486511180284925698087),(616,224306882388040),(623,8486430115490425069607),(624,129206576603275),(625,616566985867583821208428748859),(626,123709890822301),(627,1089987120784138406),(629,123160135155868),(630,12987016787982040104977),(632,1008911881392586906),(633,4722789856972504424465),(634,1585333595798102089),(635,827014676888993628745944915982),(636,981897978934190108),(639,10335953035),(641,75264524642109965081100456),(645,1085496166949920910),(654,40213812287263392225235585624141447224),(666,14564122719),(667,22107888667147739030288117204500148840131396567078),(670,1080969473349263407),(678,69520097640890996618215539),(680,4464621032526035189812),(681,33853797224871843798024232),(682,13355924648408021327914),(685,111225898279994892218802223),(695,9150666051479267508390),(697,299614435835041842712264810553),(698,63145347830451359732031829871780257818),(708,828762948294213779),(709,1085468127255675049),(715,8486466158036507517062),(719,33853944816841031007174696),(722,8043645193034236928064),(724,13023865234634687766542),(729,116010826260627),(737,9187577559523492823249),(749,7708172398800219968447085843800093),(759,37222805957337297256416767353769615374),(763,123709555343455),(769,111829881547431942942285874),(779,13892796555),(780,1085497259615461425),(781,136355885252793),(790,63143198157510212807455862313745653777),(796,1121523865061097589),(815,233105055793214),(826,213856219643910),(827,96718788480624496822525969),(828,216055242899462),(829,213308745809960),(830,3099395317540793450536),(831,222652312666118),(832,224851335921670),(833,224853617901608),(834,3449143),(835,4169446089803314978833),(836,4722803383716721328190),(837,3547451),(838,981897978128883728),(839,3514641),(840,127008023109774),(841,3186971),(842,96217603391622),(843,3318043),(844,3514653),(845,3547421),(846,91282533105685083189534734),(847,216057524879400),(848,237503102304318),(849,132505110650929),(850,3187043),(851,118211392684167),(852,3186983),(854,1094503917571219657),(855,32038674276311596202786826),(856,36574286084320138648551453),(857,8892384607350803529900),(858,3350827),(859,3187015),(860,968379485551779903),(863,38689094494803009225408526),(864,1121528813870399654),(865,3547439),(866,118761685901447),(867,9262120979),(868,1121523315976298665),(869,9150639005139001606187),(870,594281947880267333963476230187),(871,2332742052302514354012721793777678),(872,134702590951592),(873,3547447),(874,9187491979034602627275),(875,3350841),(876,3383611),(877,264937908971150434294726705166),(878,8634112159971199967296),(879,127008761110697),(880,34155991754766555199807505),(881,222656742391880),(882,1441187618846343216),(888,3547457),(889,1445688469694529562),(890,9187577558970179969199),(891,12987489730266156245072),(892,53332421574718),(893,1824024375511933004),(894,224306009833544),(895,114363102478407),(896,1925183),(897,21269980672137193424543189720009203790),(898,9187564044322335940742),(899,12482781245),(901,8486321992267675230262),(902,133602945056915),(903,9039994569494434865294),(904,3481935),(905,3514703),(906,32039633637626512138633243),(907,3187027),(909,864776896872423488),(910,1008911880050311307),(911,3449175),(912,118209782366271),(913,3514711),(914,14698004614),(915,3383643),(916,3416411),(917,1532018),(919,3514715),(921,100949254004974105169363023),(924,74962293200719306162569384),(926,4169450606599229636687),(927,227808473316528056540720521230),(929,74962293200719307437859016),(931,828762948696924295),(932,100617260753031),(933,8744810635517526139046),(934,8523413693231168536710),(935,3481959),(936,85766269542459),(937,1414180314733232157),(938,36574249303445074409619530),(939,4464548966684787605566),(940,198465338834984),(941,2292179712603247737977171568050193),(942,3416427),(943,8855446057364291846193),(944,1085494518957662409),(946,4169446096401391386672),(947,8671005660219421343883),(948,1008911882197885072),(949,1040432681274458250),(950,13577312604388663763017),(952,121510465020114),(953,3416435),(954,3449203),(955,297140974715045566830726447156),(959,981884786002575423),(960,8855301948225745158288),(961,3449191),(962,70729798237272470224715911),(963,932346290217803914),(965,11142315338119512449038),(966,299616552525281457370682630206),(968,14698569870),(969,96718788228421268221132829),(971,986406527102468231),(973,4722789856972907184176),(974,3383667),(975,4722888959806357078078),(976,230906032537662),(977,1085489020191482032),(978,316947410474810426097557692478),(979,6789226075725338370219),(987,12322888959833724805134),(1009,36574249190831991229448221),(1020,2698708707549037204456304618679622472229650479),(1024,4746653365566915461945481910894726),(1025,4908773974369947028319780729192494),(1026,1089990971021189255),(1027,14698537099),(1028,936862535571259531),(1029,11142617080943813640206),(1030,1094498418939273423),(1031,127007553347719),(1046,614091105900292554434501009580),(1099,864786795631353905),(1100,100949475365906288218857546),(1101,14832836817),(1102,8634058125027780444298),(1103,1612398074985767010),(1105,1966209),(1106,9150621011627119288416),(1107,14497218655),(1108,423374103261872157),(1109,3449209),(1110,3088705),(1111,1013428127551553683),(1112,11806425166163170754577),(1113,12322906976431257542726),(1114,1058466322915647630),(1115,3383599),(1116,532377693099126095157325324426),(1117,120411020517589),(1118,13872496542763753201752),(1119,227057741840446),(1120,13577312602188029632529),(1121,96768432914478),(1122,12765583798204147130397),(1123,4722803383716452892734),(1124,8855202846491604951089),(1126,316947410622438425180156444710),(1127,127008023109771),(1129,36574286196931022201487422),(1130,12282380345),(1131,9150666051479267770566),(1132,1044962122311065775),(1133,977397681265098894),(1134,279806791001833873881163767822),(1135,316949224232528776009104212016),(1136,1053962173196869770),(1137,599232499111769452597506064552),(1138,13614057440757258764296),(1139,1058448728514674830),(1140,91277699689437103546294314),(1143,1441214007528063023),(1144,235304079048766),(1145,114363101986887),(1146,8486322025257252274310),(1147,105565599940671),(1148,105565600006207),(1149,36573880323514957748928556),(1150,1121529363625943209),(1152,240188780772721979184090939440),(1153,911162559004888571988586995760),(1154,8356652372349728772538716756885552),(1155,121510599155912),(1156,136355079839911),(1157,1035943925054292115),(1158,132506722082992),(1159,14430118089),(1160,4746653365566915461932287771361414),(1161,36574175489444981777039408),(1162,8892366588004559020166),(1163,2629947),(1164,842269349062525062),(1166,12885418031),(1167,11806492703664571375664),(1168,3514721),(1170,103916399558813),(1171,8486484121854260568154),(1172,36574249204342790111494173),(1173,16644530293),(1175,3416379),(1176,10537361542),(1177,1925234),(1178,1040449725382910154),(1179,986406530055225478),(1181,981863339888590894),(1182,119861130412127),(1183,3481903),(1185,8264798949191549976654),(1186,113809252540550),(1187,1008884938055467054),(1188,123709286916303),(1189,1103483076057931942),(1190,14698111110),(1191,36574286084320138648584248),(1192,38689426680315922522431502),(1194,127005875388591),(1196,3416445),(1197,9150593972441799458873),(1198,4427475312559356477480),(1201,113811266068650),(1202,213310893555784),(1203,828762948495294599),(1204,120411020517523),(1206,12550627462),(1207,11745312907),(1208,12550791307),(1209,864771402401169472),(1210,12886327359),(1211,9187347846252192981163),(1212,13892968602),(1213,98416693690502),(1214,1085473625686343855),(1215,1794162),(1216,869297544769167533),(1218,13577348635934797389872),(1219,9187564043773251289260),(1220,134706416476340),(1221,842273747645841542),(1222,109411206029450),(1223,9150283194377475915866),(1224,1121528814071316649),(1225,3383631),(1226,2892111),(1227,8929151952371149840465),(1228,16644833409),(1229,1085494517078286505),(1230,1085473625149415592),(1231,1040432130981970062),(1232,8929260079443331440723),(1233,8486340029205837258813),(1234,8929206021953145167936),(1236,1053928081825734717),(1237,8892344067255361183910),(1238,1090003059340124272),(1239,13208413754460270542886),(1240,8634085096041432768608),(1241,102816149790859),(1242,842269348727054478),(1243,118761685950611),(1245,69521130766643865874161798),(1246,869295345141883022),(1247,132505715417264),(1248,72543814295617704243101838),(1249,3481969),(1251,123159933321309),(1252,1585329197751689233),(1253,131957301846188),(1254,3383659),(1255,38689906295681632461873181),(1256,1117012564825276509),(1257,1053963823470960778),(1260,8634058125027579388042),(1261,8634058125027579117706),(1262,132502963200105),(1263,130307833077932),(1264,1085496168627437740),(1265,4169446097500903030832),(1266,74962293200719305290121384),(1267,7084382987553988771984),(1268,14056995480657270898744),(1269,8486484158686758821927),(1270,255044362479333145473217339406),(1272,916150591401302634678472015922),(1273,38690090808160015501213752),(1274,8265123242997524987979),(1276,981890284097585215),(1277,98967926169768),(1279,284754923422195783419971215386),(1280,101716906614956),(1281,3099395317538511470598),(1282,8855274904080005603375),(1283,32340684347767820887670790),(1284,544987236320862256),(1285,13892706350),(1288,91277847263391892178780174),(1289,38688024574640084908064782),(1290,32342270848831749764554766),(1291,101167352037427),(1292,8855473062466562695215),(1293,1666398390298755122),(1294,8486466158039661658246),(1296,8523413684433464967302),(1297,8633913992245169733770),(1298,136343804387383),(1299,292766414593671194),(1301,8892199940523017183388),(1304,1878064824006098994),(1305,1441187618846269457),(1306,132505379938511),(1307,1035947225669755014),(1308,1711434386572542012),(1309,13651113095330943262770),(1310,13208332681418425950255),(1311,34156102421708652494954522),(1312,1058466322848465038),(1313,96718788480624496822640688),(1314,13023977843318680387640),(1315,32340979549718945017839630),(1316,113643491664804369251631160),(1317,1035925232752582790),(1318,96217066496138),(1319,1711429987989159996),(1320,3481963),(1321,103915594293390),(1323,11585073225236054728730),(1324,11806492703664235683857),(1325,4464548966684519170110),(1327,18438258805648117498970122),(1328,12685074613),(1329,1103514961828012178),(1330,38689574254271261716135983),(1331,109412103731213275081891914),(1332,111225898279992691517685777),(1333,8043645160598039691326),(1334,12214329391),(1335,1085491220020134095),(1336,129204361674891),(1337,1080943079768596527),(1338,1085496714558021774),(1339,1843264),(1340,12349530163),(1341,121510666248348),(1342,1013428127752904908),(1343,1035946125889749135),(1344,1035946125889749126),(1346,118761685901513),(1348,1013428127551553739),(1349,1657386792460615728),(1351,1040449725315760270),(1352,1013431426891849928),(1353,864776894657568827),(1354,118211594215559),(1355,121510464995532),(1356,114363102478511),(1357,936862535503896711),(1358,1085485721589465289),(1359,8855301946026721869968),(1360,9150670557827942711496),(1361,134704738697416),(1362,123709622509772),(1364,136904298930380),(1365,136352328261805),(1366,7084387452663326171179),(1367,121510196502728),(1368,1121529363693240532),(1369,123709890977992),(1370,136903694032953),(1371,9187577558973267247304),(1372,616566683083154481839636349067),(1373,1558298803491651610),(1374,1914089222441615402),(1375,113813011087535),(1376,1085491219147604166),(1377,232760536037143348928926007322),(1379,1035928531555958918),(1380,14631419999),(1382,132506252378321),(1383,133603213631654),(1384,100617260679225),(1385,14630510679),(1386,56221692228169096970223754),(1387,14362984543),(1391,14631485535),(1392,114852122309487822994112541),(1393,8855486620551492485288),(1394,1058466322915647686),(1395,119857237205085),(1396,133056142303399),(1398,101167352160403),(1399,4464630031477811691576),(1400,4722803383716721393726),(1401,38689094629935189986885658),(1402,38689574245281106435366974),(1403,436899197137535038),(1404,136904298914002),(1405,968376736504209471),(1406,1441187619047669789),(1407,130307833176236),(1408,1630365194696540234),(1409,1085496168627806416),(1410,8892375597952793968813),(1411,1121528813467541680),(1412,127008023134415),(1413,8486515704233438339277),(1414,114363102093451),(1415,599232499923529776281624625298),(1416,1008892084880941117),(1417,599232499222458924788975255720),(1418,11806461178466844139537),(1419,869297544769233071),(1420,981886983817895994),(1421,1085494518957400233),(1422,4464621024277013389359),(1423,228707009282110),(1424,4722803383716452745245),(1426,1855553423006335036),(1427,1121502422705299632),(1428,4722789854223926706202),(1429,4722789853673566847002),(1430,114363102478471),(1431,10469744731),(1432,1085491219147604103),(1433,8486466158589753508040),(1434,75264635363109005894017224),(1435,1121520017039089872),(1436,128104850071694),(1437,130307229155533),(1438,13208413754460270772294),(1439,100617193595046),(1440,1121523315976634537),(1441,833264349233897640),(1442,1040455771153162409),(1443,1121523315976364201),(1444,8560329705974331457736),(1445,1040455772629491847),(1446,1121530463808970968),(1447,936862535235461255),(1448,15200693630821596889168),(1449,8671005660219488985293),(1450,1080992019110232231),(1451,114857140314817162126262332),(1452,14630527069),(1453,9150593985088197378248),(1454,5030636812392517770641665379778620),(1455,132503232192657),(1456,70730683825120790760251596),(1458,1121528814205984976),(1460,100953275899619967203147855),(1461,100949475365900790123339790),(1462,8634058125577939419334),(1463,1085496168627699916),(1464,224854490456104),(1465,102814740267142),(1466,12550520966),(1467,38689611147776452572176413),(1468,9187573055923462799573),(1469,190773858123838),(1470,15680308985535077679152),(1471,1053937981860438159),(1472,4722789856972907151408),(1473,9150512881256066981969),(1474,596758433233301074223645048888),(1475,981886983818403975),(1476,264944558653512676857186967592),(1477,133603012305043),(1478,792729752087707787),(1479,12281389107),(1482,9187573055923462873297),(1483,576949579437753854169768378502),(1484,1441218405574623285),(1486,136902151184556),(1487,1089984367642452046),(1488,69521130771167260804972683),(1489,4746653365566915466453483746058440),(1490,2596428236361126785952045410631750),(1492,9799082127),(1493,1666466560019808338),(1495,990912328639266950),(1496,4169446102999400841278),(1497,13577312603838975057999),(1498,75264524642109967228846280),(1499,14497275987),(1500,9187564022332975931560),(1501,11437499272096421175334),(1503,8265123232005697019962),(1504,73148498570860252624249006),(1506,136354476007629),(1507,34156102421726245486452765),(1508,856719797112265680849350508615),(1509,9187573052624927908041),(1510,132506990485703),(1511,132506990485680),(1512,12322848430735546228806),(1513,1094475326778867880),(1514,1117015867320336594),(1515,38689094494803559316799526),(1516,1630361895557636173),(1518,6899911046515666509959),(1519,747786514375139103323181146126),(1520,101167351849095),(1521,127008090284167),(1522,15200693613227263066160),(1523,101167351947411),(1524,4722789856972907175984),(1526,981863890114289680),(1530,1666466566462398514),(1531,111838699131638170830815314),(1532,316947410622438421332469669935),(1533,8560329705972183711912),(1534,1089973376687325330),(1535,1089998115900416135),(1536,136901546647641),(1537,136905574121529),(1538,9187564032779745624237),(1539,136903762043084),(1540,1121523315976560841),(1541,8560329705974532849870),(1542,1085481323207401670),(1543,9187568552323835470040),(1544,1121529364297220297),(1545,8892389116998885998797),(1546,8486484144393913065499),(1547,11806492703664705593400),(1548,175926223003696),(1549,136905439715529),(1550,1914089222441812010),(1551,38689906390261073732845630),(1552,102816619479187),(1553,134706416484541),(1554,7858853456289592868936),(1555,1121523865061089449),(1556,7084346957107501006992),(1557,1121520016703463627),(1558,1040434330609311916),(1559,4464630031478080127036),(1560,842273747646120104),(1561,9187568547373482696884),(1562,9187568552321285021865),(1563,1040437628540108969),(1565,114363102445743),(1566,1085495067303846033),(1567,1085496168560664777),(1568,4722789854223926640666),(1569,842273747377643662),(1570,133603213639863),(1571,1990714),(1572,12987084341976450662429),(1573,1044962122311327951),(1574,8486479672687237652682),(1575,1121515068766748853),(1576,134704336044232),(1577,100949106403997718168084494),(1578,1121523865060548665),(1581,59485062437019035034756677438475403335),(1582,1842034374364004401),(1583,9187582063672540201140),(1585,133605160050835),(1586,1085496168627699915),(1587,9187564043225576104141),(1588,1058460275534569670),(1589,9187564044874642219212),(1590,1085495067505270953),(1591,79172421296209),(1592,133606837706953),(1593,1657386792527921232),(1596,113813078204570),(1598,13355924648406880313355),(1599,1040455772629557383),(1600,1044962121035997319),(1601,1089990971155439762),(1602,1121529363692978356),(1603,127008090284239),(1604,38688983890914605919617038),(1605,9150666051479267909830),(1606,100067437764751),(1607,1121530463137489065),(1608,423374103060561962),(1609,2596448044912654372142095438168120),(1610,1080949679992610877),(1611,436900847076180030),(1612,12618090910408166268998),(1614,8966090515553747280019),(1616,134705007132872),(1618,8892375600151817486536),(1619,1121528813870399686),(1620,1121523865061171369),(1622,106115557187752),(1623,8671010152272834715817),(1624,9187568547375093317812),(1625,14020966698481915248693),(1626,1747432393037717551),(1627,1819489987075645487),(1628,12765628834750780792858),(1631,1085463729074946190),(1632,113811198722191),(1633,9150620988537844391975),(1634,8633913992795529773222),(1635,9187564045425740357849),(1636,13208337187767973437478),(1638,1094502817254269129),(1639,1049465169229701254),(1640,233104049160251),(1641,11585037213481465929757),(1642,968388282986668167),(1643,1896072624640639014),(1645,15975159617400802197518),(1647,8265082710607321956496),(1648,113263389532298),(1649,14698045582),(1651,1117015867454546120),(1652,1040455770549117063),(1653,11585037196439035723823),(1654,130304208887976),(1655,8929278040516533821549),(1656,14020102020550418202669),(1657,8486488680436113498246),(1658,127005942538415),(1659,96718788444595699803717679),(1660,9150666050929376960608),(1662,118211795869831),(1663,67707557569739948162424879),(1664,1630427866859126826),(1666,1040455773166624934),(1667,1089950282781990928),(1668,1040449725651321031),(1669,69823804979453883109982342),(1672,11745247375),(1674,136355549028417),(1676,977399330801049742),(1678,842274297670393994),(1679,1094503917571063974),(1680,1085473625619234989),(1681,73148646153818941439819930),(1683,8486339975326613233703),(1684,15638126793),(1685,1121530462130905270),(1686,73148498426729119146459279),(1687,14429134919),(1688,127008760782983),(1690,1053944579802652841),(1691,100616455282835),(1692,6862977020473640075402),(1693,264948488215860274008162443278),(1694,127558852501670),(1695,1080977169931051089),(1697,1008891537675518010),(1698,8966153565948462915718),(1701,1085466478122492072),(1703,1085495068646342832),(1704,132503232192687),(1705,1581072),(1706,1062978720112394410),(1707,11745312903),(1708,75264561576132708304052391),(1709,75264561576132708304060583),(1710,1585329197751697487),(1712,111225640025577860217970735),(1714,1121528814205984944),(1715,1085491220020134100),(1717,4908912642396202648349303235002568),(1718,131957033476281),(1720,4746653366473757432139193024839814),(1721,15033958529),(1725,123159664599129),(1727,132502896590993),(1728,102816686727315),(1729,70428415436174596618125454),(1730,101167352111273),(1731,9187451438390478045365),(1733,114363102257227),(1734,12214345791),(1736,51681409065008),(1737,136903627759817),(1738,29319919406308679481688093),(1739,8929061901823173083271),(1741,1261583),(1744,13208386729564038815782),(1745,279807396055062014500664606760),(1746,9150454358654328373421),(1747,128106460790951),(1749,316945295002213565533790887965),(1750,297140974715081595626671513649),(1752,11476779147),(1753,103916198355125),(1754,98967926202513),(1756,36271648864101102483046444),(1757,990912328102002771),(1759,932341891634380939),(1760,8523413693231168536719),(1761,824255500577259655),(1762,932345739992227975),(1765,8892389113150192607367),(1766,1121530463808970936),(1767,75264524655624065786445995),(1774,3579087224650907090984),(1775,11806713414681264357435),(1776,1085473625216540847),(1777,1049465169229701263),(1778,227057741840443),(1779,1013430876934668495),(1781,162181455118376),(1783,13577380161132121882672),(1785,8195009592078595304595239553302568),(1787,123709823778905),(1788,1085495068646301872),(1789,29319882544347378251866159),(1792,8154037394664548139070),(1793,508958439301931055),(1795,13651135613328006242354),(1796,1117012562409168989),(1798,131956428775520),(1800,96768164479022),(1803,927827290380312637),(1804,1121528813870096557),(1805,932341341542989959),(1806,871575681714711783272266530833),(1808,788225053955334286),(1809,842269349196734606),(1810,136351656190009),(1811,136352327213111),(1812,4169387534761620635695),(1814,38688541105998743982129169),(1815,9150404794861318774800),(1816,6490985146439458115534816769703983),(1817,7600923328665922953231),(1818,1842038772410589241),(1819,8043708243427744768027),(1820,127005942538409),(1821,12282282041),(1822,6491118844265341811969377731731470),(1823,1121528813870317752),(1824,792354166447780901173894512687),(1825,3579087224651779645480),(1826,128105454166185),(1827,38689869402176441069002778),(1828,13208332681419566997542),(1829,1080992567254687822),(1830,9150512902143969075257),(1831,1085496168627544240),(1832,1053962166686457949),(1833,1945625415553613884),(1834,1121529913448792245),(1836,1085495066498629805),(1837,108203104088588605979025455),(1839,9150639005135377129515),(1840,777501306706093033125370069039),(1841,8855491099955487432747),(1844,79171347423311),(1845,106393072833234457305268316),(1846,79170139185167),(1847,10469777501),(1848,1116978477548707933),(1849,927827291655610446),(1851,106393072833234457305268315),(1853,131955220553809),(1854,106394327491054646451748956),(1857,8043708236831480209423),(1858,6125881977415719326687508350492710),(1861,8486470663288825249975),(1862,38689795628729638756933694),(1863,106393515834324201404899422),(1867,596757829619378413292138127536),(1868,9150666051479267893455),(1869,1008927827197329617),(1872,1121529363693052087),(1874,66499000698579723998519450),(1879,316949224232528776009641082936),(1880,8523373161384681005198),(1881,8892384612846214152361),(1882,1085496168560468137),(1888,1925210),(1889,1035937327380496551),(1893,13577312603838504894481),(1895,38689906381258822280511550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c13c89e90c59 0x1a343e78271159a 0x3fc2fa843109f2 0x14d423980f901fa) (w 0x4f432e8659127a 0x190431e8153061a 0x20343e942d780b2 0x164186813d05ae)) (q (w 0x194a02cc15315a6 0x54e32e865913d2 0x1f2a16bc37f1549 0x32342e7430d80b2) (w 0x34147588b610752 0xe0455243c7926a 0x13ee2d08aa489f3 0x123c27c89351542))) (q (q (w 0xf1c74c450194de 0xe9c5b043c78a4a 0x61e0c38535926a 0x2ebc1c280850e49) (w 0x164510846f070b 0x4f4552852501fa 0x116415686ce8b5f 0x4f407f87cf01fa)) (q (w 0x11da22cc83b111a 0x16bc1a08d310f22 0x285440a45af8a4a 0x147628e88868c5b) (w 0x3f407c87f90735 0xe6e09e80ff0f9e 0xe6c346c8031025 0x8421cdce270a3a)))) (q (q (q (w 0x20843fe88150a2e 0x16441287e5103e 0x197406080e10736 0x4f407f87cf01f2) (w 0x1ebc31687fc8423 0x1f3c07e80591042 0xe6c316c13d01fe 0x844079805f0c8e)) (q (w 0x19742d78aa10b22 0x3fc3e780f908f2 0x288a108c13d0b62 0x37c25d8009152a) (w 0x2eba1cdc0f319c6 0xe6c03e8077126e 0x389c5c287e08737 0x191c1cd83a9061a))) (q (q (w 0x1f3c23c865d0422 0x84609e8aa501fe 0x1ebc3fe80650c59 0x4f407e80591032) (w 0x22143f187f28b5f 0x341c35887aa8d9f 0x3e432e86cf13da 0x4f407f87cf01fa)) (q (w 0x221c4f687c48d63 0x3fc3e780fd0d62 0x1a3634686b1827a 0x235c21c83410709) (w 0x4f4552852501fa 0x14dc08e8802870b 0x1f3c07e80f90cba 0x116221cc13d01fe))))) (q (q (q (q (w 0x147421c88131986 0x16432e85af1c4e 0x4f407f87cf01f2 0xe1623c83850c8e) (w 0x205421cc3e70d0d 0x208c40c88210f5e 0x26b464a894e88b3 0x3fc3e780f90cba)) (q (w 0xf9c1de451d827a 0x22ac3148b9f1a0e 0xc4437386eb1326 0x3f407c86590a3a) (w 0xef609e80ff0f9e 0x1f1441d84391121 0x389c1de885d111a 0x3cc190805f08b2))) (q (q (w 0xdac25b84bd08ee 0x1641c286470736 0x3fc3e780fd08f2 0x1940bf4385827a) (w 0x1f14409883b1122 0xc420bfc85d111a 0x3e428e8a49115a 0x4f407f87cf01fa)) (q (w 0x1941628a468623 0x20843d787fd102a 0x20da1cdc8190fca 0x3e444787f713fe) (w 0xef609e80ff0f9e 0x2b2431f82110709 0xf9c0f58b7c8423 0xc145cf8d070dda)))) (q (q (q (w 0xe1632e8659129e 0x4f432e84fb1709 0xc4436744fb88f2 0x2b2432182108a6f) (w 0x197427d85368423 0x3fc3e780f908f2 0xce410844fb827a 0x253c67783848423)) (q (w 0x4f407e865d05a6 0x1464051888a8a6f 0x54c35287170b26 0x28e30f854512ca) (w 0x33bc2fe89970b75 0x4f228cc6590c4e 0x2acc10885af8a26 0x2acc2894211827a))) (q (q (w 0x4f455985ae8b77 0x2e7c4608d068b5f 0x3f41c281530c3e 0x8445644153827a) (w 0x349c0dd421195ae 0xf4402f862d17be 0x2a6402c865d0c82 0x19747128afc870b)) (q (w 0x1a8c315471780b2 0x1bac45b88ab070a 0x1eaa1c2c6590dce 0x18b41c28717162a) (w 0x2a641e887c900be 0x2e141d48641126a 0x3f407c84790cba 0x16407f87cf1c4a)))))) (q (q (q (q (q (w 0x84419c8513154a 0x17c45844385827a 0x6622f8c33b1916 0x16640ef805102be) (w 0x1f0441b888311f6 0x2202028c2d31112 0x144524886d15c2 0x18244ac88ab0c56)) (q (w 0x253c37486eb0c0e 0x197432c82d30e2e 0x4f407f87cf01fa 0x1fcc0f5891280a3) (w 0x1443fb87ab0fea 0x3e423c86410be2 0x3fc3e78e2501fa 0x4f4552839500b2))) (q (q (w 0xce42898211070a 0x39844094051827a 0x2a8419d86411876 0x1b644ac86570b22) (w 0xc2c37386e91122 0x1f1426782d30e2e 0x14443a888d0ff6 0x3f407c82110cb2)) (q (w 0x4f407f87cf1c4a 0x1ac4186405180b2 0x2a641e8880300be 0x144108865d0e86) (w 0x3fc3e78e2501f2 0x66623c8059027a 0xdac3df87550f85 0x200c3788a991162)))) (q (q (q (w 0x1474524849f0f12 0x122c1e386cf0332 0x389419c851308f2 0x3e407e80ff0f9e) (w 0x84402c813d0cba 0xf1c550419980a2 0x195c28985910916 0x1ba44488959030e)) (q (w 0x389c16987170616 0x1fec4e887c50f9e 0x196407c80fd01fe 0x21d40288211027a) (w 0x6644468059104e 0x18f432284fa80a3 0x389410884f9126a 0x29dc3f08059027a))) (q (q (w 0x14602888a7027a 0x1420c3c8af0279 0x11bc5d741998b5e 0xb5c54883cd165a) (w 0x6640288211027a 0xe4a0cccadf00a3 0x18fc0cc42d78006 0x1e243788716870b)) (q (w 0x196463285430c56 0x229c0cc864308f2 0x4f407f87cf1c4a 0x31e446b43c780b2) (w 0x3e425e87c7078e 0x203c5d786430a4a 0xe14028849d08a2 0x4f40cc82111566))))) (q (q (q (q (w 0x191c18843c7914e 0x19741e383fd0d9e 0x229c02880f908f2 0x16407f87cf1c4a) (w 0x4f40cc8211070a 0x38dc15540518fc2 0x4f424785f68333 0x2b4c3e9821180a2)) (q (w 0xe160f587648623 0xc42108c21115ad 0xb4c52743c78c7e 0x1f2434e87cc87fb) (w 0xd9429c446f916e 0xc3224ec35b0a4a 0x236c02f849d0d1a 0x11e41ad8ae51876))) (q (q (w 0x19741e383390a26 0x84418880510636 0x3fc3e78e2501f2 0x1f22028c059027a) (w 0x2cdc56b42119876 0xc3609e80510672 0x4f419c8b3715bd 0xd6e31f831180a2)) (q (w 0x302a1e3c8c10f7d 0xff441b449d8ab2 0x264224fc7e7106a 0x156429d84fb8292) (w 0x1c1c183451d8a06 0x14740a6846f0dce 0x191c59983d100be 0x197432c86d51532)))) (q (q (q (w 0x3fc3e780fd00b2 0x144c24b8b37061a 0x149409e80510672 0x2b7a186c31106b6) (w 0xce459b830d0c86 0x2be2028c13d00a2 0xa5c31d430d8862 0x2d345a085590c26)) (q (w 0x2b2420287dc8623 0x1f1a19cc051027a 0x1dbc378830705a6 0xf5c32e86591516) (w 0x1f6c1adc1eb00a2 0xce407c820f0f9e 0x2b2420387a9027a 0x23d219cc13d00a2))) (q (q (w 0xe4c1ea417982f2 0x144445d8acc88df 0x1f7409e833900a2 0x17c631f83388b5f) (w 0x20e22fbc20f0f9d 0x18263e1888b0d0e 0x153c2cd84d70145 0x146429b81531472)) (q (w 0x1f1c16983390946 0x28e09e80fd01f2 0x28c446835b0f89 0x1e7402883d70c12) (w 0x22ac37489590dce 0x1c5c37689c30dd6 0x3e402c8e250f8e 0xce4323813d01fa))))))) (q (q (q (q (q (q (w 0x17dc2f885af08c6 0xc7c55288ba8147 0x14409e83ff07f2 0x4f2051c3390146) (w 0x1b843e3415395f2 0x83c3e783d70f52 0x2ac42a180fd01f2 0x12440288153085e)) (q (w 0x28c19c863f027a 0xb4c1c240a38b5e 0x28e0518ad682a7 0x3e43ed835b0f51) (w 0x101c20287dd027a 0x29dc028813d0146 0x2b2432180a3827a 0xce631e80a2841f))) (q (q (w 0x270c2df83bd1045 0x5342c883090dda 0xe2c54788f51aaa 0x30407180f1008e) (w 0x28c1eb865d0cb2 0x1f4c0288407080a 0x1f3c07c805915a6 0x83a1adc13d01fe)) (q (w 0x83c1ad80090c2e 0x3fc3e78e250672 0x1b140c38059027a 0x14410783f90a22) (w 0x16656987d3027a 0x29f219cc07f01e5 0xe2c5478b3508aa 0x61c4a4800900f2)))) (q (q (q (w 0x1f4c02c84910d8a 0x10141fc80a315a6 0x14409e820f07fe 0x28a028c0a30c86) (w 0x289a028c0510c8a 0x73c504883b0d96 0x2c0c2e78da703a2 0x2e0202cc05104ba)) (q (w 0xbbc02c8d151192 0xe6a02cc0511c4e 0x11046d381d1039e 0x190431e8b030b9e) (w 0x12a474240a388ea 0xc2437388b70e4e 0x1c843e48279022e 0x23244cf827104ee))) (q (q (w 0x1640518d1508b2 0x11d4320863d0982 0x14423985f5083e 0x28e4cf87c880b3) (w 0x2134019866115e9 0x20a44208847107a 0x190431e84c100b2 0x1e2a02cc473083e)) (q (w 0x12a424f886f1d06 0x1ba445b872712b2 0xc0209ec0510dce 0x4f609e88ef192a) (w 0x1fa44238a3f1091 0x1f2429e813d1052 0x742208da71572 0x2d3431b863304f2))))) (q (q (q (q (w 0x11c59d834500b2 0x179c07184ef0006 0x11d420f843d08a6 0x3fc0788a7b08e6) (w 0x18f426080f901fa 0x208202cc0c10c82 0x389c40b41879412 0x1662878058841f)) (q (w 0x11d4079843d1319 0xe321adc05908e6 0x2dec65c4385874e 0x211c41e86610186) (w 0x213441488410fd2 0x20da1c5c05111f2 0x20d43d887e70616 0x61c730430b905e))) (q (q (w 0x1b9c45b86d90f16 0x61e02882c70602 0x61c40a8a091075 0x173c539418780a2) (w 0xe2c712818703a2 0x210421387e8830f 0x1ca437383091052 0x6ec33086bb116e)) (q (w 0x9e408b817f0a7a 0x110413882771606 0x23dc2778b3b030e 0x17d41a2805f0f92) (w 0x3cc4b7841f08a6 0x18f4260847308ea 0x29ec07e80030c82 0x5fe02880ff0a1e)))) (q (q (q (w 0x1f9a0c3c0511b21 0x173c0e881871152 0x143c18684ef1676 0x23e402c835b02fe) (w 0xc0602880ff0c82 0x3aa186c6670609 0x10e43e6404f809e 0x1f6c3e887dd0f52)) (q (w 0x3f431e86410602 0x1a6c027804c81d7 0x32e4561873102b2 0x20f406182cd06e2) (w 0x20a442087e9108e 0xe1432084c101d6 0x3fc1ad80590c7a 0x29a43df404d80a2))) (q (q (w 0x284c4e181631cc6 0x38dc37286670dda 0x13e09e830b058e 0x1fa44238bc71091) (w 0x14f402788291082 0x18cc5a682790a86 0x107c2f383450c6e 0x1dc23984750f92)) (q (w 0x130447c804d00be 0x3f400186410c7a 0xd6c0bf80ff14f6 0x1104319404d80b2) (w 0x11cc23a85e7068a 0xc02c817f009a 0x13607c8a7b06b6 0x36aa027c1db0fb9)))))) (q (q (q (q (q (w 0x211c41e85930cc6 0x14442487e91082 0x1984331889080b3 0x4f60198af481d7) (w 0x211c3df83e50485 0x4f609e817f90f2 0x74409e8be91081 0x114c27483b10b9e)) (q (w 0x18f42608473083e 0x1f446b980f50066 0x14402684eb01ee 0x4f420d8e9a827b) (w 0x4f602684eb01ea 0x264c3938bc91165 0x1a1a180c05106e2 0x210c43d87bb064e))) (q (q (w 0x34fc1808b508617 0x5fa180c0510616 0x211c44487bf03d6 0x34fc343417f8602) (w 0x21bc3dc88711082 0x1f4407a817f10d6 0x13ac31e84c11ae6 0x305a09ec04d027a)) (q (w 0x3dc275417f8066 0x19043e6804d027a 0x4f63eb850d009b 0x2b0a180c05116f5) (w 0xdc402880c3059a 0xcc23c8e008617 0x4f402680510cca 0x7cc3e4404d988e)))) (q (q (q (w 0xd6e0b1830a827b 0xe16028811d0d7d 0x1e8a1c5c27916ad 0xec4550438d875a) (w 0x25f43e4439b875a 0xeb62b28c26874f 0x1f221d8c0511bc9 0x107443d43bd8e92)) (q (w 0x21441f18870883b 0x11061b88b008873 0x1faa22cc5451181 0x39f224fc851118a) (w 0x7fc0e644d780a2 0x1436140867a89d7 0xc220bec17d0f91 0x145422045199c4a))) (q (q (w 0x16be1788cf68a6f 0x1eba2f3c6610fc1 0x3aca2f8c7bd023a 0x1cd473b45f5821e) (w 0x1dc22fbc051117e 0x474411460988a6 0x199470646139106 0x196602887a08c5b)) (q (w 0x22fa32ec2ef0f9d 0x144579468780a2 0x1a6e2b285ca8d1b 0x13423986091ad5) (w 0x1ac65cf885c8c13 0x1422233c05108cd 0x144282450980a2 0x12ae02884aa8a0b))))) (q (q (q (q (w 0x129a254c0510951 0x14428344a780a2 0x11ae028846a8a0f 0x12b2236c05108d9) (w 0x14448244ad80a2 0xefe02883be8d7f 0xeea1e0c0510781 0x1441e143bb80a2)) (q (w 0x1b2e02888a88787 0x2402367c05115e1 0x14427646d980a2 0x1b860288aee89db) (w 0x273a374c0511749 0x1443c646eb80a2 0x1a8602886a08e2f 0x23c2392c051163d))) (q (q (w 0x14432f472d80a2 0x1d560288b2a8cbf 0x2dda2edc0510bb5 0x144194476f80a2) (w 0x1dc60288bd08653 0x2da2271c05109c5 0x1441be477b80a2 0x26e028809a86fb)) (q (w 0x231a197c051065d 0x144648478980a2 0x109e02884268f1b 0x23323c8c0511761) (w 0x14460f479d80a2 0x1a2602886888f43 0x1e7a3d1c05111a5 0x144617479f80a2)))) (q (q (q (w 0x1f0e0288b288f5b 0x296a3f1c0511411 0x1443ab47f980a2 0x1ff60288cd08eaf) (w 0x29922bac0510ae9 0x1444f147ff80a2 0x204e0288e029007 0x325a3cdc0510f35)) (q (w 0x1445eb482580a2 0x2216028895090cf 0x3102445c0511c39 0x144735489380a2) (w 0x22860288d94912b 0x38a2453c0511639 0x14472348a980a2 0xee028803a915f))) (q (q (w 0x3b3a458c0511d5d 0x1445ae48b780a2 0x23160288c48917f 0x27ca463c0511d1d) (w 0x14459048c980a2 0xe602880389197 0x13ca020c0510081 0x1440c944f380a2)) (q (w 0x64602881908327 0x324a466c0511d19 0x14446f48d180a2 0x14602880d491a7) (w 0x3566e6855918bd 0x173c59983a91745 0x2acc30448db880a 0x237e2b28ca88c13)))))))) (q (q (q (q (q (q (q (w 0x237a475c293189d 0x4442b282951962 0x237e33387ce852b 0x1f62476c72308d5) (w 0x1b5462648f1864a 0x1fa247cc491080a 0x7f43e448ff81f2 0x241601182749203)) (q (w 0x1fa441482cd19d5 0xc4e94913908e 0x20ca48dcd711666 0x237a491c7f3059a) (w 0x2ee4589492d81fe 0x24e600f813a926f 0x24f623684290fa9 0x25060e48de30395))) (q (q (w 0x13de1b884f710c5 0x13dc43687b710bd 0xe3427744f7877e 0x9544c4494f9ace) (w 0x34f212acb4d1c7e 0x13ee2ac864509f6 0x2abc2298a991781 0x9e424c495188e6)) (q (w 0x255e2d7830512a7 0x4d419f86450899 0x361a4afcbff089b 0xe8c2df4961980e) (w 0xfa439a87630a0e 0x18dc2b18c5087d3 0x34a42b5496b8c76 0x34611880d09307)))) (q (q (q (w 0x252e145894b1b99 0xa24c6c1410369 0x2a024cbcb65034e 0x3a485c0051216) (w 0x1b0c71e400f931a 0x1dc65f498d8de2 0x26b64ac8724934f 0xaf24dcc0071719)) (q (w 0xbc445449c582b2 0x273e0b187549153 0xf8c28489950781 0x274609788e6932b) (w 0x3424e9c0411099 0x133c47f40d185be 0x9c24eac4c71086 0x4c42a049d78522))) (q (q (w 0x27a64da80f293c7 0x19144da802313b5 0x27be202899693db 0x27ce21f80bb0161) (w 0x12b24fbc4290d19 0x331c5a649fd8852 0x29d408a49ff8ab2 0xc03d89ba9413)) (q (w 0x12a24ddc181030a 0x2d945a94a0d8182 0x283e2008a35063e 0xbca50ac1c90f91) (w 0x33ac154886f19d6 0x28dc16b8c4c85e7 0x83a16bcb6d180e 0x23643e4420f9c4a))))) (q (q (q (q (w 0x289e6a887c8943f 0x172a514cd6b087d 0x1a1c5f24a2d959a 0x28fe21484a8945f) (w 0x1fc2236c42908d9 0x237c42188310f26 0xc1434386e6948f 0x8c001846e9493)) (q (w 0x145fe446f8e0a 0x2d241ac853894ab 0x29764e1865e94b7 0x240a532ce4d1079) (w 0x240e32f8a2f1386 0x3882534c1eb0fc5 0x76c5174a7382e6 0x28c6518872494eb))) (q (q (w 0x197a53dc4090b9d 0x131c2824a7d957a 0x27b604089ec9507 0x3952210c2510841) (w 0xa4c1894a878526 0x2a36528865e8527 0x164c33186871649 0x72c49c81c8951f)) (q (w 0x2a461f985069273 0x386a54ac3e30a11 0x7ac7654aa78266 0x154e0a28552955f) (w 0x20c4ec89090399 0x2af6389872c9573 0xf4a561c1d90f35 0xdc453e4ac580e6)))) (q (q (q (w 0x231652288c494fb 0x12b20c9c9a50325 0x2064410842906e2 0x26b432b49a59036) (w 0x6f43668a04935b 0x11fc37e46cd8376 0x2af43994a0588f6 0xf7c1ed86fc8e67)) (q (w 0x199426a868887b7 0xb1446f879a948b 0x17f43754ac985f6 0xc94476872c8dd7) (w 0x2b2e0f5818691db 0x1e7a569c2c71359 0x794286479f8bfa 0xc16183830503be))) (q (q (w 0x143659b84910c11 0x52c0478019004d 0x18ec1b4853f07a6 0x6624b855f0666) (w 0x2932013cbb70951 0x34c44cf408f9842 0xcce26787f48297 0x167a1b4ca8d0afd)) (q (w 0xa6c18943a38746 0x12a649c87c8892f 0x14fe52382c50de5 0x6d22afc2210ea9) (w 0x11c6c141b583b6 0x1e1c0798083161a 0x1bce08880830516 0x283a1b2c3650ad5)))))) (q (q (q (q (q (w 0x113c30647558b42 0x1e3c1638ad30ca6 0x30c4568460d8d0e 0x283e66b8658933f) (w 0x8a42c58d4b0391 0x29361f18802948f 0x215c42a8603109d 0x21da42dc85110b6)) (q (w 0x76c54549b19362 0x11b6192846c951b 0x1f74568ca5d0b81 0x6ae2d381aa95af) (w 0x21ce4398a3b10dd 0x1cb251dc6650075 0x156a56cc8df123a 0x237c421887b083a))) (q (q (w 0x178421488728ab7 0x21ce26486888bc3 0x18dc221c4550885 0x2c4442144559906) (w 0x34fc193887a95b7 0x1f6c0ed8dee864f 0x7445174add8fba 0xa442b28c8495bf)) (q (w 0x9d46168d5895c3 0x8cc08a829115c2 0x22ac32c42338452 0x21e403286da95c3) (w 0x1fc236dc8310f76 0x21ac43c885306b6 0x1f5a1adc9c71062 0xa5c6e64aeb8cca)))) (q (q (q (w 0x43c08984110c1e 0x2bbe5ca89968823 0x9c2578c3531b71 0xc4a579c28b045a) (w 0x72c656816f173a 0x3644f680089607 0x3cc4b880e113db 0x1f243e882af0106)) (q (w 0xae44184b1185ee 0xa3c019827101fe 0x250a589c65b0072 0x9c45f088310462) (w 0xa3c58980f301fe 0xec32d80330072 0x1f243e5891d0cb6 0x2c443e549439622))) (q (q (w 0x4c43908a369623 0x20dc51180ab14de 0x20c01980e3170e 0x1c9c3c783fd13da) (w 0x30458684b30956 0x1f3c07284a312f2 0x15c454c836b1876 0x27b615a82768967)) (q (w 0x25e44b6812f1c36 0x288c05c882e9627 0xcc4bc8b0d1626 0x15c425980b98106) (w 0x239c097896c8967 0x2e445a882f12f2 0x239a45ac0830066 0xc6c0764b139886))))) (q (q (q (q (w 0x2554076ca37068e 0x38c5c380ab0e42 0x13841c089791626 0x2a6461d80e50106) (w 0x12cc45a87db0946 0x29c4098842a8967 0x25ee4bd8954916b 0x12b24afc97912be)) (q (w 0x10a41b5865501ae 0x11843e98a1d0bf6 0x2ac05680a50e42 0x190c41780e3170e) (w 0x252441c88b512be 0x304288850f0c7a 0x196c01989791626 0x2442052c4050106))) (q (q (w 0x2406d80ab0e42 0x1d1a06bc08312f2 0x5bc15a821302a2 0x4bc70d81cd1446) (w 0x25520a8c08312f2 0x54400480d70156 0x54c41b40d792f2 0x35c4b887b1106a)) (q (w 0x12cc1eb8405014a 0x3944a18b110066 0x2c62052c7cf05a6 0x250c0198971100e) (w 0x35c20280b882a3 0x2e64a18b1102a2 0x2e458986431631 0x2c4401980a5099e)))) (q (q (q (w 0x29607289430106 0x364004812f1369 0x25e407c87e712e2 0x3fc0418033014a) (w 0x165a052c9431622 0x1da415740b98006 0x296052894312f2 0x7ec20c8cf50de5)) (q (w 0x26f401c828f0f0e 0x20c588865b014a 0x25458640a59286 0x2dd43e640d79372) (w 0x22072c033025e 0xe1c07141519a6e 0x140e789ed1376 0x20c4bc80e502a2))) (q (q (w 0x25e40728151067a 0x203c4bd40e38106 0x25454c8c3b01c6 0x25e406b80f503e2) (w 0x38c07281cc81c7 0x2c444a18083014a 0x4c43e440a58fa2 0x33d42f48d5881c7)) (q (w 0xa3c13a82710dea 0x49c66240e58072 0x6744b14151822a 0xf541d283d282a7) (w 0xec07f87d6833b 0x2b8a072c0e50f92 0x3920f8cb5511c2 0x3fc57540e59146))))))) (q (q (q (q (q (q (w 0xe9607f899883f7 0x7ec01c828f04e9 0x37342e48b0e83f7 0x8ac116824f0832) (w 0x8ae1478271051e 0xa3c1158db3164d 0x18fc1fd846e8457 0x24dc2e78be10c7a)) (q (w 0x396470c81a90e0a 0x26741478b27022a 0xe9401c422b8456 0x3940fd822b074b) (w 0x4e47618b4e83f7 0x11864cc80388457 0x118414a863d1321 0x7ec1f58205020a))) (q (q (w 0x29ba0fdc7d101ca 0x15b425084b1137e 0x242409885a31582 0x10146fc89ab0b9e) (w 0xa241468115051e 0xa3c01c899903fa 0x25f437984208073 0xa26230803919ea)) (q (w 0x25f414481530229 0xe46c281fd0072 0x4546f0827082a7 0x173c0d483eb0513) (w 0x25f40a98405020a 0x7ec0fe87d10072 0x53c619403981ca 0xac416c811504de)))) (q (q (q (w 0x1904230828f05b6 0x54e1478270829f 0x3a842a18a5d0b79 0x19040a78b2703a2) (w 0xec43d8645083a 0x118431680a50f92 0x11841478b170072 0x9c201dc0ff0072)) (q (w 0xa3c0a7c2e90466 0xe61d2803b0072 0x1a8437888ef0fb9 0x212c30188408077) (w 0x7ee4238845107e 0x1742119c4810a09 0xa4413a428d8aca 0x76c731412b8256))) (q (q (w 0xfae18e8c1285d3 0xbe200cc3ff0031 0x1467942f9800a 0x5fe333817e87ff) (w 0x269a210c6710b5d 0xbdc474446182e2 0x143e3378a908967 0x2a522cbc6651505)) (q (w 0x34ec05245af8cde 0x1bce39f80a48bd3 0xc2a020c66b0081 0x19bc1f4430b899e) (w 0x1bd6019879287d3 0x19da0dac2f10369 0x1984375466d8cda 0x1bae5d08b328cef))))) (q (q (q (q (w 0x29239fc75b0149 0x1994445474791ba 0x1da601988a08eb7 0xe6a280c4050a01) (w 0x237c4e9439b8632 0x2be05784728f27 0x2b4a425c0331591 0x20c488488b8066)) (q (w 0x198e33188b69143 0x234a451c6651195 0x19c44ab48b58cd2 0x22de1788e308ce3) (w 0x3902335c66b1189 0x19cc46848c585e2 0x9ce1398b088ce7 0x5d2465cc35126d))) (q (q (w 0xbc44c641758066 0x101c03983d085e3 0x1734299858e880f 0x168c65f80451aaa) (w 0x1160f981730392 0x72617d88df060d 0x22c2020c61d0081 0xbdc1c243078cd2)) (q (w 0x35608980d4870b 0x1e7a458c66f1329 0x199c445479f8cc2 0x222e33788cc8ccf) (w 0x232a139c33b04e5 0x2a144a848cb851e 0x23462ac8986919b 0x3594014841113bd)))) (q (q (q (w 0x7444b187c88823 0x23760e9855291a7 0x3352470c99b0f91 0x17ac23848e98806) (w 0xb2e1658cf08bd7 0x244655285a70b9d 0x1f2249bccbf0f91 0x1943e04127824e)) (q (w 0xd961b286348f83 0x2daa4a1ca450f8d 0x53c0724951957a 0x23420a7c3a5051e) (w 0xa3c31e88cb1c32 0x232e1d28b2701ca 0x1b6a0a9c1530749 0xe40a9821501f6))) (q (q (w 0xcc1d28b27057e 0x53c08b8a3b1062 0x1d4a36dc1ad1196 0x21ac07b87f114f2) (w 0x20c41d2828f0c86 0x26c429648cb829e 0x21f46e6854310ee 0x54c5e9824f0832)) (q (w 0x1af449787831196 0xcc03281bb0d76 0x53c14788310f76 0x8240e881170072) (w 0x3941008205022a 0x9d451d83a50db6 0x337a0a9c3a5051e 0x173c2c7838f081a)))))) (q (q (q (q (q (w 0x158c2d18173008a 0xe41da8c85022a 0x18f429182950c86 0x1f2407281fd19ea) (w 0x1161d2828f02a6 0x242d982351a45 0x25f452982888403 0x54c3e480f71456)) (q (w 0x3941d2828f029e 0x10541c68200840b 0x6a42e78bcf19be 0x9c46f08115008a) (w 0x8145f080f100ee 0x25f407d80f71456 0x53c0a987c903fa 0x3941478039076a))) (q (q (w 0x1ea201cc0ff074a 0x7643dd404583b2 0x21f44d88a0e81cb 0x17844d0414f90ee) (w 0x1f3a0a9ca310ee6 0x2d6428341a98072 0x81621884728403 0x1ee2104ce230f91)) (q (w 0xa263d887b30486 0x2cfa147c12b0229 0x107453e42958292 0x18b4435885310f2) (w 0x212413f8890871b 0x222c448438f9046 0x10361eb8996874b 0xa22291c27f02fd)))) (q (q (q (w 0x1552144c7bb1a7e 0x7ac3cd455582c6 0x18b626388508bc3 0x17042de83e31c95) (w 0xdee1cb837a8d77 0x1af6550848f0a25 0x331c00c8ca10a25 0x156420283eb13fe)) (q (w 0x115c44d8ca48033 0x21241f1883c8db7 0x232e554863a9137 0xa32468c3e3106d) (w 0x168434d428d83f2 0xdf61cc837c8d37 0x13421ccc14d0f35 0x255e282850907ba))) (q (q (w 0xaa4153803502d5 0x2d61a880b482d7 0xcc451a88091539 0x16ee47c85ba9013) (w 0x8d45c5862f0bf1 0x894290805318c6 0x14e6318235087a 0x8962ac86db181d)) (q (w 0x223221ec00313b5 0x17e642388211486 0x15242a38da31119 0x18be2e085bf0a8a) (w 0xefa36dc3011971 0x145c59e43bf86e2 0x164c639495f864a 0x1fac162883c92f7))))) (q (q (q (q (w 0x26560b18856931b 0x64e46f83010325 0x15e2180c1631125 0x180c441499b94a2) (w 0x219444788711112 0x223e62d852a8c07 0xe9642e83a510fd 0x267606182c51125)) (q (w 0x30424d0c0051a89 0x56c33d49a78baa 0x56e13d827d196a 0x19e0b080670709) (w 0x15e210fc0bd043d 0x14b21cbc397073e 0xa20a0c1470282 0x1d524d5cd65075e))) (q (q (w 0x23942e04755863a 0x20ca1abc35506ae 0x2082472c8350a2e 0x12043c4470b8e16) (w 0x23d4011843c9373 0x12ca21ec083039e 0x7043e448f582c6 0x26ee58686168383)) (q (w 0x137426d864318d5 0xede1db81cc89b7 0x2a2a26ec543113d 0x274244fc8490a7a) (w 0x8a414f49bd8102 0x9413b827502aa 0x26c458040258072 0x9d20aac87b10f2)))) (q (q (q (w 0x267c51749d19536 0x1136320844c933f 0xc6419a836316d9 0x246c53749d38ad6) (w 0x19144e984050ac6 0x11340ab86470c62 0x277e32283929237 0x15a42b68b310632)) (q (w 0x113432380031236 0x277c606456982ae 0x246e0018319066a 0x2cb42e785a70725) (w 0x80467f45a78006 0x2943968a2f1242 0x1f224f6c3d7076a 0x169c4f689ff9b8a))) (q (q (w 0xa2c322811515be 0x237c052891b0ada 0xed432381a90072 0x15a4226815704f2) (w 0x15a432289d28ad3 0x55e22681570c8e 0x4ac13a864503e1 0x19145b641f18006)) (q (w 0x159c18c833506c6 0x67423741f183e2 0x19145f0812f0046 0x39142b6419d84ea) (w 0x11340f8819d113a 0x2f8432381570006 0x381c3e2415782ae 0x1b2c3f7419d8f72))))))))) (q (q (q (q (q (q (q (q (w 0x19140ab41f193fa 0x29429e8a2e82af 0xed40d4803911be 0x5bc3c0433584f2) (w 0x2040978e1b039a 0xcd601c83350f92 0x276a0a9c1530e49 0xc04089bd120a)) (q (w 0x16fa1b1c3350c8e 0xdac4e883d70c9a 0x33406088a903e2 0xcd43e981530672) (w 0x1cbc0d4814d0f92 0x180c34387630e5a 0x2941b187250ee6 0x191c226803911be))) (q (q (w 0x19043ef83b50c82 0xcd6322833514f2 0xc8403f89df07a9 0x1e24435887d1932) (w 0x1c8c1fd83d70006 0x29419a84050e5a 0xed4320803911be 0x29e451843638c8e)) (q (w 0x13cc214862104f2 0x1eec435887d10fe 0xe446f83b5014a 0x1fec0668338889b) (w 0x1a2424088750992 0xf5c0d48363089a 0x237c0528335080a 0x191c1da86410072)))) (q (q (q (w 0x21a437b886086c7 0x294396892106c6 0x191c1da803911be 0xd8e19a840507ae) (w 0x1064642827913d9 0xe446f840506c6 0x55c32386410352 0xea44ef4363866a)) (q (w 0x1f241b18b2d0b96 0xcd40ab86470006 0xe446f899e82af 0x5bc1da81a9014a) (w 0x7340fc81d11c36 0xcd40ab8081025e 0xcd60a68a2e82af 0xfb42b9436384f2))) (q (q (w 0x130c4548d610ce6 0xe743ea87e10fba 0x6a43eb87890d9e 0xed405286870ec6) (w 0x91c323803911be 0x17fc1af43ed8fb2 0x358445e8323073e 0x1f7464c81db116a)) (q (w 0x1f843ea87d30fbe 0x1d8c56c8723010e 0xfb427e86870efa 0x237c32387d902ae) (w 0x6a41da80a50072 0x35841cf835e889b 0x120c23e81db116a 0x1f8405287d30fba))))) (q (q (q (q (w 0x21c0d487d9089a 0xed405286870ec6 0xfb427e803911be 0xd7e32087c902ae) (w 0xfda1cfc0fd02ad 0x1b3c191839d0986 0x91c3eb8c990f12 0x1f7c56c8723073e)) (q (w 0x2943ea87d30fb2 0x21c01c88df076a 0xd7c2d8864702ae 0x92191c6410f92) (w 0xc8c19f806f026a 0x267c0d4402582ae 0x237c0e681d11c46 0x9409781f70072))) (q (q (w 0xed4052815700de 0x19145af85a6804b 0x2f741148d590812 0x191c622827504e2) (w 0x169a191c02502ae 0x10241018a7b0b46 0xed4052803a8407 0x454101803a86bf)) (q (w 0x237c19182790516 0x4ac32381a90072 0x941da80a50f92 0x9e41af412b82ae) (w 0x4d464082750ab2 0x6a401c88df0256 0x36d2095c7c9004a 0x4bc0e682750516)))) (q (q (q (w 0x55c03780250256 0x4bc0018ad5004b 0x17843ee412b8102 0x7dc46f87a90e0e) (w 0xed4052812b03f2 0x73401281a90072 0x259a095c081025e 0x4ae001812b0516)) (q (w 0x1f2401c88df0075 0x943e6403b84f2 0x85416382a882af 0x6a419c82710182) (w 0xe446f86a10d16 0xec0ab83b5014a 0xed4052812b0352 0x55e2ac8c808077))) (q (q (w 0x6a413c817f0f99 0xe446f86a10de2 0x7de01283b5014a 0xf5c2a188df15ad) (w 0x2043e4853d15ca 0x1bc0ab83b5014a 0x320419f8a410072 0x1be63f863f0a4a)) (q (w 0x4d45f182731009 0x55c6b6876a8103 0x80e64080050006 0x4d413785ed0c6d) (w 0x2b72101c20318fe 0x347c2a1803911be 0x270c640833f026a 0x80c13c88ef0dda)))))) (q (q (q (q (q (w 0x20409587c90352 0x55c3ee815700de 0x1bc040802514aa 0x365a037c13502ae) (w 0x12443624081800a 0xc17e8338826b 0xd8c4e84157800a 0xed405286d51532)) (q (w 0x3f40d4803911be 0x55c03788f90a22 0x212a101c135004a 0x370c0a6426f83d6) (w 0x1c1c3cd414d83a2 0x237c1da80a5029a 0x3f403f81a90072 0x29ba0a6c135004a))) (q (q (w 0x55c101814d09b6 0x9d209ac135004a 0xe1c63285650456 0x7dc095806f165a) (w 0x45456f85a680df 0x9e414582910c7a 0xf4c011890514aa 0x6a401c88df00fe)) (q (w 0x1bc1da80a5004a 0x53603f86a680df 0x301c362406f80de 0x2b0a0abc06f07f6) (w 0x2943e687a9058e 0x102401c88df076a 0x80e67f818683ef 0x6a409581f70f91)))) (q (q (q (w 0x1be0378157004a 0x1bc09a807f1381 0x1bc01d86c5067a 0xee037803a8257) (w 0x4ac01d8cfd11d1 0xed405286a08077 0x1e12037c03911be 0x1ec0bc412b8006)) (q (w 0x16dc333407b8006 0x2a7a09ac1870d12 0x240c3fc41578222 0x5e60ed82fb123a) (w 0x37ca0fbc2f10d41 0x1cc348422b847a 0x1efc0f58846847b 0xd642f5876084e7))) (q (q (w 0xc7c5e58b6f063e 0x26ac6038b79169a 0x1ab448342fb8ab2 0xcec1e68c870a6a) (w 0x31b431d42fd809a 0x7ac3d443238aca 0xcfe6c687ce867b 0x1d3401089e917fd)) (q (w 0x25521acc13113c6 0x20e21afc5250be6 0xcc1af851f0c8a 0x190447b435f867e) (w 0x24741af83639022 0xd8e48e836286bf 0x25521c3c01d19e9 0x845a281cd1686))))) (q (q (q (q (w 0xe1c3a689050296 0xd7c1b1813113c6 0x8605283b5067e 0x2941da838706b1) (w 0x247401085d50f92 0xabc04788e68297 0x14944ba813114e2 0x1f2c01085d50296)) (q (w 0x2d0a010c7cf05de 0x23e17a8277052a 0x131c1f285a90a0d 0x25ba0a5c0a50cb6) (w 0x34408a4295819a 0x91c4eb828b038a 0x17bc1188d811842 0x2443c886110fa))) (q (q (w 0x1ea21afc07d00be 0x3d457d87d30296 0xabc06680f300be 0x3cc07c864506be) (w 0x2bec05283b50c82 0xabc06684a3052a 0x52e010833f0fb2 0x1bca010c0210fb1)) (q (w 0x2bec3e942959b36 0x10a41b8829486bf 0x2cbc05287df0fb6 0x19040a580a5064a) (w 0x861af80210c8a 0x8415c874912d9 0x23a010c2af067e 0x844ba408f837e)))) (q (q (q (w 0x8401c8a6c8043 0x284255414b8f92 0x1843938169094e 0x1cfc0c6876300c6) (w 0xdc43b28a8b0e8e 0xcc43c841d0f76 0x271c380814b035a 0x16c419384a301ee)) (q (w 0x3fc05283b501f6 0xb5452f40618042 0xc40508001028a 0x15f42df86570022) (w 0x22cc1df8cb9094e 0x1c9c4e689c312b2 0x1cd439d87371326 0x52c0d6865b0066))) (q (q (w 0xc9c25180f7138e 0x3fc1da80fb0b62 0x164c05283710042 0xc405081688003) (w 0x32e4253857d0022 0x1c9c4e681e3077e 0x1d8c3dd80611326 0x164c4bd86e90e7a)) (q (w 0x6b432d803306e2 0x128c07b89c70296 0xed407d85b1064e 0x401080ff014a) (w 0x196c3eb87db0a0e 0x128c07b89c70e02 0xed407d85b1064e 0x601080ff014a))))))) (q (q (q (q (q (q (w 0x19aa008cd530041 0x1f8413c801d1af6 0x2ce46568b0312fa 0x17c0e5816f13c2) (w 0x1f743e385e903fa 0x52c3eb87db0f52 0x3ec07b80ff0e02 0x760008021055e)) (q (w 0xa6c2fd83610b85 0x43c4c08651082a 0x27842c883af0226 0x18601c85cd0ba2) (w 0x182031c0010fb9 0x1cdc4ac806303fa 0x196c00883e50a0e 0x1c040a580a5076a))) (q (q (w 0x3fc07b89c701f6 0x150c2518021055e 0x2ac414d4011803a 0x44c0878981160a) (w 0x17444f086410836 0x150c008887b03fa 0x3fc07d8001003a 0xe40a58701055e)) (q (w 0x4605283b50042 0x306c65383c90829 0x24e465f86410a4a 0x24c14e810f02de) (w 0xebc0b78981197e 0xe42e685d113c2 0x1f5c00885f6803b 0x744cc89b31572)))) (q (q (q (w 0x25dc4be40218946 0x26442ac8cad1272 0x8600e80390042 0x1f7c2fe8ae10c4d) (w 0x266432087e10022 0x7413c8543173a 0xa742ac894080c3 0x7401c806102de)) (q (w 0x173c2c889ac80c3 0x159459c89990126 0x1844be82bf195a 0x740108101138e) (w 0x214a00ec0110946 0x1a22010c8790db6 0x1832030c665098e 0x31742ec80638ef2))) (q (q (w 0x164c10b857b0f1a 0x1a8434587fd14a2 0x40601982c7151e 0x18e0198c5d00c5) (w 0x4042ec87770b79 0x270c10b857b0f1a 0x1a8434587fd14a2 0xcc1638a8f089e)) (q (w 0x52e2c98667073a 0xe740a583531711 0x1b9440185bd04fa 0x1a8437887fd1386) (w 0xcc1638a8f089e 0x1f4a0a5c5930cce 0xeec233885d1d32 0x1c8c38985770bae))))) (q (q (q (q (w 0xf04006846a82d3 0x2841bc842d0cfe 0x5a42f18b01094a 0xd3c1aa8547110e) (w 0x1cb439187130dfa 0x1c943b987fd14a2 0x2a3c22785b101d6 0x164c3338033058e)) (q (w 0x1c64384883b02ce 0x2f6428b825e801b 0x29442dc800d062a 0x18c62e86670ffa) (w 0x20ec2d880eb0b26 0x360f381e1021a 0x1e441ed896310b9 0x88452b8525001a))) (q (q (w 0x18c3e481590baa 0x7440ed810118ba 0x3ac350868b0296 0xb1c547844f0b62) (w 0x22342c986670066 0x9ec0bf400d9076 0x3ac35086f1001a 0x3641d80330b62)) (q (w 0x291452486990169 0x18e26a872d1146 0x278200ec1fd0039 0xf8c52240eb837e) (w 0x52e087830e8203 0x222c1f184650781 0x265c2ac8a5a82cf 0x78e125895482d3)))) (q (q (q (w 0x12e1ea804b13b5 0x2dc454782451491 0x15646e7421798ba 0x7346d383d284bf) (w 0x69c2e389ca852b 0x2afc54c8ae90b1e 0xa5614a85d0834f 0xa42ac83c90a71)) (q (w 0x2a941fc8c688537 0xa46fc8a5a853b 0x241415142d58ab2 0xc3e6c084750c8e) (w 0x1fa2172ce1905c9 0x70c3e443158186 0x1f842fe87a286bf 0xe0449a87d91266))) (q (q (w 0x2942488aa508f2 0x4ac00443618fa2 0x6bc32080530f92 0xd2c08389af041e) (w 0x4340fa86e30f52 0x91430381430316 0xc1c3c885bd0afa 0x11e42a285930f46)) (q (w 0x1d3c3438763072a 0x1f6c330865f14a2 0xdac24887e1014a 0x62e55287d10706) (w 0xea40c58aa10fb9 0x2524552848f0922 0x62e3ec848b0fa2 0x20c3e7869d0f91)))))) (q (q (q (q (q (w 0x19043e680ff080e 0x1f444a483d100be 0x198435086c30916 0x62c05284910fc2) (w 0x1d3c37f8b3c8317 0x252405286690cbe 0x12443f0848b0fa2 0x9040c688fa83eb)) (q (w 0x294431286530af6 0x197c223877d0f1e 0x1b843cf87a10d0e 0x2a842c885fd0cc2) (w 0x1f6428b87e1072a 0x7440d78a14860f 0x63c08b834b0c5e 0x14b459e857902b2))) (q (q (w 0x1d3c528888f06d2 0x18042ff836b0ec6 0x1e8c0fa86870cbe 0xc1c3ee86690a8a) (w 0x1f640c587df0a2e 0x1f84247847908c6 0x29455283950922 0x1f6c24587d11292)) (q (w 0x237c0fb87ce8317 0x70c0e880390f92 0x3a646828e97191a 0x29424885d50a4a) (w 0x24d41bf8eb100be 0x1f4424589490316 0x24043e741f5954a 0x19043e681870f16)))) (q (q (q (w 0x17c74b81d10fb6 0x1b0c0fa87df1d62 0x62c49a837f0d42 0x2a943e8848b1292) (w 0x145458041f5814a 0x29440fa87dd1916 0x1f6c05284910cbe 0x62c49a836b0676)) (q (w 0x179c3e8848b1292 0xe6c280418b8922 0x7d41b087dc83eb 0x25240c58381126a) (w 0x122c55284910fa2 0x1e8c0008ec08317 0x18f43f087df0bfa 0x624887d908f2))) (q (q (w 0x2b341cd85a10d79 0x2a9424880010fba 0xec43e640018916 0x1984312877d0c8a) (w 0x11e431e87df0bfa 0xfac2a184910fc2 0x1a945fb41f5954a 0x65c2a8867b084a)) (q (w 0x4143e741f78bfa 0x1f1c37e8b71020b 0x7dc3cf84cf0996 0x19a432c87750482) (w 0x8aa0fbc54f028e 0x132c2ce85510dc6 0x17f40fb86550ca6 0x19643ba86870f1e))))) (q (q (q (q (w 0x3b042a781470cd2 0x1b84343877d0c4a 0xe5423c87df0bfa 0x42938571154a) (w 0x1f7424887e10cd2 0x1f32000c63d03ea 0x1c0400041f58c8a 0x7de00887d48003)) (q (w 0x8ae01987cd0c8e 0x194183c0fd0f51 0xd8e07f820e86c3 0x32241b087c911b2) (w 0x18942a185390642 0x19841b886870efa 0x14943ea85fd0dc2 0x11e432086470fbe))) (q (q (w 0x43ed84910fc2 0x28b21b0c22b0316 0x194c2a187dd0b22 0x11e42578625151e) (w 0x1df424887e10916 0x1f6c11586870f1e 0x4143e343698002 0xda416682c7020b)) (q (w 0x1f8433083610f9a 0x1c4445943698922 0xf9c46b865f0642 0x1ea21bcc5b10cd2) (w 0xc2c71687c70206 0x43ed818b02c6 0xb1c24887e10cc2 0x173c3788dde86ff)))) (q (q (q (w 0x30c25585910e62 0xe0e16384cf0ede 0xe0c1c3c0f90f8d 0xd843e680ff0f9e) (w 0x62c1b487d506e2 0x1f8433080010fb6 0xe6e2458acd0922 0x14da1cec2cd0f59)) (q (w 0x198432f837914a2 0x1dbc3e381030f52 0x19841cd87dd0b26 0x1f341b487d506e2) (w 0x12443f0848f06c2 0x8ac0c580010fb6 0xda651187c886c3 0x1f3a1bcc5fd151d))) (q (q (w 0x1bf44c28c5d020e 0x1d8c12286070f52 0x23243d183e707be 0x11e42c987910d0e) (w 0x62c3ed8aa5072a 0x1f842a286690002 0x1f741b087d90922 0x9161778a76820f)) (q (w 0x1952083c22b020d 0xa1447d82c7088e 0x5042ef8221043a 0x1e0c3ba86250596) (w 0x19643d0877d0f1e 0x198437085fd0d0e 0x1f641ca87df0a2e 0x17420a0c0330fc2)))))))) (q (q (q (q (q (q (q (w 0x1f2448889e50296 0x1f3c60c837f03a2 0x1bc431f87d501fe 0xcc3f086610d42) (w 0x122c56687cd0282 0x43ed8361020e 0x50623c8491154a 0x164428b83711335)) (q (w 0x2a843ef87d50cbe 0x1f6432086470456 0x123c3f086610fb6 0x41c56683610316) (w 0x124400081410916 0x393c6d289e08003 0x11d2083c03903fa 0xb4c3e384e5179a))) (q (q (w 0x130432886550b22 0xc3a0a0c6610002 0x2bf413c820f0c82 0x50453780f90f8e) (w 0x1a8434386f10f1e 0x24ac07f87cf0002 0x50611587e10cc2 0x3fc3e7820f02fd)) (q (w 0x1f8433086a10de2 0x62e0a087cd0066 0x22142c2051acd 0x2022177cc9d1012) (w 0x814277430f8636 0x2a842728ab31676 0x1b146318009061e 0x1f7a102c4050002)))) (q (q (q (w 0xcc3f082050f5a 0x62c01c87cf058e 0x81626081410f9a 0x1340e88ccd0ba5) (w 0x1eb42c887df0f36 0x814304840f0cce 0x1f8433080010982 0xe43e782c70066)) (q (w 0x8160a087cd0316 0xa0428b859f0ca5 0x7943d084cd0f1e 0x1eb43cd8a4903be) (w 0x107c3ea85fd0d0e 0x11cc21787df0f52 0x144c6b382850826 0xe43e782c7040a))) (q (q (w 0x5043e680330316 0x16c400087e10cc2 0x133c1c341418fb2 0x5fc2ed81048317) (w 0x2bd43ed86450f9a 0x1a2c3c787290316 0x1a8434387250de2 0x25ac3ea82790022)) (q (w 0x24b421787df083e 0x359c142840b08e6 0x1f440a08001166e 0x1bc457e8a76820b) (w 0x304431f804c8317 0x50400081050c12 0xc6c1778c10809b 0x1e46318008820b))))) (q (q (q (q (w 0x41418f8c2b07a2 0x13420280010d8a 0x114c57c41e58282 0x13453781e5040b) (w 0x29ba0f2c1410002 0x1f2a102c001040a 0x2a643e48885119a 0x30ac0e883d100be)) (q (w 0x794102831f129e 0x24b408285bb09ca 0x13453784050d8a 0x13600087d90282) (w 0x29da082c5910f3d 0x50600881d11252 0x1f840a081050b9d 0xbf400887df181e))) (q (q (w 0x139455987c70faa 0x144c2608475066e 0x1f6a082c001009a 0xb4c53b41418c8a) (w 0x1f8400884cf0f5a 0x22ca0f2c3870fbe 0xb340fa4205957a 0x44267818b1ca6)) (q (w 0x8143ed418b870e 0x11c449683210316 0x2d3412a82790bf6 0x1f4400881e51c7e) (w 0xf5c000804d190e 0x22ec3ea418b820a 0x40828acd0316 0x18fc10287d48317)))) (q (q (q (w 0x18f433087d10fb6 0x1f8423883210456 0x2b340c58b790862 0x134643810507ae) (w 0xe435c404d8002 0xcc12287cd0f96 0x9e446f8a2f020b 0x3f43d481eb1a3a)) (q (w 0x25c43e7804d0fba 0x69428c418b8f96 0x16f41eb85430a26 0xc1a0f2c5931006) (w 0x1bc43b181e503d6 0x19043ed86a10d0e 0x1343ee80010c8a 0x9743e788df020a))) (q (q (w 0xb4c3cd40018316 0x76c08287cf11be 0x1f1c02687dd0f9e 0x600087c901f2) (w 0x1f1a082c8130fb9 0x3f407c87a904de 0x1f3c026818b8fba 0x5fa000c0010f9a)) (q (w 0x1102026c2c70716 0x3fc00041e58a2e 0x130c262896483eb 0x2eec0d782a6848b) (w 0x19bc344426f8442 0x1412142ce7b0fba 0x3ca01ec4ed007a 0x24b457542ef94fe)))))) (q (q (q (q (q (w 0xc3e20283d085fb 0x1e8219bc4750fa5 0x29442bc8af50c96 0xbf41b880110cbe) (w 0xdfe4d087de86c3 0xe1e42383791091 0x20a21c5c28d0f91 0xbf4396405980b2)) (q (w 0xe7e17e8ad08737 0x5aa1ddc4f70fa1 0x5ae0a1822104f6 0x1f42074c1f301d1) (w 0x19426f43d59cda 0x1f0442c43db8be2 0xf5607d83d487bf 0x1f7a11cc5d50471))) (q (q (w 0x18443ef422d845a 0xfb62ea861487d7 0x1f7a1fbc5d50a49 0xbf418443f98bca) (w 0xc0e17e83028613 0x1412203c2fd0a11 0xbf4314440b85fa 0x104e17e862a881f)) (q (w 0x189a216c2fd0c49 0x10c43ef444185fa 0x10de21b87de8863 0x16fa21fc5d5087d) (w 0xbf4328444d85fa 0x119617e865688c7 0x194a233c2fd0b79 0xbf4283446b85fa)))) (q (q (q (w 0x11c617e865488df 0x1f7a245c5d50c91 0x8d43ef448f8c1e 0x129617e85c0846b) (w 0x2ac2255c2fd123d 0x2b3c3ef44af8baa 0x13165bc87de8987 0x1a82265c2fd0d0d)) (q (w 0xbf432c44cd85fa 0x137e17e872489b7 0x2bd2272c2fd0cbd 0x2e2c3ef44ef85fa) (w 0x140617e85da89fb 0x303a282c2fd0edd 0x17545ff45078baa 0x14462ea8c1a8a13))) (q (q (w 0x26a28fc2fd0f49 0xbf41d8409b85fa 0x149663887de8763 0x284a296c2fd0e05) (w 0x17545fe453585fa 0x153e17e87888a6f 0x308a1d9c5d50765 0x175469645518baa)) (q (w 0x6962ea81a48acf 0x1e7222ec5d508b9 0x17546ad456985fa 0x15ce17e87a08adb) (w 0x1a22085c2fd0215 0x1754387457785fa 0x15f62ea88fc8af3 0x32222c7c2fd0f85))))) (q (q (q (q (w 0xbf42ba459d85fa 0x168e17e87fe8aeb 0x219a2d3c2fd0f35 0xbf444245a985fa) (w 0x16f617e88928b6f 0x2fe22dfc2fd14b1 0xbf444a45c185fa 0x135e17e84d68b87)) (q (w 0x47a2e3c2fd115d 0x1754471411f85fa 0x175e2ea88be8b9b 0x27c22ecc2fd118d) (w 0xbf41d045db8baa 0x13ce17e84f28743 0x5d20c8c2fd0321 0x1754273417585fa))) (q (q (w 0x17962ea880489cf 0xa8a2f3c80d0fbd 0xbf402842a38baa 0xe1617e838480a3) (w 0x1a3228cc2fd0a31 0x175435845e985fa 0x9562ea82548bd7 0x27da06ac5d501a9)) (q (w 0xbf451745ed85fa 0xbc617e82f08bdf 0x27ca2f9c5d51451 0x175453145f78baa) (w 0x18062ea89888bff 0x1bd22afc2fd0abd 0xbf445b460385fa 0xc1617e83048c0f)))) (q (q (q (w 0x1f7a304c2fd11d9 0xbf453e460d950e 0x184617e87328c1f 0x802119c2fd0465) (w 0x10443ef420185fa 0x7ee2ea81fa8823 0x115230ac5d51909 0x175442d44558baa)) (q (w 0x189657787de8c43 0x53a313c5d51905 0x28c20a7c2fd0baa 0xbf44a8462985fa) (w 0x18be17e88c48c57 0xb2a221c5d50885 0x2bcc3ef42cb85fa 0x64e2ea81928c7b))) (q (q (w 0x26721ccc2fd0731 0xbf42f0463f85fa 0x190617e8a488bc3 0x255a324c2fd139d) (w 0x14c3ef464b85fa 0x193617e86ba80a7 0x17e21abc2fd06ad 0xbf403345f985fa)) (q (w 0x8962ea822480cf 0x82180c2fd0601 0xbf453a402185fa 0xcd617e83348ca3) (w 0x5e209ac2fd0269 0xbf40a9417985fa 0x175404041538baa 0xd662ea83588103))))))) (q (q (q (q (w 0x18a17dc2fb0fbd 0x1c343ef406385fa 0x195617e88728ca7 0x69a10bc2fd042d) (w 0xbf44dc41a78baa 0xe0e17e83828bab 0x132102c2fd0409 0xbf401e404d85fa)) (q (w 0xbf644b880a807b 0x21c443781630369 0xf8443c4657905e 0x1d3c43d85690a5e) (w 0x1f4c272862b064a 0x70c2c488b90066 0x16cc43b8831022e 0x360427e82751b0a))) (q (q (w 0x20c02f87bb19ea 0x1dc00481ad128e 0x2dd441843e180fa 0x210a32cc0050066) (w 0x9e432c80390bde 0x1fc232dc0f317ce 0x3240ac82790a7e 0x30406c8be71a86)) (q (w 0x196c0e880f30396 0x196401c8843000a 0x5bc06884f08a7f 0x1401c88311a86) (w 0x210c163864081a3 0x454068803304f2 0x1c41f082910516 0x1caa019c0390a7e)))) (q (q (q (w 0x13944188a5114ce 0x27d4282866309de 0x21ec4298879083a 0x1232068c86b0022) (w 0xf8600289e90046 0x21aa282c01113f1 0xa141c6453f8022 0x1f41f04285938e)) (q (w 0xf862d28cb8871b 0x1f5229fc53f0bad 0x191407f8647003a 0x175e008881a803b) (w 0x1fc232cc9f502a9 0x7dc4e3857701a2 0xc9c07b86470c8a 0x7600e80ff01f6))) (q (w 0x72068c4cb0f1d 0xe345b9401d92f2 0x7600e81f781b2 0x110232dc38d0011) (w 0xefc438465f8bfa 0x7d4193879110b2 0x1c4c32380f300be 0x330c65d0736)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15101255872),(6,74962034730069013874352183),(7,50180425800181940729301195231133532202),(8,745535),(12,9187564045425673248975),(13,13423141001),(14,118210453528751),(16,579423645831947342402778808346),(18,963884132261617799),(19,12766119794730196492314),(20,1121528813870252208),(25,9187487455640946892896),(28,1581239),(29,136903090692231),(30,106393515609144219029741656),(31,66497856824778177679360139),(32,1035928528602734689),(34,79169199677487),(37,8634058125027579355278),(38,114859759901112006355722299),(39,131945757810735),(40,1117019163707097185),(41,8634044614227690414194),(42,66497856833785376934101131),(43,101716906614955),(44,594281949061138250984502558784),(48,53332421509182),(49,29318849481640505262710810),(51,3800385095994014294027),(53,109412029908202684592807978),(55,28992725175),(61,8486434621845811880075),(64,837770147750010995),(71,6752305564330484711562),(75,62871780364736984255660168),(77,106691098191777085946028061),(79,6368958884011645846577117779017768),(81,1040432130646196270),(82,639039),(87,118761685672083),(90,5760432135305891039584357900853274),(92,1035945575932190859),(98,8634004053787322966044),(104,3121214),(105,707150362641645626),(106,9187564043223495450739),(107,932341340536184971),(113,127005875298350),(114,8264789916149141086255),(116,1085496714558021798),(117,72846414752939236207714471),(118,4665511347751915930953296146292870),(128,508960089508921373),(130,131945757892655),(131,9150670556728565178543),(133,18943669410322057190275958781503733807),(134,222104838832168),(140,31131758528153741401669642),(141,13208413748962376736809),(143,517289347619380263718387602280466688049181),(145,10847144907794660253719),(146,74962256293718159898493070),(147,100616656707630),(149,8634008573885799587975),(154,4169401060404111065147),(158,132503030833198),(160,1532010),(165,8634125667475641458857),(166,14430101639),(167,579425459884845125990410076198),(168,70729023460508926341406892),(169,579425459663488706752232800306),(170,896341132625904374340834295882),(171,1080969475833340048),(173,7870322661647908724924154431004710),(179,826978101976098343808904912910),(180,75264524642109967228846253),(181,52174531574125303540517569615538561070),(186,15791237121565339901978),(187,7600842269375557877894),(188,4464621025927287545903),(190,129204093018158),(191,175926223003704),(195,4362559536),(196,14430126169),(197,131956495360059),(200,9150666050926625734753),(201,4746623651378383082843009983168538),(204,777492238729148972721857060906),(205,1053939631262097546),(206,916150590515426508145647042576),(207,14462490573459618586630),(210,1121523865396904051),(211,581894387828575625393760166003),(212,1499200),(213,72845344643625127272333452),(216,3288653839),(217,8486466157489234174016),(218,11142342363015744405542),(219,6774919088359350094986369808326673),(224,97318255845422),(228,1441187619047702576),(238,6752319075129433923726),(241,1040433231030558895),(242,109412029935226482185691215),(244,9150593984536695742522),(246,33851841631294956146851856),(248,57493532769263259651661413151381258266),(250,1843415),(251,118210050777243),(253,7505070978810781986962331767668786),(256,193528677015632),(257,67707557569739948162506799),(258,3948013103325702045758),(259,1121528812259319953),(260,842268247806033966),(262,1080963428250927248),(263,136352328237113),(264,114363102445614),(267,123616834501677389890068520),(268,1666395090622799925),(271,93694961032858202682998803),(274,9187564043225978699891),(275,13355929156955920621615),(277,63),(278,100617462112370),(281,1585333595798208599),(282,100617327632498),(283,56826413423925238221193362),(284,837768498751094899),(285,130872714015405558066536474),(286,127008023109777),(287,584378731421040985658298343599),(289,3579078221850571399216),(290,1747449987975569480),(291,136354475982937),(292,126034796609696959604080660),(298,9187564043225643245683),(303,9187564044875917033643),(311,6369444173129812637842476311650351),(313,8633940996796946661425),(322,594281949282553230759112982570),(324,4868332967908058844459546173636624),(326,1121528812326477993),(327,1121496924610199687),(329,1121502422705283248),(330,72845455409661261185933454),(332,136352328261814),(333,75264524642109966758838415),(334,8670983143871089336518),(337,69521278376644494291419251),(338,7505387856700126030729720984199195),(339,1414163272303001642),(340,1414163272303001626),(341,1414163272302936090),(342,9150512881256066572303),(343,1523775),(357,1711431637256331309),(362,75264524642109967967109296),(363,616564870211051010642616639692),(366,1085494518890602715),(369,15975362285431414972430),(370,75264524642091273853288628),(371,105565801365660),(372,72544183090809514660061227),(373,132505044328583),(374,1099002567986659442),(375,1035946125889749146),(376,15975704562301630013454),(377,777497074875149279111913291823),(378,828762948495360138),(380,1035930730914758803),(381,9187564043225575850098),(382,747773818587826706363290271758),(384,481918149437284378),(385,11806208975238779568176),(386,117277610963797497260507153),(387,1843216),(388,1441187619047669808),(389,3948013102774603825181),(390,1441187619047702584),(391,1085491219147604110),(392,616566985868164852638690050230),(394,7084252335878412132379),(395,216059672625224),(401,1121528812863619241),(403,1080987069696835665),(404,12322888955985366491143),(406,25995004526041467670028294),(407,846849518089030855946956030024),(409,1053928081825964123),(410,8855220860884947025976),(411,14497136726),(412,13892796551),(414,79172421034033),(415,12886392895),(427,34155438284886500071055374),(428,69823804974949733793914995),(429,579423646275164647812227661871),(430,1049465170840576134),(431,97317987409966),(432,4243233075995502854223),(433,136354542829625),(434,75264635363109005356892328),(435,1085468127255666827),(436,8633913987295756763182),(438,27506161805062804009533446),(441,127007620407462),(444,4464630041924447223868),(445,32039633637626512138633226),(446,55497418989722276008234279252146061382),(447,1035946125620830322),(449,72845454887184323333021725),(450,463901001343385614),(451,594281948101524710843893661756),(453,1121528812326428718),(454,118210050777223),(455,9150666030035837517881),(459,1630361895557537869),(460,8855220860884947025980),(461,3506238),(462,4464630030376555208733),(463,508963937866727472),(464,1711427238203187229),(465,33853944816850376856010792),(466,74962256262181963698995262),(467,1085473625686343726),(470,1121528812863414441),(472,3383355),(473,75264487744112722489966707),(475,74962293209700666021634190),(477,827014676889565655726065057806),(478,100617260425262),(479,12322906976431257542670),(480,1504246261309030414),(481,1504245711217672206),(483,911194596387658596399815712833),(485,13355925639),(490,113262650056719),(493,69520835506133846053937167),(495,8855364976076176875535),(496,57493532858407334707833202927762669594),(500,1855545175393804336),(501,136905640812658),(502,136355885252723),(506,114363102224523),(507,15705333875),(508,16443531378),(510,14020034461607198728221),(511,1035948325248549011),(512,1121528814205788361),(513,116562259992721),(515,193520556769360),(517,193520556802136),(518,1121528813869965393),(519,1693419988130136120),(520,5050916749138885196864423306862706),(521,1693419987324829752),(523,1080981022584717456),(524,136904768413877),(525,1008923428546789520),(526,1080992568462647392),(528,1441214007528095791),(531,12765561280206010277917),(533,8855495627750747005067),(534,1693419988130267224),(536,118211795902578),(539,117112149532786),(540,8855419053355559501905),(542,70730646931628243549544618),(543,981902380739747955),(544,1693419988130267192),(545,1103501769634365555),(550,1657386792527724592),(554,9187460449436949430387),(556,111225640025575109828288529),(558,134705007009907),(560,132502896615563),(561,208914994790492),(562,208914457788476),(563,1657386792527921200),(564,12618090910408166268950),(565,208914994790460),(566,103367400792108542871592982),(567,193520556802128),(568,208914994659388),(580,4427619445341766123592),(581,128657491705971),(582,118210789073042),(583,136905641074802),(587,74960522106096258303525032),(588,127005942538286),(589,102816082444422),(590,75264524642109967430238414),(591,856720401243413320762238025787),(592,614091105900292572028834799814),(594,1657386792259289136),(595,1558296054712647754),(596,8486322025807008301102),(597,1441187618913476656),(598,1558295504352788506),(599,1121523865061326963),(601,11142297321521979711530),(602,96768768655499),(604,8486511180284925698087),(609,102816619479154),(610,9187564043225643262066),(613,3383358),(614,3539006),(616,224306882388040),(619,1585399024054968412),(621,3440702),(622,1612416773058781282),(623,3407934),(624,129206576603275),(625,75264524642039040540418107),(626,3473470),(627,950361788238839923),(629,1085463728604979342),(630,1585329197751664657),(631,3948017612972844769342),(632,1008911881392586906),(633,35737886384145),(634,1585333595798102089),(635,827014676889565655717609332750),(636,8670983143871089336523),(637,1121528813870080169),(638,101167351881842),(639,10335953035),(640,114860719424482289627127837),(641,75264524642109965081100456),(642,119859653820479),(643,9187564043225978830963),(644,1040433780785995891),(645,1085496166949920910),(646,75264118786712700137881800),(647,1585329197751697425),(648,136903225057395),(652,11807033199941621628976),(654,75264524655623515695136942),(655,34760417753075723381891134),(657,1441218405574598711),(658,132505044328562),(662,2332739578539458082276755523690574),(666,2398346971951317467150),(667,837770147146121331),(670,1080969473349263407),(671,74961665939322519102947388),(678,69520097640890996618215539),(679,53332220182590),(680,134704403030131),(681,33853797224871843798065196),(682,109411734719758510718410799),(685,911196413097301898448935321647),(687,517946396431958042),(691,69520097640890996618289267),(692,4243233078742872473638),(694,75264487744095128156168307),(695,9150666051479267508390),(697,522480785270915134),(698,940939005888303287318314573850),(699,53332488618046),(700,9039742366815723044979),(702,1121523313761656947),(708,828762948294213779),(709,1085468127255675049),(711,32989308665882),(715,193520556793944),(718,3357663246472329019406),(719,33853944816841031007174696),(721,481918149437308975),(722,8043645193034236928064),(723,35738289143856),(724,279249568330498086),(727,1585329197751664719),(729,116010826260627),(731,463901001410535438),(733,616566985831266862540575596744),(734,32989308600346),(735,1441187618577784849),(736,34760565381070958293868591),(737,1585380328196546652),(739,517946946456313882),(742,569508639911113083534869594227),(746,544988887064903742),(747,119858981756982),(748,1585386929427447905),(749,916150591327488634579128811570),(752,508942496182009873),(754,981902930159394931),(755,1013428127685795954),(756,414381199000584218),(757,1117005965138223182),(758,4243165518152533000218),(759,35738289111088),(760,8486322008206566809616),(761,569518312498392242719450267763),(762,1085496168560328873),(763,4422095196012588364346545218412659),(764,792356587177400500631468752944),(767,1103481976277581939),(768,134704335847539),(769,1441187618846343197),(771,96723215973965195295293487),(772,3800425643785434152982),(774,1121523863517569138),(775,3984978655114472964138),(776,32342566113845914806902846),(777,8855473083357954695207),(778,1121523862913581171),(779,13892796555),(780,1085497259615461425),(781,136355885252793),(784,7505070978810781986970028349177906),(786,9187564043226246914162),(787,981904029939548275),(788,522480784197009458),(789,34155954825249060804501518),(790,981897974974750798),(791,11806997156850951454767),(796,1121523865061097589),(798,136901480063090),(799,409863304178384925),(800,35738289143864),(804,481917599077490714),(805,1837662168523931727),(806,911196413097220790224933363760),(808,508942496181977135),(809,100616455217266),(810,436899197003218973),(811,6125881982251865516154978629443622),(812,60152435166997779535108069646391926880),(813,968376735967101066),(814,12885418039),(815,1693419988063158328),(816,39881201101701592820949453008267968567),(819,59379802447931),(822,11806461178467313852433),(824,96722588789153246367694908),(826,213856219643910),(827,4464630029828141572125),(828,216055242899462),(829,213308745809960),(830,3099395317540793450536),(832,224851335921670),(833,224853617901608),(834,3449143),(837,3547451),(839,3514641),(841,3186971),(842,96217603391622),(843,3318043),(844,3514653),(845,9187564045424129581225),(846,91282533105685083189534734),(847,216057524879400),(849,132505110650929),(851,118211392684167),(852,3186983),(855,32038674276311596202786826),(857,8892384607350803529900),(858,3350827),(859,3187015),(863,1020099166546597742856454520880),(864,1121528813870399654),(865,3547439),(866,118761685901447),(867,9262120979),(868,1121523315976298665),(869,35738289045533),(870,6125881982250684735367682497757198),(872,134702590951592),(873,3547447),(874,9187491979034602627275),(875,3350841),(876,29319845722916825541869616),(878,8634112159971199967296),(879,127008761110697),(880,544998782736515128),(881,222656742391880),(882,1441187618846343216),(885,8486466158589753491595),(888,3547457),(892,53332421574718),(893,1824024375511933004),(894,224306009833544),(898,9187564044322335940742),(899,12482781245),(901,8634112154473641828406),(904,3481935),(905,3514703),(906,32039633637626512138633243),(907,36574286196933771651457086),(909,864776896872423488),(910,1008911880050311307),(911,3449175),(912,118209782366271),(913,3514711),(915,3383643),(916,3416411),(917,1532018),(919,3514715),(924,74962293200719306162569384),(929,74962293200719307437859016),(932,100617260753031),(933,8744810635517526139046),(934,8523413693231168536710),(935,3481959),(936,85766269542459),(937,1414180314733232157),(938,9187564045424532250829),(939,544988887400448062),(940,198465338834984),(941,12987489725866499047441),(942,3416427),(943,8855446057364291846193),(947,8671005660219421343883),(948,436884901942657053),(949,1040432681274458250),(950,13577312604388663763017),(952,1504253408134668358),(954,3449203),(957,12323397936965327913039),(959,981884786002575423),(961,3449191),(963,932346290217803914),(965,11142315338119512449038),(966,35738087735338),(968,508965588744929342),(969,74961887183172657987985472),(971,986406527102468231),(975,544998784078938174),(979,6789226075725338370219),(982,544998783004950588),(987,12322888959833724805134),(1009,66524816007216),(1024,4746653365566915461945481910894726),(1027,14698537099),(1031,127007553347719),(1033,62126769528879),(1042,53332488683582),(1046,614091105900292554434501009580),(1061,35738087718941),(1093,508960090113040446),(1100,100949475365906288218857546),(1101,8855365002463449587776),(1103,911196411547415061556288290863),(1104,579425459663930110099156189318),(1105,53332220035101),(1106,9150621011627119288416),(1107,544997681681326127),(1108,62126769537071),(1109,3449209),(1110,3088705),(1112,4169401058206027399182),(1120,13577312602188029632529),(1121,96768432914478),(1125,1121523865665241272),(1127,127008023109771),(1128,8855274878243026100282),(1129,113810862383150),(1130,12282380345),(1133,4888640139939974774716667598012592),(1134,277330306866150151540777033775),(1136,1085494517078237230),(1138,8634112156672665083962),(1139,1058448728514674830),(1141,1121515068766822581),(1144,126449676312647),(1145,114363101986887),(1146,91277847448039477437923375),(1148,75264524637605818181296335),(1149,36573880323514957748928556),(1151,123707943551004),(1152,132504104607790),(1156,136355079839911),(1157,8486470661088258408595),(1158,132506722082992),(1159,14430118089),(1161,777497073916053748044731400239),(1162,8892366588004559020166),(1163,2629947),(1164,842269349062525062),(1168,3514721),(1169,1035930179346415677),(1170,103916399558813),(1171,8486484121854260568154),(1172,36574249204342790111494173),(1175,3416379),(1176,10537361542),(1177,1925234),(1178,1040449725382910154),(1179,1085462629361762350),(1180,8486322025807343861928),(1181,981863339888590894),(1182,12618554794363857715222),(1183,3481903),(1184,8597218666330316988586),(1185,85768417181758),(1186,113809252540550),(1187,1008884938055467054),(1189,9187564043223428407462),(1190,14698111110),(1193,127005874397230),(1194,127005875388591),(1197,9150593972441799458873),(1198,4427475312559356477480),(1199,886401642377635721902182555727),(1200,9187446934790850674869),(1204,120411020517523),(1206,12550627462),(1207,11745312907),(1208,12550791307),(1209,864771402401169472),(1212,13892968602),(1214,1085473625686343855),(1215,1794162),(1217,1080992019110355112),(1218,13577348635934797389872),(1219,9187564043773251289260),(1221,842273747645841542),(1222,7600923335263932358715),(1223,9150283194377475915866),(1224,1121528814071316649),(1226,8634004010904221769771),(1227,1121528813870252205),(1233,8486340029205837258813),(1234,7018293144695921571928420030791706),(1235,1121528812863561843),(1236,1053928081825734717),(1237,1121528813870227632),(1239,13208413754460270542886),(1240,8634112177563386011744),(1242,842269348727054478),(1243,118761685950611),(1245,13960339595),(1247,132505715417264),(1249,3481969),(1250,846779546229489707),(1251,123159933321309),(1252,1585329197751689233),(1258,105559358136384),(1259,136901480038569),(1260,8634058125027579388042),(1261,8634058125027579117706),(1262,132502963200105),(1264,1085496168627437740),(1266,74962293200719305290121384),(1267,7084382987553988771984),(1268,102816082608270),(1269,8486484158686758821927),(1271,9187564043226247192749),(1274,8265123242997524987979),(1277,98967926169768),(1278,12765664862997775466522),(1279,932345739991900206),(1280,101716906614956),(1281,3099395317538511470598),(1282,1837521980254511180),(1283,32340684347767820887670790),(1284,8892389088408227872910),(1285,13892706350),(1286,1558330689396105298),(1288,91277847263391892178780174),(1290,96768433111086),(1291,101167352037427),(1292,8855473062466562695215),(1293,1666398390298755122),(1294,8486466158039661658246),(1295,1044962122311065646),(1296,8523413684433464967302),(1298,136343804387383),(1299,132503232192558),(1305,1441187618846269457),(1306,132505379938511),(1308,1711434386572542012),(1310,13208332681418425950255),(1311,12765664863547799822362),(1314,53331683164189),(1315,72844680538322124993282214),(1317,1035925232752582790),(1318,4169446099150103363632),(1319,1711429987989159996),(1320,3481963),(1321,103915594293390),(1325,8560329705974331482318),(1328,12685074613),(1330,9150512907648506642489),(1332,544997681681326097),(1333,8043645160598039691326),(1335,1085491220020134095),(1336,129204361674891),(1337,1058442131310518414),(1344,1035946125889749126),(1348,1013428127551553739),(1349,1657386792460615728),(1350,13577312603837364183087),(1351,522479686363103292),(1353,864776894657568827),(1355,121510464995532),(1361,134704738697416),(1363,1040445325121503367),(1364,136904298930380),(1365,136352328261805),(1366,7084387452663326171179),(1367,13577312603838505033745),(1369,123709890977992),(1370,136903694032953),(1371,9187577558973267247304),(1373,1558298803491651610),(1375,113813011087535),(1378,114363102445713),(1379,1035928531555958918),(1381,62126769528849),(1382,132506252378321),(1388,28724166703),(1389,1008911880117026877),(1395,119857237205085),(1398,101167352160403),(1400,36271648864106050285371436),(1403,436899197137535038),(1404,136904298914002),(1405,968376736504209471),(1406,1441187619047669789),(1407,130307833176236),(1408,1630365194696540234),(1411,1121528813467541680),(1412,127008023134415),(1413,8486515704233438339277),(1418,11806461178466844139537),(1421,1085494518957400233),(1430,114363102478471),(1431,10469744731),(1433,8486466158589753508040),(1438,13208413754460270772294),(1440,1121523315976634537),(1443,1121523315976364201),(1445,1040455772629491847),(1446,1121530463808970968),(1453,9150593985088197378248),(1461,100949475365900790123339790),(1462,8634058125577939419334),(1466,12550520966),(1471,1053937981860438159),(1473,9150512881256066981969),(1474,596758433233301074223645048888),(1475,981886983818403975),(1479,12281389107),(1483,576949579437753854169768378502),(1484,1441218405574623285),(1486,136902151184556),(1492,9799082127),(1493,1666466560019808338),(1497,13577312603838975057999),(1498,75264524642109967228846280),(1499,14497275987),(1501,11437499272096421175334),(1503,8265123232005697019962),(1506,136354476007629),(1514,1117015867320336594),(1516,1630361895557636173),(1518,6899911046515666509959),(1523,101167351947411),(1526,981863890114289680),(1530,1666466566462398514),(1533,8560329705972183711912),(1536,136901546647641),(1537,136905574121529),(1538,9187564032779745624237),(1539,136903762043084),(1540,1121523315976560841),(1541,8560329705974532849870),(1546,8486484144393913065499),(1548,175926223003696),(1550,1914089222441812010),(1552,102816619479187),(1554,7858853456289592868936),(1556,7084346957107501006992),(1563,1040437628540108969),(1566,1085495067303846033),(1567,1085496168560664777),(1573,1044962122311327951),(1577,100949106403997718168084494),(1578,1121523865060548665),(1582,1842034374364004401),(1586,1085496168627699915),(1587,9187564043225576104141),(1588,1058460275534569670),(1589,9187564044874642219212),(1591,79172421296209),(1593,1657386792527921232),(1598,13355924648406880313355),(1603,127008090284239),(1607,1121530463137489065),(1612,12618090910408166268998),(1619,1121528813870399686),(1622,106115557187752),(1623,8671010152272834715817),(1625,14020966698481915248693),(1627,1819489987075645487),(1628,12765628834750780792858),(1632,113811198722191),(1633,9150620988537844391975),(1636,13208337187767973437478),(1639,1049465169229701254),(1641,11585037213481465929757),(1645,15975159617400802197518),(1648,113263389532298),(1651,1117015867454546120),(1652,1040455770549117063),(1653,11585037196439035723823),(1654,130304208887976),(1658,127005942538415),(1660,9150666050929376960608),(1663,67707557569739948162424879),(1664,1630427866859126826),(1668,1040449725651321031),(1669,69823804979453883109982342),(1672,11745247375),(1676,977399330801049742),(1680,1085473625619234989),(1685,1121530462130905270),(1687,14429134919),(1690,1053944579802652841),(1692,6862977020473640075402),(1703,1085495068646342832),(1706,1062978720112394410),(1707,11745312903),(1710,1585329197751697487),(1714,1121528814205984944),(1715,1085491220020134100),(1720,4746653366473757432139193024839814),(1727,132502896590993),(1728,102816686727315),(1730,101167352111273),(1733,114363102257227),(1737,136903627759817),(1741,1261583),(1744,13208386729564038815782),(1747,128106460790951),(1750,297140974715081595626671513649),(1752,11476779147),(1756,36271648864101102483046444),(1757,990912328102002771),(1759,932341891634380939),(1760,8523413693231168536719),(1765,8892389113150192607367),(1766,1121530463808970936),(1774,3579087224650907090984),(1776,1085473625216540847),(1779,1013430876934668495),(1781,162181455118376),(1787,123709823778905),(1788,1085495068646301872),(1789,29319882544347378251866159),(1796,1117012562409168989),(1800,96768164479022),(1803,927827290380312637),(1805,932341341542989959),(1810,136351656190009),(1815,9150404794861318774800),(1817,7600923328665922953231),(1818,1842038772410589241),(1819,8043708243427744768027),(1820,127005942538409),(1821,12282282041),(1823,1121528813870317752),(1825,3579087224651779645480),(1828,13208332681419566997542),(1829,1080992567254687822),(1830,9150512902143969075257),(1832,1053962166686457949),(1837,108203104088588605979025455),(1839,9150639005135377129515),(1844,79171347423311),(1847,10469777501),(1848,1116978477548707933),(1849,927827291655610446),(1861,8486470663288825249975),(1868,9150666051479267893455),(1874,66499000698579723998519450),(1882,1085496168560468137),(1889,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c443589b106c1 0x153c1f28bec8cc7 0x251a331c663104a 0x124433187b50eb6) (w 0xd7420f847508f2 0x1cd4330855905de 0x191c079865d0996 0x11021aec5430e56)) (q (w 0x198641e8e4d0bd6 0x198e265877d0cbd 0x198a332c4cb0ef9 0x150c1ae87e104fe) (w 0x25e432e838d035a 0x1f3c39580f300e2 0x19921aec01d03ee 0x154a332c01d0cba))) (q (q (w 0x77c0f582cf0a2e 0x107c3f186410ae6 0x103c23c835508e6 0x1ed42f586650cc2) (w 0x3cc03889790cba 0x7dc12e87cf0e56 0x21c2167c61d003a 0x16e41e185d106e2)) (q (w 0x11d43bd832107ae 0x103e0e880f300be 0x1c4c20784790dc1 0xb3c331839b0fc6) (w 0x1f3c39586470cba 0xb3e1ae801d03ee 0xc9c1df854f10d5 0x11e42488c07121a)))) (q (q (q (w 0x103e32e839b0e26 0x19862398433095d 0x24343da81eb10b1 0x301c2f781d1081e) (w 0x197416787e10cc2 0x3cc038805f12f2 0x7dc3e7872b0c8e 0x1f5a167c35d003a)) (q (w 0x11e424887d50df2 0xb3c13f87e10cc2 0x191c39587cf06ba 0x196c0a0801d0cba) (w 0xaf415f8640803b 0x8c46108279038a 0x1f2c6c081a915f6 0xe3400e800901e6))) (q (q (w 0xaaa00ec97103ee 0x30c26782cd0aea 0x7de065896e8283 0x102c0e8823b0e81) (w 0x355c34a423b8db2 0xb3e71285ee8557 0x2d3201fc047007d 0x145c60e435d980e)) (q (w 0x215442b838d89ca 0x249c2bd40a5814a 0x103e2728a510c1e 0x1dfa2bac5870915) (w 0x4600e87210022 0x3dc4be82530175 0x9dc00485050162 0x2dfc02181c500fa))))) (q (q (q (q (w 0xc74008843f01e6 0xacc15b85ad0b56 0x164420785750576 0x460d0858702b2) (w 0x7f425a8ccf13c1 0x25ba05dc0030072 0x191c0c28181008e 0x2940d085870022)) (q (w 0x462c881590b0e 0x1f6a023c5f308e5 0x3ba008c5870022 0x161c3ed40a5816e) (w 0x1b040df825e816f 0x3ae075853a837f 0x97e3a585c50a75 0x103e415860f105d))) (q (q (w 0x36c229dc60f1031 0x62420945758086 0x3cc0e287e10e9a 0xa64107825b0152) (w 0xaec1598ce9056e 0x6260e2874c8153 0xfb426d88ab0151 0xadc4aa81bf063a)) (q (w 0x171467480090a86 0x60c075855d19da 0x16b42d5801107ee 0x6842c38575030a) (w 0x96e30788748153 0x136c455865f10ba 0x1644054831304f2 0x6fc32380b702b2)))) (q (q (q (w 0x60c07585c50a86 0xacc2d5801107ee 0x6842c38575030a 0x103c41a40118456) (w 0x20f418587e88153 0x183c3f540b7908e 0xace26783330533 0x11943cc86f10619)) (q (w 0x2a405b87070566 0x94457f8253007e 0x6041578d3519da 0x1cac4bf81a1030a) (w 0x16440ac85870022 0x109c06284a6816f 0xe8414c87f4818b 0x107c06287270f1e))) (q (q (w 0xacc25a853305da 0x2dc05d81fd020e 0x16ac0ac85910152 0xc7430d897f055e) (w 0x94c01f824b0b5a 0x33b4128818515fe 0x161c0d081811a6a 0x25fc3ea80110e56)) (q (w 0x8b43d3403f8022 0xd9c67a8ced13ca 0x16ac3958181030a 0x20b2054c1a10b0e) (w 0x2ec42086e503a2 0x11e419b40b7905e 0x369c3a284130df6 0x3ac12f851b0a86)))))) (q (q (q (q (q (w 0x15ec28a80b70a4e 0x1394373877d14a2 0x5642c8886f0996 0xe542d58181030a) (w 0xabc2c381a10b5a 0xfc054872b12fe 0x14ec410403f8022 0x164430787d0816f)) (q (w 0x4439582af02b2 0xfc075c5870fb6 0x29943078846807f 0x103c3078198820f) (w 0x20d419980c48333 0xb84176841f0332 0x33b42998de104b2 0x12d44f0814b199e))) (q (q (w 0x16ac0c081590b22 0x6842c381850006 0x1cbc266868b057e 0x1cac4bf82af0736) (w 0x41c4be81fd0022 0x5642c880b704fe 0x161c0d085ab0302 0x9e4054872b055e)) (q (w 0x25fc3ea8011007e 0x96c446403f8022 0x5642c8803f10ba 0x1cac4bf82af0b0e) (w 0x300c181403f8022 0x1d2c16381d10b8a 0x6fc05d813b1082 0x1bc4528857b0a2a)))) (q (q (q (w 0x21bc41784cd09ca 0x33b41f5863d01d6 0xebc157803f051a 0x6042d685ab0006) (w 0x44395897f030a 0x6842c381590b22 0xf4404181828023 0x16b41fd83a907ea)) (q (w 0xfe00881a10b0e 0x2a63fa85690fe5 0x2de41a85691065 0x161c0d0803f0b55) (w 0x2ee2a28da0807f 0x4c442086570f91 0x119a062c1170072 0x2052075c44d15e2))) (q (q (w 0x41e41a88331cb6 0x209209dce5b102d 0x211a0a5c831177e 0x192209dc8450276) (w 0x13541ce41818442 0x11a438f84da830b 0x5c60b88dbe8333 0x686087816f1271)) (q (w 0x2102129c1d11ac9 0x30c43a425b862a 0x48c131425f8ff6 0x9e40bf412384ca) (w 0x108c227857284cb 0x1adc214832e8533 0x114421f4245848a 0xace17b85d6855f))))) (q (q (q (q (w 0x17f437082610c51 0x1f543f084290332 0x5ec1fb41998f96 0x9861eb820082f7) (w 0x73a15bc8e707ed 0x212a170c07d0266 0x19417842f783b2 0x38fc3688b4c8607)) (q (w 0x21fa0fcc1f903e6 0x20c3a6430b9c12 0x9fc1864125824a 0x20c06c80f2862b) (w 0x2a9c0bd8b4a865f 0x27a20bdc32f0936 0x2dd2197cb750266 0x62415e43378266))) (q (q (w 0xfdc2fa81151bc2 0x1f40bd80f10c8a 0x32bc75a418983fa 0x4920c4c189195a) (w 0x15f4657812907ee 0xb640c4811500fa 0x19141fb4125865e 0xaf412583128313)) (q (w 0x7140e1811501e2 0x1f40c4874d0252 0x3c60bd832f024a 0x1f40bd81890e99) (w 0xaf41178d10824b 0x70e0e2807d12da 0x18dc15780b10011 0x934323825712da)))) (q (q (q (w 0x1eb2126c25104b2 0x94642087e9099e 0x14143ea8b2f0f59 0x2494323824d0fc2) (w 0x4c408a81c3057e 0x1f403b81250252 0xe1c426412581e2 0x1f3c10786408253)) (q (w 0xdc443a41c3867e 0x17e43f181f11c2e 0x3840668193134a 0x137c39480f30182) (w 0xcfc3e984cd0de2 0xcdc0e681d10c8a 0x3c4092817b0386 0x3cc07082848387))) (q (q (w 0x56410980f501fa 0x5ec0e781cd0d82 0x7c61fb86c9067e 0x84e5da849d134d) (w 0x70c322833703e1 0xd62078c12501e2 0x4940788131056e 0x2a4a078c7c902f6)) (q (w 0x133c51f41258e0e 0x3460688a4e82f7 0x5b20f8c5930719 0xf5c226416d831e) (w 0x20dc3288828831f 0x4943838828849b 0x1eec5f6846e824b 0x271c07a8bec84af))))))) (q (q (q (q (q (q (w 0x1f94264850e84b3 0x207441187af1036 0x24cc29082ec850b 0xade2ec87d6855f) (w 0x16a426683db19b5 0x666159819885db 0x19042d3844f1b59 0x9d2068ca8f01a2)) (q (w 0xace089828b17ba 0xc4e6338c07190d 0x132197c18d0d5d 0x13e449a433788f2) (w 0xa3e159828e867f 0x20fa0c4c1890e55 0x1b407941938326 0x13a42298a9680db))) (q (q (w 0x80463787dc8567 0x1f321c3c4cb0e6a 0x3d40bb43a1830e 0x5de0648007000a) (w 0x152c295834d0859 0xf6e00e87c8875f 0x280a1f6c1f31809 0x129c256802f0ee2)) (q (w 0x120c23e836d0b3a 0x250a017c22b0852 0xe6a1fac22b1cd2 0x8ac266439b8456) (w 0xdb623d836c881f 0x12ac1868143013d 0x104e11586f10d16 0x14a211c1310ca5)))) (q (q (q (w 0x27140de44279266 0x133432086c3057e 0x8ac0dd443f8456 0x6e611581b88377) (w 0xc220dec22b0379 0x8ac0e443098456 0x99e11582668393 0x1afa186c22b0619)) (q (w 0x8ac131444f8456 0x9a6115826884c7 0x2092229c22b0d95 0x8ac36c44658456) (w 0x11a61158af688cf 0x1b8223ec22b15f9 0x8ac37c44838456 0x12b611584ca8937))) (q (q (w 0x24a225ac22b0e2d 0x8ac26d44cb8456 0x133e11584de899b 0x13ba26dc22b09c9) (w 0x8ac5c244df8456 0x13a6115851e89cb 0x2e62277c22b1965 0x8ac2a744f98456)) (q (w 0x145611587908a0b 0x15ca28dc22b0ad1 0x8ac2bb451f8456 0x14ce11587ac8a43) (w 0x1d5a29dc22b0b39 0x8ac2d3454b8456 0x15a611585a88a9f 0x222a2b9c22b1145))))) (q (q (q (q (w 0x8ac53545758456 0x146611585188aef 0x17b22bec22b0bd1 0x8ac00745878456) (w 0x16761158670801f 0x1b322d3c22b0bdd 0x8ac3cf45a98456 0x16b6115866c8b57)) (q (w 0x1822182c22b0609 0x8ac54745d78456 0x17b61158a448bd3 0x250a2f7c22b0c21) (w 0x8ac0a745f58456 0x18261158628829f 0xe92307c22b0c55 0x8ac1cc43a58456))) (q (q (w 0x178611585e08733 0x87a308c22b0c81 0x8ac2fc421f8456 0x56e115815a8bf3) (w 0x1942010c22b0041 0x8ac19a461b8456 0x4d61158134866b 0xe7a0a9c22b02a5)) (q (w 0x8ac031439f8456 0x406115810080c7 0x2932314c22b0ca9 0x8ac10b462b8456) (w 0x8161158204842f 0x59a17ec22b05f9 0x8ac2ea41678456 0xde611583788bab)))) (q (q (q (w 0x2a2128c22b04a1 0x8ac16740a98456 0xbb611582ec859f 0xc520c2c22b0309) (w 0x8ac0f843158456 0xe76115839c83e3 0x1820a5c22b0295 0x8ac1c640618456)) (q (w 0x19061158a10871b 0x8ea05bc22b016d 0x8ac094423b8456 0x48e11581228253) (w 0x93214cc22b0531 0x8ac068424d8456 0x64e115819281a3 0x70a115c22b070d))) (q (q (w 0x9e4184401d803a 0x321c3138b088387 0x19460ec8186870f 0x38ba32ac1d10a9d) (w 0x1bc42a7830d03d6 0x12e40a74657881e 0x17c428d87bc8cb7 0x34bc1e0465d8f7e)) (q (w 0x76403281b88783 0x1986098894a8cbf 0x198e06e80cb0249 0x6ea1bfc42706fd) (w 0x13cc3d4466583a2 0x24cc32280808cd3 0xaa413c8a168cd7 0x280413a466d861a)))))) (q (q (q (q (q (w 0xdd463e466f839a 0x2cc10d824886eb 0x1a7c16082810c16 0x4843558679062e) (w 0xa9c01a82a88167 0x86e5568846806b 0x92603880830f69 0x18e16980630a9d)) (q (w 0x36e218bc5910719 0x16bc120860b86aa 0x1b9c39a81c90612 0x14a629485de8ce3) (w 0x261a1aec9ab06b9 0x33d206ac55901aa 0x65c33841e383c6 0x16aa339c4a5089a))) (q (q (w 0xb8c20745ab898e 0x11da171c8791062 0x73a313c4750c4e 0x171a02bc1cd00ae) (w 0x11e464341cd824a 0x7442e7853c8cf3 0x1a1e6bf87c88cff 0x20a43f4839d1099)) (q (w 0x1a36378840e8d13 0x7440e3c1c70f91 0xabe24782ae8d23 0x210a03ac0750f91) (w 0x17f42d5846b058e 0x7fe0ff87c88b57 0x20f444d83c10ae9 0xf061cd87131086)))) (q (q (q (w 0x1a5623a8d1908ed 0x7f40df829b0395 0x1a8638a84688397 0x1f1a0b7c16f0f91) (w 0x9e430846a580c6 0x1ab627488768d57 0x12aa357c2c3001d 0xb1c2ce46b18586)) (q (w 0x32641a582448d6f 0xe6c23285050e46 0xf5c0e88028848b 0x5ae17f816a8697) (w 0xf8c23d847f06f9 0xdf644c83251aba 0x1ae641781e90935 0x126a356c6ad10d5))) (q (q (w 0x7cc0d046bb8902 0x21542ba88828343 0xd86214836083e7 0x1b9c0c3816b02fd) (w 0x1af6267892f095a 0x7640dd46bf9026 0x1b2e21486768d93 0x342366c05719e9)) (q (w 0x8cc42e40d1858e 0x37ac09146cf9aba 0x104e0e984128247 0xb1c0c38163081e) (w 0x1b6610a82628da3 0x6f60de82e90375 0x1b32174c2c70601 0x1842098c13103c6))))) (q (q (q (q (w 0x33d4366c279024a 0x4fc09146db8352 0x101419f8c86827f 0x19e633c87d2867f) (w 0x1b8641881e90b2d 0xf4c08b805f0c81 0x22b421645418a82 0x172c0e885431832)) (q (w 0x10b22e5c5fd0b9e 0x1bc44558c190d46 0x164423587990f2a 0x172e2fe82c70b96) (w 0x113e0f583f3089d 0x11e42408c870fa5 0x321c19d829c8d47 0xf8c33884a4853b))) (q (q (w 0x1ba616386108ce3 0xf661ec84d308dd 0x48a269c7630ce1 0x48e16182c103ce) (w 0x19c637386b109a5 0x2242358c2790b4d 0x192a367c2330d9e 0x48c18a46ed940a)) (q (w 0x1bf4242864a8247 0x1f22379c3d909ea 0xb1c20943b7876e 0xde441b4413830e) (w 0x321bcc83b106a 0x21aa1c7c38f04fe 0x27d44fe40218042 0x2043e446f590d6)))) (q (q (q (w 0x1be637a88788def 0x9d237dc6a70081 0x2040c846b18d62 0x1f2402581ce8103) (w 0x9fc45381228097 0x220c40f82210fc6 0x133434284ad0dce 0x121c5ec832c8247)) (q (w 0x14142ea854b088a 0x73e1da83d70806 0x15ea196c6bb0fa9 0x15ea201c15f0b32) (w 0x175a0afc15f032a 0x14ac09086230026 0x48628b83250a36 0x1a7c59e8017033d))) (q (q (w 0x145c05d815f03b6 0xa0c3ed87dd0fb2 0x165463941958502 0x37dc2e5419f872e) (w 0x121e13c830c888b 0x1d2413a822d00ad 0x29cc0ee4057825e 0x4ae09587c883bb)) (q (w 0x10142858743061d 0xe860e883a0845b 0xa471f81f913cd 0x156452d8169093a) (w 0x12760f3830882d3 0x20aa285c061105d 0x1a342ce457b91a2 0x127613e849c8b2b)))))))) (q (q (q (q (q (q (q (w 0x4522ccc28b15d9 0x3152146c28d07da 0x14542f4817f0a86 0xfc2e743ed858e) (w 0x301c30084728a2b 0x3521aec9ab06ba 0x30640bf81d104f2 0x269a2cec4ad0dce)) (q (w 0xa446c244938926 0x17a60b1878c8baf 0x12b43b186730a9d 0x2adc20f8baa8c47) (w 0x165c21c467388e6 0x10bc6844407880e 0x3ba2cbc47308ea 0x11e424d40ef8756))) (q (q (w 0x26fc6738b088d1b 0x72c28e469f990e 0x2ada0e5c03907ee 0xc6c47584730c02) (w 0x87416485a28c03 0x20bc236882a8593 0x8043eb46bb9066 0x119411986788dff)) (q (w 0xe1233cc39b1242 0x2260b188f50112 0x142c1eb8d8b1575 0x10a42344701905e) (w 0x17c44e486128e07 0xc8463283cc8c27 0x41c4198a3d0a86 0x1b84417410791ca)))) (q (q (q (w 0x1ec44e48836879b 0xdf43ec46e1905e 0x1c1e123857486fb 0x2f41b647098fa2) (w 0xf7424d8469017e 0x1c8c415850b0d76 0x135a05ec4290736 0x135e49087d5098e)) (q (w 0x1b3c1858481080d 0x18407a83268617 0x1aee0a087f6880f 0x14846ae857b0872) (w 0xe6c490872f15ce 0x12b43c7840f0d16 0xf601e87dc8873 0x1f62367c7530fa9))) (q (q (w 0x17b2386c479190e 0x1c3e3ee87c718de 0xb342b98c0108e1 0xb36256878f09aa) (w 0x1f5c07d80f70e1d 0x1f1c32186ce89ab 0x1b3e207868b0442 0x1f32387ce6f0b85)) (q (w 0x1b3e07b89330d9e 0x1c563e385010fa9 0xa5238bc3f50fa1 0x20e01c81fd0106) (w 0x17b41eb81070f92 0x13343c180390fce 0x20c1eb85f4820f 0x7444ee41fd81ee))))) (q (q (q (q (w 0x58c47a8e5b071a 0x7f43e485a31246 0x13543ed81070442 0x1e0c20786c301ee) (w 0x1ee2083c6cf099a 0x21b214ac7ab0282 0xa5404487f30282 0x2b9c3e485210f9a)) (q (w 0x1e3c083897f03fa 0x12b439786c30d16 0x13543ed839b081e 0x22636780f701f6) (w 0x22407d80f70e2d 0x41e38682468113 0x6042d180e70f8d 0x25fc04182210f92))) (q (q (w 0x119428289c707ae 0x149c3ed81070f9a 0x3dc26a86cf0112 0x45420685208107) (w 0x15644bf860d15ce 0x135475a80830396 0x1c5c07b86cf0112 0x1102041c0f701f6)) (q (w 0x8842fe8bbb0a52 0x20e04187d68113 0x21d2073c3e70bdd 0x4da0a0c83b0a02) (w 0x5cc3e44137835a 0x4be09787c882e7 0x1f22099c1330f91 0x6b4042407d80fa)))) (q (q (q (w 0x6060d68182810b 0x1f220c1c1ad0415 0x1c43e4407780ee 0x7160e287c880e3) (w 0x4e20e5c1ef0f91 0x6b44f34139835a 0x7f655f87c883df 0x1f22105ca530f91)) (q (w 0x6b45fd440d94e2 0x14a60d6854c89ab 0x1f222a6c1ad158d 0x6b451045ed93b2) (w 0x159e0d685668c1b 0x1f22367c1ad1a15 0x34e43e44719936a 0x1c8668887c88e3f))) (q (q (w 0x1f22392ccc10f91 0xbd43e4472992f2 0x1cb63c387c885eb 0x1f22382c1ad0e09) (w 0x22843e44097812e 0x1cce5cb87c88e63 0x1f22281c1ad0a05 0x6b410647379c36)) (q (w 0x17360d685cc841b 0xbe211fc23f0f91 0x162c3e442f9835a 0x10ae21587c88b17) (w 0x1f2239dc96f0f91 0x25c43e4436786ce 0x1cfe0d68a4a8e7b 0x1f2228ec1ad0a39)))))) (q (q (q (q (q (w 0x6b461444f189e2 0x1d1e50487c88e8b 0x3b0a3a4c9410f91 0x6b4485474b835a) (w 0x118623087c88ea7 0x1f220cdc1ad0335 0x36fc3e440d781ae 0x5460a887c88eaf)) (q (w 0xe623b0ca470f91 0x6b419a4399835a 0x10f621e87c8866b 0x1f22047c08f0f91) (w 0x13ac3e4435986b2 0x1ee03d87c889d7 0x1f223b2cd570f91 0x3a43e441a7834e))) (q (q (w 0xbf60d682fc81d3 0x1f223b7c9190f91 0x8ec3e442ab8556 0x7e60fc87c88477) (w 0x1f220d0c1a10f91 0x6fc3e4417182e2 0xb8617087c8837f 0x1f22019c0330f91)) (q (w 0x7dc3e4401d803a 0x5de0d6817683ef 0x1f22211c4230f91 0x6b43af46618cc2) (w 0x19be33787c8835b 0x1f223afcc370f91 0x19ac3e441e383c6 0x92612487c88cd7)))) (q (q (q (w 0x1f22040c0810f91 0x7743e446db8db6 0x175e2eb87c883bb 0x1f22098c1310f91) (w 0xa343e447018e02 0x15e02b87c8851b 0x1f2a3b3c0790ecd 0x20e07f80390106)) (q (w 0x56446947738f9e 0x9fc37487cc8eef 0x1ec23bcc7e10ee6 0x2fd4239477b81ea) (w 0xc4197477f8c6e 0xc641985b70966 0xcbe10f80bf0ce9 0x22a424e827b0061))) (q (q (w 0x20a441b824d03b6 0x1b0c25686e70106 0x12443bf4031881e 0x18242a18638849b) (w 0x11cc190841f0a5e 0x12ce266878308ea 0x1f342b886bd0ee5 0x41608287ce8c73)) (q (w 0x15c4018877f8106 0x30403140318c72 0x226c03088408f03 0xc601889328f0b) (w 0x1c043c3c0c10e51 0x1c061cd872f0c86 0x10cc2978543095d 0x11d423980090642))))) (q (q (q (q (w 0x1b1626687830d8a 0x10a42c3847b0d41 0x11e427086c50fa6 0x131c24d83d706a2) (w 0x190c08e882f0a16 0x15c441888330e02 0x31a270c779076a 0x126a166c86b059a)) (q (w 0x1e3c37384c7066e 0xb343eb8337895a 0x19ec1348693013a 0x9ec2e38035035e) (w 0x1e340e981d704f2 0x190c0c3817f058e 0x1dcc27082210d7a 0x1b4c25686e70ae2))) (q (q (w 0x24cc3bc840f0d16 0xe0411f85ce83af 0x20ba11fc5a107f6 0x1c52270c8310e06) (w 0xe6c3c7868b0e5e 0x3e43e684ad081e 0x75e49981d70c86 0x9a2349c6391265)) (q (w 0x1bb20adc15b065e 0xf6410f80bf0d02 0x11e43218576843f 0x9e410f87d30966) (w 0x47403382691776 0x2114421883d0442 0x12b439a80831052 0x1de40eb840f0da6)))) (q (q (q (w 0x30942f940678d26 0x1f4c23c849308e6 0xf6405e849b07ba 0x1874415882f0a16) (w 0xb3205ec4ad0e6a 0x9a404e8697066e 0x5840d785c7196e 0xb1c0c3827904f6)) (q (w 0x2f4110817f0f1a 0x103c36984ad0dce 0x75c03386430fae 0x24cc34980310ef2) (w 0x1b9c132824c8063 0x19e2668775095a 0x5fc01a81af02b5 0x1f4c16381870f1a))) (q (q (w 0x1f34110877300ce 0x1b9c36186d30d16 0x19e31c84ad081e 0xc649980310ef2) (w 0x210404ec4810489 0x4fa05ec84d1086 0x169c5dd82c30582 0x88420786d30c22)) (q (w 0x10340d38756827f 0x1762024c04902fa 0x9bc372415b9242 0xb1c37886d30d16) (w 0x18e43b98a25081e 0x2d020b0c9330f9a 0x11920d3c5611816 0x76c31141af88f2))))))) (q (q (q (q (q (q (w 0x20a441b882b0af6 0x87e409885883af 0x210a126c0db0e51 0x4143e642658f0a) (w 0x9be31c81058106 0xf5c23c81f90051 0x7e6417850b0936 0x1f5c166c4c709c5)) (q (w 0xb343ea432f8faa 0x1f3419787ce859b 0x9bc32180310106 0xc60b0806702c2) (w 0x24ca033c08303ad 0x1db46ee40318062 0x48e091888682c3 0x20c06080cf0399))) (q (q (w 0xdac2608dba839b 0x2c046ae81d78bc6 0x212441e88470dba 0x1dd425687351086) (w 0x9be267875d099a 0xe3c09180890019 0x1df412e80830bb6 0x1dd420786d3095a)) (q (w 0x361108031099a 0x164c09a860502c1 0x1d8c28b85df0806 0x1dd411084cf0eba) (w 0x12b4373849d099a 0x2ecc0f0860a8113 0x7cc42a867104f6 0x12b43b18089027e)))) (q (q (q (w 0xca2044c61d0d7a 0x7b433a864b06a2 0x1a0c22480a10cfa 0x171c13d827d0cf6) (w 0xf642f185df06ea 0x145c163817f02be 0x224441818710b2 0x12b439a86e7001a)) (q (w 0x133c3ae839b0e26 0x9bc35e84cd0eea 0x20c11081cd0e52 0x199a006c7cd0062) (w 0x10744d8815503ae 0x734394826f001a 0x1d7426687750106 0x1f341108031099e))) (q (q (w 0x5643c3855e801b 0x1f34018825d087a 0x96409a4089801a 0x1af42568763155e) (w 0x20c006808904ca 0x101c21c40a18f9a 0x1af4050885910e2 0x20c006808904ca)) (q (w 0x99435e86590f9a 0x20c3e6800d0112 0x3601884cf0eba 0x61a044cacb0f79) (w 0x3407e87cf067a 0x363ee87cd0106 0x20f442081e5108d 0x89a050c8451092))))) (q (q (q (q (w 0x1b7409d88f50b6a 0x9744228849108e 0x23d417f8bba8247 0x55611085a3023a) (w 0x1b0c04181231051 0x1d742668783081e 0x48e0068031099e 0xf5c02f83cf1055)) (q (w 0x6f4190836b0772 0x47451e8b01151a 0x20cc4728835106e 0x103c36184ad0ec6) (w 0x133c3ae84cd0f06 0x57e091800d0062 0x3401888131111 0x17a20b0c15f0246))) (q (q (w 0x57c0b081bd8442 0x812006c00d0246 0x11e40b584750642 0x1cd41f185af0ce2) (w 0x1eec08080c704fe 0x1a5c03882490132 0x30408688c30556 0x7440f081eb02b2)) (q (w 0x61c3c685c7006a 0x103c34584ad058e 0x4fc13e827b0442 0x1eea01ac5270fba) (w 0x1c4124826902ce 0x2854461811700be 0x1e340e881eb02b2 0x1c4c20786d3030e)))) (q (q (q (w 0x1f4c3ee82210736 0x3404187cf006a 0x62c3b9400d8f9a 0x3aa006c7cd001a) (w 0x146201ac59305a2 0x31e25686e703b6 0x21243d983f3113d 0x12b43b1884301ea)) (q (w 0x884207868b1226 0xc43e68083108e 0x20c48980f9001a 0xc4006840f0d16) (w 0x2222086c7cd0442 0x1f3408681bd0d7e 0x5fa006c00d0062 0x12b437387cf071e))) (q (q (w 0x20c01887cd04ba 0x187406887da821b 0x1f343b9810d0fba 0xb3a006c031001a) (w 0x1d642ab40d183b2 0x14141a585a6821b 0x1b0c0aa87da8247 0x12a209fc40f0da6)) (q (w 0x1e340e881591322 0x1f341108773030e 0x1de4018800d04ba 0x6f409f888082ab) (w 0xc404187cd0f9e 0x4f4602413f82aa 0xe2c28a84a882ab 0x1f5c19b87d482bf)))))) (q (q (q (q (q (w 0x4fc3b9877912fe 0x17bc3e841618f9a 0x1f6c3ea83d7080a 0x25fc0af87d30fb2) (w 0x61c0e887e10002 0x20c0b087730a46 0x1b9c09f800d04ba 0x63e68031095a)) (q (w 0x21ba09fc25b0601 0xc1a0b3c879066e 0x43b981611466 0x625686e70f9a) (w 0x165c25f83c514b5 0x141c06980291356 0x11e409281d104aa 0x20c09186110b4e))) (q (q (w 0xfdc2ac85390ee6 0x1de4000800d0062 0xfbc72140d38946 0x1414232854f0f62) (w 0x35423c81d103fe 0x34c13c827d1c7e 0x4cc3b9883103f2 0x3401883f70d82)) (q (w 0x1dcc2ce80010ef2 0x34e3bc8001001a 0x118c23f85bf1c85 0x17ec3e987b10b22) (w 0x2d3417d84111aca 0x18442d3847903a2 0x3412e80830246 0x1b9c3b987790002)))) (q (q (q (w 0x35601884ad0f1e 0x12b4373817f0ee5 0x289c4d541238f9a 0x30fc24783eb063e) (w 0x48c13c8e3f1b9a 0x400687790062 0xfe46e640d381a6 0xfdc41880d504f2)) (q (w 0x400680d30a3a 0x356018877904ba 0xc7c4d581d1030d 0x38fc6e68c3f091e) (w 0x1dcc06a86e904f2 0x34069851d07ee 0xc43bc825d0002 0x353c248831081a7))) (q (q (w 0xfdc1d0855905aa 0x1dcc3bc825d0106 0x34018800101a6 0x18941d089e081ab) (w 0x1de42ac803101aa 0x34c3b9800d0002 0x28d421a8ea48003 0x206c2638134801b)) (q (w 0x205c40a8823103a 0x19ba018c0010106 0x4bc4ff871f02ae 0x20c07a80c90012) (w 0x14fa069c7291416 0x34c0928b870322 0x190c21580310e52 0x73c10840318106))))) (q (q (q (q (w 0x14ac3d780170642 0x1c2c22780bb0a8a 0x2074413881f1042 0x404188171046) (w 0x1d742668783095a 0x12a00bc031099e 0xc841b481fd0712 0x229405d852b022e)) (q (w 0x21dc43f89b110f2 0x5c095819110f6 0xc426687831416 0x27fc0478736802f) (w 0xc60018005025e 0x24ca025c1f701a5 0x43e54017802e 0x4ac0c887d6811f))) (q (q (w 0x23a00bc017011e 0x5c069ca0b0262 0xa2c0ee8108802f 0x356025842b0e5a) (w 0x5c0418a0b011e 0x1cbc15289fc8247 0x1d7426687750736 0x63a099c429099e)) (q (w 0x1d446183d103a2 0x2abc0ac836b0f62 0x23942c981f11602 0x20a441b88331062) (w 0x12b43b18083106a 0x61a03ac4cf0eba 0x1ddc2de415784e6 0x12c06081250a9e)))) (q (q (q (w 0x282c04180f30ee6 0x201c126800882c3 0x48c0b0807482d7 0x5c40a84075811e) (w 0x282c04180d48247 0x12c06b810881ab 0x20c21380f30012 0x1ca2025c03b1416)) (q (w 0x12c05cc7310172 0x23c01d816b01aa 0x1262025c01700ea 0x28c70889fb0516) (w 0x23c03ac0e30bae 0x5e00b804b1416 0x28741b589fd0fa9 0xe6c39781f50fa6))) (q (q (w 0x1ca4060866b02d6 0x24cc0478a0b002e 0x35621d8af88097 0x232c22f826b0161) (w 0x379c288856b156e 0x12f425b84b10a26 0x35450e8b0b0daa 0x122c40383690012)) (q (w 0x5c2eb804b0256 0x5040ca854e81ab 0x1f1c09483790c22 0x1e3c3c1875d024a) (w 0x1334267868b0e5e 0x354207839b095a 0x20c50580f902d6 0x23c09580170002))))))))) (q (q (q (q (q (q (q (q (w 0x20044ed40d58096 0x242f389ba8283 0x3540b580b9084e 0x12c00b808f0256) (w 0x5c5058130802f 0x124c4b04017811e 0x301c4db831e8097 0x2a8c31d40b98926)) (q (w 0x161439984010c6a 0xa2c0258a1d0b1a 0x12e11f803b0e8e 0x282c07980d70e39) (w 0x7fc204809681ab 0x6c555810900ba 0x2405580c904ee 0x1a5419887290e5a))) (q (q (w 0x1ca402485e51416 0x17635c88308037 0x11bc43a809b0ff5 0x1fc204bc0410476) (w 0x26e43f886b0d96 0x21d43fd83d70705 0x1dcc04d8041012e 0x3241b58125138e)) (q (w 0x5c0418009143a 0x1ca402480c11416 0x23c321805d0fa6 0x2d6a02ec08f0062) (w 0x6c19880ad063a 0x1742f286950012 0x190c50580170106 0x6e04787290092)))) (q (q (q (w 0x8441c08a8901d9 0x6c202866b061e 0x23c00b87290c86 0x5ac245401b9416) (w 0x6e047801b0256 0x175c0b5804b0915 0x5c505801b0076 0x4f4091401b811e)) (q (w 0x12600b8367022a 0x12e0a080530011 0xa32029c437055d 0x18f411a8053146a) (w 0x18f4024804b0e4a 0x12601d893312fe 0x8b40b580d50095 0x5c04189330256))) (q (q (w 0x5c00d80491416 0x2e1a00bc0d3011e 0x14a200dc06d01ea 0x126079854d0156) (w 0x86a025c2350a99 0x85432440538106 0x176079854d0182 0x102a04bc105002d)) (q (w 0x13240618629016a 0x1a6416287690c06 0x12b4373839b1242 0x210428088fe8137) (w 0x20a44998643016b 0xe6c39787931086 0x103c34584ad0f1e 0x194a069c08f0106))))) (q (q (q (q (w 0x1e2c08b867f062e 0x17c03989730c82 0x34c4238053045a 0x210c20784050d86) (w 0x20c41488450f26 0x23c04b8017076a 0xa0c0e983a281a7 0x306427c85ab0a66)) (q (w 0x16c404182c702fe 0x24ca06ac87f0ae2 0x35e04780170092 0xbc2076c051011d) (w 0x48e3dd810583b2 0xe6c39780f90e29 0x24cc321868b0f1e 0x17c03980ed0246))) (q (q (w 0x103c25687cd01ae 0x35e00b808f01a6 0x21e2076c22d012d 0x25c116805d80ba) (w 0x23c06b87cd00a2 0x3941714123802e 0x1f140ec81b88257 0x1cc34e41619cbe)) (q (w 0x1b0c3e6812300be 0x5c06b80d3081e 0x53432183cc81a7 0x35e1cd892101a6) (w 0x48e07c8dcb170d 0x5ae1eb85d50fc1 0xf4c01182c70cd9 0x35c0d480c100fe)))) (q (q (q (w 0x25c06983390246 0x103c34584ad0dce 0x5ac1014171811e 0x6a43e9801702e2) (w 0xce409180d7029a 0x35e04b80d3011e 0x1bec1e680cf0d49 0x20a441d80ed1062)) (q (w 0xce4060807f0106 0x35c1cd892101a6 0xbac3a140ed811e 0x35c3e9816b165a) (w 0x34c04b807f0d4e 0x8b417488788247 0xce406080ed0246 0x1fc0d4801701ae))) (q (q (w 0x1fe069808f012e 0x186c36182c10d5d 0x34e0ed840f1152 0x24d42a0836b1a01) (w 0x29206bc1630676 0x2aac14f805b14c2 0x4b463482b30212 0x139c2d980ad146a)) (q (w 0x1144467823d070e 0x20c19d8c871612 0x1f4a02dc64300fe 0x23c321805b065a) (w 0x5d2052c7d7012e 0x41c29640ed8e5e 0x29443a887f1c12 0xed4321805b0fa6)))))) (q (q (q (q (q (w 0x23c04b85710a4e 0x16a202dc93300fe 0x3cc361805f00e6 0x15bc2078117129a) (w 0xfdc36f8509002e 0x154c3c540a580fe 0x10b402f86c306a6 0x14143be878f0596)) (q (w 0x17f416480f3081e 0x20a4423894d095a 0x142429380170106 0x16c05285b10d46) (w 0x1ec2083c07f011e 0x1cc17881d90d3a 0x2406d80f300be 0x5c083840f0d86))) (q (q (w 0x23c03f850900b6 0x1b0c0b04107900e 0x3cc207805f00e6 0x201c083884d131e) (w 0x16c00b80830946 0x41e047807f0a12 0x1f4c36182450189 0xed474c856f081e)) (q (w 0x16c1fb86df0a4e 0x1fc3518107011e 0x1d741eb80d6818b 0x133c28287d30d86) (w 0x211c4208245081e 0x5c1da80831052 0x139206bc6a30a4e 0x17142d985c904f2)))) (q (q (q (w 0x312c23b83870d3e 0x9143ea41238676 0x149c1da81230fa6 0x41c06b80c507ee) (w 0x1fc351808f00b6 0x3d46cd8160818b 0x103c3fd86c31262 0x20ec42688750136)) (q (w 0x5c0418107018a 0x23c03f850900b6 0x35e4bf80c58fae 0x41e0b180d30fb9) (w 0x3d413c84f317d9 0x203c4dd800909fa 0x19e428289c707ae 0x5c04186a30aee))) (q (q (w 0x35c062808f00fe 0x48e0b1841281af 0x20c443c86d11085 0x103a096c0010106) (w 0x20ec4268e5f0826 0x4041812d01ae 0x16e062805b002e 0x2104214867711fd)) (q (w 0x1b2c3e340c58106 0x1f4c07c87cd0faa 0x16c04b8643067e 0x31206bc93300fe) (w 0xfdc74c87d3014a 0x41c3ed40a580fe 0x5c00087cd014a 0x1fc06b805b0a4e))))) (q (q (q (q (w 0xb7422240a5811e 0x1f343b9807f080a 0x35c245805b014a 0x31609f8846814b) (w 0x3142a781d9060d 0x25fc07c81250f9a 0x5c04180d7014a 0x3b40bd40a580b6)) (q (w 0x21d407c87fb04be 0x1f4c16389330c86 0x213441d805b053a 0x294413807f0106) (w 0x242413a40c58002 0x180c0e882791bf2 0x1b9c07c87fb1096 0x17c0b040d7895a))) (q (q (w 0x101406b83d3158a 0x103c06986c31122 0x209c42680c51cbe 0x404180a51076) (w 0x16c03f8527002e 0xd6120803480b7 0x11ca03fc05f07a1 0x2966358c070862)) (q (w 0x316207812302cd 0x14d2069cc6507a1 0xfec0e88c6500fe 0x16ea03fc5591356) (w 0x35e20288f9134e 0x494076c0f50dc1 0x1dea083c0830c86 0x41c41a8125155e)))) (q (q (q (w 0x12b42a789210ec6 0x20dc41881db0736 0x41e00b80831052 0x41e083877f002d) (w 0x9e402f8be701e5 0x161a091c61b05e2 0x48c207412d8b4a 0x11ec1bd412383b6)) (q (w 0x1d146aa413f88fe 0x16841fd869b0b9e 0x14a403980b90702 0x5c04183130092) (w 0x12602d89330076 0x126c0308037027d 0x20bc27084c70b0e 0x1f4c3218571076a))) (q (q (w 0x41c04789330092 0x2bb410385cc806f 0x240ec82790f72 0xec19b81870c22) (w 0x24cc0248767058e 0x16c083808f0c86 0xde3b98037002e 0x1dcc01b82cd0f99)) (q (w 0xde02d81070c86 0x14043dd80f50fe1 0x1e3c345872f03b2 0xec4037839b030e) (w 0xdc418884310d6 0x5c04186431266 0xec0044037811e 0xdc02d848b100e))))))) (q (q (q (q (q (q (w 0xb1c675413f811e 0xbc40ec87b10f7e 0x3cc10a805f00e6 0x1dcc09f80db0a9a) (w 0xec00b840f0d16 0xdc02d808f0916 0xa6c4cb818281b7 0x894079800d00e6)) (q (w 0x329c604894d0012 0x122c40380db168e 0xec00b808307ee 0xdc02d8107011e) (w 0x2941fd89ba801b 0x29601d84270012 0x29400482610dd5 0xec006897f0a4a))) (q (q (w 0xe6c4908107011e 0x5c025803700b6 0x3402d808f0076 0x1fa406580548097) (w 0x115c345811519a6 0x131422d8741191e 0x210451a8261091e 0x244b980d312fe)) (q (w 0x5c1da8829108e 0x20c17285590076 0x23c01b800d0c7a 0x15602d81070096) (w 0xb1c6e686f1090d 0x28d4130848f0e82 0x1f34004807901a6 0x25fc01b803b00aa)))) (q (q (q (w 0x12c2ac808f001a 0x1fa202ac05b020e 0x20a4423884119a6 0x1a2c0648125061a) (w 0x116c3a080b10de2 0x28d41308437098a 0x9e41488115132e 0x12c02a84fd046a)) (q (w 0x20c006897f0c7a 0x16c0478107002e 0x1cc095400d806e 0x23c01d805d00be) (w 0x20c421883100b6 0x12e01b8017001a 0x1560e88cff0051 0xfdc36081170ad1))) (q (q (w 0x9e42478dcc80bb 0xb1c03f810b18d6 0x12c293805500ba 0x20c4421887902c6) (w 0x20c0838037001a 0x3602d80170002 0x2b64345872f0a01 0xec403787e90f1e)) (q (w 0x20a440b884101f2 0x5c32180010106 0x1aac13a40378916 0x1d5455483ad0272) (w 0x5c0418049024a 0x35c01b803b01f2 0x3404b805b011e 0x25c02d80d70916))))) (q (q (q (q (w 0x18c413a4037801a 0x236c6328a6f0e7e 0x14940528b331ae2 0x23c01d893312fe) (w 0x5c04b8405006e 0x60a01bc05b001a 0xfdc3e58b4701fa 0x27bc00b80010106)) (q (w 0x3420280290032 0x6604b805b006e 0x37340a483f90d81 0x6407e81ef0306) (w 0x25c20289ef0052 0x5c041800d006e 0x22c43e8400d80b6 0x11dc3ee84790642))) (q (q (w 0x4c4273805f08e6 0x5e006808101c6 0x1c1c00cc00d0fa1 0x5e3ee808f002e) (w 0x11d41a2831b095d 0x260c006850508f2 0x23c37b80170bae 0x20ac121893a806f)) (q (w 0xc8450a88b103a2 0x11cc23b817308f2 0x139c02f81150c86 0xdc071807503c6) (w 0x5c2eb8773001a 0x1e043f54037811e 0xc9c03880f501e6 0x1dcc006803707c6)))) (q (q (q (w 0x1f44030837c806f 0x1c4c25687350a0a 0x3d473940498736 0xf8c2bd8327026a) (w 0x1adc3e6404b801a 0x12b4373804b0092 0x15c401b87d3001a 0x1ed201bc08f0ee6)) (q (w 0x2a437e80f50ee2 0x87416281eb18ba 0x18442d380b70692 0x9e419083450c12) (w 0x18cc31d84750bf6 0x148438984790896 0x2a0420f839b0a0a 0x25341554055801a))) (q (q (w 0xc9c02a405b87fe 0xa8c05680f300e2 0x260c273811700b6 0x5c2eb87731502) (w 0x23c37b800d006e 0x139c318847280ab 0x1540718499143e 0xdc1fb8017011e)) (q (w 0x13440f38216802f 0x357423f80490c56 0x1cd400c83e30aea 0x5c3e98359095a) (w 0x1dcc006803707ee 0x16c1514017811e 0x3437b853701c6 0x1f5c00b87dc806f)))))) (q (q (q (q (q (w 0x186c55a839e802f 0x286c1d2405583b6 0x1d2c20f847508f2 0x85426687751d16) (w 0x186c13c827511aa 0x16c331876a80b7 0x3cc5f382390222 0x9e446a82f100be)) (q (w 0x20c30d88a9081e 0x1dcc0ed808f001a 0x12ec2d2405b802e 0x11e407980f508e6) (w 0x15d46ae805f1c66 0x2b64490883d0782 0x17600680170106 0x1d2c31380cf0249))) (q (q (w 0x2632030c1110106 0x1dac03384d30196 0x8e40c680610a4e 0x3cc08b80ab036a) (w 0x9e402f827504e2 0x76c30d88a905e2 0x12b420786c300ba 0x23c00680170106)) (q (w 0x20aa02dc05b0c3a 0x20aa02ec00d132a 0x11cc6ae841f093e 0x1bbc23c87271242) (w 0x49421084670dce 0x76c0068083138e 0x7a4161895c80c3 0x5e41cf81470482)))) (q (q (q (w 0xf8c30d88a90aea 0x16c033c0010032 0x1be00b877303b6 0x28142a486d7050d) (w 0xf8c2ba839f0c46 0x186c454824107d2 0x6403ac1db095a 0x1f4c3b9806f0c3a)) (q (w 0x1f7400b800100b6 0x1f402b40178fae 0x25fc07689c680af 0x1cd400b882b1aba) (w 0x1cea02dc00d095a 0x2a04004841f141a 0x1cd4393805700df 0x20ac41784c71aba))) (q (q (w 0x214202bc37f001a 0x1cbc490806f1aba 0x198c06089c702ea 0x20c004873b03ee) (w 0x245c186406f801a 0x85416382790552 0x1d941de82f50182 0x25fc02b806f0006)) (q (w 0x5c047877306fe 0x108c39081308007 0x5c047800300af 0x1be00687090007) (w 0x12423c83ed0f99 0x12b402586e70a0a 0x1bc00687d30ee6 0x5c04780570006))))) (q (q (q (q (w 0x103c181821e8007 0x18407a828900b6 0x23c4bf8083001a 0xc3b981db002e) (w 0x1260008074802f 0x1dcc0ed801700cd 0x1874024404b8006 0x1f4c3b9804b0032)) (q (w 0xe3ee8003002e 0x1f5a00bc0df09fd 0xffc01b40038006 0x6c42974049801a) (w 0x183c3b1874f094a 0xec426d854507ce 0x211442687b30366 0x340418829107a))) (q (q (w 0xcf42a7404b8fa6 0x17ac72584b480af 0x136c3a7854512be 0x16c56587c480b7) (w 0x1f34321808902ae 0x1f4c00680830096 0xc07e808f0092 0x1860fa800280b7)) (q (w 0x1ec2025c0fd0095 0x20ec415883308b2 0x10343634067801a 0x26bc0098117005e) (w 0x1ee4192846d09d2 0x19ac0c381eb0f6a 0xe6c39787230e22 0x2ca009c4db0e9e)))) (q (q (q (w 0x65c1f883770656 0x12940998b3d033e 0x145c05d89850a9e 0x215c42881eb0b5a) (w 0x133c00680010f6a 0x103c3788a511386 0xbe26d874f0a8a 0x4c017895f078d)) (q (w 0x1d3c4e1800d0a8a 0x3e43fd401389b6 0x4c3e281eb1096 0x3f403387d901fa) (w 0x1f42009c4db1386 0x12a017c93d11e2 0x16c03087d30026 0x22009c08f0006))) (q (q (w 0x4c3ee404b8cd6 0x19cc28885128027 0x16e26687750922 0x18604186cd04e9) (w 0x1b9c3c784c10099 0x205438583b100b6 0x12440248643102e 0xc00980010106)) (q (w 0x3456587b4809b 0x151c2da811e80b7 0x7840f5852b0f56 0x55c2a7851703ce) (w 0x16c19280f9024a 0x1f34321877301fa 0x1d3c3e980030106 0x12b43c784db14a2)))))))) (q (q (q (q (q (q (w 0x268c2a7404d809a 0x3f43de80f903d6 0xc041804d108a 0x16e07e8002809b) (w 0xdc4db8983095d 0x169a033c5d70922 0x7ac4608479156a 0x20ac41787b109d2)) (q (w 0x1d8c00680831052 0x20c05a406f895a 0x1ed44c685e080eb 0x163a03cc00d0106) (w 0xb140618603171e 0x18d203fc7b90f56 0x17c2a182790af2 0x7ac30788c10b4e))) (q (q (w 0x12b43b186e700fe 0x1d407c806f00f2 0x16c03387d300de 0x1e3c345872f011e) (w 0x4c256840f0736 0x1f743ec804d0006 0xa52026c97f0027 0x4940ab84ab03d6)) (q (w 0x103c34586f10106 0xe6c39784ad0f1e 0x1be07c800280cf 0x19e0f580670f61) (w 0x20dc43886bb1111 0x4942a780fd00ce 0x24cc041806f00b2 0x1a2c02680130006)))) (q (q (q (w 0x1cbc256878f081e 0x14da009c00d0736 0x1d4c31382a30046 0x204c3e6404d801a) (w 0x61c41b40598026 0x1dcc02d853d00b2 0x1652009c0130106 0x3e40d48083024a)) (q (w 0x1f74001808f0026 0x4e38a87cc8007 0x13e41638dfb1471 0x254c3084059830e) (w 0x20ac664883280b7 0x158c0d24067801a 0x10bc5668d670a1a 0x1be2488003001a))) (q (q (w 0x45203ac90d1195 0x38c2eb83f701d2 0x43e58a1f0cc2 0x1f5203cc0030ab2) (w 0xfc1db407f8b0e 0x11844f240818006 0x1c40ff80808113 0x20604780030d0e)) (q (w 0x25e0068735056d 0x20432180a5895a 0xf5c2e58b828157 0x91c3e685050f9e) (w 0x12400680030106 0x23ec29540b1811e 0x28e42018bd90532 0x21e416384f9064a))))) (q (q (q (q (w 0x214c43f88771362 0x1f4c05888311086 0x1b9c04780830092 0x29443a784ad0f1e) (w 0x12b404b800d09b6 0x162040c0810156 0x1b9c39a878f09ea 0x207440c88270762)) (q (w 0x40418817102a 0x159c0794059801a 0x1f343a883008157 0x1b406087730fb6) (w 0x2c63f0804101ea 0xebc65b84470dc5 0x61c16384710bba 0x15fc1b782c90bfa))) (q (q (w 0x21dc4d8887902c6 0x20c4421885310fe 0x12b43c7877d0106 0x1dd426d8a510e9e) (w 0x1fd2059c00d099a 0x1faa05ac7bf05ee 0xa9a05bc7b505ee 0x1eac1628603171e)) (q (w 0x2d40b180b70cbe 0x1a2c36184ad0dce 0x58205bc00d081e 0x34041884d055a) (w 0x2dc06780aa8187 0x10400287730f9a 0x1b0c05980b10186 0x20402c8643081e)))) (q (q (q (w 0x16400d80508083 0x26c42aa887880b3 0x210c429886b01aa 0x1b9c00180831062) (w 0x136c52884ad0f1e 0x16405240ab801a 0x10604080410156 0x1c427580e30f95)) (q (w 0xa7a02cc0030002 0xfdc58d849903c6 0xdcc5ea83428103 0x2c6c2c185d30836) (w 0x289c2c588e10aba 0x3a40f184e7022a 0x38c2848003001a 0x20c02c808f0102))) (q (q (w 0x1a2202cc0030082 0x20604188430e36 0x12fa055c1850f8d 0x10ec5e28a9719c2) (w 0x253400b800912d2 0x2ac7384017801a 0x91c3eb87cd08ca 0x23c28480f5002e)) (q (w 0x19443d740178082 0x40418817102a 0x19040ec87be8083 0x14dc02f811705e2) (w 0x5dc32186c301e6 0x103c39a870f019e 0x10400687cd0762 0x10602c80170ee6)))))) (q (q (q (q (q (w 0x20c442186510f75 0x16404180170082 0x38dc4c685bc802f 0x106006808300ba) (w 0x1f343ea809b0f8d 0x5c07a808100b3 0x1fc4162853e80bb 0x3d402e88311086)) (q (w 0x12b404b80170106 0x10a426f4017802e 0x20607e801680bb 0x11ac26c81210b3d) (w 0x77c2fe839d0d52 0x1f443d487d3060a 0x1f343e380490fb2 0x153c02d82810506))) (q (q (w 0x1e3c3a781250c22 0x20c25684db0dce 0x2042d8800d0002 0xc04780f90ee6) (w 0x1142a74049802e 0x1dcc0408083024a 0x1f8400b804901f2 0x5e07c80168093)) (q (w 0x5c207868b0025 0x12b43c7839b0e5e 0x18fc3d540138092 0x103c361865f0f72) (w 0x1ea462987d8802f 0x18c448640498fa2 0x2454487841508ea 0x454079835f02aa)))) (q (q (q (w 0x3242d9843309ce 0x3401b8a810b32 0x23c37b85d700f2 0x3d4009800301f2) (w 0x3cc02f804880b7 0x3400480330192 0x1f4c04786f701ea 0x3e403c84db0e22)) (q (w 0x16e0fb805b0026 0x2063d480650209 0x3d420787730032 0x13c202dc05b011e) (w 0x20c01b8a81015a 0x2532055c6f7001a 0x173a056c08f0dee 0xf5c34381ff0022))) (q (q (w 0xc00685f507ea 0x14c2008c05b0032 0x230c08b817d1362 0x1d3c0e8827904ea) (w 0x136c03b854f0c22 0x1f4c00482c5064a 0x20c442987f110ee 0x20c05588430066)) (q (w 0x16c04786f7001a 0x552008c0110026 0x16644db8115159a 0x175c00180370922) (w 0x6aa019c013011e 0x2acc25f83910756 0x71458385890b66 0x184403081d104f2))))) (q (q (q (w 0x3cc00487730a9e 0x175c00680ad0e76 0xb9c32180110dee 0x4c0478003024a) (w 0x5ea01bc08300b6 0x20a43f4884104b6 0x332460a40618106 0x150c10a80670b1e)) (q (w 0x9d403a8271022e 0x153c30881d104f2 0x23c041812500c2 0x1d3c3e9800300b6) (w 0x4c1cd872f09b6 0xdc00c80110066 0x2142008c01300f2 0x20ac42987eb0136))) (q (q (w 0x93c2e64019801a 0xc1d6863704e2 0x11e423286ac8067 0x184413c80190066) (w 0x49402687d300c2 0x1cbc0418643138e 0x1e5c29b40378736 0x23c3a985670a52)) (w 0x392203ac00d0022 0x3cc8771362 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,1966266),(6,1695930),(7,6125540257300004097690147737665578),(8,12483190830),(9,16644522099),(11,539789010548408883730832547882),(12,8265123232005696897089),(13,119859250864263),(14,74961924054142260064706606),(16,70730425570698803507068954),(18,963884132261617799),(19,12766119794730196492314),(20,1121528813870252208),(23,103371644061222677013782550),(24,113811735502894),(25,616563660768578428617878298671),(26,7464223873909345674026512506363952),(27,5050901892649229671248414058111023),(28,1581239),(29,136903090692231),(30,106394327545113238297124952),(31,1941675),(32,70730204065627241917669423),(34,79169199677487),(35,569518312498405754068088193139),(36,100953792367916137067503630),(37,1058446527545032750),(38,69521278376633501658013743),(39,131945757810735),(40,1117019163707097185),(41,1053944571681431595),(42,9187451388354644942895),(43,79172421034044),(44,981886983817928769),(45,12483534963),(46,4243233072696968011855),(48,104580127014836861292699712),(49,53330676260890),(51,108207347195509928664449062),(53,109412029908202684592807978),(54,10335953031),(55,616563661100768457776663314547),(56,9731956782),(58,1035948325248385139),(59,9597706286),(60,7261682063567182856894707720118310),(61,8486434621845811585070),(62,9597673518),(63,981847946860093466),(64,15975704605734419832879),(65,1581242),(66,7600707155339020124207),(68,614091105900292548936405704750),(71,1523894),(75,1855606206410211472),(78,36574249253899980145090638),(79,6368958884011645846577117779017768),(80,7342826558471408607628551009493056),(81,1040432130646196270),(82,123159933567120),(84,70730646652354481600380956),(87,118761685672083),(90,70727916480183428920598575),(91,579412160188381020598179422255),(92,9187564034428744392819),(93,108203325485551235583762470),(94,5030592244736755352193705695625280),(98,5050899414955540685812985116409903),(99,1116992770729844783),(104,1116992767508471825),(105,8892384613398117736590),(113,127005875298350),(114,8264789916149141086255),(115,34156102471265843266838545),(117,7464223873909382567510261274902572),(119,66498484158208914511577236),(120,8523359635189950996526),(128,62128917176349),(134,36271907132028932963270696),(140,31131758528153741401669642),(141,13208413748962376736809),(145,824239553497276463),(146,105565599793213),(147,100616656707630),(148,74962256307210263055564860),(150,4422040709723499891452750527463450),(151,100616522227758),(155,819747502366441519),(156,1035920284480225327),(157,7261682063566002567025611843829807),(158,132503030833198),(160,579425459663930110096941596806),(165,8265123232005696979002),(166,14430101639),(167,70730646958599258543751206),(168,70729023460508926341382190),(169,70730646931578211273465906),(173,1932164100734976097),(175,75264524637596469849096238),(180,616566985868164851538708660368),(182,10994750418568285085706),(183,102815948431406),(187,113260234956847),(191,175926223003704),(192,1053936882281431087),(193,7084346956007787855919),(195,4362559536),(196,1859771),(201,579421832738861276574572347418),(204,74961444416241506202607663),(205,1053939631060500527),(206,916150590515426508145647042576),(208,8892366574258851520558),(211,9187519004480456212649),(212,1499200),(214,8855446040868395819055),(215,14563418204),(217,8486466157489234174016),(219,6774919088359350094986369808326673),(220,1360113478899417102),(221,1360113478899384334),(223,75264524655623515695046702),(224,97318255845422),(225,175934276116528),(226,94019452526638),(227,792727004046802990),(228,175926223011888),(229,106114751766574),(253,7505070978810781986962331767668786),(256,193528677015632),(260,842268247806033966),(261,103915459821614),(262,1080963428250681391),(263,136352328237113),(265,75264524642109967228846195),(268,1666395090622799925),(277,131956026245217),(281,1585333595798208599),(283,56826413423925238221193362),(291,136354475982937),(296,65893541421349664530628668),(297,1121528814205984817),(298,9187564043225643245683),(299,12987516754064487088144),(301,8043645193032022056987),(305,1396146674501828646),(306,8855446081557709193280),(307,1396146674501730326),(322,871582331471207821086140006454),(327,1121499123834781831),(329,1121502422705283248),(333,75264524642109966758838415),(337,69521278376644494291419251),(341,10335961134),(359,136351656190000),(363,616564870211051010642616639692),(368,127005002620974),(374,69520835506133846121111594),(375,1035946125889749146),(376,15975704562301630013454),(377,777497074875149279111913291823),(378,828762946549137454),(380,1035930730914537519),(382,91280983579209279060885518),(388,175926222979120),(389,871584749913169902095523651671),(394,1441218405574606903),(401,1121528812863619241),(403,1080987069696835665),(409,1053928081825964123),(410,1080943079768653871),(412,13892796551),(414,79172421034033),(427,34155438284886500071055374),(429,579423646275164647812227661871),(430,75264524642103917632946291),(432,4243233075995502895183),(433,136354542829625),(434,75264635363109005356892328),(435,1085468126852767790),(438,1967619063543171546052846694842374),(450,463901001343385614),(453,1121528812326428718),(454,517973337956999210),(459,1630361895557537869),(460,1080943079768686639),(461,428),(467,1085473625686343726),(473,75264487744112722489966707),(477,827014676889565655726065057806),(479,12322906976431257542670),(480,594278926635908749964408782862),(481,1504245711217672206),(485,13355925639),(490,113262650056719),(493,14429937710),(495,8855364976076176875535),(496,57493532858407334707833202927762669594),(500,1855545175393804336),(507,15705333875),(510,14020034461607198728221),(519,432),(523,1080981022584717456),(524,136904768413877),(526,1080992568462647392),(528,1441214007528095791),(543,463043377573595013278347870222),(544,1693419988130267192),(545,1103501769634365555),(550,1657386792527724592),(553,4362469405),(554,9187460449436949430387),(558,134705007009907),(560,132502762119214),(562,6510313560),(564,53332421525578),(574,175926222979101),(577,66528171720760),(580,4427619445341766123592),(581,128657491705971),(582,118210789073042),(585,1121528812796452979),(587,74960522106096258303525032),(589,6510305368),(592,614091105900292572028834799814),(595,1558296054712647754),(598,413),(604,8486511180284925698087),(609,102816619479154),(613,4464630029827000631325),(614,420),(615,416),(618,8560329705972183662639),(619,1932176196168695905),(621,424),(622,1612416773058781282),(628,4243215057748501389391),(630,1585329197751664657),(631,1711543786435780661),(634,1585333595798102089),(635,827014676889565655717609332750),(636,175929981149237),(637,1121528813870080169),(638,101167351881842),(639,10335953035),(641,75264524642109965081051183),(644,1040433780785995891),(647,1585329197751697425),(648,136903225057395),(653,517972787932479526),(654,75264524655623515695136815),(655,63779392733266),(656,6510313552),(665,66528171753532),(669,409871001766641678),(670,1080969473349263407),(671,74961665939322519102947388),(677,66526963794000),(678,1035928531555631151),(679,4362567728),(680,134704403030131),(685,911196413097301898448935321647),(692,26391433527334),(694,75264487744095128156168307),(695,9150666051479267508390),(697,6510280733),(698,62128917250127),(699,981890278393315392),(702,50583642456090),(707,517964540790104090),(709,1085468126920122414),(716,136901480063123),(722,8043645193034236928064),(723,4362534960),(731,463901001410535438),(736,34760565381070958293868591),(737,1585380328196546652),(747,136901479964718),(748,1585386929427447905),(754,981902930159394931),(758,8634058125027579084846),(760,8486322008206566809616),(763,4422095196012588364346545218412659),(764,96723216208178772049739824),(767,1103481976277581939),(768,616566683599771424287947759731),(771,96723215973965195295293487),(774,8523413684433464639535),(776,4362567736),(777,7140002461224194863017070617288743),(778,1121523862913581171),(779,13892796555),(780,1085497259615461425),(781,62126769504303),(784,7505070978810781986970028349177906),(787,981902929555505267),(790,981897974974750798),(791,11806997156850951454767),(798,136901480063090),(806,911196413097220790224933363760),(810,11878801468),(811,9150404794864540065852),(813,579425459885146873213295001647),(814,579425458335449234233570484240),(818,1360184397399375886),(820,79169199734831),(834,3449143),(837,3547451),(838,14563418203),(839,3514641),(840,765703205647949870),(856,100616454545456),(857,8892384607350803529900),(858,3350827),(864,1121528813870399654),(865,3547439),(868,11142126180337421787150),(870,864793395452936257),(871,69823804979453883109654575),(873,3547447),(876,1396214294534086694),(877,8523260555449131565102),(878,8634112159971199967296),(888,3547457),(889,1837662170134618191),(890,7018268385895135562577349572223002),(892,7018293146509753131294524483231770),(895,193529080660048),(898,9187564044321865908271),(902,118211392356441),(904,3481935),(905,3514703),(907,113260167823457),(908,842264400186425390),(913,3514711),(916,13892796462),(917,1532018),(919,3514715),(920,579425459663930110096673128494),(924,74962293200719306162569384),(926,12550496302),(932,8597218666330316947502),(934,8523413693231168536710),(935,3481959),(941,12987489725866499047441),(942,3416427),(943,1040437628204556334),(944,72844680538322124657705006),(946,10335871022),(951,842267148361449518),(953,1523776),(954,3449203),(961,3449191),(987,12322888959833724805134),(1108,62126769537071),(1134,277330306866150151540777033775),(1145,114363101986887),(1149,36573880323514957748928556),(1152,132504104607790),(1168,3514721),(1170,103916399558813),(1177,1925234),(1179,1085462629361762350),(1183,3481903),(1186,113809252540550),(1190,14698111110),(1197,9150593972441799458873),(1206,12550627462),(1215,1794162),(1221,842273747645841542),(1224,1121528814071316649),(1227,1121528813870252205),(1235,1121528812863561843),(1236,1053928081825734717),(1240,8634112177563386011744),(1251,123159933321309),(1258,105559358136384),(1259,136901480038569),(1264,1085496168627437740),(1269,8486484158686758821927),(1274,8265123242997524987979),(1278,12765664862997775466522),(1281,3099395317538511470598),(1282,1837521980254511180),(1283,32340684347767820887670790),(1285,13892706350),(1290,96768433111086),(1292,8855473062466562695215),(1310,13208332681418425950255),(1319,1711429987989159996),(1320,3481963),(1328,12685074613),(1332,544997681681326097),(1349,1657386792460615728),(1364,136904298930380),(1365,136352328261805),(1382,132506252378321),(1389,1008911880117026877),(1395,119857237205085),(1404,136904298914002),(1418,11806461178466844139537),(1421,1085494518957400233),(1433,8486466158589753508040),(1440,1121523315976634537),(1461,100949475365900790123339790),(1462,8634058125577939419334),(1486,136902151184556),(1492,9799082127),(1498,75264524642109967228846280),(1499,14497275987),(1526,981863890114289680),(1552,102816619479187),(1566,1085495067303846033),(1586,1085496168627699915),(1622,106115557187752),(1628,12765628834750780792858),(1633,9150620988537844391975),(1660,9150666050929376960608),(1680,1085473625619234989),(1685,1121530462130905270),(1710,1585329197751697487),(1720,4746653366473757432139193024839814),(1728,102816686727315),(1737,136903627759817),(1760,8523413693231168536719),(1789,29319882544347378251866159),(1800,96768164479022),(1803,927827290380312637),(1817,7600923328665922953231),(1818,1842038772410589241),(1820,127005942538409),(1821,12282282041),(1829,1080992567254687822),(1832,1053962166686457949),(1837,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26e42985730fd5 0x2a63f983250151 0x45c054857300f1 0xcc23c809b1c76) (w 0x1f4c092861104f2 0x136c3a7808300ea 0x23c01b8773001a 0x1d6009805b0022)) (q (w 0xb14138821505e5 0x11e408b814b0152 0x103c345803304ea 0x1343e980190d9a) (w 0x20c01b877300ea 0x23c009801100b6 0x4c0378af88033 0x6e42c88618806f))) (q (q (w 0x6cc1c6852b0f6e 0x14c36e88471c66 0xc041883d108a 0x1d3c388840f0d86) (w 0x14e3e9800d09b6 0x153c0ec80b70f61 0x190c01b8053024a 0x23c02d808301fa)) (q (w 0x1f4a01bc0110032 0x104415405380c2 0x16842e74041801a 0x19c00d80b680c3) (w 0x17ec31a85430e0a 0x9c410a806102a6 0x12545548117159a 0x74413c803304ea)))) (q (q (q (w 0x14c092854f0c22 0x1cbc01b804d0fa6 0x20c26d839b0e9e 0x4c008805b0006) (w 0x199200cc019011e 0x1b0c079835d00be 0x103c08b894d0832 0x190c1fb86c10426)) (q (w 0x14242ac8011001a 0x4600180190026 0x96c2d281af004d 0x20c41488431082) (w 0xd72013c39b0e5e 0x106401381250caa 0x4400185590106 0x4c02d8019011e))) (q (q (w 0x153c2c08252804f 0x14c092848b0426 0x1cbc001800d0106 0x124412a40338736) (w 0xc019802715f2 0x16c00c808f0022 0x4e4bf80118026 0x4c028801b012d)) (q (w 0x663eb808f095a 0x49c044401b81f2 0x9e413a84fd05ea 0x4942a7861103a2) (w 0x1dcc00189330106 0x9e008808f0036 0x1f3405a8163002d 0x9c00bc0fd0082))))) (q (q (q (q (w 0x24cc009801b0ee6 0x29200cc0110032 0x1b6a00dc01301ea 0x6c04780190106) (w 0xce0088932804f 0x34019805906b5 0x1dcc01380130036 0x1b6c00dc0f9001b)) (q (w 0x5c041808f0032 0x25fc49987730036 0xbd2006c011001a 0x9e40a884fd08c2) (w 0x1dcc0c3817f03a2 0x23c00889330c7a 0x3425686e70006 0x3143e640038f9a))) (q (q (w 0x4449980010006 0x360098773001a 0x4e23083670229 0x74c3458163013d) (w 0x153c20780b50286 0x43e680fd0c22 0x4400189330ee6 0x20c00680f9024a)) (q (w 0x2001c2a10003 0x10741c6400d8c8e 0x2008c87910ee 0x8bc00040178452) (w 0x6e16c80008033 0x2013c6450001 0x38400040338572 0x10606e8000806f)))) (q (q (q (w 0x2026c2b50001 0xaec0004053819a 0x16e06c800080b3 0x2030c2bd0001) (w 0x5bc00040678e56 0x1d616d800080df 0x203cc2310001 0xb7c00040838562)) (q (w 0x23e4b680008113 0x204bc4c30001 0x3084000409b995a 0x29638c8000813f) (w 0x2054c48d0001 0x62400040ab846e 0x2c61048000815b 0x2059c9250001))) (q (q (w 0xbe400040b59a42 0x30e6c08000816f 0x2062c73d0001 0x1d8400040c989f6) (w 0x1ee03d80008197 0x2012c0250001 0xc0b640cd8ede 0x33e0d080008007)) (q (w 0x206ac3db0001 0x3c4000401d803a 0x3664c5800081af 0x206dc28f0001) (w 0x18c3fb4001887e 0x18206ec84910f6 0x1d244f040df857e 0x26c1d340e1819e)))))) (q (q (q (q (q (w 0x26e4808991173a 0xe5421484250911 0x3a61b5839308d2 0x71408a828b04e9) (w 0xf4a076c5d700de 0x34e28b80d309ba 0x36e03780db0199 0x1ca2078c4c90b0d)) (q (w 0x17b40a08023014a 0x9c03dca0b00f6 0x32e2052c0d5001a 0x91c23241058992) (w 0x213c08287ec820f 0x1faa082c86310be 0x147a078c85101e2 0x10a4274852b0c3e))) (q (q (w 0x136c03385170e9e 0x21dc192886b10f2 0x1c4024410b90c2 0xe6c38980f300be) (w 0x12606a87d30e52 0x1f4c08fc9c700fd 0x12402980c1001a 0x1263eb806701aa)) (q (w 0x3ca090c0c501b1 0x30c17a40ed81da 0x9e430887ce824b 0x35403d4127824a) (w 0x28423e87c680f7 0x1bc403d80f906c6 0x9c26d8a51081e 0x286024800d01fe)))) (q (q (q (w 0x184402f84f71c2d 0xe6c38987cf01e6 0x74435985128257 0x1f3c09582cf07ae) (w 0x33c07f80f906c6 0x4ae06a802700f6 0x74448082cf0325 0x1ec060805901c2)) (q (w 0x120a02cc0d5004e 0x4ac23c87e106c6 0x3402480a100b2 0x1f8453487a880b3) (w 0x19a03dc7dd0f9e 0x2dac3d9405980b2 0x722050c845107a 0x39c3ed40e1867a))) (q (q (w 0x1f443ee87d90f52 0x3f4394800d0faa 0x3543e980270092 0x6406f854e81cf) (w 0x57c08a81d10382 0xeea00cc0cf0716 0x17c3e7801907ae 0x33c04d82ab01e6)) (q (w 0x341cd871301ce 0x9c02c80d50e52 0x27f41b883328033 0x1cbc3e887d50b0e) (w 0x30402cc7d30736 0x6401b80a500a6 0x6603380d5004e 0x1ce204dc12f0011))))) (q (q (q (q (w 0x29615f854f03a2 0x384413681d10385 0x3cc0e2809e819f 0x27e00c8765019a) (w 0x18415f80e10251 0x12407e87dd0072 0x19c013840f0de2 0x1d94090809f0032)) (q (w 0x13413b40df8032 0x37c020805b0136 0x10402540e18032 0xc4398404b80b6) (w 0xc6020803701aa 0x1f40e381d10d61 0x12c0188193011e 0xdc06080d50072))) (q (q (w 0x16c04d80e1012e 0x25e00c80df0082 0xafc07c80a504a1 0x9c033803900c2) (w 0x162c024800d0fc2 0x12600c8097013e 0x12400b801301b1 0x4e04b80190eca)) (q (w 0x134066807d019d 0x64c020805b0136 0x103c37880390182 0xdc06a804b0062) (w 0x5e00c80670026 0x26c00b80cb04ed 0x25c009804100b6 0x48400c40138032)))) (q (q (q (w 0xafc01c8126802f 0x1d94076801700c2 0x5e06280130032 0x3642d3807d0d21) (w 0x36c04d827904ee 0x16c0188193024a 0x19c00b80c10082 0x354009800d004e)) (q (w 0x2242009c0190072 0x5e4118849062a 0x206c3d781eb0995 0xd745da4019902e) (w 0x4f449b85110536 0x6fc0648115132e 0x4c013806707ee 0x7600e80668063))) (q (q (w 0x125a024c01300de 0x19c06b81cb00ea 0x35400980490ebe 0x12c089801c8097) (w 0x1ec3e5404b8026 0x2b6c29f404d81ea 0xe6c490830b00eb 0x1ca402687d3001a)) (q (w 0x195c00b407b81aa 0x5e25686e70252 0x83c3f082630031 0xafc03082150fba) (w 0x1a142b78117002e 0x9c1fb800d099a 0x1f1c087807b01fa 0x35406b804b009a))))))) (q (q (q (q (q (q (w 0x5e03380130092 0x4c03782e10011 0x7400cc05b0082 0x1f5a00bc013002e) (w 0x3dc07d80ff0e2e 0x35c00ec0190e52 0x1072024c01301aa 0x95c0f5844d0402)) (q (w 0x248407a83270fba 0x99425687630736 0x1c4058404b801a 0x21ec1fe87f0809b) (w 0xc9c4e3852110f2 0x1e3c00682650096 0x1174289404b895a 0x17dc20b84950c6e))) (q (q (w 0x82c03b8009052e 0x12c07c800d0106 0x5c1708729004e 0x1bc00c8049009a) (w 0x35406b8113021e 0x98c3d740718026 0x169a03bc2ff03d6 0x15c4d48077006a)) (q (w 0x18410a87dd0f9e 0x1a1402580f900e2 0x12b426681170ec6 0x149c01383f70e9a) (w 0x1ca417080170c3a 0x134024806f0032 0x19c00980d501ae 0x2243088250802f)))) (q (q (q (w 0x98c3e54049857e 0x83c0248061042a 0x1f84006840f0da6 0x1bc09e8a15022e) (w 0xc400e80d501ae 0x4c06b81130032 0x5e033801701aa 0x9c50583f71b81)) (q (w 0x35406b806f0146 0x19c009801701c6 0x27ac30984b88027 0x5140ae810c802f) (w 0xf5200cc5b7070a 0x4742db851b11e6 0x25400d829303a2 0x6c149820d0122))) (q (q (w 0x136c49f81b88037 0x177c1118a06803b 0xe1400c85fd0236 0xd3c26687750432) (w 0x1d3c72d811d0a36 0x9e405a403189b6 0x74400a89e104ce 0x133434285b70062)) (q (w 0x396c2a1811d0a36 0x562d884db0e9e 0xd2018c2911c71 0x12b430d88a90ec6) (w 0xbfc6fd85328093 0x248427a88dd0882 0x13e4256877d0736 0x12e2fe840f0de2))))) (q (q (q (q (w 0x12c2a78e350b4d 0x12e1cd89210de6 0x107423286b51409 0x40c2cd864f0006) (w 0x1efc43180eb001e 0x90401a82d11352 0x187430d88a903b6 0x12b43b1840f0d86)) (q (w 0x4442b640038026 0x186c13c82750272 0x9ac030400f8026 0x1361a08626806b) (w 0x21842ba847900a9 0x1564278865107e 0x3ca02bc4ff0011 0x27d2037c013010a))) (q (q (w 0x385c4d483c31aba 0x1f74079842100be 0x9944e3860d0642 0x1c4c1fb8013001a) (w 0x103c378839b1242 0x1c6013806d01ea 0x1de41e81011085 0x1ee3a681a7026d)) (q (w 0x11cc23c875b0fad 0x169c12b827908aa 0x14f41cd82651242 0x1bc003800d064e) (w 0x2a203ec0710026 0x1f603e80050682 0x150c2ad864d0fb9 0x12b43b181a709aa)))) (q (q (q (w 0x14f401383f700fa 0x6ea038c01300e2 0x385c02f8d5d0972 0x1f740ed88a901e6) (w 0x103c361839b1242 0x21e203ec0f5138e 0x1f413240898b82 0x1f60098071001a)) (q (w 0x17fc08883650c6d 0x1bc00380958156 0x56415f827900c2 0x9941768399066a) (w 0x1f429e8071001a 0x254030406f8026 0xcd40ac82bf04f2 0x3413282ed0732))) (q (q (w 0x1f429e806f000a 0x2b6a037c01300e2 0x24844548e171aba 0x271c132839b01ba) (w 0x30401b805300e3 0x1be009806f00fb 0x13e02f804f05e1 0x17c02783c11091)) (q (w 0x1f7204ac40f01e6 0xac12e80870006 0x19472580ea8007 0x6ec120818d07be) (w 0x95c1cc83090ad2 0x45c001853d064e 0x3405682650e9a 0x149c30e8009004e)))))) (q (q (q (q (q (w 0x1d8c378839b1242 0x25420786c3095a 0x1fa2001c01300de 0x9c413c862f00ee) (w 0xae03c87dd02ee 0x14f402f82f10f9d 0xac001806d01e6 0x1bc009840f0de2)) (q (w 0x3c0db887a8007 0x13fc193825700aa 0x25400682650012 0xac1cd89210e26) (w 0x1bc001840f0de2 0x284424400f8026 0x17c29e82f1107e 0x1c4c00780f300da))) (q (q (w 0xc1cd840f012a 0x4c03e806f0026 0x3e30b80088007 0x3d401380491351) (w 0x1f740ed854f0a4e 0x8ac02488788057 0x76c0158027001a 0x187400987dd0f9e)) (q (w 0x3c001402b8a4e 0x2c0168a028093 0x23404583570896 0xfa41f9850f09da) (w 0x1b0c17e84b90be2 0x12b400e868f1242 0x1cc29e839b081e 0x1f7404c80f300be)))) (q (q (q (w 0x12401580030026 0x2102005c0030672 0x1fba015c843025a 0xac2c388a905a6) (w 0x17943e989c701ba 0xdc02980c10006 0x2e009800b011e 0xec0098123001d)) (q (w 0x2c00187cf0fba 0xc005803b011e 0x1f3c06387dc8007 0x6a4001c0030026) (w 0x103c02780f28017 0x2e00180130016 0x14c06080710025 0x92007c00b006e))) (q (q (w 0x16c004800f0bca 0xc0058041006e 0x2e28e80128007 0x1f643ea806b0fb5) (w 0x3e267875d0fa2 0x34ac14b824b00c1 0x11cc191844308aa 0x1194290847907ae)) (q (w 0x1941df87d4804b 0x394407a8bed07ca 0xe6c389862d15ce 0x9c0078159004a) (w 0x9c1fb800b0fae 0x3e00680030026 0x9627f815b0735 0x21ac4d8836110f1))))) (q (q (q (q (w 0xfdc0b4802510a6 0x1f4c004802709fe 0x3e001800d001e 0x150c23c84650cb5) (w 0x124c4e385d1008e 0xbbc21d8433004e 0x24407a80930052 0x9600380f3010a)) (q (w 0x10a4263836d094d 0x1f5405f83dd09d2 0x8043e587d10fb2 0x24843978723005e) (w 0x17043ed40298736 0x21da016c7cb0fb2 0xbe429881d0112 0x9c1fb800b0052))) (q (q (w 0x26401287d3001a 0x3e0018013001e 0x3d43e3847d0f9d 0xe6c490820f0bb2) (w 0x3c006840f0de2 0x1eec07a8ada804b 0x210c40e8b15062a 0x1bc4009802510fe)) (q (w 0x662007c00f081e 0x189a012c7d3048e 0x1600680050796 0xe6c490806d0bb1) (w 0x3e3eb800f001a 0x144429810b10fd 0x2cc01a86148077 0x156402181090832)))) (q (q (q (w 0x245d480310d82 0x452018c0f30546 0x2144eb8559187a 0x1e405b85990172) (w 0xc0098031000e 0x12c3da403181e6 0x103c17881d90f8a 0x21ac4fa853a806b)) (q (w 0x149c01a885310f2 0x189c1518ba90642 0x18201ac05f0352 0x2c6c0c0811514c2) (w 0x1e405b80c31556 0x3cc0188035000e 0x341fb85b10026 0xc6001800f004e))) (q (q (w 0x1a40fd80810c41 0x1534079821501b2 0x84c20784cd0eea 0x9c00683f70026) (w 0xd60188003001e 0x6ec2ec80e51085 0x24841fb874d022e 0xec20786c30736)) (q (w 0x271c08380748077 0x3cc02f803b01ea 0x340098031006a 0x19a2018c00f004e) (w 0x7c13a87cf04f2 0x3c018806d01e6 0x1cc079400f8026 0x8641aa8018803f)))))))) (q (q (q (q (q (q (w 0x211c36e813b0aee 0x1e0c4218817108a 0x2ba018c4cd0eea 0x5644f580610d1a) (w 0x153c00e81bb057e 0x6201ac40f0d86 0x13bc24d8e5b069a 0x1ee43de8bed0cba)) (q (w 0xd40ec87bf0f5e 0x1e0c256878f0de2 0x1b2200cc40f099a 0xc400c87bb0972) (w 0x103c361861d0012 0x17c30b83f70d9e 0x75447d401981e6 0x16dc10c8397090a))) (q (q (w 0x15dc3d989d50a96 0x211442386dd0276 0x210c40b884d1082 0x1d7426687750f06) (w 0x1b640004031899e 0x76417f87af0be2 0x256a01dc40f0da6 0x181c01d85a7006a)) (q (w 0x17c00c80090062 0x7c006861701e6 0x4c367840f0de2 0xfdc001800f0b62) (w 0x68c0304019804e 0x15942e7819b0306 0x2db45998c650752 0xb5c4d3401f868e)))) (q (q (q (w 0x29c07740358632 0x35c400f8b6d0106 0xf5c01a83471666 0x2c00981090dfe) (w 0xe6c490800307ee 0x3cc0398009001a 0x3c01380190c2e 0xfc0cd85ce803f)) (q (w 0x854068819c806b 0x18341e4803500c2 0x149c05e8607057e 0x103c37883f7076a) (w 0x1cc30b84cd0eea 0x46404e403f81e6 0x6340b289eb1986 0x740dd895b0482))) (q (q (w 0x181c01d85f90b4e 0x26400f803f0062 0x17c039800d0012 0x1bc4361861701e6) (w 0x4c00c87d3081e 0x9c00783b50006 0x6a2001c00f0672 0x4c079805f0002)) (q (w 0x9c413c8277022e 0x3c001861701b2 0x132000c00f0672 0x1fba001c05b006e) (w 0x161c435800f80c6 0xc02c4019938e 0x23c01b80530182 0x211a001c0270002))))) (q (q (q (q (w 0x210c41e884107c2 0x2edc2be800e803b 0x271c010846508f2 0x14c1cd872f003a) (w 0x3c2007c0c1006e 0x1cbc3e986f9005a 0x9c001800f0736 0xdc02980c10026)) (q (w 0xcc13b40038002 0x2401b86270046 0xc000805b0082 0x8403f81048007) (w 0x2182004c39b0e5e 0x2457388790dea 0x9c001839b0e5e 0x401b80530182))) (q (q (w 0x53404780008007 0x6401540038006 0xdc02980c10fa6 0x2a2a000c0030002) (w 0xf0a001c87b035a 0x214c3dd89f500ca 0x1c4c49080fb0bb2 0x1834190800d0736)) (q (w 0x1f6c00983f70072 0xa8a004c001004e 0x212004c009001a 0x2400380f301f6) (w 0xa004c0010026 0xe6c02b832709ae 0xe3ed84ad0ec6 0xe400982130049)))) (q (q (q (w 0x3e000800d07ee 0x3ec00785d9005d 0x12b439a800d0006 0x4c01c80090fa6) (w 0xba001c001004e 0x943e983f700f6 0x4c00680010072 0x135c0058028801f)) (q (w 0x2640068025001e 0x243e9839b0006 0xe4009802707ee 0x21aa001c0050002) (w 0x3442989c700ba 0x9c07b87db0e2e 0x400187d301f6 0x271c2e180208007))) (q (q (w 0xe6c49080fb004e 0xdc02980c10002 0x18041d940038006 0xe6c490803d08f2) (w 0xafc05540059b26 0x21ec52781590036 0x1e3c002801110ee 0x248414289c7095a)) (q (w 0x1601c87db0736 0x1f7428780bb0f89 0x53a004c03d0e1a 0x5c002800919f2) (w 0x1e0c1cd8921138e 0x3401c87db099a 0xe400983f70d9e 0xce407b80fb004e)))))) (q (q (q (q (w 0x34a002c0010006 0x148438683d7128a 0x1f5c266878308ca 0x1f6c07b89c7000a) (w 0xc0138339001a 0x16e472d40058002 0x6ec0d68a190a42 0x24843ee8285002e)) (q (w 0x1e0c20786c30736 0x34aa004c9c7099a 0xd421980610aa2 0x1c01c8473015e) (w 0xc8451e87ca800f 0x1c38684a10a2e 0x1194290847907ae 0xe43ed84cd0f06))) (q (q (w 0x21dc4d88014800f 0x17c0048007103a 0x1407b89c701e6 0x1f6c367800d01f6) (w 0x4c19c802707ee 0x1600180010072 0x1401b85e5011d 0x543ee40058006)) (q (w 0x1f643e5850f0a2e 0x1f6c25687350f52 0x140c11540078072 0x119423c82471682) (w 0x2e07b8ae68013 0xfdc07d87d70012 0xe400280270026 0x1f52004c00d0002)))) (q (q (w 0x17c23f83d101d2 0x1c232823307ae 0x1f4c25687350402 0x3400487d70016) (w 0x185c009802701f6 0x60008003000a 0x30401b8053023d 0x600287d30002)) (q (w 0x3e43e3804508a5 0x4c00080fd0f9e 0xc07f80008007 0xce) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4019,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1223,Z2043,Z2969⟩,⟨⟨Z345,Z4153,Z345,Z345⟩,Z1407,Z2229,Z3327⟩,⟨(R u80 Z817 80),(R Z1627 u16 16),Z2456,Z3644⟩,⟨(R Z1071 u81 81),Z1881,(R u125 Z2731 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1248,Z2065,Z3087⟩,⟨(R u1 Z424 1),Z1447,(R Z2275 u76 76),Z3491⟩,⟨(R Z938 u17 17),Z1746,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3721⟩,⟨(R u82 Z1109 82),(R u34 Z1918 34),Z2782,Z3883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4069,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1299 18),(R Z2114 u97 97),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z618,Z1501,Z2329,Z3542⟩,⟨(R u18 Z972 18),Z1792,(R (R Z2646 u119 119) u123 123),Z3764⟩,⟨Z1158,(R Z1983 u55 55),(R Z2884 u55 55),Z3914⟩⟩,⟨⟨⟨Z304,Z4115,Z304,Z304⟩,Z1344,Z2166,(R u63 (R u62 Z3265 62) 63)⟩,⟨(R u79 Z660 79),Z1538,Z2362,Z3596⟩,⟨Z1037,(R u98 Z1836 98),Z2682,Z3813⟩,⟨Z1197,Z2018,(R (R Z2935 u59 59) u61 61),(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4025,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1228,Z2047,(R u62 Z2978 62)⟩,⟨⟨Z363,Z4158,Z363,Z363⟩,Z1421,(R Z2247 u12 12),Z3337⟩,⟨(R u80 (R Z829 u76 76) 80),(R Z1631 u16 16),(R Z2460 u16 16),Z3670⟩,⟨Z1076,Z1893,Z2736,Z3864⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4050,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1262,Z2076,(R Z3094 u59 59)⟩,⟨(R u65 Z441 65),(R Z1470 u61 61),(R Z2299 u61 61),Z3498⟩,⟨Z950,Z1765,Z2598,Z3735⟩,⟨(R u82 Z1120 82),(R u98 Z1937 98),(R (R Z2800 u114 114) u126 126),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4075,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1311,(R u34 Z2125 34),(R (R u125 Z3175 125) u126 126)⟩,⟨(R u79 Z645 79),(R u62 Z1507 62),Z2333,Z3560⟩,⟨(R u82 Z997 82),Z1799,Z2654,Z3784⟩,⟨(R (R Z1177 u95 95) u119 119),Z1991,Z2904,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4122,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1367 u59 59),(R Z2193 u59 59),(R u63 Z3269 63)⟩,⟨(R Z694 u16 16),(R Z1550 u126 126),(R Z2376 u126 126),Z3615⟩,⟨(R Z1044 u17 17),Z1850,(R Z2695 u114 114),Z3829⟩,⟨Z1201,Z2025,(R u125 Z2945 125),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4031,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1233,Z2056,Z2995⟩,⟨⟨(R u80 Z387 80),Z4163,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1429,Z2255,Z3417⟩,⟨(R u82 Z907 82),(R u80 Z1649 80),(R u80 Z2479 80),Z3684⟩,⟨(R u18 Z1087 18),(R Z1901 u97 97),Z2753,Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4056,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1273,Z2093,Z3117⟩,⟨(R Z455 u75 75),(R u125 Z1480 125),(R u125 Z2310 125),Z3521⟩,⟨Z961,Z1777,(R (R Z2620 u55 55) u59 59),Z3741⟩,⟨Z1135,(R u98 Z1948 98),Z2859,Z3902⟩⟩,⟨⟨⟨Z261,Z4104,Z261,Z261⟩,(R u82 Z1325 82),(R u98 Z2145 98),(R u62 (R Z3198 u61 61) 62)⟩,⟨Z650,(R u62 Z1515 62),(R u62 Z2341 62),Z3577⟩,⟨(R u82 Z1007 82),(R u34 Z1810 34),Z2665,Z3791⟩,⟨Z1182,(R (R Z2008 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4129,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2217 u111 111) u123 123),(R u63 Z3273 63)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u63 Z1562 63),(R u63 Z2385 63),Z3619⟩,⟨Z1052,Z1866,Z2700,Z3833⟩,⟨Z1211,Z2030,(R u125 Z2955 125),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4038,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1239,Z2061,(R (R Z3016 u114 114) u126 126)⟩,⟨Z406,(R Z1443 u76 76),(R Z2271 u76 76),Z3456⟩,⟨Z924,(R u98 Z1735 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3706⟩,⟨Z1100,(R u34 Z1910 34),(R u62 Z2762 62),Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4062,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1286 u81 81),Z2102,(R Z3121 u123 123)⟩,⟨(R (R Z506 u66 66) u76 76),(R u125 Z1492 125),Z2320,Z3536⟩,⟨(R Z966 u81 81),Z1781,(R (R Z2641 u119 119) u123 123),Z3760⟩,⟨(R Z1153 u55 55),Z1971,Z2878,Z3908⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4110,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1332 82),(R u98 Z2157 98),(R u63 Z3235 63)⟩,⟨(R u79 Z656 79),Z1527,(R u62 Z2349 62),Z3589⟩,⟨Z1023,(R u98 Z1826 98),Z2678,Z3800⟩,⟨Z1190,Z2013,Z2921,(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4136,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1394,Z2223,Z3319⟩,⟨(R u80 (R u79 Z807 79) 80),(R Z1574 u15 15),(R u63 Z2396 63),Z3635⟩,⟨Z1063,(R Z1874 u33 33),(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨Z1215,Z2039,(R Z2962 u123 123),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4022,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1224,Z2044,(R u62 Z2971 62)⟩,⟨⟨(R u79 Z346 79),Z4154,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1412,Z2231,Z3328⟩,⟨(R u80 Z818 80),Z1628,(R Z2457 u16 16),Z3651⟩,⟨(R Z1072 u81 81),Z1882,Z2733,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1251,Z2067,Z3091⟩,⟨(R u1 Z426 1),Z1458,Z2276,Z3493⟩,⟨(R Z940 u17 17),Z1754,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3722⟩,⟨(R u82 Z1113 82),(R u34 Z1922 34),Z2783,Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4070,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1302 18),(R Z2115 u97 97),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z628,Z1502,Z2330,Z3543⟩,⟨(R u18 Z981 18),(R Z1794 u97 97),Z2647,Z3765⟩,⟨Z1161,(R Z1984 u55 55),Z2897,Z3915⟩⟩,⟨⟨⟨Z307,Z4119,Z307,Z307⟩,(R Z1363 u59 59),Z2170,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z669,Z1540,Z2364,Z3606⟩,⟨Z1038,(R u98 Z1837 98),Z2690,Z3826⟩,⟨Z1198,Z2019,(R (R Z2938 u59 59) u61 61),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1229,Z2051,Z2981⟩,⟨⟨(R Z377 u16 16),Z4159,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1424,Z2250,Z3339⟩,⟨(R u18 Z891 18),(R Z1632 u16 16),(R Z2461 u16 16),Z3680⟩,⟨(R u18 Z1077 18),Z1894,(R u125 Z2744 125),Z3866⟩⟩,⟨⟨⟨Z194,Z4053,Z194,Z194⟩,Z1264,Z2077,(R Z3096 u59 59)⟩,⟨(R u65 Z449 65),(R Z1471 u61 61),(R Z2300 u61 61),Z3500⟩,⟨Z951,Z1766,(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨Z1126,(R u98 Z1938 98),(R (R Z2801 u114 114) u126 126),Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1316 82),(R u34 Z2128 34),(R u62 Z3194 62)⟩,⟨(R u79 Z646 79),(R u62 Z1509 62),(R u62 Z2335 62),Z3564⟩,⟨(R u82 Z998 82),(R u34 Z1800 34),Z2655,Z3786⟩,⟨(R (R Z1179 u95 95) u119 119),Z1997,(R (R Z2906 u119 119) u128 128),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨Z329,Z4124,Z329,Z329⟩,Z1369,(R Z2195 u59 59),(R u63 Z3270 63)⟩,⟨(R Z695 u16 16),(R Z1551 u126 126),(R Z2378 u126 126),Z3616⟩,⟨(R Z1046 u17 17),Z1852,(R Z2696 u114 114),Z3830⟩,⟨Z1202,Z2027,Z2946,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1234,Z2057,Z3007⟩,⟨⟨(R u80 Z388 80),Z4165,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1433,Z2257,Z3441⟩,⟨(R u82 Z910 82),(R (R Z1654 u95 95) u128 128),(R (R Z2482 u111 111) u128 128),Z3686⟩,⟨(R u18 Z1088 18),(R Z1903 u97 97),(R u62 Z2755 62),Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4059,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1274,Z2094,(R (R Z3118 u123 123) u128 128)⟩,⟨Z469,(R u125 Z1482 125),Z2311,Z3524⟩,⟨Z962,Z1778,Z2624,Z3756⟩,⟨Z1140,Z1955,Z2871,Z3903⟩⟩,⟨⟨⟨Z262,Z4105,Z262,Z262⟩,(R u82 Z1328 82),(R u98 Z2148 98),(R u62 (R Z3199 u61 61) 62)⟩,⟨Z651,(R u62 Z1516 62),(R u62 Z2343 62),Z3579⟩,⟨(R u82 Z1009 82),(R u34 Z1811 34),(R Z2670 u50 50),Z3792⟩,⟨Z1184,(R (R Z2009 u111 111) u119 119),(R Z2911 u128 128),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4130,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1391 u75 75) u123 123),(R (R (R Z2219 u75 75) u111 111) u123 123),(R u63 Z3274 63)⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u63 Z1566 63),(R u63 Z2388 63),Z3620⟩,⟨Z1053,Z1867,Z2706,Z3835⟩,⟨Z1212,Z2031,(R u125 Z2956 125),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1241,Z2062,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u1 Z415 1),(R Z1444 u76 76),(R Z2272 u76 76),Z3458⟩,⟨Z926,(R u98 Z1736 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3716⟩,⟨(R u82 Z1103 82),(R u34 Z1911 34),(R u62 Z2767 62),Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4063,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1288,Z2103,(R (R Z3122 u123 123) u128 128)⟩,⟨(R (R Z511 u66 66) u76 76),(R u125 Z1493 125),(R u125 Z2321 125),Z3538⟩,⟨(R Z967 u81 81),Z1789,(R (R Z2642 u119 119) u123 123),Z3761⟩,⟨(R Z1154 u55 55),(R Z1979 u55 55),(R Z2880 u55 55),Z3909⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4111,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1337,(R u98 Z2158 98),(R u63 Z3236 63)⟩,⟨(R u79 Z657 79),Z1528,Z2356,Z3591⟩,⟨Z1025,(R u98 Z1827 98),Z2679,Z3801⟩,⟨Z1191,Z2014,Z2922,(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨Z342,Z4137,Z342,Z342⟩,Z1395,Z2224,Z3321⟩,⟨(R u80 (R u79 Z811 79) 80),Z1606,(R u63 Z2399 63),Z3639⟩,⟨Z1064,(R Z1875 u33 33),(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨Z1216,Z2040,Z2965,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1226,Z2045,(R u62 Z2972 62)⟩,⟨⟨Z349,Z4155,Z349,Z349⟩,(R Z1415 u12 12),Z2235,Z3333⟩,⟨(R u80 Z819 80),(R Z1629 u16 16),(R Z2458 u16 16),Z3661⟩,⟨(R Z1074 u81 81),Z1887,(R u125 Z2734 125),Z3862⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4047,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1256 u17 17),Z2070,(R Z3092 u59 59)⟩,⟨(R u65 Z437 65),Z1464,Z2281,Z3495⟩,⟨(R Z941 u17 17),Z1763,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3726⟩,⟨(R u82 Z1114 82),(R u98 Z1932 98),Z2789,Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4073,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1303 18),Z2117,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R Z639 u15 15),Z1503,Z2331,Z3546⟩,⟨(R u18 Z983 18),(R Z1795 u97 97),Z2652,Z3773⟩,⟨Z1167,Z1985,Z2898,Z3916⟩⟩,⟨⟨⟨Z310,Z4120,Z310,Z310⟩,(R Z1364 u59 59),Z2179,(R u63 (R u62 Z3267 62) 63)⟩,⟨Z671,(R Z1548 u126 126),Z2368,Z3613⟩,⟨Z1039,(R u98 Z1839 98),Z2691,Z3827⟩,⟨Z1199,Z2020,(R u125 Z2943 125),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4029,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1231,Z2053,(R Z2989 u50 50)⟩,⟨⟨(R Z378 u16 16),Z4160,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1425,Z2252,Z3341⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u80 Z1644 80),(R u80 Z2474 80),Z3682⟩,⟨(R u18 Z1081 18),(R Z1899 u97 97),(R u125 Z2746 125),Z3868⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4054,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1265,(R Z2086 u33 33),Z3112⟩,⟨(R u65 Z450 65),(R Z1473 u61 61),(R Z2302 u61 61),Z3505⟩,⟨Z952,(R Z1768 u33 33),(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨Z1129,(R u98 Z1942 98),(R (R Z2804 u114 114) u126 126),Z3900⟩⟩,⟨⟨⟨Z244,Z4077,Z244,Z244⟩,(R u82 Z1319 82),(R u34 Z2132 34),(R u62 Z3195 62)⟩,⟨(R u79 Z647 79),(R u62 Z1510 62),(R u62 Z2337 62),Z3574⟩,⟨(R u82 Z999 82),(R u34 Z1801 34),Z2656,Z3787⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2005 u111 111) u119 119),(R (R Z2907 u119 119) u128 128),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4127,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1388 u75 75) u95 95),(R Z2196 u59 59),(R u63 Z3271 63)⟩,⟨(R u80 Z701 80),(R u63 Z1557 63),(R Z2379 u126 126),Z3617⟩,⟨(R Z1048 u17 17),Z1854,(R Z2697 u114 114),Z3831⟩,⟨Z1205,Z2028,Z2947,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2059,(R (R Z3012 u114 114) u126 126)⟩,⟨(R u80 Z399 80),Z1438,Z2261,Z3445⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1719 34),Z2488,Z3691⟩,⟨(R u18 Z1089 18),Z1905,Z2756,Z3876⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4060,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1277,Z2097,(R (R Z3119 u123 123) u128 128)⟩,⟨(R (R Z483 u2 2) u12 12),Z1490,(R u125 Z2312 125),Z3525⟩,⟨Z963,Z1779,Z2630,Z3758⟩,⟨(R Z1151 u55 55),Z1958,Z2872,Z3906⟩⟩,⟨⟨⟨Z281,Z4108,Z281,Z281⟩,(R u82 Z1329 82),(R u98 Z2151 98),(R u62 (R Z3200 u61 61) 62)⟩,⟨Z652,(R u62 Z1519 62),(R u62 Z2345 62),Z3582⟩,⟨(R u82 Z1010 82),(R u34 Z1813 34),(R Z2671 u50 50),Z3794⟩,⟨Z1185,(R (R Z2010 u111 111) u119 119),Z2912,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨Z336,Z4131,Z336,Z336⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3317⟩,⟨(R u80 (R u79 Z805 79) 80),(R u63 Z1568 63),(R u63 Z2390 63),Z3632⟩,⟨Z1057,Z1868,Z2710,Z3837⟩,⟨Z1213,Z2033,(R u125 Z2957 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1242,Z2063,Z3071⟩,⟨(R u1 Z417 1),(R Z1445 u76 76),(R Z2273 u76 76),Z3488⟩,⟨Z935,(R u98 Z1739 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3718⟩,⟨(R u82 Z1107 82),(R u34 Z1916 34),(R u62 Z2768 62),Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4067,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1290 18),Z2106,(R u127 (R u125 Z3161 125) 127)⟩,⟨Z528,(R Z1494 u95 95),(R u125 Z2322 125),Z3539⟩,⟨(R Z969 u81 81),Z1790,(R Z2644 u123 123),Z3762⟩,⟨(R Z1155 u55 55),(R Z1981 u55 55),(R Z2881 u55 55),Z3912⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4112,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1341,(R u98 Z2160 98),(R u63 Z3246 63)⟩,⟨(R u79 Z658 79),Z1532,Z2357,Z3594⟩,⟨Z1027,(R u98 Z1828 98),Z2680,Z3803⟩,⟨Z1192,Z2016,(R (R Z2933 u59 59) u61 61),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4138,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1399,Z2226,Z3324⟩,⟨(R u80 (R u79 Z812 79) 80),Z1607,Z2435,Z3641⟩,⟨Z1065,(R Z1877 u33 33),(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨Z1217,Z2041,(R u62 Z2966 62),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1227,Z2046,(R u62 Z2977 62)⟩,⟨⟨Z353,Z4156,Z353,Z353⟩,(R Z1418 u12 12),Z2240,Z3335⟩,⟨(R u80 Z823 80),(R Z1630 u16 16),(R Z2459 u16 16),Z3665⟩,⟨(R Z1075 u81 81),Z1892,(R u125 Z2735 125),Z3863⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4048,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R Z1259 u17 17),Z2074,(R Z3093 u59 59)⟩,⟨(R u65 Z440 65),(R Z1469 u61 61),(R Z2297 u61 61),Z3496⟩,⟨Z948,Z1764,Z2594,Z3733⟩,⟨(R u82 Z1115 82),(R u98 Z1936 98),Z2795,Z3886⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4074,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1308 18),(R u34 Z2122 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z640 u15 15),(R u62 Z1504 62),(R u62 Z2332 62),Z3553⟩,⟨(R u18 Z985 18),(R Z1796 u97 97),Z2653,Z3774⟩,⟨(R Z1176 u95 95),Z1988,Z2901,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨Z316,Z4121,Z316,Z316⟩,(R Z1366 u59 59),(R Z2191 u59 59),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z681,(R Z1549 u126 126),Z2370,Z3614⟩,⟨Z1043,(R u98 Z1841 98),(R Z2694 u114 114),Z3828⟩,⟨Z1200,Z2021,(R u125 Z2944 125),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4030,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1232,Z2054,Z2994⟩,⟨⟨(R u80 Z384 80),Z4162,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1427,Z2254,Z3397⟩,⟨(R u82 Z906 82),(R u80 Z1646 80),(R u80 Z2476 80),Z3683⟩,⟨(R u18 Z1083 18),(R Z1900 u97 97),(R Z2749 u119 119),Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4055,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1267,Z2091,Z3113⟩,⟨(R u65 Z452 65),Z1478,Z2309,Z3517⟩,⟨Z960,(R Z1769 u33 33),(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨Z1130,(R u98 Z1943 98),(R (R Z2805 u114 114) u126 126),Z3901⟩⟩,⟨⟨⟨Z247,Z4103,Z247,Z247⟩,(R u82 Z1323 82),(R u34 Z2134 34),(R u62 Z3197 62)⟩,⟨(R u79 Z648 79),(R u62 Z1513 62),(R u62 Z2339 62),Z3575⟩,⟨(R u82 Z1000 82),(R u34 Z1802 34),Z2664,Z3789⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2006 u111 111),(R (R Z2909 u119 119) u128 128),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨Z333,Z4128,Z333,Z333⟩,(R (R Z1389 u95 95) u123 123),Z2198,(R u63 Z3272 63)⟩,⟨Z722,(R u63 Z1560 63),(R Z2380 u126 126),Z3618⟩,⟨Z1051,Z1855,(R Z2699 u114 114),Z3832⟩,⟨Z1210,Z2029,Z2948,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4035,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1236,Z2060,(R (R Z3013 u114 114) u126 126)⟩,⟨Z402,(R Z1441 u76 76),Z2266,Z3447⟩,⟨Z917,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2499,Z3697⟩,⟨(R u18 Z1094 18),(R u34 Z1906 34),(R u62 Z2761 62),Z3878⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4061,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1285 u81 81),Z2100,(R (R Z3120 u123 123) u128 128)⟩,⟨Z491,(R u125 Z1491 125),(R u125 Z2319 125),Z3528⟩,⟨(R Z964 u81 81),Z1780,Z2636,Z3759⟩,⟨(R Z1152 u55 55),Z1959,Z2875,Z3907⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4109,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1331 82),(R u98 Z2154 98),(R u62 (R Z3201 u61 61) 62)⟩,⟨Z653,(R u62 Z1520 62),(R u62 Z2348 62),Z3587⟩,⟨(R u82 Z1011 82),(R u34 Z1814 34),(R Z2673 u50 50),Z3799⟩,⟨Z1187,Z2011,Z2920,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4135,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3318⟩,⟨(R u80 (R u79 Z806 79) 80),(R u63 Z1571 63),(R u63 Z2394 63),Z3633⟩,⟨Z1058,Z1872,Z2719,Z3848⟩,⟨Z1214,Z2034,Z2958,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1247,Z2064,Z3085⟩,⟨(R u1 Z423 1),(R Z1446 u76 76),(R Z2274 u76 76),Z3489⟩,⟨Z936,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2525,Z3719⟩,⟨(R u82 Z1108 82),(R u34 Z1917 34),(R Z2776 u50 50),Z3882⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4068,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1293 18),(R Z2111 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z532,Z1500,(R Z2324 u111 111),Z3540⟩,⟨(R u18 Z971 18),Z1791,(R (R Z2645 u119 119) u123 123),Z3763⟩,⟨Z1156,(R Z1982 u55 55),(R Z2883 u55 55),Z3913⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,Z1342,(R u98 Z2163 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u79 Z659 79),Z1534,Z2359,Z3595⟩,⟨Z1032,(R u98 Z1829 98),Z2681,Z3806⟩,⟨Z1196,Z2017,(R (R Z2934 u59 59) u61 61),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4139,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1401,Z2228,Z3325⟩,⟨(R u80 (R u79 Z813 79) 80),Z1617,Z2446,Z3642⟩,⟨(R Z1070 u81 81),Z1880,(R (R Z2726 u55 55) u61 61),Z3859⟩,⟨Z1218,Z2042,Z2968,Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
