import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115557171377) (lf 68727060930667) (lf 15435874362)) (node (lf 100615582834835) (lf 15906480331) (lf 1693419988130267192) (lf 100615582834835)) (node (lf 1876149) (lf 1540278906820018198) (lf 3408215) (lf 1876149)) (node (lf 133602945179827) (lf 14967038159) (lf 138548129792016) (lf 133602945179827))) (node (node (lf 900812294115631238) (lf 11953940565911115726914) (lf 16175194287) (lf 131955757547606)) (node (lf 7969822190145161560200) (lf 53331750412305) (lf 1711436585663037500) (lf 7969822190145161560200)) (node (lf 11342766217) (lf 123709622509781) (lf 3359079) (lf 11342766217)) (node (lf 9002857885867424759956) (lf 1013431976446263456) (lf 119857237147676) (lf 9002857885867424759956))) (node (node (lf 95117487743115) (lf 7896134315035445444742) (lf 1085498367919587504) (lf 136355146301546)) (node (lf 8117414157133615939732) (lf 8855446076609906966672) (lf 3350935) (lf 8117414157133615939732)) (node (lf 11879686315) (lf 121510733439179) (lf 3473779) (lf 11879686315)) (node (lf 94298575369917379513745432) (lf 2007269) (lf 827422) (lf 94298575369917379513745432))) (node (node (lf 10134659219) (lf 58829979639883) (lf 68727597867123) (lf 10134659219)) (node (lf 123708011454617) (lf 8929188018558074372242) (lf 3211569) (lf 123708011454617)) (node (lf 130853629149350) (lf 68725987057693) (lf 3506557) (lf 130853629149350)) (node (lf 68723570810909) (lf 136905372803241) (lf 16912769148) (lf 68723570810909)))) (node (node (node (lf 1204363) (lf 869298094524989600) (lf 62129722466349) (lf 16643981370)) (node (lf 118209782145159) (lf 15906480269) (lf 136905641238713) (lf 118209782145159)) (node (lf 100617059377319) (lf 122609976631447) (lf 3359067) (lf 100617059377319)) (node (lf 3825639475) (lf 1585320401323098144) (lf 10201022488) (lf 3825639475))) (node (node (lf 5033517067) (lf 1876169) (lf 16040911055) (lf 123159932829786)) (node (lf 120407060603019) (lf 62128917192721) (lf 139104664527037) (lf 120407060603019)) (node (lf 15637881001) (lf 136904298930391) (lf 3506535) (lf 15637881001)) (node (lf 101717107957911) (lf 106993846205060452603936802) (lf 286750) (lf 101717107957911))) (node (node (lf 5301739527) (lf 14564270279) (lf 64329148555347) (lf 138555109113976)) (node (lf 18144022470673) (lf 50033618231379) (lf 3383707) (lf 18144022470673)) (node (lf 15906250925) (lf 999920078253867162) (lf 3424633) (lf 15906250925)) (node (lf 106115288719529) (lf 1612345848116068390) (lf 16107044894) (lf 106115288719529))) (node (node (lf 14161207443) (lf 129207314784459) (lf 139104933028083) (lf 14161207443)) (node (lf 352291) (lf 14832804051) (lf 3178821) (lf 352291)) (node (lf 91880723694654925561987088) (lf 123709890977997) (lf 9663922192) (lf 91880723694654925561987088)) (node (lf 106115557073053) (lf 9150666052578913616040) (lf 123156980039726) (lf 106115557073053)))) (node (node (node (lf 1597587) (lf 106115221553312) (lf 139104396091565) (lf 15705071722)) (node (lf 84628054252200188107210772) (lf 114912858300615) (lf 136905573990584) (lf 84628054252200188107210772)) (node (lf 8486285992611741450374) (lf 999917878962077846) (lf 3375457) (lf 8486285992611741450374)) (node (lf 12685058227) (lf 123710025179297) (lf 123155503644696) (lf 12685058227))) (node (node (lf 11476885643) (lf 56630151028807) (lf 1657386792527921232) (lf 126458870415456)) (node (lf 1286173) (lf 132505178595473) (lf 139104597278908) (lf 1286173)) (node (lf 58827026571307) (lf 136904298930377) (lf 3244397) (lf 58827026571307)) (node (lf 101167352135846) (lf 8929260084949279064226) (lf 475166) (lf 101167352135846))) (node (node (lf 5301985311) (lf 15638077641) (lf 1666395090623021106) (lf 5301985311)) (node (lf 53328528777241) (lf 50033618214931) (lf 3178789) (lf 53328528777241)) (node (lf 1433647) (lf 53332555817037) (lf 3539321) (lf 1433647)) (node (lf 106115288703129) (lf 1071983720075411622) (lf 11678277678) (lf 106115288703129))) (node (node (lf 29139004497941) (lf 129206509461643) (lf 139104933028053) (lf 29139004497941)) (node (lf 1466531) (lf 16443449557) (lf 3162443) (lf 1466531)) (node (lf 106114751783057) (lf 123709890928797) (lf 13087408144) (lf 106114751783057)) (node (lf 532539) (lf 129207851638955) (lf 548922) (lf 532539)))) (node (node (node (lf 11208417415) (lf 1630403) (lf 9298240007367613317292) (lf 131955220676686)) (node (lf 119307817394327) (lf 1071978771065200838) (lf 2072701) (lf 119307817394327)) (node (lf 3825541159) (lf 53332287348761) (lf 3490145) (lf 3825541159)) (node (lf 16443187381) (lf 123709622460577) (lf 10940022812) (lf 16443187381))) (node (node (lf 15944059559947) (lf 56630687883271) (lf 132507192074449) (lf 136354475212896)) (node (lf 85837127663781805736230924) (lf 132506252353737) (lf 1949918) (lf 85837127663781805736230924)) (node (lf 129204361732267) (lf 1558296054712647754) (lf 3457393) (lf 129204361732267)) (node (lf 100617260679318) (lf 893029) (lf 13825064990) (lf 100617260679318))) (node (node (lf 44533509398537) (lf 15638012041) (lf 134156727763122) (lf 44533509398537)) (node (lf 106113677893777) (lf 133605092925651) (lf 3326245) (lf 106113677893777)) (node (lf 96768768688294) (lf 51133398229021) (lf 3391869) (lf 96768768688294)) (node (lf 33539064487979) (lf 66528037642281) (lf 15033720928) (lf 33539064487979))) (node (node (lf 1237015) (lf 7315497035) (lf 9298262528114529304756) (lf 1237015)) (node (lf 1417385) (lf 1761367) (lf 3408207) (lf 1417385)) (node (lf 106114751733905) (lf 15101321431) (lf 15369109520) (lf 106114751733905)) (node (lf 483359) (lf 1071986469458493610) (lf 14630469690) (lf 483359))))) (node (node (node (node (lf 1138823) (lf 106115557171361) (lf 62129722712109) (lf 15704342586)) (node (lf 100615582834823) (lf 14832771277) (lf 1693419988130136120) (lf 100615582834823)) (node (lf 1026919682631073954) (lf 119311441748119) (lf 3424599) (lf 1026919682631073954)) (node (lf 133602945163411) (lf 1008928926708973774) (lf 85772107743256) (lf 133602945163411))) (node (node (lf 900812294652502150) (lf 1679555) (lf 16040943847) (lf 133055269191766)) (node (lf 1269787) (lf 62127843434513) (lf 1711436585662906428) (lf 1269787)) (node (lf 15637749927) (lf 136903762043093) (lf 3408231) (lf 15637749927)) (node (lf 1499191) (lf 1013430876934635680) (lf 123155772080156) (lf 1499191))) (node (node (lf 112711552835723) (lf 8486430125394151096454) (lf 1085498367919390896) (lf 133057014022256)) (node (lf 8117414155484147122316) (lf 8855446076609906933904) (lf 3482023) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 121510733439131) (lf 3252619) (lf 12684992683)) (node (lf 106115288719541) (lf 1892455) (lf 1875998) (lf 106115288719541))) (node (node (lf 12013707411) (lf 50033081278475) (lf 66528306159701) (lf 12013707411)) (node (lf 123708011454609) (lf 8929206032956583854226) (lf 3211577) (lf 123708011454609)) (node (lf 1450033) (lf 68725718556701) (lf 3539325) (lf 1450033)) (node (lf 68723570745373) (lf 9150666052579048063144) (lf 11677417518) (lf 68723570745373)))) (node (node (node (lf 1335435) (lf 106115490054320) (lf 110016382146554406048989228) (lf 16912449594)) (node (lf 963853893275631750) (lf 8707854109071898132620) (lf 136904835801273) (lf 963853893275631750)) (node (lf 127005875314855) (lf 999917878962176198) (lf 3391835) (lf 127005875314855)) (node (lf 4094074931) (lf 1585320401323032608) (lf 13087473688) (lf 4094074931))) (node (node (lf 10403029131) (lf 1745101) (lf 16040911023) (lf 133055537627226)) (node (lf 85772310036618) (lf 123709085573325) (lf 139104664395965) (lf 85772310036618)) (node (lf 15637749897) (lf 136903762043081) (lf 3539303) (lf 15637749897)) (node (lf 101717107859607) (lf 106994141370980030466244642) (lf 1335326) (lf 101717107859607))) (node (node (lf 3154370577) (lf 15638012103) (lf 1666395641519816786) (lf 3154370577)) (node (lf 53328528793629) (lf 63227757764691) (lf 3293461) (lf 53328528793629)) (node (lf 12684992653) (lf 999920078253801626) (lf 3449251) (lf 12684992653)) (node (lf 106115288719513) (lf 1612345298024710182) (lf 16241279006) (lf 106115288719513))) (node (node (lf 12013756563) (lf 120410282221707) (lf 136905641320661) (lf 12013756563)) (node (lf 811043) (lf 16443416787) (lf 3195205) (lf 811043)) (node (lf 106114751783085) (lf 139103322218715) (lf 10939924496) (lf 106114751783085)) (node (lf 139101174472877) (lf 1630362445917470794) (lf 15369355310) (lf 139101174472877)))) (node (node (node (lf 873787397950750854) (lf 614467) (lf 9298240007368016167084) (lf 16107724912)) (node (lf 84628054252200188107210760) (lf 8781650092566125297862) (lf 1121530463204868280) (lf 84628054252200188107210760)) (node (lf 8486322021408760414342) (lf 999917328870719638) (lf 3408225) (lf 8486322021408760414342)) (node (lf 12148170901) (lf 123710025113761) (lf 15369175064) (lf 12148170901))) (node (node (lf 13624369291) (lf 56630687899719) (lf 1657386792527921200) (lf 128657893703776)) (node (lf 85835946946058649289785356) (lf 132506252353741) (lf 139104060407996) (lf 85835946946058649289785356)) (node (lf 58827026554891) (lf 136904298930329) (lf 3375473) (lf 58827026554891)) (node (lf 101167352135830) (lf 8929278099347788546210) (lf 12885426206) (lf 101167352135830))) (node (node (lf 1187857) (lf 14027399305) (lf 134706483585203) (lf 1187857)) (node (lf 53328528777233) (lf 63227757748243) (lf 3195173) (lf 53328528777233)) (node (lf 97318524510375) (lf 68725987057755) (lf 3187075) (lf 97318524510375)) (node (lf 136902151184565) (lf 1908841) (lf 475171) (lf 136902151184565))) (node (node (lf 10182981059645553156114) (lf 129207314768011) (lf 139104933028021) (lf 10182981059645553156114)) (node (lf 1859747) (lf 16443482325) (lf 3244363) (lf 1859747)) (node (lf 132504104607919) (lf 139103322218701) (lf 113259361976336) (lf 132504104607919)) (node (lf 532511) (lf 1071986469458690250) (lf 1597498) (lf 532511)))) (node (node (node (lf 13355901063) (lf 1663171) (lf 16175194347) (lf 123159664394326)) (node (lf 6789122479188201341064) (lf 1071978770998051014) (lf 68727329366077) (lf 6789122479188201341064)) (node (lf 3825606697) (lf 66526426882073) (lf 3514795) (lf 3825606697)) (node (lf 12685058197) (lf 1013431976714764496) (lf 10469457948) (lf 12685058197))) (node (node (lf 24740957921293) (lf 118211393167559) (lf 132507057856721) (lf 138553498501216)) (node (lf 103914654638235) (lf 123709085524113) (lf 3162371) (lf 103914654638235)) (node (lf 129204361715851) (lf 1558296054712647706) (lf 3506545) (lf 129204361715851)) (node (lf 1515577) (lf 1876195) (lf 14362001438) (lf 1515577))) (node (node (lf 936845489248239752) (lf 1663051) (lf 1099011914909499570) (lf 936845489248239752)) (node (lf 123705863938193) (lf 133605361377491) (lf 3211559) (lf 123705863938193)) (node (lf 1071953480082866342) (lf 68725718605853) (lf 3416479) (lf 1071953480082866342)) (node (lf 11584825526706189451290) (lf 136905372803303) (lf 15704809578) (lf 11584825526706189451290))) (node (node (lf 47830433718291) (lf 100344827939109294114947084) (lf 9298276040562678857908) (lf 47830433718291)) (node (lf 1482921) (lf 1540279456911474758) (lf 3440975) (lf 1482921)) (node (lf 132504104607913) (lf 15101321423) (lf 131951059927056) (lf 132504104607913)) (node (lf 450591) (lf 1062978719843958954) (lf 15033172026) (lf 450591))))) (node (node (node (node (lf 1204359) (lf 106115557105825) (lf 68727060930637) (lf 16107044922)) (node (lf 118209782161559) (lf 15906513101) (lf 1693419987324829752) (lf 118209782161559)) (node (lf 1368103) (lf 122610110881943) (lf 3473751) (lf 1368103)) (node (lf 1089970077883973778) (lf 1843297) (lf 10200793112) (lf 1089970077883973778))) (node (node (lf 1138699) (lf 1679561) (lf 16040943823) (lf 136353804124246)) (node (lf 50029859676187) (lf 62127843418129) (lf 1711436585126035516) (lf 50029859676187)) (node (lf 12416589993) (lf 119311441764505) (lf 3424615) (lf 12416589993)) (node (lf 30239992635415) (lf 1859683) (lf 136349911810076) (lf 30239992635415))) (node (node (lf 95118293082253) (lf 5973352521) (lf 1085498367650955440) (lf 136355548954736)) (node (lf 253975) (lf 8855446076609772716176) (lf 3514795) (lf 253975)) (node (lf 15906218155) (lf 999920078253867210) (lf 3375481) (lf 15906218155)) (node (lf 101717107974297) (lf 1612345848116297798) (lf 15435874334) (lf 101717107974297))) (node (node (lf 10403111059) (lf 99740291179273090748661770) (lf 68727597867093) (lf 10403111059)) (node (lf 1008894837687255184) (lf 5704933397) (lf 3522875) (lf 1008894837687255184)) (node (lf 62125695672337) (lf 68725718491165) (lf 3383707) (lf 62125695672337)) (node (lf 106115557138589) (lf 8855486620552901755048) (lf 13087653934) (lf 106115557138589)))) (node (node (node (lf 1597579) (lf 106115490054304) (lf 132507057873101) (lf 15033983072)) (node (lf 1253401) (lf 1695823) (lf 136905574121688) (lf 1253401)) (node (lf 100617059360903) (lf 999917878962176150) (lf 3539291) (lf 100617059360903)) (node (lf 7852204085) (lf 1585320401054597152) (lf 117657945423896) (lf 7852204085))) (node (node (lf 11476770955) (lf 1026937276964864194) (lf 16040714415) (lf 136354072559706)) (node (lf 119857237680274) (lf 123709085573321) (lf 139104597410012) (lf 119857237680274)) (node (lf 8560118009301034123400) (lf 119311441666201) (lf 3359083) (lf 8560118009301034123400)) (node (lf 100617327796375) (lf 133606435250403) (lf 11677319198) (lf 100617327796375))) (node (node (lf 5301854225) (lf 13490512009) (lf 1666395641519816754) (lf 5301854225)) (node (lf 53328528793625) (lf 63228026200147) (lf 3522841) (lf 53328528793625)) (node (lf 15906349229) (lf 999919527894007962) (lf 3473785) (lf 15906349229)) (node (lf 136902151184567) (lf 1071984270166999206) (lf 16643981342) (lf 136902151184567))) (node (node (lf 14161240211) (lf 129206375243915) (lf 136905641320629) (lf 14161240211)) (node (lf 1368227) (lf 14295916693) (lf 3293509) (lf 1368227)) (node (lf 132503030849709) (lf 139103053766861) (lf 95667175669776) (lf 132503030849709)) (node (lf 139101174472861) (lf 1630362445917470762) (lf 12214288438) (lf 139101174472861)))) (node (node (node (lf 581639) (lf 680003) (lf 8855504637150434525356) (lf 16644595832)) (node (lf 88520954929301) (lf 999913480378728646) (lf 136904768684216) (lf 88520954929301)) (node (lf 1384489) (lf 1777753) (lf 3440993) (lf 1384489)) (node (lf 16443154611) (lf 123709890961569) (lf 136349643374616) (lf 16443154611))) (node (node (lf 13624500363) (lf 56630687948871) (lf 1657386792527724592) (lf 131956428636256)) (node (lf 85837127663781805736280084) (lf 123709085556881) (lf 1139544861982818492) (lf 85837127663781805736280084)) (node (lf 90067113590792198824411146) (lf 8265118743802991411352) (lf 3408241) (lf 90067113590792198824411146)) (node (lf 828762948696850582) (lf 827491) (lf 548894) (lf 828762948696850582))) (node (node (lf 3288473613) (lf 15638143177) (lf 134156727894226) (lf 3288473613)) (node (lf 53328528744465) (lf 63228026183699) (lf 3227941) (lf 53328528744465)) (node (lf 131403519221927) (lf 53332555816989) (lf 3219847) (lf 131403519221927)) (node (lf 106115288604825) (lf 66528037642343) (lf 1335354) (lf 106115288604825))) (node (node (lf 99516339658901) (lf 8043708269824413548682) (lf 136905641074869) (lf 99516339658901)) (node (lf 10773348927599370633250) (lf 16443416725) (lf 3490125) (lf 10773348927599370633250)) (node (lf 106114751766673) (lf 9298154428528259072156) (lf 117657408552976) (lf 106114751766673)) (node (lf 483383) (lf 1071986469458690218) (lf 13825065018) (lf 483383)))) (node (node (node (lf 22541666230281) (lf 1728707) (lf 16175194343) (lf 126458199326806)) (node (lf 7969822190145161576596) (lf 1712209) (lf 68727329235005) (lf 7969822190145161576596)) (node (lf 7046897705) (lf 66526963769369) (lf 3539297) (lf 7046897705)) (node (lf 16443220149) (lf 1013431976714764448) (lf 13087506460) (lf 16443220149))) (node (node (lf 42333143965709) (lf 113812943986823) (lf 132507057660081) (lf 16108003440)) (node (lf 121506840682645) (lf 132506252353681) (lf 3187075) (lf 121506840682645)) (node (lf 1053936882281627786) (lf 1558296054712582170) (lf 3359091) (lf 1053936882281627786)) (node (lf 66524279119897) (lf 1908965) (lf 14630469662) (lf 66524279119897))) (node (node (lf 936845490254913676) (lf 50033081294923) (lf 133605831098546) (lf 936845490254913676)) (node (lf 123708011454621) (lf 120410953375891) (lf 3162411) (lf 123708011454621)) (node (lf 130853696299178) (lf 68725987057749) (lf 3441021) (lf 130853696299178)) (node (lf 1548349) (lf 136904835915977) (lf 16107462768) (lf 1548349))) (node (node (lf 47830836387863) (lf 14027432139) (lf 2039929) (lf 47830836387863)) (node (lf 1482925) (lf 1540279456911474710) (lf 3490127) (lf 1482925)) (node (lf 1466419) (lf 14967070935) (lf 133050571571216) (lf 1466419)) (node (lf 385055) (lf 1071985919098699946) (lf 827450) (lf 385055))))) (node (node (node (node (lf 1335431) (lf 106115288670369) (lf 68727060930605) (lf 16241279034)) (node (lf 118209782145171) (lf 15906611405) (lf 136905641238745) (lf 118209782145171)) (node (lf 88858040197222780681601030) (lf 119311441649815) (lf 3490135) (lf 88858040197222780681601030)) (node (lf 1482805) (lf 1585320401323098192) (lf 10939990040) (lf 1482805))) (node (node (lf 614411) (lf 1745097) (lf 16040943791) (lf 138552827412566)) (node (lf 50031738724379) (lf 62127843385361) (lf 139104664527069) (lf 50031738724379)) (node (lf 15637815465) (lf 123709622509769) (lf 3457383) (lf 15637815465)) (node (lf 101717107957927) (lf 63229100089443) (lf 138548935098396) (lf 101717107957927))) (node (node (lf 918828891648401546) (lf 14027399367) (lf 1085497268139327664) (lf 138554572243056)) (node (lf 1318945) (lf 1728595) (lf 3547567) (lf 1318945)) (node (lf 12685025453) (lf 8191345281055680184474) (lf 3408249) (lf 12685025453)) (node (lf 136901614297269) (lf 1612345848116297766) (lf 15704342558) (lf 136901614297269))) (node (node (lf 12013723795) (lf 113813212455051) (lf 68727597867061) (lf 12013723795)) (node (lf 319523) (lf 14564368595) (lf 3547567) (lf 319523)) (node (lf 62125695639569) (lf 123709890978005) (lf 85771570872336) (lf 62125695639569)) (node (lf 139101174472885) (lf 9150634525732254580904) (lf 113261375242286) (lf 139101174472885)))) (node (node (node (lf 1335443) (lf 106115489988768) (lf 132507057873069) (lf 1876163)) (node (lf 31337759301653) (lf 1504246261309063238) (lf 136905574121656) (lf 31337759301653)) (node (lf 127005875364007) (lf 972895731106496662) (lf 3318163) (lf 127005875364007)) (node (lf 12416622771) (lf 123710025212065) (lf 119856968712216) (lf 12416622771))) (node (node (lf 13624254603) (lf 1630279) (lf 1974385) (lf 138553095848026)) (node (lf 119857237680266) (lf 132506252353743) (lf 139104597409980) (lf 119857237680266)) (node (lf 1400875) (lf 136904298930389) (lf 3391851) (lf 1400875)) (node (lf 828762948696850582) (lf 8634112179769926238370) (lf 12214255646) (lf 828762948696850582))) (node (node (lf 5301985297) (lf 14564335817) (lf 1666395641519685682) (lf 5301985297)) (node (lf 53328528793617) (lf 63228026216531) (lf 3522845) (lf 53328528793617)) (node (lf 8707709976289488486540) (lf 1810525) (lf 3506553) (lf 8707709976289488486540)) (node (lf 136901614297257) (lf 1071984270166769830) (lf 16912449566) (lf 136901614297257))) (node (node (lf 14161436819) (lf 129207314800843) (lf 139104664576181) (lf 14161436819)) (node (lf 1400995) (lf 14832836821) (lf 3342661) (lf 1400995)) (node (lf 106114751783081) (lf 139103322218709) (lf 9664151568) (lf 106114751783081)) (node (lf 1135011022027194524) (lf 130307900334251) (lf 12885426234) (lf 1135011022027194524)))) (node (node (node (lf 11208302727) (lf 811075) (lf 9298226494919463764140) (lf 16913031292)) (node (lf 88520954929289) (lf 1071971074416656582) (lf 1121530463204868280) (lf 88520954929289)) (node (lf 3288670247) (lf 66526963769431) (lf 3473761) (lf 3288670247)) (node (lf 12685090997) (lf 123709890896033) (lf 10469228572) (lf 12685090997))) (node (node (lf 909820593553113227) (lf 56630151012359) (lf 1657386792259289136) (lf 133055940280416)) (node (lf 85837127663781805736280076) (lf 132505178579089) (lf 1958111) (lf 85837127663781805736280076)) (node (lf 96218878664843) (lf 1794139) (lf 3441009) (lf 96218878664843)) (node (lf 101167352037526) (lf 860261) (lf 1597470) (lf 101167352037526))) (node (node (lf 44533509398541) (lf 14564270217) (lf 134156727894194) (lf 44533509398541)) (node (lf 106113677893785) (lf 120410953392339) (lf 3309861) (lf 106113677893785)) (node (lf 131403384971431) (lf 51133398294557) (lf 3375485) (lf 131403384971431)) (node (lf 136902151184537) (lf 66528037642313) (lf 1597603) (lf 136902151184537))) (node (node (lf 954862087519248530) (lf 8634004080183119200394) (lf 9150688575524852891828) (lf 954862087519248530)) (node (lf 1482915) (lf 9003002018649834406036) (lf 3359055) (lf 1482915)) (node (lf 132504104607917) (lf 15101321435) (lf 123154966773776) (lf 132504104607917)) (node (lf 483375) (lf 8781713157805590528170) (lf 14362001466) (lf 483375)))) (node (node (node (lf 110512261243017) (lf 1859779) (lf 16175194319) (lf 128657222615126)) (node (lf 7969822186296669536392) (lf 62128917192783) (lf 1711436585663037532) (lf 7969822186296669536392)) (node (lf 11879653543) (lf 66526426767385) (lf 3162467) (lf 11879653543)) (node (lf 16443154581) (lf 1013431976714698912) (lf 117658213859356) (lf 16443154581))) (node (node (lf 42334217707533) (lf 127008023060679) (lf 132506789224625) (lf 16644874360)) (node (lf 121508719763613) (lf 8855378520966094717072) (lf 3293443) (lf 121508719763613)) (node (lf 1417261) (lf 1558295504352788506) (lf 3391859) (lf 1417261)) (node (lf 66524279021593) (lf 1941733) (lf 15033171998) (lf 66524279021593))) (node (node (lf 1204243) (lf 58829979623499) (lf 2007157) (lf 1204243)) (node (lf 106113677861009) (lf 8043744303020015894674) (lf 3309867) (lf 106113677861009)) (node (lf 130853696299174) (lf 68725987057741) (lf 3473789) (lf 130853696299174)) (node (lf 68723570860061) (lf 136904835915945) (lf 16644333688) (lf 68723570860061))) (node (node (lf 47830433718279) (lf 14832738507) (lf 1693419988130267224) (lf 47830433718279)) (node (lf 1876141) (lf 1540279456911376406) (lf 3359063) (lf 1876141)) (node (lf 100617462112403) (lf 14967070927) (lf 136349106503696) (lf 100617462112403)) (node (lf 1581121) (lf 1941613) (lf 1876026) (lf 1581121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b2325c2db0615 0x1594290464d849e 0x19462a585488c9f 0x194e2a4854b0a6d) (w 0xcb41164655886e 0x15242a58514865b 0x11fa32bc38d0a93 0x193c2a2465987aa)) (q (w 0x197615485688cb7 0x3d4276850f09ad 0x130c293465f8442 0x198613783448a4f) (w 0x14ca13ec27d0c99 0xa2c11646638aca 0x195632a86588ccb 0x199e041810d036d))) (q (q (w 0x19a615480d50719 0x10c4290c6630a41 0x10041ea83c90cc7 0x121432984328cd7) (w 0x572336c40107aa 0x156c289466f82da 0x19ce1c586718ab2 0x173a33ac4c90aad)) (q (w 0x14620f6c5b303da 0xccc24b46778a36 0xef41e0863f03ae 0x5ee0bd821083af) (w 0x16c224bc51b09f9 0x159428444fd83ea 0x155a33cc5110a13 0x185c009467b8a12)))) (q (q (q (w 0x183400945e18bc2 0x175400945d98bb2 0x51c0f745d58be6 0x8b2306c20d0422) (w 0xcb21b9c37306de 0x43c0ad4325864a 0x185e21684b8865b 0x2b605780090159)) (q (w 0x140a057c2ab0459 0x159427f45038a96 0xbfc33ec54509ff 0x7e42d9467f8906) (w 0x4dc0ae468183e2 0x1a160b5820e8d07 0x13fc288468783d6 0x15662ad85588d13))) (q (q (w 0x131626285190715 0x882345c16b0205 0x130426c468d89d2 0x11a424844c181ea) (w 0x1a3e1bc84b889b3 0xc4a345c16f0d15 0x82a348c219043a 0x11a422b469382e6)) (q (w 0xeb61d683f48d2b 0x57a34bc37b0971 0x159427b4699821e 0x142e2ad850a89ef) (w 0x149c282469b8a02 0x40a34ec2ff0792 0x124424a819d024e 0x3c40d8469f828e))))) (q (q (q (q (w 0x75c34f86a181da 0x834108847d0666 0x6c20ebc1cb01c2 0x1a2c0aa83338322) (w 0x2b401b469f8d42 0x16b40fc85e2806f 0x7f40fb85b08bc7 0x13ea351c5e303fb)) (q (w 0xccc34546a58a96 0xf3a345c6a1021e 0x5821e7c10f0856 0x87c1e846a1821e) (w 0xf541e446a78432 0x1aae2e285c90d53 0xf543558521086d 0x4a355c5c50b92))) (q (q (w 0x171a2e8c5d10bca 0x1da2f2c5cb074e 0x1aac2e640778326 0x44607681108d57) (w 0x110c220825107cd 0x4240b7815e8d5b 0xef41e0848e8d5f 0x130e26185388d63)) (q (w 0x168c31d835b0c51 0x50c0a683f88a73 0xefc14284188c53 0x89c11582c48d67) (w 0x14b62b2852c858b 0x159429e46b58a8a 0x14f235bc5330acb 0x151424246758cea)))) (q (q (q (w 0x105e1df84168d73 0x12ea35dc5590a8d 0x426886bd8aa6 0x4c409986bf81ea) (w 0x4ce23085cc8263 0x151229fc55b0a7d 0x1132360c44d0aca 0x82264c4c90a7a)) (q (w 0x4cc2e7453d84ae 0x12f425d80008267 0x12f62ac85348977 0x13920a0c1410279) (w 0x118425144c7898e 0x3cc1dd83b089cb 0xc401983fc8763 0x1b1622f84ac8d87))) (q (q (w 0x1b12363c1730b91 0x572362c44b07fe 0x11da364c143028e 0x11de25984ad033a) (w 0x12ba297c55b0a5d 0x10522adc3ff08be 0x154c278443d887a 0x934125812c89e3)) (q (w 0x1b2e20084a4825b 0x10d2366c2db0699 0x152c29246cf8802 0xc841b3839a8a97) (w 0x1b4e177822c8da3 0x8b236ac3950689 0x8b236bc321064e 0x66423c43318662)))))) (q (q (q (q (q (w 0x120a36cc48d092a 0x50c0ac46db8636 0x1b1636283ea8dbb 0x1234248812907c9) (w 0x123609d81608253 0x4a057c2ad015d 0x83a156c58b0b0e 0x13a22c3c211032e)) (q (w 0x13a611080010d7a 0x162e2158427075d 0xe7235ec2b90459 0x129236fc3a10506) (w 0xeec1d746e186b6 0x9061248240875f 0x14ea371c2a90719 0xdac25846e58a36))) (q (q (w 0xeb621183ac8dcf 0x1ba61a6827f0691 0x24a375c17f0365 0x13a200ec01d037e) (w 0xafa12ec25d04c6 0x89c1cd839d01b6 0x10041f540db8456 0xbfc344838c84c7)) (q (w 0x1bb606b820c857f 0xb2616882c909d1 0x1af2198c32f0661 0x29419e42b38566) (w 0xa141fb46bd84c2 0x1bbe127827d045a 0xf5418e86570909 0x1b9637285188caf)))) (q (q (q (w 0x12e2277c4ef0441 0x198c1e246f1884a 0x148629083c48de7 0x10c2283c51b0a0d) (w 0x6c18646f5853a 0x6ec10846f78616 0x146c2b084a48df3 0x90c18545198a32)) (q (w 0x73c24a46fb8dee 0x1bf6194839a839f 0x6c40d980190221 0x19e633c838a8dff) (w 0x6ca20dc41b0971 0x108c25c470180d2 0x10c425e849e8847 0x1c16063838c8e07))) (q (q (w 0xf92383c4690959 0x1c2e24a87098246 0x1c36236818108b1 0x1c3e17f8689070d) (w 0x11fa276c4ed0441 0xca437d47118a92 0xfcc01a82748e27 0x1a94292427587ea)) (q (w 0x1a9611a828e8a4b 0x6c238ac105078d 0x124238bc1b30032 0x87c1d84719839a) (w 0x18e03180768763 0x61203bc0f3075d 0x87416f418581e2 0xebe1e0847885bf))))) (q (q (q (q (w 0xb8a1d9c0f30765 0x3bc09e42e3843a 0xb8610e82e0827b 0x90a089c0ed0225) (w 0xf0423d42438432 0x10561df841488f3 0x9f213bc21b04ed 0xef41f1427d8436)) (q (w 0xf961de83e487c7 0x10621f4c3bd07d1 0xefc2094419877e 0xf9e1de83e68827) (w 0x50223dc37d0d99 0x3cc2c5414181de 0x86610c82408b17 0x992120c3790df9))) (q (q (w 0x39c08342658426 0x41e1dc840a81cf 0xea209ac0e90269 0x3ac1d543a981d6) (w 0xeae1df843c81d7 0x1b42205c37f0cc1 0x804345443d86f2 0x36e1b880da8cc3)) (q (w 0x972098c0e90261 0x85416442138426 0x625f8000842b 0x3d212ec4d101e9) (w 0x135407a42c989a6 0x3d626b80f486e3 0x9ea110c4eb0441 0x133213dc51b09ea)))) (q (q (q (w 0x139c26744bf89ce 0x133e2a9851e899b 0xb22268c55309b9 0x155411042c98aaa) (w 0xdc62a183708443 0x2265c50f0995 0x143c27640018a1e 0x3b6076801289a7)) (q (w 0x4a07bc0f70025 0x3bc00940f381e6 0x3c6078801281df 0x4a26ac5ab0025) (w 0x166400944d78bba 0x139e2ef801289bb 0x4a275c5db0025 0x1c08140138ad6))) (q (q (w 0x2e0058102800f 0x40a007c00f0205 0x85c1d441038bae 0x3ae10b80ea8753) (w 0x3aa10bc3b50751 0x87c03b40eb876a 0xea61dd83b280ef 0x3ca1d9c3bb0b15)) (q (w 0x183c08140f3843e 0xeae14283aa8207 0x13521dac4270919 0x184c26b448d8b6e) (w 0x135e2ce84dc89ab 0x13aa26ec61509cd 0x15c400944e78c22 0x13ae100869e8027))))))) (q (q (q (q (q (q (w 0x3c2276c2610d49 0x179a27ac00b000e 0x10a425c450f809a 0x146e20e84b88853) (w 0x129428fc67b0679 0x150e0ef835b014e 0x1af22a9c1e9041d 0x1a416f455586b6)) (q (w 0x12f625e84a085bf 0x2c00780070ba1 0x15c616384588ad7 0x16b42b684290a1d) (w 0xb5616a82128853 0xcea287c5590a45 0x1a6c17e458b8cf6 0xb3c18d807d0676))) (q (q (w 0x29c2c584a28b33 0x2942cc458b83be 0x16760a284188b33 0x82a2d5c3f307fa) (w 0xd6c2cc45d18376 0x196435a82628b33 0xe7a131c461074e 0xd6c2c545d7853a)) (q (w 0x101c202865e8b17 0x176e2008430880b 0x16aa2eec37b0de1 0x73424a45ab84de) (w 0x2941ad833a8bbf 0x15ae2f5856a8c1f 0x17ae16382610671 0x184611782c70615)))) (q (q (q (w 0xc44185806905c5 0x41e29881068c27 0x115a10bc2170899 0x794005453188de) (w 0x197e11783108c2b 0x19ee25186710711 0xf32345c063013d 0xb8234fc3d10496)) (q (w 0x1672352c34b00da 0x16761f983fd050e 0x17235ac1cd0415 0x14641c546cd8296) (w 0x1b12368c36103be 0xd241a582c704b6 0xcac191822c8d8b 0xbbc141864c8dfb))) (q (q (w 0x193635283448507 0x1a9623981c7091d 0x134612e84d10269 0xeba38dc1c70921) (w 0x3ec1d7471d833a 0xa74262471f87ca 0xb3416a47218ac2 0x1c6e236871a85ab)) (q (w 0xd12391c6e50715 0x1c1a392c2870502 0x1c9437e436d86da 0x176a383c2db06fa) (w 0x1c1c1b645db853e 0x133c12e436d8dfa 0x8ac32640eb81d6 0xf922cec5ab0b3a))))) (q (q (q (q (w 0x96c14d4127824e 0x1a3427882648537 0xbcc175840a89e3 0xaa4069838a8b57) (w 0x9be137859c8c9b 0xe2c21ac6e50869 0x15262a483888b3b 0x1b4a383c1cd0419)) (q (w 0x6a422d427f84fe 0x10c4372838c8353 0x1c46388838c8da7 0x10da392c3810971) (w 0xaa437187278dca 0x1cae16782fc8e53 0xce619c869b0601 0x124234dc17d0361))) (q (q (w 0xaac198472d88e6 0xd8428c83888557 0xaa421a86e28a33 0x19ee1b0867a886b) (w 0xf1a32ac3d50ca9 0x1cbe22b8105074a 0x1cc623384650809 0x10142678189042d)) (q (w 0xd7c1eb84010d1a 0x11fc32c84a106ba 0x159423084a30906 0x194428985590a22) (w 0x6fc24241898a2a 0x29c19d421787b2 0x6403480ec86bb 0xf5c1ec840486bf)))) (q (q (q (w 0xbc4173845487af 0x10160c884b087b3 0x582267c17302bd 0xb7a0a0c15f0282) (w 0x13fc35c42df85ce 0x7940e8820c85cf 0x154e0ba855283a3 0xf22346c1e50419)) (q (w 0x44a32dc4850cb6 0x34c2cb41138246 0x14bc29f86c48d73 0x1b6438f81288a5f) (w 0x13ce1b884f28253 0x1ab2362c14502b9 0x3c20b6c0f902da 0x92412146d980ce))) (q (q (w 0x1172124c313061a 0x65422e431385b6 0x3d238fc2db08aa 0x10840ae473382ca) (w 0x1cde08781b68e6b 0x1ce607780ed02c1 0x6e40db81c30309 0x117c25e84328373)) (q (w 0x12f624a849107a6 0x1c7239dc6b10c7d 0xa1c1fd44ab8956 0x105238ec2690696) (w 0x1cf610584af0292 0x128235dc6bb0941 0xbcc248473f8802 0x1afa155c0af0556)))))) (q (q (q (q (q (w 0xff235fc0390076 0x16c23a0c3f50502 0x17d43a1c56f009a 0x13c02885688e8b) (w 0x16e40258572809f 0xa7c2b9404b809e 0x1d1e151843680a3 0xd2a369c29f0da5)) (q (w 0x9a61bb826906d2 0x124e12782510925 0x19e61aa86790679 0x17bc2fd81d70c11) (w 0x137a0ebc5890bda 0x1a09ac1350002 0x13d226fc16f02d6 0x4f23a4c16f02d6))) (q (q (w 0x170c007474b8286 0x2c00385d48e9b 0x1c246474f8bfe 0x1d363a685c30016) (w 0x56a27ec4fd0b5d 0x2c00380ef01da 0x7e42f640ef8206 0x17b627e81fb83f6)) (q (w 0x3c3a747518396 0x3be00780ee8e9f 0x1d4e1a182e905c5 0x1b2a3aac10d02c1) (w 0x120228fc2610a3e 0x1aec24046c18d82 0x1d6634085b08eaf 0x1084337475b8ea2)))) (q (q (q (w 0x10041ea87568cdf 0x1d76213815c8eaf 0x1a043ad81f30bdd 0x10840ad47518ea2) (w 0x111414284168eb7 0x10840af475f8882 0x98415086788ec3 0x15242414763814e)) (q (w 0x1526167858a8907 0x5b23b2c64f078d 0x1d9e208816d8842 0x186615082a90c31) (w 0x169e1a983550b4d 0xe323b4c723086d 0x166a028c6e300a2 0x115a3b5c58901a2))) (q (q (w 0x9842a1476d8766 0x18b418e858e8a87 0x35415486568b1f 0x199616186648c5b) (w 0x1cca3b7c42b0491 0x70c005473389a6 0xd8431747718392 0x15f22d0c5a70b42)) (q (w 0x10522bec58108c2 0x5bc0814581850e 0x15c622f85708b4f 0x1dce112822706e9) (w 0x171a29cc5a10a71 0x10042e345a18eae 0x12bc2c084b08eeb 0xc7406a84348b03))))) (q (q (q (q (w 0xad415d822c8eef 0xaee00c815e856b 0x123c24882550e11 0xbc4113870a8ef3) (w 0x172a178c779075e 0xddc22c85bd0a92 0xb0411282c2875f 0x5140a4815a8583)) (q (w 0xa7c1c54149896e 0xb0e1ea843282b7 0x110c223841d07cd 0x1526159839a883b) (w 0x73e1f081cf09f9 0x11cc24881d30d01 0x73e2d881cf0e9a 0x1a8c34081e70d25))) (q (q (w 0xf84245874d0e17 0x1c2a0e7c1cf0b62 0x122e2d884fd0386 0x4a23bdc2610679) (w 0xde438941298566 0xb3c2c585b08e27 0x172c22f87130b76 0x170c243812905d6)) (q (w 0x177424c82510b6e 0xd6c38184010b8e 0x17241e9845f053a 0x78c09881348253) (w 0xa4169818b03b2 0x112c22684a10472 0x15642dd83eb07da 0x14d4185852d0aca)))) (q (q (q (w 0x1bcc218822f0a66 0x16ac2e385e50802 0x16d42d481290b7a 0xf4c22f829d0b82) (w 0x454175837b090e 0xabc2e4825107ca 0x11ac2e584710b9e 0x17142e185b7015e)) (q (w 0x165c06e8758815f 0xdec155839d015e 0x121c24485c30b6e 0x179420086f2815f) (w 0x36c25b82750b8e 0x4a407c85970d66 0xcdc14e85c907ca 0x11c42e7832f0456))) (q (q (w 0x8d41e9846b0762 0xbac2db87130b76 0x171405785b9044e 0x13b429283c481b7) (w 0x45611a85c70bca 0x1d341fb81390b59 0xf8421d84390096 0x2bc23a80db057a)) (q (w 0x16b421383f281b7 0xad4116804b050a 0x16dc147825b01b6 0x16e4128829d0b86) (w 0x16ba025c3b1015e 0x5f403c81a5036a 0x414167844f0602 0x184c002824281b7)))))))) (q (q (q (q (q (q (q (w 0x1c4c1bc82eb05c6 0x152c06d83c88253 0x13e427d853f0a06 0x36c025811481b7) (w 0x172c09485bb046a 0xcdc22f829d0b6e 0x121c128848907a6 0x12e05785b90b8a)) (q (w 0x165c0ea80d10b09 0x65c0f681eb0e9a 0x16cc24c8211041e 0x36e0a3874c815f) (w 0x1403481b30225 0xa5425b82968227 0xc5c24a85cc822b 0x19cc2514129862a))) (q (q (w 0x7340d8413186c2 0x6963a8809c826b 0x6d6304831b0b11 0x5620eac25107d1) (w 0xcca0ecc2110356 0x1984355874d020a 0x8440b18173028e 0x76213ac5c3041a)) (q (w 0x5ac043848d026e 0x9d40e1874d061a 0x16ec18586f7045e 0xba438c85cd0636) (w 0x170c2c2822d05e6 0x1b7c2f681f90b6e 0xc541d0829d073a 0xfec23085a083b3)))) (q (q (q (w 0x192c1a083b10b96 0x16ec2e787730616 0x7a40f58143029a 0x7742e6874d0636) (w 0x83c0dd81cd0386 0x9d62e283150422 0x834142c4eb0971 0x9d40b5874d0386)) (q (w 0xf3c11485850b92 0x76415c8251048e 0x7e418a83a1073a 0x67406d41d98bda) (w 0x734248820d0422 0x16ec18d85cd01b7 0xc540ec83790b0a 0x16420ecc5ed03f2))) (q (q (w 0x18e2114c3170636 0x8a611485950632 0x9d630d831d0b19 0x17342df831d0b09) (w 0x7e418a81d901b6 0x72410840db8bda 0x36c14ac16f03b3 0x61206dc6810bda)) (q (w 0xa5e0ca845300de 0xe6c2a482510e11 0xf9421f87348557 0x9d431242af84a2) (w 0x7342e642758452 0x2ec2df820b063a 0x2ee2c280ad01ba 0x173c21b83530e45))))) (q (q (q (q (w 0x1c642ef847307a6 0x16fc18e82a90b9a 0x2b43a685c901ba 0x58c06383150b0a) (w 0x2ec0b5817302de 0x1a040fc85ed01b6 0xad60b88568815b 0x17b40fc80bb015a)) (q (w 0xa3a056c68101b6 0x6540d840bb8546 0xc3414b81b28573 0x7e405685bc857b) (w 0xabc12c805a815b 0x108421581090e12 0x3940b8815d02b2 0x123405480310056))) (q (q (w 0xf0415e8089010e 0x7342ef871906fa 0xc7418c85cd0b76 0xae2c285bf062a) (w 0xa8c174c4010e05 0x173c2dc85c7069e 0x10b421383450b92 0xc4019866f08d2)) (q (w 0x123427a81850972 0x4340358195052e 0x16dc0db81b30212 0x2aa035c45f0b86) (w 0x1ac032808b0006 0x73438c85df07a6 0xc542dd831b0b9a 0x92c116406b8b0a)))) (q (q (q (w 0x10f41a183690616 0x1a82179c3770736 0x5bc0ac432f8856 0xcbc15783338212) (w 0x21c246803105e6 0x1c642ef82bd0112 0x170c2db8377039a 0x14cc09984c885e7)) (q (w 0x10dc2e585e50dce 0xf540be871f032a 0x17240d8874d0546 0x81c102816b0b72) (w 0x1dc216842102c6 0x15a41da816102b2 0xcbc2e285cd01c6 0x55425c41618666))) (q (q (w 0xf1a19bc3770667 0x14cc325864f0bca 0x10043358431045e 0x198a1a0c3d50b8e) (w 0x179423b83c707fe 0xdac1a282db05ae 0xa8c1ea83410b9e 0x109c21085b90b92)) (q (w 0x41419b815d085a 0xcc19785c502c2 0x15a42e183770062 0xc32019c5cd01c6) (w 0xcc055808700da 0xddc2b4806b05e6 0x2b401580e301ba 0x36c2f681f9062a)))))) (q (q (q (q (q (w 0x21c246402b8d02 0x6e2019c30d0dee 0xb74246810d0112 0x173a019c03305b6) (w 0x91c1a0839b06d6 0x16e412185c90546 0xde421684270842 0x41408784b90b8a)) (q (w 0x148c1b5852e80d7 0xf541a083c70b9e 0x171c2f285c90546 0x10b421384210b72) (w 0x41408785c50d1e 0x2b616d85cb06f2 0x105401a816b02b1 0xdac23b834b0502))) (q (q (w 0x12820dcc421084e 0x100422582478cea 0x6e42e7813303be 0x10842e385e50b92) (w 0x7e42e585c3084e 0x12e20dcc2c70972 0x6e42e282818856 0x173416d82d7015a)) (q (w 0x2b60fc83790066 0x6e61b4826b068d 0xde41a6803502c1 0xc056830b00d6) (w 0x3742b485970066 0x16ec2df837901c6 0xc542e6831b063a 0xac34080db0bda)))) (q (q (q (w 0x1c4a035c1f90b0a 0xd1c1488035065e 0x92c11683670736 0xddc2ef830b0372) (w 0x12e40aa820a815b 0x43c15584ab02c3 0xb6c16b82970362 0x170c2db8033015a)) (q (w 0xddc2ef8719039a 0x1a4086808a8067 0xa5c0d981b1015b 0x8d430b85b88373) (w 0x8d405d426b8792 0xd342dc85c904b6 0x125c25c842d0842 0x43c2e2826b0a52))) (q (q (w 0x9da05dc1f9020a 0x1ba4001842d084e 0x19c04584b9069a 0x6e405d81b70362) (w 0xddc2b480330b76 0x1c640e681f901c6 0x1bea05dc5df07a6 0xf1a13bc30b0496)) (q (w 0x414148c5410a4e 0x172c2f281b10896 0x9dc16382db052e 0x10b4213842b0b8a) (w 0xdf41e9845f0b6e 0xc642dd837d0972 0x1c642ef80bb0b7e 0xc542c2806b039a))))) (q (q (q (q (w 0x1a0406d85ed03f2 0x143c1e3402b8056 0x81436e81ee80d7 0x5ac08187488177) (w 0x11a405d820b02de 0xaae0d68195030a 0xb5e0b581eb0415 0x6542348185001e)) (q (w 0xcbe364820a85e7 0x5c42b482a90ed1 0x1a4c10585c902c6 0x56c39285b8866f) (w 0x110c0a680ee8683 0xa741a085c907c2 0x128c2b086770716 0xcdc0ee8205033a))) (q (q (w 0x117c2e180c706a6 0x1abc3a6434187a6 0x1d321a1c5cf03d6 0xd0c105816f02d6) (w 0x16fc1a085cf08e6 0xd4c1744341839a 0xa7c17186950b9e 0x1724043829705d6)) (q (w 0xaf42dc82770b8e 0x109c210842b0766 0xf4c1a084b7085a 0x73438c85df08be) (w 0xc7418c85cd0b76 0x16142db83150b7e 0x147c2e442778b7a 0x109c21085b90b8e)))) (q (q (q (w 0x1543a342bd885a 0x59c279826480ab 0x99638184370802 0x15c27884010979) (w 0xc5402a8265048a 0x156251855f0986 0x110c159846b0095 0xf6c0ce81ef029a)) (q (w 0x1542e481730d26 0xec03882e5057a 0xd7419e803d0072 0x133428480b7016a) (w 0x77c25185630aae 0x170c2db849906b6 0x29c2e085b50b52 0xf4c22f81f90b2e))) (q (q (w 0x73c0f586928073 0x6c403381848077 0xb5c3a6403d836e 0x11a4239803d0212) (w 0x1c642ef80390b9e 0x16f42c280c7062a 0x9dc071856901ba 0x36c34085ed0056)) (q (w 0x4243a6403983f2 0xccc0d8404b807a 0x6740ca820b00ab 0xb5c1bc81f90096) (w 0xc2c09686fa80af 0x4240b781b1052e 0x12e43a6842d0856 0x7e42db805708de))))))) (q (q (q (q (q (q (w 0x56202bc2d706f2 0x143426381db025e 0x115413082c7067e 0x5f40ee85b90b8e) (w 0x82c21684270766 0x4240b784b90362 0x7e42db874d0096 0x1db425c407185ae)) (q (w 0x105425a40b58302 0x12d205bc22b06de 0x1d1a096c39b0756 0x16e41ea85e50a42) (w 0xdcc11f823b0b8a 0x2dc309822f025a 0x17241bc85c30b6e 0x109c25c40b782c6))) (q (q (w 0x82c05a80b7025b 0x15c038870b03ce 0x17342de85b705ae 0x12e202bc37903f2) (w 0x173c1ad81df057a 0x16ec1bc8057016b 0xc5401c85cd0636 0x29c07185690b0a)) (q (w 0x17b413b80dd0b2e 0x7e42de868101b6 0x29c05a40398056 0xde42de80dd0b2e) (w 0x7342e6831b0b76 0xac13b85850072 0x7e42f680db0d02 0x108434c8766816b)))) (q (q (q (w 0xa3c308833e816f 0x1202097c4f70a12 0x14cc2a284310ab6 0xa8c13083d5025e) (w 0x10ac2dc85c70b8a 0x1724347842d084e 0x16ec1bc80b5016e 0x7242e6874d0636)) (q (w 0x73410382030386 0x165c05380390376 0x9dc07180dd0ad2 0xac2e185850b7a) (w 0x7e418a80db0d02 0x82015c6a30bda 0xddc1ba403984a6 0x89c12983a10746))) (q (q (w 0x2840418021044a 0x7940f3819b034a 0x5bc0b581710e9a 0x1d44070820d0422) (w 0xc5c2ef85cc816b 0x21401085bb04b2 0x66c0d280a10106 0x5bc0b581710e9a)) (q (w 0x16fc3a8820d0422 0x57205bc315016a 0x171c3a687490272 0x16f417187630302) (w 0xe041be806f0b72 0xc4418781b3096e 0x177c2e683170b76 0x89c12c801f049a))))) (q (q (q (q (w 0x16fc2e185b70ea2 0x15a40638315016a 0x25c06b859701be 0x7c42d986a3016e) (w 0x7e01581f909fa 0x6dc084810d0041 0x37c3a88097003e 0x7c42d986a3016e)) (q (w 0x7e0fc84fd0056 0xc3c18683810485 0x1c642e683170b76 0x18c11382ed05ea) (w 0x6cc04f810f021a 0x110a010c315036e 0xd840a684a30e42 0x7740ce85cf03de))) (q (q (w 0x5cc21086930076 0x173a031c45f0b2e 0x6743a682d70262 0x173a04bc45f03ba) (w 0x5ac1b0874d08e6 0x25e04b820b066e 0x12c105846903dd 0x25c07d80f902de)) (q (w 0x1c6403185c90552 0xc5c09485cd07a6 0x7c01080850b76 0x37c06b85690b2e) (w 0x2d42df80b7018e 0x13f40158751062a 0x1a8c0f881f90b66 0x7a40f2874c803f)))) (q (q (q (w 0xae09d815c8043 0x57a023c289008d 0x92c24a40638246 0x8d415f40978616) (w 0x2d610f83a8813f 0xd7a05bc21f0765 0xc0c16f40db843a 0x1b603687528247)) (q (w 0x742094c3bd0e11 0x86c13f412f81ae 0x73e00784f48263 0x1dba0e8c0ff0ecd) (w 0x109c01541db896e 0x25e19580968457 0xf5a11dc6b10ef1 0x1094137423f876e))) (q (q (w 0x9161dc87308487 0x76a0e7c103039d 0x3fc0b641db885a 0x90e1bf824282db) (w 0x2aa126c5ff0e9d 0x562055c003000a 0x67407742538e96 0x534077856a84cb)) (q (w 0x9be2228443077a 0x15b41d082a10bd1 0x111c20e805d04aa 0x15ac2f3814b029a) (w 0x9bc25b8421083e 0x83c2c381c9039a 0xa742f681f70422 0xd8433b838880bb)))))) (q (q (q (q (q (w 0x79c105414b8a9e 0x1abc07782778386 0x7c0ef851884ff 0xf1c22b85e48513) (w 0x121423c85450c9e 0x69c1f385cd044e 0x82c0dd81cd0386 0x4242e280770042)) (q (w 0x7c0af8105021e 0x165c1e986a30bda 0x7e41ff85cf0512 0xa860e1820a844f) (w 0xaf62e1802101de 0x165c113840f0d5e 0x17406385ed0512 0x108422183ff088a))) (q (q (w 0x7e42e7829d0d46 0x7240e180ee844f 0xb96198871885c7 0x16ec2e58133075d) (w 0x106c1bc84570226 0x44172815d07de 0x10342e78597091a 0x82c0f78191033a)) (q (w 0xb8c0af810f021a 0x1114221840f0b86 0x7e435185ed0842 0xde404581b28227) (w 0x1084015811285d3 0x89420b402b8d46 0x1a8c21084b88227 0x16f42a185b8844b)))) (q (q (q (w 0x8940fc837706f6 0x3742cb802b0b8e 0x7e42e782270b7e 0x108422183ff00ba) (w 0x3ba02ec29d0d46 0x1044245815f0212 0x170c210844300ba 0xa742f681f90d46)) (q (w 0x6440d9405d8d02 0x89617180ef0416 0x51436486b50d59 0x43c357815d01fe) (w 0x4420a2c42102be 0x1102002c185000a 0xb8a088c3bd077e 0x170c34085ed028a))) (q (q (w 0x89e0fc86a30842 0x5340a1832d02d9 0x42435642eb8842 0x57c176c421021e) (w 0x1a8a17ac4210b86 0xe4c25c430b8ec2 0x44e08983e6861f 0x16fc08784450056)) (q (w 0x3bc24585cf0da2 0xbd41ff80c70b86 0xc2c08482bd0b2e 0x1a8c210820b05d6) (w 0x8440fc805d0bda 0x16fc1878681044e 0x165c24585cf0da2 0xc2c08482bd01de))))) (q (q (q (q (w 0x31c17582f507fe 0x17b411382110416 0x7e42e1868100ba 0xc3a015c6a30842) (w 0x84435182278842 0x1a042f6802b039a 0x1a8c0a2804a85eb 0x17b401581cd03f2)) (q (w 0x21c2dd404b8d02 0x179409d8235091a 0xf241e3815d0b72 0x41407285c50562) (w 0x6404c83d307b6 0x89438c848f0362 0x3f40ce819103ca 0x1444327804b01f6))) (q (q (w 0x7c17a85bf071a 0x10840fc85c300ba 0x844063820b0d46 0x1a042f6802b039a) (w 0x16fc1c884b88033 0x165c0ce82890e32 0x53415e826f0b9e 0x110c1f0803b07fe)) (q (w 0x10840fb81f9088a 0x844063820b0d46 0x1a042f6802b039a 0xf840a2874c8077) (w 0x17b401581f90d46 0x12842e7404b8d02 0x123c1ff845f08d2 0x1cbc0d842bd8882)))) (q (q (q (w 0x17140ce819105eb 0xaf41e983db0096 0x1444289864f0ab2 0x6411385bf071a) (w 0x82c06381dd0076 0x108401581cd0422 0x7e402e86810d46 0x4a200cc5ed003e)) (q (w 0x123c24981b1021e 0x8ea015c19d0322 0xe9422d403b821e 0x1b24132404b858e) (w 0x1a8c0af803b0d5e 0x73439d86b50032 0x17623e85ed0d02 0x15ea113c3030115))) (q (q (w 0x9961c680510c32 0x614001822708a9 0x19c0c88143027a 0xec04c81b102b2) (w 0x73410886b50e32 0x25c2098664844f 0x11ac06e80d9017e 0x50c016803508d2)) (q (w 0x56401e82ab052e 0x73439d82110362 0x21c35a819d08fa 0x150c2de40bf801a) (w 0x173c17884010626 0x843a6859705ae 0x123405f8109035a 0x1cec25b80870112))))))))) (q (q (q (q (q (q (q (q (w 0x171c21585c908fa 0x6740fc842d0b72 0x1a8c21380b7044e 0x1ad400c805d039a) (w 0x2640dc40bf8bda 0xf4c2f285df08ba 0x4140d683c90796 0x149c35185ed039a)) (q (w 0x16ec03c82ff0a0a 0x7b20dcc01f03f2 0x6c403382ab0e7e 0xbfc28085590372) (w 0x117c05f85bb046a 0x7c400f8079044e 0x17240ee847d0e76 0x171c21585c5016e))) (q (q (w 0x1a8c21685b9084e 0x1ad40e6821103f2 0x2de00c805d0bda 0x177c2de825b0da9) (w 0xa8c1e984ed051e 0x13dc32785690792 0x12842df855701c6 0x16ec200867b046a)) (q (w 0xbcc0ed85970b9e 0x43414b845f0042 0x6cc082803b0212 0x171c2dc80b7036e) (w 0x10ac213842d0b8a 0x77406386a30b92 0x73435a82110e76 0x11f400c801f03f2)))) (q (q (q (w 0x17602e84b70bda 0x1a0205bc03b036d 0x1a7c1f4405d80ba 0x10ac0af40bf879a) (w 0xf5417382fe8373 0xa7c04f41db846a 0x38402885be844f 0x4f4001808b01be)) (q (w 0x82c28880670286 0xbfc0dd84ff0362 0x7c2dd823503b6 0x642e486810bda) (w 0x7e42dc805d0b9a 0x7b2028c079018e 0x16fc07286d30802 0x12a4145413d818e))) (q (q (w 0x1c41ca83990dae 0x165c05d80a700ae 0x7c2b4813d01ba 0x171c2e184b703e2) (w 0xf5421685b9084e 0x642e4805d0b9a 0x6c40c881b90b8a 0x57c340820b0bda)) (q (w 0x19e202bc1f90b7a 0x16fc2cb829f014e 0x98402b80e301b2 0x6440c2847b0b7a) (w 0x1a042f681b10416 0x109c2e380190b92 0x57c21681f90b72 0xb401a8771018e))))) (q (q (q (q (w 0x12340068031026e 0x14404280870112 0x109c34085ed02b2 0x17142e1815f085a) (w 0x15a2018c1f90372 0xa7c15185bf01c6 0x13840b48436806b 0x100c28b82c90986)) (q (w 0x1b4c1c681bf037a 0x37c2df85850cae 0x7c0fb856901c6 0xf542e085a903e2) (w 0x1460fc8035018e 0x23416484e30381 0x121409e8167031a 0x19442e784af0e8e))) (q (q (w 0x100c200845f0986 0x1c4428b851507fe 0x7c2df82650da6 0x17042d481f503e2) (w 0x31c0fc85b90b92 0xc40db405380a6 0x29c19e40318bda 0xd3c1b585bd04c2)) (q (w 0xffc20085cf0966 0x153428484c30862 0x6ec10184850a8a 0x14c06e85970062) (w 0x1a0400f803500a2 0x10b42dc84270b8e 0x1742e683d502be 0x6e42e280190b92)))) (q (q (q (w 0xd3c2eb403183f2 0x1b2c21885bf00a3 0x130c2e784010bb6 0x151c2a681eb0ab2) (w 0x7240ee84850e9a 0x84410785870376 0x171c2dc83d50062 0x10b42e485cd0b8a)) (q (w 0x6e40af84b7084e 0x642f6801f03f2 0x83a018c68100ba 0xa7415185690d9a) (w 0xfdc098839e80a7 0x10042e384270dde 0x7ac19383210b9e 0x83c34883110286))) (q (q (w 0x15e1ff85c306f2 0x1142e38139029d 0x173c2cb84010042 0xe342b480af01a2) (w 0xffc02b85bf0cd2 0x8d42dd80530862 0x153426181f1003e 0xf1c1d2854f0cee)) (q (w 0x151432783c9045e 0x1742e683d5020a 0x43c2e280190b92 0x1d343a885850356) (w 0xc408486810386 0x83a022c1f90bda 0x1a040e1874d0d92 0x1142dc842d0212)))))) (q (q (q (q (q (w 0x642e483d5090a 0x17b4018810f0b8a 0x7e402e85cd003e 0x1a0437c86810422) (w 0x6240c680ea808b 0x14e28a86510cb2 0x16fc2c285d10cad 0x42401080dd01ae)) (q (w 0x171402e85cd018e 0xd42f68031021e 0x1a0400c85c9008a 0x79c3a6405783f2) (w 0x2be16b820b00e3 0x46c0dd82450b9e 0x1aa421b84850462 0x145432784c30ca2))) (q (q (w 0x1c4436985110a2e 0x424082801f071a 0xf542d485b5018e 0x43c2e2805d0b9a) (w 0x11401a85ed0062 0x7e434080190b92 0x173c3ae87748177 0x6443a682d7026e)) (q (w 0x3ae08481b30416 0x1d3409b8043029d 0x197a021c1c30406 0x6ec021865b0dae) (w 0x41400f83ff01d6 0xf542e180450212 0x43c2e2805d0b9a 0x7e400c85c90062)))) (q (q (q (w 0x341bc85ed0d02 0x173c37085bc8087 0x1d340c282d705b6 0x6cc10581dd0322) (w 0x156432884850376 0x10c21885350a6e 0x434084801f0492 0x171402e85cd07aa)) (q (w 0x11401a8031021e 0x15c2cb80190b92 0x16fc1bc85ed0d02 0x240fc85b90176) (w 0x3ae09685e48087 0x19641d2845f08ae 0x14dc3278651078e 0xf54082801f0a66))) (q (q (w 0x43c2e2805d0b9a 0x16fc1bc80190b92 0x17b40d681f90176 0xb5c03841318062) (w 0x100411585c680e3 0x4c421880710b9e 0x42402181ab0416 0x171402e85cd07aa)) (q (w 0xd42f68031021e 0x16e400c85c9008a 0x84a021c68103f2 0x142419f835d06ae) (w 0x196c2a28231046e 0x16f40dd80a7090a 0xb1c03782dd0366 0x123402f80870492))))) (q (q (q (q (w 0x41400f83790086 0xf542e085a9021a 0x43c2e2805d0b9a 0x642e485ed0062) (w 0x2ec2df80570b2e 0x2021c1f90b72 0x125c07a828f004e 0x14a403d807f037a)) (q (w 0x1a7432d816502ce 0x16ec11a86ab0d52 0x38c2c285690086 0xd405d85bf01c2) (w 0x414340801f0b72 0x17042d485b5008a 0x171402e85cd07aa 0x17242f68031021e))) (q (q (w 0x16f2000c1f90032 0xd3c1ad80a30692 0xbec05c80b3058e 0x23c26685070d7e) (w 0x14ac294807b00fe 0x16d400f86a90d3a 0x6fc1ea85c10b52 0x7e42e785cd037a)) (q (w 0x10cc1528732806b 0x196423282450862 0x10e1ea85330a8a 0x7e42e683d504d5) (w 0x8cc021864f00af 0x77403885cf006a 0x6ec0df81bd0416 0x31c0848105003e)))) (q (q (q (w 0x17242e085a90b6a 0x171402e85cd0032 0xdec2f68031021e 0x15a407085850002) (w 0x1a0406e859701c6 0x15a01ac1f9008a 0x12142a2864f06f6 0x7e42e683d5003e)) (q (w 0x15e1bd86168087 0x17408280350085 0x17b4018810f0b8a 0x40fc80190b92) (w 0xd541bf85bc806b 0x3642cb80438532 0x1b8c1c4829d0ad2 0x153c1178677071a))) (q (q (w 0x7c0fc84850cb6 0x17e21683d5018e 0xe24117829d0085 0x193c33b86a9071a) (w 0x7c0fc85450a9e 0x14c3b24043885a 0xe2420084070a22 0x7c0ef83610512)) (q (w 0x197421b406f87aa 0x145c2c284c301be 0x1bc1c482170236 0x31c00f804306c2) (w 0x7e42e085a90b6a 0x912021c05f07aa 0x130c35484310466 0x1c4428885170c9e))))))) (q (q (q (q (q (q (w 0x16141548669037e 0x165c06c80d70ad2 0x6ec05785cf0086 0x7c01a85bf00be) (w 0x31c08481050d02 0xf542d485b5008a 0x43c2e2805d0b9a 0x642e485ed0062)) (q (w 0x14a00cc00103f2 0x10c40b284010936 0x193c26183c7086e 0x6fc38885110a2e) (w 0x15a42c282a90cd2 0x10c2cb80d901ae 0x16a42da80c7003e 0xc61ea81f90b82))) (q (q (w 0x642dd83810c2d 0x6351800103f2 0x7e415482b50d01 0x16e200cc6a30002) (w 0x5c42b482a300ae 0x7e400c86810b7e 0x1a8a00cc6a30002 0x8ec35540358c2e)) (q (w 0x6dc0d98105032a 0x1cdc00c842f02c6 0x5bc0b5874d0386 0x1a8c34081f90002) (w 0xc42e740438bda 0x9c4133805f0e7a 0x8ec24681150b9a 0x6540bf822f041a)))) (q (q (q (w 0x1714082810d0322 0x1cdc0db81b30086 0x5ac3a681c3085e 0x17b400086a302de) (w 0xd41bd85bf0d02 0xd4410a403183f2 0x13fc33b82fd070e 0x1732022c5330a76)) (q (w 0xf4c1ea85cf0d4a 0x171c02284370d9e 0x8e4119811504e2 0x58c2f6801f045e) (w 0x1d342e085a90032 0x1a8c340816f02d6 0x16ec1bf85bd0002 0x16fc01880790702))) (q (q (w 0x940fc803506f6 0xf4c35285ce808b 0x1c3c34e86ab06a6 0x642178163003e) (w 0x1a040b7816b0e9a 0x43c2e281050002 0x14e0fc86a30bda 0x172c1ea870d0b99)) (q (w 0x13fc261872b086e 0x161433485110a2e 0x11424680db0102 0x43408785c500a6) (w 0x640b185ed003e 0x5ac3a681710ad2 0x4351868102de 0xdfc2de837b0b7e))))) (q (q (q (q (w 0x7e401a83810b76 0x1b8a022c03100f2 0x1cac06384ff0a22 0x6040c885cb041a) (w 0xc403c80450362 0xe042df85bd0b76 0x7c01a837b06fe 0x1d340e181710ad2)) (q (w 0x4351816f02d6 0xc634085ed03f2 0x31c2cb80210419 0x7c1c3838d06aa) (w 0x5bc0b5874d0386 0x17b40fc80010d46 0xf3c2e240358d02 0x10a022c22f046a))) (q (q (w 0x114029c2ff00f2 0x130c21b83d300bb 0xd4288851709fe 0x58c2f6801f03f2) (w 0x17e00c86a30002 0x19dc037c7050419 0x171411a804280e3 0x5ac3a681c30e6e)) (q (w 0x7e400086a302de 0x1232021c6810bda 0x30404080830152 0x165c2c2802100ea) (w 0x31c06980d5069e 0x17b400f82bf0e1e 0x5ac3a681710ad2 0x4351868102de)))) (q (q (q (w 0x14ea010c07903f2 0xf4c330843700e2 0x8411a80450b8a 0x7c02f85bd0086) (w 0x70c2e1801902c6 0x1a8c0b7816b0e9a 0x1a042f681f90002 0x55413683f68043)) (q (w 0xec40d885c702a6 0x11b40ca86fd0802 0x1a9424785df0b9e 0xf3c2e283d50b9a) (w 0x130c1ff843707a6 0x19a406a8517086a 0x2142468585001a 0x58c00f8089010e))) (q (q (w 0x5c42b485c30032 0x5bc0b5874d0386 0x1a040fc80010d46 0x123c2e640438bda) (w 0x1c72022c3d307aa 0x694192837d0152 0x34c2c285bd0b2e 0x19a401a85e5018e)) (q (w 0x193c33b83c7071a 0x11421b85330a76 0x54c1d8848d001a 0x5fc0c98105021a) (w 0x6dc2e28181032a 0x58c00f87370366 0x5c42b485c30032 0x5bc0b5874d0386)))))) (q (q (q (q (q (w 0x1a040fc80010d46 0x60405a405f8bda 0x43c1e681b1076a 0x17341ea85c50856) (w 0x130c21b83d30bbe 0x161418386690a2e 0x21c0428043091a 0x842dd805f0112)) (q (w 0x15a400c8163003e 0x5ac3a681c302e2 0x7e400086a302de 0x2d2010c6810bda) (w 0x5fc2468071876a 0xf3c0d8801b0302 0x10ac08783cd0e6e 0x5bc0b5874d0386))) (q (q (w 0x17b40fc80010d46 0xe4419940758d02 0x6742ef81b1041a 0xf5402285cd032a) (w 0x1d340e180750b8a 0x4351816f02d6 0x16e401085bf0bda 0xf4c34081f90062)) (q (w 0x17b400f805c808b 0x7e401885b90d46 0x11421b853309fe 0x17600c800102c6) (w 0x41407581810361 0x1d340e183c9078a 0x4351816f02d6 0x1d634085ed03f2)))) (q (q (q (w 0x70c02ac18100a9 0xde42f6816b0e9a 0x10bc1f1805d0b76 0xf0c351868102de) (w 0x16e401085bf0002 0x9ea03dc1f90062 0xb5401f83590812 0x165c22882c90442)) (q (w 0x39c06e817d09b6 0x46410685bd0362 0xf1c0f386e7020a 0x172c07584630266) (w 0xde403a823100f6 0x121422f805d0b76 0x7dc2e683e30cb2 0x16d421781f5003e))) (q (q (w 0x70c0c385c10b52 0x17b40b7816b0e9a 0x193c29d80210b7e 0xf0c29b86510aca) (w 0x11421b85330092 0x1a040b8856902c6 0xc42dc86a30002 0xca01fc01903f2)) (q (w 0x25c125861300da 0x1c6438d83e508ea 0xde412083290bbe 0x8d402940338386) (w 0xf0c01f80330b76 0x1d3421785ed003e 0x1a8c340816f02d6 0xc42dc80210b7e))))) (q (q (q (q (w 0x10dc29984ff03f2 0x640008163008a 0x16f413481408067 0x22c39580030156) (w 0xb9438c83290b76 0x12c201fc0790b86 0x11fc09984b9071e 0x3742e5803f0b9a)) (q (w 0x6040ca817f01c2 0x1a9c39b81b1041a 0x1714215810f0cc2 0x14dc27f86510066) (w 0x16fc02284370a66 0x7c01885b90042 0x70c2e1801902c6 0x1a8c0b7816b0e9a))) (q (q (w 0x1a042f681f90002 0x60403886d88043 0x2fc1e781b10036 0x10ac08786a70e6e) (w 0x7e40b5874d0386 0x8421781d50bda 0x1a0400086a302de 0x8341cb84b08063)) (q (w 0x60417a403383ce 0x117c01981330b96 0x14dc327865108fe 0x17141ea84370a66) (w 0x640b1801f0062 0x5bc0b5874d0386 0x1a042f680010d46 0xc60fc85cd0042)))) (q (q (q (w 0x193c17e804b078d 0x10dc2dd853309fe 0x171411783d50086 0x1e4082810f0d56) (w 0x7c0c081b30362 0x70c00c842f02c6 0x1a8c0b7816b0e9a 0x173434085ed0002)) (q (w 0xce0fc80310b7e 0xbf41e3844908fd 0x14dc27f864f0ca2 0x10c21b85bb0a66) (w 0x1aac2e2822f07aa 0x17b400f8105021e 0x10bc351800102c6 0x1e40fc85cd0032))) (q (q (w 0x6400f806e807f 0x5bc0b5874d0386 0x1a040fc85bf0bda 0x1232022c6a30002) (w 0xf3c05a801b076a 0x10dc1ea85c5017e 0x5fc02285170986 0x58c01f81b10322)) (q (w 0x5ac3a681c30032 0x5bc0ea85cd0bda 0xc4160842d0b7e 0x10bc000868102e2) (w 0x7e42e586a30042 0xd3c20585bc807f 0xf1c1c380350bca 0x14cc29d864f0cee)))))))) (q (q (q (q (q (q (w 0x5fc17083d5086e 0x6cc02f85c5020a 0x7c01f8737036e 0x1d340e1801902c6) (w 0x17342f6816f02d6 0xb1416081f90b7e 0x5c421780210062 0xc635180010d02)) (q (w 0x117c08786550b89 0xc40c080330362 0x640b1801f0b9a 0x5bc0b5874d0386) (w 0x17b40fc80010d46 0xc1c021401f8d02 0x93c04c85bf066a 0xabc23a85df0732))) (q (q (w 0x6c408781530076 0x84015820d0366 0x1d340e1842f003e 0x4351816f02d6) (w 0xc634085ed03f2 0xe6421b86e50089 0x654247871907a6 0x7c015820d0062)) (q (w 0x70c00c842f02c6 0x1a8c0b7816b0e9a 0x1a042f681f90002 0x1d0420c40198042) (w 0x3c39c401f87ea 0x5bc08184df0016 0x3c26e402182d6 0xae31f80070016)))) (q (q (q (w 0xc631184610c4d 0x1a8c00c86c70d01 0x1462000c1f90002 0x1084267401987fe) (w 0xd600085b08067 0x7a40d881090499 0xfe000820303ca 0x1a4c021c1ab02bd)) (q (w 0x19c2108173007e 0x43c04f8600807f 0xa74158815f0bea 0x11606384210002) (w 0x9bc28c81e70c15 0x4240d5869303ba 0x110c1ff81510002 0x1140af842102e6))) (q (q (w 0xc6401f859b01ca 0x31c21081730bf6 0x1e404385890bee 0x17d201fc0010102) (w 0x180434e82350d2e 0xf4c0198105021e 0x5cc2108079088a 0x1a4a022c0010bee)) (q (w 0x1abc171824d033a 0xe6415982f7028a 0x5cc0888001072e 0x67413740498842) (w 0xc540da86930922 0xcc02281090356 0x2042fb803f0092 0x10840a88001010e))))) (q (q (q (q (w 0x184034801102e6 0x73417540118bda 0x84410781fb05c6 0xce21081730222) (w 0xfe0b984210085 0x12e2021c1730289 0x57c0d680e105d2 0xfc0b984210576)) (q (w 0x11601a80330022 0x1c62024c2590045 0xadc1f3822d0646 0x1d7c024805b04a2) (w 0x3940ae813b005a 0x3415d81110116 0x10840af810f0212 0xc5c00c402d82e6))) (q (q (w 0x17dc248860905da 0x17ec01680850132 0x79c2cd860b008a 0x424126819d03ca) (w 0x44400085d502be 0x5cc21082bb018e 0x4401f869303ba 0x17b402180350066)) (q (w 0x5cc08882248023 0x17b408480110842 0x57c2f68173028a 0x6ca008c1730842) (w 0xd842414019810a 0x44351402d863a 0xe9c03584a08023 0x3c07940338802)))) (q (q (q (w 0xfe1dd80070016 0x10e32384610c85 0xf5422686b70865 0x5bc1054045874e) (w 0x14e1ea84808097 0x1b3a02ec2db08a9 0xc6c395405f8dca 0x1ae1fe841480d3)) (q (w 0xff2036c23d0229 0xf54019406f884e 0x44c3af403388c2 0x1ee08781b080eb) (w 0x1fe19d85710945 0x21e1c4867109c9 0xab2047c2470899 0x1c2c9800b001e))) (q (q (w 0x5fc0d840978b26 0x29e000824c8147 0x3ba054c469091d 0x1f42fb40ab8222) (w 0x4a057c5890b62 0x79c10640138016 0x2e600085fa8167 0x83a05dc1f30069)) (q (w 0x17d2060c0e302e2 0x5d410740d38002 0x36e087814881ab 0x1172073c27307f9) (w 0xe2a075c1830e02 0xd842cf40f386a6 0x46606885188227 0x1fa083c371020d)))))) (q (q (q (q (q (w 0x83203fc5590a16 0x74c248411b81ba 0xaa4079413188da 0x6440c7869281e7) (w 0x26c00b853c8267 0x5e0cb819b013a 0x1d6a04dc197095d 0x66404d409d85da)) (q (w 0x2a412a81268137 0x954248412789b2 0x4f6352847307ca 0x6c20a2c1810a61) (w 0xf20a4c191032e 0x5c0d7414f8212 0x30a00bc19101f6 0xa7c2bd4047808e))) (q (q (w 0x19120aec6190ae6 0xe2c1c482a9062e 0xbbc12a833482cb 0x6c20b4c491091e) (w 0x1c005817581da 0xa7c393815a830b 0x42e085803c82b7 0x4e003800f0025)) (q (w 0x5d20c2c1cf0309 0x60400c417581e2 0x8d43004189838a 0x1c00784d4831b) (w 0x5341fa40078016 0x64e236848e831f 0x18220ccc3550d79 0x14e300860500a6)))) (q (q (q (w 0x33e06580cf0acd 0x69607e81e70b01 0x3e081800f0309 0x40e042868b0031) (w 0x33e06786b90ad1 0x168a0c2c7470c09 0x20407640c98192 0x3b60d981b10e2e)) (q (w 0x160a0b4c1690961 0x165a065c0cd0196 0x32e065858501a2 0x1822003c63d000d) (w 0x71c39640d1863a 0x4e2bc80128357 0x6b62fb83810be9 0x163a068c0d10b11))) (q (q (w 0x6be1c2827506fa 0x14e41be81130c4d 0xd842d24113870a 0x7240bd41b98c92) (w 0x7060a4803c82f7 0x154a0e2c73b039d 0x7a430a41cf81b2 0x7b6000860883bf)) (q (w 0x1152085c0fb0215 0x48e23484d90246 0x1804302862d0add 0xc1c10c41f18c12) (w 0x77c10441f38036 0x20437541df81ae 0x1ac4178803c83eb 0xb64090810283ef))))) (q (q (q (q (w 0x40e042830d036e 0x1637f80050079 0x17da090c0df0afd 0x16220fcc5890632) (w 0x118401641f183e2 0x182c30386090b36 0x43b580010b12 0x1260958048805b)) (q (w 0x1a62069c37b01a5 0x444356412b8856 0x3a607484d083f7 0x5a083c3b9020d) (w 0x1ac41784017832e 0x181421a856e832f 0x84e1ea87288413 0x2ca0bcc17903b1))) (q (q (w 0x87422a40b38386 0x8560da85f683b3 0x8662fc835b0b35 0xaa10ec1c9014d) (w 0x1812015c1e503d2 0x53c35142218002 0x23a112c1c901f6 0x10041d381050d36)) (q (w 0x1962019c03308c2 0x1962047c2c30ca6 0xaa402f422b8d76 0x1914320857f02ca) (w 0x17e31c86250c92 0x23e2008461011d 0x18dc31a86330c62 0x100430241658c76)))) (w 0x82610486030c16 0x31c13a81650002 0x8220b2c17102c6 0x826105817102c6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,59),(2,73148498417721920294600872),(3,1080962878159519856),(5,1026919682631073931),(7,8412544060560386654376),(8,1974465),(9,810742502202146832),(11,57128497300361709953925264),(12,968375087236792473),(14,693282995252667918627511648273),(15,76171182144862937689718954),(16,8781677105915740168367),(21,9150454359203144507512),(22,76171477310739079876059192),(24,9298249001915302977622),(25,3732416490909682300185993473220668),(26,30),(27,8043690236731051835531),(28,941344690761965702),(29,75264635363083714307678375),(30,1089972277175812262),(31,124806650757288),(33,9298249016208954138736),(34,2454458798891753094050231674617904),(35,4807475826508591366795195292188810),(36,128103306305670),(37,869298094524981417),(39,9664323631),(40,1013431972687224913),(41,113648177709826064551198776),(42,73450434724720398302585007),(43,15101190319),(46,1099011914909573335),(47,343045836792533032085669835493188831674400),(49,1071984816231407785),(52,103367622207080622914215958),(53,594283158688024219005331275946),(54,936862535504175239),(55,1058470170803429546),(56,1089995916138823819),(58,41875712501565594377366083961204605096),(59,15705358563),(61,1040432681274720431),(63,1032515441575152628765896966170),(67,309521584070576447957808676896),(71,309521584070648513799190675504),(75,810742502202212376),(77,139104060121269),(78,614091105974070521880817033386),(79,255044967790932805512935505942),(81,828762948898177171),(83,12081004712),(84,1139547611231748280),(85,72846562092705195218010280),(86,64685316699636716562219159),(87,117657945194519),(89,1139516820879220896),(90,16242262243),(91,75264635363083714307678358),(92,1835104),(93,65),(95,74962256325246109491724454),(96,1013416031648342161),(100,8264843959342521901073),(101,85772108308513),(103,85771571437601),(104,1116976276981882938),(105,15101321294),(106,869298093786661009),(109,8744797145060078903469),(115,8781708649257690808459),(116,247605539200129040543652315146),(117,1094498966614499475),(118,7158165463548002771082),(119,71939498793112749145948328),(120,873796743799586950),(121,106390084321065885076029457),(122,14905419600110310195234),(123,873797843311214726),(129,4929175244354725809765855907774617),(131,277331515939561726010775109666),(133,1089998115766198441),(136,132507124932784),(137,9298163401634934923350),(138,114363102478534),(140,37782916796574629366046745),(141,1013416031648415901),(144,9150454343808974782480),(145,76473745663672971553079447),(147,76473745663680668939780273),(148,1080992019110232231),(149,127005875372207),(150,15772401839),(151,106115020071065),(152,1121529912375124149),(153,1085473625216540847),(154,1121502422369714342),(158,626472924366146514227314466984),(160,1071985365920039050),(162,1139544311555612853),(164,103916131229862),(165,13909408034862643019805),(167,8929052894624254124201),(173,34155991763780352463994912),(174,1080977169931051089),(176,8191223666821565898919),(178,188591443229077926092578275601490972402533947740979321),(180,626472924513693461712236642456),(182,9150670557827942441133),(186,7158165463545855164550),(188,869295344739156113),(189,1085473625350676640),(194,111230030310119060506279953),(196,1094492919233421465),(198,1035875748353204282),(199,8781708649255677567146),(201,1121529913448792245),(203,623997044361407791257462669479),(204,104576031436796394391986205),(210,9335151511563211907253),(212,73753441132041179422449815),(213,1139547609419407541),(214,122601318498362),(215,9150589446846235230297),(218,1116976276444995642),(220,9298275991627162722397),(224,1089975026022015142),(226,6789212565475876470904),(231,106114483200145),(232,9335169526511208620205),(234,1117024664621293736),(235,4427650958442784800792),(236,134156727894211),(237,299615645461891783585207615510),(239,564558995374124356240726499467),(246,2031736),(248,614090803520912394321549279288),(249,119310837670039),(250,828762948898070675),(251,623997044361407791257462694068),(252,963853889651286074),(253,74962293218737005958398120),(254,47),(260,343044507442741267583226466382761966387232),(265,299615645461932316529529192465),(266,1117010365533331514),(267,13872496541112807530521),(268,981870489063104570),(270,869296445190471852),(272,1966192),(274,133053860470953),(275,279805582297415733729370046486),(276,1117015863091470423),(277,309521584107542002496365592636),(285,9187577558973266985127),(287,2535600816102142132265419658395682),(289,623994928667413969166757707983),(294,98967590600762),(297,8633927503594411835530),(302,14315123789751604543522),(305,309521584070648513799190675530),(314,1117015867252736089),(315,1139516820879220912),(318,1026940026280878283),(319,626469599377254082491616452780),(320,15503966383),(321,1026942225639678146),(322,68916962941701234212872367),(328,1670892643272114214),(330,869295345141883040),(333,1071978770998018123),(336,869298094457921712),(343,8597218681173656813736),(348,1103483076057931942),(353,13577348635934797389872),(354,1080987070167130256),(363,1139516820946280621),(367,981904030141407383),(407,8781519474980711424173),(412,27808651550416138681237526),(438,626472924476817990714052501698),(470,1094504467595583658),(472,16242229475),(474,129204361674891),(487,1044962120432017583),(492,133605831155925),(498,1080992019110232232),(500,1117024664621220008),(514,1139544860908757171),(522,1080994218401956012),(525,16175161566),(529,15772475614),(532,1040453571391389742),(538,34156139337730741036646417),(577,36574286124867380446691360),(605,14351864145614343323654),(607,3547417),(608,15089887040847405711394),(609,3481969),(610,1932097572630560800),(613,3318037),(617,14942313105852063088706),(618,1080944184179867760),(619,702641815480746012),(620,1139547611231617208),(623,8412584591307564245127),(626,14020088512500852293692),(627,1053922586415644778),(628,2028448957264014187361744988487686),(631,15052993570294320398402),(639,3383639),(644,3383643),(652,37782916796574629366071325),(653,16175128798),(655,309519165923766794971609792538),(662,3383659),(682,104576695564619044209549341),(684,3416445),(702,9298248963432396005392),(707,106115020226720),(716,309521584070549423607439925273),(718,34156139337732942207516704),(723,7195099482442733838508),(746,80273610948666),(748,1008886590141939808),(751,1121523865061171383),(752,1134987379708313724),(753,1425454),(757,12766097217358431739983),(758,182),(774,9298028309044847181980),(775,12765709898993713274909),(779,14899863727),(788,1071985917487980717),(806,12987016787981905403921),(807,3383655),(808,3449209),(811,299615645461932312132019552281),(812,13872496542763753201752),(816,69823878667341090608521391),(819,828762948495417479),(822,309521583996834513706558095408),(827,3514721),(829,37783211944479808718897181),(830,3088727),(831,36574286084332233813327894),(833,1071953480082890891),(834,869298093920985248),(835,1139516820342284448),(836,2892119),(838,869295895300276381),(841,1085473625686343855),(849,174),(851,130857387450534),(855,1071962826468614313),(858,1121502422705299632),(864,36574286205938771480215602),(865,1071985919098314891),(866,1071987015254663341),(868,130854568714413),(869,14020088508102268911676),(872,37782916796570231252451357),(873,34156139369260888915304480),(877,13872496542762007986201),(886,869298094524833945),(888,15772401871),(890,1657439569421631592),(897,37783212016548400826384464),(899,1121502422705299616),(902,1121529911972389045),(904,36574286156395326617550880),(906,1612380482799722594),(908,1121530462130938039),(909,1121529912375042229),(911,1094498968963571893),(916,34155991763778151360233489),(917,12618090910408166268950),(918,1139547609419415733),(923,1040432681274695830),(925,15369437304),(929,9664323642),(930,13825605690),(932,564559297937638673671957897362),(936,1515673),(938,1071957328373563527),(939,309521584107542001946609549368),(943,76171219038350535755694252),(955,36574175493945280184918033),(957,12765628834750780792858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xf541b082a90e05 0x18742cf85750802 0xc431386210c3e 0x82c0b88209062e) (w 0x435185fb0dda 0x1a8c10580c702ca 0x10d406b82288063 0x15fc02f84010372)) (q (w 0x189432486450c82 0x58c0b880310c72 0xc635180c70416 0x17e0dd800103e1) (w 0x3640e581bb0059 0xc405c81cb00be 0x43c21580be8063 0x89405a803100bf))) (q (q (w 0x84c2fd40318d46 0x430286010ade 0x17dc18b85fa82cb 0x84e00081650413) (w 0xc6351812d0061 0x1814300831b011d 0x16242fb860b0c0e 0xa4a047c0010c06)) (q (w 0x8bc21684c30dea 0x19fc2fa825b0a9a 0xf540ed82630cb2 0x2bc0da840108c2) (w 0x182c30386050c02 0x6ec00086030bee 0x7b404781630416 0xc407081fd0bc6)))) (q (q (q (w 0x8d412185f4811f 0x13fc39582ff0bf2 0xc6c23086590a8a 0x181c3028601015e) (w 0x18242c485f70c16 0x4b42f1422d8762 0x23e047823183fa 0x108c05a805f0851)) (q (w 0x7f401880e3011e 0x100428c4031844a 0x18142fd859b062e 0x430185f70c16) (w 0x29a11bc0c7011f 0x77411b81e503d2 0x19340908228846f 0x12942b086770a32))) (q (q (w 0x18e406381b90b4a 0x1904200802b0c92 0x8dc31286490c8a 0x118433d402b83ba) (w 0x181c2fd859b062e 0x77400085f70c16 0x41164121818e 0x7b409080d70373)) (q (w 0x89435182810056 0x1184115402b8062 0x18143008401036a 0x180c2fb860b0c0e) (w 0x7b40ee80010243 0x4ac2f141b98372 0x81401580e10372 0x17ea015c1fd0062))))) (q (q (q (q (w 0x7ea016c001005a 0x4642c4403180ea 0x430585fb0b36 0xae008802a80eb) (w 0x5ac0b781c3014d 0x19840e1820c8233 0x5bc02f83bb007e 0x3242df403f82d6)) (q (w 0x7b410980cf0aee 0x3260b18171007e 0x8440dd81cb0059 0x794053402d8192) (w 0xb408c820d0193 0x8720fdc16b02de 0x161c107821103d2 0xac351802d03f6))) (q (q (w 0x4640dc820c805b 0xac0fe85e3007e 0x8cc1b284e88233 0x139416582d30472) (w 0x13fc2ac82fd05fe 0x9432c85450a8e 0x174c2cd85d508c2 0x181c30285fd0be2)) (q (w 0x9600085f70c16 0xe61d080390141 0x94050c0010c01 0x2040418039062a) (w 0x7bc0cd801700f2 0x7740b5817102de 0xb406481cb041a 0x178c01f816b02de)))) (q (q (q (w 0x4640e5820d03fa 0x40eb40178056 0x68c08c808d002e 0x5e016838503fe) (w 0x4090842707e9 0x7740a681430762 0x8740f481ed03de 0x83c2c381fd0bc6)) (q (w 0xac00b82110396 0x5e0fe85e30502 0x5cc21085870155 0x272012c17b0bc6) (w 0x83c2f1814d0286 0x5c01280ff02ee 0x59200bc1fd0056 0x154126402b82e2))) (q (q (w 0x5bc103802d8002 0x7f400b85e302d6 0x12140a5859a8073 0x18040f883d501b2) (w 0x31c30586050bf6 0x9d400080558c12 0x100402c84308103 0x130c30180930cda)) (q (w 0x15442a686f1097e 0xf540ed84850bea 0x1624057856f036a 0x17dc30586050c02) (w 0x38c02cc0010c12 0x82c0dd81cb0102 0x17d2040c039018e 0x24e369808d8c2e)))))) (q (q (q (q (q (w 0x181430584010bf6 0x1b2204ec0010c06 0xbfc11a85f5085a 0x119427740ab89fe) (w 0x10c432c82a7054a 0x130405585330a8a 0x174c2f885fd027e 0xf5409686030802)) (q (w 0x6cc056845a8157 0x7bc0ce81810292 0x15bc0de81bf0156 0x37407180af00b2) (w 0x162410a83d5013a 0x17dc30586050c02 0x1dc06380010c12 0x5c0fe85e3025a))) (q (q (w 0x134a02cc0810406 0x23c304409d854e 0x16406b80e10002 0x178c096808103ba) (w 0xe409580c703fa 0x24a01cc1fd0bc6 0x16609686030802 0x77436580510861)) (q (w 0x153410785590986 0x19b424281630a8e 0xb2028c3d50802 0x6ec108816f02d6) (w 0x1814305860900a2 0x18040968603042a 0x33401a402d8002 0xf5401685fb00b2)))) (q (q (q (w 0x182401c85e30c02 0x8542c486050c16 0x5e0fe80170002 0x178c00b803f0255) (w 0x1a1200bc03903fa 0x404142402d83d2 0x29c0e58211041a 0x72c108816f02d6)) (q (w 0x7f42f18039002e 0x1d7c0318030802f 0x1b140b640318842 0x178c0b984210062) (w 0x146c00b841b03fa 0x1c540d84017802e 0x114299817d0c9e 0x11841d384010866))) (q (q (w 0x5bc053403187aa 0xc4300403982d6 0x182c30386050c06 0xc60f681630002) (w 0x181430180330c01 0xce0ee80010c0e 0x7b201fc0010c15 0xc4105803f0066)) (q (w 0x70c01c86a28063 0x45c01480e88067 0xf1c1f583ed0586 0x62c327852d0986) (w 0x14c36085450a9a 0x10041d38757027e 0x1804126846107aa 0x181c30285fd0c06))))) (q (q (q (q (w 0x1a8c0a880010c16 0xc40e481c30376 0x1b4c2fa402983da 0x17ec0af80d1085a) (w 0x3e408481ef01ba 0xc742fd4031818e 0x116000858900ea 0x129422f805d0431)) (q (w 0xa8c04640518942 0x1442af84c30862 0x7a402280e30ade 0x82c0ee8031049a) (w 0xa403b80390422 0x182c301840107aa 0xc600b86a30002 0x155419e829b0be9))) (q (q (w 0x17e42cd8219014a 0x1140f2811a808b 0x193c2fd83c9045e 0x15bc29987770a12) (w 0x58c0b881550586 0x116082840107aa 0x155c16385090c1d 0x6742cd805108b6)) (q (w 0x11410581dd03ca 0x1c7c0d885f9006a 0x1dc2c480310302 0x182c30184010052) (w 0xc600b86a30002 0x15841b082a90989 0x166c028856f0bf6 0x31c06f80e103ba)))) (q (q (q (w 0x3c4108820b03be 0x60c01c810d0212 0x21400c8189036e 0x180c20086a30062) (w 0x42ff860b0be6 0x2840148077002e 0xce01980318442 0xe62fd80d100a9)) (q (w 0x183c16381a90619 0x120422f805d0bf2 0x14cc29b85090ca2 0x6ec33682c3062a) (w 0x127a022c40107aa 0x272029c46506c6 0x97c19e4055854a 0x17427785f9014a))) (q (q (w 0x121422f849d063e 0x14dc28486510902 0x130402a84310a66 0x17f420081e101ea) (w 0x1140b385d30be2 0x166c02980510b62 0xe407180dd0ade 0x162420083d50376)) (q (w 0x70c126813f0396 0x7a402840398392 0x5c01c820f03ba 0x1004019802900ee) (w 0xc40e481c3049a 0x59c02a80f4802f 0x17ec1d080e30ade 0x11942338315063a))))))) (q (q (q (q (q (q (w 0x10c42408485053a 0x157426186510866 0x162409f80170abe 0x17f42f885d3049a) (w 0x7240e581c30376 0x420083d50062 0x5c0008602802f 0x7b411080a1007e)) (q (w 0x3ec0a740178462 0x7a40b5820a8053 0xce0e4810a8063 0x1a8a01cc2db0689) (w 0x5e00b803f8502 0x5a022c16f0255 0x70c34640178022 0x14e0e4802880a3))) (q (q (w 0x89a02ac3d50da5 0x18042fd85f5018a 0x31c00080350bee 0x82430440598442) (w 0x16602c800100c7 0x1d1203ac04d0add 0x16407180818002 0x16635184b9085a)) (q (w 0x2cc3438295014d 0x1a8c00b8059011f 0xae0b1802a80b3 0x6ec32b829f0119) (w 0x18042fd824d05ae 0xb5a046c5890c12 0x9dc126808d0396 0x5c00086090056)))) (q (q (q (w 0x88406386a300a6 0x17e41a785ea811b 0x142402e84ad08aa 0x1c441ff851108be) (w 0xf5414f86d3071a 0x180430185fb0bea 0x10b403b80010c12 0x4b4063808d0972)) (q (w 0x88400b80590d46 0x17600b86a3011e 0xb1c082829108a1 0x6418681b702fa) (w 0xe9c1ea80850396 0x181c30086030b12 0x17418a831d0002 0x2e43518059025a))) (q (q (w 0xb5c126408d83da 0x16240e580d70206 0x5c18a831d0002 0x2340a281ed0172) (w 0x1a8c02c812d00ee 0x884047805d002e 0x1d1202cc0170d46 0x1a8c25c8001085a)) (q (w 0x1a8c047805901c6 0x44413f4059802e 0x1a8c0b9842103a2 0x35200bc01700b2) (w 0xfc00b405983d6 0xfe1da8174802f 0x17e202ec13b01cd 0x654202408d8002))))) (q (q (q (q (w 0x84341800a811f 0x24e1ea815a8017 0x76204ec125024d 0x6040e240ab843e) (w 0x32636486b4815b 0x3560e382b90921 0x392070c0b507a1 0xfc405a40e78032)) (q (w 0x22a074c11507a2 0x8a078c0030012 0x54c074402384ae 0x316062833881d3) (w 0x22a07cc0010bdd 0x19f436d41038eaa 0xbfa034c06908c2 0xdb426c41058d12))) (q (q (w 0x2ec07c410b8246 0xc6c03e82fc8177 0x12dc010815e80fb 0x2bc03486088043) (w 0x6ec3a881cd0b12 0x37414a40698002 0x116207cc00f03de 0x63a088c19d0322)) (q (w 0x3e208ac4b70272 0x3e62ff824d0392 0xb3c30381110d92 0x17b435184b7058e) (w 0xddc2fc83790bee 0x63406241178002 0x18a410c83ad04b6 0x17e409c81e9029a)))) (q (q (q (w 0x140418040c58002 0x1e4052807f046a 0x6cc2cd82190c02 0x70c0c881e500f6) (w 0xd425b80c501f2 0x17dc2f686a301a6 0x182c1bb85f906f2 0x31608b81dd0002)) (q (w 0x166c2c485990c11 0x6440f280ed0076 0x7c07c813b033a 0x70408783b1022a) (w 0x12dc062860700d2 0x17b43518011006a 0x17e42f983790bee 0x7e000860b06ee))) (q (q (w 0xb414a80510499 0x147c301406981ba 0x181406981dd003e 0x17e42cd80a50022) (w 0x17b40348219006a 0xddc000860b0d46 0x7c0608074803f 0x435180d3006a)) (q (w 0x164059824c803f 0x1342b780e302f2 0xd400085ed003e 0x724025401f81a6) (w 0x16625b86ae8097 0x1caa034c1d30325 0x30618c838d0d12 0x3160f081e304b9)))))) (q (q (q (q (q (w 0x1ba069c25507c9 0x16a06ec2710276 0x120a024c049055e 0x6ec0e580c701a2) (w 0x3b600082d70d0e 0xac068801900c5 0x65407cc00100f6 0x26c13b80c70d26)) (q (w 0x4076824d0166 0xd3c257845f0096 0x43c010409b8966 0x3bc100800e81db) (w 0x79c0534115896e 0x26e04d805903d6 0x7ac0f380590229 0x1ddc04b4115877e))) (q (q (w 0x5c40e580070026 0x3bc007816302e6 0x2fc0154007896e 0x2243aa827507de) (w 0x31c02584b70106 0x69405981b704ee 0x26c08a8693032a 0x28c01f81c30362)) (q (w 0x4543498195034a 0x4e0e181b10136 0x4e00980010be5 0x87c10d822300d5) (w 0x129c023403f896e 0x39403280610342 0x5d40bf81f50366 0xa1c04780f8808f)))) (q (q (q (w 0x1a4c13b80b3018e 0xffc02580070386 0x18604d8115077e 0xe0c01780c301cd) (w 0x17403786c301ba 0x12c4237819f0762 0x254072402f896e 0xbc25381a1017a)) (q (w 0x5742ce402f8366 0x23c1d8834f01ba 0x18420a802f0302 0x11c0878163018e) (w 0x4343498153007e 0x70c13b81710026 0xffc02580070166 0x88404d8115077e))) (q (q (w 0xefc00381c30d26 0x26c08a804b07fe 0x34402a85f4800f 0x1b12009c6010c0a) (w 0x12dc04d800702d6 0x5c4067400783da 0x32c06381cb0422 0x14401680a6805f)) (q (w 0x31c14a802f007f 0xa5401f40478bc6 0x164053403f8bc6 0x181c0c080f88097) (w 0x1340d6807d059e 0x82c34985890ade 0xfc0f2812f01b2 0x144427f804b0386))))) (q (q (q (q (w 0x430583530712 0x178c00381ed008e 0x82c349802a809b 0x70c0c0811100f6) (w 0x8fc3bd810680ab 0x78c0d6811d04f2 0xb34241847f093e 0x181c2308087059e)) (q (w 0x294163833d00aa 0x61c026859b0c1e 0x14242e985f10096 0x194428985590a22) (w 0x182c1a983890a2a 0x1c0f680470002 0x13600085b10bc6 0x82c30081630125))) (q (q (w 0x440c887370c0a 0x18c0d68019010a 0xd4c026831701a2 0x12c0e180010c16) (w 0x178c00381ed008e 0x1360e5832e8033 0x1560b584b701a2 0x1660b584b70099)) (q (w 0xffc06d840f0025 0x180c12d813907f2 0x12dc0528199067a 0x166c0e780748027) (w 0xe042d880590026 0x1ca009c5f7035a 0x119c16880f50996 0x1f400e809108ca)))) (q (q (q (w 0x15bc2c480af0db6 0xc40e780d70376 0x17f409f80b1007e 0x13fc28e84bf0ba6) (w 0x4c17c85150ca2 0xd4c1c485110a12 0x762f180470c16 0x82c0d380c500fd)) (q (w 0x1b2401084bb042e 0x4400a80270c0a 0x12dc2c480af05fe 0x17f40b580ff01fa) (w 0x29417c85d30be2 0xb3c1688607009a 0x166c052860f067a 0x144c0b584b7003a))) (q (q (w 0x4c28a865109fe 0x1541c485110a12 0x11c00c860b06a6 0x16c42f1800703da) (w 0x4141c440138002 0x162405780cd046a 0x18042fb85b10bea 0x31c016802e802b)) (q (w 0x18c02c80148033 0x2341be837f0002 0x7607f80fd01da 0x8607f80fd01d9) (w 0x9e0b584b70191 0x72c0ae86570b11 0xc40e786050376 0xdfc2cd86010022)))))))) (q (q (q (q (q (q (w 0x742fc83610042 0x7b400980190c16 0x9c0008151000e 0x2d402f40078172) (w 0x1ec06a83b50302 0x18a00cc1c3021e 0x401585f906fa 0xa840f68013003b)) (q (w 0x4cc0ca8191016e 0x2e40a881b30e6e 0x5cc00e40218386 0x2e40a881ed0026) (w 0x17d411385f6803b 0x7e2013c0010c0a 0xd840ad402b8002 0x181430585f50b36))) (q (q (w 0x177c09783d30002 0xdf401383150056 0x5cc0b180b906fe 0x31c0108079003a) (w 0x4bc307859a804f 0x30428885890a12 0x17dc16782a901e6 0x182c2fc856f0b62)) (q (w 0xae00086050c0e 0xac38682df0e35 0x5c40b980790172 0x202015c0c70042) (w 0x5c4013802b0702 0x5a2013c0c7003a 0x6ac23983050132 0xac01380a08057)))) (q (q (q (w 0x840e18205003a 0x440ae4027818e 0x17d400a809f01be 0x18c2cd837f06c2) (w 0x430585f90bee 0x2e40a88013018e 0x9dc10581e50142 0x31c0108079004e)) (q (w 0x4411d40158386 0x82c0ce8149002a 0x21a00ac1c3004e 0x4c317862b035e) (w 0x44c088871903da 0xdf41848305010a 0x7940ce801505f2 0x9c13b820b03ba))) (q (q (w 0x840e180b902a2 0x6407b4013818e 0x3ec3338099002b 0x5cc05180c70042) (w 0x43c25b86a70256 0x10a00cc1c30026 0x574388857d0e52 0x9d41f481d500da)) (q (w 0x9e1e980b903da 0x42fa81850add 0x5741c685170986 0xc5419a82c501d2) (w 0x12bc013871907ba 0xf441e983ef07e2 0x40c00d8141079e 0x3ec05c808b01e2))))) (q (q (q (q (w 0x58c05181010cc2 0x1ec0c0819502e6 0x5c406380210032 0x4c08784b70256) (w 0x22400a40198386 0x28c0b98019060a 0x4c08786a70256 0x3ec25b80c70042)) (q (w 0x8ec00e40138386 0xbc0a4819d0cc2 0x1440128211041a 0x54408081c30026) (w 0x3a009c0b9000e 0x3e23e81cd0e76 0x1e00980070095 0x27401e40138d46))) (q (q (w 0x1c25c4015823e 0x1a8c2fa842d00ae 0x6600080bb0bda 0x1a409a82550251) (w 0x83200dc1810262 0x2ea00ec1c30292 0xdf401c40118022 0x960e3813c8043)) (q (w 0x5a013c013002d 0x5200bc027003e 0x5607d8017039a 0x7341ef80a90065) (w 0x3c00b401f802e 0x5600f8014801f 0x26412a810b0669 0x136405483d9036e)))) (q (q (q (w 0x7c029810900ee 0x1cec16b812d001e 0x7e00b81cd08fa 0x6040f9842b01c1) (w 0xa3407d872d004a 0x7340db81350032 0x11a40554027802e 0xec351401f803e)) (q (w 0x51c007801d033a 0x5c38381cd0422 0xa5402785e2803b 0x7600c801d02f2) (w 0x64071800100e9 0x1200ec01d006a 0x54012800f05ae 0x1600b81cd024e))) (q (q (w 0x3c351801f0051 0x84413b81eb0026 0x7400b81cd0d6a 0x4b4013800e8027) (w 0x73416b810f000e 0x1400a801d002e 0x4b2002c6a30026 0x4e351801d000e)) (q (w 0x65406a80d3091d 0x140e681f700a6 0x1a8c00e80070502 0x1ad200ac017026a) (w 0x4c26f801f84a6 0x6c0e6847d0e76 0x740038281002a 0x5a009c0170d46)))))) (q (q (q (q (w 0x5ac2d3401f803e 0x4c0968175003e 0x6dc03380150036 0xa0400b81cd026a) (w 0x4e351801d000e 0x5600b81cd01d5 0x135c14f84010da1 0x178426a84e70baa)) (q (w 0x183406380150bb2 0x6400d800f0062 0x4240028017039a 0xa0403b8013021a) (w 0x56351801d000e 0x65c11d819d02c1 0x740038281002a 0x73400280130d46))) (q (q (w 0x74003812d002e 0x43a140078d46 0x8401b40018032 0x93c141827d066a) (w 0x1242ef802300b6 0x3c23581570082 0x4240ce81f70016 0x7423e873b0476)) (q (w 0x1c0068003000a 0x84406f80d90d6a 0x400b81cd02e2 0x56409b81ee8007) (w 0x84406c80030292 0x5c0e681710d6a 0x1a8c0008007000a 0x7cc03883d08003)))) (q (w 0x5ac3a480ad01aa 0x1a8c095842b008a 0x641468135036e 0x5c0e6847d0e76) (w 0x40038009001a 0xc08786a28007 0x2ec2f680110002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h55 h59 h61 h79 h93 h95 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1643,Z2755,(R Z4059 u93 93)⟩,⟨Z541,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),Z541⟩,⟨(R u82 Z914 82),(R (R Z2196 u47 47) u59 59),Z3718,(R u82 Z914 82)⟩,⟨Z1265,(R u127 Z2425 127),Z3917,Z1265⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R Z1729 u2 2) 34),(R u127 Z2841 127),Z4120⟩,⟨Z617,Z2020,(R (R Z3199 u61 61) u64 64),Z617⟩,⟨(R u82 Z999 82),Z2250,Z3784,(R u82 Z999 82)⟩,⟨Z1337,(R Z2486 u128 128),Z3951,Z1337⟩⟩,⟨⟨Z276,Z1794,(R Z2907 u128 128),Z4160⟩,⟨Z720,Z2061,Z3328,Z720⟩,⟨(R u82 Z1103 82),Z2307,Z3839,(R u82 Z1103 82)⟩,⟨Z1415,(R u98 (R u82 Z2587 82) 98),(R Z3973 u79 79),Z1415⟩⟩,⟨⟨(R u65 Z434 65),Z1866,Z2966,(R u65 Z434 65)⟩,⟨Z822,Z2114,Z3546,Z822⟩,⟨(R (R Z1181 u71 71) u95 95),Z2345,Z3878,(R (R Z1181 u71 71) u95 95)⟩,⟨Z1519,Z2691,Z4016,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1653 u95 95),Z2769,(R Z4063 u93 93)⟩,⟨Z558,(R u98 Z1950 98),Z3112,Z558⟩,⟨Z948,Z2209,Z3733,Z948⟩,⟨(R u18 Z1290 18),(R (R Z2458 u47 47) u64 64),(R Z3924 u93 93),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1737 98),(R u127 Z2849 127),Z4124⟩,⟨Z653,Z2031,Z3221,Z653⟩,⟨(R u82 Z1011 82),Z2255,Z3791,(R u82 Z1011 82)⟩,⟨Z1370,Z2511,(R Z3961 u79 79),Z1370⟩⟩,⟨⟨(R u7 Z307 7),(R u98 Z1827 98),Z2920,Z4167⟩,⟨Z779,Z2065,Z3341,Z779⟩,⟨(R u82 Z1115 82),(R Z2325 u125 125),Z3860,(R u82 Z1115 82)⟩,⟨Z1425,(R (R Z2619 u55 55) u59 59),(R Z3977 u79 79),Z1425⟩⟩,⟨⟨(R u65 Z447 65),Z1886,Z2992,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2148 98),Z3632,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1203,Z2357,(R Z3897 u79 79),Z1203⟩,⟨Z1540,Z2699,Z4025,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1657 u95 95) u128 128),Z2794,Z4094⟩,⟨Z588,Z1985,(R (R Z3120 u123 123) u128 128),Z588⟩,⟨Z966,(R Z2221 u123 123),Z3758,Z966⟩,⟨(R u82 Z1319 82),Z2468,Z3931,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1752,(R (R Z2880 u55 55) u64 64),Z4135⟩,⟨Z671,Z2047,(R (R Z3226 u125 125) u128 128),Z671⟩,⟨Z1027,Z2266,Z3813,Z1027⟩,⟨(R (R Z1389 u95 95) u123 123),Z2538,(R (R Z3965 u79 79) u93 93),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z320 7),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),(R u7 Z320 7)⟩,⟨Z790,Z2077,Z3488,Z790⟩,⟨Z1129,Z2331,Z3864,Z1129⟩,⟨Z1432,(R Z2646 u123 123),Z3982,Z1432⟩⟩,⟨⟨Z471,Z1894,Z3003,Z471⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2157 98),Z3661,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1216,Z2368,Z3905,Z1216⟩,⟨(R u63 (R u31 Z1557 31) 63),Z2745,(R Z4051 u93 93),(R u63 (R u31 Z1557 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 (R u65 Z1689 65) 98),Z2805,Z4110⟩,⟨Z598,(R Z2009 u71 71),Z3177,Z598⟩,⟨(R u18 Z972 18),Z2230,Z3762,(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),Z2479,Z3942,(R u82 Z1329 82)⟩⟩,⟨⟨Z249,Z1766,Z2891,Z4139⟩,⟨Z697,Z2054,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z697⟩,⟨Z1053,(R (R Z2297 u47 47) u61 61),Z3829,Z1053⟩,⟨(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),(R Z3969 u79 79),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z372,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z372⟩,⟨Z817,Z2093,Z3496,Z817⟩,⟨(R (R Z1176 u71 71) u95 95),Z2338,Z3874,(R (R Z1176 u71 71) u95 95)⟩,⟨Z1452,Z2665,Z4000,Z1452⟩⟩,⟨⟨Z512,(R u34 Z1911 34),Z3016,Z512⟩,⟨(R u82 Z906 82),Z2170,Z3682,(R u82 Z906 82)⟩,⟨Z1225,(R u127 Z2414 127),Z3911,Z1225⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z2750 u125 125),(R Z4055 u93 93),(R u63 (R u31 Z1569 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1644,Z2757,(R Z4060 u93 93)⟩,⟨Z546,(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64),Z546⟩,⟨(R u82 (R Z916 u66 66) 82),Z2200,Z3719,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1277,(R Z2430 u79 79),Z3918,Z1277⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1731 98),(R u127 Z2843 127),Z4121⟩,⟨Z618,Z2021,(R (R Z3200 u61 61) u64 64),Z618⟩,⟨(R u82 Z1000 82),Z2252,Z3786,(R u82 Z1000 82)⟩,⟨Z1341,(R Z2487 u128 128),Z3952,Z1341⟩⟩,⟨⟨Z283,Z1795,(R Z2909 u128 128),Z4162⟩,⟨Z722,Z2062,Z3335,Z722⟩,⟨(R u82 Z1107 82),Z2309,Z3854,(R u82 Z1107 82)⟩,⟨Z1421,Z2594,(R Z3974 u79 79),Z1421⟩⟩,⟨⟨(R u65 Z440 65),Z1867,Z2968,(R u65 Z440 65)⟩,⟨Z823,Z2115,Z3582,Z823⟩,⟨Z1182,Z2348,Z3879,Z1182⟩,⟨Z1520,Z2695,(R Z4018 u93 93),Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1654 u95 95) u128 128),Z2776,(R Z4064 u93 93)⟩,⟨(R Z560 u79 79),Z1955,Z3117,(R Z560 u79 79)⟩,⟨Z952,(R Z2217 u123 123),Z3735,Z952⟩,⟨(R u18 Z1293 18),(R (R Z2459 u47 47) u64 64),Z3927,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1739 98),(R u127 Z2850 127),Z4130⟩,⟨(R (R Z665 u79 79) u93 93),Z2039,Z3222,(R (R Z665 u79 79) u93 93)⟩,⟨(R u82 Z1012 82),Z2257,Z3792,(R u82 Z1012 82)⟩,⟨Z1375,Z2513,(R Z3962 u79 79),Z1375⟩⟩,⟨⟨(R u7 Z308 7),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),(R u7 Z308 7)⟩,⟨Z781,Z2067,Z3418,Z781⟩,⟨(R u82 Z1119 82),(R Z2326 u125 125),Z3861,(R u82 Z1119 82)⟩,⟨Z1426,(R (R Z2620 u55 55) u59 59),(R Z3978 u79 79),Z1426⟩⟩,⟨⟨(R u65 Z449 65),Z1887,Z2994,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z3633,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1210,Z2358,Z3899,Z1210⟩,⟨Z1541,(R (R Z2721 u55 55) u61 61),Z4027,Z1541⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 (R u1 Z1666 1) 34),Z2801,Z4096⟩,⟨Z590,Z2005,(R Z3121 u123 123),Z590⟩,⟨Z967,(R Z2222 u123 123),Z3759,Z967⟩,⟨(R u82 Z1322 82),Z2470,Z3933,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1754,(R (R Z2881 u55 55) u64 64),Z4136⟩,⟨Z692,Z2051,(R (R Z3227 u125 125) u128 128),Z692⟩,⟨Z1039,Z2268,Z3826,Z1039⟩,⟨(R (R Z1390 u95 95) u123 123),Z2539,(R Z3966 u79 79),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z353,(R u98 Z1838 98),Z2948,Z353⟩,⟨Z792,Z2080,Z3489,Z792⟩,⟨Z1156,Z2332,Z3866,Z1156⟩,⟨Z1433,Z2647,(R Z3985 u93 93),Z1433⟩⟩,⟨⟨(R Z484 u2 2),Z1898,Z3004,(R Z484 u2 2)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2160 98),Z3665,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1217,Z2369,Z3906,Z1217⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z2747 u125 125),(R Z4052 u93 93),(R u63 (R u31 Z1563 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 (R u65 Z1692 65) 98),(R u127 Z2834 127),Z4115⟩,⟨Z612,(R Z2010 u71 71),Z3195,Z612⟩,⟨(R u18 Z981 18),Z2233,Z3763,(R u18 Z981 18)⟩,⟨(R u82 Z1331 82),(R Z2482 u128 128),(R Z3945 u93 93),(R u82 Z1331 82)⟩⟩,⟨⟨Z261,Z1777,Z2897,Z4140⟩,⟨Z700,Z2055,Z3317,Z700⟩,⟨Z1065,(R (R Z2299 u47 47) u61 61),Z3831,Z1065⟩,⟨Z1394,(R u98 (R u82 Z2577 82) 98),(R Z3970 u79 79),Z1394⟩⟩,⟨⟨(R Z402 u71 71),Z1852,(R Z2962 u123 123),(R Z402 u71 71)⟩,⟨Z818,Z2102,Z3500,Z818⟩,⟨(R Z1177 u95 95),Z2339,Z3875,(R Z1177 u95 95)⟩,⟨(R Z1472 u61 61),Z2678,Z4008,(R Z1472 u61 61)⟩⟩,⟨⟨Z516,Z1929,Z3017,Z516⟩,⟨(R u82 Z907 82),(R (R Z2191 u47 47) u59 59),Z3683,(R u82 Z907 82)⟩,⟨Z1226,(R u127 Z2416 127),Z3914,Z1226⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z2751 u125 125),(R Z4056 u93 93),(R u63 (R u31 Z1572 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1646,Z2767,(R Z4061 u93 93)⟩,⟨Z548,(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64),Z548⟩,⟨Z917,Z2203,Z3721,Z917⟩,⟨(R Z1286 u93 93),Z2435,(R Z3919 u79 79),(R Z1286 u93 93)⟩⟩,⟨⟨Z194,(R u98 Z1735 98),(R u127 Z2846 127),Z4122⟩,⟨Z622,Z2027,(R (R Z3201 u61 61) u64 64),Z622⟩,⟨(R u82 Z1007 82),Z2253,Z3787,(R u82 Z1007 82)⟩,⟨Z1355,Z2488,Z3959,Z1355⟩⟩,⟨⟨Z287,(R u34 Z1810 34),(R Z2910 u128 128),Z4163⟩,⟨(R u31 (R u7 Z741 7) 31),Z2063,Z3337,(R u31 (R u7 Z741 7) 31)⟩,⟨(R u82 Z1109 82),(R Z2323 u125 125),Z3858,(R u82 Z1109 82)⟩,⟨Z1423,(R (R Z2615 u55 55) u59 59),(R Z3975 u79 79),Z1423⟩⟩,⟨⟨(R u65 Z443 65),Z1875,Z2977,(R u65 Z443 65)⟩,⟨(R Z825 u79 79),(R u34 Z2126 34),Z3596,(R Z825 u79 79)⟩,⟨Z1198,Z2349,Z3881,Z1198⟩,⟨Z1538,Z2696,Z4021,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1655 u95 95) u128 128),Z2782,Z4086⟩,⟨Z565,Z1958,(R (R Z3118 u123 123) u128 128),Z565⟩,⟨Z960,(R Z2219 u123 123),Z3741,Z960⟩,⟨(R u18 Z1303 18),(R (R Z2460 u47 47) u64 64),Z3929,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 (R Z1745 u66 66) 98),(R u127 Z2852 127),Z4131⟩,⟨(R (R Z667 u79 79) u93 93),Z2042,(R (R Z3224 u125 125) u128 128),(R (R Z667 u79 79) u93 93)⟩,⟨Z1021,Z2258,Z3801,Z1021⟩,⟨Z1381,Z2525,(R Z3963 u79 79),Z1381⟩⟩,⟨⟨(R u7 Z309 7),(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),(R u7 Z309 7)⟩,⟨Z784,Z2070,Z3439,Z784⟩,⟨(R u82 Z1120 82),(R Z2328 u125 125),Z3862,(R u82 Z1120 82)⟩,⟨Z1427,(R Z2642 u123 123),(R Z3979 u79 79),Z1427⟩⟩,⟨⟨(R u65 Z450 65),Z1888,Z2995,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2152 98),Z3639,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1212,Z2363,Z3900,Z1212⟩,⟨Z1542,(R (R Z2722 u55 55) u61 61),(R Z4034 u93 93),Z1542⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u34 (R u1 Z1668 1) 34),Z2802,Z4100⟩,⟨Z592,(R Z2006 u71 71),(R (R Z3122 u123 123) u128 128),Z592⟩,⟨Z970,Z2223,Z3760,Z970⟩,⟨(R u82 Z1323 82),Z2474,Z3938,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1763,(R (R Z2883 u55 55) u64 64),Z4137⟩,⟨Z694,Z2052,(R Z3229 u128 128),Z694⟩,⟨Z1044,Z2271,Z3827,Z1044⟩,⟨(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),(R Z3967 u79 79),(R Z1391 u123 123)⟩⟩,⟨⟨(R u7 Z356 7),(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),(R u7 Z356 7)⟩,⟨Z795,Z2083,Z3491,Z795⟩,⟨Z1162,Z2333,Z3868,Z1162⟩,⟨Z1437,Z2652,(R Z3986 u93 93),Z1437⟩⟩,⟨⟨Z497,Z1900,Z3007,Z497⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2163 98),Z3677,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1222,Z2380,Z3907,Z1222⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z2748 u125 125),(R Z4053 u93 93),(R u63 (R u31 Z1566 31) 63)⟩⟩⟩,⟨⟨⟨Z158,(R u98 (R u65 Z1694 65) 98),(R u127 Z2837 127),Z4118⟩,⟨Z614,Z2011,Z3196,Z614⟩,⟨(R u18 Z985 18),Z2242,Z3764,(R u18 Z985 18)⟩,⟨(R u82 Z1332 82),(R Z2484 u128 128),Z3948,(R u82 Z1332 82)⟩⟩,⟨⟨Z262,Z1779,Z2901,Z4146⟩,⟨Z710,Z2057,Z3318,Z710⟩,⟨(R Z1074 u93 93),(R (R Z2300 u47 47) u61 61),Z3833,(R Z1074 u93 93)⟩,⟨Z1410,(R u98 (R u82 Z2583 82) 98),(R Z3971 u79 79),Z1410⟩⟩,⟨⟨(R Z403 u71 71),Z1854,(R (R Z2964 u123 123) u125 125),(R Z403 u71 71)⟩,⟨Z819,Z2103,Z3517,Z819⟩,⟨(R (R Z1179 u71 71) u95 95),Z2341,Z3876,(R (R Z1179 u71 71) u95 95)⟩,⟨Z1500,Z2681,Z4010,Z1500⟩⟩,⟨⟨Z519,(R u98 Z1932 98),Z3071,Z519⟩,⟨(R u82 Z910 82),(R (R Z2193 u47 47) u59 59),Z3686,(R u82 Z910 82)⟩,⟨Z1235,(R u127 Z2420 127),Z3915,Z1235⟩,⟨(R u63 (R u31 Z1573 31) 63),(R Z2752 u125 125),(R Z4057 u93 93),(R u63 (R u31 Z1573 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1649,Z2768,(R Z4062 u93 93)⟩,⟨Z554,(R u98 Z1948 98),Z3111,Z554⟩,⟨Z938,Z2205,Z3722,Z938⟩,⟨Z1288,(R (R Z2456 u47 47) u64 64),Z3921,Z1288⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u98 Z1736 98),(R u127 Z2847 127),Z4123⟩,⟨Z628,Z2030,Z3220,Z628⟩,⟨(R u82 Z1009 82),Z2254,Z3789,(R u82 Z1009 82)⟩,⟨Z1369,Z2499,Z3960,Z1369⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1826 98),(R Z2911 u128 128),Z4164⟩,⟨Z777,Z2064,Z3339,Z777⟩,⟨(R u82 Z1113 82),Z2324,Z3859,(R u82 Z1113 82)⟩,⟨Z1424,(R (R Z2616 u55 55) u59 59),(R Z3976 u79 79),Z1424⟩⟩,⟨⟨(R u65 Z446 65),Z1882,Z2978,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2145 98),Z3620,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1201,Z2356,Z3896,Z1201⟩,⟨Z1539,Z2697,Z4022,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1656 u95 95) u128 128),Z2783,Z4090⟩,⟨Z568,(R (R Z1979 u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z568⟩,⟨Z961,(R Z2220 u123 123),Z3756,Z961⟩,⟨(R u82 Z1316 82),Z2465,Z3930,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1746,Z2859,Z4132⟩,⟨(R (R Z668 u79 79) u93 93),Z2045,(R (R Z3225 u125 125) u128 128),(R (R Z668 u79 79) u93 93)⟩,⟨Z1023,Z2261,Z3803,Z1023⟩,⟨(R Z1388 u95 95),Z2537,(R Z3964 u79 79),(R Z1388 u95 95)⟩⟩,⟨⟨(R u7 Z310 7),(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),(R u7 Z310 7)⟩,⟨Z786,Z2076,Z3458,Z786⟩,⟨Z1126,Z2329,Z3863,Z1126⟩,⟨Z1429,(R Z2645 u123 123),(R Z3980 u79 79),Z1429⟩⟩,⟨⟨(R u65 Z452 65),Z1892,Z2998,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2154 98),Z3641,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1213,Z2367,(R Z3902 u93 93),Z1213⟩,⟨(R Z1551 u93 93),Z2733,(R Z4050 u93 93),(R Z1551 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 (R u1 Z1669 1) 34),Z2804,Z4102⟩,⟨Z596,(R Z2007 u71 71),(R Z3123 u128 128),Z596⟩,⟨(R u18 Z971 18),Z2229,Z3761,(R u18 Z971 18)⟩,⟨(R u82 Z1325 82),Z2476,(R Z3940 u79 79),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z244 u71 71),Z1765,(R (R Z2884 u55 55) u64 64),Z4138⟩,⟨Z695,Z2053,(R u127 Z3260 127),Z695⟩,⟨Z1052,Z2276,Z3828,Z1052⟩,⟨(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z3968 u79 79),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z369,(R u98 Z1840 98),(R (R Z2960 u123 123) u125 125),Z369⟩,⟨Z815,Z2091,Z3495,Z815⟩,⟨Z1168,Z2336,Z3873,Z1168⟩,⟨Z1439,Z2664,Z3992,Z1439⟩⟩,⟨⟨(R Z510 u66 66),Z1901,Z3015,(R Z510 u66 66)⟩,⟨(R u82 Z903 82),Z2166,Z3680,(R u82 Z903 82)⟩,⟨Z1223,(R u127 Z2411 127),Z3909,Z1223⟩,⟨(R u63 (R u31 Z1568 31) 63),Z2749,(R Z4054 u93 93),(R u63 (R u31 Z1568 31) 63)⟩⟩⟩,⟨⟨⟨Z187,(R u98 (R u65 Z1695 65) 98),(R u127 Z2840 127),Z4119⟩,⟨Z615,Z2019,(R (R Z3198 u61 61) u64 64),Z615⟩,⟨(R u82 Z997 82),Z2243,Z3765,(R u82 Z997 82)⟩,⟨(R u82 Z1334 82),(R Z2485 u128 128),Z3950,(R u82 Z1334 82)⟩⟩,⟨⟨Z263,Z1780,Z2904,Z4150⟩,⟨Z713,Z2060,Z3325,Z713⟩,⟨Z1076,(R (R Z2302 u47 47) u61 61),Z3835,Z1076⟩,⟨Z1414,(R u98 (R u82 Z2586 82) 98),(R Z3972 u79 79),Z1414⟩⟩,⟨⟨Z406,Z1860,Z2965,Z406⟩,⟨Z820,Z2112,Z3524,Z820⟩,⟨(R (R Z1180 u71 71) u95 95),Z2343,Z3877,(R (R Z1180 u71 71) u95 95)⟩,⟨Z1510,Z2682,Z4014,Z1510⟩⟩,⟨⟨Z521,(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),Z521⟩,⟨(R u82 Z912 82),(R (R Z2195 u47 47) u59 59),Z3716,(R u82 Z912 82)⟩,⟨Z1264,(R u127 Z2422 127),Z3916,Z1264⟩,⟨Z1606,Z2753,(R Z4058 u93 93),Z1606⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
