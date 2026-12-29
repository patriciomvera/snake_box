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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (lf 1417261) (lf 53331750412365) (lf 1630362445917470794)) (node (node (lf 3288473609) (lf 827422) (lf 3288473609) (lf 3288473609)) (lf 8929043885775664726162) (lf 16443482325) (lf 1085498367919390896)) (node (node (lf 119309428072601) (lf 15369502784) (lf 119309428072601) (lf 119309428072601)) (lf 68723570745373) (lf 1558295504352788506) (lf 16980541676)) (node (lf 123708011454617) (lf 7047028745) (lf 123709890961617) (lf 3457359))) (node (node (node (lf 4764917767) (lf 113259361976336) (lf 4764917767) (lf 4764917767)) (lf 401455) (lf 132506252353743) (lf 1941613)) (node (node (lf 10403094675) (lf 14362632278) (lf 10403094675) (lf 10403094675)) (lf 11437233557518980268054) (lf 122609976631447) (lf 1099011914909499570)) (node (node (lf 981870491076804746) (lf 16644595832) (lf 981870491076804746) (lf 981870491076804746)) (lf 12953452704) (lf 68725718605901) (lf 3383707)) (node (lf 1417385) (lf 58829979639883) (lf 8929260084949279064226) (lf 3318163))) (node (node (node (lf 1812045835) (lf 113259898847256) (lf 1812045835) (lf 1812045835)) (lf 62125695639569) (lf 63228026200147) (lf 139104127393965)) (node (node (lf 47830836387863) (lf 119858445107246) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023605) (lf 66526963769429) (lf 139104933028053)) (node (node (lf 990879889489084556) (lf 123159932829786) (lf 990879889489084556) (lf 990879889489084556)) (lf 1745097) (lf 139103053766813) (lf 3260709)) (node (lf 100617059360903) (lf 8634058123378647646346) (lf 128108608643239) (lf 3309929))) (node (node (node (lf 774704907479523466) (lf 123155772080156) (lf 774704907479523466) (lf 774704907479523466)) (lf 132504104607913) (lf 8929188018558074372242) (lf 8855513644349823500462)) (node (node (lf 963870386017198214) (lf 123157516910646) (lf 963870386017198214) (lf 963870386017198214)) (lf 136901614280857) (lf 136904298930389) (lf 136905574121688)) (node (node (lf 53330676293663) (lf 16242221170) (lf 53330676293663) (lf 53330676293663)) (lf 127007083520135) (lf 15101321423) (lf 3244351)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 66528037642313) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 62128917192783) (lf 131407546245323)) (node (node (lf 44533509398537) (lf 16107044894) (lf 44533509398537) (lf 44533509398537)) (lf 7852236853) (lf 1761367) (lf 64329148555347)) (node (node (lf 7969822190145161560200) (lf 133053792796736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 532511) (lf 121510733373595) (lf 1958111)) (node (lf 319523) (lf 13490512009) (lf 1013431976714764496) (lf 3359063))) (node (node (node (lf 13355786375) (lf 15369109520) (lf 13355786375) (lf 13355786375)) (lf 131403519221927) (lf 123709085556881) (lf 68727060930605)) (node (node (lf 12013723795) (lf 15436374118) (lf 12013723795) (lf 12013723795)) (lf 100617327796375) (lf 8191327264458147414166) (lf 68727597867123)) (node (node (lf 51131384602653) (lf 15369617486) (lf 51131384602653) (lf 51131384602653)) (lf 680003) (lf 68725987057741) (lf 3490065)) (node (lf 1876141) (lf 99739700883462732043010058) (lf 893029) (lf 3473761))) (node (node (node (lf 10403029131) (lf 15369175064) (lf 10403029131) (lf 10403029131)) (lf 97318524526737) (lf 63227757748243) (lf 9298226494919463764140)) (node (node (lf 47830836371475) (lf 126455514972206) (lf 47830836371475) (lf 47830836371475)) (lf 66524279021593) (lf 53332287234073) (lf 9298262528114529304756)) (node (node (lf 2080595991) (lf 136354072559706) (lf 2080595991) (lf 2080595991)) (lf 1026937276964864194) (lf 123709890863261) (lf 3211559)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 131407143526567) (lf 3441003))) (node (node (node (lf 5301739531) (lf 138548935098396) (lf 5301739531) (lf 5301739531)) (lf 8855301943827363070096) (lf 7852433491) (lf 1657386792527921232)) (node (node (lf 31338296188951) (lf 128655075131446) (lf 31338296188951) (lf 31338296188951)) (lf 136901614182553) (lf 136904298930329) (lf 1121530463204868280)) (node (node (lf 53328528777233) (lf 138553901154406) (lf 53328528777233) (lf 53328528777233)) (lf 127008023044231) (lf 1008928926708973774) (lf 3178821)) (node (lf 12416524425) (lf 122609573945547) (lf 132506789404841) (lf 3473779)))) (node (node (node (node (lf 1597579) (lf 83572547584016) (lf 1597579) (lf 1597579)) (lf 15906218155) (lf 62127843418129) (lf 131407411962027)) (node (node (lf 936845489248239752) (lf 11677319203) (lf 936845489248239752) (lf 936845489248239752)) (lf 12416622741) (lf 1540279456911376406) (lf 1666395090623021106)) (node (node (lf 50029725442059) (lf 14362894422) (lf 50029725442059) (lf 50029725442059)) (lf 1432179869500162078) (lf 999920078253867210) (lf 3227907)) (node (lf 1368227) (lf 14564270217) (lf 1013430876934635680) (lf 3490135))) (node (node (node (lf 891803995751907463) (lf 138548129792016) (lf 891803995751907463) (lf 891803995751907463)) (lf 130853696299178) (lf 132505178546321) (lf 132507057873101)) (node (node (lf 14161436819) (lf 16644333688) (lf 14161436819) (lf 14161436819)) (lf 101167352037526) (lf 999917328870719638) (lf 68727597867093)) (node (node (lf 85837127663781805736280076) (lf 123159664394326) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1728707) (lf 105181121517887267174711324) (lf 3522841)) (node (lf 88858040197222780681601030) (lf 129206509478091) (lf 2007269) (lf 3162467))) (node (node (node (lf 13624369291) (lf 10469228572) (lf 13624369291) (lf 13624369291)) (lf 132503030849705) (lf 133605361361107) (lf 16175194319)) (node (node (lf 100615582834823) (lf 136351119769646) (lf 100615582834823) (lf 100615582834823)) (lf 106115288719529) (lf 136903762043093) (lf 1693419988130267224)) (node (node (lf 18144022470681) (lf 128657893703776) (lf 18144022470681) (lf 18144022470681)) (lf 56630687899719) (lf 9298167940976811344076) (lf 3211569)) (node (lf 3288670247) (lf 14832738507) (lf 1044962122311188646) (lf 3309933))) (node (node (node (lf 5301985297) (lf 12214255646) (lf 5301985297) (lf 5301985297)) (lf 100617462112403) (lf 102762974726248130400632852) (lf 132507192107217)) (node (node (lf 84628054252200188107210760) (lf 138550679928886) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12013887643) (lf 9150562459341049888920) (lf 68727329235005)) (node (node (lf 53330676293657) (lf 133057014022256) (lf 53330676293657) (lf 53330676293657)) (lf 8486466154191170060422) (lf 1585320401323032608) (lf 3162439)) (node (lf 10994466657705893576714) (lf 131405532717255) (lf 136905372803241) (lf 3408249)))) (node (node (node (node (lf 1105927) (lf 95667175669776) (lf 1105927) (lf 1105927)) (lf 1062946280693907596) (lf 123709085573325) (lf 1071986469458690218)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 119311441748119) (lf 133605898215603)) (node (node (lf 10537361547) (lf 15436636262) (lf 10537361547) (lf 10537361547)) (lf 106115288670369) (lf 999919527894007962) (lf 3350935)) (node (lf 10773348927599370633250) (lf 50033081294923) (lf 106994141352965631956762658) (lf 3440987))) (node (node (node (lf 756688309946753158) (lf 95667712540696) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695688745) (lf 8855446076609772716176) (lf 130307900154029)) (node (node (lf 954848893111279762) (lf 11677491246) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737953558553) (lf 66526963769431) (lf 136905641320629)) (node (node (lf 121506572230797) (lf 131955757547606) (lf 121506572230797) (lf 121506572230797)) (lf 1646787) (lf 139103053766869) (lf 3522845)) (node (lf 127005338443943) (lf 129206509461643) (lf 1612345848116297766) (lf 3408231))) (node (node (node (lf 24740957921293) (lf 105563585773596) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766673) (lf 120410953375891) (lf 16040943791)) (node (node (lf 118209782145159) (lf 13087719478) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297257) (lf 123709622509721) (lf 136905641238745)) (node (node (lf 35736342749209) (lf 138553498501216) (lf 35736342749209) (lf 35736342749209)) (lf 118211393167559) (lf 9298154428528259072156) (lf 3522871)) (node (lf 7046897705) (lf 15906513101) (lf 66528037642343) (lf 3441009))) (node (node (node (lf 9961593105864873558022) (lf 13825064990) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 12282388627) (lf 14295916693) (lf 132507057660081)) (node (node (lf 119307280507029) (lf 117660629778496) (lf 119307280507029) (lf 119307280507029)) (lf 1392794) (lf 51133398278219) (lf 1711436585662906428)) (node (node (lf 123705863938193) (lf 138555109113976) (lf 123705863938193) (lf 123705863938193)) (lf 4899528713) (lf 123710025212113) (lf 3457357)) (node (lf 11745452171) (lf 1071978771065200842) (lf 8855486620552901755048) (lf 3506553))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3391869) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 62127843434573) (lf 1630362445917470762)) (node (node (lf 3288604689) (lf 1875998) (lf 3288604689) (lf 3288604689)) (lf 1482805) (lf 14832803989) (lf 1085498367650955440)) (node (node (lf 7969822190145161576596) (lf 126456722931776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11658630518499183001628) (lf 122610379350227) (lf 16980541660)) (node (lf 123708011454609) (lf 14027399367) (lf 123709890961569) (lf 3490127))) (node (node (node (lf 4765048839) (lf 117657408552976) (lf 4765048839) (lf 4765048839)) (lf 385063) (lf 123709085573265) (lf 68727060930667)) (node (node (lf 12013707411) (lf 14631067738) (lf 12013707411) (lf 12013707411)) (lf 101717107957927) (lf 118211661586583) (lf 1099011914909499570)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 106115221553312) (lf 68725718605853) (lf 3211535)) (node (lf 1482921) (lf 50033081278475) (lf 8929278099347788546210) (lf 3375457))) (node (node (node (lf 614411) (lf 117657945423896) (lf 614411) (lf 614411)) (lf 62126769446929) (lf 63227623530515) (lf 9298240007368016167116)) (node (node (lf 30238247673863) (lf 123156980039726) (lf 30238247673863) (lf 30238247673863)) (lf 66524279119897) (lf 53332287332377) (lf 139104933028021)) (node (node (lf 990878240020267148) (lf 15369715802) (lf 990878240020267148) (lf 990878240020267148)) (lf 1745101) (lf 139103322218709) (lf 3309861)) (node (lf 127005875364007) (lf 8634058124478159274122) (lf 131407277777063) (lf 3342697))) (node (node (node (lf 918820095555379338) (lf 15369207836) (lf 918820095555379338) (lf 918820095555379338)) (lf 132503030800529) (lf 8929206032956583854226) (lf 1974385)) (node (node (lf 963870385950048390) (lf 12214640694) (lf 963870385950048390) (lf 963870385950048390)) (lf 106115288604825) (lf 123709622493337) (lf 136905574121656)) (node (node (lf 18143888220177) (lf 16644874360) (lf 18143888220177) (lf 18143888220177)) (lf 127008023109831) (lf 14967070935) (lf 3350935)) (node (lf 12416589993) (lf 1695823) (lf 66528037642281) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 53331750412305) (lf 131407546245291)) (node (node (lf 82209907429036952849055752) (lf 16241279006) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12416622771) (lf 48934106587207) (lf 1666395641519816786)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (lf 450607) (lf 122610245066907) (lf 1949918)) (node (lf 352291) (lf 14564335817) (lf 1013431976714764448) (lf 3408215))) (node (node (node (lf 11208417415) (lf 131951059927056) (lf 11208417415) (lf 11208417415)) (lf 131403384971431) (lf 132505178579089) (lf 110016382146554406048989228)) (node (node (lf 14161207443) (lf 15704809578) (lf 14161207443) (lf 14161207443)) (lf 828762948696850582) (lf 999917878962176150) (lf 66528306159701)) (node (node (lf 51131384569877) (lf 128656685744206) (lf 51131384569877) (lf 51131384569877)) (lf 811075) (lf 68725987057693) (lf 3522833)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 1876195) (lf 3490145))) (node (node (node (lf 11476770955) (lf 128653061865496) (lf 11476770955) (lf 11476770955)) (lf 132503030849709) (lf 102158438020455122562727954) (lf 9298240007367613317292)) (node (node (lf 47830836371463) (lf 128654538260526) (lf 47830836371463) (lf 47830836371463)) (lf 106115288719541) (lf 66526963769369) (lf 9298276040562678857908)) (node (node (lf 253979) (lf 138553095848026) (lf 253979) (lf 253979)) (lf 1630279) (lf 139103322218653) (lf 3309863)) (node (lf 8486285992611741450374) (lf 5436448781) (lf 127008828350631) (lf 3457387))) (node (node (node (lf 5301739527) (lf 286750) (lf 5301739527) (lf 5301739527)) (lf 1466419) (lf 5704933397) (lf 1657386792527921200)) (node (node (lf 84626873552489231146975240) (lf 131953610063926) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 7084382990303170461848) (lf 136903761928345) (lf 2072701)) (node (node (lf 53330676293661) (lf 131957099724906) (lf 53330676293661) (lf 53330676293661)) (lf 8486466157489772093634) (lf 1843297) (lf 3227973)) (node (lf 15637881001) (lf 131405666967755) (lf 136904835915977) (lf 3506547)))) (node (node (node (node (lf 1335443) (lf 85771570872336) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 62128917192777) (lf 131407411765419)) (node (node (lf 936845490254913676) (lf 11678277678) (lf 936845490254913676) (lf 936845490254913676)) (lf 16443187381) (lf 1540278906820018198) (lf 134706483716307)) (node (node (lf 50029859659787) (lf 14631329882) (lf 50029859659787) (lf 50029859659787)) (lf 1581121) (lf 999920078253867162) (lf 3260675)) (node (lf 1400995) (lf 15638012041) (lf 1859683) (lf 3539287))) (node (node (node (lf 13745036271623) (lf 85772107743256) (lf 13745036271623) (lf 13745036271623)) (lf 130853696299174) (lf 132506252353681) (lf 132507057873069)) (node (node (lf 15944596496403) (lf 16912769148) (lf 15944596496403) (lf 15944596496403)) (lf 100617260679318) (lf 1777753) (lf 68727597867061)) (node (node (lf 85837127663781805736230924) (lf 15369683030) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1859779) (lf 123709890978005) (lf 3244315)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 1892455) (lf 3309923))) (node (node (node (lf 13624500363) (lf 10940022812) (lf 13624500363) (lf 13624500363)) (lf 106114751783057) (lf 120410819158163) (lf 16175194287)) (node (node (lf 118207768879239) (lf 138550143057966) (lf 118207768879239) (lf 118207768879239)) (lf 106115288719513) (lf 119311441764505) (lf 1693419988130267192)) (node (node (lf 35736342749213) (lf 131956428636256) (lf 35736342749213) (lf 35736342749213)) (lf 56630687948871) (lf 8265136760400524181660) (lf 3162419)) (node (lf 3825541159) (lf 15906480331) (lf 1071984270166769830) (lf 3285391))) (node (node (node (lf 5301854219) (lf 12885426206) (lf 5301854219) (lf 5301854219)) (lf 133602945179827) (lf 14564368595) (lf 132507192074449)) (node (node (lf 84628054252200188107194376) (lf 12885450816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11946770586) (lf 9150593986187843141784) (lf 68726792364093)) (node (node (lf 53330676293649) (lf 136355548954736) (lf 53330676293649) (lf 53330676293649)) (lf 8486466157489704943750) (lf 1585320401054597152) (lf 3342663)) (node (lf 11745468587) (lf 8781650092566125297862) (lf 136904835670185) (lf 3424633)))) (node (node (node (node (lf 188423) (lf 100065222246416) (lf 188423) (lf 188423)) (lf 1433647) (lf 132505178595533) (lf 1071986469458493610)) (node (node (lf 3422724115) (lf 12886237248) (lf 3422724115) (lf 3422724115)) (lf 3825655859) (lf 122610110881943) (lf 134156727894226)) (node (node (lf 14698127515) (lf 15705071722) (lf 14698127515) (lf 14698127515)) (lf 106115221553312) (lf 1810525) (lf 3449251)) (node (lf 1384611) (lf 58829174317131) (lf 106994141370980030466244642) (lf 3473755))) (node (node (node (lf 900812294115631238) (lf 100065759117336) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446959) (lf 1728595) (lf 139104396091597)) (node (node (lf 954862087250813074) (lf 13087653934) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524816023607) (lf 53332287348761) (lf 139104664576213)) (node (node (lf 720662262378037388) (lf 133055269191766) (lf 720662262378037388) (lf 720662262378037388)) (lf 1679555) (lf 121510733455517) (lf 3178789)) (node (lf 100616656707719) (lf 129207314768011) (lf 1612345848116068390) (lf 3424615))) (node (node (node (lf 42333143965709) (lf 13087506460) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607917) (lf 133605092909203) (lf 16040911055)) (node (node (lf 819738705199775878) (lf 113261912113206) (lf 819738705199775878) (lf 819738705199775878)) (lf 136901614297241) (lf 136903762043081) (lf 136905641238713)) (node (node (lf 53328528793625) (lf 15436914790) (lf 53328528793625) (lf 53328528793625)) (lf 113812943986823) (lf 9298167940976408625308) (lf 3244349)) (node (lf 11879653543) (lf 15906611405) (lf 62129454243913) (lf 3457393))) (node (node (node (lf 1187857) (lf 14362001438) (lf 1187857) (lf 1187857)) (lf 16308953267) (lf 14832836821) (lf 1085498367919587536)) (node (node (lf 101715631349911) (lf 119859653066816) (lf 101715631349911) (lf 101715631349911)) (lf 11946770586) (lf 1558296054712647754) (lf 1711436585126035516)) (node (lf 123708011454621) (lf 5973352521) (lf 123710025212065) (lf 3359055)) (node (lf 15772016811) (lf 1071978771065200838) (lf 9150634525732254580904) (lf 3539321))))) (node (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 53331750412361) (lf 1630362445917274154)) (node (node (lf 26939175837705) (lf 15435874334) (lf 26939175837705) (lf 26939175837705)) (lf 7852171315) (lf 16443416725) (lf 1085497268139327664)) (node (node (lf 7969822186296669536392) (lf 128655746220096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 532535) (lf 122610379350171) (lf 16980476124)) (node (lf 864779649611399312) (lf 14564270279) (lf 123709890896033) (lf 3342675))) (node (node (node (lf 10134560903) (lf 119856431841296) (lf 10134560903) (lf 10134560903)) (lf 97318524510375) (lf 132505178595473) (lf 62129722712109)) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (lf 101717107957911) (lf 122609976533143) (lf 133605831098546)) (node (node (lf 33537319477275) (lf 119860592590926) (lf 33537319477275) (lf 33537319477275)) (lf 581699) (lf 68725987057749) (lf 3244303)) (node (lf 1876137) (lf 58829174300683) (lf 827491) (lf 3408225))) (node (node (node (lf 5033385995) (lf 119856968712216) (lf 5033385995) (lf 5033385995)) (lf 91880723694654925561987088) (lf 63228026216531) (lf 9298240007368016167084)) (node (node (lf 47830433718279) (lf 11677769774) (lf 47830433718279) (lf 47830433718279)) (lf 66524816023593) (lf 66526426865689) (lf 9298276040563618513076)) (node (node (lf 990879889489035404) (lf 128657491050586) (lf 990879889489035404) (lf 990879889489035404)) (lf 1876173) (lf 123709890928797) (lf 3326245)) (node (lf 127005338427527) (lf 1679437) (lf 128108608413863) (lf 3359083))) (node (node (node (lf 918828891648401546) (lf 131951865233436) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607889) (lf 1744981) (lf 62129722695729)) (node (node (lf 1253401) (lf 15369420854) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 136903762026649) (lf 136905573990584)) (node (node (lf 35736342732825) (lf 16913309820) (lf 35736342732825) (lf 35736342732825)) (lf 118211393151111) (lf 14967070927) (lf 3522881)) (node (lf 11879653513) (lf 44535523139655) (lf 108807751456828358694338600) (lf 3391859)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 62127843434513) (lf 130307900334251)) (node (node (lf 114910844559501) (lf 16643981342) (lf 114910844559501) (lf 114910844559501)) (lf 12148170901) (lf 1540279456911474758) (lf 1666395641519816754)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 450591) (lf 122610245001371) (lf 3162371)) (node (lf 417827) (lf 15638077641) (lf 1013431976714698912) (lf 3424599))) (node (node (node (lf 13355901063) (lf 133050571571216) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 132506252353737) (lf 110016824868412175078228012)) (node (node (lf 12013756563) (lf 16107462768) (lf 12013756563) (lf 12013756563)) (lf 101167352135846) (lf 972895731106496662) (lf 66528306159669)) (node (node (lf 51131384569869) (lf 131955220676686) (lf 51131384569869) (lf 51131384569869)) (lf 1630403) (lf 68725718556701) (lf 3473689)) (node (lf 1026919682631073954) (lf 99740291233316286277107722) (lf 1908965) (lf 3514795))) (node (node (node (lf 13624254603) (lf 136349643374616) (lf 13624254603) (lf 13624254603)) (lf 106114751783081) (lf 120410953392339) (lf 16175194347)) (node (node (lf 100615582834835) (lf 131953073193006) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974297) (lf 66526426767385) (lf 2039929)) (node (node (lf 253975) (lf 15369764960) (lf 253975) (lf 253975)) (lf 47834058006599) (lf 139103053717661) (lf 3162411)) (node (lf 8486322021408760414342) (lf 100344827939109294114947084) (lf 1071984270166999238) (lf 3506539))) (node (node (node (lf 3154370577) (lf 1335326) (lf 3154370577) (lf 3154370577)) (lf 11289650596080848748562) (lf 6241853525) (lf 1657386792527724592)) (node (node (lf 84628054144109948558278664) (lf 133053121708086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 9150418326558640242840) (lf 8265118743802991411352) (lf 68727329366109)) (node (node (lf 35736342700049) (lf 136355146301546) (lf 35736342700049) (lf 35736342700049)) (lf 7896134315035445444742) (lf 1585320401323098192) (lf 3293509)) (node (lf 8560118009301034123400) (lf 131405666967751) (lf 136904835915945) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 9663922192) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 62127843385361) (lf 129207851638955)) (node (node (lf 936845490254913672) (lf 12214255651) (lf 936845490254913672) (lf 936845490254913672)) (lf 16443154581) (lf 122610110882003) (lf 134706483716275)) (node (node (lf 10404368998033136959498) (lf 15033983072) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 4362543153) (lf 999920078253801626) (lf 3293443)) (node (lf 1466531) (lf 8560262142083443769480) (lf 63229100089443) (lf 3359067))) (node (node (node (lf 22541666230281) (lf 10200793112) (lf 22541666230281) (lf 22541666230281)) (lf 130853629149350) (lf 8265082710607389065360) (lf 139104127639757)) (node (node (lf 29139004497941) (lf 100067235512366) (lf 29139004497941) (lf 29139004497941)) (lf 1515577) (lf 53332287348821) (lf 139104933028083)) (node (node (lf 121506840682651) (lf 126458199326806) (lf 121506840682651) (lf 121506840682651)) (lf 630857) (lf 123709890977997) (lf 3277083)) (node (lf 100617059377319) (lf 129207314800843) (lf 57731273482311) (lf 3342691))) (node (node (node (lf 909820593553113227) (lf 95667980976156) (lf 909820593553113227) (lf 909820593553113227)) (lf 132504104607919) (lf 133604958691475) (lf 16040943847)) (node (node (lf 118209782161559) (lf 105565330604086) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184567) (lf 123709622509769) (lf 1693419988130136120)) (node (node (lf 53328528793629) (lf 133055940280416) (lf 53328528793629) (lf 53328528793629)) (lf 47834057990151) (lf 9298167940976811344028) (lf 3309875)) (node (lf 3825606697) (lf 13758980237) (lf 1071983720075411622) (lf 3375473))) (node (node (node (lf 5301985311) (lf 548894) (lf 5301985311) (lf 5301985311)) (lf 12148170899) (lf 14832804051) (lf 132507057856721)) (node (node (lf 88520954929301) (lf 13087801408) (lf 88520954929301) (lf 88520954929301)) (lf 1458346) (lf 9150593986187708924056) (lf 1711436585663037532)) (node (node (lf 106113677893785) (lf 138554572243056) (lf 106113677893785) (lf 106113677893785)) (lf 1646665) (lf 12986944727638820388896) (lf 3162443)) (node (lf 11611234443) (lf 999913480378728646) (lf 9150666052579048063176) (lf 3449251)))) (node (node (node (node (lf 581639) (lf 105562780467216) (lf 581639) (lf 581639)) (lf 3288719403) (lf 123709085573321) (lf 1062978719843958954)) (node (node (lf 1812127763) (lf 1597603) (lf 1812127763) (lf 1812127763)) (lf 3691405351) (lf 119311441649815) (lf 134156727894194)) (node (node (lf 14698111123) (lf 16107724912) (lf 14698111123) (lf 14698111123)) (lf 12953518256) (lf 68725987057755) (lf 3482023)) (node (lf 1417379) (lf 58829979623499) (lf 133606435250403) (lf 3490139))) (node (node (node (lf 900812294652502150) (lf 105563317338136) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688721) (lf 50033618231379) (lf 139104396091565)) (node (node (lf 954862087519248530) (lf 113261375242286) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772715033) (lf 66526426882121) (lf 139104664576181)) (node (node (lf 8117288054694580748428) (lf 136353804124246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1745091) (lf 139103053766861) (lf 3195173)) (node (lf 127005875314855) (lf 8043708269824413548682) (lf 1612345298024710182) (lf 3457383))) (node (node (node (lf 86321394720907) (lf 117658213859356) (lf 86321394720907) (lf 86321394720907)) (lf 132503030833297) (lf 133605361344659) (lf 16040911023)) (node (node (lf 963853893275631750) (lf 117659958689846) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115288703129) (lf 119311441666201) (lf 136905641107641)) (node (node (lf 35736342749201) (lf 15705350250) (lf 35736342749201) (lf 35736342749201)) (lf 127008023060679) (lf 15101321435) (lf 3277117)) (node (lf 12416524455) (lf 14832738445) (lf 62129454243881) (lf 3482023))) (node (node (node (lf 3288473613) (lf 14630469662) (lf 3288473613) (lf 3288473613)) (lf 133602945163411) (lf 16443449557) (lf 1085498367919587504)) (node (node (lf 119307817394327) (lf 123158187999296) (lf 119307817394327) (lf 119307817394327)) (lf 68723839311901) (lf 1558296054712647706) (lf 139104664527069)) (node (lf 106113677861009) (lf 7047094345) (lf 123710025179297) (lf 3408207)) (node (lf 15771984011) (lf 1071978770998051014) (lf 9150666052578913616040) (lf 3187075))))) (node (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 62127843434569) (lf 1630361895557480490)) (node (node (lf 44531361882121) (lf 15704342558) (lf 44531361882121) (lf 44531361882121)) (lf 4094107701) (lf 9003002018649834406036) (lf 1990771)) (node (node (lf 7969822190145161576584) (lf 131954281152576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 532527) (lf 121510733439131) (lf 139104597410012)) (node (lf 1008894837687255184) (lf 15638012103) (lf 123709622460577) (lf 3391829))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 131403519221931) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 10403111059) (lf 1876131) (lf 10403111059) (lf 10403111059)) (lf 101717107859607) (lf 999917878962176198) (lf 2007157)) (node (node (lf 15944730714125) (lf 123159127523406) (lf 15944730714125) (lf 15944730714125)) (lf 614467) (lf 53332555767837) (lf 3457297)) (node (lf 1482925) (lf 58829979607051) (lf 860261) (lf 3440993))) (node (node (node (lf 5033517067) (lf 123155503644696) (lf 5033517067) (lf 5033517067)) (lf 106114751783085) (lf 50033618214931) (lf 8855504637150434525356)) (node (node (lf 47832447000599) (lf 15369355310) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023577) (lf 66526963769417) (lf 9150688575524852891828)) (node (node (lf 2214846491) (lf 131956025983066) (lf 2214846491) (lf 2214846491)) (lf 1876181) (lf 139103322218701) (lf 3162407)) (node (lf 127005875298439) (lf 6241755211) (lf 131407143526599) (lf 3391851))) (node (node (node (lf 918828892453707914) (lf 136349911810076) (lf 918828892453707914) (lf 918828892453707914)) (lf 8855234388183685070992) (lf 5973385299) (lf 62129454063665)) (node (node (lf 48929945346069) (lf 126456051843126) (lf 48929945346069) (lf 48929945346069)) (lf 136902151184537) (lf 136904298930377) (lf 136904768684216)) (node (node (lf 53328528777241) (lf 133056342933606) (lf 53328528777241) (lf 53328528777241)) (lf 127007486173319) (lf 14967038159) (lf 3547567)) (node (lf 15637815465) (lf 1504246261309063238) (lf 136905372803303) (lf 3424627)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (lf 11611234445) (lf 62128917192781) (lf 130307900137643)) (node (node (lf 114910844559497) (lf 16912449566) (lf 114910844559497) (lf 114910844559497)) (lf 16443154611) (lf 1540279456911474710) (lf 1666395641519685682)) (node (node (lf 50029725442067) (lf 13826023502) (lf 50029725442067) (lf 50029725442067)) (lf 385055) (lf 120410684874907) (lf 3195139)) (node (lf 811043) (lf 15638143177) (lf 1013431976446263456) (lf 3473751))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (lf 1071953480082866342) (lf 123709085524113) (lf 139104396091627)) (node (node (lf 14161240211) (lf 16241680498) (lf 14161240211) (lf 14161240211)) (lf 101167352135830) (lf 999917878962077846) (lf 68727329415221)) (node (node (lf 85837127663781805736280084) (lf 138552290541646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1663171) (lf 68725718491165) (lf 3490073)) (node (lf 1368103) (lf 120410416455883) (lf 1941733) (lf 3539297))) (node (node (node (lf 11476885643) (lf 138548666662936) (lf 11476885643) (lf 11476885643)) (lf 97318524493969) (lf 133605092925651) (lf 16175194343)) (node (node (lf 118207768879251) (lf 133052584837166) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297269) (lf 123709622509781) (lf 66528306077785)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 56630151028807) (lf 139103053652125) (lf 3309867)) (node (lf 1384489) (lf 14027432139) (lf 1071984270166999206) (lf 3178861))) (node (node (node (lf 5301854225) (lf 11677319198) (lf 5301854225) (lf 5301854225)) (lf 12282405043) (lf 7852499029) (lf 1657386792259289136)) (node (node (lf 84628054252200188107210772) (lf 136351656640566) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405299277976) (lf 9150593986187843240088) (lf 68727329366077)) (node (node (lf 53328528744465) (lf 138554169589866) (lf 53328528744465) (lf 53328528744465)) (lf 8486430125394151096454) (lf 1585320401323098144) (lf 3342661)) (node (lf 1400875) (lf 122609439695047) (lf 136905372803273) (lf 3375481)))) (node (node (node (node (lf 873787397950750854) (lf 10939924496) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906218125) (lf 62128917192721) (lf 1071986469458690250)) (node (node (lf 7674638256168252833928) (lf 12215148598) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098979476296319124) (lf 119311441748167) (lf 134706483585203)) (node (node (lf 10537361555) (lf 1876163) (lf 10537361555) (lf 10537361555)) (lf 11806208974138999439392) (lf 990912328639266970) (lf 3326211)) (node (lf 1859747) (lf 1663051) (lf 106993846205060452603936802) (lf 3391835))) (node (node (node (lf 40133852274697) (lf 10939990040) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 8855378520966094717072) (lf 139104127639725)) (node (node (lf 46731190542357) (lf 105564793733166) (lf 46731190542357) (lf 46731190542357)) (lf 31339772813337) (lf 53332287348809) (lf 136905641320661)) (node (node (lf 121506572230805) (lf 128657222615126) (lf 121506572230805) (lf 121506572230805)) (lf 11953940565911115726914) (lf 139103322218715) (lf 3490077)) (node (lf 96218610196615) (lf 120410416439435) (lf 1612345848116297798) (lf 3359079))) (node (node (node (lf 15944059559947) (lf 100066027552796) (lf 15944059559947) (lf 15944059559947)) (lf 132503030849681) (lf 133605361377491) (lf 16040943823)) (node (node (lf 118209782145171) (lf 12214362166) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 136904298930391) (lf 1693419987324829752)) (node (node (lf 18144022437905) (lf 136354475212896) (lf 18144022437905) (lf 18144022437905)) (lf 98531217785703672605851654) (lf 9298167940976811278492) (lf 3326259)) (node (lf 7046832169) (lf 14832771277) (lf 1908841) (lf 3408241))) (node (node (node (lf 9961593105863934033926) (lf 1597470) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 16308936883) (lf 16443416787) (lf 132507057856689)) (node (node (lf 101715094462613) (lf 113262583201856) (lf 101715094462613) (lf 101715094462613)) (lf 1458330) (lf 1794139) (lf 1711436585663037500)) (node (node (lf 106113677893777) (lf 136355683172466) (lf 106113677893777) (lf 106113677893777)) (lf 7047028807) (lf 123710025212121) (lf 3342667)) (node (lf 15772000427) (lf 1071971074416656582) (lf 9150666052579048063144) (lf 3473785)))) (node (node (node (node (lf 2617434119) (lf 13087408144) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 132505178595529) (lf 1071985919098699946)) (node (node (lf 5570224147) (lf 13825761358) (lf 5570224147) (lf 5570224147)) (lf 3691405335) (lf 122609976631495) (lf 134156727763122)) (node (node (lf 14698111115) (lf 16241942642) (lf 14698111115) (lf 14698111115)) (lf 12953518240) (lf 53332555816989) (lf 3547567)) (node (lf 1482915) (lf 58829040082955) (lf 8634112179769926238370) (lf 3244381))) (node (node (node (lf 1138699) (lf 13087473688) (lf 1138699) (lf 1138699)) (lf 62125695672337) (lf 63227757764691) (lf 132507057627309)) (node (node (lf 1237015) (lf 117659421818926) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 66526426882073) (lf 134706483601589)) (node (node (lf 990879889489084564) (lf 138552827412566) (lf 990879889489084564) (lf 990879889489084564)) (lf 1679561) (lf 121510733389981) (lf 3227941)) (node (lf 127004935774343) (lf 8634004080183119200394) (lf 128108608643271) (lf 3506535))) (node (node (node (lf 95118293082253) (lf 119857237147676) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 8043744303020015894674) (lf 16040714415)) (node (node (lf 963870386017198226) (lf 119858981978166) (lf 963870386017198226) (lf 963870386017198226)) (lf 136902151184565) (lf 136903762043033) (lf 136904835801273)) (node (node (lf 53328528793617) (lf 16108003440) (lf 53328528793617) (lf 53328528793617)) (lf 118210990497927) (lf 15101321431) (lf 3309885)) (node (lf 11342766217) (lf 15906480269) (lf 66527500755017) (lf 3506545))) (node (node (node (lf 5435957261) (lf 15033171998) (lf 5435957261) (lf 5435957261)) (lf 16308920467) (lf 14564368533) (lf 8892402629997261095088)) (node (node (lf 119307817394325) (lf 12885729344) (lf 119307817394325) (lf 119307817394325)) (lf 68723570810909) (lf 1558296054712582170) (lf 139104597410012)) (node (lf 123705863905425) (lf 7047159881) (lf 123710025113761) (lf 3440975)) (node (lf 8633859947400709554314) (lf 1712209) (lf 1925227) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22da4bdc457094d 0x2072121c23d0486 0x25f612188190476 0xd224bfc40907cd) (w 0xffc1fc49818716 0xff41c183f89307 0x25f64be866e930b 0x255a4c3c80f0f6d)) (q (w 0x1d924c4c94f0bb2 0x1fd43f9471f8e3e 0x262e3fa87d88ecb 0x263e337898d8fe6) (w 0xd224c8c59d0b99 0xc1445a44dd89ba 0x1fd43d34993860e 0x15cc4cbc7f3132b))) (q (q (w 0x1b424cdc6d51333 0x203c3f7499d8bb2 0x1c6c3f986d4933f 0x268640787a28e37) (w 0x16dc4d1c9870fdd 0x1d0a4d2c5d9133a 0xcdc0cc876d0f42 0x26a638e87bc934f)) (q (w 0x17f24d5c3b50a21 0xf3c4c049ad83c2 0x26c640787d4935f 0x8d2394c7ad0e51) (w 0x70415849b383f6 0x42c17c49b581a2 0x26e61a583fa936f 0x15ca4ddc1fb10dd)))) (q (q (q (w 0x21ca4dec41702de 0x12ba4dfc8d5061a 0x17644be49c181a6 0x5840ae882692fb) (w 0x65413f801682bb 0x1d4e3fe87529387 0x27161c385c50bf5 0x19aa4e3c2930d95)) (q (w 0x12ba11cc2390bc6 0x1eda4e4c3830716 0x19aa4e5c6691362 0x17644e6c6d7131a) (w 0x92c11849cf8c46 0x274e108870093a3 0x173a4eac62f0cf5 0xb740d649d78386))) (q (q (w 0x200c40287a493b3 0x2444450801693b7 0x277639088009223 0x1e024efc7ad0f55) (w 0x98419149e18fba 0x1e0e3d6878293c7 0x1e8c4f2c80f0f29 0x244c451801693cf)) (q (w 0x244e4f288009147 0x248e4598923002d 0x226e47a889b002d 0x22964528915002d) (w 0xd2248ac36307e5 0xc824f4c5470a86 0x27b638289eb842a 0x13724ecc2e313b1))))) (q (q (q (q (w 0x197c38544d389a6 0x23dc32f88b689bb 0x27c620c834893df 0x1442453c8a7002d) (w 0x1bfa4f9c32f0662 0x1e324fac5af0b62 0x203c3c449f78fea 0x12444fdc7ef13f3)) (q (w 0x5a4ffc6d513fb 0xc8244bc8d9112e 0x14f41a44a01848e 0x237425c88ee9407) (w 0x27e43d14a0591c2 0x28264028802940f 0x6b2505c1e10359 0x259445988d3048e))) (q (q (w 0x283412688d2941b 0x24cc45081ac941b 0x24ce3b483369143 0x283e0c9819505e9) (w 0x28462d785b10e01 0x6b2507ca0f13b2 0x283c459c9651166 0x21ba507c2dd05c6)) (q (w 0x285645a8a13861a 0x285e187830b10e1 0x1c643a24a19942a 0x7e411a47198332) (w 0xbd415182348e8b 0x21c250ec1f31437 0x1ad43724a1f860a 0x288e2af870a9443)))) (q (q (q (w 0x289618e820d05e9 0x1b9c2d886b91415 0xbd2505c1910dca 0x2292513c2f7009e) (w 0xaca514c8c303f2 0x12c2515c191032a 0x22da516c32d0662 0x7ec30d4a2f8616)) (q (w 0x28ce4fb84909463 0x1a7251ac2550639 0x27743bd4a378d6a 0x28ee2ce86189473) (w 0x8ca51ec5610e15 0x203c3bd4a3f8386 0x27a2521c7a31483 0x20143cb4a45885a))) (q (q (w 0x13f4523c78b0f2f 0x223c52288889493 0xd8c1fd4a459106 0x16ec4d4878e9497) (w 0x60418f4a4d8922 0xcb41b84a4f85a6 0x70c32e85d294a3 0x29560e1823494a7)) (q (w 0x197c43b8745002d 0x215417e88d294af 0x21cc183886e94b3 0xc2418788b694b7) (w 0x17642dd4a5b94b6 0x297e384874494bb 0x298644988bb002d 0x28ae5168a2b002d)))))) (q (q (q (q (q (w 0x28424181370179 0x243c44f80168143 0x222c2ca8886817b 0x16ac2d8869a826f) (w 0x243e0fc8230913f 0x17ea531c1910395 0x2996340867d071a 0x6d4533c24d0465)) (q (w 0x29ae13782f494d3 0x29b62d685b10dc5 0x334537c279055d 0xe2c1c7868294e3) (w 0x1c7638e87da94e7 0x44028861b0b45 0x22fc25c88d094eb 0x2564291894094ef))) (q (q (w 0xf643254a7990c2 0x1aa436a4a7b8b5e 0x29fe40787c494fb 0x263436b4a818fde) (w 0x6840d382ec9507 0xe5c21d8518950b 0x2a263fa87e6950f 0x1f12545c11b030d)) (q (w 0x203c3f147c59362 0x2a3e1b283fa951b 0x2a4633487c50c05 0x1f8a549ca8d0fa9) (w 0x1fbc36b49dd93ba 0x19b43e28604952b 0x2a5e2d786488f8b 0x1fc254cc28b05ed)))) (q (q (q (w 0x7cc1184a9b9412 0x1c363fe870c953b 0x2a7e0cc80030e76 0x1b52550c6ab0da9) (w 0x1aa44464aa38996 0x2a9e40287e4954b 0x1a34554ca8d0fdd 0x1c843f1868c9557)) (q (w 0x1f9440287b8955b 0x2a96552888e8fcb 0x2942557c3970c01 0x1c6c4034ab18706) (w 0x7fc106831c8e37 0x2ad650487d69567 0x3c255bc2550d05 0x2ac41fc4ab98102))) (q (q (w 0xaec4264ab187fa 0xaec45b42b98572 0x107c1a442bb916a 0x2a8e15f8aa29577) (w 0x16860cb85ab0b41 0xff255ec52b0de9 0x265c36b4abf8772 0x26c43bd45758aea)) (q (w 0x2b0601782329363 0x8c2561c4810aa5 0x14e45014ac583f6 0x2b1e23e86c69407) (w 0x209a564c50705f1 0x1a9c3814acb80da 0x2b3e08e8512959b 0x8c2568c7dd0f95))))) (q (q (q (q (w 0x76c1184ad3842a 0x1f1e40287c695ab 0x118256bc6a70e01 0xb4418e4ad988ee) (w 0x2b7620f83fa95b7 0x1f9e3f387f50f91 0x146256fc4810e09 0x15d2570c32f0662)) (q (w 0x1dd22bac4170bb2 0xea43b487758ffa 0x10842c44ae3866e 0x2b9e341890695cb) (w 0x242a574c6230df5 0x115c28c4aeb857e 0x2bbe311866c95db 0xff23ddc7f50f75))) (q (q (w 0x2452578c65b06c6 0x14d41a449158cb6 0x133c299858895e7 0xac01784b095eb) (w 0x2be623d834895ef 0x2bee1eb89c90956 0x1dea57ec02f095d 0x79c2fd499f933e)) (q (w 0xd2257fc67b0d02 0x1c2a1c8c47d0722 0x13541a44b0187d6 0x197c11a4b03899e) (w 0x2c1e328870a960b 0xd22584c3650961 0x6841774b0b89ce 0x1b54554868e961b)))) (q (q (q (w 0x1c843f1868a961f 0x1b9c14986c88e43 0x20143c547e38dc2 0x2c4e2ca89049623) (w 0xfe258ac6e51215 0x1a9c3704b1780a2 0xa2c1754b198bae 0x1b940f585f885d7)) (q (w 0x79c3734b1b8dc2 0x107620e89f0963b 0xff24f5c9eb14f5 0x77453149f18cbe) (w 0x2c861598b1f855e 0x20de41f8837002d 0x20fe2c783ed094d 0x68c0d382670641))) (q (q (w 0x2c963ec866e9647 0xcdc001870d0ed1 0x2cc01b80330e1b 0x58c07780f1016e) (w 0x197432c859e82c7 0x66e0cd8016964f 0xaca594c42d0691 0xf5c2c54b2b84f6)) (q (w 0x191c37f4b2d8b1e 0x162a597c34908fa 0xbea598c58d135e 0x1ac44d34b3384f6) (w 0x11f437f4b358d66 0x2cde21386710692 0x155a2cfc5ab0b3d 0x15ca2aac5550686))))))) (q (q (q (q (q (q (w 0x1eb43ef4557882e 0x2cee13d82f69673 0x270259ec4570955 0x120434d49c189a6) (w 0x2d062288513167f 0x2d0e32b83b507e5 0x1b825a2c5370e05 0x1b925a3c5f309b6)) (q (w 0x234a5a4c6e103d6 0x195451d4b4b8e06 0x14641e885129477 0x2d3e13d86a4969b) (w 0x2d460c184290b19 0x2d4e01a82c901e1 0x2d561cc83a30e19 0x2d5e1c683830ba5))) (q (q (w 0x144c2888051077d 0xa3c34b86c696b3 0x19261ed864896b7 0x18025aec2610cf9) (w 0x179c3414b5f8c46 0x281c2b94b618e12 0x5d418f4b638922 0x2cc63848b3096cb)) (q (w 0x3245b3c43d0e19 0x2d9a5b4c491091a 0x17740d84b67888e 0x13f25b5c5bd0b6e) (w 0x1ef43ee879b0292 0x11b43d0874b16d6 0x2da40018b550e2a 0xe8c1a980cb16ce)))) (q (q (q (w 0x138458540cb8732 0x1d2e2138b288733 0x2c2e1d0810d09fd 0x1a0c33d82150c91) (w 0x1f2c3ee879a8c93 0x2ca630384fb0f97 0xa3c17a4b698742 0x132c4cc86d696d7)) (q (w 0x12c25b6c5d91333 0x13fa5b7c56706c6 0x2b5411a4b718a3a 0x15ba5b9c65f15ab) (w 0x1faa5bac4fd13ce 0x2dde3ce868b0f5a 0xeac38b87630eed 0x2ce43d543ab8006))) (q (q (w 0x2de613d869c9673 0x2dee2ed84130cd1 0x187c5bec05105f1 0x22d25bfc59d0e12) (w 0x290c1f34b81861a 0x20625c1c5731487 0x1a0c4664b8580de 0x2e1e38483ff081a)) (q (w 0xa2c5c4c6330359 0x2e2e3728b491636 0x26563c689950add 0x19a25c6c3ff07ed) (w 0x7f45994b8f8812 0x2e462f485ce9667 0x15ba5c9c27b0d3d 0x9ec17a4b958996))))) (q (q (q (q (w 0x298a5ccc04f172f 0x55442a4b9b83b6 0x1ecc2cd85b6973b 0x2e86169831e973f) (w 0x148c5d1c14310a9 0x14745a54ba58dea 0x21bc13d8b80974f 0x2eae5c98a149753)) (q (w 0x183417a4bad8d6e 0x2ec65a7827b175f 0x2ece0dd82d70561 0x2e025d3c51b174d) (w 0xcda5d8c86f1762 0x40c41c476f8ede 0xad4074814f0207 0x1e2c36a856f0922))) (q (q (w 0x200c40287f10f4a 0x1214469851d0dea 0x2ed6353847d0d76 0x2fc4018b110921) (w 0x234c28e8bb50dea 0x15ba588c6a70d76 0x2d3c5c04b9d973a 0x6fc5c84bb590de)) (q (w 0x173a0dfc1ad0c96 0x195c3854b91805e 0x2d245c48b1a976f 0x2ee61ff85889713) (w 0x17642db89a30dad 0x272e4e585b69777 0x1e425dec5d90812 0x5fc21b4bbf8f5a)))) (q (q (q (w 0x2f0632685890b16 0x2f0e40c806f10dd 0x5a5e2c9d90645 0x12ac1b780a90772) (w 0x26343344bc7894e 0x23342ec899d1793 0x1d9c3ac4bcb9192 0x129c01684aa8eb3)) (q (w 0xfce1ff83f2979b 0x2f2a5e7c4331785 0x1e3a5e8c8cd0812 0x15b25e9c4910fba) (w 0x1e625eac6691672 0x1bea5ebc7f30fea 0x2f663d587ad1016 0x129a5edc2610639))) (q (q (w 0x20625eecbcd06de 0x20c0a782370126 0xb415840838cda 0x2f7e16c86e68127) (w 0xfda5f0c4090cd9 0xdc6384856706e2 0x16225f1c4d71635 0xac5314be589ae)) (q (w 0x2fa615682af17cf 0x16f42598bd30f79 0xabc0d78a0b017e 0x1ae40d682d9055a) (w 0xabc0d18be697a7 0x175c4e54beb855a 0x2fbe2048bd497db 0x2c6a5f8c9e70ae1)))))) (q (q (q (q (q (w 0x3a40814bf388ee 0x49409f885481d3 0x1c2a081c14f0216 0x20c2b941258c9a) (w 0x1e2440787a30faa 0x2fb2041c409091a 0xba43d986e70b36 0x1ae43b681ad0f42)) (q (w 0x12d458d8839066e 0x1622174c4b70976 0xd2425ac3db07b2 0x182c5cb8a14896f) (w 0xd241cc8bf28f67 0x1ece3d9870a97db 0x2fce4638b6b0d95 0x2fcc5facba90d39))) (q (q (w 0x1ff43b44bf38686 0x1ac42cd83370f62 0x19a44ce85b7080e 0x1eb43ea87ef0f7e) (w 0x12343c48791101e 0x296a203c3530bb2 0x2fde21b87698306 0x195c5fcc5890b16)) (q (w 0x51c27e4bfb8e16 0x1e943ca81478ae2 0x200c4008805101e 0x1e6c3d4814697fb) (w 0x176433487db0fba 0x1bd43538b1b11a2 0x18d4469851d17fa 0x22f446083490812)))) (q (q (q (w 0x158c227849510de 0x188445d88c70ace 0x1ecc4648bb10876 0x2cec45a4147919a) (w 0x21523edc86f061a 0x4f60a78155027a 0x2ff622f80af0fb5 0x1ecc5d888bb0aca)) (q (w 0x29da5ffc343028e 0xd4c04184b305d2 0xf7c5ff88bd0812 0x22e41e283d90c72) (w 0x231c46288931122 0x10ec31085ff0d0e 0x22fc46688c91762 0xc8445b42e9828e))) (q (q (w 0x2dd25ffc14f02c2 0x8541088bff136e 0x231c375851d0c96 0x2c6c53b8b4b10de) (w 0x11cc23b84751182 0x51c174834908a2 0x2ec421d88bb118e 0xba62ec85b6828f)) (q (w 0x2ec445d834317f9 0x51c461855f0aba 0x262c33449b78f66 0x101c24684030f1a) (w 0x2062201c5d906a6 0xffc5c3859102fe 0xf9a0bfc561117a 0x203c30f877b072e))))) (q (q (q (q (w 0x19a44e587d50b26 0x100c25f883902fe 0x1bac32582150422 0x231c46288911172) (w 0xd4c38486210bfe 0x157c45f8561117a 0x17d45a588cd0bb2 0x11cc23b847511a2)) (q (w 0x231c4db834917da 0x2ec421d86871176 0x23243d981471186 0x2e2c5d7869c828f) (w 0xd2423b84731126 0x231c45d81470c62 0x9945e2417f9762 0x56c45b88191072))) (q (q (w 0x224c0a7816102be 0x27dc2474403918e 0x5242fac7a7080f 0x1e362018b750ade) (w 0x14740bf8a7710de 0x114446086330876 0x113c45f862f11a6 0x22ec0a386310692)) (q (w 0x296a0bfcbb1118e 0x262e3728b8905be 0x6b44dbc2d10559 0x18342de8a6b035e) (w 0x296c13d869d0b26 0x22d43c887ad0f7e 0x231c449830d091a 0x19e4191479190de)))) (q (q (q (w 0x296c4ec81810b22 0x23443c884bf1072 0x158445e83531316 0x10ec449817f1186) (w 0x11dc23986330f66 0xd2422788bf08ea 0x231c45d81470c62 0x1c2a0a3c8c91762)) (q (w 0x1e460a3817f8caa 0x17b42e781dd0dcd 0xd2431c81ac8f67 0x1b944c5c4770d72) (w 0x276632a859d0f66 0x173445e85d717dd 0x173a5c3c49f0ace 0x11d43814b89837a))) (q (q (w 0x2e2e31a86b50692 0x105c0a780971031 0x20143d2856d0ade 0x25e28e86f51006) (w 0xf6c30f82f10a29 0x1674228834907a6 0x1dac19b4baf8caa 0x16743d9898a8ed7)) (q (w 0x2ec425981470caa 0x2f1644988c71176 0x173c0ef81db012d 0xd242f683d907be) (w 0x188435384771316 0x234c0a386550b3a 0x231c45d8bb11716 0x2ffc43740979126)))))))) (q (q (q (q (q (q (q (w 0x1e5440787a30ade 0x84430f839709f6 0x117c1a1864b042a 0x25c34e80b1170e) (w 0x19542ce843b0c42 0x13dc3c888cd028e 0x2ec45c588d30a3a 0x22da04bc8c71176)) (q (w 0x20e416d82e71326 0xd2422788bf0976 0x1a7414581ad0c72 0x12cc5e287b313b2) (w 0x51c32a859d012e 0x224c46388bb1762 0x17342f6898a812f 0x1c058836d0d3a))) (q (q (w 0xef20efc6550b3a 0x192c108861f16fe 0x157c0ef845f0686 0x13dc04b88c30ac2) (w 0x2e2c0a386550b3a 0x224c46388bb1762 0xa345d140978f22 0x262c0d6852b0d3a)) (q (w 0x17342eb85ed17aa 0x10ec31080830696 0x234c0a386550b3a 0x231c45d8bb11716) (w 0x6b20efc4091126 0x1ecc4ec883905c2 0xf7c0ef84b30976 0x230c45e83d90c72)))) (q (q (q (w 0x15742b288bf0692 0x142c22b84510a06 0x224c3c880971182 0x16745d888bb118e) (w 0x25e46681470caa 0x77e3348ab50de9 0xbc00b83b906d9 0x17f430f85cd0b9e)) (q (w 0x1e5632a81a10422 0x17342e7802f06d9 0x17524c5c5d70f67 0x2e924d6c5cd135a) (w 0x294469869d0d4e 0xf6c1ef80af0162 0x231c1a4845f0c6a 0x16745d886211176))) (q (q (w 0x192a052c4f7028e 0x11dc23a87950e06 0x2004052834308aa 0x29dc2468789101e) (w 0x224c3c8849f117e 0xd2c5d8843b1176 0x167432a8097135a 0x262a052c8c7028e)) (q (w 0x1a7435386d107f2 0xf4c1ec8457175e 0x167432a84510692 0x159404188bc88ab) (w 0x1e2440787ef08aa 0xd2424683d907be 0x115c22888bf14ee 0x188445d80a51182))))) (q (q (q (q (w 0x23444668bb10876 0x195404b89ad0696 0x20e46381470b3a 0x127c2278497096d) (w 0x2965d888bb118e 0x11dc23a8703037d 0x68c0d0845f0686 0x1ecc1b685fd000e)) (q (w 0x13dc05287910ac2 0x26b45d888bb1126 0x51c2ce8655012e 0x29604188c3118e) (w 0x68c00b85fd1721 0x187c28a86cb009e 0xf4c31a83db0d3a 0x11742ae8349175e))) (q (q (w 0x230c05288c108a2 0x224c04b89ad0106 0x16745d888bb118e 0x1b82041c1470caa) (w 0x9dc0d640978bce 0x19542ce87b30bd2 0x147453b878c814b 0x5fc2b0886f1186)) (q (w 0x22fc34e8097014a 0x113c23984771182 0x18c4469834908a2 0x224c041862f0c66) (w 0x2ec421d88bb118e 0x1b82041c1470b3a 0x9ec06d40a588ee 0x1c020a3c2f50962)))) (q (q (q (w 0xdbc0a341bf8d6a 0x2f7426f8bb50c22 0x2caa0a3c6571176 0x2bdc50a845581b2) (w 0x35c50a4147828e 0x51c003836f0962 0x51e38588bb0cae 0x282a25bc6dd055d)) (q (w 0xabc1568a250936 0x22d452d827b05aa 0x51c318c86f061a 0x1e360aa886e828f) (w 0x164c34f8a2517a5 0x296c5a7827b05aa 0x176c3d08b9e8f23 0x6c0018b670e2a))) (q (q (w 0x123424883a3088e 0x1efc3bd878912fe 0x1eac3d187ad101e 0xe8e20483530ada) (w 0x1b9c3cac1e10bf1 0x22f41a987909317 0x23244638893176e 0x276650a8147117e)) (q (w 0x2f0a0bcc1791031 0x1a7a5bfc5890852 0x13b25c3c6b904e6 0xac505801714e2) (w 0x7f416a82af055a 0x22d452d827b03ee 0xec4437861b061a 0x22ec1a488930ac2)))))) (q (q (q (q (q (w 0x282e3848083118e 0xffc20681790b21 0xc343c888b482f3 0x282c45e835310de) (w 0x51c45f88c71126 0x15b20a3c9d91192 0x13d23c8c491140e 0x276625384b101aa)) (q (w 0xcda505c4171031 0x1e841a78b8b8eda 0x6642c987430b6e 0x1ac435981d50d36) (w 0x267436b866f0d4e 0x1eb43fc87bf0fbe 0x2f542b686290f56 0x20e25c8c4090bb2))) (q (q (w 0xa3c3654b9f858e 0x1b2a5d1c69b0d4a 0x9ec308869f14d6 0x21bc18688b50e16) (w 0x51c37588c71746 0x1fd41048b24974b 0x2f443e787f30c5a 0x1ec435387fd0da2)) (q (w 0x22e42c9859b0d36 0x17fc34388c51122 0x233420488c90bb2 0x15b428d86fe8413) (w 0x1edc353880f0f46 0x23242ec85b7134a 0x2852316c8cd0812 0x824316834b13b2)))) (q (q (q (w 0x2edc45e8bdd0966 0xd241e280831186 0x51c46888c71176 0x1c123e7cba511a6) (w 0x20c3e78b2593d2 0x2e9446988c71176 0xd4c104862c8f9f 0x20c53b8bb7117a)) (q (w 0x22fc46883c51192 0x2c94461420991a6 0x2e9446987cf0412 0x231c45d83490106) (w 0xb4c1574209828e 0x22d413d862d81aa 0x132c41c8a5b061a 0x224445c851d1722))) (q (q (w 0x1f3e43788d1118a 0x15b45d2c9970da1 0x1c14380851b0d4e 0x18b63168838975f) (w 0x2ebc45a84cb04f6 0x1f3c4698a5b061a 0x21bc45e88c10812 0x157c2b385631186)) (q (w 0x233446885d9078a 0xac0e547cf9192 0x1b2c15682af0346 0x22d413d869f138e) (w 0x224c375886f061a 0x153c5ce4baf918e 0x1fd43d387050a36 0x1c0435386d10fe6))))) (q (q (q (q (w 0x2ebc46985d910de 0x234446688c914ee 0x2c9446947cf8f9e 0x8243e788c3175e) (w 0x231c45d8349028e 0x135c5ee41478106 0x1f3e09281468413 0x8340d68b871701)) (q (w 0x2c9633d86810be2 0xec420d886f0c36 0x22ec1a481470c9a 0x2e0644988c70106) (w 0x1f3a5c3c42b1709 0x13dc5c085690c62 0x15f418f46318f9e 0x6b435c82df0dca))) (q (q (w 0x1a042f88a5b04b6 0x224c31884270cf6 0x231c45d83490106 0x18c63e781470c9a) (w 0x7c223843d16a9 0x16f41f3848d0bbe 0x1efc3bd87890b6e 0x1eac3d187ad101e)) (q (w 0x7e1a9856d0f22 0x10ae2158bc31179 0x20c3188aff0836 0x193446388bb0692) (w 0x224c592443d828e 0x22f44378b87118e 0xecc30d870b0aca 0x10ac57f44478c9a)))) (q (q (q (w 0x230422387cf0aca 0xd240a3864d087a 0x51e04188bb118e 0x1e72215cbb717b9) (w 0x47c28c443d8f5a 0x177e5d68146888f 0x2f745e386570c2d 0x189c1d14631979a)) (q (w 0x49446643a38a3a 0x22f41a98b110746 0x18c445f8a77176e 0x224c44888b90d2a) (w 0x17fc34388bb118a 0x23242ef88d10106 0x51c35d88d308fa 0x23343268afe8c63))) (q (q (w 0xd4c00f89a507fe 0x22f45ee88bf14ee 0x18c43528593176e 0x231444888b90a3a) (w 0x232404188bb118e 0x11f435385df11a2 0x18c60a386bb11a6 0x1e464bf899f1339)) (q (w 0x124415a80bf01d1 0x1f743f7878f0daa 0x1dec3c0814f101e 0x2bfc1ff83e71706) (w 0xd4c3c888cd0c9a 0x22f45ee88bf14ee 0x23042888397076a 0x20c45d88c70c62))))))) (q (q (q (q (q (q (w 0x1a9c46485df11a2 0x51c240848508fa 0x10ae45d842a81d3 0x12fc06089fd0da1) (w 0x20e443783530bb2 0x19345e088bd119a 0x22fc318c70b0cae 0xd0c07488c30856)) (q (w 0x1a9c46485df11a2 0x3a60a3848108fa 0x296a215c62717a9 0x3a45d5477b8302) (w 0x1e062678bdc81d3 0x186430b80530779 0x175c3f886d08f3b 0x98c401867f100a))) (q (q (w 0x80410581ad0df2 0x1db43d087d10c56 0x100420583371032 0x233400f83ff080a) (w 0x22f43ce83a30b26 0x231444988911172 0x13dc2ff88bb118e 0x40c37c401f8a3a)) (q (w 0x1e64403856f16e2 0x2332081c51d0f4e 0x10aa105c8c905d2 0xcde2ec8b910812) (w 0xcdc5de86ed1349 0x10cc5c243a386a6 0x1eda202caff0803 0x100c2db85731342)))) (q (q (q (w 0x299433e81a10bae 0x10da215c8c9118e 0x16441918109011e 0x22d441c818105a6) (w 0x269452d830d097e 0x22f41a9886f119a 0x21bc2c984051192 0x15742b088bd0f3a)) (q (w 0x1c2446888bb118e 0x164c1cb8616880b 0xe8e1a983a30f22 0xd0c343801f1621) (w 0x234c35f86a708ca 0x7e45e83530d76 0x2e0c09e820f0805 0x186430b83970a1a))) (q (q (w 0x6b209ec86f0e12 0x164c215826304ba 0x7c460886f027a 0x233457f83ff086a) (w 0x22e445e83530746 0x231c46288931122 0x230c53b87091192 0x120435d88d3080a)) (q (w 0x1a9c35f847d090a 0x234407488bf1756 0x177c04181470686 0xe5c1a58b8c803f) (w 0x1e9c08189a50ada 0x1fcc35287f50b26 0x2324466899d1752 0xab415d41038a3a))))) (q (q (q (q (w 0x8340d68b5d03b6 0x1b4415a85d70cfa 0x1a543d687f90daa 0x15b430d86170f56) (w 0x40c57f83ff07d2 0x7c2b288c10a3a 0x234c20288c314ee 0x11f435d84850902)) (q (w 0x22fc5d586a70d7e 0x1c241a188c71126 0x51c2ef88d101d2 0x18b445a401f8106) (w 0xcdc52d830d0996 0x231444888b9119a 0x40e28e88c910de 0x99445a8adb14c9))) (q (q (w 0x2bfc21a8a5b061a 0x1aec34a88d30206 0x22f4460879d1756 0x159c2b188c310de) (w 0x3a4384801f0abe 0x51c1a185df11a2 0x7e04188bb118e 0xf9a074c9e90dfd)) (q (w 0x1574385410386a6 0x51e2b08ae4827b 0x7e00f859d1769 0x2ff2107c363094d) (w 0x6bc2dc42bb9176 0xe8e16882ae866f 0x7c308869905e9 0x100e3848b7e87d3)))) (q (q (q (w 0x296a202c2af1169 0x10ae50988b505aa 0x7c219c47717e9 0x7740e5446587d2) (w 0x2c450a82af0566 0x119422f80070156 0x72e00f88bb1126 0x2fca232c9fb0919)) (q (w 0x42c17d44858dd6 0x1fcc3fa87990a02 0x3a43538697133a 0x2344259848511a6) (w 0xf441e78be50b12 0x10ec041861d072e 0x193446687091192 0x113c1a488c107d2))) (q (q (w 0x231c45d801f0396 0x121609087da81d3 0x3a42a4845b03fa 0x7c0e5844f0692) (w 0x20622efc8c71176 0x18b645b862b8306 0x7f452d817b0909 0x195c20188bc890b)) (q (w 0x25f411b83208807 0x16341ff84290cde 0x233446885d90e12 0x1fd43ec84851192) (w 0x135c468899d0fe6 0x2324353864d119a 0x2ea434e84030966 0x116c1a480e90bbe)))))) (q (q (q (q (q (w 0x22ec46381cb089e 0x2dfa074c3e9003e 0xac15641cb8a6a 0x234436e8403855e) (w 0x1e2440787ef133a 0x22d40e584b3091a 0x1a7435383531426 0x1454027801705e2)) (q (w 0xd241d985350c3a 0x115c228845d117e 0x22ec463889301d2 0x232400f843b0106) (w 0x233432b88bd0e12 0x1402074c3e90c9a 0x12f40a480c90196 0x1e3c3cd848d0926))) (q (q (w 0x234410587bd0fba 0x224445c88cd17da 0x10ec45d88c7118a 0x32618688c906a6) (w 0x2bfc065c2d50dc9 0xc3445a80c90802 0x158445e886f14b6 0x2ea434e85930e16)) (q (w 0x11cc46080e90106 0x231c45d834908ee 0x1682064c8bf003e 0x65c2cf41498666) (w 0x7260c881c88397 0x1b1a1f4c33108bd 0x16c4364445f8b62 0x12f60cb85a2890b)))) (q (q (q (w 0xdaa1b9c32d06e5 0xcb41b6436b865a 0xa060ca828086db 0x7fa231c33108c5) (w 0xcbc1de41ff8326 0x11861988460877b 0x27120e6c1910399 0xcb41b7459f8b5a)) (q (w 0x16862d886c486df 0x1b2a2d1c5b1138d 0xcbc1e045df8b62 0x191e2d786468783) (w 0xf0a1dfc32f077d 0xcbc4d743c3865e 0x17de2d685f68cff 0x17f22fcc5ad0bf1))) (q (q (w 0x16bc32545fd8b5a 0x190e2d786428c97 0x17ea322c5af0c89 0x158c57645fb8b5a) (w 0x1b162b389148d7f 0x2b621c8c5b10721 0x16c456346c78662 0x1b2e0cb8b268d93)) (q (w 0x296a3b6c5b116b5 0xc2c50947898626 0x1eae2af8be48f23 0xea21d6c3270759) (w 0x169c2f243a9864e 0x6360c6826c8bcb 0x112a0d8c1890361 0x62c0f8426d8652))))) (q (q (q (q (w 0x6260c481b283e3 0x16620d9c32506ad 0x63c2cb4357831e 0x63e0c7859a8897) (w 0x2c222cbc65f121d 0x3445d945998ace 0x1ede2b289aa8b37 0x2bd23dec8771489)) (q (w 0x64c55947cf8abe 0x1f6e1978b308fa3 0xeaa3f9ca2d15f5 0x21b452b4327864e) (w 0x1fd60cb8a748757 0x2d9a2c0c581166d 0x1c5400143298652 0x1c5e38b80028e2b))) (q (q (w 0xa387c70f0005 0x1c4c00147118e22 0x1c4e39d81988007 0x66239dc73d0331) (w 0x1d040cc473d8e7e 0x6663a181988e7f 0xf32188c7610621 0x1e1c23843cd8ef2)) (q (w 0x1f743934471900a 0xf363ee83cc8e4f 0x1cda397c7ad0e5d 0x1d9c39547378f5a) (w 0x1cc63b387308e57 0x1ec239cc7670e71 0x1ff43b847418ffa 0x1d1e3fe87468e87)))) (q (q (q (w 0x1c3a3a6c7fd0e99 0x1ffc39d470f8ffe 0x1c463f687108e77 0x1daa39ec7ed0e79) (w 0x1f4c00147618fda 0x1cfe3e9873e8007 0x2e2a38ac7a10e29 0x1d8c3ab47678f42)) (q (w 0x1c5e3b187168eaf 0x5a0c8c191002d 0x65c00b419f833e 0x64e0c98016832f) (w 0x5a0cac195002d 0x21b400b419d833a 0x1dae45480168ec7 0x5a3b8c8af002d))) (q (q (w 0x214c00b4779915a 0x1e8645880168f0f 0x5a3d6c8ab002d 0x240d64017902e) (w 0x3e00781ac8013 0x6b2009c0130359 0xcac1ab41ad913a 0x112e195844a86af)) (q (w 0xd5a0c7c32b031d 0x1694225432b8b4a 0x63e2d2818e86af 0x72a225c917114d) (w 0x16ac25e45a58666 0x167e0f0859e897b 0x1db2365c5ab0d95 0xccc0cb476d88ee))))))))) (q (q (q (q (q (q (q (q (w 0x6b648b81ac832f 0x1daa3b1c8770ec5 0x247c3b8476b9232 0x1de648e87788ee3) (w 0x1e823c3c85b0f0d 0x246c3d647a19242 0x5e40f80168f5b 0x16023d8c04f0fe9)) (q (w 0x1144064442d885a 0x22ec00f8349089e 0x157c15d40c9918e 0xaee1a1813d0e16) (w 0xaea228c4651339 0x32600f80c901d2 0x1c142d140e982fe 0x7840e482af0db6))) (q (q (w 0x2c41b6869d0baa 0xf441f480070156 0x15743d983bd0686 0x14c074855f0ac2) (w 0x167451d86550c2e 0x22ec041801f0192 0x12fc3bd88388193 0x232c46686231796)) (q (w 0xe8408140e987fe 0x2ed215dc8bd0207 0x324232c8bb0396 0x3240e584330b03) (w 0x10ce45d88c70692 0xaee1ff84210575 0x21523e9c2d51169 0x2fd23eec52302f6)))) (q (q (q (w 0x1fb606488bb0396 0x1fd600780090329 0x22f23fec3db0d01 0x200e40c87ff80de) (w 0x20161f480b10d39 0x19821bdc37b134d 0x7fa407c4270832 0xbd40d38817809e)) (q (w 0x207e4f485df05ee 0x214e00380ab1641 0xbdc42dc04f0241 0x1524429886d85ea) (w 0x203c34b8a150b12 0x10cc3f685810e16 0x22ec40f48938192 0x48417b489d918e))) (q (q (w 0xbbc531817b000a 0xabc159829303ba 0x1dec42984f10932 0x227644e858d142a) (w 0xfa4453c0af05ed 0x224c44e84d71153 0xd0c064870b101e 0x1fb42c086970866)) (q (w 0x1fb60c18bc28b03 0x3723aac7150ea9 0x1b7415682af0056 0x162450a877b09e2) (w 0x1c2c34e880f0b1a 0x32445d81cb1752 0x115c21985350686 0x123a219c58108ba))))) (q (q (q (q (w 0x11922c0c6d513f6 0xfe2219c0c90866 0x18ec57f4465875e 0x224e23a8b3e901f) (w 0x227634e84770d49 0x2c2c42a48ab9752 0x158445e851b0a92 0x22b62ae88c110de)) (q (w 0x22a65d488a90d49 0x157c45d81cb1156 0x10ce06484330aba 0x1c2a455c1831709) (w 0x22c645e88af8cb6 0x2334487c64f0e15 0x245e10788bc922b 0x246623a84811755))) (q (q (w 0x2fe248dc9ed165d 0x193c5d4869f08fa 0xd2448c83e30e16 0x247e45d8433118e) (w 0x19ec3418215152d 0x1bd43ee82429243 0x90e3ea88010cda 0x1f76219891f1161)) (q (w 0x10cc385864f17ed 0x1f74239858b0b12 0x22ec46383491232 0x13fa3eec433115e) (w 0xd2c4d6491f9226 0x25e35b809692ff 0x13fc28085210651 0x178c2f089a68653)))) (q (q (q (w 0x2c2c3e58b5e9343 0x224c42a89ab8b26 0x26be1d0851b0a8a 0xd34039814b0651) (w 0x1642039c3e706aa 0x1cc1ff840d0c56 0x2d7c3e68783087a 0x2ea452d889d0b26)) (q (w 0x26bc1d08891118a 0x231c1a488cd10de 0x22f42af88bf1176 0x1f742ae88c10ac2) (w 0xbd2194c0c91196 0x1f1c303862b83de 0x26be45585908f07 0x10064378a5b0802))) (q (q (w 0x10024e2c5231615 0x231c1a483291232 0x1f742b088bd1176 0x27a435d87028653) (w 0x231c1a4832911a6 0x11f45d543299176 0x22ec1a4832908e6 0x26ac4544329918e)) (q (w 0x232c1d084f710de 0x1f764558a5a8803 0xf441fc491990de 0x1bc17e862c9357) (w 0x2c2c4f288010df6 0x146c596862310de 0x2dfc48a854910aa 0x32446583290866)))))) (q (q (q (q (q (w 0x196c4d585888c5b 0x10cc31688bd0832 0x5e442a44198652 0x10f44568073138a) (w 0x1e0c5af877d0f9a 0x23145d488a90b26 0x22fc27b83431122 0x22f41d0886f0abe)) (q (w 0x106419488cb0ac2 0x2ac1f441798192 0x207c159869f0c5b 0x26bc32485e70b82) (w 0x22a452d830d116a 0x10cc46388bb1752 0x32443786eb09ee 0x22f40bc88cd084e))) (q (q (w 0x1064384855f0ac2 0x2d7a0bcc3290686 0x207c568869d0b26 0x100458584d70f36) (w 0x231c45d886f1752 0x146c06488cb0742 0xca41a1854910aa 0x196c45e88cd02f2)) (q (w 0x2e12200c4330e16 0x10044378a5b16a2 0x10cc385865b117a 0x96440b44018652) (w 0x206417a82f70642 0x1df421e8073081a 0xe845af87830f9a 0x21bc5d48a5b0b26)))) (q (q (q (w 0x15f445f88a9117a 0x2314200855f0ac2 0x13dc19483431122 0x32446681791196) (w 0x100655a86f680e7 0x1a9c5bc44198cda 0x207e5d084f08f07 0x1ae4009800901b9)) (q (w 0x1b8c130825b055e 0x179c5b084e905aa 0x296c18688b5103e 0x157c2be886f1752) (w 0x10cc32788c70e16 0x22a60048a60903f 0x1a7a456c00f0026 0x109c40f49158876))) (q (q (w 0xca41a1817900e6 0xbd4320881680e7 0x5e62a3870505ee 0x2cac15781bd05dd) (w 0x3245d48178884f 0x5e645787fe8193 0x2d4440fc86f1032 0x26be08585009357)) (q (w 0xca403980c911a5 0x3262f3864880e7 0x22da324c7c70c01 0x157429a87891356) (w 0x10ec24744338866 0x35c06c8a609357 0x271e0ed82ac938b 0xca403984331181))))) (q (q (q (q (w 0xca622d84b080e7 0x23e191808f0211 0x2a34249829f0d1d 0x1b4c45a87ef13f2) (w 0x20e404782b505a6 0x10dc1a98451097e 0x23e46685d9117a 0x188c34589dd0de9)) (q (w 0x23a084c6a90b2a 0x232c38588c90cae 0x232435484450212 0x20fc385408f919a) (w 0x146c04788bf17ba 0x234c23a848308f6 0xd2429988c10a86 0x1cc46788bb118e))) (q (q (w 0x1b4a047c5850af2 0x1c743b2866f062a 0x296437c8809100e 0x151428d808f116e) (w 0x234c03988cf0d52 0x22ec46383490a86 0x232446685d907fe 0x1a2c544877e811f)) (q (w 0x232c2ca82bb053f 0x22fc222870b0c9a 0x1cc46788bb17ba 0x20e2219c4211192) (w 0x11ec219483f85a6 0x1cc46786a908ea 0x23c2bc854311a6 0xd2429988c111a2)))) (q (q (q (w 0x2672047c8bb118e 0x111425f84fd17ae 0x1bd450487b88867 0x232c2ca86230416) (w 0x129c1a5870b0cae 0x43421988bf17ba 0x146c0c0886f1072 0x151442a847508f6)) (q (w 0x233c35485331182 0xd242a188d300e6 0x233446488bb118e 0x1dec5cf86d28417) (w 0x296437c88070eca 0x146c2c7820b116e 0x233c354854508f6 0xd242a188d300e6))) (q (q (w 0x23342ec88bb118e 0x188437a420b9192 0x27943ce88010867 0x43408484fd1196) (w 0x158445f886f088a 0x146c10587090abe 0x14cc460854510aa 0x150c46988cf0d52)) (q (w 0x52445d88c70692 0x82e46488cd00e6 0x43437a891309f9 0x22fc4378621088a) (w 0x231c384855f15fe 0x1cc46788d10d52 0x13f4523848e93bb 0x111425f80c113f7))))))) (q (q (q (q (q (q (w 0x22fc5838bdc93fb 0x21bc41c810d13fa 0x1cc46784750302 0x151442a89dd0b1e) (w 0x14cc460854311a6 0x11ec468820b0a36 0x23c45d88c70692 0x82e3c488b6811f)) (q (w 0x244c27d408f811e 0x22f431183a10dea 0x277632a865b1196 0x28e41f34a138e16) (w 0x28e631183a10dea 0xd2c51c817f1195 0x22fc10784a7117a 0x146c522ca13088a))) (q (q (w 0x11ec2bc83ff11a6 0x1aa429988c108ea 0x234c03988cf11a2 0x22ec46383490a86) (w 0x22fa52bc8cd011e 0x2064222840d122e 0x82c0c18a13148a 0x146c46986a90b1e)) (q (w 0x233403988cf11a2 0x188c3ce88ca8417 0x1a2c37a85930c42 0x1e644f28a891002) (w 0x21bc222810d09fa 0x1c242af8561117e 0x11ec28d8a570416 0x23042a2885508ea)))) (q (q (q (w 0x233c46886a90a66 0xd242a188d300e6 0x233404788bb118e 0x164c310879c8417) (w 0x2a24400868b0dea 0x245e27e879913ca 0x1c2a2c0c0c70b01 0xc7a2bcc64f0af2)) (q (w 0x175c3698a5b056a 0x245c3cc89210eca 0x21bc222810d09fa 0x157c2b0857b117e) (w 0x82c3278579121e 0x146c46886a9011e 0x151442a854311a6 0x231c1a485331182))) (q (q (w 0x23e03988cf1176 0x40c1d086490ef9 0x1e7446585950c46 0x82e46088bb117a) (w 0x1b92299c2d51429 0xd24240847b0856 0x23e04788bb118e 0x16dc27d843d0f7d)) (q (w 0x1f4a2bcc3a106a6 0x25fc51c4649861a 0x231c45d88cb097a 0x233446788d10d52) (w 0x1452883fa8efb 0xf9a3e9c3f90782 0x2322490c6691362 0x1cc46786a90c62))))) (q (q (q (q (w 0xc82318c17f011e 0x10dc046c141011a 0x215452d817b0b22 0x245c437810b021a) (w 0x22ec31887090ac2 0x1aa422284f7011e 0x296a318c073119e 0x964454497f82f6)) (q (w 0x46408b82cb03c6 0x23445a831f0642 0x21bc4638a5b061a 0x16442b08437011b) (w 0x148c42a897f0b16 0x234404788d30c62 0x22a608689fc8c63 0x22b24d8c08f17f5))) (q (q (w 0xc84381829303c6 0x231c52d89ed063e 0x22f443787dd1427 0x23c31889b10ac2) (w 0x23c2af8bf88c63 0x22fc2af8bb70fbb 0x178c4d346318c62 0x28e6108864a9363)) (q (w 0x1df2522c6170c3e 0x82c42a88c90a46 0x284c46989eb011a 0x233427b88cf14b6) (w 0x22f41ff88bb097a 0x157c2b088bf086e 0x23c2c585910e12 0xc72105c63100e6)))) (q (q (q (w 0x1b5c11b877d856a 0x27e438e87ef0cde 0x21bc060848f0f1e 0x11143bd8839097e) (w 0x25f41638a8293d7 0x23242ec89eb116e 0x12fc5fb84230cb6 0x20e44668073119e)) (q (w 0x422211c3ff0ef6 0x5ec42a8b4b0a46 0x10ec23b8789116e 0x196c1f688c9094e) (w 0x1c2c21188bf0fba 0xd2403988cf0b12 0x233404788bb118e 0x4343cb85008213))) (q (q (w 0x5ec24788550f16 0x111425f83a10182 0x22fc45e886f14b6 0x20e4084855f0ac2) (w 0x82c03988cf0ef6 0x42631888cb11a2 0x123a105c7b31191 0x18843344423818e)) (q (w 0x1e3c469871d0dfe 0xd4c228848d0d52 0x148c4ee44518bb2 0x23442a46318d52) (w 0x195448d88d30c62 0x22f421b84511192 0xd2423e84b3119a 0xffc22288bb118e)))))) (q (q (q (q (q (w 0x1aa43118bca811b 0x196c465891b11a6 0x1c2c1ff808d0cae 0x23c03988cf0b1a) (w 0x133c45f84b3119a 0x23645d88c70692 0x26742c985d70415 0x2a9c3f7868b0da2)) (q (w 0x123c354878b13f2 0x21bc50980c111a6 0x233c45d87090ac2 0x296a105c8bf00e6) (w 0x2334047820b011a 0x111427188390966 0x231c1a484cf117e 0x234403988cf1176))) (q (q (w 0xafc2c0408d8212 0x27f42918b4a8417 0x25fc42a886f021a 0x11f445f8839011a) (w 0xd2408484cf09c6 0x234404788bb118e 0x1f02046c073119e 0x2f3c45e41098ece)) (q (w 0x23c0a3859108a3 0x1aa414f4581811a 0x232446982bb0b2a 0x1934327842d1196) (w 0x231c45d858d0e16 0x9845f3429f888a 0xc8c15782ad0f66 0x9ac2c982b50bae)))) (q (q (q (w 0x1a3c34586d50da2 0x1e2c4fc8aa70fde 0x234c24788b50d52 0x21bc50980c1061a) (w 0x22ec14f87090ac2 0x233c45f84450966 0x138c41c808f00e6 0x22ec4638349099e)) (q (w 0x234468858114b6 0x21bc29188a8853f 0x20e452d817b10aa 0x246445e42bb8ef6) (w 0x11422c0c147085b 0x1602228c589028e 0x2b443c74581811e 0xd4c2ca848d0c02))) (q (q (w 0x1f4a2c8c4450742 0x23242c888bd0ca2 0x188431788cb121e 0x23c15d88d30dfe) (w 0x12cc27b8073119e 0x22fc2c3857d08fa 0x231c1a48581099e 0x2344046829f1176)) (q (w 0xa7e2ae858a811b 0x144438583f1094d 0x2c0428842bb889a 0x196c07443f18aba) (w 0x1574354870b0cae 0x11365a288d281d3 0x22fc1f8847701d2 0x1da42c484370576))))) (q (q (q (q (w 0xd2403988cf053e 0x157404788bb118e 0x26744cf83e681d3 0x5fc464429f86a6) (w 0x22f45ac829f0577 0xa7e28883971176 0x144446686a91602 0x284c46943f187fe)) (q (w 0x1cc467858d07e2 0x11cc26788bf0966 0x22ec463834901d2 0xa7a1f8c08f0aba) (w 0x2d7a14fc8bd081a 0x1aa42ca899d1502 0x196c1b389ac8b03 0x232c25e85811192))) (q (q (w 0x22ec354829f0f6e 0x233446888cf118e 0x29842268511072e 0xfc43b4811d1032) (w 0x22fc288851300a2 0x12cc267847308fa 0x231c1a4807301d2 0x1574468808f1176)) (q (w 0x28ca074c08d1182 0xf9c437877f0182 0x114214fc511072e 0xd4c14f43f18aba) (w 0x16341ff8421117a 0xa7e2ae890f1192 0x1f244fb89b90921 0x232c31085950c02)))) (q (q (q (w 0x22f432887b715fe 0x206443780c100de 0xe5c14f87690b0e 0x138c45f85111072) (w 0xfc425984cf08e6 0xd24074890f1192 0x233c04788bb118e 0x234460855d00e6)) (q (w 0x3a60538a60811b 0xa7e3148627134d 0x22d41f8c2d5063d 0x11364378a5b061a) (w 0x19a2228c25b0641 0x113404644e38c46 0x4343538916889b 0xb5442a86e50a46))) (q (q (w 0x1c244378a5b02f6 0x18c64608a151176 0x1624385864d086d 0x18c422288be8eff) (w 0x1cc467877f0abe 0x231c1a484e1011e 0x23422687691176 0x15845db46319182)) (q (w 0x296c36080ca8f13 0x13843c4863111a6 0x285445d88c70692 0x11143904631811a) (w 0x165435388bf0486 0x23245f68b1b094e 0xffc32d83ed0c46 0x51c2c4870b119a)))))))) (q (q (q (q (q (q (q (w 0x1cc467842d0ac2 0x231c1a484e1011e 0x1da440c808d1176 0x18c446588c1089a) (w 0xfb636087028487 0xd24047824311a6 0x90e04688bb118e 0x10dc5ac86730149)) (q (w 0x1c2c27085890efe 0x2fb428840a58aba 0x2940a3865b07d6 0x90c2ae85890e16) (w 0x234270808f0ed2 0x113445d88c70692 0x23e1da8a44811b 0x1b9a052c3530b6d))) (q (q (w 0x2c4429414785aa 0xfae54487988487 0x2d92216cb7709f5 0x296c45a844d85a6) (w 0x231c4564631861a 0x15342a783488ce7 0x185c1cb84fa8e43 0x7c2ce86550876)) (q (w 0x19bc0ea86d28eff 0x188c37a47c18bc6 0x129c05584628fa7 0xd742e647dd895e) (w 0x22a616e867290a7 0x22b61c383830cf5 0x22de340838d0cf9 0x185a48bc6551321)))) (q (q (q (w 0x113c34d49198b3a 0x1af434e491b8d76 0x10c00d871692fb 0x27c136878507ce) (w 0xc8200dc48d0922 0x1e7c298409f82ee 0x158c385426d8ec2 0xf9c02183ac8a63)) (q (w 0xeb632689d48087 0x129a3b0c7190f85 0x276c2b7478586ba 0x1f4a3e1c6f90f3f) (w 0xeec28b47d38d52 0xcfc3254991823e 0x246430f80830422 0x123a041c6550b3a))) (q (q (w 0xe1c2e7499f93f2 0x17d42b749b98baa 0x177c2d18bea8beb 0x276e08d82f693ab) (w 0x167448c83d10f39 0x27761b484ae8f3b 0xeb2456c8ad094d 0x18bc456838b071e)) (q (w 0x9dc34e43ad8c9a 0x27ae08c82f8915b 0x2bc23049f783fa 0x1d2c2c64a138a2a) (w 0x295e1a9848c9467 0x124252cc0b1114d 0x7dc17c4a7586a6 0xd041ae87dc9507))))) (q (q (q (q (w 0x2ad61df85149567 0x15c2563c27b0559 0x14ec1a44ad98a56 0xf6c51c453b8a7e) (w 0x1b8a29fc6170c3e 0x1dd44994a398d4e 0xd7c25740438086 0x42608485e48eeb)) (q (w 0x15ca572c2d50639 0x193c0644aed8966 0x2bd625986e48193 0x2bee26d84d10691) (w 0x2772429c5eb10a5 0xe143d949dd81b2 0x13941a447b38b9a 0x12043f144e589d6))) (q (q (w 0x11ec1eb89809603 0x2c2624286e49303 0x722509ca130a21 0x174401581dd054e) (w 0xb3c37141c9895e 0x18dc3824b118d86 0x2c9e3618702964b 0xa02597c0670121)) (q (w 0x2cc617a82f9015a 0x1f8a59bc6550291 0x7c259fc341071a 0x2425a5c7130e9a) (w 0x9e41594b55807a 0x19a25aec0d716b7 0x1c7458cc6f51632 0x2d863d28a090f52)))) (q (q (q (w 0x2f7a5b3c26f05ed 0xd0c0464b778bda 0x52430b4b7f8682 0xf3c1e887aa9703) (w 0x2e2e0d18484970f 0x1043864b8d8bf2 0x6f413786728083 0x7dc4e282b1055e)) (q (w 0x279c27f4b9183fa 0x111452b49e78ade 0x1ecc24b801e94af 0x245c2ce8655070a) (w 0x12dc34e401f9176 0x12de4f284fa892f 0x1ece13d81f705e9 0x15c25cec45d0d49))) (q (q (w 0xf4c2884b9f9672 0x277c3e64bab87b6 0x2ebe1eb8348975b 0x1a7a271c40909c5) (w 0x1c025d8c6b904ee 0x201434d4bb38c7a 0x2ed6284861c900b 0x2fa25dec5930c39)) (q (w 0xd0c5094bc184f6 0x17e2047c08f0a7e 0xd8c2e6453f83ce 0x11cc3db4bc58cb6) (w 0x2f1e1d78a128f6f 0xc9c3b983350365 0x84022809d0e2e 0x123c24684fb09fa)))))) (q (q (q (q (q (w 0xcd639d8750864f 0x1dce2f885e714c5 0x108a5e5c6370e01 0xfb41a444238976) (w 0x105c0b4857087db 0x23e1da808e979f 0x15c45e8cb390cd9 0x123401081b297a7)) (q (w 0x11141934021891e 0xd041ac87dc8367 0xe5c2d98b80864f 0x1ede23d87b68fbb) (w 0xfea5c0c65b1495 0x265c2b74bd58cb6 0x2f5e1a08552932f 0x11140d987dd09f5))) (q (q (w 0x1f764f289f90bfe 0x2be25f2c34b0b6d 0x35c2554be787a2 0xa942574beb88b6) (w 0x106e20d8aba97db 0x1a7a55dc2610ce5 0x15343814bef8d4e 0x22a612c88a88a9b)) (q (w 0x1f762b787dd0f45 0x2fce3348b390ae5 0x19445fac5650e15 0x2f561b38bd497ef) (w 0x292e32d85671495 0xd8c32d8567157d 0x12bc055820e957f 0x2dba5fcc3630ace)))) (q (q (q (w 0x26b25b7c0af014e 0x15ca5fdc5cd071e 0x104c2f08ba5974a 0x24cc3a1802097fb) (w 0x1d0e5df87ea8043 0xd22499c6a70d1d 0x159c3854bff87b2 0x300e1a186469803)) (q (w 0x155c602cb390cdd 0x11142474c07882e 0x22a645488389813 0xbda605c4450919) (w 0x11141054c0d9386 0x11941cc4c0f8d52 0x30462b083f888cb 0x135c609c5351425))) (q (q (w 0xd642534c158732 0x1d5c3b7435988ae 0x305e36186e48eaf 0x1c0a60cc9810dc1) (w 0x96c55d4c1b8d7a 0x307610a87009577 0xc7260fc6df063d 0x1c743378c21846e)) (q (w 0x308e20485730f52 0x1b7c2eb84b3119a 0x2f642b74c25829e 0x79c18e4bd98a56) (w 0x30a632d85f9184f 0x1c2c6148c251179 0x1b7c1c788c3183e 0x175c61188bc983f))))) (q (q (q (q (w 0x12cc36f831f029e 0x6cc3bf88ce9847 0x188431185b31196 0x8dc0f3866b0bf2) (w 0x175c46688911172 0x1dfe5d488ce8367 0x279438e81b30639 0x15bc3d187a913f2)) (q (w 0x159445f88c1174e 0x53c61183e30ace 0x1b7c36c8c1f063e 0x12cc46188d3119a) (w 0x7ac18e41b3871e 0x6cc1c785fd03ce 0x1b7e0bb8bc28367 0xa7c22080b708e1))) (q (q (w 0x1b8c24286a70506 0x22fc26f84d11072 0x224445c88c514ae 0x110646784b311a6) (w 0xa3c3c884990809 0xecc37184850a22 0x231c45d8afb09a2 0x123421f8042880b)) (q (w 0x230420288bf06a6 0x23242ee85db0882 0x12cc45c88c502fe 0x234c31188cb0c4e) (w 0x1024469852b119e 0x101623e84848087 0x1b7c42a44418dc6 0x27e452087a50086)))) (q (q (q (w 0x1c74336866f0f46 0xc7c0a785730f52 0x102418e82370966 0x2ea45124043919a) (w 0xc3415688b488e3 0x76c268c86f1752 0x1ae426fc4710ce6 0x22f402186e30dbf)) (q (w 0x69c2204043863a 0xc7c18e817704ce 0x188c51c86f48f23 0x1e945048bb71196) (w 0x1e4442a852b0ade 0x53c25988d3119a 0x2edc4654c1f863e 0x1ea438e866d0c46))) (q (q (w 0x97c40c84170aae 0x12cc46988cd183e 0xc7c0a7831d046e 0x105c5e88556983f) (w 0x97c12c86729847 0x232c3118c231032 0x307c37186b9176e 0x8dc25988d3119a)) (q (w 0x307e18f814f063a 0x7f445a89c5055d 0x5f4276886f061a 0x1b8c3398267051e) (w 0xf440a4861d041a 0x1e442ad817f067e 0x2e2c23d831f063a 0x232c37186df08f6))))))) (q (q (q (q (q (w 0x1c7433686210c46 0x10c20485730f52 0x8dc0a78c1f117a 0x234c466831d063e) (w 0x10e0d984b31186 0x1f0a36fc4850dc5 0x14cc02147918a56 0xac05380dc8087)) (q (w 0x22d415682af0936 0xbdc0be886f061a 0x68c0d3828f04ce 0x121426f831c8f87) (w 0x11f418e831f0f86 0x6cc02185330dc6 0x19544ce88c88087 0x137e3d3870b0eca))) (q (q (w 0x53c0bb88190aae 0x14ac26f856e8f87 0x137e0a787c310aa 0x10242ec8c050ae5) (w 0x2edc00f88bd1192 0x12cc26f86a9119e 0xc044d344df829e 0x104c2f186b10f87)) (q (w 0x19ac37a86fb081e 0x1e9438e8a090cda 0x14ac141856f0f52 0x5dc12c88550ce6) (w 0x2314611881904be 0x53c11b88911172 0x188c26f88ca9717 0xc7418f82371716)))) (q (q (q (w 0x307e46884b31186 0x277c3c6c78d0add 0x1ed40c785b6984b 0x75414f8719069e) (w 0x199445e88c90dae 0x231426f8bb7003e 0x233c25988911172 0x63e31188cb0c52)) (q (w 0x1d7429283030df1 0x1f04161873f053e 0x1c7450487650daa 0x155c3d487a50f4e) (w 0x5d440c8839082e 0x22e4462812302ee 0x2ff431483131122 0x6321a7c14f0d52))) (q (q (w 0x1a2c34684430536 0x1c4c3da875306ae 0x178c1abc29f0e32 0x1b444ce86d505fe) (w 0x2a3450487650df2 0x15bc3d187a50f4e 0x2ff41a788550a56 0x224445c88c50d52)) (q (w 0xd3e3148623029e 0x1344221c1db04cd 0x2462238c17708e2 0x1c2448b801f07de) (w 0xb240be8838803f 0x104c20b829f1032 0x1b5c33786b30d62 0x7c46485d9133a))))) (q (q (w 0x1ea43d3871d0eca 0x11c442a852b0ade 0x188c465834f119e 0x8dc0a78b8b0c42) (w 0x22e4462831d063e 0x307c25988cd1122 0x7e46888c3119a 0x26f433982591031)) (q (w 0x18c445a88390596 0xfbe43781e3061a 0xaea238c3210966 0x1e9c3b286d70bb2) (w 0xaee15a84b308e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,3813882065134267505692918882532686877061300258),(15,41210936222109154541990856880752140334),(16,465523227633248939804593254790408115388482),(32,16617053857906804222867419894030376966),(33,623997044287548750222364885038),(57,1094498417932353582),(65,623995230898868875571689275438),(70,1013422079767593006),(71,41875590804632092314949770240880984271),(73,896317493198766215),(75,9187573055923462799573),(79,106114684526737),(80,121508115734677),(82,13208337187768711700559),(94,927821796849270862),(100,623997044324487282064988283088),(101,1121530462130938039),(116,6420165078615556407342),(129,100949254004974105169363023),(132,2434149150677748508063339809095720),(146,16175161566),(155,1089999759597133854),(158,15973753051),(163,1121523865061171383),(164,16242229475),(174,1008885485730537503),(177,3122240455364105195389349438561857214248787978),(188,8523395656831687974929),(191,15772475614),(196,10847144907794660253702),(198,1378131176279400466),(199,154695407429885517285693384242449418313097822006879583233462665262),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(214,107214464712872),(216,10846928735012546469894),(217,623994323946200200274788073518),(223,139104933011692),(228,4706091024657837519533771406647470),(229,128658297348290),(230,1035927981128999046),(239,37783212016548400826384464),(248,1342097980676988938),(255,1053937981860438154),(260,5050889511737605886570319717138626),(261,36574286084332234618626073),(263,8523395679932775022799),(284,13577348635934796931113),(289,1035943925054292115),(310,2515266406971510306941989988876316),(320,1089971177462849682),(335,20771479616325677961960456857401491490),(348,1116976274834137143),(349,2620639767628398361295758911004343555093962798),(372,13208413754460270772294),(373,7084382990303103352984),(392,1783460640435060766),(403,73148203422957272563310793),(404,8966117537150907105427),(405,194621209362531),(410,11252964273515818975266),(411,1612380482799722594),(423,262726901237650283485950441511291913437230),(427,18580987471327019052898902292183840521992268021012204586598434),(428,73450434882364529484357833),(437,1035945575865450695),(438,963883583378350214),(439,1035941177416278150),(440,569519823360496332880223944838),(441,1035945575865442438),(445,16617155289764583561958767352223170594),(456,1103501219409182857),(460,9187505493132019597506),(465,869295345343209622),(468,12175256455500821782538),(469,7637740267719808303134),(470,76473450479736795956920521),(478,981897982156300426),(479,1053955576194228362),(480,1053962173263995018),(481,1053962173398212746),(486,128452353245149422426865676),(500,981902380739747986),(501,3039579),(502,76473745596115677668245698),(503,58489946777681119103442046446828453934),(504,136902151168160),(505,8781650092016033906769),(512,1661896989761962044),(513,101167352135815),(514,1135041812513890484),(515,1896063827473743894),(524,37783212016548399215509552),(525,8892357580805304344770),(526,8412728724089973891266),(529,12618009843415447429145),(531,5030639290387257416679358402330774),(533,136901614223406),(534,35063091961364546388115530),(537,1711498158918238300),(542,3514715),(544,76171514204269013099806900),(545,8855234388183685062800),(547,999919527894007947),(549,125903880405126),(550,106115154288793),(552,132504104575136),(554,1094492919233298567),(559,1117027414004367540),(560,1089988771796639890),(561,1089990970819895442),(562,41377049146859843824519398798516674754),(578,1135041812513849524),(587,75264598406563314047271062),(602,1067476821644869837),(603,1860037229746470986),(606,133056612294850),(616,1094475876199088174),(617,8412692696941886718105),(622,14899863727),(625,111225787599529900205940815),(626,9187505488733100589209),(664,15973703895),(665,1121502422503899182),(669,8412710713539151020189),(671,1080992019110232241),(678,139104597221533),(682,1135030266232520860),(683,12987016787981636993041),(698,2454451367624149555046293497446417),(700,2170475350252355925755882562535503),(704,309521584070648513799190675530),(712,284758853980834210783664201807),(715,113811266068619),(716,968389382498336903),(717,100616656593031),(719,136355079839911),(720,1135043461982863540),(721,1135043461982617785),(722,15705358563),(751,1135043461982617780),(754,13282196222757367775272),(762,29319845722928921511723030),(763,1117024664621465768),(764,1080992019110232232),(765,1117020816129196200),(766,1117024664621220008),(789,1458219),(790,981902380739747991),(801,1135039063399416012),(802,1135039063399415980),(803,1080994218401956012),(804,9187347845151942098975),(805,1135039063399170220),(825,810743601982406702),(831,1026940026280878283),(863,1094495120404332698),(866,1040449725382910154),(867,1103514963975757970),(868,1117027414004408500),(869,131406874820783),(879,76171514204269012764262580),(902,2028448957264014187361744988487686),(903,14499438098204019736582),(904,14647012050793696149510),(905,14315123789751604543522),(906,14942159955973048975366),(907,15089733908562725388294),(908,15089887040847405711394),(909,1715937986266988600),(910,3481969),(911,3547457),(912,9335079443521531822237),(915,3481873),(916,3514641),(917,3547409),(919,3514649),(920,3547417),(923,3514653),(924,3547421),(925,14499591230488700059682),(926,14647165183078376472610),(927,14794739135668052885538),(928,3187043),(929,3039575),(930,130853629116555),(931,3186983),(933,8892357587952331268290),(934,3186987),(938,11326598117525976858630),(939,11326751267404990971970),(940,3547447),(944,13318999609771288756258),(945,80273610948638),(946,3449209),(947,14942313105852063088706),(948,123706736386193),(949,1035908187906162790),(950,136355885244595),(951,15052993570294320398402),(952,1089951383434608754),(953,9187564044322335940742),(954,8191327264457543041159),(956,1080944184179867760),(957,123706736386201),(958,12953452601),(959,98417968562222),(960,4665511348960878666577369881968834),(961,133605830877301),(962,8523395679932775022793),(963,702641815480746012),(964,15772426447),(966,106391892029924765593878557),(968,37783211944479808718897181),(970,8855486620552901755047),(971,3416411),(974,4929214864481350121460823431430338),(975,1715924790516842528),(976,1116972981198831736),(981,1121520017039089872),(982,1053922586415644778),(984,73148793799839022436278411),(985,133606434857133),(987,1058466323519676623),(989,3449191),(990,8302030243594234626078),(993,170157800514327138535910292746713447022621),(994,34156139382762341008801834),(995,3416427),(997,2974043),(999,1013430327111753936),(1000,8633945522390900760714),(1001,114852565094406983399596124),(1005,72241730450702581410390176),(1006,181107641340511310319156919129828737229224363539316768),(1009,76171514204269013838266580),(1010,3039591),(1011,3039595),(1014,8301904123565697523758),(1017,68916963067816319242608790),(1018,68915929865480813025755282),(1022,8892402621749313249456),(1023,927837183837200401),(1025,927837190413991967),(1026,9003105606939157643476),(1031,5132063720829920483788770644697288),(1035,1053937981860438171),(1039,1040453571391389742),(1051,684627416971264024),(1055,7121276478999941726232),(1065,9187550532427432255689),(1069,981878737481195666),(1078,119858714083474),(1097,133605831188693),(1099,819735405792378934),(1101,864771402066083904),(1102,133605831123122),(1103,16309330130),(1104,963869287847886934),(1105,981864992377716826),(1106,1008886590141939808),(1107,14161428627),(1108,477900774514245083507443744792),(1109,68009198580250194114625567),(1110,134156727894197),(1111,15503966415),(1112,1040453571390849070),(1113,1135006073687965820),(1115,1085498367919333552),(1159,16175128798),(1160,963850593868234838),(1161,3121499),(1162,134156727500883),(1163,1094503917638443206),(1165,1139544311555875029),(1167,1715922041670549530),(1168,34156139369251542462447686),(1169,1134987379708313724),(1177,1666466560019677234),(1213,8966117539351138853062),(1214,1139544311555596466),(1215,123706736386205),(1216,1026942225639678146),(1217,1071978770998050897),(1218,1071978770998051017),(1219,3383655),(1220,9150621011627119288416),(1221,616566683599825468032359530663),(1222,3088753),(1223,1697919188905623600),(1224,1058466873409683595),(1225,12215238721),(1226,1544788004676763680),(1227,1697910392007360544),(1228,36573843403003012200005657),(1229,36574286124865180886564896),(1230,13872496542763753201752),(1231,1860035030454779926),(1232,20106865608529699711243525526577840162),(1233,3088743),(1234,36574286196931022469922886),(1235,2028448957264014187371642338213922),(1236,3481959),(1237,1540347076943732758),(1238,614090803816416130059610947782),(1239,1558330689328922698),(1240,164715443065075300034506988143020549177378),(1241,130857655722150),(1242,828762948495417479),(1243,869295345343209638),(1244,1071983720075436198),(1245,129204092256286),(1246,12987016787981636935697),(1247,12886392896),(1248,564567761230140812156959137927),(1249,1094481374092542086),(1250,7932924206094562181166),(1251,828762948696940713),(1252,999917328803635350),(1253,34156139369264188121284678),(1254,36574175493949131160223792),(1255,309521583996834513706558095408),(1256,1085498363825463466),(1257,139104596893867),(1258,623996742240588306150480822446),(1259,8781695141208057634991),(1260,5030592245946530158944270576828599),(1261,14698299549),(1262,8523395679932774801543),(1263,3514721),(1264,3481935),(1265,1085473625417785504),(1266,3383643),(1267,29319845736440269612777498),(1268,9335079445721964413122),(1269,11409793163),(1270,1139531664957218976),(1271,1076465869292830766),(1272,999912930287337647),(1273,122060556427459),(1274,16980418780),(1275,15771869323),(1276,3383639),(1277,27808651554922487624187926),(1278,299616249518986732073845473305),(1279,36574286084332233813327894),(1280,106114617548960),(1281,9335079443522806939842),(1282,9150593984536427307062),(1283,2892119),(1284,3416445),(1285,6420115518126182506542),(1286,9298028306845622304814),(1287,869296444452053116),(1288,2072805),(1289,73148203431966121018425546),(1290,12215238702),(1291,1490991),(1292,1491118),(1293,1071958428422103210),(1294,1071958428422103213),(1295,12214345758),(1296,1139547611231617208),(1297,15973753047),(1298,106115221569709),(1299,1458315),(1300,8264911540831501680686),(1301,67103315912804819283296390),(1302,122060220686486),(1303,105564793733175),(1304,1071986469458493615),(1305,596756016009306079611418329248),(1306,132504104665263),(1307,1139547611231699122),(1308,136904768422005),(1309,1094504467595583658),(1310,15973753039),(1311,1071983717189550255),(1312,3383631),(1313,1589814654229102662),(1314,76171182144862937689981130),(1315,2842967),(1316,1544785255830536218),(1317,127008023118031),(1318,31435871735624143372337174),(1319,123708011634841),(1320,1035945575462789254),(1321,1044962120432017583),(1322,1071983717189542058),(1323,103367400792108542938767439),(1324,1728659),(1325,1573038),(1326,13208413754460270542886),(1327,122607291908235),(1328,783706608773414958),(1329,1035923583082487942),(1330,614091106047893552814687125672),(1331,1071962825931694246),(1332,1071962826468614313),(1333,12282405034),(1334,16711983288),(1335,101167351906451),(1336,101167351931027),(1337,1085498366644265136),(1338,12618036865563303206934),(1339,9150548926544216793134),(1340,9298167939323382202461),(1341,1135039063399211180),(1342,13872514559911175847992),(1343,3383659),(1344,3088747),(1345,15772000410),(1346,1116994424628682904),(1347,999919524134936651),(1348,3449203),(1349,8265127721861362417808),(1350,3383667),(1351,8781650096414483144839),(1352,34156139382775536759210026),(1353,3039601),(1354,1855549573910167608),(1355,1135037413930401964),(1356,12416622746),(1357,3121529),(1358,130853696299181),(1359,2028404384168011861222355525255174),(1360,13872496542212319518776),(1361,13872496542762679066649),(1362,1135043453391888414),(1363,3416435),(1364,3088755),(1365,1697920838911410226),(1366,1860050425496748082),(1367,1630414672786972770),(1368,71939572769261121202372742),(1369,73148535482366097423524041),(1370,579423041886100374585972310154),(1371,8892402627796627103919),(1372,693273020434100506016427982865),(1373,8892199937224012578862),(1374,14020088509751603503133),(1375,1058472920455176331),(1376,1071966124533735559),(1377,9039913523944877555868),(1378,130857655730351),(1379,133603012305062),(1380,121510733439146),(1381,1008885487811026975),(1382,16980344949),(1383,999920078253867155),(1384,3481963),(1385,1071987015187538090),(1386,130853629149353),(1387,16980476021),(1388,12987070831176628568093),(1389,106115154444457),(1390,8892402622299001921734),(1391,139104664518869),(1392,122060489121946),(1393,2028463814962558657141726528421898),(1394,136902151168176),(1395,71939646493174924548374592),(1396,14020088508102268911676),(1397,9150449786876590481433),(1398,1585386372356243488),(1399,13577366650333239574576),(1400,1040453574143369418),(1401,68917073748282960657318082),(1402,136905573728345),(1403,999917328870465671),(1404,8412710712439907877058),(1405,9187505488733838868674),(1406,8191327264455261339783),(1407,614091106047893552814687387848),(1408,623997044472097264001439473880),(1409,8412728726839155589314),(1410,113811198918822),(1411,16175055055),(1412,76171514204260216671240372),(1413,104576031414278396255133725),(1414,9150449853405299318936),(1415,36574286205929974313451570),(1416,1139547610493149365),(1417,8633940980853356912704),(1418,9002983991055238496320),(1419,8781650092566124912779),(1420,7708226848520150628444872972664912),(1421,75264635363109006095352008),(1422,1121515066820534441),(1423,69519986937908557633470598),(1424,8486326530506415587462),(1425,8855306449626147848336),(1426,139103993299117),(1427,139104932823221),(1428,32342381650910976496189482),(1429,133602945056918),(1430,1013431976446238880),(1431,515044718053547159299254468744),(1432,133053122248874),(1433,1094503914349478027),(1434,20771641895409547508742027653908070434),(1435,133056947904739),(1436,3023201),(1437,16308953242),(1438,8966117539351138853014),(1439,76171514204266814009647305),(1440,8966135555399117086874),(1441,8670969634171249090758),(1442,139104597319899),(1443,1121530462063894697),(1444,136905573990569),(1445,247603725590029681966163705866),(1446,999919527894032538),(1447,133605831098551),(1448,8302034753246612430993),(1449,693282995252667918627511648273),(1450,515043509127709528072547041414),(1451,1071983718934585510),(1452,579423041886100376785130193090),(1453,100616455241875),(1454,118209782268051),(1455,13356005721448725102666),(1456,874060931337305936670510252112),(1457,29319698144468883111936022),(1458,106115221397657),(1459,12282405018),(1460,32342381650910976496230442),(1461,16443154602),(1462,299615645461932312132019552281),(1463,1040449725315375251),(1464,12765709902292852490266),(1465,113811198918825),(1466,29319845736440270149648410),(1467,1121523315305275561),(1468,134156727894199),(1469,13577312604388663763017),(1470,13624492171),(1471,123709353738286),(1472,1040453574143377615),(1473,29319698112943136233275424),(1474,783705505301643295),(1475,1121520016703463627),(1476,8781695141208057634985),(1477,262727399961909160568850223873010455740462),(1478,623995835435588178280642674888),(1479,13577312604388730871887),(1480,581901641863140188680963317806),(1481,134156727763127),(1482,12987052816778924392473),(1483,16308953258),(1484,133602944966795),(1485,1035925232752582790),(1486,1094498968963268755),(1487,1661881594988331040),(1488,106115154313369),(1489,76171477315282266889027794),(1490,36574286156395326617550880),(1491,9002794787637979471918),(1492,133602676686894),(1493,1067475172176052429),(1494,2974049),(1495,8412710709691464351938),(1496,136905506832565),(1497,139104597450925),(1498,71335294344912791315759259),(1499,15772401871),(1500,1013431976714764369),(1501,36574175471427834488602680),(1502,1062978718233084003),(1503,3514711),(1504,8966153548904489402536),(1505,95667175940142),(1506,1044962122311327951),(1507,599230082514666463382942113997),(1508,1697919189174255696),(1509,139104597401773),(1510,999917878962176135),(1511,12987016787981905403921),(1512,1589832798117167152),(1513,34156139337732942207516704),(1514,1040453573673607303),(1515,8265136760399987286172),(1516,37782916796574629366071325),(1517,132504104665257),(1518,569519521424225367597751271618),(1519,1121523865061089449),(1520,13577312604388260962352),(1521,616567892894588977933727752392),(1522,1612398074985767010),(1523,8412710712439840768194),(1524,8486331036855090659496),(1525,8966117537701804040339),(1526,67103352950434545674936499),(1527,133604757094517),(1528,1562802403186180128),(1529,34156139369260888915312672),(1530,15973703887),(1531,16175030479),(1532,1040450275608486035),(1533,614090803816416130059611087046),(1535,8744783628215627874498),(1536,15973671119),(1537,1080994218402029740),(1538,1589832797848731696),(1539,34155991763778151360233489),(1540,12618090910408166268950),(1541,12618090910408166268998),(1542,1094481372414820486),(1543,309521584070549424160954048537),(1544,1071980420332642506),(1545,599230989282818150649661333706),(1546,41377130276498258431201094587790213314),(1547,1139547609419415733),(1548,75264635327079109094940866),(1549,139104530170037),(1550,139104596926637),(1552,12953518129),(1553,34156139337730741036646417),(1554,129663714057506377206972445),(1555,128106058154153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7433684091161 0x273c46486230f52 0xaec46583ef08e3 0xc8411b82b50966) (w 0x1b5c61287f88577 0x206226fc2b50966 0x15bc0b481671152 0x23240bf88cb08e2)) (q (w 0x215429584df0bb2 0xc8411b81e30576 0x180a15dc2b50966 0xbd4465832b03de) (w 0x1c4c5d4817f0e82 0x1ac410088cf031e 0x19cc2f186a90d66 0xb2c16886d70daa))) (q (q (w 0x23244c38a7f0eca 0x2db43d187a7116a 0x21bc20b8557061a 0x224446281771032) (w 0x20e40a782b50966 0x7c20c7c2bb0202 0x2d7c1cfc603073e 0x1d043a6876f0656)) (q (w 0x232c18087130e32 0x232414f817f0df6 0x178435486b30d62 0x1b5c36a85d90bc6) (w 0x1e9c53f8a090eca 0x14ac2b787a30f4a 0xaec0a7818f10aa 0x12cc44888b9118a)))) (q (q (q (w 0x277c1f7418f856a 0x233c35486d50ff2 0xc8446682b50966 0x2ea448a80208577) (w 0x103c45e8567117e 0x1ac414f866d0812 0x178c2f086a70d66 0x1d9436b86d50bb2)) (q (w 0x1ea43d389f90e3a 0x224445c88c50f46 0x12cc15d83ef0043 0x8dc466818f056a) (w 0x29f446742bb8642 0x1e343d380210eca 0x8dc15d88550a56 0x63c15a84b30642))) (q (q (w 0x199436b42bb919a 0x14a437d440f8df6 0xa7c3ae876f0606 0x1ac4100873f0e32) (w 0x19cc2f185e10d66 0xb2c16886d70daa 0x1e9c45a8a090eca 0x21bc2ab830d0f4a)) (q (w 0x231409181771032 0xad418988911172 0x1ec0c344df829e 0x81c39d8751048a) (w 0x233c14f80210df6 0x178435486b30d62 0x1d9436b86d50bc6 0x1e343d287a71412))))) (q (q (q (q (w 0x40426f88550a56 0x7c15a818f0576 0x23140d9804311a2 0x234c46688911172) (w 0x7e25988c30626 0x10e35986b1053d 0xd5a0c7c3d500c9 0xc0417f85e30bc2)) (q (w 0x1bd436a86d1133a 0x2a3435486f90fa6 0x1d943d28a090f46 0xd3c37a41b38f4e) (w 0xb2436b42bb8d52 0xe7c46543578bc6 0x16c1e683970106 0x20fc45a4083848a))) (q (q (w 0x19ba1cfc30d02b6 0x233a1e6c4130bc2 0x1ae445f88c10fba 0x1c2c33985670aca) (w 0x22f440c865704b2 0x188c20484171196 0x79c335866f0c42 0x22e437386e50bae)) (q (w 0x15bc3d4871d1122 0x3a2209c237029e 0xbdc157802b03fa 0x2ea426888cb05ea) (w 0xaec5c588cf0c46 0xc3445a841311a2 0x15bc3d28a0910de 0xc7c466831d029e)))) (q (q (q (w 0x3a646988c3003e 0x20e42b384bb117d 0x206432b817d0e16 0x102420b88cb117a) (w 0x1c74335866f0c46 0x2e0453142bb8f52 0xabc156856701b2 0x19cc25d826f117e)) (q (w 0x20640be82591072 0xffc2048417117a 0x175c0f382bb0ae2 0x21bc18688b50dce) (w 0x1be215dc237029e 0x178c367829f05fe 0x1c74504866f0cda 0x105c2b887a90f4a))) (q (q (w 0x2d940be88551032 0x130426384cb1072 0xc7411b82bb11a2 0x53c44888b9118a) (w 0x7c18f88cd01d2 0x2e2a074c8d31186 0x1b9c46884cb069e 0x834467826703ce)) (q (w 0x46c17b82f91752 0x5dc0ba8839063a 0x147429588c110aa 0x234c466831f01d2) (w 0x308a00fc01f1186 0xf3436a88190086 0x1c743b2825906ae 0x1ea43d386731072)))))) (q (q (q (q (q (w 0x22d42b782cb05a6 0x22e4462830d073e 0x78c11b82b51122 0x5fc23888ca8087) (w 0x1aa446488cf0042 0x1d9436b86d50bb2 0x10c43740218f4e 0x10e190853311a2)) (q (w 0x845048765081d 0xfba074c7a50f4e 0x8dc21588d10042 0x10c29588550642) (w 0x2852021c2b5119a 0x132c41c82bb85a6 0x10e021853311a2 0x1d443a6832b0105))) (q (q (w 0x1c4c46487b50ede 0x199c35887190e76 0x75c33285d90bc2 0xbfc36b86d5119e) (w 0x29fc3b282070366 0x1ea43d3802110aa 0x15bc07484df0f46 0x233444888b9118a)) (q (w 0x53c15a831311a6 0x7c021853311a2 0x2342010c8d31186 0x137c041c86f0c92) (w 0x2334010852b10aa 0x234c461801f0086 0x8426580828043 0x230c00f82bb1072)))) (q (q (q (w 0xac0558190803f 0x8cc0e281ca8043 0x8c445a404383f6 0x3a60fc82f88107) (w 0x23ba195c4d9095d 0x7ec17d434f858e 0xf360278192873f 0x236a1f7c4bb11b9)) (q (w 0x1d445a440f80ea 0x15242a283488827 0x11c6037881a8857 0x2394009800f112d) (w 0x131e08d82f88983 0x2dd2268c06f10e1 0x2426044d98a3e 0x11f4239869a8983))) (q (q (w 0x149603788da89bf 0x2922299c59d09bd 0x8ca318cc0b088a 0x304c1a4464984aa) (w 0x199e23d8af28ccb 0x2a52316c4730c59 0x123c2eb86fb93f2 0x1d061e783c08e7f)) (q (w 0x12323a6c70311e1 0xbd2246c501148e 0x148c3a6475184ee 0xf4c1de474d8a36) (w 0x13fa3a9c61f0c32 0x13ca3aec6070f96 0x6a277c4ef0682 0x6e4fc8a410206))))) (q (q (q (q (w 0xc8a260c8e50981 0xbda279c25f05c6 0x268c2dd478d84fe 0x270c5ce47b58dae) (w 0x1a723e0c8d9112e 0x8ba3e5c2770d72 0x2b417a47dd8372 0x134446d483f85f2)) (q (w 0x42c5b888df076a 0x215a268c9e5072e 0x147429588df0236 0x134626887a30ae2) (w 0x20e11b823d0105 0x206a454c3db15fd 0x186a458c8eb081a 0x5a4428491587b6))) (q (q (w 0x24661b283f482d3 0x2c6a4d1cb010dc1 0x1a2a50ac7e3171a 0x18843364a478fca) (w 0x6841258a649493 0x1f963f2868c94fb 0x2a564ce8aa90d15 0x2aa61a4847b0a25)) (q (w 0x2eba579c0a90329 0x2c0628c851508ea 0xdba3a0c74107f5 0x2e0625884ab070a) (w 0x1a925c5c7650da5 0xa3c3524b8d88ae 0x2aa25cec4570d36 0x70c1584aa9969a)))) (q (q (q (w 0x64c0c882349753 0x2ff61b185d4975f 0xff41fc83831601 0x304e1ae83489603) (w 0x1c0c38083db0aa5 0x1a9c200866a983f 0x100637386e50bae 0x2852612ca6d12c5)) (q (w 0x2f144ad4a15967e 0x1c0259fc5ab0b5a 0x96c18e4c29851e 0xe3c1c384ae9857) (w 0x181c3e387b8985b 0x2a1c3484c2f8b7a 0x260c3364a878c0e 0x2a6e54d86f69307))) (q (q (w 0x2b76328835b15b9 0x1f4a618c5950c05 0x16454f471b8e36 0x2cc0974a9f80ae) (w 0x1ad45bc4c33821e 0x8442a38646986b 0x30de380870305ea 0x1c0a61cc6350e01)) (q (w 0x140c3814ac99592 0x1c04564860b0e16 0x30e41988afb100a 0x140e26f86b50d36) (w 0x1ad428185af0e01 0x16b45e587f48a07 0x1b945a486e10516 0x1a6c19880b10a06))))))) (q (q (q (q (q (q (w 0x187a281c6b50d3a 0x2052402c61907a6 0x2082564c07100ea 0x2b26564887900da) (w 0x235261cc40d0cdd 0x2fca4c9c993145e 0x1d443f4a2f8812 0x21cc0af881c97e7)) (q (w 0x7dc30e4c3b91fa 0x21140ad887c987b 0x213c0ad888e908b 0x15b42b988450a3a) (w 0xc3444448458812 0x19343198618987f 0x163c09a85589883 0x88c2dd4c438b12))) (q (q (w 0x13fa111c353130e 0x1dfa5f8c51f17e2 0x1c543a7477f861e 0x243b841f183e2) (w 0xbda38ac961001e 0x2d3c13d843b135e 0x188428d87048e9f 0x9341238008935f)) (q (w 0x93412387f4988b 0x31264418012988f 0x220c00780090ec5 0x13041868c4b9892) (w 0x8b432e81cc989b 0x6041904c4f8462 0x64c0c8822e98a3 0x6b4007800918a7)))) (q (q (q (w 0x1d8c0fc8c4e98ab 0x313c4418008989f 0xc3462484c1061a 0x12e45ba4c498982) (w 0x113c60f888e989f 0x12ac271876d08ae 0x12e43d4887b0e3a 0x21fc20485750ae2)) (q (w 0x2d62271c88d0bb2 0x1c0c382876d0c82 0x147c295887d111e 0x222414084e30a36) (w 0xbd44438879110a 0x197c32e8653107e 0x205411887090cb2 0x7cc43b887f10a2))) (q (q (w 0x1c2432f8b5889c7 0x8c432f852498af 0x206c18681f318b3 0x5d408084e3061a) (w 0xc840a780fb02fa 0xb7416982b51892 0x40662882e305ce 0x4041698a170575)) (q (w 0xaee1d08bf08203 0x311400780130ec5 0x91c260830d1106 0x40417182dd05a6) (w 0x148c38288f08203 0x40450c42dd8a36 0x4c62a410185a6 0x138e4418a9d05c7))))) (q (q (q (q (w 0x26fc50fc309143d 0x141c23a8462937f 0x1c04240845e9893 0x312a62ac70518a3) (w 0x247c5744c5b943a 0x2aac369491f8742 0x222c09b8aa51557 0x3176446826b04f6)) (q (w 0xbd254dca9b0da5 0x317e44685d918ba 0x318638082150459 0x3184631c6a71555) (w 0x9ec151888b026e 0x176462f82f504d6 0x197432988851112 0x312c0f98c5b0cb2))) (q (q (w 0xb3452d82b5111a 0x4044df82d705b6 0xacc06a88f898b7 0x1a340d7835304d6) (w 0x31962ca85b90b6e 0x7e405780091135 0x9ec17a82f703e6 0x24146328909169e)) (q (w 0x86c32c86cb13de 0x226a632c8f51202 0x7e40048c678026 0x2c4a634c90103e6) (w 0x52410a868d0c32 0x261c5468c650462 0x16cc2ec86d30fde 0x240441f87f504d6)))) (q (q (q (w 0xbd413d890911ea 0x197411a4b1398d2 0xad4589cb131206 0xbd415182db1216) (w 0x296c16682d718d2 0x40462d8309137e 0x272e1a989ca98cb 0x1fd463286a718c1)) (q (w 0x240417a883f0546 0xb3416b8c6911ea 0x316c1848a5b137e 0x3c6334c618202) (w 0x2742632c9010012 0x318448389d18ca6 0xc246328a5b18d2 0x26fc16682d718b6))) (q (q (w 0x2c4c4834c618202 0xa8c48486a913a2 0x242c15a82f504f6 0x319452d8c6905b6) (w 0x24344df82cd05ae 0x316c184810118c2 0x188c2ec8a9a8203 0x1a7444e85a285b7)) (q (w 0x316e32c82309627 0x2a5a630c653045d 0x319e33e868307b2 0x13fa635c51d123d) (w 0x1b52636c68d07d6 0x2c428c4c6f932e 0x31ce4dc836c98e3 0x31d6481835311f1)))))) (q (q (q (q (q (w 0x8ba63bc0af0d3d 0x2c9263cc1e303ba 0x16e2628c63718a2 0x11146274c7b930e) (w 0x2b7e56f845e989f 0x7fc1ed86530c8d 0x31f64e987030e02 0x29f631e865314f9)) (q (w 0x8ca63fc1f305f1 0xa2c17a4c8183ba 0x321626e88da9907 0x321e0f181dd0459) (w 0x24b256fcadf0b41 0x21a2644c40b082e 0x19ba434c51d0a3e 0x18cc5324b9f973e))) (q (q (w 0x6441594c8b8352 0x323e11e8c22991b 0x8c2648c6cb0d39 0x30b42fd4c938cbe) (w 0x325e3a58682992b 0x32660b7841716d9 0x181a64dc65d1701 0x147c1d0856f175a)) (q (w 0x14645a683be975b 0x29fc5468a86993b 0x181c3f38690950f 0x145428983970876) (w 0x2a1c3d185710a36 0x70415947e78b2a 0xb7c1728008950f 0x32862058572993f)))) (q (q (q (w 0x1d4a651c2270e15 0x19542e94ca58cb2 0x2a6414082f6994f 0x71c30885a49953) (w 0x2cac38582f51626 0x14ac4a54cab84f6 0x20b242fc86910be 0x2c3a416c8310d52)) (q (w 0x1a3a434c43b0966 0x1692587c7991512 0x1562656c64d0c9e 0x303a657c58b165a) (w 0x26546044c0f897e 0x32c62ca88e6932b 0x1e24352865b0395 0x89c64141cb8e16))) (q (q (w 0x32d61ed86469967 0x32de381870103f6 0x32ee1498cb99906 0xc7a65ec1b70465) (w 0x330641d8cbf8202 0x312a661c1c50469 0x32fc41a4cc5997a 0xc346604cc7937e)) (q (w 0x1d8a660c9bf198e 0x192663c897061a 0x19609d813f07ba 0x26ca09fc1fb1949) (w 0x7ec30f43dd8cb2 0x329601583dc9367 0x1f161d0840d0f89 0x332646f830511f5))))) (q (q (q (q (w 0x332e19f83410ab1 0x29e2666c6211461 0xc34470485f90be 0x30fc4754a7990fe) (w 0x59c5528c6e987f 0x2234428888b0996 0x334619089be999f 0x21ea669c2e50645)) (q (w 0x1e3266ac6d5097e 0x45c0324c7798ee 0x33344434065801a 0x1f4c37a8397199b) (w 0x47443e852309fe 0x28243f789e50216 0x21ea66bca990fe2 0x1b5443f84bf1446))) (q (q (w 0x1944288cd71546 0x223463b888b154a 0xb7c65982930522 0x9d41238253056a) (w 0x30fc660831f111e 0x91c1268c4d04aa 0x28644df8cd110e2 0x1c0465a870299af)) (q (w 0x7ec66cc293196b 0x239a66dc83f063e 0x20045b78a7f1862 0x1f1437a88dd11b6) (w 0x237c31182dd13fa 0x42c08e88e90c8a 0x20fc17b81ef03f6 0x215c18688f10d52)))) (q (q (q (w 0x23bc63b806511da 0x330416f82930522 0x206c13a8c3f046e 0x313466d8cd7061a) (w 0x94c1238255049a 0xc7c50c89bf19a2 0xc7c4df4065937e 0xa462658c2284eb)) (q (w 0x103446d856117a9 0x175c2e742dd87fe 0x1d9430186d70b26 0x19b43ea87d914fe) (w 0x188c4e788e705ba 0x12fc51188dc85bb 0x188c14888e105ba 0x7e40c9822511d2))) (q (q (w 0x330464181ef03f6 0x23bc15a88d900ca 0x206c659823705be 0x26fc12a8c3f04a6) (w 0x146c38d40659432 0x1aa42c7858d0966 0x19465c88f08523 0x94c12a881b02ae)) (q (w 0x69c1868cc11432 0xc844df82750526 0x32041764065937e 0xb761268c4c84eb) (w 0x28640328cd1048e 0x32ec18f4065937e 0x21fc60888788e37 0xffc5b7c417081a)))))))) (q (q (q (q (q (q (q (w 0x1c74302866d072e 0x30c6400880914fe 0x32e62ae855f07d1 0x13f42b0851d14f1) (w 0x1f343e2843d10f2 0x10ec285860310fa 0x188c589869f0b26 0x21fa3e2c10b111e)) (q (w 0x303c28e887b0abe 0x29e429588508f9b 0x1f3443e855d0236 0x1c2c3e2888b0fa6) (w 0x1f16446888f10e2 0x1f36265816f1845 0xa4c14587c51531 0x7bc6188cc105be))) (q (q (w 0x221c38d888f0c46 0x934626831f1966 0x205412a8c3f048e 0x8dc50c89bf04a6) (w 0x2f3406d47c580ca 0x1f1417a4c0f8956 0x934626831f0516 0x1f164df8a19048e)) (q (w 0xa2c3e289bb05e9 0x3134032821b063e 0x26fc50c8247049a 0x1f160e2823280cb) (w 0x7cc0fc8cc50325 0xc824ddc23110ee 0x19b2032c9bf00ca 0xd22618caef199a)))) (q (q (q (w 0x8ca214c429085e 0xf641c84cb38056 0x1b9c33e86e303da 0x1c2416c85f1036a) (w 0x31841088c4a8723 0xe4643b86790722 0x3306128824b1895 0xf5c4f48a030aa5)) (q (w 0x138a662c4810e42 0x1964666c1a1034e 0xe3c3ca4cd1842a 0x262a66bc6e30dca) (w 0x335c242847d0682 0xa1c1e4837a9317 0x1bd4334820703aa 0xa7a0eac66b0dee))) (q (q (w 0xdee16482c3099a 0x266a66dc5b91109 0x21ba66ec87b0972 0xd0c21a4cdf9592) (w 0x338611282ac886b 0x296c660828f16d6 0xbda671c313137e 0x33961478b6b009e)) (q (w 0x8ba673c1c314bd 0x33a63848211042a 0x19aa675c4090ae1 0x1a540a44ced8bb2) (w 0xcae2af832a99df 0x1c12678c3d70aa5 0x337a662c701198a 0x33ce218841f0496))))) (q (q (q (q (w 0x337a67ac44510f5 0x10c467988b70ca6 0x21dc662863d083e 0x17ea20fc63d1106) (w 0x22de34086850c9e 0x26fa662c6c30e01 0x11ec37282df059e 0x48c2b584f70aa6)) (q (w 0x320c40b8a9899e7 0x33de34186530dc6 0x214467989e910fd 0x17bc501872110fa) (w 0x1b0c441887719ee 0x33143178b2707b6 0x21dc33a8c1899e7 0xb7c4df4c199106))) (q (q (w 0x19dc36186e31622 0x2c9c6628c1919e6 0xb644df4b118d86 0x33ce3738c1985ca) (w 0x1b8a67bc2e50639 0x1a0a60cc5f11832 0x6d4385867d0722 0x287c52d865304a2)) (q (w 0x21ca1c8c3130be2 0x306436e839117b6 0x287e253887a8723 0x312c2f8839119e5) (w 0x10940c343919622 0x30662b08b069623 0xbdc0278c770241 0x2ada679c27705ea)))) (q (q (q (w 0xbdc02781ff18fa 0x2ade380862f05ea 0x9bc1458a351431 0x33ee1d0887c99f3) (w 0x10943028a0310f2 0x1e8c0c38a7f0862 0x33f6190856d026a 0xffc3de867910fe)) (q (w 0xbd417b8ab703de 0x1bac441887719f2 0x20d443d84bf0cc6 0x1884381851b111a) (w 0xe44380862f110e 0x10ec351888a8cf3 0x2212351cb75189e 0x14143854cff826e))) (q (q (w 0x180c2c986a310fa 0x5c42b787a314fe 0x42c443851b097e 0x89405382b28d47) (w 0x150c2a58c970242 0x7e4351887f168a 0x9bc17a82f703de 0x21cc52d89bf0ca6)) (q (w 0x1c04310862f0cf2 0x220c43b887b0e06 0x19e641a8391111a 0x2adc12b81850b1d) (w 0x150c2a58c970abe 0x220c43b8b030f7a 0x18ec38186630dd6 0xbdc0278c7d03fe)))))) (q (q (q (q (q (w 0x150e380862f05ea 0x21f4351c3a109fd 0x159c28289e510f2 0x5c42b7870b0f46) (w 0x3406085851b10e6 0x2adc12a83ff19f9 0x150c43f84cb1a02 0x7bc02781ff18fa)) (q (w 0x220c43b82f505ee 0x146c41a8391111a 0x18bc44386210e06 0x1e2a1c8c6790e02) (w 0x157c10445439412 0x19e608d85128413 0xfb2523ca470b6d 0x46c42843ed93d2))) (q (q (w 0x245a67ec2fd156f 0x8ca48bc38f070a 0x34060dc85cf03ce 0x1a02105c4bf0415) (w 0x1af4456441f883e 0x341613d8a189a07 0x2862683c5eb0691 0x2f1a684c70b0cba)) (q (w 0x1eac1cc84e104f6 0xb24438888d055e 0x3cc05f82b5057a 0x19ac3f0873101da) (w 0xbfc38c80350482 0x220c43b812b0602 0x53c2c484b310d6 0x148c43e8181106a)))) (q (q (q (w 0x214429684150ede 0x22041e4887502f6 0x60c40a840d10f2 0x2f1e28d83ff0b1a) (w 0x3cc16184651119 0x21bc38c865f016a 0x8f411f82410112 0x2024398871d0cd6)) (q (w 0x21e45e386f7101a 0x1054206887d0ede 0x20d440a85230a5a 0x5ec0c0818310a2) (w 0x16242c684b3029e 0x220c43b83ff0792 0x146c440887510d6 0x1dbc01b80f28113))) (q (q (w 0x90418e8719056a 0xd44d34465846e 0x11940458037134f 0x4ac096830105fe) (w 0x20d440a852f0a5a 0x5ec0c0818310a2 0x220443a886b029e 0x3cc0ec8088978f)) (q (w 0x1bc439587310116 0x4b409581290de6 0xd4291887d0aba 0x7660ec866a8113) (w 0x19ac2ee88af1109 0x1c9c045840d10f2 0x1f840ec80f30e5a 0x1bcc44480350112))))) (q (q (q (q (w 0x1574096812b0252 0x32fa01ac52310fa 0x1f7c33640898302 0x105401b808b0e52) (w 0x20d401a87190ede 0x4b418082ff0112 0x21ac29781290a5a 0x12cc444888110ea)) (q (w 0x1c241fb40358de6 0x1b9c446408987ea 0x1a0a045c4b30972 0x12c03341298ca2) (w 0xe2404a809102ee 0x79c6254095867e 0xb54156412d84b2 0x194432d85f883b3))) (q (q (w 0xfde123823087eb 0x20ea393ca771185 0x17f2394c8ef097e 0x12fc423472d871a) (w 0x12ec4ab4a778972 0x210a53bca77109a 0xc8a421c9310996 0x10da685c24d05a2)) (q (w 0x162421bc3410686 0x24f23f1c9a30fc6 0x2442421ca771086 0xe1c1a449a39456) (w 0x1f3c2838535094e 0x29523e7c55d0b12 0x19743854a2b8cba 0x372686c88514ab)))) (q (q (q (w 0xe1c5ee4d0f8382 0x16943524d11894e 0x3456123831c9a27 0x94c40a8417173d) (w 0x28d418e8889046e 0x345e32c870a973f 0x2054428841715b1 0x2b660a7817d02ea)) (q (w 0x3466130825b1895 0x346e17282df1895 0x111460487430d21 0x79c0f082329a3b) (w 0xcfc1e089849a3f 0x34861868886930b 0x327c00780130f59 0x348e17282df12ba))) (q (q (w 0x210a5b1c35316c5 0xb8a692c4b30dce 0x349e2d585a50372 0xbdc17c81f915e5) (w 0xc941a681089a53 0xb9c18f41098b4e 0x20540b9887e864b 0x1764473415d82ba)) (q (w 0x1d2c214826682e7 0x34ae292881a8853 0x12f2333c4d50ccd 0xccc36544bd8666) (w 0x8619880208d97 0x312224cc4990c59 0x1340c7462d815e 0x1e562d68794831f))))))) (q (q (q (q (q (q (w 0x28c24bdc56312f5 0x159c5784a318cb2 0x30ee0ae8c3a95e3 0x2f9a279c17d09e5) (w 0x5d41924be7865e 0x83e2b3820e864b 0x2462547c567151d 0x4c3fa49198ace)) (q (w 0x31262b28bb68feb 0x29f23eec65d0fb9 0x196c5fe4a7d8352 0x2a1e06c8a8697fb) (w 0xc9a3d8c5ab0f61 0x159c1ac43278ace 0x326e3848c9a86b3 0x2702628c1a718a1))) (q (q (w 0x27cc5ac49c18016 0x2e8e44f8ba296b3 0x1c6a0f8c18b03e1 0x29b466b471b834e) (w 0x322e0d08c8a99af 0x42262bc65918ad 0x16a414f410986a6 0x10e3658042853f)) (q (w 0x2c02047c657011d 0x157433245a98aca 0x2c062708c148ccb 0x382554c4571551) (w 0xef206fc0df000e 0x38630b861900a6 0x1fd25a1c5651685 0x136c19347f5835a)))) (q (q (q (w 0x305632f8c9a864f 0x322a63bc27f18ed 0x19543ce4c8b8c9a 0x10e00580428f3b) (w 0x2e42047c565011d 0x15745804b9183f6 0x2aa62b18aa89603 0x236a64dc2110c8d)) (q (w 0x197432f88e714ea 0x634022875494eb 0x13ec04e80c5050a 0x3024348868b09fa) (w 0x299a062c595088a 0x7e43fa8cc7036e 0x26fc50c82f918fe 0x1c443928076850b))) (q (q (w 0x30403d8491003a 0x235c41d81870976 0x21c44fc856b112a 0xa4c18e4077942e) (w 0x20fc0f982250982 0x2a1418e41b98372 0x14428483c08983 0x22742ef869c89f7)) (q (w 0x1c9612b8c968e23 0x22c23aac44509b1 0x22f2458c25304aa 0x194440c88c30816) (w 0x277c2b74a678ca6 0x34b6165831c992f 0x34be497840b1061 0xb8a698cd2d05c5))))) (q (q (q (q (w 0x32a699c2d10596 0x194c3854d358732 0x3862d780e09a6f 0x2b945324d39868a) (w 0x29a411881a90422 0x34ee32982330386 0x19ca224c4490e19 0x19f269ec2d10596)) (q (w 0x12ba69fc5ad0b5e 0x34ec699436f86de 0x70c0da8a649a77 0x15fc3854d418ca6) (w 0x35165048ae89a87 0x70c66b4d478f4a 0x352e05786a49a93 0x26e62e789b90bf9))) (q (q (w 0x12426a6c65d0465 0x1bee1a985d90df6 0x20526a7c40916c5 0x1024206887f0306) (w 0x25a42ec89789aa3 0x35562b084dc9aa7 0x6c26abc56709b9 0x1d842f241b18e92)) (q (w 0x1d262f386e28bcb 0x12323b0c51f13cd 0x2bcc156448d888a 0x35662ec888c93cf) (w 0x356e385857b0e05 0x192a6aec5850e05 0x25da325c619100a 0x2eba402c9670bb2)))) (q (q (q (w 0x31145d7c00f0026 0x357e123824d035a 0x311400780130ed5 0xb2c3b5c24d048e) (w 0x1e826b0c95b1206 0x258c004800f0026 0x91c16582d51ac7 0x31cc2ea4d6583c6)) (q (w 0x359e3118c2298e7 0x24fa6b4c3a10a01 0x181a49dc93b0d52 0x35b653f8d6b8742) (w 0x194c12a8d3f1a75 0x194c3244d3b946a 0x35be2658c6e8c93 0x27426b8ca9d1a35))) (q (q (w 0x46c43e4d7383e6 0x15bc295851d10a2 0x1b5c54c87f913be 0x175c0f584cb09c6) (w 0x35cc68d8c67111a 0x20d415a814f111e 0x9543298ac50202 0x265c36b4d7594f2)) (q (w 0x1c0c2eb851b132f 0x132c15a82930722 0x9d26bbc101106a 0x35e608086531532) (w 0x35da6bdc6531901 0x22346bd84e319f2 0x53c32982551a36 0x107a6bbcd7514f2)))))) (q (q (q (q (q (w 0x35d46bb841f8c7a 0x12aa6bac65304aa 0x194c6664d7788ee 0x9546a18680999b) (w 0x4f443e4d438ca6 0x1fbc53f86050742 0x22344458aa50da6 0x157452a4d7d8c42)) (q (w 0x306443c4d7f99e6 0xcfc2fd8d7f1afa 0x320c0f78d43152e 0x175c0f582e30526) (w 0x221c15a8d3f18ce 0x346c0bd8653158a 0x95469d8d75199a 0xa4c6ad4c19946a))) (q (q (w 0x95469f81eb05c6 0xa4c13a4d438ca6 0x350c34187bd0e06 0x333468d86530cc6) (w 0x95469d81011aea 0x9d660c86eb146a 0x19419184511a65 0x1ef632982551a7e)) (q (w 0x1ef260cc0a70241 0x29c17b427584ea 0xaea6adc0a9199b 0x40451a42bb821a) (w 0xf61c9803c9aeb 0x32f26bec55d0a29 0x266265ec65304aa 0x350c54b49998816)))) (q (q (q (w 0x34fc53285fb067e 0x319a54bc65304aa 0x95454b86831aba 0x237a54bca350ca6) (w 0x10c438182bb1406 0x34fc3418c6707fe 0x2cba6a1c30d11d2 0x350c2fd8675067e)) (q (w 0x29940a78857030e 0x2cbe18688e11a7e 0x2a5c597817708e1 0x714013823103f6) (w 0x2c00287bd0c92 0x35cc64f82ed0526 0x35d432982551a7e 0x9d41868cbd146a))) (q (q (w 0x319c2a6841a8c93 0xf0220dcd3f0d06 0xcfc56e80890aca 0xf0600285fb0cea) (w 0xf04341841b1621 0xbc0fd8a65152e 0x236c1198231038a 0x327c17682930c92)) (q (w 0x2c65e8a351ae6 0xc3432982551a7e 0xf066ba82750f7a 0x106e2128421030d) (w 0xfea033c3df00cd 0x61c2b082330b3e 0x1a0401e80670122 0x35d43de841b0d06))))) (q (q (q (q (w 0x95469f801305be 0xf040fc8cc70ca6 0xbda01eca3503e6 0x33e401e83df822e) (w 0x194c12a8d3f0026 0xf040fc8cc703e6 0x28d41728d78807b 0x7e46638255022e)) (q (w 0x7ac51a44218782 0xf4210841b0d06 0x35d43de865304aa 0x23743a689fc807b) (w 0x42c08e855f11be 0x31dc4768a990e16 0x179c51a829311de 0x8cc68f81cd0026))) (q (q (w 0x20ec32982551a7e 0xc341e08cc71aea 0x1d34585442584ea 0x1fbc08e89e511be) (w 0x23bc26586d71532 0x7ac009829305be 0x28d42eb830d056a 0x95469f842511c2)) (q (w 0x331c6ba883b0ca6 0xc3442b88db0782 0x114c28b442584ea 0x237c37e8349023a) (w 0x61c15d8d430862 0x23a40a78d3f11c2 0xffc1868857002a 0x319c33e868307b2)))) (q (q (q (w 0x7740dc81cc8577 0xaec2c287030466 0x319c1ec831d077e 0x954212867d0d06) (w 0x23a46ba87bd0ca6 0xf040fc8cc703e6 0x9d4186803d11b6 0x4c16f8d78807b)) (q (w 0xf408b8421146a 0x34fc0fc81f3198e 0x8c41e0865304aa 0x954562865304aa) (w 0x6e669d803d8ca6 0x2b9213ac57f121d 0x98457242bb84b6 0xb545368cf90fea))) (q (q (w 0xf060dc8a190576 0x108668c830f0ce5 0x109606e849b0e15 0x193c18f80fd199a) (w 0x51c572826114c6 0xabc156802b0ee6 0x6e450c82d50782 0x10c618787628783)) (q (w 0xb2c53581fd1722 0x205c17b44539432 0x167e0d38a6b0a9b 0x17ee66f830f1005) (w 0x167a218c43114c1 0x68c53180dd08a6 0xabc66682ad0056 0x6e467c8a190596))))))))) (q (q (q (q (q (q (q (q (w 0x3d4672829688a7 0x3334015843108a6 0xc7c67c82af055a 0x3d60dc8a190596) (w 0xc72229c5370e09 0x1aa463782b51576 0x230c4698ba70996 0x233c41c88d11182)) (q (w 0xad463745a18b42 0xc7455284cb0a3a 0x20d4446887d10fe 0xc3c68c888b111e) (w 0x3d41e081b90b42 0x16843178c548b43 0x1c12324c0f50782 0x98456d46758c5e))) (q (q (w 0x1c442d580090e9b 0x4d408b84310cea 0x9ec17a82f703ee 0x28640ba89f70c92) (w 0x53c0dc80f50782 0x29c1d180129007 0xbd40fb81fd0242 0x286413d87110b56)) (q (w 0x200c0dc80f50782 0x205e06a82ae8747 0x6e412d82610841 0x4c218442181ea) (w 0xac251ac009001e 0x108418e4a97938a 0x28d41d18a829577 0x2aec08082d10b42)))) (q (q (q (w 0x34fc0dc80f51432 0xe8e0a7864d0842 0x192434086bb19e1 0x18bc38086750202) (w 0x108440183a3063a 0x4821d1c14f0c9a 0x20fc51d862f8f62 0x322c3198a831882)) (q (w 0x28641688a3503ee 0x34fc0dc80f50782 0xe8c0bd864d0842 0x28d21d1c421063a) (w 0xe8c191845105a2 0x6e450c864d1a7e 0x312a1d1c42101ea 0x192669e8633861e))) (q (q (w 0x2864191845105a2 0x19d621080f50372 0x3d40dc86491431 0x22fc4fe877e8c93) (w 0x29cc2c4855f05ea 0x234c2ac808d0a46 0x1a04108863d0c7e 0x2dfc42a874b021a)) (q (w 0x230445d81a902f6 0x147464b46bb861e 0x18f436b88d30ff2 0x1a0e34186810bae) (w 0x200e354877f05e9 0x19f4108863d11a6 0x1e9c3b286d70bae 0x1a0c1ff85731336))))) (q (q (q (q (w 0x53c35d88c30996 0x20e446088d1056a 0x168233ec101061e 0x1a9c4f287010e9e) (w 0x19c42b9899b0f46 0x53c0dc8a1907fe 0x32b433a8101056a 0x154c38285a08ce3)) (q (w 0x20644f281770e9e 0xd0436b89990fde 0x1a1445b85d7067e 0x32b415a814f1432) (w 0x40441c84cb0ce2 0x194445e83a11186 0x192433e83a31196 0x234446084210cea))) (q (q (w 0x19c61e081b9061e 0x18f417a827b0b41 0x53c50c86710422 0x6e433a86490202) (w 0x2c0c4fe88be8ce3 0x234c621877f0a46 0x18f431f82f905ea 0x2dfc3a587090422)) (q (w 0x230408681a91176 0x1a9c5c54683861e 0x156458587010f32 0xcfc1c785890a36) (w 0x1a0c34288b70bae 0x5ec5bf88550e96 0x1c2432888bd0ce2 0x232c46088390cfa)))) (q (q (q (w 0x6e418788bb11a2 0xad41d184210782 0x19240d486750202 0x29640fa81208ce3) (w 0x2d3c33ec2f705ea 0x107c56f8cad04f6 0x9ec589441f8e02 0x42c0f7875c8d07)) (q (w 0x1a1235dc2f705ea 0xa9464a84ab0b0e 0x10ec222887b0d76 0x4dc4458aa5085a) (w 0x21e444283a10d06 0x1c2465686510c9e 0x9d4532442d910e 0x223c291842d0d02))) (q (q (w 0x21f40d48a19083e 0x106c094427590a2 0x1b4c1d085d710f2 0x201c4f2876509fe) (w 0x222c55286f51002 0xbe417a810b04f6 0x84431e888f0a46 0x5ec42882750c42)) (q (w 0xad421080f51432 0x6e432486750202 0xf0444683a3110e 0x1a7a094c67110fa) (w 0x2dd213ac27b0cfa 0x1a7c17b843b0216 0x1a9c5d985a104f6 0x53c0dc8a1918de)))))) (q (q (q (q (q (w 0x18f438243a38cea 0xe8c28d851d111e 0x223443f84cb10fa 0x19c409488350782) (w 0x4a615a81010c92 0xc721d1c6330ce5 0x1692094c4210252 0x2b1c20fc711037a)) (q (w 0x2b6c094442d84f6 0x4a621081b91432 0x16862ae8b071591 0x18ce442830f1191) (w 0x1946447830f11a5 0x12e441a877b10fd 0x2fbc66e4671897e 0x1a042b1850b07fe))) (q (q (w 0x1c12339c27b0e16 0x32b43418b4f0a0e 0xbdc17a82110ce6 0x19ce44682b504f6) (w 0x14ac40a817710a1 0x2a944cd8c6f0816 0x223426582b50ca2 0x19cc4458101106a)) (q (w 0x4a455d82d10c92 0xf042108675029e 0x2eca33ec1b91432 0x21e235dc63d15be) (w 0x19cc35d867d17ee 0x4a40a7842101ea 0x286416886490cea 0x3d655d83c10372)))) (q (q (q (w 0x4a2339c21105e9 0x3d443f81830b42 0x22fa07ac675061e 0x1a2c1a9843b1a22) (w 0x1fbc4c38a8d0b6e 0x233c2ca86a90da6 0x162429b86510d06 0x22dc46585d7071e)) (q (w 0x169431988bd0d0a 0x243c583874b1916 0x4a4210855d16fe 0xb4432481a9056a) (w 0x234445d8a191576 0x16861e081b901ea 0x142c33ecbef18dd 0x169442a890f0a56))) (q (q (w 0xbd4589811b03ee 0x132c15a827b05ee 0x1a16080883911a2 0x1a0442a817714cd) (w 0x266c63783ff0a56 0x194434288cf0d52 0xad4094814f0842 0x286416886490cea)) (q (w 0x23442d088c30996 0x6e407a88390782 0x31ba210cabb0202 0x2ecc342c51b0d4e) (w 0x230c26584210e0a 0x19d415a814f0b42 0x234450c82d10c92 0x6e407a88390782))))) (q (q (q (q (w 0x31ba210cabb0202 0x1ffa2d0c4cb0a56 0x60c2ae8819160e 0x215435485a11186) (w 0xbd4328811b0efe 0x1084108863d05f2 0x3d443788d11072 0xad408082d10c92)) (q (w 0x19d40a781291576 0x3d60dc8a190782 0x157425a88691755 0x10345e486d28373) (w 0x195c31988bd0bb2 0x1c2c0dc86430caa 0x6e631088cd0aba 0x12ac3b284b30da9))) (q (q (w 0x1bd445f88070abe 0x2304231852313fa 0x42c13582a50372 0x3d417c82f5107e) (w 0x21545bf886f0ca2 0x1a1c0c1881902f6 0x286469e82110c42 0xf0632d87fe8373)) (q (w 0x1f4c1cb8c3d1195 0x1fc44f28a0909fe 0x18cc2ec86d30fde 0x157c38583c10292) (w 0x148c08689fd117e 0x1872210c86f0d0e 0x195403181490766 0x2a0c3858219023e)))) (q (q (q (w 0xf04464464983ee 0x1d9436985d90e16 0x13344d84675900e 0x269a3a7c6d50da6) (w 0x1194079866b0702 0x22f420e85890966 0x1fdc398871d00de 0xbfc095874f0ff6)) (q (w 0x1bdc28d852d0a5e 0x232c31186750dea 0x1084460855d0c92 0x3d446686870372) (w 0x2244463886f0ca2 0x2dfc45d88b9118a 0xc6450c8d3d0402 0x60c40c817b10aa))) (q (q (w 0x12fc20387c881e7 0x188c05f88bf0c06 0x232c5308cab08ae 0x7d42c98cb904ea) (w 0x10ec05781ef03ee 0x1a7c17b82f51626 0x3cc0dcc8cf0efe 0x194407a88cd02f6)) (q (w 0x1b345bf85a310de 0x2bba079ca191a7a 0x1f6a13ac29107fe 0x9d4465861d0a12) (w 0x2dfc463855d0e16 0x101e2a48b028703 0x22fc0a2855f0956 0x2304210844510aa))))))) (q (q (q (q (q (q (w 0x1a3421d85930702 0xa943bf80bb0d1e 0xbe417a883f04d6 0x231c43780f5119a) (w 0xb2c0728b7f1176 0x854109820d046e 0x34f419082591032 0x1c743f78a8d1432)) (q (w 0xa9417a41458fee 0x163c596808d1392 0x12cc25f88bf0abe 0xc8410681450daa) (w 0x28643288d3d01e6 0x1bd409586f681e7 0x10fc1bc80b5053e 0x124424780f101de))) (q (q (w 0x189c33641458182 0xfc05f81630822 0x51445f8a970562 0x73c0ed8ac7119e) (w 0x233418e823704ce 0x206445c88c51122 0x1fbc4fc87fb0e62 0x1fdc38e87f11412)) (q (w 0xbfc4d041638daa 0x1bdc335852d0a5e 0x176461c42138dea 0x1e2432a88bd0c66) (w 0x2d4c0a243799446 0x1dfc1bc88bf0182 0x84c31188cb144a 0x58c100831d046e)))) (q (q (q (w 0x1cc44fc8a090e3a 0x1fec3f787f10fee 0x3d44668a190daa 0x22e4462889110de) (w 0x292c46441459032 0xffc20685d9117a 0x232c3118aef0cd6 0x1074525416386f2)) (q (w 0x23243ff88bb118e 0x1f643b286d30bb2 0x22fc5bf886f02c6 0x20640a284bf1842) (w 0xc7c0bd818310aa 0x3cc32880f5119a 0x5163bd831e81e7 0x96469e41638202))) (q (q (w 0x20641bcc31f0642 0x20e4079814f02ae 0x3ce4378a1902c6 0xcfc2be81790bf1) (w 0x12143718d350196 0x22ec4638a2504f6 0xc7c0d081a716fe 0x96440c816385aa)) (q (w 0x79c56386de82f3 0xc7a1c0c1a303b6 0xe0413384218306 0x2b9416a8b7f02f2) (w 0x23443be80f282f3 0x3d450c886f02f2 0x157c01680dc887f 0x9e41e0870b0ba6))))) (q (q (q (q (w 0x76c0f382ad0562 0x18ba324ca1910de 0xf0438589b90aba 0x288c45f462f90de) (w 0x230429189fd0782 0x18bc0e38431023e 0x20fc13d877f0216 0x21bc07a8a2505f2)) (q (w 0x5ec42a8a1911a2 0x85418f81831032 0x20643248267041a 0x3d4072831f0306) (w 0xf040a288388783 0x19bc20a829e8783 0x1f0c37b429f8cd6 0x1d944ce837b099a))) (q (q (w 0xa7c3eb87d91412 0xb0c2ec852d0a5e 0x2674262837a853f 0x1f6450487650dea) (w 0x1e2446542c38fae 0x19ac61c8623117a 0x5ec42a829f0586 0x73c0a28839063e)) (q (w 0x8dc45c88c51122 0xf0446686330bb2 0x234407982b5087e 0x3d450c886f02f2) (w 0x195c30c41458ca2 0x30e431188bd1196 0xb2414f82c30cd6 0x5ec0c088551072)))) (q (q (q (w 0x99c18f820d042a 0x23144488149028a 0x18cc2ec82371172 0x3cc15a843f0782) (w 0x1944437817911a2 0x1ec07a88cd1432 0x2f040ed8ac6828b 0x1a2c27c87d2839f)) (q (w 0x5142108818853f 0xad421f83c1039e 0x28640bc88d101e6 0x3ce437865101ea) (w 0xde20a2cd3d063d 0x83440141798306 0xc7c16a8d3d11a2 0x58c13342c38642))) (q (q (w 0x206435488d10702 0x2dfc0bc82c30632 0xbdc027802082c7 0x2b1c34f82af05ea) (w 0xc640b188cf0efe 0x3cc18e82c30d4e 0x3d450c865110de 0x234435481b882c7)) (q (w 0x20e40b182d51a7a 0x1a9c161817b0302 0x19444378b7f01e6 0x3ce07a8a19119a) (w 0x58e18c8a9d1a65 0x1b2c0b18d5f0641 0xb5416586830b56 0x2584354896482c7)))))) (q (q (q (q (q (w 0x1aa438a417992c6 0x3c00987a11246 0x8620dcc1790012 0xbd2031c64300c6) (w 0xb2611682c38546 0xdee123837983e6 0xb4416a82cb0372 0x3ca1c0c0f302c6)) (q (w 0x3594699437b86f6 0x34ca1e0c2d512c6 0xa7c5af44219abe 0x1fc453f8a8d1412) (w 0x17642ca86d30fde 0x25944a1895b12ba 0x186214fc95f12c2 0x5242d7829f03f6))) (q (q (w 0xad407a83c10842 0x64c17a43c18596 0x1fd400780130843 0x258a21fc1ad0012) (w 0xf0432c843f053e 0xb5416582b501ea 0xe04079816305a2 0x4c0cb429f86f6)) (q (w 0xf062d58009001e 0x26e209ec13d053d 0x3cc07a813d0386 0xb441bd83c105aa) (w 0xf94334413d8596 0x29fc38e85b716be 0x1b4c3f787f7130e 0x256c31185950bb2)))) (q (q (q (w 0x257c4b1896112ca 0x197c21f895d1252 0xdec09e865d0cb2 0xb5416881630702) (w 0x3cc07a82b50596 0x4f613787f481e7 0x3c0b1c0130321 0x1aa44b8429f835a)) (q (w 0x89418e437b92ea 0x23a2262ca6b0703 0x2a4c33544f99a42 0x18be2ca85d90d1a) (w 0xc0a102c2051695 0x84c319c73d0eb6 0x178c54688010dee 0x19263f4871d0cd6))) (q (q (w 0x19d6428830d10ad 0x147414789db10f9 0x9342b886e5189a 0x346c3ef831d13be) (w 0x308c446866d0966 0x20d440a87cd082e 0x3d461f814f1432 0x5ec53c817502ee)) (q (w 0x236a36fc065137e 0x12ec46e806f1aae 0xc3440d883b1846 0x5d40bd8a790dbe) (w 0x18a4180867502ee 0x53c50c8201040e 0x26fc07a8c3f00ca 0xc0c1418280840f))))) (q (q (q (q (w 0x1d7c17b80b108ae 0x1d9c2b1811b0cf2 0x147429488dd11be 0x12ec26484c30a36) (w 0x1940a789bd0ae2 0xc0e20b88e311ae 0x1f4c1ba86af0bc9 0x146c29d87e70d1e)) (q (w 0x146428a88ed0876 0x19a41cb82410d7e 0x23a4311860515de 0x2b840f781fb04d6) (w 0x158c08d82f905ee 0x238c44a8065029e 0x18ca1bac41711ca 0x2bbc37a82410512))) (q (q (w 0x292451842898c46 0x20e17c84d10106 0xa2447481fb0cb2 0x28641ba88df0a3a) (w 0x105c4718895029e 0x1c743d18a8d14fe 0xc0c3d28a090f52 0x5dc40d81751076)) (q (w 0x19d4032817b14f2 0xc4c07a8c3f040e 0x181447444d1937e 0x145c0f781fb072e) (w 0x1bcc46f811b05f2 0x20a294c51b0a3a 0x14a414488e903f6 0x30453a848f0876)))) (q (q (q (w 0x282426888dd0976 0x1e944fc8a7f0e3a 0x105c18187a30f52 0x2254471881b1076) (w 0x53c1898a1910e2 0x5dc10380f5187e 0x19d40bd8a7902ea 0x13fa041c065137e)) (q (w 0x46c618887d072e 0x2b1417c82370216 0xa2444381fb0cb2 0x1e944f2871d1412) (w 0x28642b887a30f52 0x21ac103814f0626 0xc3440a84171102 0x5ec53c81770106))) (q (q (w 0x3d461f80650cea 0x315c1194289937e 0x64c1a18479036e 0xa3405180bb1896) (w 0x28e197818f0286 0x21ec1058d1b1119 0x145c2b1843b063a 0x1b7c11b80a30a2a)) (q (w 0xbe417b81f903e6 0x1bc4379887d0236 0x20d4144851b0a3a 0x5ec53c8083061a) (w 0x26fc33a817702ea 0x237a041c0651432 0x32120c7c87d061a 0xa26186881b00de)))))))) (q (q (q (q (q (q (w 0xc74172820b1119 0x115c6238c4d10f6 0x20d4438888b04ee 0x2a2434782891106) (w 0x10ec05886050f92 0x7bc0f9826b072e 0xbe417b8d7d0a26 0x26fc0c081831432)) (q (w 0xa262ae89f300ca 0x1cc458d84b3178d 0x18c3c9833f0e56 0x10341a98d1b0926) (w 0x31c1058879111a 0x21ec442831d0cbe 0x1a5c52a8c470e16 0x2864375827708ae))) (q (q (w 0x27cc09180f5187e 0x220c08e811f0aba 0x60c40a8181106a 0xbc421d8871137e) (w 0x63c03284f90512 0x1bcc2958a790a46 0x82e041851b0de2 0x2234181c5d70dd1)) (q (w 0x8dc324866b006a 0xa3c3f4831d0e3a 0x222c140868f1906 0xc4c13582f10416) (w 0xa2408e80f5187e 0x146c37886f309f2 0x148c0c7820705fe 0x2054440886b10ea)))) (q (q (q (w 0x20c2958a790306 0x82e21d89bf00ca 0x11940cc84cd0ecd 0x282438e82130482) (w 0x1fec3f887f70e62 0xad464f888d0e9e 0x81c07a8c3f029e 0x4ac296852f05fe)) (q (w 0x21d444186f30de2 0x60441a888110d6 0x14ac53c8183102a 0x11964df80650106) (w 0x7cc2328ca30639 0x26fc50c820b05ea 0x47c08e8cc70aba 0x14ac53c84f90512))) (q (q (w 0x63c28d86f10de6 0x2ee2105c0830a46 0x1f5411b866d006a 0x18142328a7f063a) (w 0x30fc50c81ef03e6 0x1574379851b01ea 0x60c40a8523031e 0x194041852b14f2)) (q (w 0x10741df4479937e 0xa342c48487079e 0x8dc6238035051e 0x862243c8830a36) (w 0x315c23283d307aa 0xbd42438231063a 0x82c288839708f2 0x60c07a8a19102a))))) (q (q (q (q (w 0x331c2ae89f3137e 0x13e4144811f023a 0x1bcc2958a7900ca 0x148c0c7851b0de2) (w 0x86464f420b8106 0xd0c1e983d50b46 0x119628783bf0d36 0xc0a23cc30d18b1)) (q (w 0x1c74477866b1602 0x10ec34787e90c92 0x235c2ae89f30a22 0x23b447288e3112a) (w 0x16545ea88e68607 0x19b45af88db07fe 0x1fa438e8ad100de 0x19746614487861a))) (q (q (w 0x1a342ca88e709a3 0x23b41818397090e 0xc646238277051e 0xbd41358479046e) (w 0x15744f984f90626 0x1940c1881b023a 0x328a181c30d11ca 0x2b041fe44798aba)) (q (w 0x181446d83970cbe 0x1d3c3f78a7f00de 0xc7415a8c9f11de 0xc0c0f781f308f2) (w 0x238c40d883b11ca 0x82c18688d7112a 0xa2408f811d198e 0x81c07a8c3f1432)))) (q (q (q (w 0x14b4297851b05fe 0x6040c186f30de2 0x148c0c7855d137e 0x14ac53c806509f2) (w 0x63c2ae8d170106 0x2864295852314f2 0x1aa4477420b8106 0x2a94445428991da)) (q (w 0x2862144c289061a 0x11e62ae83039a2e 0x29fc247868916bd 0x12cc06387d513f2) (w 0x10342c4887b0cda 0xefc43c83cf170e 0x1bac5528623072e 0x2054438888b09ba))) (q (q (w 0x3d461f8a19106a 0x15744df81810306 0x1372243c06509f2 0xc3440d85250aba) (w 0x1940c18a19090e 0x22c446d4487937e 0xc346a888788a4b 0x30fc0328a190a4a)) (q (w 0x1374292c9bf01ea 0x1bd4404871d0cda 0x320c18e8237090e 0x15741058a1904ee) (w 0x13e4311811f0a12 0x30fc17a82f908f2 0x2862294c9bf01ea 0x119418e453b89ba)))))) (q (q (q (w 0x14ec1df8345188e 0x14a41408a550b4a 0xbe408f8cc708f2 0x286437582f5107e) (w 0x11962ae832f137e 0x11e61788aa90501 0x1a7c144c6eb0511 0x11e417b850f0a53)) (q (w 0x311418e8c9f09e2 0x1a9c0f980650302 0x16241a18345067e 0x14d44df855d079e) (w 0x7e40c981fb077e 0x14a223cc32f1432 0xbdc14b850f193e 0x1182278c6a7137e))) (q (q (w 0x9dc28982890f56 0x2e423c84f105e2 0x60404181230326 0x200437a81f3065e) (w 0x7bc1cb860514fe 0x30fc03284f90c46 0xd0c1a2820b01ea 0x14d44df855d079e)) (w 0x11940fc81fb077e 0x4799432 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,4605259070036403376382635194481843891018940450),(15,9298240000218438680622),(16,116009685147786),(26,326708461183243142313704913591571707043857),(30,132504104648879),(32,16617053857906804222867419894030376966),(33,1022413884181799047),(49,41875550224947326493763114630095437962),(50,1491104),(51,1067447680156934282),(57,1094498417932353582),(59,562176713356148677900539595551438897561610),(65,100063947235356),(68,114363102478534),(69,8560117965864955469854),(70,1013422079767593006),(71,623994928667413969166757707983),(73,896317493198766215),(74,515043812207827262307116081297),(75,9187573055923462799573),(79,106114684526737),(80,121508115734677),(81,164643550996383180512295368150874236489168738736750622),(82,13208337187768711700559),(94,927821796849270862),(98,276898478962457506218146157910980581873304172648218649),(100,623997044324487282064988283088),(101,1121530462130938039),(111,117659959230615),(112,71939757268233653497479372),(116,11745312907),(121,9298172429181061095470),(122,1974465),(128,1515673),(129,100949254004974105169363023),(132,297137346941367964621597106216),(146,16175161566),(148,16175022273),(150,8597052032044659515422),(155,1089999759597133854),(158,1026921332368310440),(159,8670987648019868278922),(162,7121267466852751376430),(163,1121523865061171383),(164,16242229475),(174,123154966519841),(177,564559297457987292910505246854),(180,702614870398582801),(185,8486321995566612815926),(188,1135043461781430389),(191,15772475614),(196,10847144907794660253702),(198,1378131176279400466),(199,14631223386),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(214,107214464712872),(216,14462490573459618586630),(217,480499473734255572127530993747382554083357),(220,76171477310752275358351477),(223,139104933011692),(228,4706091024657837519533771406647470),(229,73450545576336471551918258),(230,1035927981128999046),(231,8966153548904489427118),(234,34714767393885933500583382057903757640672481845282),(236,1121502422369714342),(239,37783212016548400826384464),(248,19948973322278186973741062),(255,1053937981860438154),(258,247606445894493750965576155146),(259,100063947235373),(260,616563661100750440629039333570),(261,100063947497533),(263,1040450275608510671),(265,34714767393886764328940357050597903606720961462301),(273,15237479035876024115247),(284,13577348635934796931113),(289,1035943925054292115),(310,2515266406971510306941989988876316),(314,500933033148093979583651490516476853944368),(320,1089971177462849682),(322,71939498802122147692232850),(324,1117025760709681269),(328,37389040591414187583987486596996620344),(335,8412526040113757872262),(348,1116976274834137143),(349,1121528811319910573),(353,101717107884199),(356,833266548190077098),(365,309521584107542001946609549368),(366,7121262966551994556588),(369,71939498793112749145948328),(372,13208413754460270772294),(373,7084382990303103352984),(385,15772401846),(392,1783460640435060766),(402,136902150955161),(403,9187568539678377894089),(404,8966117537150907105427),(405,1013428126947156118),(410,11252964273515818975266),(411,1612380482799722594),(423,9150404751430072582169),(427,13872496541112807530521),(428,8966104026902922125513),(437,1035945575865450695),(438,963883583378350214),(439,569519521424225365398324953222),(440,569519823360496332880223944838),(441,1035945575865442438),(442,2329670122604901422568293265757236790542546923397788827665),(444,833266548190077101),(445,9298249016208954138736),(448,869295894897713319),(456,5132053817309384619113814988881950),(460,9187505493132019597506),(463,129204563075226),(465,98967724851368),(468,12175256455500821782538),(469,7637740267719808303134),(470,76473450479736795956920521),(478,981897982156300426),(479,1053955576194228362),(480,124806650757288),(481,1053962173398212746),(486,873792346357121158),(494,15772016806),(495,11946664083),(500,981902380739747986),(501,3039579),(502,76473745596118426447315138),(503,7896026172012156600345),(504,136902151168160),(505,8781650092016033906769),(506,1076488417939357864),(507,1071962825931727018),(512,616559428347343398083389521968),(513,101167352135815),(514,1135041812513890484),(515,68917073748281861346967709),(519,927841582420713503),(521,819750794995089439),(524,37783212016548399215509552),(525,8892272009660383592600),(526,8412728724089973891266),(527,5111781311830583937523975525310631),(528,873796194043773062),(529,12618009843415447429145),(530,8781627543777904312454),(531,5030639290387257416679358402330774),(532,4624946526731039330177480918401192),(533,8412728729037172129949),(534,623996742166819328860989325481),(536,95667310641286),(537,1711498158918238300),(538,8265100726655300206736),(539,1080981022584717456),(542,3514715),(543,125356406571176),(544,76171514204269013099806900),(545,8855234388183685062800),(547,999919527894007947),(548,156546505898356639173873874174679359504390),(549,125903880405126),(550,106115154288793),(552,132504104575136),(553,139104060448987),(554,1094492919233298567),(559,1117027414004367540),(560,1089988771796639890),(561,1089990970819895442),(562,68010157941557967184699453),(568,819734302320672799),(572,557139213968017913809969586237),(578,1135041812513849524),(579,329432215662432062056919290785432249212976),(582,34759975017706604842237978),(587,75264598406563314047271062),(588,119861331779735),(602,1067476821644869837),(603,1860037229746470986),(606,16242262243),(608,9150454355355390812312),(610,7121271975400785174695),(611,14698234013),(616,127005338452103),(617,8412692696941886718105),(620,29319808829438021958082586),(622,14899863727),(623,133605831155925),(625,8781460923787441930270),(626,9187505488733100589209),(631,1117015867454570648),(633,106114214731921),(636,15704965226),(637,1053963822531436699),(641,1139547611231772898),(658,113261912924241),(664,15973703895),(665,1094503917571219669),(671,1080992019110232241),(673,3121495),(678,1053940181017919659),(682,1135030266232520860),(683,12987016787981636993041),(698,2454451367624149555046293497446417),(700,2170475350252355925755882562535503),(704,309521584070648513799190675530),(712,284758853980834210783664201807),(715,113811266068619),(716,968389382498336903),(717,100616656593031),(719,1053942930266800302),(720,309521584107469916310260129817),(722,15705358563),(724,71939498968770178855747738),(751,1135043461982617780),(762,29319845722928921511723030),(763,1117024664621465768),(764,1080992019110232232),(765,13825851536),(766,1117024664621220008),(789,1458219),(790,133055739748507),(791,2454458798891753094050231674617904),(792,34760011924706101771681818),(801,1135039063399416012),(802,1135039063399415980),(803,1080994218401956012),(805,76171182144862937689718954),(808,16912859260),(818,4908907692751776367114646720151746),(819,68917073748282960992985282),(824,6420192083717357494302),(825,15906259117),(826,12215091228),(830,4929145522305519294551222976446496),(831,1026940026280878283),(833,9298276039463032791223),(834,74054860457265503704383520),(849,12765628834750780792858),(861,9335169527061702672557),(863,1094495120404332698),(866,1040449725382910154),(867,1103514963975757970),(868,1117027414004408500),(869,16040878255),(879,55012471179560851756941342),(893,299615645461891783585207615510),(902,2028448957264014187361744988487686),(903,14499438098204019736582),(904,9298276039463032750258),(905,14315123789751604543522),(906,8929034874177625145458),(907,15089733908562725388294),(908,15089887040847405711394),(909,9335133471322622255264),(910,3481969),(911,3547457),(912,9335079443521531822237),(914,4888650044064862679554720643014801),(915,9150593984535890436142),(916,9150404799260976144438),(918,1117024664621293736),(919,3514649),(920,3547417),(923,3514653),(924,3547421),(925,14499591230488700059682),(926,14647165183078376472610),(927,70424393500982588605923350),(928,589330189051624733917589323914),(929,3039575),(930,130853629116555),(931,3186983),(932,1121530463808970936),(933,8892357587952331268290),(934,132504104657065),(935,34346637830270525305691522727291511717613986398233),(936,16308936874),(937,71939757254718455763255434),(938,284755528844466903997535723546),(939,11326751267404990971970),(940,3547447),(944,29319808829433623911571482),(945,80273610948638),(946,3449209),(947,14942313105852063088706),(948,123706736386193),(949,69521647212432485109850214),(950,136355885244595),(951,15052993570294320398402),(952,1089951383434608754),(953,9187564044322335940742),(954,8191327264457543041159),(956,1080944184179867760),(957,123706736386201),(959,98417968562207),(960,4665511348960878666577369881968834),(961,133605830877301),(962,8523395679932775022793),(963,702641815480746012),(964,15772426447),(966,16308715667),(968,37783211944479808718897181),(970,1080992019110232231),(971,3416411),(974,601710194387062244390360170690),(975,1715924790516842528),(981,1121520017039089872),(982,1053922586415644778),(984,8929296118144344219787),(985,133606434857133),(986,36573843430029008950460454),(987,1058466323519676623),(989,3449191),(990,132504104591520),(992,73450582456298422295117878),(994,1071983716719779975),(995,3416427),(997,136905506963637),(998,36574175493945280184918033),(999,4726366006318911342307970383364251),(1000,8633945522390900760714),(1001,114852565094406983399596124),(1006,1040428282691272873),(1009,343046002986612182106297226791240108458128),(1010,1616856045618741298),(1014,8301904123565697523758),(1017,68916963067816319242608790),(1018,1026919683100868776),(1022,8892402621749313249456),(1023,927837183837200401),(1026,9150675058121249792105),(1031,5132063720829920483788770644697288),(1035,968375087236792473),(1039,1040453571391389742),(1046,9298248963432396005392),(1051,684627416971264024),(1055,1392787),(1057,1117015867252736089),(1058,871585958027008460576632012879),(1065,9187550532427432255689),(1069,981878737481195666),(1071,1135030266030686301),(1078,119858714083474),(1097,133605831188693),(1099,819735405792378934),(1101,864771402066083904),(1102,133605831123122),(1103,16309330130),(1104,963869287847886934),(1105,981864992377716826),(1106,1008886590141939808),(1107,14161428627),(1108,5030634340744122614717987021234376),(1109,68009198580250194114625567),(1110,134156727894197),(1111,15503966415),(1113,1135006073687965820),(1159,16175128798),(1160,963850593868234838),(1161,3121499),(1162,8781708646507972477098),(1163,1094503917571219657),(1164,968388282987135111),(1165,1139544311555875029),(1167,309519165923766794971609792538),(1168,34156139369251542462447686),(1169,1134987379708313724),(1177,1666466560019677234),(1181,9298249001915302977622),(1213,1094495120471548102),(1214,1139544311555596466),(1215,123706736386205),(1216,1026942225639678146),(1217,911195808191593677669815648304),(1218,71939720343215909902033034),(1219,3383655),(1220,9150621011627119288416),(1221,5111783787408652626005323712725159),(1222,3088753),(1223,1697919188905623600),(1224,1058466873409683595),(1225,12886393006),(1226,284755528881373903497283764246),(1227,36573843403009611417452576),(1229,36574286124865180886564896),(1230,13872496542763753201752),(1231,1860035030454779926),(1233,67102135172563114608607318),(1234,36574286196931022469922886),(1236,3481959),(1237,1540347076943732758),(1238,614090803816416130059610947782),(1239,16979435613),(1241,1071985919098699951),(1242,828762948495417479),(1243,869295345343209638),(1244,74962256325246109491724454),(1245,8781460923787441750046),(1247,1573046),(1248,68916963040788673358667911),(1249,1094481374092542086),(1250,7932924206094562181166),(1251,828762948696940713),(1252,999917328803635350),(1253,279807093713012229090033926223),(1254,36574175493949131160223792),(1255,309521583996834513706558095408),(1256,132502896615594),(1257,139104596893867),(1258,623996742240588306150480822446),(1259,8781695141208057634991),(1260,5030592245946530158944270576828599),(1261,14698299549),(1262,8523395679932774801543),(1263,3514721),(1264,3481935),(1265,1085473625417785504),(1266,3383643),(1267,58639691477378641496719494),(1268,9335079445721964413122),(1269,11409793163),(1270,1139531664957218976),(1271,1076465869292830766),(1272,999912930287337647),(1273,122060556427459),(1274,16980418780),(1275,15771869323),(1276,3383639),(1277,27808651554922487624187926),(1279,36574286084332233813327894),(1280,106114617548960),(1281,9335079443522806939842),(1282,9150593984536427307062),(1283,2892119),(1284,3416445),(1285,6420115518126182506542),(1286,9298028306845622304814),(1287,869296444452053116),(1288,2072805),(1289,73148203431966121018425546),(1290,5111783787408652626005325860470993),(1291,1490991),(1292,1491118),(1293,1071958428422103210),(1294,1071958428422103213),(1295,8191327261708562120734),(1296,1139547611231617208),(1297,15973753047),(1298,106115221569709),(1299,1458315),(1300,8264911540831501680686),(1301,127005875364010),(1302,122060220686486),(1303,34156139369260888915304480),(1304,129758144315567),(1305,596756016009306079611418329248),(1306,1026919682765324456),(1307,1139547611231699122),(1308,136904768422005),(1310,15973753039),(1311,1071983717189550255),(1312,3383631),(1313,1589814654229102662),(1314,76171182144862937689981130),(1315,35063091988392191936053318),(1318,31435871735624143372337174),(1319,123708011634841),(1320,1035945575462789254),(1321,1044962120432017583),(1322,15503966383),(1323,103367400792108542938767439),(1324,1728659),(1325,1573038),(1326,13208413754460270542886),(1327,122607291908235),(1328,783706608773414958),(1329,1035923583082487942),(1332,1071962826468614313),(1333,12282405034),(1334,16711983288),(1335,101167351906451),(1336,101167351931027),(1337,1085498366644265136),(1338,846823226904325103273606823958),(1339,1117015863091470423),(1340,15033876576),(1341,1135039063399211180),(1342,9335169526511208620205),(1343,3383659),(1344,3088747),(1345,15772000410),(1346,1116994424628682904),(1347,968374537145409671),(1348,3449203),(1349,8265127721861362417808),(1350,3383667),(1351,1071974922774503559),(1352,34156139382775536759210026),(1353,3039601),(1354,299616552599090951114170499154),(1356,12416622746),(1357,37783396497499936803749944),(1358,130853696299181),(1359,16616688715103144019930474951534026758),(1360,13872496542212319518776),(1361,13872496542762679066649),(1362,1135043453391888414),(1363,3416435),(1365,36574286205938771480215602),(1366,1860050425496748082),(1367,1630414672786972770),(1368,71939572769261121202372742),(1369,73148535482366097423524041),(1370,579423041886100374585972310154),(1371,120406925361180),(1372,693273020434100506016427982865),(1374,14020088509751603503133),(1375,1058472920455176331),(1377,9039913523944877555868),(1378,130857655730351),(1379,133603012305062),(1380,13825605679),(1381,1008885487811026975),(1382,16980344949),(1383,999920078253867155),(1384,3481963),(1385,1071987015187538090),(1386,130853629149353),(1387,16980476021),(1388,871568124268244830591187165214),(1389,106115154444457),(1392,122060489121946),(1393,2028463814962558657141726528421898),(1394,136902151168176),(1395,71939646493174924548374592),(1396,14020088508102268911676),(1397,9150449786876590481433),(1398,1585386372356243488),(1399,13577366650333239574576),(1400,127008023109834),(1401,873796744135131270),(1402,136905573728345),(1403,999917328870465671),(1404,8412710712439907877058),(1405,9187505488733838868674),(1406,8191327264455261339783),(1407,614091106047893552814687387848),(1408,616567287988934789903635005634),(1409,8412728726839155589314),(1410,113811198918822),(1412,76171514204260216671240372),(1413,104576031414278396255133725),(1414,9150449853405299318936),(1415,1562812850090164274),(1417,9298276039463032791218),(1418,9002983991055238496320),(1419,8781650092566124912779),(1420,7708226848520150628444872972664912),(1421,75264635363109006095352008),(1422,1121515066820534441),(1423,69519986937908557633470598),(1424,8486326530506415587462),(1425,8855306449626147848336),(1426,139103993299117),(1427,139104932823221),(1428,32342381650910976496189482),(1429,133602945056918),(1432,133053122248874),(1433,1094503914349478027),(1434,20771641895409547508742027653908070434),(1435,133056947904739),(1436,3023201),(1437,16308953242),(1438,8966117539351138853014),(1439,125908511481958),(1440,8966135555399117086874),(1441,1058466322915647686),(1442,139104597319899),(1443,1121530462063894697),(1444,136905573990569),(1445,247603725590029681966163705866),(1446,999919527894032538),(1447,133605831098551),(1448,8302034753246612430993),(1449,693282995252667918627511648273),(1450,515043509127709528072547041414),(1451,1071983718934585510),(1452,70730351792736862400528588),(1453,100616455241875),(1454,118209782268051),(1455,13356005721448725102666),(1456,874060931337305936670510252112),(1457,255044967790932805512935505942),(1458,106115221397657),(1459,12282405018),(1460,32342381650910976496230442),(1461,16443154602),(1462,299615645461932312132019552281),(1463,71938761022394351640363025),(1464,12765709902292852490266),(1465,113811198918825),(1466,29319845736440270149648410),(1467,1121523315305275561),(1468,134156727894199),(1469,13577312604388663763017),(1470,13624492171),(1471,123709353738286),(1472,69521425950599287017750662),(1473,29319698112943136233275424),(1474,783705505301643295),(1476,8781695141208057634985),(1478,1094498968963571890),(1479,13577312604388730871887),(1481,134156727763127),(1482,12987052816778924392473),(1483,16308953258),(1484,133602944966795),(1485,1035925232752582790),(1486,1094498968963571893),(1487,477900472208687912545176256542),(1488,106115154313369),(1489,9298276039463033012434),(1490,36574286156395326617550880),(1492,1040432681274695830),(1493,1067475172176052429),(1494,2170460493158237499332609477705757),(1495,589328374629706489465985630342),(1496,136905506832565),(1498,71335294344912791315759259),(1499,15772401871),(1501,36574175471427834488602680),(1502,1062978718233084003),(1503,3514711),(1505,95667175940142),(1506,1044962122311327951),(1509,139104597401773),(1510,999917878962176135),(1511,12987016787981905403921),(1512,1589832798117167152),(1513,34156139337732942207516704),(1515,8265136760399987286172),(1516,37782916796574629366071325),(1517,132504104665257),(1518,569519521424225367597751271618),(1519,1121523865061089449),(1520,13577312604388260962352),(1521,616567892894588977933727752392),(1522,1612398074985767010),(1523,1026942225639629000),(1524,8486331036855090659496),(1525,8966117537701804040339),(1526,67103352950434545674936499),(1528,29319808793404826892607514),(1529,123151745409071),(1530,15973703887),(1532,1040450275608486035),(1533,614090803816416130059611087046),(1534,1040455773166624934),(1535,8744783628215627874498),(1536,15973671119),(1537,1080994218402029740),(1538,1589832797848731696),(1539,34155991763778151360233489),(1540,12618090910408166268950),(1541,12618090910408166268998),(1542,1094481372414820486),(1543,67103352950441142543122578),(1544,1071980420332642506),(1545,69823878766432928203858114),(1546,8818512056613516525702),(1547,1139547609419415733),(1548,981870491076845706),(1549,139104530170037),(1550,139104596926637),(1551,9335151502766045298844),(1552,12953518129),(1553,34156139337730741036646417),(1554,15369437304),(1555,128106058154153),(1556,139104060088499),(1557,132504104665261),(1558,1049460773398061206),(1559,32342566145363964701524006),(1561,703177750965524787600633831443),(1562,1139547611231699127),(1563,9335151511563212169394),(1564,13577312602188029493265),(1565,123158188392481),(1567,16107618416),(1569,5111724360241326109880550195560603),(1570,8412584591307564245127),(1571,564559297937638673671957897362),(1572,15772377295),(1573,98967590600734),(1574,100067639132328),(1575,299616249703458678613349761050),(1576,1139547061408850093),(1577,71938244396500786684706950),(1578,1139547061408858292),(1579,72241435275770306198257839),(1581,129204428857514),(1582,5111781309108619257439356522528798),(1583,5111781309108619216911907678519326),(1584,1085464278964977830),(1585,74051171081433012991623218),(1586,864790096045736000),(1588,7084360468456138932288),(1589,309519165923789312969746645018),(1590,287236849347498364010905354266),(1591,36574286124867380446691360),(1592,8191340768108123209875),(1593,71939609680763667063554182),(1594,8486466149785069477952),(1595,16376553619),(1596,1071958427885191337),(1597,1860043827621675046),(1598,9335151511013455913098),(1599,11745468570),(1600,1071958427952341161),(1601,12416622762),(1603,101716571013289),(1604,1080977166776803345),(1606,58639654561363699512197254),(1607,34156139337730740969537553),(1608,9003105614084372316335),(1609,113811266068650),(1610,74961998034795331998515350),(1612,36574175471427282584936465),(1613,1080994218401956011),(1614,70730351788228314701971594),(1615,9187505475537685807239),(1616,12986944725439192760337),(1618,129204361552007),(1619,1058473471284658342),(1620,1089972826864304274),(1622,16175194339),(1623,623989790068521253647527706780),(1624,8486321992267675230262),(1625,1071953480082710663),(1626,1139544862251368620),(1627,9335151511559252312235),(1629,9335133466924575744172),(1631,12953321625),(1632,1085466478122491934),(1634,139104932954293),(1635,100065357152390),(1636,119859653820506),(1637,1135028616763613340),(1638,11946614931),(1639,5111781311525474403186864887676953),(1640,1067482316048539678),(1641,1121502421899878560),(1642,113646922795238020455055385),(1643,9187577558973266985127),(1644,9335133493862879109292),(1645,13208904641871515795486),(1647,113261375782942),(1648,6789226075725338370219),(1649,9039990064794825138206),(1650,16443154571),(1651,1040454121751437451),(1652,1067475718978773158),(1653,12987016787981905813536),(1654,13577348635934797389872),(1655,134705611301043),(1657,1099011914372391068),(1658,963833548283469854),(1659,136902151110825),(1661,981843547941068830),(1662,8080372030950865346590),(1663,1089999768119959582),(1664,1071983720075223209),(1665,139104530219189),(1666,16308920494),(1667,75264229494205887253414082),(1668,15503966390),(1669,869295345141883040),(1670,122057535569950),(1671,64684283645935392755212434),(1672,576949579732942313738684973250),(1673,1094503367748239538),(1674,106115221545133),(1675,15772401839),(1677,1121502422503882782),(1678,34760233285634986286137366),(1679,130857521504425),(1681,9187532497135450030186),(1682,8560298174177856389209),(1683,589330189235921020824535269543),(1684,873794545313308806),(1685,927841588460568607),(1686,106115154485424),(1687,9298086833846011830353),(1688,589328374592826512667405811880),(1691,16175055023),(1692,8781708650907428405454),(1694,7121276478999942758446),(1695,132507124932784),(1696,614091105974070521880817033383),(1698,15385147569556775731260),(1699,13023964328121953124412),(1700,75264635363083714307678375),(1701,1094498966211616915),(1702,127005405601958),(1703,279805582297415733729370046486),(1704,7121168354119737008158),(1705,9298276032309361516649),(1706,15101190319),(1708,1116954837042126878),(1709,1237139),(1711,8781677105915740168367),(1712,69520060747404500412448832),(1713,1116991675178483832),(1714,7121276479000144109688),(1715,309519165923789311318398599185),(1716,12765628834200420999194),(1717,13355924648408021327914),(1718,15237492543926395592746),(1719,36574286124867378299011097),(1720,75264413790486196592697374),(1723,9039904513996642492566),(1725,1085469226834452649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47456780b105ed 0x15741df853508f2 0x286423281fb03f2 0xefe126831c8163) (w 0x694142446585ca 0x137405841a5989a 0x482058ca190aba 0xa1641f82f900a2)) (q (w 0x7e40fd8d550785 0x48c50c80b1050a 0x8dc4c140b18106 0xc3443c43c38b2e) (w 0x1ca446e447991b6 0x1c745048b1889e3 0x18a287c78f0f16 0x18e18c8d1b03e6))) (q (q (w 0x1b6c33485250639 0x26fc07a8c3f0bae 0x20fc34b8c0e8a53 0x1ae462681f305ea) (w 0x202438e85290fc6 0x196427c86230dea 0x1bac2af84d70e16 0x60c10580f5187e)) (q (w 0x286423280650302 0x14a62d886a7137e 0x3544206830d1035 0x26fc07a8c3f00ca) (w 0x168e18684708a77 0x12441cd84670ecd 0xd4c2ed83e70926 0x62432c84f90b4e)))) (q (q (q (w 0x31c3a382a109c6 0x21ec0cc871300d6 0x21ac41a881510e2 0x169c0eb85a310ea) (w 0x27e438e81df0cda 0x200440487591482 0x30fc50b86f5101a 0x20c17f820701ea)) (q (w 0x60c29d81810416 0x91c18e82b500ca 0x7cc17a826b137e 0x13e20c4ca19189a) (w 0xa8631086231462 0x311c2be8b6b0dc9 0xccc118870b0632 0xbd441f861f0b5e))) (q (q (w 0x169e0fd86591462 0x15f42738d090bf1 0x3d403286e50dc6 0x17964df8a1908ca) (w 0x21ec44281370149 0x1bd435385e4814b 0x8dc33687d71412 0x30fc150820b063a)) (q (w 0x14ec50c80b101ea 0x18a64df80650306 0x1c742598ab90cd9 0x1e4c3c7850f0e62) (w 0x1a6c1a9843b0926 0x31c32e86cb110a 0x2054438887b09c6 0x20fc14085a3106a))))) (q (q (q (q (w 0x6240f986a705ea 0xad418c82df189a 0x604105814f0c52 0x119407a8c3f0542) (w 0x60c29d8a190162 0x310a0c4c9bf00ca 0xe340f982f90f9e 0x313419c833f0682)) (q (w 0x197416f85ad0bf2 0x14a438586e50dc2 0x11e40c4855f09ae 0x286423280f50dd6) (w 0x7cc5984189937e 0x622287ca19189a 0x239a0c4ca191aaa 0x1b4a294c885061a))) (q (q (w 0x31c417b46298bb2 0x69417b4633823a 0x7e40f9812119e6 0x12fc37d41a59432) (w 0x21ec15f80c70c93 0x30fc41a8871111a 0x11e233cc9bf01ea 0x124438583530ac2)) (q (w 0x237427880c114ea 0x604186883b1432 0x63a278c065137e 0x11e434d8b0b08ae) (w 0x196432f86cb09f2 0x2794278855f0e16 0x176433487d513f2 0x26fc07a8c3f1432)))) (q (q (q (w 0x11e2278c30d11de 0x29542b086af80de 0xc340c1881b1432 0x12da374c065137e) (w 0x19a40c787d50742 0x223433c85d908ae 0x13e434d84f10876 0x295432c86cb0a52)) (q (w 0x60407a8c3f0e16 0x28646aa84790a76 0x12de4df80650306 0x44378cc470461) (w 0xbd417c82770242 0x31dc4df8883034a 0x13c429441a59432 0x1c242ae81a50dd2))) (q (q (w 0x48c3538289096e 0x2c4150820b0106 0x14ec0c480f5187e 0x60c50c8d5508f2) (w 0x22320d2c9bf00ca 0x157c2d1883519aa 0x1944df81810306 0x23bc186888c896f)) (q (w 0x1c2c32e85290bb2 0x8dc18e82b5096e 0x201c38e87650cda 0x69437a81df1012) (w 0x6246aa84790a76 0x28640c180b10542 0x26fc07a8c3f00ca 0xcd412240b18416)))))) (q (q (q (q (q (w 0x2e3c336818983ae 0x7ec62d41a58812 0x69431188e9048b 0x238c2d1807b04a6) (w 0x285c50c830d112a 0x20c17f82070626 0x53c67587a90e3a 0x3d461f820b00ca)) (q (w 0xa860588a79137e 0x94c3118245110d 0x285c50c8815034a 0x20c17f82070626) (w 0x53c67587a90e3a 0x3d461f820b00ca 0x21ac0588a79137e 0x222a0d2c2a11102))) (q (q (w 0x164c623868d04ee 0x1864562832f04d6 0x196451882f5107e 0x188c377888703f6) (w 0x1e8c5468a190c42 0x82c032814f19d6 0x29e44df80f5187e 0xa8615088830162)) (q (w 0xa8419acc210cd9 0x69403d81870202 0x102467587a90e3a 0x3d461f8065029e) (w 0x82c0418123137e 0x31320d2c0b114f2 0x10c0f981b7115a 0x31dc66382310466)))) (q (q (q (w 0x10e50c865f0b2e 0x197c4df8d710639 0x10c14441b79432 0x69423c81b70d4e) (w 0x2b6455188348087 0x202c40389df0eca 0x6dc44680430dea 0x26fc07a8c3f00ca)) (q (w 0x11e40588a790416 0x2f42021c871034a 0x61c40a8ad9082e 0x2864021823704a6) (w 0x26fc07a8c3f00ca 0x2c453c80830246 0x6de20b8bd28087 0xa8611b82531036))) (q (q (w 0x48c0c381010639 0x10c18682a10106 0x3d461f80b114f2 0x28644df8065029e) (w 0x62433444b78416 0x26403b41898cda 0x63c46e8cc7074e 0x2242b28567005e)) (q (w 0xe5c0c483ff07f2 0x7bc0fd88e90c0a 0x1ec0be82310466 0x1ea453f871d096e) (w 0x81c1898a170f46 0x197c04182ff0246 0xa842cb88e3112a 0x2c453c8043061a))))) (q (q (q (q (w 0x53c07a8c3f0416 0x11e450c89bf00ca 0x2fe40e64077834a 0x23bc5478465198e) (w 0x20ec25d84cb11ba 0x105c40d817d0466 0x15bc2b884b307fe 0xc34150859700ee)) (q (w 0x30fc032814f0086 0x29e410589bf01ea 0x69423c865f0162 0xed414240439432) (w 0x188c27c81fb1462 0x69423c80430c42 0x30fc50c80830246 0x522021c9bf01ea))) (q (q (w 0x9dc11a8077838a 0x8c4041ccc7188e 0x28644df82f5107e 0x14404140b18b56) (w 0xbd441f82f90462 0x28c430c832f0b56 0x188c27c81fb0cb2 0x3d461f8a190c42)) (q (w 0x2bb42004083937e 0x1940a785a714f2 0x1f7c4ef8a190086 0x3d461f80830cda) (w 0x1dc0c84189937e 0x8d4325832f00a2 0x106413b82890312 0x91c1268525189a)))) (q (q (q (w 0x19437582370632 0x10c4df80f5187e 0xbd450c86590106 0x291203bc2f9107e) (w 0x626199832f0676 0x102429d818314f1 0x26fc07a8c3f00ca 0x1dc62d8a18834b)) (q (w 0x29ec2e5808880ef 0xee43d88149046a 0xbd417c80b104ee 0x91c126864b189a) (w 0x3d450c86590312 0x196403b8231137e 0x286203bca190dd6 0x100447742079926))) (q (q (w 0x20ec61184cb0966 0x1b7c53c830d1036 0x30fc0a7817502f6 0x8dc041804301ea) (w 0x2864123831904a6 0xa82105c9bf00ca 0x6438642a18a56 0x331c02b80b3016e)) (q (w 0x42c58b8131025e 0xdf4208883f05f2 0x1c74336866b07fe 0x2ba440688090e72) (w 0x197c03b84f90086 0x238c44a88d7046e 0x20ec2b082531036 0x19d41508a790302))))))) (q (q (q (q (q (q (w 0x30fc04182070416 0x26fc50c814f01ea 0x106219dc30d00ca 0xfec1fe83ff090e) (w 0x47c6638235005e 0x20fc17a82f904ee 0x146c291818f06fb 0xa8453c85610676)) (q (w 0x3d461f814f061a 0x197c03b80830086 0x91c6268065046e 0x19d450c89bf049a) (w 0xdf2150c2070416 0x148c53c818f0ac2 0x3d461f851b0a56 0x197c03b80830086))) (q (q (w 0x9341238c4d046e 0x82c33a8a19137e 0xbc663433b840e 0xbe458b823507f6) (w 0xdf650c865f107e 0xdf2243c1370a51 0xffc20b8a790ac2 0x2ba4404871d0cda)) (q (w 0x94c15088150676 0x30fc50c8207046e 0x20c02189bf01ea 0x7c2103c07709f2) (w 0x1814336801d0406 0x290453f871d07ce 0x20044048111021e 0x285c2918ae9123e)))) (q (q (q (w 0x10c4df80f5187e 0x11e41d081a50106 0x7603b84f9040e 0x42c08d8c6b031d) (w 0x1940bd82f914f2 0x10c4df80f5187e 0x81c23c807709f2 0x2d400c8a9e821f)) (q (w 0x4c40978cc70166 0x20fc17c810b023e 0x2a7a088c065029e 0x4c409780b3016a) (w 0x45400187348407 0x205408888348007 0x75c53c81830302 0x277c336866919d6))) (q (q (w 0x202440587390e3a 0x1940a78ae9101a 0x10c4df80f5187e 0x69403b84f90106) (w 0x2204435820708f2 0x43c33a801d031e 0x1eac144411190ea 0x29e428d8077014a)) (q (w 0x43c33a81110a56 0x282437b87d5130e 0x11e40d286690fae 0x26fc07a8c3f040e) (w 0x1a6a150c0830086 0xd4c00d433b88ae 0xa84343833b10f6 0x1f5c50486f70d4e))))) (q (q (q (q (w 0x3d461f86690faa 0x13e40418043137e 0x21ac1038479034a 0x444296801d031e) (w 0x169443a810f0cea 0x3b200dc0770b66 0x1c5c33680b30102 0x1e3c03487310e3a)) (q (w 0x31c08484910f26 0x22343b787ab10f6 0x6c2ec85db0bba 0x20c07a8c3f029e) (w 0x21ac1038479034a 0x14bc28d88711102 0x20d40c188150a5a 0x4442958a790302))) (q (q (w 0x26fc43a810f0cea 0x1344442401b80ca 0x28642c484b30036 0x44428d852b14f2) (w 0x47408f8cc70032 0x19d400e818f05f2 0x1b9a00cc875021e 0x220c1a4838d00c6)) (q (w 0x1bdc2a184928037 0x2c6c28886a70876 0xd4c00d833f079e 0x31c26885290cf2) (w 0x10c50c86eb10f6 0x220c23c80770106 0x27cc0c0883510e2 0x47408f8cc70a36)))) (q (q (q (w 0x161c00e818f05f2 0x29e40c18019086e 0x43c33a81110a56 0x3d4103806510ea) (w 0x115c5e6401b937e 0x176415f8a9a80c7 0x3d461f8289111a 0x21c40418043137e)) (q (w 0x19742948a1500d3 0x3d450c86eb0e16 0x6c0318883137e 0x331c00c8587086e) (w 0x3d417c811d023e 0x60c00e818f040e 0x14ac53c8181106a 0x21d408786750222))) (q (q (w 0x29e42ae8065137e 0x740c781110a56 0x6643a810f0cea 0x26fc032818308e1) (w 0x64186820708f2 0x14ac6a38cea8033 0x43c33a801914f2 0x1dc27c820708f2)) (q (w 0x3d461f8065029e 0xfba00cc043137e 0x5f41fc883b0ace 0xffc20b865f1036) (w 0x15c42b7839708f2 0x29fc4ef860519d6 0x53c57488011016 0x26fc07a8c3f00ca)))))) (q (q (q (q (q (w 0x13e40f780830086 0x6e50c801903f6 0x12ec28a856311b9 0x277c3028573072e) (w 0x76400880b14fe 0x2d24372828b1899 0x1de25984cb11de 0x237428b80c11355)) (q (w 0x1c743028375072e 0x8fc4fc8a7f151a 0x15cc61187a30f52 0x7437b86a700ee) (w 0x206c41d82f7082e 0x63c0bb81750236 0x146c295851d0cea 0x30fc032814f0036))) (q (q (w 0x20c02189bf01ea 0x7ec27c81f303de 0x6e4388a190032 0x7623c8d551431) (w 0x206c50c8d550d5d 0x26fc00d8a790306 0x80a00dc87100ca 0x60433a88350186)) (q (w 0x26fc2b88a7902f6 0x21ac43a8065029e 0x121a03bc30d1102 0x31c43d8a55171a) (w 0x157428a883505e2 0x148c53c818f0302 0x7ec03289bf0a56 0x6c1868a190032)))) (q (q (q (w 0x1452040c51b0b26 0x21ec0c785630236 0x20d453c80c70a3a 0x20433a817502f6) (w 0xe5c12080770a36 0x277c30186050cda 0x202c39c8a7f0e3a 0x19440688011012)) (q (w 0x10c4df80f5187e 0x7ec27c81ef0106 0x6c1868a190032 0x145405182f680ef) (w 0x21ec0c785630236 0x20d453c80c70a3a 0x26fc0ba817b0416 0x640f981f900ca))) (q (q (w 0x146c00d830d1432 0x28e68d85e48103 0x14a42d2833b00d2 0x20d4063887b14aa) (w 0x29e40c781810aba 0x20433a852b0a46 0x19457486f70d4e 0x10c4df80f5187e)) (q (w 0x7ec27c81f30106 0x6c1868a190032 0x11e46aa8a788103 0x20403b8d51082e) (w 0x3d461f806500f6 0x6c1868a19137e 0x203439c812e80ef 0x14ac5ec8ae901ce))))) (q (q (q (q (w 0x5f453c8675106a 0x1dc40a818302ee 0x3d461f8065029e 0x13e40418043137e) (w 0xc3450c801903f6 0xf2c02040778036 0x1ce44ef81330ae2 0x130c073880d1016)) (q (w 0x2f640618ae90992 0x29e433a88350a56 0x53c0c1817702fa 0x26fc07a8c3f00ca) (w 0x7ec27c80830086 0x21ac43a8a190032 0x27400d830d1102 0xe8403c404180ee))) (q (q (w 0x1c3c001872300f3 0x21ac43a8a170186 0x11400d830d013a 0x2044008a7f0c0a) (w 0x13e404181ef0082 0x1dc50c801903f6 0x60456c8a7880ef 0x26fc07a8c3f00ca)) (q (w 0x20d203dc01b061a 0x202c4ef807b00ee 0x6c18680410102 0x21c042866c8083) (w 0x1cdc39780eb0266 0x29fc03c860480ef 0x30fc0218ae91002 0x20c0f789bf01ea)))) (q (q (q (w 0x286400c81fb09f2 0x21ac43a870f0e46 0x1e600d830d142e 0x9041d481a515dd) (w 0xc098820300b6 0x53c38b877700f2 0x2204435887500ca 0x1814404871d0e6e)) (q (w 0x10c574880114fe 0x7bc4df80f5187e 0x640fd84f90106 0x6c18688151432) (w 0x69403e866c8007 0xaf438c87770752 0x1dc02c805b056e 0xc0598c330266))) (q (q (w 0x104440886b029e 0x1814404871d0e6e 0x10c574880114fe 0x7bc4df80f5187e) (w 0x640fd84f90106 0x6c18688151432 0x15c098400380ca 0x1fc5774045808a)) (q (w 0x202438e813100fa 0x26fc07a8c3f15d2 0x286400c81fb09f2 0x1940a780430e6e) (w 0x15e00d830d102a 0x1ccc08a83a10039 0x1dc15b82bd0e7a 0x3d461f812700b2)))))))) (q (q (q (q (q (q (q (w 0x220443584f9137e 0x53c39b8045061a 0x21ea00ec00100ca 0xddc248888515e2) (w 0x1054334837f0bb6 0xe841ce84790ece 0x1cf40cc8733022a 0x3d461f8241047e)) (q (w 0x22044358875137e 0x304202cc397177e 0xffc6a884790cbe 0x2dc05a805915de) (w 0x402b801d0266 0x20540c380450006 0x6c1868065029e 0x1c7439b80e50082))) (q (q (w 0x29fc30283971012 0x30fc0218ae91002 0x20c0f789bf01ea 0x286400c81fb09f2) (w 0x159c1fc40018246 0xffc23c887b0cbe 0x15bc2b88ceb0976 0x53c50c818314f2)) (q (w 0x26fc07a8c3f00ca 0x7620b85708007 0x433a817b14f2 0x18141cb8003102a) (w 0x53c574880114fe 0x26fc07a8c3f00ca 0x13e40f780830086 0xc3450c801903f6)))) (q (q (q (w 0x346c18e40018036 0x29e42ab84cb111a 0x5dc0bd820b102a 0x3d461f8065029e) (w 0x286400c81f3137e 0x1002001c01b061a 0x30fc68d831d046e 0x7cc041804301ea)) (q (w 0x6c1868a190032 0x1a9c19d4045937e 0x14a42d282db00d2 0x12fc15f887b14aa) (w 0x30fc2598045111a 0x7ec27c804301ea 0x6c1868a190032 0x343202bc55d137e))) (q (q (w 0x1d9c0cc823f139e 0x3bc07880b5006e 0x1940a782bf16a6 0x13e44df80f5187e) (w 0x21d450c801903f6 0x6c186888110d6 0x1f5419a40418082 0x181423c8a7f034a)) (q (w 0xe641f08397075e 0x223468d80450b0e 0x205403080570082 0x63c0c1855d13e6) (w 0x14bc291852d14f2 0x1cbc000851b0a56 0x7bc0418c3f00ca 0x7cc32284f903f2))))) (q (q (q (q (w 0x3d450c801903f6 0xc3444186eb137e 0x600186750036 0x28640f980a3137d) (w 0x11600c801b061a 0x1b5c52a85d90a51 0x15c022888d057e 0x1a9c53c818f0aba)) (q (w 0x2ba437b852b0a46 0x19d400087f91016 0x26fc07a8c3f0006 0x7ec27c80830086) (w 0x6c1868a190032 0x114020888c8003 0x148c0c7855d00ae 0x5ec0c18675102a))) (q (q (w 0x1cc400d830d00ca 0x29fc30283c70f5e 0x11bc35381ef0f46 0x282457480830dee) (w 0x7ec27c80010f4a 0x30fc0218a190032 0x21ea001c9bf01ea 0x145421d85630846)) (q (w 0x63c33a811b0a2e 0xc53c851d0a56 0x181457483970a36 0x1e944fc8a7f1412) (w 0x3d461f80010f46 0x7bc0418043137e 0x286400c81fb09f2 0x3512000c01b061a)))) (q (q (q (w 0x29e433a87a50a56 0x20d40c0817500f6 0x13e400d830d0002 0x30fc021801903f6) (w 0x26fc50c806501ea 0x8f439e83108003 0x105c334866d03ae 0x312c09e859e8007)) (q (w 0x66129825f04b2 0xc40a817d063d 0xbf417f830110e6 0x1e9438e8a0915d2) (w 0x21ac00082990f52 0xe31181011102 0x21ca00cc8830031 0x6e0a7816b063e))) (q (q (w 0xc7a020c1010ae2 0x312a021c10115b2 0x9bc0da89bb0492 0x21ea022c2af0562) (w 0x19ac06a85d70116 0x3443b18597046e 0x2ba4404871d008a 0x21cc52d82fd0cbe)) (q (w 0x6c2b78a710086 0x2054020840910f2 0x43118003179e 0x7f417a40038202) (w 0x4f410a8ae48083 0x5241d58a5b16ee 0x2234020827b0552 0xee425c861b0c3e)))))) (q (q (q (q (q (w 0x3543b1887b03fa 0x29c4259888301a2 0x10e32b81010002 0x7dc21883b90c3d) (w 0x4f40e181c70b82 0x22c44681e11316 0x1c2c2b3887b0972 0x9ec32b88830dd6)) (q (w 0xabc158800104de 0x4040008a710086 0x70c0a486188087 0x52202bca5b19a2) (w 0x9ec09e864b037a 0x1443d8861680b3 0x15c18e8a83042a 0x9ec44186eb00b2))) (q (q (w 0xc7202bc1fd0002 0x296c531805983b6 0x1402b86590caa 0x20d433188870202) (w 0x8dc2ec8c0480b7 0x41c18e888d15b2 0x9c52d88851316 0x16c3b181c1038e)) (q (w 0x198c44186eb0552 0x20d40808a710966 0x9e000826f04f6 0x1fac1a98bbf0925) (w 0x11140bf868f110a 0x12044c8887d0ad2 0x1b9435384850d8e 0x16e43d888b10f2)))) (q (q (q (w 0x2232030c23514b5 0x1d8c43d84b900b6 0xac405f80d101aa 0x9ac13d826f004e) (w 0x453884b30dd6 0x10c43c84090202 0x20d43318003110e 0x1043b1402790fe)) (q (w 0x29c401382af01a2 0xc44381010002 0x1e42013c87f106a 0x1a7c44540438036) (w 0x482034c43b088a 0x13dc53882f70082 0x441a81010246 0x99c0dd82aa8083))) (q (q (w 0xc74218817d01a2 0x7dc027811d063e 0xbd417b887303f6 0x1de080800105fa) (w 0x11a434f84491115 0x220443588750876 0xd5401f85f50d4e 0x21e42488763069a)) (q (w 0xabc62480bf01a2 0x10c5ec862714e2 0x27e4020887d00ee 0x198c00d856f0f46) (w 0x205c43d8003110e 0xfe00088350202 0x262a020c3bb088d 0x10e06882b1038e))))) (q (q (q (q (w 0x1bac4c5865500ad 0x4137827b1106 0x1c2448a84e480af 0xeec4c8804100b6) (w 0x17d443e843b1892 0x2fc06a887b1812 0x440fe80570562 0x27e444680430ec6)) (q (w 0x6c2b787a30366 0x9ec13782791116 0x221c013803f04d6 0x437586630006) (w 0x220443588751106 0xe41a810110fe 0x9bc013ccc10461 0x3d452d81f90ca6))) (q (q (w 0x47c43e403f8002 0x2fc2fa82fb00d2 0xfc40b82af10f6 0x40400087910d4e) (w 0x7e443982fd02d6 0x165a01fc0f514b6 0x16ec1a9887919c6 0x1a9c37c8801130e)) (q (w 0x221444685d70dca 0x6bc0e184b90116 0x40440b82ad10f6 0x12cc07a8a5b10e6) (w 0x33044dd40438002 0x3401f804304de 0x21cc17e887f0002 0xfe07a8a5b0ca6)))) (q (q (q (w 0x10e53889b50ec5 0x222407a8a5b007e 0x20d408080010006 0x16e0da82348007) (w 0x7e44f54069827a 0x1e6001885100ef 0x403c844d14b5 0x1e60018851106a)) (q (w 0xbca03dca2b0291 0x10c000407d84de 0x1e603c88350202 0x214403c8b6514b5) (w 0xe41a81010006 0x1e630d8b370c39 0x46c43e8b71072e 0x221c31082f90216))) (q (q (w 0x279438e8aef0cda 0x5bc2b887a30f52 0x2224437823d082e 0x4f203fca5b01ea) (w 0xc6c040c25904be 0x1fc40a81770107 0x413d8a5b1106 0x220c040831c810b)) (q (w 0x61c18f40878002 0x39443f8085010e 0x862042ca5b0006 0x20402f8a090866) (w 0x132c36a88150fe2 0x2234552813d00fe 0xad416a82d1199e 0x1bac13d888b010a))))))) (q (q (q (q (q (q (w 0xc43f88830002 0xbea02fc2f514b6 0x216157807f814e 0x223466784cb0cf9) (w 0x1bac15782b505aa 0x29c42881670002 0x21fc17b8117015e 0x296c00082790006)) (q (w 0x132c3cf87d2810f 0x164c341888a8117 0x29fc50486030fa6 0x437587a30f4a) (w 0xc8204ec623111a 0xb2c1688c4b041a 0x53c18f814f0002 0x16462540a394b6))) (q (q (w 0x4156859f144a 0x12cc0a340b394b6 0x4f440a81e7191e 0x22c1068019111a) (w 0x413d888b063a 0x222444386231106 0x296c43780b301ea 0x21fc001805f0146)) (q (w 0x71c0498ca68117 0x267436888850bae 0x2b1c01582ae8167 0x4f415740b584f6) (w 0x21e205bc02b0376 0x221443e8b631892 0x20546538445082e 0x97c0f384bb0bea)))) (q (q (q (w 0xb406c831d10f6 0xab4158813d017e 0x1d8c05a888b016e 0x404581fd03ee) (w 0x17c04380a31106 0x296c07a88890006 0x274443408790fe 0x312c26581f70ade)) (q (w 0xb2c16a82d1111a 0x17c0f780a3010e 0x452d80f51112 0x2bba001c00310fe) (w 0x2e5c03d405f9672 0x19640fd8cd10c32 0x4f416782ac80f7 0x8d2043c8831896))) (q (q (w 0x27632e808b83e6 0x69c572812d1591 0x2760e1809c8147 0x99a061c1f31609) (w 0x11fc07c80b902ee 0xa5c18f831d199a 0x37205cc0f51896 0x308c053887f09ae)) (q (w 0x20540a780fd05e6 0x4b418f8237041a 0xabc05c81a715ca 0x78406584b31112) (w 0x3d466b81c70dc6 0x15f41fd80a28173 0x2054611887f0b0e 0xc7c11b8259029e))))) (q (q (q (q (w 0x78405c813d15ca 0x220c66b85c30b8a 0x32c25980f51112 0x1992051c86f0dc6) (w 0x2c43e8689155e 0x21ec06e8c09091e 0x27e453f84d709c2 0x19ac61187d510fe)) (q (w 0x2fc44588830c46 0x1bb461140b98966 0x5fc2be887f0006 0x12cc0a780b9110e) (w 0x1c0444740b981fa 0x1b941c785f90172 0x2e62eb88890d4e 0x21ec2868d1d10f9))) (q (q (w 0x186424d861b0b26 0x12cc05f817f0caa 0x25fc01a8850818f 0x296a01ac237048e) (w 0x1bdc38580350cba 0x21fc504857d0dea 0x188c3358c230fae 0x198c2fc80c7110e)) (q (w 0x8dc1c784b30bae 0xbe40a7821503ce 0x330452d4035841a 0xd444540c781ea) (w 0x296c040831f102a 0x31c44485f9013a 0x21c10a8701111e 0x9ac563888303ce)))) (q (q (q (w 0x1b941c782b104de 0x9e405c8814806b 0x8dc01a82150102 0x2b1c15682b1063e) (w 0x220c52d82d5063a 0x2fb405240358342 0x1c2432c89870dca 0x30e417a808b0faa)) (q (w 0x8dc1248b97102a 0x274061887903e6 0x17e41c78387045a 0x175c01a81f3013a) (w 0x33ea01ac1a11112 0x1c044478b5f19fa 0x2a3418b868d0d4e 0x1f843ea871f14fe))) (q (q (w 0x21f429b887e813b 0x27844ef81030ae2 0x12ac3f487eb10f6 0x18b435386dd0d1a) (w 0x223c38287010a36 0x20d40b6809d15de 0xad408082ef054a 0x26fc43981a1034e)) (q (w 0x1034445859504d6 0xfb40088120813b 0x139c29b854b0a8e 0x1fac4ef856d10fe) (w 0x1a9c373868d0966 0x1c14380888d0a36 0x19bc44785d70bb2 0x1654444888315de)))))) (q (q (q (q (q (w 0xd437140b9910e 0x1a343538701154a 0x27405c87d5151a 0x21e41358595081a) (w 0xbe441f8887110a 0x196432e865f05ea 0x222410a82370e12 0x92440a81a7018e)) (q (w 0x91c4df8b971116 0x704045409d83e6 0x26417c811f0ec6 0xe841d2887d03e2) (w 0x4dc0358b5f0c06 0xc1c52d820110ea 0x8344df8b9710e6 0x2224447862314fe))) (q (q (w 0x1ae44381a7018e 0xbd41358ad70d19 0x2e5c445813700d6 0x2a344df8a5b03e6) (w 0x2e5c0a48619042a 0x16cc4df8a5b03e6 0x8a404e406b842a 0x16e2035ca5b00d6)) (q (w 0xb240d78cd71ab2 0x9ac34686a7045a 0x198c32c82f5026e 0x8c45cb888b0b66) (w 0x26fc4c38a8d00d6 0x752035ca5b03e6 0x1b44369868b08ce 0x1d9454487d51002)))) (q (q (q (w 0x176430187c914fe 0x22044358875026e 0x2e644588870c46 0xab40548cb30ec5) (w 0xd2c4ff40c38562 0x7ac4468a53097e 0x1a9c2d28c4b05b2 0x21ec34f86a51532)) (q (w 0x1d8c06b80ab014e 0x9ec59580bf1966 0x7e40f981fb137e 0x40441a82b514b6) (w 0x3ae1198a5a81cf 0x7e43b181c10465 0x18ca076c9bf14b6 0xe5c1d0887d0ac6))) (q (q (w 0x17641c8888881f3 0xad436a86d7154a 0x40e149888d0202 0x1a2c0c686ab0ead) (w 0x159c1fe41078d22 0xd2c1cb80f910f2 0x261c53f85bd0c0e 0x6d462581030fde)) (q (w 0x3b413c80eb035e 0x7ec44381f303de 0x2212076c9bf14b6 0x12f44df80ed13ae) (w 0x3b652d81fb0d0e 0x6bc0e1898719b5 0x175c36b80eb0fde 0x223415a8a5b137e))))) (q (q (q (q (w 0x1694149869c81f3 0x39c0da81c31896 0x7cc0fd89bf04f6 0x3e407640e794b6) (w 0x7cc0da8c4b059e 0x26fc0e18885026e 0x3b63438a5b03f6 0x1ee41ce8aa7020d)) (q (w 0x11642de8c2f10fa 0x12bc255834b0876 0x1334265887f0abe 0x4dc44680ed0966) (w 0x221404c8283059e 0x70c15387631896 0x21d40d781c1036a 0x7bc43983051102))) (q (q (w 0x7ec44381f903e6 0x1a1c080883514b6 0x26652d8233137e 0x2222076c2d9010d) (w 0x180c2ec86211a82 0x1fbc4c38a7f0b72 0x223425f80f90206 0x312c44282cf026e)) (q (w 0x6bc0da81c30546 0x7bc4df888301d6 0x296c0fd888703e6 0x21ec3438101106a) (w 0x132c4cb40998132 0x1c0c28d857b10fe 0xc840a78aab0d4e 0x4dc3858c55042a)))) (q (q (q (w 0x26e444285d918be 0x40441a82b5097a 0xb5444680f51112 0xa8c1358b971116) (w 0x3ae1658c4b05ea 0x1fdc38e82210cd5 0x188431b8aa50da6 0x16cc2ec81490c32)) (q (w 0x21fa07cc88b111a 0x12fc265887b1446 0x3e44374107906a 0x26e430c888519a2) (w 0x1fbc546868d0b26 0x314455281070daa 0xbd413582a301d6 0x3d44448101056a))) (q (q (w 0x2e5c44582d5111a 0x9d2075c2cb1896 0x21fc0bd8321046e 0x1f4c291851d10a2) (w 0x1fc43fb8a090e3a 0x2ca207cc0f51112 0x142c43e8521073a 0x1dbc17b85930876)) (q (w 0x1c6413d8b790d3e 0x2a9435886b31116 0x21d438589d3111e 0x804446888110d6) (w 0x1a9c0fb888703de 0x1b5436b83570bc2 0x3d44448835056a 0x40416a888d020e))))))))) (q (q (q (q (q (q (q (w 0x21f429188508213 0xbdc3b1811d022e 0x22144dc82a3038e 0x1a0c44581370fa6) (w 0x223c31186030b26 0x7bc44680f51112 0xb540fb888703ea 0x1fc450487ef14fe)) (q (w 0xb2c62580eb0212 0x4462b7887e821f 0x43c382851b0af6 0x277c3858321029e) (w 0x84408381090ff2 0x223408080eb041a 0x3ae1658c4b05aa 0xacc35285c90cc1))) (q (q (w 0x540538a590396 0x35bc43f85370242 0x53c13d8b3b026a 0xc843828c550d4e) (w 0x8340fa821118fa 0x40441a82b503e6 0xb5444682cb01ea 0x18b438141098e12)) (q (w 0xe1457c410f8eda 0x45625584b1145a 0x30e2093c58309dd 0x21e411e871d0bae) (w 0x224437879b072a 0x13f41a5803913d2 0x18c400280110592 0x205443e8121088a)))) (q (q (q (w 0x22240c18b450b0a 0x42c445883f01ea 0x20d443d84bf026a 0x43c08a8127111a) (w 0xbd4152864105f2 0xc8438188830e12 0x312c5cb8c55042a 0x40416a80eb0596)) (q (w 0xd241b085d0824f 0x175c2ec800b110a 0x47c29c86d70ec6 0x313c3d3887d0eca) (w 0x12fc093887f0ade 0x1c0c27d811510f6 0x40441a82b51106 0x1c2444680f51112))) (q (q (w 0x42c25e888b107e 0x53c32082a50546 0x43c62a82150642 0x4245cb82f905ea) (w 0xb541658c4b01d6 0x21bc11e862e824f 0x10dc32d865f110a 0x21fc0c18589102a)) (q (w 0x117c37e86c91ade 0xc840a781270d4e 0x31541358621042a 0x4245cb82f51116) (w 0x40441a82b5110e 0xb5444680f51112 0x3ac38482cb1896 0x7dc5cb8c508213))))) (q (q (q (q (w 0x221432d8b58824f 0x1a34222813710fa 0x1b543f78a8d0d1e 0x43c255887b097e) (w 0x222c364826b054a 0x1a9c5cb82f905ea 0x1c1438186410422 0xad409381090a36)) (q (w 0xb544468101106a 0x3ac38482cb1896 0x21fc265899a8213 0xc8425a814f1aa2) (w 0x20d415a82150c86 0x4b607a88890202 0x84c1cb821d0c09 0x46c21d88510a22))) (q (q (w 0x282438e887d0d1e 0x1fdc07c8a7f151a 0x21ac43a87ef0fe2 0x3d444486231102) (w 0xc64024821881f3 0x4b44ee858b0ec6 0x2e5c4458aa5111a 0x21ec43f84b305aa)) (q (w 0x3e436a84bf0996 0x197432d886f10f2 0xad44438c5f110a 0x3d44448101106a) (w 0x223c3848201111a 0xbd4135883f05f2 0xb545cb888b154a 0x205410f8c388093)))) (q (q (q (w 0x2c0c1a58b5114ba 0x176444184b1145a 0x21ea07cc0f51112 0x176407c812d8446) (w 0x3e64c380f51112 0x21fc2958ab71089 0x222408084b301f2 0x4be28d888f01ea)) (q (w 0x4bc096c4ab0259 0x1c744ef868f0876 0x1fbc3fb87f9151a 0x221443c85d90da6) (w 0x196432a865710de 0x222415a851b0092 0xbe4384888d01ea 0x2a9417a82a504d6))) (q (q (w 0x4be16a8b971116 0x1a3c21d80f90259 0x1fbc3fb8a8d0e3a 0x221443c85d90da6) (w 0x195432b886f0006 0x222415a80490cb2 0x223c384888d01ea 0x2a9417a82a504d6)) (q (w 0x4bc16a8b971116 0x221c5da887c8093 0x1f4c22285930c42 0x2824347868d0dea) (w 0x1b543f787f1151a 0x40441a82b5097e 0x1a345de888681f3 0x1fbc2c18a8d0522)))))) (q (q (q (q (q (w 0xf6c1e886d509ea 0x454259847b070a 0x21ec25584b10fe6 0x4bc024862d01f2) (w 0x222c13582a5154a 0x220c5cb82f905ea 0x3d44448101056a 0x223c38482d5111a)) (q (w 0x21e42068aee8093 0x2214404865b0e3a 0x1a0c44581370fa6 0x221c447888d0b26) (w 0x10542088b3481f3 0x200411c8aef0dea 0x3e43018a7f0faa 0xc0c18815047a))) (q (q (w 0x2234440886b10ea 0x221c311886f05aa 0x3e607a8889111e 0x17642dc821f0cd5) (w 0x2144295887e825b 0x21e2097c1770ed2 0x2bbc4428d510cb6 0x29fc3dd87d5025a)) (q (w 0x222431186030f92 0x1d943a7412d81ea 0x2bbc20c87d905fe 0x221432d88791aa2) (w 0x1a0c4458137154a 0x14b4297812d0b26 0x1f3443f817b10a2 0x3e40978815047a)))) (q (q (q (w 0x21bc19088870c46 0x7bc0f9820d03ee 0x3ac084888f0092 0x22244468c4b0402) (w 0x21d407a82d50596 0x20d415a888110d6 0x2a9405c40498202 0x3b4589888d1116)) (q (w 0x7bc0f9822b027a 0x1b2c32c86eb1106 0x197444286531112 0x8b2075c04914b6) (w 0x296c17a82a3013a 0x1240758c831896 0x12450e8a5a81d7 0x33f443e40f981d6))) (q (q (w 0x1c7c4fc83171812 0x12fc36a87fb0fde 0x2054543816d10f6 0x2fc05382570ec6) (w 0x89405c82b31112 0x222c04c8aa5046e 0xad444285a50d06 0x1bac4398101106a)) (q (w 0x7ec0fc81ef111a 0x10ec4cf410994b6 0x1b5c34f812d8fde 0x175425f85d7097a) (w 0x2a1c016887b14a6 0xacc05f80a70ec6 0x7e40fd81090386 0x20d415a82f505ee))))) (q (q (q (q (w 0x4264468a5b0202 0x422097c4bf1811 0x4f462582cf0526 0x12444180eb01f2) (w 0x39c04c888a81d7 0xacc112822b0133 0x39e0248a5b05ea 0x296c441808b0279)) (q (w 0x3e404e82c881f3 0x220c151813d03e6 0x1c0207cc04914b6 0x9b2084c3910cee) (w 0x15bc1e4812b08d6 0xc5c0778c09091e 0x1cc44fc89df16da 0x1fec3f787f90e3e))) (q (q (w 0x17dc5dd810306a2 0x12f42ea8885026e 0xad444088751116 0x5c4444888d097e) (w 0x312c1498c3710fe 0x40e0808835111e 0x169421d873f14a5 0x424081897d0d3e)) (q (w 0x21ec11984bf046e 0x2a1c016888d18fa 0x312c3b180ed0526 0x7ec05380bf054e) (w 0xbdc07381f303f2 0x3ac44780f905ea 0xad4024887314b6 0x8ba024c101106a)))) (q (q (q (w 0x296c0f181dd0132 0x21ea04cc04905a2 0x2fc3b18a870c92 0xad417b82b3014e) (w 0x22340ee8101106a 0x2214329888905b2 0x26432f88790cba 0x39e02482d114b6)) (q (w 0x222c09b8c6318f9 0x39c135827b18ba 0x176432c82b503f2 0xb64446865d110a) (w 0x296c04c86531112 0x2b32073c04905a2 0x9ac3238aab07b6 0xbd462a888b026e))) (q (q (w 0xad40738c5f172e 0x176432c81a10346 0xb64446865d110a 0x296c04c86531112) (w 0x8ca024c04905a2 0x40433c84790cbe 0x26fc03283191432 0x326c38040998092)) (q (w 0x17f4176833f0526 0x353444240e783d6 0x7cc68d83190132 0x1244df8a1900ca) (w 0x77466c82ec81d7 0x7cc0fd8d1b01d6 0x26fc50c803d0202 0x3ae0248001111e))))))) (q (q (q (q (q (q (w 0x224c076c50707d1 0x1ad436587030d36 0x14a207cc2ed09c6 0x77417287dd0132) (w 0xbd441f828101f2 0x4040758c8305f2 0x26fc03283191432 0x2660248001111e)) (q (w 0x2862075c54b0241 0x26fc0328319045a 0x157c2c18c0e81f3 0x53c28d8d6f14f2) (w 0x41c3848bcc8207 0x1f243b286d50966 0x11e40c783a10c0a 0xf641e986bf1232))) (q (q (w 0x40c38286210c8e 0x20d415a8ca9198e 0x1a9c44380990202 0x194000888f196a) (w 0x1244df8a19007a 0x3154601845e8207 0x9fc0814109996a 0x7bc44682f10eda)) (q (w 0x2a140fd8cb503f2 0xf4000888f0202 0x40e02489bf1432 0x169436583690ba5) (w 0x132c20b899a8257 0x5ec40a8a790263 0x40441a82b502ee 0x26fc50c803d187e)))) (q (q (q (w 0x4ce0248065029e 0x331c090812b1719 0x2eb423c418d9432 0x164c2af856714f2) (w 0x63c352870b020e 0x29c08e80af182a 0x40c17b818d000e 0x221c0fc81ef029e)) (q (w 0x1a9c099867501ce 0x26407c81fb196a 0x44478101150a 0x26fc50c803d00ca) (w 0x422073c049111a 0x32d407381038526 0x40454280f903f6 0x223c4df8a19007a))) (q (q (w 0x8b2073c0490002 0x28640738d1b03e6 0x1244df80650632 0x4d4002812081cf) (w 0x20fc381833b039a 0xbe435a86cb0cba 0x346c28784e303e6 0x19418c8a1905be)) (q (w 0x124000888f137e 0x26607381dd0132 0x2645428cbb05d9 0xf444780e703ba) (w 0x1244df8a190002 0xa7463d40498202 0x4dc3698aab0fde 0x1a9c61f88710bb2))))) (q (q (q (q (w 0xf465a86bd1116 0xc741268d15189a 0x28640248001111e 0x26e44424099937e) (w 0x21c415f80998132 0x12f41138225111a 0x313401e8cb50d7a 0x223c18e824d1a2a)) (q (w 0x7ec4df80490002 0x26444640e79432 0x1af425e8227044a 0x93468a8c4d196a) (w 0x4447831d03f6 0x26fc50c803d0092 0x3e611289b88133 0x32d435e84bd044e))) (q (q (w 0x7ec1268d15189a 0x124000888f063a 0x4ce4df8a19007a 0x4dc3378a930d19) (w 0xa6c09985290bb2 0x60453c84170132 0x1af444580e7106a 0x1940fd8cb50d4e)) (q (w 0x8dc01e8c3f10e2 0x20541268d15189a 0x4447831d04a6 0x223450c89bf0092) (w 0x39e28482848133 0x29e405885610785 0x277c3368bcf0a4a 0x30fc3f487eb0e3a)))) (q (q (q (w 0x8dc4df8a19007a 0x2acc67a40b18666 0x160c4f4857b031e 0x5241998883168a) (w 0x146c33a80b10d22 0x94c40a87010c42 0x39c30f859304d6 0xbe43818065026a)) (q (w 0xf45b58cb50cb2 0x313417a82771116 0x223c18e824d1a2a 0x26fc50c80490002) (w 0x308c3678b9e8267 0x2c4346813314f2 0x19d4073861f0b26 0x146c09a86591116))) (q (q (w 0x32d413582770c42 0xbe417a87010e06 0x30fc446809916d6 0x8dc032814f007a) (w 0x20541268d15189a 0x4447831d04a6 0x26650c89bf0092 0x7ec09981b714f1)) (q (w 0x2c9c65a86210a36 0x205404c86c3198a 0x8dc129824d189a 0x53c447831d1a2a) (w 0x194000803d187e 0xf602489bf1432 0x26600580110ec5 0x2c6360847b0dc9)))))) (q (q (q (q (w 0x15bc1a5848b143d 0x10f44ef85b709fa 0x1a343f487eb1352 0x2f3a099c88b026e) (w 0x96440a8417180a 0x4f44448ae5046e 0x28ac5bb85e714b6 0x12437385d71106)) (q (w 0xf9443c418d807a 0x16dc2b884ff06e2 0x26a44ef843d0266 0x4dc34687e90fd6) (w 0x1b9c2eb818d110a 0x9ac01e8b971116 0x1a32099c0490036 0x21e454686c519fe))) (q (q (w 0x11141d087a310f6 0x12cc26c87610ade 0x1a9c03c88870266 0xf5c00d80050e02) (w 0x39c43e812107b6 0x1c84501834910a2 0xbd4135888b1106 0x146c41f80990216)) (q (w 0x2c417c8b970c5a 0x2ab2099c049007a 0x15bc03c87a3026e 0x124091801b01ce) (w 0xf45cb888b05f2 0x63628d82f504d6 0x1114439817116e9 0x150409a887d063e)))) (q (w 0x1a9c37e818d10a2 0x13ac371887b106a 0x124259838f09b6 0x42c01e8b971116) (w 0x666099851b05f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491069),(1,1008901982431969310),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,8633945521841346060318),(13,828715659964956701),(14,12987016787981905428497),(15,9298240000218438680622),(16,116009685147786),(19,8892402599207110000670),(26,616567892894602463990108176414),(30,1490974),(31,596754804426781467364139712541),(32,1058467972921311371),(33,6789226074074460012574),(34,589315076039839827179676508190),(36,1515550),(43,5050914273559304028509558128222238),(44,106115221495975),(45,1071957328373563561),(47,13023964328121953026096),(48,130854770000038),(49,8966117539351138852999),(50,1491104),(51,1067447680156934282),(52,71939498806625197295501482),(53,1022596507272148022158610907153),(57,1094498417932353582),(59,11745337483),(60,1090000867967975594),(61,1058446529491476510),(62,100617462038682),(63,97867944616083),(64,8412584592956965920913),(65,68915892990009263609086097),(66,828762948696883347),(67,9187302802008441143326),(68,114363102478534),(69,130853629173926),(70,1013422079767593006),(71,623994928667413969166757707983),(73,896317493198766215),(74,515043812207827262307116081297),(75,9187573055923462799573),(76,13087424542),(78,8818340900586088874014),(79,106114684526737),(80,121508115734677),(81,5050924164385897223616399665889310),(82,886438216774531133957932179486),(88,1139547609755197624),(89,62478482623765151963461769120598130718),(90,133603012305031),(91,8412544060559849742471),(92,4908922517805486298066573116915742),(94,927821796849270862),(97,589315076039844344524541345822),(98,276898478962457506218146157910980581873304172648218649),(99,132503232192542),(100,623997044324487282064988283088),(101,1121530462130938039),(111,117659959230615),(112,71939757268233653497479372),(115,995407129488883867),(116,11745312907),(117,76472860120873839417770122),(118,8154424767462272884882),(121,9298172429181061095470),(122,1974465),(124,5030631864864080928414193916666024),(128,1515673),(129,626472622319213125292392915116),(131,1071940282318790686),(132,76473708765688922161709228),(135,9335169527059689398427),(136,12987516684791496048670),(138,68916963067816319242567830),(146,16175161566),(147,1139547060938662061),(148,16175022273),(149,70730720759141332610760839),(150,1697973063901700118),(151,103367622207080622914215958),(152,299616552525231891382341410833),(153,76473745564579482877829150),(155,1089999759597133854),(158,1026921332368310440),(159,8670987648019868278922),(162,7121267466852751376430),(163,1121523865061171383),(164,16242229475),(174,123154966519841),(177,564559297457987292910505246854),(180,702614870398582801),(185,8486321995566612815926),(188,1135043461781430389),(191,15772475614),(196,1135039063466533059),(198,4787195887342785800303991096328221),(199,14631223386),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,626472923665111684929244897310),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(210,12214476879),(214,107214464712872),(216,14462490573459618586630),(220,76171477310752275358351477),(223,139104933011692),(228,4706091024657837519533771406647470),(230,1035927981128999046),(231,8966153548904489427118),(234,34714767393885933500583382057903757640672481845282),(236,1121502422369714342),(239,37783212016548400826384464),(255,1053937981860438154),(258,247606445894493750965576155146),(260,616563661100750440629039333570),(263,1040450275608510671),(289,1035943925054292115),(290,15772025007),(320,1089971177462849682),(322,119860391919772),(335,8412526040113757872262),(348,1116976274834137143),(349,1121528811319910573),(353,101717107884199),(356,833266548190077098),(366,7121262966551994556588),(369,71939498793112749145948328),(372,13208413754460270772294),(373,7084382990303103352984),(385,15772401846),(402,136902150955161),(403,9187568539678377894089),(404,8966117537150907105427),(405,1013428126947156118),(411,1612380482799722594),(413,1099011914909573335),(423,9150404751430072582169),(428,8966104026902922125513),(437,1035945575865450695),(438,963883583378350214),(439,569519521424225365398324953222),(440,569519823360496332880223944838),(441,1035945575865442438),(444,833266548190077101),(445,9298249016208954138736),(448,869295894897713319),(460,9187505493132019597506),(463,129204563075226),(465,98967724851368),(470,76473450479736795956920521),(478,981897982156300426),(479,106115221545129),(480,124806650757288),(486,873792346357121158),(494,15772016806),(495,11946664083),(500,981902380739747986),(501,3039579),(504,136902151168160),(505,8781650092016033906769),(506,1076488417939357864),(507,1071962825931727018),(513,101167352135815),(514,1135041812513890484),(515,68917073748281861346967709),(519,927841582420713503),(521,819750794995089439),(525,8892272009660383592600),(526,8412728724089973891266),(527,5111781311830583937523975525310631),(528,873796194043773062),(530,8781627543777904312454),(531,5030639290387257416679358402330774),(532,4624946526731039330177480918401192),(533,8412728729037172129949),(534,623996742166819328860989325481),(536,95667310641286),(538,8265100726655300206736),(542,3514715),(543,125356406571176),(544,76171514204269013099806900),(545,8855234388183685062800),(547,999919527894007947),(549,125903880405126),(550,106115154288793),(552,132504104575136),(553,139104060448987),(554,1094492919233298567),(559,1117027414004367540),(560,1089988771796639890),(561,1089990970819895442),(562,136902151102633),(568,819734302320672799),(572,13825917006),(578,1135041812513849524),(582,34759975017706604842237978),(587,75264598406563314047271062),(588,119861331779735),(602,1067476821644869837),(606,16242262243),(608,9150454355355390812312),(610,7121271975400785174695),(611,14698234013),(617,8412692696941886718105),(620,29319808829438021958082586),(622,14899863727),(623,133605831155925),(626,9187505488733100589209),(633,106114214731921),(636,15704965226),(637,1053963822531436699),(641,1139547611231772898),(647,133053122248872),(660,15436529766),(664,15973703895),(665,1094503917571219669),(671,1080992019110232241),(678,1053940181017919659),(682,1135030266232520860),(683,12987016787981636993041),(698,2454451367624149555046293497446417),(700,2170475350252355925755882562535503),(704,309521584070648513799190675530),(712,284758853980834210783664201807),(715,113811266068619),(716,968389382498336903),(717,100616656593031),(719,1053942930266800302),(720,309521584107469916310260129817),(721,100065222451231),(722,15705358563),(724,71939498968770178855747738),(751,1135043461982617780),(762,29319845722928921511723030),(763,1117024664621465768),(764,1080992019110232232),(765,13825851536),(766,1117024664621220008),(788,13872496542763753201720),(789,1458219),(790,133055739748507),(791,2454458798891753094050231674617904),(803,1080994218401956012),(805,76171182144862937689718954),(808,16912859260),(819,68917073748282960992985282),(824,6420192083717357494302),(825,15906259117),(826,12215091228),(831,1026940026280878283),(833,9298276039463032791223),(834,74054860457265503704383520),(849,12765628834750780792858),(861,9335169527061702672557),(863,1094495120404332698),(866,1040449725382910154),(867,1103514963975757970),(868,1117027414004408500),(869,16040878255),(888,4827778044967035199573117629710482),(893,299615645461891783585207615510),(902,2028448957264014187361744988487686),(904,9298276039463032750258),(906,8929034874177625145458),(908,15089887040847405711394),(909,9335133471322622255264),(910,3481969),(912,9335079443521531822237),(914,4888650044064862679554720643014801),(915,9150593984535890436142),(918,1117024664621293736),(920,3547417),(925,14499591230488700059682),(928,589330189051624733917589323914),(929,3039575),(930,130853629116555),(932,1121530463808970936),(933,8892357587952331268290),(934,132504104657065),(936,16308936874),(937,71939757254718455763255434),(938,284755528844466903997535723546),(944,29319808829433623911571482),(945,80273610948638),(946,3449209),(948,123706736386193),(949,69521647212432485109850214),(950,136355885244595),(951,15052993570294320398402),(952,1089951383434608754),(953,9187564044322335940742),(954,8191327264457543041159),(956,1080944184179867760),(957,123706736386201),(959,98417968562207),(960,4665511348960878666577369881968834),(961,133605830877301),(962,8523395679932775022793),(963,702641815480746012),(964,15772426447),(966,16308715667),(970,1080992019110232231),(971,3416411),(974,601710194387062244390360170690),(982,1053922586415644778),(984,8929296118144344219787),(985,133606434857133),(986,36573843430029008950460454),(987,1058466323519676623),(990,132504104591520),(992,73450582456298422295117878),(994,1071983716719779975),(995,3416427),(997,136905506963637),(998,36574175493945280184918033),(1000,8633945522390900760714),(1001,114852565094406983399596124),(1010,1616856045618741298),(1014,8301904123565697523758),(1018,1026919683100868776),(1022,8892402621749313249456),(1023,927837183837200401),(1026,9150675058121249792105),(1031,5132063720829920483788770644697288),(1035,968375087236792473),(1039,1040453571391389742),(1046,9298248963432396005392),(1051,684627416971264024),(1055,1392787),(1057,1117015867252736089),(1065,9187550532427432255689),(1069,981878737481195666),(1071,1135030266030686301),(1078,119858714083474),(1097,133605831188693),(1099,819735405792378934),(1101,864771402066083904),(1102,133605831123122),(1103,16309330130),(1104,963869287847886934),(1105,981864992377716826),(1106,1008886590141939808),(1107,14161428627),(1108,5030634340744122614717987021234376),(1109,68009198580250194114625567),(1111,15503966415),(1113,1135006073687965820),(1159,16175128798),(1160,963850593868234838),(1161,3121499),(1163,1094503917571219657),(1165,1139544311555875029),(1168,34156139369251542462447686),(1169,1134987379708313724),(1177,1666466560019677234),(1181,9298249001915302977622),(1213,1094495120471548102),(1214,1139544311555596466),(1216,1026942225639678146),(1218,71939720343215909902033034),(1219,3383655),(1220,9150621011627119288416),(1221,5111783787408652626005323712725159),(1222,3088753),(1223,1697919188905623600),(1225,12886393006),(1226,284755528881373903497283764246),(1229,36574286124865180886564896),(1230,13872496542763753201752),(1233,67102135172563114608607318),(1234,36574286196931022469922886),(1236,3481959),(1238,614090803816416130059610947782),(1239,16979435613),(1241,1071985919098699951),(1242,828762948495417479),(1243,869295345343209638),(1244,74962256325246109491724454),(1247,1573046),(1248,68916963040788673358667911),(1249,1094481374092542086),(1250,7932924206094562181166),(1251,828762948696940713),(1252,999917328803635350),(1253,279807093713012229090033926223),(1254,36574175493949131160223792),(1255,309521583996834513706558095408),(1256,132502896615594),(1257,139104596893867),(1258,623996742240588306150480822446),(1259,8781695141208057634991),(1260,5030592245946530158944270576828599),(1261,14698299549),(1263,3514721),(1265,1085473625417785504),(1266,3383643),(1267,58639691477378641496719494),(1268,9335079445721964413122),(1269,11409793163),(1270,1139531664957218976),(1271,1076465869292830766),(1272,999912930287337647),(1274,16980418780),(1275,15771869323),(1276,3383639),(1277,27808651554922487624187926),(1280,106114617548960),(1281,9335079443522806939842),(1282,9150593984536427307062),(1283,2892119),(1284,3416445),(1285,6420115518126182506542),(1286,9298028306845622304814),(1287,869296444452053116),(1288,2072805),(1289,73148203431966121018425546),(1292,1491118),(1293,1071958428422103210),(1296,1139547611231617208),(1297,15973753047),(1298,106115221569709),(1299,1458315),(1300,8264911540831501680686),(1301,127005875364010),(1303,34156139369260888915304480),(1304,129758144315567),(1305,596756016009306079611418329248),(1306,1026919682765324456),(1307,1139547611231699122),(1308,136904768422005),(1310,15973753039),(1311,1071983717189550255),(1313,1589814654229102662),(1315,35063091988392191936053318),(1318,31435871735624143372337174),(1319,123708011634841),(1320,1035945575462789254),(1321,1044962120432017583),(1322,15503966383),(1323,103367400792108542938767439),(1325,1573038),(1327,122607291908235),(1328,783706608773414958),(1329,1035923583082487942),(1332,1071962826468614313),(1333,12282405034),(1334,16711983288),(1335,101167351906451),(1336,101167351931027),(1337,1085498366644265136),(1339,1117015863091470423),(1340,15033876576),(1342,9335169526511208620205),(1343,3383659),(1344,3088747),(1345,15772000410),(1346,1116994424628682904),(1347,968374537145409671),(1348,3449203),(1349,8265127721861362417808),(1350,3383667),(1352,34156139382775536759210026),(1354,299616552599090951114170499154),(1356,12416622746),(1358,130853696299181),(1360,13872496542212319518776),(1362,1135043453391888414),(1365,36574286205938771480215602),(1368,71939572769261121202372742),(1369,73148535482366097423524041),(1370,579423041886100374585972310154),(1374,14020088509751603503133),(1375,1058472920455176331),(1377,9039913523944877555868),(1379,133603012305062),(1380,13825605679),(1381,1008885487811026975),(1383,999920078253867155),(1384,3481963),(1385,1071987015187538090),(1386,130853629149353),(1389,106115154444457),(1392,122060489121946),(1393,2028463814962558657141726528421898),(1394,136902151168176),(1395,71939646493174924548374592),(1397,9150449786876590481433),(1399,13577366650333239574576),(1401,873796744135131270),(1402,136905573728345),(1403,999917328870465671),(1405,9187505488733838868674),(1406,8191327264455261339783),(1407,614091106047893552814687387848),(1408,616567287988934789903635005634),(1409,8412728726839155589314),(1410,113811198918822),(1412,76171514204260216671240372),(1413,104576031414278396255133725),(1414,9150449853405299318936),(1415,1562812850090164274),(1418,9002983991055238496320),(1421,75264635363109006095352008),(1422,1121515066820534441),(1423,69519986937908557633470598),(1424,8486326530506415587462),(1425,8855306449626147848336),(1426,139103993299117),(1427,139104932823221),(1429,133602945056918),(1432,133053122248874),(1433,1094503914349478027),(1436,3023201),(1437,16308953242),(1438,8966117539351138853014),(1439,125908511481958),(1440,8966135555399117086874),(1441,1058466322915647686),(1443,1121530462063894697),(1444,136905573990569),(1445,247603725590029681966163705866),(1446,999919527894032538),(1447,133605831098551),(1450,515043509127709528072547041414),(1451,1071983718934585510),(1452,70730351792736862400528588),(1453,100616455241875),(1454,118209782268051),(1455,13356005721448725102666),(1456,874060931337305936670510252112),(1457,255044967790932805512935505942),(1458,106115221397657),(1459,12282405018),(1460,32342381650910976496230442),(1461,16443154602),(1462,299615645461932312132019552281),(1463,71938761022394351640363025),(1465,113811198918825),(1466,29319845736440270149648410),(1467,1121523315305275561),(1468,134156727894199),(1469,13577312604388663763017),(1470,13624492171),(1471,123709353738286),(1472,69521425950599287017750662),(1473,29319698112943136233275424),(1474,783705505301643295),(1476,8781695141208057634985),(1478,1094498968963571890),(1479,13577312604388730871887),(1481,134156727763127),(1482,12987052816778924392473),(1483,16308953258),(1484,133602944966795),(1485,1035925232752582790),(1486,1094498968963571893),(1488,106115154313369),(1489,9298276039463033012434),(1490,36574286156395326617550880),(1492,1040432681274695830),(1493,1067475172176052429),(1495,589328374629706489465985630342),(1496,136905506832565),(1499,15772401871),(1503,3514711),(1505,95667175940142),(1506,1044962122311327951),(1509,139104597401773),(1511,12987016787981905403921),(1515,8265136760399987286172),(1517,132504104665257),(1518,569519521424225367597751271618),(1519,1121523865061089449),(1520,13577312604388260962352),(1521,616567892894588977933727752392),(1522,1612398074985767010),(1523,1026942225639629000),(1524,8486331036855090659496),(1525,8966117537701804040339),(1528,29319808793404826892607514),(1529,123151745409071),(1530,15973703887),(1533,614090803816416130059611087046),(1534,1040455773166624934),(1535,8744783628215627874498),(1536,15973671119),(1539,34155991763778151360233489),(1540,12618090910408166268950),(1541,12618090910408166268998),(1542,1094481372414820486),(1543,67103352950441142543122578),(1545,69823878766432928203858114),(1546,8818512056613516525702),(1547,1139547609419415733),(1548,981870491076845706),(1549,139104530170037),(1550,139104596926637),(1551,9335151502766045298844),(1553,34156139337730741036646417),(1554,15369437304),(1555,128106058154153),(1556,139104060088499),(1557,132504104665261),(1558,1049460773398061206),(1562,1139547611231699127),(1564,13577312602188029493265),(1565,123158188392481),(1567,16107618416),(1570,8412584591307564245127),(1571,564559297937638673671957897362),(1572,15772377295),(1573,98967590600734),(1574,100067639132328),(1575,299616249703458678613349761050),(1576,1139547061408850093),(1577,71938244396500786684706950),(1578,1139547061408858292),(1579,72241435275770306198257839),(1582,5111781309108619257439356522528798),(1584,1085464278964977830),(1586,864790096045736000),(1588,7084360468456138932288),(1590,287236849347498364010905354266),(1591,36574286124867380446691360),(1593,71939609680763667063554182),(1594,8486466149785069477952),(1595,16376553619),(1596,1071958427885191337),(1597,1860043827621675046),(1598,9335151511013455913098),(1599,11745468570),(1600,1071958427952341161),(1601,12416622762),(1603,101716571013289),(1604,1080977166776803345),(1606,58639654561363699512197254),(1607,34156139337730740969537553),(1608,9003105614084372316335),(1610,74961998034795331998515350),(1612,36574175471427282584936465),(1613,1080994218401956011),(1614,70730351788228314701971594),(1615,9187505475537685807239),(1616,12986944725439192760337),(1618,129204361552007),(1619,1058473471284658342),(1622,16175194339),(1623,623989790068521253647527706780),(1624,8486321992267675230262),(1626,1139544862251368620),(1627,9335151511559252312235),(1631,12953321625),(1632,1085466478122491934),(1634,139104932954293),(1635,100065357152390),(1636,119859653820506),(1637,1135028616763613340),(1638,11946614931),(1641,1121502421899878560),(1643,9187577558973266985127),(1647,113261375782942),(1648,6789226075725338370219),(1649,9039990064794825138206),(1650,16443154571),(1651,1040454121751437451),(1652,1067475718978773158),(1653,12987016787981905813536),(1654,13577348635934797389872),(1655,134705611301043),(1659,136902151110825),(1661,981843547941068830),(1664,1071983720075223209),(1665,139104530219189),(1666,16308920494),(1667,75264229494205887253414082),(1668,15503966390),(1669,869295345141883040),(1671,64684283645935392755212434),(1672,576949579732942313738684973250),(1673,1094503367748239538),(1674,106115221545133),(1675,15772401839),(1678,34760233285634986286137366),(1679,130857521504425),(1681,9187532497135450030186),(1682,8560298174177856389209),(1683,589330189235921020824535269543),(1684,873794545313308806),(1685,927841588460568607),(1686,106115154485424),(1687,9298086833846011830353),(1688,589328374592826512667405811880),(1691,16175055023),(1692,8781708650907428405454),(1694,7121276478999942758446),(1695,132507124932784),(1700,75264635363083714307678375),(1701,1094498966211616915),(1703,279805582297415733729370046486),(1704,7121168354119737008158),(1705,9298276032309361516649),(1706,15101190319),(1709,1237139),(1711,8781677105915740168367),(1712,69520060747404500412448832),(1713,1116991675178483832),(1714,7121276479000144109688),(1715,309519165923789311318398599185),(1716,12765628834200420999194),(1717,13355924648408021327914),(1718,15237492543926395592746),(1719,36574286124867378299011097),(1723,9039904513996642492566),(1725,1085469226834452649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x296c0e0809d0115 0x4e43b1831f0432 0xf40248119026a 0x20d406881048117) (w 0x1d8c253887b0976 0x154c0c6811f0a0a 0x1bf409e808b10a2 0x17cc1c383930d4e)) (q (w 0x22140cc86e70dca 0x2e5c316883f1106 0xbe417a826f0142 0x15ac024803d0162) (w 0x61a045c133067e 0x2b9409a80a18102 0x13ac5298a5b063e 0x22c2f586e7070a))) (q (q (w 0x124441856b0266 0x22e17c82f5007a 0x221c09b83a118d9 0x2214044807910f2) (w 0x17ac1c386a70dfa 0x139c37386e5071a 0x27a42a5887d050a 0x146c045887f0a6e)) (q (w 0x2e5c44580491106 0x42c17a826b007a 0x22e41f809905f2 0x854572823114b5) (w 0x17cc2c4813d0e12 0x4ce38282f5071a 0x79c52f831d14b5 0x157409e87950242)))) (q (q (q (w 0xd2425a86410c76 0x20fc17c82f50266 0x1b9c38186c10e0a 0x197c5c788788273) (w 0x1fa452d871d0462 0x4dc0f3868d063a 0x18ec31a813d1112 0xf402488830c82)) (q (w 0x175c310826b1116 0x21e438e8b8e831b 0x1a34118865f0fd2 0x18dc572813714b6) (w 0x17cc444813d042a 0x21fc0c683490bde 0x220c37385d70272 0xf45cb888b0092))) (q (q (w 0x20fc04c82f504d6 0x188438186c10d4e 0x4e6442808b0e0a 0x143410a861f0c8d) (w 0x315c385823119c6 0xbe4024887314b6 0x2b920c6c83f0132 0x21f40c6831f0142)) (q (w 0x13ac43d86c70eaa 0xbd4441833f09b6 0xf45cb888b107e 0x1c1438182f90216) (w 0x6c2b584b30116 0x2b8a050c8510092 0x11c204851f0a4e 0x180430185730ade))))) (q (q (q (q (w 0x1c7456889df16f6 0x4dc34687e90fd6 0x18ec31a8889110e 0x6c0508349078a) (w 0x12444088751106 0x26417a826b1116 0x1c0c36086a7107e 0x221404587050c42)) (q (w 0x214401e8b970292 0x22200dc1390966 0x1644002887914a2 0x2c04443887d0242) (w 0xf4c31a83d910f6 0x21fc1cc84d709ce 0x220c09c84b30036 0xf45cb888b05f2))) (q (q (w 0x1c14310883f0132 0x124a00dc8850116 0x2efc222887906a6 0xb43f5887b0112) (w 0xac434680bf01b2 0x18d41ec80b7026e 0x12444183d30c82 0x1b9a050c88b007a)) (q (w 0x22209cc38d0716 0x1ac40a418d86b6 0x85c3ea8ae50122 0x4f443f8b8f042a) (w 0x17cc1c981331112 0x188437385d70bde 0x1d8c05083490272 0x131c43e82f90232)))) (q (q (q (w 0x1c1435388850036 0x220c5cb82f504d6 0x1c0c360883f0132 0x1ae024803d0116) (w 0x111452b87430d1d 0x1ac2598afb10f6 0x28404c888b1106 0x20fc17c81190ec6)) (q (w 0x221400d84c710fa 0x22c38287030d4e 0xf45cb82f504d6 0x1114587850080d7) (w 0xc9c0c6887b072e 0xd2409c806b10f2 0x46443e87630142 0x220c442801b098e))) (q (q (w 0xf45cb888b0092 0xbe408582f504d6 0x1a9c382883f0132 0x6e04587030d82) (w 0xd9c0448b5717fd 0x214408c8763038e 0x140427e83970a3e 0x111434787eb087a)) (q (w 0x159443f887b10fa 0x196c38585610ace 0x264085803d1106 0x204647881480d7) (w 0xc7c5728889029e 0x294c52d886f01ea 0x12cc1cc838510fe 0x220c1a485eb0dce)))))) (q (q (q (q (q (w 0xdb2050c03d0092 0xac42e8802d093a 0x12f42f68b77037a 0xcfc3208635027a) (w 0x188400d806b0142 0x1c0c38286a70d82 0x222c13580990116 0x2e5c17a82f9107e)) (q (w 0x6e01e80491106 0x372035c1e70459 0x2142045c4d709d2 0x21fc001852b13d6) (w 0x9ec13784848007 0x6c5cb84048143 0x1243718b6b007a 0x335c07a8a5a8267))) (q (q (w 0x312a0c6c1c1038e 0x296c07a8035184e 0x1b640c682ad04de 0x14fa0ccc03d0092) (w 0x664515822d018e 0x1240c682ad04de 0x4cc1c786d9007a 0x6666608c60831b)) (q (w 0x1ae1c7806b0bf1 0xd403585ed1895 0x9bc09986d90332 0xd601e8049055a) (w 0xac401a808b0005 0x6c447803d0092 0x221a01ac18d0ec6 0x28c157862300ae)))) (q (q (q (w 0x222426b84e901ba 0x12452d87730006 0x1b6400d888f007a 0x4cc01a818d0ec6) (w 0x1d2c31f868080af 0x3282035c39909c2 0x277c035887f02ba 0x4dc43c85b90f7e)) (q (w 0x2054660807b0b2e 0x11413d826f027a 0xf40248883055e 0x21cc32984b30132) (w 0x194c013404581ea 0x1ae08c807c804f 0x2144295803f0849 0x223c43f802700d6))) (q (q (w 0x221402286530036 0x1b640248d490386 0x1d8c0d781e100ae 0xf409985d7031a) (w 0x2214022808b006a 0x78402b8d490386 0x6343b18035035e 0x12409985d70db2)) (q (w 0x1f942dc4035807a 0x1b945b58026807f 0x8d2022c049006a 0x7041168087013a) (w 0x2e5c2424057807a 0x1b942fc8b6b0682 0xf4024865d0dce 0x339c2fc406b8036))))) (q (q (q (q (w 0x1c2c17a80a10682 0x1ac02b87630036 0x1b9c01e8035008a 0xd43728049006a) (w 0x16c01e40458092 0x26a40524057808a 0x11dc3468d110fd2 0x175c3538485026e)) (q (w 0x1b9c372888510f2 0x1c2432e865f0cb2 0xab4445826b00ae 0x1140d181b5158e) (w 0x26400d803d0092 0x79c5724045806a 0xf40228a5b028e 0x293c0014057806a))) (q (q (w 0xb4252876301ba 0x296c00d888f007a 0x1114280405b808a 0x36421e887d10f6) (w 0x1d8c3f583970a1a 0x12f43d8868d0c36 0x42c02d85d50b26 0x222c15886a705f2)) (q (w 0xc7410a826b158e 0x2841a085f9010e 0x6c0658049055a 0x3d401a803d028e) (w 0x1c2c02b804514b6 0xc2b08ac880b7 0x2e5c4c581c70ec6 0x29ac625831d04b2)))) (q (q (q (w 0x124441805b0e16 0xf4437801b111e 0x15c0228a5b01ea 0xd041fa8ac88007) (w 0xc7451282590142 0x15c0018a6b1896 0x296c43780cb028e 0xf40248035008a)) (q (w 0x9e404240038036 0xf402480030037 0x9e402480848007 0x196430f4035807a) (w 0x15e311862e808b 0x9e07a802714b5 0x9c02dca6b0079 0x22342ec888900d7))) (q (q (w 0x11b40ea407d8006 0x3152042c6230fa6 0xc74043c109042a 0x20044ce8085111e) (w 0x1fa4546871d0fde 0x221c09b868d1556 0x124440886b10ea 0x2e5c4458003111a)) (q (w 0xbd4135805b007a 0x21603e806b1112 0x41c04ec6571591 0x19c443d82b101aa) (w 0x19ac3ec8765133a 0x4f4437862103b6 0x2046238c55063e 0x220c18e8c51046e))))))) (q (q (q (q (q (q (w 0x264001888d0092 0x16c01e8b97006a 0x1f4035888905ea 0x1862051c873010a) (w 0x274052c64b042a 0x220c0408c4710de 0xc7401a8099007a 0x2e5c2d981490092)) (q (w 0x1ac17a805b007a 0x16e0518873010a 0x1a2042c0490639 0xf4441807b0cb2) (w 0x1cec0d8406994b6 0x16e417486250046 0xb0416289a90c5e 0x1a3455587e9062a))) (q (q (w 0xc1c0348887026e 0xbd4135805b0626 0x21ac03e806b1112 0xc44682991102) (w 0x8e01e8b971116 0x263a02dca2b0079 0x21e436882371aa2 0x196c25f831d063e)) (q (w 0x17442ea88350bae 0x36401680d110f6 0x223402481c70562 0xf401188850006) (w 0x188c62a888e80d7 0x21452d407b8c42 0x21ec5e2887880fb 0x19ac22283a10bae)))) (q (q (q (w 0x279438e84fd09fe 0x148c3e988011012 0x1f411b8087111e 0x47c428887d00f6) (w 0x296c03587630232 0xbe4137810b00b6 0xd4001888d05ea 0x221c01188851116)) (q (w 0x198c01e8b97097a 0x66413782ac8147 0x12407a8a5b0386 0x1443b140cb807a) (w 0x195401a861f00d6 0x28c17c805b14b6 0x8c44280cb1112 0x34408380b280d7))) (q (q (w 0x21fa059c03d0092 0x103420b88790ac2 0x8dc04088150cda 0x188403e803d1106) (w 0x296c32a87b10e16 0x1fa438e82f900b6 0x222c03585930d1a 0xbd4135803d172e)) (q (w 0x221406588890146 0x2cc158407d8046 0x1fbc03e8763038e 0x1ac2c9868d151a) (w 0x28c32a82f504d6 0x8c44280cb1112 0xd4001888d0092 0x8e01e8b971116))))) (q (q (q (q (w 0x21f443f8c4f10f5 0x329c282857b094a 0x187c0a4870b0562 0x53c085888d0092) (w 0x1c0c09a80e70a36 0x8c55282f90d4e 0xc01e8b971116 0x4f40ed81e7013a)) (q (w 0x21c18f886f18a2 0x220c18e8c470102 0x9bc01a80990092 0x222c0118aa505ea) (w 0x198c01e8003172e 0x21f4222857880d7 0x1d8c5c0811f10f6 0x8b428d81c10552))) (q (q (w 0x21c381810f10f2 0x1a9c01a87090cbe 0x22342ec866304de 0xbd40348137110e) (w 0x1ac52d805b110a 0x222c0118aa505f2 0xd6001803d172e 0x1a401a80870461)) (q (w 0x9bc331806b14b6 0x222c0118aa505ea 0xe01e8003172e 0x9bc00180271111) (w 0x1d8a001c03d05ea 0xab4157802b014e 0xf4024804f05e2 0x9e17b80238006)))) (q (q (q (w 0xc7410680810885 0xd61158a5b01ea 0x16e32b807110f1 0x2641378c4710de) (w 0xc74040881504f2 0xf444180270092 0x221432d8ac880d3 0x7bc4478aa50172)) (q (w 0x311c43788891116 0x3d413c809904de 0x12418e88830102 0x9ec44680690006) (w 0x1a4084803d004e 0x3d401e826f04f6 0x9c024831d041a 0x153c0a140698006))) (q (q (w 0x37426b8afb030e 0x1ae07e80050096 0x2ec035805b03fd 0x1b8c23e80fd080a) (w 0x20540f380690dce 0x311c040826710de 0x3d418e831f041a 0x264137827b0046)) (q (w 0x9c01a82b104f2 0x12401e88830006 0xe5c28c887c80b7 0x124c303843b088a) (w 0x1efc3dc8bbf0f8e 0x7b41a985d70b6e 0x364012813710f6 0x4f4443888510f2)))))) (q (q (q (q (q (w 0x89c32e865f1a52 0x16c52d81f303f6 0x26401a82b1017e 0x9c13d82791116) (w 0x12444187090046 0xd600181ef007a 0x7041568d1f0279 0x1a613c82f680b7)) (q (w 0x124441805b0ec6 0x7e40f98035007a 0x16e011800314b6 0x8e01180690079) (w 0x146c2bb84b30221 0x223c382870b0dce 0x277c30186210c46 0x1243f487eb15a2))) (q (q (w 0x1a601a800303de 0x1240348a390d19 0x222400181fb110e 0xb1c0438c5c80d3) (w 0x5b4034888d0bb2 0x31c1278889102a 0x8cc135826f027a 0x8c3b181c1055a)) (q (w 0x16c4eb8885026e 0x1244418043106a 0x7cc4398035007a 0x7ec25e888b03f2) (w 0x8ca011c00314b6 0x35c1574043836a 0x1a60e182ac80b7 0xabc0e180211a25)))) (q (q (q (w 0x7ec011827b158e 0xf40248a5b03f2 0x2a0c3e840238006 0x124441813d03e6) (w 0x9c00182f10046 0x311c061406b807a 0x8c01a80491106 0x1ac0dd809904de)) (q (w 0xf401382790ec6 0x216042802280fb 0x21f43f789f9025d 0x222c552808f0166) (w 0x52441a81a103fe 0x1c443c86cd04f6 0x36443d859b0006 0x3d4444807d10de))) (q (q (w 0x220c0118081102a 0x79c01a802d0ba6 0x12415880bf010a 0x9e43b1806b0376) (w 0x1f32047c03d004e 0x1e2462a887f0c42 0x1b340388879011e 0x9bc13d80f51112)) (q (w 0xc03e81ff10de 0x20440a82370342 0x166c41a88830046 0xf401382790ec6) (w 0x3022047c06b010a 0x31243d1887d13f2 0x1c443f88790aae 0x1c2c259814f0afa))))) (q (q (q (q (w 0x23c4468147063e 0xac405f80d910f6 0x3d444480350092 0x1d8c0dd827b1116) (w 0x1f40ff886f04f2 0x1ac0f381a10006 0x8c0428081102a 0x1ae01e8883004e)) (q (w 0x3d4444803516dd 0xc03580530046 0x6404a407187fe 0xf41fc808906e2) (w 0x440028023006a 0x1ac02981f503fa 0x1c440a83ff0006 0xac40de813c80fb))) (q (q (w 0x354418f4085855e 0x8c07a88890092 0xc7c0be80dc811f 0x23c43c807d010a) (w 0x1244418071102a 0x340028023007a 0x1c6001806b03ea 0xf402480190639)) (q (w 0xc03581fd0046 0x222c21d8b4e8033 0x1f601e8c09091e 0x22144ce8783026d) (w 0x164c03e80bf010a 0x27e453f87650c06 0x188c57787d50fb2 0x7d40f7803d0092)))) (q (q (q (w 0x8f403881fd110e 0x21bc2448019102a 0x8c07a888903f2 0x4401a85a910fa) (w 0x1ac027888300a6 0x9bc08440198006 0x6444782f704f6 0x13c0fa81fd007a)) (q (w 0x3d4001806b0d9a 0x6f463940198046 0x176409b89ca80fb 0xd443c807d110a) (w 0x12f4441813d00e2 0x9ec444826f00f6 0x122401381fd110e 0x3d4035800503ea))) (q (q (w 0x1b3401e80030046 0x64338831e80e3 0x7e4011804900e2 0x300200cc00300d6) (w 0x1c600c887b006a 0x1f601e827b004d 0x266011804900b1 0x7bc2ec81371521)) (q (w 0x221c01180f51112 0x23c001806b03fa 0x27603e807110f2 0x175c490844719f5) (w 0x173c1a584a50946 0xac404e88850baa 0x9bc09e807b0132 0x222401a80491106)))))))) (q (q (q (q (q (q (q (w 0x14c0fa802301ea 0x6443d86cd110e 0x1c443c808f007a 0x1ac0fe807d097a) (w 0x37200cc0270006 0x51c15880fd0936 0xc7c09e81e703b6 0x223438582f715ca)) (q (w 0x340fa804f0032 0xd4011806b000a 0x220c024803d0006 0x6622081468007) (w 0x101437340238be2 0x196c51e40278dc6 0x320c63c83c0806b 0xb3c16c83c08093))) (q (q (w 0x197430581fe80d7 0x14c35f40718422 0x4c41b407b809e 0x21240048849001e) (w 0x3c00487ac80fb 0xac2047c95d0026 0x20fa04cc2d7036a 0x240c9409d83e6)) (q (w 0xf0438840a38026 0x2f2059c2d505a2 0x24a4009800f0012 0x30e33b86e28173) (w 0x1c02063c2710559 0x1082061c31d0186 0x6b4009800f0012 0x16c4361843e8197)))) (q (q (q (w 0xc7412d8bdb0186 0x41e35a86e28187 0xb9431e85af087d 0x143a088c0c305be) (w 0x30c17282d505be 0x2b22061c111037e 0x24452411182ee 0x209a099c00f0026)) (q (w 0x5a09bc15702b6 0x25340994017801e 0x57600987148267 0x115c5a681150a25) (w 0xe3c4bd416d8ac6 0xe2c4bd418d870e 0xedc68841998706 0x1a7c2df80a9032a))) (q (q (w 0x1204449806312f6 0x1afc0c6834917ce 0x144c5a68ae102da 0x2b520d8c4570ac6) (w 0x34c0c941b383f6 0x33340c840cf819e 0xab4157802b19ca 0xa0dbc28f0526)) (q (w 0xc3c00141cb8612 0x16c42d686e083ab 0x4f426282ac83af 0xc7468a824d0172) (w 0x94c19041ed9252 0xa8c11741f18306 0x80e0f9824705ea 0x7b416882cb0172))))) (q (q (q (q (w 0x75423c88f7117a 0x2e8a0f6c7090396 0x81e1998331067a 0x12aa105c1f5172d) (w 0x96419040a98152 0x8660d38b0c8427 0x21ea10ec1c319d1 0x1b645f882300da)) (q (w 0x87e2e78d1f1371 0x2b3a110c1f905e9 0x14742b8422388ba 0x8fe1db80208473) (w 0x906352889d07d1 0x8e212dc17b063d 0x94c04f4239882e 0x9b66938232813f))) (q (q (w 0x1c0a138c6590465 0xe642c742758d6a 0x163c2a483988507 0x12f42e842898b1a) (w 0x85430d428b994e 0xa3c4c54291841a 0xa4c380429799ae 0x9d41c787208537)) (q (w 0x2e22083ca21020e 0x9cc4be41eb83d6 0xa863618cb4853b 0xade36086091425) (w 0x242a15ec1f30279 0x3c64642c18396 0x4f40d680130012 0xb1e1248a9c858b)))) (q (q (q (w 0x186a16dc21105f1 0x2a2449942f38c72 0x13f425987990dca 0xbf6086844516ea) (w 0x20aa179c1f705e5 0xbfe64488210812 0x401e830d11e1 0xc7410682f8807b)) (q (w 0xc16672800e8603 0x15bc20b84b912e5 0x4d417b43118ae2 0x11ec1c784ec862b) (w 0x21c218bc6e50dc6 0xd3c41d431b881e 0x2bac41e43358572 0x93c02142b98572))) (q (q (w 0x6b400780a28087 0x4c00781208147 0xd3e63d87a2869b 0x97612e82630fe9) (w 0xb12131c3b90c35 0x98a16bc2d7059a 0x1c02131c70903fa 0xb5c15741b7836e)) (q (w 0xd462a682f485af 0x7fa0aec96102b9 0xb6c28b80530c1e 0x1c0c17b87050eda) (w 0x14e26385410236 0xab211dc23b17c1 0x2400783558322 0xd1c2a989f486af)))))) (q (q (q (q (q (w 0x1d405e4347868a 0xd6e59c8cea817b 0x14744a3423b8476 0x1474412436192ea) (w 0xd3417d43679062 0x179c373436d8146 0x904513819686e3 0xbe21bac27b016a)) (q (w 0x4f45f4437783ea 0x14003812086fb 0xe1e09e82f686ff 0x5a1b6c7f506d9) (w 0x1fd200bc0090026 0x1fd41ab4391851e 0xd560ca835486af 0x205a16bc27b05ad))) (q (q (w 0xf7a139c2cd04e6 0x100c0c942cd84f2 0x1b921c9c2f5144e 0x1c243a943a58142) (w 0xeae6148c548753 0x24b216bc7b305ad 0x1e1a1d7c92b0c46 0xede00780090026)) (q (w 0x3c00480130ef1 0x25bc28e89448773 0xf160aa88588787 0x44e08983a70a01) (w 0x226a1d3c9130de9 0x83405143c78232 0x42413087f48793 0x1d443e42619422)))) (q (q (q (w 0x5540af88128797 0xdb42b188a0879f 0x6b4009835687b3 0x68c0d3826686af) (w 0xf3c0b4881487bf 0x24b411e882082d3 0xf3e07a801e847b 0x17ea1f0c1d5003d)) (q (w 0xf9652d8cbf02fa 0xf043848d3906d9 0xea469c80a287cf 0x6421d4c3c10e12) (w 0xabc1568403019a 0xfbe0be8aca87db 0x1c1438083b11585 0x5f413382150522))) (q (q (w 0x1594384831f063a 0x69c35e8cb48763 0x296c2b2812887fb 0x9ac17e412987ca) (w 0x2e5c17a8087119e 0x75443788551182 0xec410683df029e 0x99c10a87050a36)) (q (w 0xc7c0be8129063a 0xb4c1f2856516ca 0x5f40368a5b1432 0x28641698567063e) (w 0x1c9a094c3e514b6 0x9ac3bf875505fa 0x29c41c9810d0a3e 0x22ec43788551182))))) (q (q (q (q (w 0x5a42b2856703aa 0xb4c5b2812909e6 0x1b41f28a5b1432 0xf942b3812909e6) (w 0xfbc18f406d94b6 0x296c50c82d310fe 0xf3a036c06d1186 0x296c036812983aa)) (q (w 0x5840ad883c80db 0x3c00488a282d3 0x257c1dc40138026 0x4e4a1801285fb) (w 0xec6508813d0195 0x25e200bc829002d 0x219a1dcc84f0996 0x99417e43e58a56))) (q (q (w 0xf944bc426584b2 0x57c0b7883487cb 0x20540ad881087df 0xb444f143ef87de) (w 0x50424180ba8803 0x29c59d440d8276 0x9ec05a82af01ba 0x10460d386ba881f)) (q (w 0x2d0a20ac08117d1 0xbc5c0441987fe 0x2ca211c2b10962 0x12ba212c2cb0fea) (w 0xf5c2a8443397f6 0x10f61a184f4886f 0x107e0d1841f136d 0x1692059c2cb0165)))) (q (q (q (w 0x2cac16a86830b92 0x65a220c27b055e 0x10ca221c0d701b2 0x1b12219c363167e) (w 0x1cb41078ab3047e 0x2cfc5e28bfb135a 0x83e4dc85b306c6 0xdf211fc5b30865)) (q (w 0xd8e16a8a6d0576 0x2c22219c26f0b3d 0x642fc8341071e 0x111e16a8be904de) (w 0x4f40dc899d12b5 0x112613782fd1ac6 0x8e16881a30045 0x11663fa80091641))) (q (q (w 0x117609a850706fd 0x3c0d6800902c5 0x58e60e8cb4801f 0x12ac258838509e9) (w 0xab402c8be8835b 0x1b246bb845e80b3 0xb4405a819288cf 0x2d3c05183310486)) (q (w 0x19843d98611053a 0x9ec17b804f1422 0x11740c94243972e 0x1c0a14ec7050642) (w 0x105222ec467022a 0x76c09e441584be 0x284418e82af0562 0x1166168845888d3))))))) (q (q (q (q (q (q (w 0x83410880af0539 0x82c5cb8b4f05ee 0x854133429d84f6 0x11b60178a6288d7) (w 0x1c2c21985c90e21 0x11be0bf827b158e 0x6f60de81e70b9d 0x1e1c3d6852b0fa5)) (q (w 0x11de49187790ee2 0x2921dbc863076d 0xd52052c31d03ee 0x30ac1be41f783fa) (w 0x3f4234437d9422 0x120e169831f028e 0x1216409841710c9 0xb54103819d0849))) (q (q (w 0x35ba212c44b05a2 0x121e03e8d630372 0x19a245c3d109f5 0x15840f64067842e) (w 0x18e2b1806283db 0xdda0d8c5ad0361 0x97c13243778232 0x126e4ad876a84cb)) (q (w 0xc1224ec65d13ad 0x30c20843058b62 0x12636580488947 0x8ca252c65d147d) (w 0x30c01144b78e12 0x2561c180948047 0x2d2a079c1d501e5 0x62c10243838316)))) (q (q (q (w 0x59e0b385a08317 0x62098c16f0261 0x159c11f401985aa 0x39e07382f882df) (w 0xa5a102c1a30859 0x159c107423f94da 0xa5e16584c4841f 0x186417a85af0fe9)) (q (w 0xd0421a442d94d6 0xedc3118abc886b 0x23c17e88b30372 0x6260c481f68987) (w 0x118423a83431569 0x84405141f7993a 0xf7e1ef8d2c8687 0xc7a262c20d03fd))) (q (q (w 0x116423444c98596 0x16d434544599422 0x2a343b28c0b0da2 0x1114400880713f2) (w 0x1ecc059840e899b 0x98456d440f84f6 0xbe417b83430422 0x33b2130cc551422)) (q (w 0x4640ca44d18e3a 0x138617c82f5107e 0x660d181e70031 0x18dc1a1813d05e9) (w 0x138e5088c55010e 0x9ec5cb820d0165 0x13a623781ce89cf 0x2e5c190820d0761))))) (q (q (q (q (w 0x174446444eb8992 0x9ac06e862f005a 0xab4158877b04f2 0x234446586a90c46) (w 0x79c46788cd003e 0x8dc1268a0d03b6 0xc7425e82d10346 0x2672276c2d103aa)) (q (w 0x22f2277cced131a 0x19bc460834b0832 0x1c7409784911872 0x26743f787f713f2) (w 0x21bc25f85d90182 0x1dec0bf88391192 0x234445f88190d52 0x97c46788cd003e))) (q (q (w 0x75411b824d141a 0x9c2097c4ed0346 0x4bc18e425f836a 0x121c099412f85a2) (w 0x133220cc2b504e3 0x57400984c30972 0x91c24d88a10372 0x91c09e826f129a)) (q (w 0x124667082f4890f 0x105c02f4487890e 0x25cc4b6882f0622 0x17e4ab893d12f2) (w 0x8dc129885f090e 0xaba188c319029e 0x338400d82ad1a1e 0x1e9c3b28449090f)))) (q (q (q (w 0x256a24dc8430ade 0x25944b0895f00ae 0x15e135813d02f2 0x8dc24d83c3090e) (w 0x188c35484ee8787 0x25544a98951129e 0x8dc42183c312b2 0x25b46b3882e8787)) (q (w 0xf0c4ab897912e6 0x94c18881751086 0x53c11b82470632 0x217c1bc84188623) (w 0x259a1e1c2d3029e 0xdec2ba89690d52 0x1f21bdcc6f105a 0x4c60dc82fd0262))) (q (q (w 0x1b5c6a986a91009 0x105c3d3899b0eca 0xdec1b383610aae 0x11142ca8a9486c3) (w 0x25444a789410d52 0x2564498895512a6 0x14742fa436186c2 0x21344a484450182)) (q (w 0x255c49e8979111a 0xf0c0bb836112ee 0xc7415a82d31086 0x4bc0a783111a5a) (w 0x2572188c1d5003e 0xbdc02bc13d00ae 0x91c11b81870236 0x34423b436184a6)))))) (q (q (q (q (q (w 0xbdc15581f9023a 0x130c224829714d6 0x1e943d38a090eca 0xd9e5b2831d048e) (w 0x14ac4ba85571061 0xd9c2b78573090a 0xd9e5b2831d04a6 0x1764295841703bd)) (q (w 0x24d442e88230c46 0x24ec49f8939126e 0xc7412983670972 0x34415541df96ca) (w 0xbd414b811d1452 0x2534099813d05ee 0x7c18e824703be 0xc44097814f06c2))) (q (q (w 0x77e0ea801f063a 0xf94611817514ed 0x25b4417805f0c46 0x255c49e897912e6) (w 0xc7411b825303be 0x17e0ea801f029e 0x7cc09888290145 0x61c0efc11b05f2)) (q (w 0x59c1db42ab856a 0xd860dc88b300fa 0xb4c16582b506f2 0xc6416582ab02ee) (w 0x7cc17a42ab85a6 0x1654555826b06cf 0x25444a786a91312 0x4cc4ac895512a6)))) (q (q (q (w 0xaae16582b50556 0xaac1bdc3791ac5 0xc4402f82cb0632 0x17e0ea801f025e) (w 0xaae0e1865d1371 0x7c09784bd00be 0x7ec216405f83aa 0x345c02f43118cb2)) (q (w 0x134202fc1d5003e 0x267418e87f7046e 0x1aa40798623097e 0x234c45f88c91072) (w 0x233c46688d11196 0xf9603788308787 0x345411b8057090d 0x7541e180f3063a))) (q (q (w 0x106602f8181025e 0xc7468a813d090d 0xf0c20c80f312c6 0x17c0c0812f03aa) (w 0x29432b87fe8787 0xc42052c81904ce 0xc18e80a51a2a 0x91c12240a581e6)) (q (w 0x2941e144198622 0x60c09781d50292 0xaac40f40a580be 0x60c052817f097a) (w 0x3d409781d500be 0x35941b0813280bf 0x93418f82b50596 0x7c5d08321048e))))) (q (q (q (q (w 0xbf44e7808e814b 0x35844218a0d0832 0x78c6b28237048e 0xc8422682b50596) (w 0x29540a480a5063e 0x75400f805f0626 0x294079831e814b 0x196430c40a580be)) (q (w 0x11443de8144825f 0x17e0ea805f014a 0x3cc102846f17d1 0x29613d877b081e) (w 0x29418f84e70641 0xa5c56340a5803e 0x29436586830e22 0x17c0ea870b04f6))) (q (q (w 0x194c20f8be8814b 0x1694385827b0d06 0x243c02f80a5024a 0xcdc156405f814a) (w 0x18bc3ea826b130e 0x1aa42ca86230cd6 0x232446788cb0bb2 0x75446688d111a6)) (q (w 0x62a052c2370632 0x1b4c0e98047050e 0x16e430086030dee 0x261c53f8a090eca) (w 0x19ac3ea87d70fb2 0x176431185950d52 0x234c46488cf1196 0x75446688c511a2)))) (q (q (q (w 0x3cc18e4145846e 0x5160a281d5003e 0xc7a0c5c1831591 0x7c0e9c86f1156) (w 0x75400f88bd01e6 0x1c420a2c145176e 0x81613d85a50866 0x1ecc05984e90639)) (q (w 0x5160a2827b040a 0x816196833d13b1 0x29ac17a80571ac5 0x1c2c1268237044e) (w 0x15e18e81451a2a 0x1f409984cb139d 0x3594506808f05fa 0xc4c11b82471ac2))) (q (q (w 0xb4416582b50436 0x5dc0ef8824850f 0x9c41b081310a3a 0xc841bc814f0266) (w 0xa1c16882cb056a 0xde4459413181e6 0xa1c16882cb0262 0x3cc143837b01e6)) (q (w 0x51402b82cb05a2 0x8ac535871080af 0x1a0c385827b158e 0x51468b85a500ae) (w 0xc74052831e80af 0x15c169881704f6 0x165401f40a580be 0x6e409e895b0bb2))))))))) (q (q (q (q (q (q (q (q (w 0x358c047815d05fa 0x9ac0528d15036a 0x35415881af04de 0x15c169881704f6) (w 0xcac1f0403f80be 0xac40ed8a63005e 0xf82017c2d301aa 0x345c01783230302)) (q (w 0x17c02b82d3007e 0x7440238382805f 0x11e1cb8054807f 0x2ff40b781e1041d) (w 0x22f202ac65b178a 0x1540ea801f0fda 0x17c017817f097a 0x15e079801e80ab))) (q (q (w 0xaac32e81bd0949 0xbc0bf84bd00aa 0xf04105842480ab 0x11bc06c80d70e22) (w 0x1974220841f0866 0x2960bf870b04f6 0x152098c4570a21 0xc7c02f802f014a)) (q (w 0x1540ea805680ab 0xd22017c02f14aa 0x3d401740558f0a 0x180401f8602805f) (w 0x1fbc4c38a7f0b72 0x2aac36b89cd0d5a 0xbd441c826b097e 0x18841a182b505a6)))) (q (q (q (w 0x16540d08201063a 0x232c0848c55010e 0x233c4628a110866 0xfe46888cd0bb2) (w 0x22fc3938d4f1185 0x11a405f80031156 0x23340a78bb7117a 0x22fc01f8c511a7a)) (q (w 0x754464802f03aa 0xa94087845c807f 0xc74320834305ea 0x42462a80870342) (w 0x15e508843304c2 0x284418c84150bf5 0xfc38580570cae 0xb441d8405f805e))) (q (q (w 0x314402f831d1a5a 0xfe017803f00ae 0x132418f82d109c5 0xfe017803f0642) (w 0x2d3c02fc3310539 0x13c5db85a503fe 0x9ec5cb824305ee 0xfe017803f0e16)) (q (w 0x10441d882cb06f9 0x17c0ff40a58e9a 0x169417b86a5009e 0x294092827b172e) (w 0x29aa01fc02f007e 0xb2202fc087044e 0x34b41688c550686 0x93412f40a5863a))))) (q (q (q (q (w 0x2920a2cc510622 0x514508870b00be 0x17e017803f0292 0x9543298a7d1a61) (w 0x26dc1d840a58e9a 0x16944be822b03e6 0x345c385827b172e 0x284401f80a500be)) (q (w 0x271c5f4403f805e 0x16bc3fa869c80bf 0x2965e587010782 0x22846b184b90265) (w 0x5be4e98cb4828b 0x1dbc1a5839b1705 0x1ab435585d10e32 0xa8c2eb85e30bc2))) (q (q (w 0xbd42048a2f1336 0x230c45e88cf056a 0x22e446688cb0e4e 0x84446888c51122) (w 0x754310831d0402 0x15c62a80870212 0x22bc0bf8433097a 0x20e202bc03f005e)) (q (w 0x75446888c31ade 0x1a9c28d82b505a6 0x7fc63e8705144a 0x2e5c17b804f00e2) (w 0x5fc385805704f6 0x15e0a7802f007e 0xc7c04382d109d5 0x15c038c4c90642)))) (q (q (q (w 0x15e017803f02fe 0x60c01f88af0bf5 0xfc0bf807100ae 0x243c01f8a55005e) (w 0x9e402d403f807e 0x21e0af855680af 0x37400a80a71a51 0x6f60f980a282bf)) (q (w 0x8120e8c2a30465 0x12420efc3390662 0x9f402d4201827a 0x1a7c23e81ac80b7) (w 0x116c5f5827d01ae 0x81601f8a5a835b 0x2daa105c1690005 0x1a0c3888ac70456))) (q (q (w 0x81c13d86cb1922 0x16945b38710841f 0x2caa130c27b1666 0x23da138c27b163e) (w 0x28bc5d289ef07e6 0xe5c1a5820b050f 0x1aa42c08595134a 0x241426585d90c46)) (q (w 0x240c483890d1212 0x345c0018309107a 0xa7601f82050436 0xb26385820f14b5) (w 0xa1a14ec03f053a 0x188c4d283970696 0x176435485810b2a 0x240c4868909120a)))))) (q (q (q (q (q (w 0xa1e68b821b0396 0xa1c188c1cb120d 0x11a143c03f14b6 0x7e408c858100ba) (w 0x242444d890510b2 0xc240aa8903121a 0x29c468b80031876 0xc4414381010ad6)) (q (w 0x11e14e803f14b6 0x16541a5843b148d 0x12bc25585d90d52 0x2434484890501aa) (w 0xc18488f91206 0x12e452d83111a2e 0xa7401f80470966 0x17606a89a2808f))) (q (q (w 0x81c0cb868306a9 0xfc1648046840f 0xa1e47a8d28808f 0x27bc4c383370469) (w 0x2e542ca83a10f46 0x1143b0851f120a 0x47c028885911f6 0x7e4143810b0232)) (q (w 0x3332143c5d90436 0x23d4143889b15e6 0x12c44c38be4850f 0x23e421d85950f46) (w 0x1d5426c8905172a 0x216447d80450a3e 0x42c08c811f00a2 0xa762ec81f905f2)))) (q (q (q (w 0x102411583fb11ed 0x2db4641834b07fe 0x6d415a82ef0f6a 0x9e45ad82af035e) (w 0x1764143829d1136 0xa1e01f820b107a 0x2ac214ec51f1329 0x2162164c8f716fa)) (q (w 0x47408b88fb0eaa 0x240a184c2f70216 0xb22143c03f050e 0x226c6a781f913de) (w 0x2fc06a80cd11f2 0xd3a164c9030436 0x147c482856f0b2a 0x14442c88fb008a))) (q (q (w 0x6bc17c8119023e 0x23e2189c2b103f2 0x226c13c80570612 0x40448182c90626) (w 0x1dc166889a8613 0x17641848286859b 0xbe2143c03f1206 0x9bc0da8c69021e)) (q (w 0x12ac08082af0562 0x132c47c883d01aa 0xa087c4b30972 0x43c143830982aa) (w 0xfc48482cd10b2 0x7e45cb410f8292 0x353c4f7870a850f 0x226c0d688f90182))))) (q (q (q (q (w 0x15ac41e8003050e 0x86e0e589030436 0x86c08082c9055d 0x205a10dc27b0396) (w 0x132c47c883d0202 0xc2410d42878972 0x43c42c827b050e 0xfc10281cb059a)) (q (w 0x11e01f8311008e 0x43e17c81f5070d 0x55442c8117078d 0x9e40c9415590e6) (w 0x21ca0fac2f905ee 0x17441b421b878a 0x7ec13c82fa80bb 0x67c07282ee8593))) (q (q (w 0x77c02e83550336 0x584428405d8912 0x23da072c21b02d6 0x5ae48288fb1ad2) (w 0x11e023803f0581 0x118c1a0847306dd 0x11c69b8204833f 0x67e0cf8b80808f)) (q (w 0x8ba0efc80f0691 0x8163298251036a 0x1c0a074c0e903e9 0xe2408241f5851e) (w 0x984103421b870a 0x98663a88f6845f 0x2442160cd3714b5 0x2b46a5405d80ba)))) (q (q (q (w 0x221c3518878815b 0xc264498550859b 0x6f2188c6830169 0xc4e119823503c6) (w 0x1e52191c1f905f5 0x5ec0a381d91996 0xcde35b8be28657 0x9f613e845b0d49)) (q (w 0x129a01cc0390729 0x19ea19cc331065a 0xca21a7c5ad0b5e 0xca625e81970886) (w 0x303a1aacabf0979 0x1b1457f436181f6 0x185a1b7c3d107b6 0x304a1bcc3d107b6))) (q (q (w 0x1a7219cc97b0672 0xbae3728b4905d6 0x135c04b844f0411 0x11d424086a0812f) (w 0xdf60fe819286f7 0x23521c1cc9f063d 0x10d421b42b98572 0x211c09b887e870f)) (q (w 0x58447d413787de 0x95c40e416190fa 0x20f40a888728737 0x564419415190b2) (w 0x24140b8884a8763 0xf6c449855882e3 0x34da1e1c79d0b3a 0x16ac07043c58abe))))))) (q (q (q (q (q (q (w 0xf1e037881c81c3 0xd042a843e190e6 0xf6c18443ef867e 0x1ff2184c79d0b3a) (w 0xf4414883f387ae 0x15644f8054881f 0x1c42208c42f0b1d 0x1b8220ac1ab0b56)) (q (w 0x15142a481d71a0e 0x188c1d386a28833 0x107e0eb8b1a874f 0x109637085bf0d35) (w 0x332c1c6817b0511 0x157c0eb8be30dc2 0xbfc5b08238871b 0x249c49683af1042))) (q (q (w 0xb9458e8cd285ff 0x120421284a685cb 0x214a216c55f08ea 0x72637381c90cba) (w 0x1c921d8c1530761 0xd7c4e0442f8ca6 0x5c60b88950886b 0x23f4430815310fd)) (q (w 0x87438040e581ca 0xaac1e082b30d2a 0x9cc06a80990386 0x173204cc55f00da) (w 0x16ac2d6889f093e 0x246c2a941538e12 0x8763ce859d07b6 0x1dd2139c33f17ad)))) (q (q (q (w 0x1094256443781b2 0x10460c18410884b 0x2752220c4d513d1 0x264c224cb7904f6) (w 0x113e52a8a5a889b 0x2142228c5550abe 0x5441d8883502ca 0x1c2c107844882a3)) (q (w 0x157c22885a5137e 0x288c2aa41658aaa 0x133c2538bdd0b8e 0x332c0b284751126) (w 0x1e020b2c5550abe 0x9c2107c55f08ea 0x296a1d8cb2b15fa 0x15641ed83d11462))) (q (q (w 0x15540b283c3041e 0x62c03941659996 0x62e2af8a5500e7 0x157c0b2802f0079) (w 0x157c160402f8aaa 0x34dc03941658aaa 0x332c04b8caf02ca 0xbc2aa84d70abe)) (q (w 0x25e34b886c80e7 0x82422d84d7083e 0x15540178ccb08a2 0x10b419b416580e6) (w 0xf2107c4d703ae 0x107c10486970656 0x83c65781650316 0x135c2af8ccb00e6))))) (q (q (q (q (w 0x1fd2017c555005e 0xbe4039c27703e6 0x303a0b2c135062a 0x1dc60640a98152) (w 0xbe403982f68317 0x8640fc804880e7 0x35c06a8683040e 0x70c54382b3158e)) (q (w 0x3564df804984f6 0xe1c06a834f0191 0x314a064c3c50c9e 0x62c103c119022e) (w 0x193c06482570f8a 0x1152064ca5b005e 0x45c0c941c7838e 0x8265cb8b3b009e))) (q (q (w 0x22a2107c3071181 0xfbc2a8834507ae 0x16944498653078a 0x1694449844d0192) (w 0x245d742c18192 0xd141f982510496 0x34dc3e5855f0aa2 0x3242d288930ca6)) (q (w 0x125a064ca5b0582 0xf2c46042c18932 0x32607a80c8860f 0x135c0bd874b0b1d) (w 0x594190432b8abe 0xcde68f85fc82cb 0x62c1a7c117032d 0x35452d438780ee)))) (q (q (q (w 0x17ac1ae81c881ab 0x1540eb86930856 0x15142a484d70832 0x7cc1e040558abe) (w 0x174c0e4c5ed046a 0xe1c32e8369038a 0xebc301435d9762 0x33aa1e1c92f1256)) (q (w 0x2da44a8896b02e2 0xb8456887a30786 0x13f41e0879b13ca 0xbd408581ef03e6) (w 0x2d24372859305ee 0xd7421d86990d26 0x4aa0b8c0550a36 0x19741c381c50392))) (q (q (w 0x29540b884951762 0xda40e285d482e3 0x45c21041c98cba 0x1dc0c582e19386) (w 0x3240b881c90317 0xd3a06ac02f01aa 0x1d416641718232 0xd3e0e382088393)) (q (w 0x3034170c11905c1 0x9ec1608b4e86bb 0x35606a8a5a8583 0x23ec6648049041d) (w 0x2e3c0b0835a8093 0xda40e285d30bae 0x2514311865d0316 0x58411d420f928e)))))) (q (q (q (q (q (w 0x1544a0820f1182 0x25144a386230092 0x354492894b11f6 0x126064802f0a36) (w 0x157c0bd803f00c9 0x71419b85d281ab 0x58632e818b06d2 0x82400f811100c9)) (q (w 0x32406a83ef02c2 0x28620e2c02f0092 0x3541f78161038e 0x7140648049005e) (w 0x4d4500838281ab 0x11940c5815300e6 0x12cc611407394aa 0x24b441082ff047a))) (q (q (w 0x586493892f075e 0x12c13b81110819 0xd7417c878d05ee 0x71600f832505c2) (w 0x5840bb82130705 0x24a443c884102b6 0x22ca0adc325124e 0x84c2048d2315de)) (q (w 0x1e6c38e8ac904ca 0xb7c0f182370392 0x42c26282f882c3 0x444190831f02c2) (w 0x714002815b17e6 0x1cc088c01f0a36 0x1cc183415b80aa 0x12406a815b124a)))) (q (q (q (w 0xf2024c0c9005e 0x1ce2d2818b0622 0xbc03984490079 0x1ce02485a51126) (w 0x26fc06ac4370411 0x157c26b81d70856 0x62a0adc02f00e6 0x1c2c1908661188a)) (q (w 0x135c0eb815b02f6 0xbc06487cb0abe 0x56e02485a500e6 0x58613d8a870411) (w 0x71601789bf14b6 0x5920e4c1350641 0x5960c58465188a 0x15441a281c50222))) (q (q (w 0x32401787cb02b6 0x1cc02485a51126 0x5940b08cc88193 0x3243e58943005e) (w 0xc1c02485a500e6 0x345a024c0c9124a 0x28c2039c0490abe 0x26fa064c3db07a2)) (q (w 0x1a7c13b827f0de2 0x38423a84811726 0x196403980c90aa2 0x122088c04903f6) (w 0x264a0adc55f024a 0x33c27041618222 0x78c17689c9086a 0x27dc18f858f1646))))) (q (q (q (q (w 0x5840bd84110642 0x44402484070856 0x56c01785490abe 0x239418588c6819f) (w 0x8ba067c111019e 0x10ac5f5843702e2 0x5fc20a8449080e 0x157c2a280cf04f6)) (q (w 0x33e0888049005e 0x2e4a0adc1111431 0xe4a0b0c4750902 0x116c52d87b30166) (w 0x9ec0b089d51726 0x444067830902b6 0x1cc4c940b38092 0x187467782f4819f))) (q (q (w 0x10a41de8215041a 0x27dc1908289071a 0x33c0bd832b05ca 0x15142af804900e6) (w 0x75c01780550a92 0x10ac06a80b309ae 0xbc2af84d703ae 0x1a4c20f402f8166)) (q (w 0x1934207405597ba 0x185c03581ce80e7 0xf6c32683f300e6 0x1872039c0c907a2) (w 0x1545f580d906fa 0x18445cb40558762 0xfbc38580550582 0x1cc06483d107b6)))) (q (q (q (w 0xc2401e81610aa2 0x15602480b3005e 0x1ac05a80570311 0x1c2430b861b05e6) (w 0xf6c1e8807300aa 0xc2405981610aa2 0xbe01e8049005e 0x1a92024c39d0e19)) (q (w 0x93c1e340558152 0x7e41bf819280e7 0x116c34b82f505ee 0x32d40b184c08153) (w 0x2cc05480548167 0x25e22d809680ab 0x9dc123824d07b1 0x28440fd82f50462))) (q (q (w 0xde42a940a98e12 0x9343fa40b39236 0xbd41188277019f 0xa6a06aca1103f6) (w 0x152088cd030c1a 0x1b2c69b8a110882 0x13d402a415b8e16 0x1b2c48d815b04e6)) (q (w 0xbc4df870b1a6e 0x340c16e40559432 0x404365831d1a2a 0xc0c02a415b9432) (w 0xbc4df870b02b6 0x2fc41d084f880ab 0x29e408680a9034a 0x63c50c84790006)))))))) (q (q (q (q (q (q (w 0x122402a855f0cea 0x1940a789bf005e 0x11e42d1800280ab 0x26fc032805502ee) (w 0xdfc06d8c2c80ab 0x36a054c55f13d2 0x107c23a842506fe 0x20fc0548273183e)) (q (w 0xb7c173834305f2 0x2bec51086e11692 0x30c3808a1107b6 0xbc02a86b5137e) (w 0x65408c813a8153 0x30b421a80f701f6 0x1c24118806c81ef 0x28dc175827f01ee))) (q (q (w 0x58c64d85a5042e 0x17ac2f78107196a 0x1ad45088afb0dc2 0x183464183c081ef) (w 0x2d1c07b85030c6e 0x1ad42a7854b020e 0xbe207bca110e42 0x2941a181630392)) (q (w 0x1b842f780f705be 0x1c8457d8107168e 0x2a42a781bf1422 0x15601780550d6a) (w 0x2cec5cb84370799 0x2de42d889e90882 0x1b2c52d40a584fa 0x154385802f014a)))) (q (q (q (w 0x2cec42d8b96814b 0x1c2c65680a984fa 0x3ee5cc8b3a81ef 0x113c3308a8700ba) (w 0x3dc385827b0912 0x2e0202ec055014a 0x33413e83290b8e 0x1c00681ad08b6)) (q (w 0x15438580a500ba 0x1a414d83d8800f 0x16c0ce405d8496 0x6dc1ec8a2705de) (w 0x71c2f4805d00da 0x12241f981df0cf6 0x157c384816104f6 0x109a02dc3db07ae))) (q (q (w 0x35c090405d84f6 0x6dc07d8c0d00ba 0x154c1ed81c70132 0x2a202ec1610abe) (w 0x154c02d805d0b4a 0x1c2af834704e6 0x1e02a8161005e 0x7fc10c806d0869)) (q (w 0x3ec54380b50692 0x152c1048b971422 0x9ec0b080070a9e 0x296a003c055005e) (w 0x9c202dc0071a2e 0xf642218b2b0376 0x32430d81b703fa 0x8742a983db07a2))))) (q (q (q (q (w 0x58424483470166 0x1c2401780550f66 0x444177405d8abe 0x2d459582d70376) (w 0x3841048b9701b2 0x16c384805d0a9e 0x1e02a802f000e 0x16e003803f00a9)) (q (w 0x16942e584f50959 0x35c13e8b5b05a6 0x9cc436809700ae 0x1a60b0827b183e) (w 0xc54038840109d5 0x1c02d855f00d2 0x16e02a827b005e 0x1c2c092817f0485))) (q (q (w 0x1a613d82f503f6 0x82426480d908b1 0x1a402e8315069e 0xbd402d87b303f6) (w 0x154017800704f6 0x71c07d8196800f 0x1ad45c9845b186a 0x288424c82ae80b7)) (q (w 0x16c2d287b300d6 0x1ad461a827b1726 0x1e0178055000e 0x4400a8b4f198d) (w 0x1c199800b0662 0x2a1c06b8192800f 0x320c15740158566 0xac2017c2c5027a)))) (q (q (q (w 0x1c2401781b518f2 0x1561548234805f 0x37201cc3730071 0xabc0ec80b71ab6) (w 0xaec0118a6d027a 0xb7c598405b85aa 0x28440de405d863a 0xc7467b805d05be)) (q (w 0x7ec142804480bb 0x7ac12f84bc80d3 0xacc10c813d03c6 0x1ae0e1865d1752) (w 0xac411682d90579 0x25e06c81c1150e 0x2ea04cc6590365 0x50423f828d01fe))) (q (q (w 0xbe417b804b0286 0x2d0a025c119001a 0x5aa052c38b070a 0x124c3c587970296) (w 0x21cc054c3e3029a 0x2ce27b83530bfe 0x2de21d8b931211 0x27c4310848b0e0d)) (q (w 0x23dc48689cd0aca 0x241437d89cf0bb2 0x1b5c0968b928177 0x1754066c5d7097a) (w 0xb405d890314a6 0x12fc44d80c10566 0x54485811d11f2 0xb3c1498a99120e)))))) (q (q (w 0x7e411b8257027a 0xb1c11980430626 0x21cc47a8901046a 0xad452d83dd137e) (w 0x23ea05dc101107a 0x9a44fc80bb1812 0x27bc36b82330fde 0x75448386fb0bb2)) (q (w 0x20f406082b514b6 0x122070c8730202 0x2a8401b80330136 0x3c407786070226) (w 0x1cc456887970fde 0x1e4c3c7878b13f2 0x3042228c091a3a 0x3382ae))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491069),(1,30),(3,1094496220117393614),(4,1026919682631073927),(7,1026919682631073959),(9,981883686357368922),(10,532372856547274895651708911754),(11,810742502202146832),(12,76171514204247570341306537),(13,101167352070291),(14,12987016787981905428497),(15,9298240000218438680622),(16,116009685147786),(17,9187568552321285021865),(19,9298280542513306992820),(23,68916999790145688038621334),(25,741813904770403621325413177275316817541470729738710622225),(26,15503990991),(28,315820256189040086022676158314906763001990),(30,2064566),(31,136354341593271),(32,1058467972921311371),(33,1071957328373555345),(34,1058470170803429546),(35,9150621010532305518689),(37,120960842965131),(41,1139547059864846493),(42,8781474436235591499927),(43,118209849516179),(44,8486371569801828384942),(45,75264561580627512442413208),(46,76473745659151227567866031),(47,8486331036855090684078),(48,130854770000038),(49,1094495120471548039),(50,1491104),(51,130302598029450),(52,1058470171877171356),(53,5030636814508507052026161404248214),(54,123160269013145),(56,76473708756678421620646048),(57,58034970277127142391676959),(59,11745337483),(60,1090000867967975594),(61,1094495120404078731),(62,810742502202212376),(63,97867944616083),(64,8412584592956965920913),(65,68915892990009263609086097),(66,8523422683936205406358),(67,12987016787981636984849),(68,114363102478534),(69,9187491977930661314694),(70,1013422079767593006),(71,1053941280395296874),(73,896317493198766215),(74,60755865109067949080404113),(75,75264044954682814692188295),(76,15772016809),(78,11745468563),(79,106114617417873),(80,1135041810500346035),(81,1026919682631098536),(82,1058466323519627465),(84,4746623647143268749313143518789663),(86,133605830647955),(88,1139547609755197624),(89,475401317651699871476204822592),(90,133603012305031),(91,9002875899711681355840),(92,927840490828922958),(93,71939166805767565100589120),(94,7600716159789226647583),(97,139104932995265),(98,276898478962457506218146157910980581873304172648218649),(99,828762948898177171),(100,129207449002159),(101,1026919683033759912),(102,40546200532235860213748972220966174742),(103,68915892971992665942253740),(106,76473524280231035026137260),(111,117659959230615),(112,2676350791423356450700261798661584077378478144),(114,123158188490785),(115,121509659361436),(116,873798944769130630),(117,76472860120873839417770122),(118,8154424767462272884882),(121,1135030814109016247),(122,1974465),(124,5030631864864080928414193916666024),(128,1515673),(129,626472622319213125292392915116),(132,76473708765688922161709228),(135,1026921331629965451),(138,68916963067816319242567830),(147,1139547060938662061),(148,138553499066542),(149,70730720759141332610760839),(151,1062978719843737770),(152,8966117539901095993546),(153,1008905284121591904),(155,123155504037921),(156,136903225057464),(158,1026921332368310440),(159,8670987648019868278922),(162,74961665921321318558793817),(163,1121523865061171383),(164,16242229475),(168,105563586494497),(169,1094501718413795543),(170,7084247855920499392545),(174,1089970077414260850),(175,963866537726500998),(179,37783396497493886268317721),(180,864774697848676383),(182,8966144560948835467414),(183,1139544862251368619),(185,8486321995566612815926),(188,1135043461781430389),(191,15772475614),(198,1094502817254269129),(199,14631223386),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,1094495120404390089),(205,873791246241448070),(206,873793445264703622),(207,4908912643605202254936924618899590),(210,12214476879),(216,1094502817254269082),(220,76171477310752275358351477),(223,139104933011692),(229,65),(230,1035927981128999046),(231,8966153548904489427118),(232,8781483445634137981103),(233,8301904129064128077870),(234,47),(236,1121502422369714342),(246,15101321294),(248,123708011569297),(250,139102986346675),(251,4908922547125553426963671872061578),(256,68915560944109038406566056),(257,8781519475530937000109),(258,1085468127255675049),(259,71938244396500787423043718),(261,105563317608481),(268,1116998273120706712),(269,7416487435122425118868),(271,74962256325246109491781798),(272,11946811531),(273,1094496770007457939),(284,106390084321065885076029457),(287,623997044361407791257462661287),(288,8966135553199758000274),(290,15772025007),(301,123708011643037),(302,8892357563211104788625),(304,8486466157489234174016),(305,1062978719642673291),(310,71939720365713015237370028),(313,1008927827197239452),(314,139104933011676),(320,1089971177462849682),(321,616563056637872157412197679264),(323,58035191651540438717505600),(325,1089998668676251814),(328,1071985917487882413),(331,869295345544585383),(333,139104060121269),(334,284755528844466903997535723542),(335,8412526040113757872262),(336,9335174029561348661420),(341,74962256293718160435437736),(347,344407132515148118647215148768832901570774),(348,9150449851754151936057),(353,101717107884199),(355,130853629173905),(356,1058446529491320979),(358,104580717400684026562592794),(365,15906218138),(369,71939498793112749145948328),(372,13208413754460270772294),(382,1080962878159519856),(384,106115221528730),(386,134701718503563),(393,8781677101517693640870),(395,75264635291046463315312792),(397,113261911916591),(401,97868280184971),(403,9187568539678377894089),(410,1116992773347090489),(412,4929197530902468817515855537144012),(413,1099011914909573335),(422,68916815309192502525001883),(424,128654807253164),(426,8929264587998345420939),(427,8412544060560386654376),(428,8966104026902922125513),(432,4503229787095153388458319786729618),(433,75264524637588223578980520),(435,11946811565),(437,1035945575865450695),(438,8412697181297912905884),(439,41210956519375247738578503733800968392),(440,1121528813870317752),(442,8966099522201702555794),(443,11611119755),(445,1094498969097773234),(447,119857237680263),(448,869295894897713319),(456,1103507265045233832),(457,873799495062012050),(460,9187505493132019597506),(461,8892195431974982647824),(463,129204563075226),(465,98967724851368),(466,76171514087164425457295539),(467,309520072839559989372977274906),(468,581899224122280501407271682186),(469,1139547061408858291),(470,76473450479736795956920521),(475,810742502202245148),(476,9298275989428407902297),(478,981897982156300426),(479,106115221545129),(480,124806650757288),(483,864770298594459679),(484,1026919682966642856),(487,1135030264353112110),(494,15772016806),(495,8855306450726129352848),(496,105562780590144),(498,1134986279256711199),(499,581899224122280501407271682204),(500,981902380739747986),(501,3039579),(502,7158165463548002771082),(504,136902151168160),(506,1076488417939357864),(507,1071962825931727018),(510,1139544312495554741),(513,101167352135815),(514,1135041812513890484),(521,819750794995089439),(525,8892272009660383592600),(526,8412728724089973891266),(529,569519521387309359251695526038),(535,596757225045819665082477830289),(536,95667310641286),(537,128655142854830),(542,9150593986187239162008),(543,125356406571176),(547,5111783787408652625986082192081064),(549,125903880405126),(553,139104060448987),(559,1117027414004367540),(560,1089988771796639890),(562,136902151102633),(563,74962440810696296556298390),(564,9334921797192467710102),(565,8855504605810728960144),(566,1035937327380496551),(568,819734302320672799),(577,76473745614115231361237145),(581,128657693171867),(582,34759975017706604842237978),(584,828762948696940719),(590,1044962122311065775),(593,1139543762806513837),(594,127005875372207),(602,1067476821644869837),(603,122607359090854),(606,16242262243),(610,1053939631262097546),(611,14698234013),(612,106115154485408),(617,8412692696941886718105),(620,29319808829438021958082586),(622,14899863727),(623,133605831155925),(626,9187505488733100589209),(631,36574286196933771584536624),(636,15704965226),(647,133053122248872),(660,15436529766),(664,15973703895),(665,1094503917571219669),(715,113811266068619),(716,968389382498336903),(722,15705358563),(751,1135043461982617780),(763,1117024664621465768),(764,1080992019110232232),(788,13872496542763753201720),(789,1458219),(803,1080994218401956012),(808,16912859260),(819,68917073748282960992985282),(825,15906259117),(831,1026940026280878283),(834,74054860457265503704383520),(849,12765628834750780792858),(863,1094495120404332698),(867,1103514963975757970),(868,1117027414004408500),(869,16040878255),(893,299615645461891783585207615510),(909,9335133471322622255264),(915,9150593984535890436142),(928,589330189051624733917589323914),(930,130853629116555),(932,1121530463808970936),(934,132504104657065),(936,16308936874),(944,29319808829433623911571482),(945,80273610948638),(946,3449209),(948,123706736386193),(956,1080944184179867760),(986,36573843430029008950460454),(987,1058466323519676623),(992,73450582456298422295117878),(1018,1026919683100868776),(1023,927837183837200401),(1055,1392787),(1071,1135030266030686301),(1078,119858714083474),(1097,133605831188693),(1099,819735405792378934),(1101,864771402066083904),(1107,14161428627),(1111,15503966415),(1163,1094503917571219657),(1165,1139544311555875029),(1213,1094495120471548102),(1216,1026942225639678146),(1218,71939720343215909902033034),(1219,3383655),(1226,284755528881373903497283764246),(1229,36574286124865180886564896),(1230,13872496542763753201752),(1239,16979435613),(1241,1071985919098699951),(1242,828762948495417479),(1244,74962256325246109491724454),(1247,1573046),(1249,1094481374092542086),(1250,7932924206094562181166),(1256,132502896615594),(1261,14698299549),(1263,3514721),(1266,3383643),(1267,58639691477378641496719494),(1268,9335079445721964413122),(1269,11409793163),(1270,1139531664957218976),(1271,1076465869292830766),(1272,999912930287337647),(1275,15771869323),(1276,3383639),(1277,27808651554922487624187926),(1280,106114617548960),(1281,9335079443522806939842),(1282,9150593984536427307062),(1283,2892119),(1285,6420115518126182506542),(1286,9298028306845622304814),(1287,869296444452053116),(1288,2072805),(1292,1491118),(1293,1071958428422103210),(1297,15973753047),(1298,106115221569709),(1299,1458315),(1301,127005875364010),(1303,34156139369260888915304480),(1305,596756016009306079611418329248),(1306,1026919682765324456),(1313,1589814654229102662),(1318,31435871735624143372337174),(1319,123708011634841),(1320,1035945575462789254),(1321,1044962120432017583),(1322,15503966383),(1325,1573038),(1327,122607291908235),(1328,783706608773414958),(1332,1071962826468614313),(1334,16711983288),(1335,101167351906451),(1336,101167351931027),(1337,1085498366644265136),(1340,15033876576),(1343,3383659),(1344,3088747),(1345,15772000410),(1346,1116994424628682904),(1349,8265127721861362417808),(1350,3383667),(1356,12416622746),(1365,36574286205938771480215602),(1379,133603012305062),(1380,13825605679),(1384,3481963),(1385,1071987015187538090),(1386,130853629149353),(1394,136902151168176),(1395,71939646493174924548374592),(1401,873796744135131270),(1402,136905573728345),(1403,999917328870465671),(1405,9187505488733838868674),(1409,8412728726839155589314),(1410,113811198918822),(1413,104576031414278396255133725),(1418,9002983991055238496320),(1426,139103993299117),(1427,139104932823221),(1432,133053122248874),(1438,8966117539351138853014),(1440,8966135555399117086874),(1446,999919527894032538),(1447,133605831098551),(1450,515043509127709528072547041414),(1452,70730351792736862400528588),(1454,118209782268051),(1455,13356005721448725102666),(1457,255044967790932805512935505942),(1459,12282405018),(1461,16443154602),(1465,113811198918825),(1468,134156727894199),(1471,123709353738286),(1472,69521425950599287017750662),(1473,29319698112943136233275424),(1474,783705505301643295),(1478,1094498968963571890),(1481,134156727763127),(1483,16308953258),(1485,1035925232752582790),(1486,1094498968963571893),(1489,9298276039463033012434),(1490,36574286156395326617550880),(1492,1040432681274695830),(1493,1067475172176052429),(1505,95667175940142),(1511,12987016787981905403921),(1519,1121523865061089449),(1523,1026942225639629000),(1530,15973703887),(1534,1040455773166624934),(1536,15973671119),(1539,34155991763778151360233489),(1540,12618090910408166268950),(1546,8818512056613516525702),(1547,1139547609419415733),(1548,981870491076845706),(1549,139104530170037),(1551,9335151502766045298844),(1554,15369437304),(1567,16107618416),(1571,564559297937638673671957897362),(1574,100067639132328),(1575,299616249703458678613349761050),(1576,1139547061408850093),(1578,1139547061408858292),(1579,72241435275770306198257839),(1584,1085464278964977830),(1586,864790096045736000),(1588,7084360468456138932288),(1591,36574286124867380446691360),(1594,8486466149785069477952),(1595,16376553619),(1598,9335151511013455913098),(1599,11745468570),(1600,1071958427952341161),(1601,12416622762),(1603,101716571013289),(1610,74961998034795331998515350),(1612,36574175471427282584936465),(1614,70730351788228314701971594),(1618,129204361552007),(1624,8486321992267675230262),(1626,1139544862251368620),(1627,9335151511559252312235),(1634,139104932954293),(1635,100065357152390),(1643,9187577558973266985127),(1647,113261375782942),(1664,1071983720075223209),(1665,139104530219189),(1666,16308920494),(1668,15503966390),(1669,869295345141883040),(1674,106115221545133),(1679,130857521504425),(1682,8560298174177856389209),(1685,927841588460568607),(1686,106115154485424),(1687,9298086833846011830353),(1691,16175055023),(1694,7121276478999942758446),(1695,132507124932784),(1703,279805582297415733729370046486),(1706,15101190319),(1709,1237139),(1711,8781677105915740168367),(1713,1116991675178483832),(1717,13355924648408021327914),(1718,15237492543926395592746),(1725,1085469226834452649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1872411 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec0378bf511ed 0x7bc12b881d0066 0x38432982350466 0x242c5bc89090b2a) (w 0x68c0d382cf0526 0x26fc479889911fe 0x169448182b5120a 0x40441e8a5b07ba)) (q (w 0x9241e3403390e6 0x31a4024c22d006f 0x1bec48582d918ca 0xc4c32989ef120e) (w 0x296c0ea89010066 0x30448182b5137e 0xce4398101107a 0x3194634804913dd))) (q (q (w 0x242c16782d90626 0x21cc4808033097e 0x20f44df8a5b03aa 0x27463240338202) (w 0x64402b82cf0137 0x296c0da88f50382 0x229c25540e1937e 0x242c14388fd0abe)) (q (w 0x64413c84b301c2 0x26fc47a8a5b0382 0x38454c82ee81df 0x7040c880570202) (w 0x296c4df81b511ea 0x404070821881e3 0x70447a819100ae 0x23da070ca5b137e)))) (q (q (q (w 0x11c3b085670742 0x10bc0c28a32808f 0x2c0c267841d06de 0x157c47a890109aa) (w 0x1ed42ec89070956 0x32545c084b10696 0x70c48181af0abe 0x40415a811701de)) (q (w 0x242c07880af182a 0x6d40708c65059e 0x296c0e0819100ae 0x241207bc9bf11ea) (w 0x3dc47e804700d2 0xb3c1498b930292 0x21640a880e118ca 0x45c057810111f6))) (q (q (w 0x3c402b810b023a 0x70447a819101de 0x26fc52d81b50386 0x6740e08b04808f) (w 0x1a60f98377013a 0x386158826f0625 0x2d9a077c7090566 0x6d41128c65040e)) (q (w 0x1a401780ef0382 0x26fc52d88f51202 0x35c02340f18e12 0x70447a81f90326) (w 0x4f417a8a5b137e 0x26fc52d8901036a 0x11c3848060808f 0x5406c80e080c3))))) (q (q (q (q (w 0x2d7403081f90326 0x296c47a8901008e 0x207200ac709137e 0x296c439806f058e) (w 0x542b388f70e12 0x88460c82fa802b 0x57a023c1f300d2 0xaa415381c107da)) (q (w 0x26fc52d88f5002a 0xa7405b84d880c3 0x12cc25c8b1480d3 0x2164072810b00d2) (w 0x7e418289eb05f6 0xa9c154804700c2 0x15a447c88f5017e 0x6d447e88fb002a))) (q (q (w 0x1a42023c9bf14b6 0x11143d18595151a 0x9ac4848bcf120a 0x241c5cb881d04c6) (w 0x274416382150442 0x24040fc8597005e 0x23e438489bf14b6 0x3c442c851f002a)) (q (w 0x1a4149809a805f 0x40441e80c10976 0xbc0c88279055e 0x3c442c80e5021a) (w 0x70c0da8903008e 0x296c43988f50382 0x542b488f9137e 0x21a017c8fd11f6)))) (q (q (q (w 0x241c40e848f140e 0x94412784450976 0x12dc4848c69107a 0x9ec1378055136a) (w 0x21cc47a82a515e6 0x23e438489bf14b6 0x242a023c0bf002a 0xa4c52985d5019a)) (q (w 0x7ec1898033059e 0x2fc3848b05005a 0x240452d89bf01de 0x20f425d815f056a) (w 0x23e402382ad0202 0x26fc07788fb002a 0xbc3a2890114b6 0x1c2452d80150ad2))) (q (q (w 0x2ec1f0401591fa 0x159447b89bf055a 0xf1a017c709002a 0xbc13787f50086) (w 0x23dc4df88731202 0x8d40f980150aca 0x1fa017ca5b0e12 0x294c63a404384f2)) (q (w 0xffc57340478696 0x1563848d4f16c6 0x152030c14d10e5 0x175c483840b0736) (w 0x1845268d4f16c6 0x6bc47b88f911fa 0xbc0e182611206 0x15942b189bf14b6)))))) (q (q (q (q (q (w 0x31fc1824055802a 0x29c4372889b023e 0x12e441e890b0202 0x23e447e84b30976) (w 0x6d40e080150ac6 0x1864df8a5b005e 0x5545b38c69098d 0x6d4030805501ca)) (q (w 0x23f400a802f0382 0xe4a00ac9bf14b6 0x2d9a017c9bf11ea 0x3194157802f014e) (w 0x1bc40e82c7027a 0x26fc52d88731202 0xbe00a81ed0e12 0x1ac48482610919))) (q (q (w 0x296c48080a718ee 0x157447d8561137e 0x23e448584bf0216 0x15641e80150abe) (w 0x164c36b8a811ad5 0xcc52985d50bae 0x226c0e082b3005a 0x241425f83a100aa)) (q (w 0x7bc0fd81f91216 0x320c16782931532 0x1c244df8a5b04de 0x23ec2af88f903da) (w 0x20f415a80150aba 0xa8c11040558202 0x704189406194be 0x18438489011136)))) (q (q (q (w 0x296c4df802f00aa 0xbc02a8c65013a 0x1cc25b402f94b6 0x540f6802f036a) (w 0x564df8a5b10e6 0x31d402381e70949 0xbc1ee80a8805f 0x23e422284f710e6)) (q (w 0x296c0da8ac71212 0x1d044f8402f937e 0x1565b98a5a808f 0x11c24e809314a1) (w 0x7ec25e8d1f130a 0x23dc4f7805503f2 0x540ea84f7005e 0x26fc52d81b5158e))) (q (q (w 0x11e00a870a805f 0xc2030ca5b0cbe 0xbc40fb406983ca 0x2ac64e406b84f2) (w 0x1ac156407f823a 0x2b1c00a81f900c2 0x23ec4df8a5b036a 0x1cc116402f805e)) (q (w 0x15447b81b510e6 0xf7452d89bf005e 0xbe4df8a5b036a 0x2dcc47b807310e5) (w 0x7e41168a5b03f2 0x15c15880d91136 0x26fc52d81b5005e 0xaa4024813c805f))))) (q (q (q (q (w 0x26fc439890105ea 0x3a202aca5b03f2 0xbc02a4061823e 0x111421188f880e7) (w 0xfac28040878876 0x16541d080870d22 0x14447d8045120a 0xf8c00a810b023e)) (q (w 0x9ac5d481491206 0x7e44848073055e 0x23d407489bf14b6 0x1164df8a5b000a) (w 0x11413d8055055d 0x1692022c02f137e 0x840538b4f0592 0x2d4563889b0386))) (q (q (w 0x1ce22280b28043 0x15c09f88f9120a 0x70c44d89030292 0xf8c4df8a5b0382) (w 0x21e48484f7008a 0x15e02b80d91135 0x1cc481865d0ba9 0xb41ee8905097a)) (q (w 0x23e44f3890914b6 0x23d4010808700ae 0x1ce02289bf14b6 0x24e03982af137d) (w 0x24c13d80870561 0x26fa039c9bf00e6 0x29bc44d40878562 0x296c02280870382)))) (q (q (q (w 0xb2403f4087937e 0x1ac0244093823a 0xf744398901027a 0xf8c049889b0382) (w 0xab452d89bf002a 0x15c049889b0382 0x1cc47d80870042 0x26fc52d83e3008a)) (q (w 0x11a010c02f002a 0x860ea802113de 0x23e2017caf513f5 0x8ac02340458066) (w 0x26fc15982f514b6 0x15e32e83128093 0x9bc52d89010066 0x844df80490546))) (q (q (w 0x31f4354890c80e7 0xbbc2ec8c871556 0x9ac15a890b08ce 0x194c483807311f2) (w 0xf7448285950626 0x9bc15180571206 0x296c00a80210202 0x12413d89091202)) (q (w 0xdc0044057937e 0x27bc02b82d9012e 0x75443989010626 0x84151826f14b6) (w 0x12413c88f5032a 0x2603988f9137e 0x7e40108a1b137d 0x18201bca5b0012))))))) (q (q (q (q (q (q (w 0x2400289bf11ea 0x67c022404994b6 0x8400a827b0546 0x26fc515800d000a) (w 0x296c32f800903f2 0x7e401b82f50092 0xca004ca5b0012 0x844df8009054e)) (q (w 0x5652d80470cba 0x226c0fc8c8700a9 0x241538b5d01b2 0x7544f78021137e) (w 0x23e2004ca5b008e 0x122a004c009002a 0x561fd80890cae 0xf441de40218b0a))) (q (q (w 0xde6418b308067 0xae2022c6570b49 0x32041714047866a 0x260e580088093) (w 0x2c9454180510065 0x8ca019c7090522 0x2202ac7091abe 0x1c140df857b00e2)) (q (w 0x18613d80578ce6 0x1844b7862b1ad5 0x9ec0f6879b15a2 0x3cc51240618b26) (w 0x1d446540738012 0x146c0f982cd0d46 0x1cc339870505ea 0x42c0f6856100c2)))) (q (q (q (w 0x252a030c27b05ee 0x15e13d855d00ae 0x15c03080ad0481 0x157c2ae827b05ee) (w 0x315416a800880af 0xbdc05382af0ce6 0x184079800880c3 0x18617b80a7055e)) (q (w 0x289c33980eb0e09 0x15c2ae806100e6 0x5ec4f6406185ee 0xfc403840738a96) (w 0x7b403a808c810f 0x15842fb80390c82 0x2b944dc857f0afa 0xc741518709097a))) (q (q (w 0xdfc0c1855f042a 0x21c2bd870505b6 0x337c52780730aba 0x1c1410a831d03a2) (w 0x1c24043857b0306 0xe603080570ac2 0x13243fa834d073d 0x284450080871a16)) (q (w 0x18616883be80af 0x21b41658297018d 0x226508813d06da 0x2240d386370071) (w 0x157402b857b0e0a 0xea202bc06101ea 0x1cc03b80870992 0x1584030805702f6))))) (q (q (q (q (w 0x7c423880f50aba 0x15e0f68003061a 0x345403082010639 0xf4079896500e7) (w 0x79c5ef405780ae 0xf7c133837508be 0x15f40c18d5b0e06 0xc7418f84690af6)) (q (w 0x3d42af855d1a7a 0x15c4698b7f1432 0xcc572407783aa 0x69c0d08039024e) (w 0x15c4698a1900ee 0x3d40ea855d0ac2 0x3cc0e981ec8067 0x75401980010dd6))) (q (q (w 0x43848a688073 0x96a02bc0390066 0xcc00086eb01e6 0x21e0d5807280ef) (w 0x4341d38b7902f1 0x148c04785b114da 0xf9c1b683c1076e 0x1dc04382fd0026)) (q (w 0x3cc01c8d1500ae 0x3d401986eb0002 0x15742b0800303da 0xce0f983f68027) (w 0x15ca01cc18100d9 0x1b0420e40578812 0x19b203bc5890e06 0x7620b801d135e)))) (q (q (q (w 0xa3c08484650145 0xa82044c1f3196a 0x2dac380408d834e 0x24e14d8c54811f) (w 0x25e3a4840506e1 0xbdc35280ad01d9 0x141c05783e88137 0xac57940a988ea)) (q (w 0xf22055c3dd073e 0x2be190831f03c6 0x12ec2b98a071811 0x2d656a81cc8167) (w 0x16144f485830729 0xfec1c28be6816f 0x247407440bb87f2 0xe0400d40c18382))) (q (q (w 0xb2c04e82fc8037 0x1ca04ec1b50036 0x2743bc804f0586 0x257c0e080c10012) (w 0x18401982e2809f 0x311c572803f0e12 0x24159827904de 0x13e027895f123a)) (q (w 0x27617e82d10011 0xd9c04e82cb0011 0x2204ec04f054a 0x247411680c1988e) (w 0x9bc15482f512be 0x10e027804305ea 0xab413c826f0181 0x27448e895f0466)))))) (q (q (q (q (q (w 0x1de400d8008809f 0x2740fc804f0382 0xc74004401b8086 0x10c00d804f844e) (w 0x5a447e401b813a 0x21e16580868087 0x27638482031a29 0x21c04e8a69002d)) (q (w 0xc3400140c18e12 0x13145728280818f 0x2cc2066c2f905ee 0xe9206bc70316d6) (w 0x9c2fc8341071e 0x1fd2070c26f04f6 0x9bc1028c610496 0x3a632c89b281cb))) (q (q (w 0x157c06e8a4f0011 0x3742b380bc81d7 0x1d8c53080eb00da 0x15400440bd84f2) (w 0xaa413780bd01d7 0x10c205ec2790896 0x345406740ed84f2 0x1c2c027822d0012)) (q (w 0xaa4152826f01da 0x13e05e82790896 0x3aa011c02306c5 0xa9453682a904de) (w 0x61c09a8704817b 0xc0418e831f08d6 0x4c00440cf8186 0xfc40408a8a81db)))) (q (q (q (w 0x9e413d831d019a 0x56402140ef84de 0x20c105884710fe 0x2332021c14f026e) (w 0x12ec52d8d4f00b6 0x23244618839117e 0xa94536804303aa 0x34406c80bd01da)) (q (w 0x20e13d80bf009e 0x23340408a0b0165 0x16c059c31d1182 0x22fc45e8a5b0aca) (w 0x7544618839119e 0x36405f827b0106 0x29b40768043017a 0x20e152804f01a2))) (q (q (w 0x7c18e8081019d 0x3440ea8a6d14b6 0x17b41e085e7054a 0x3b404185d50516) (w 0x9bc13d8709017a 0x20e027802d0552 0x145436386090dfd 0x184c28c40bd8a26)) (q (w 0x2f4058846105f2 0x1bf42848078817b 0xadc3814079862e 0x2f417880790e0a) (w 0x1c2c13c827b01de 0x197c035822c80f3 0x9e413d83dd188e 0x1e400f406b84de))))) (q (q (q (q (w 0x16c536870b00d6 0xa9400582a904f6 0x20c02780d901a2 0xc72035c00903aa) (w 0x2cc45f4079988e 0x7544618839119e 0x16c536804300f2 0x9e413d806b0012)) (q (w 0xa9400580bf04de 0x1ae02780d901a2 0xf2438281e7016d 0x1c2c17c80cd0c16) (w 0x284291802e8167 0x111408680b30ca2 0x9405f88c10242 0x2dfc0018083005a))) (q (q (w 0x36445f827b119e 0x7541f8817b10aa 0x2c0358a6d00f2 0x9e413782a5009e) (w 0x38401a87fe804b 0x2064001827b0032 0xbe0ea8a6d0102 0xf4c10a86090c8d)) (q (w 0xbc29b87050a22 0x16c04180250e16 0x7545bf846101a2 0x2c0358a6d00f2) (w 0x36413d826f054a 0xa9418e8279009e 0x30c004400b8012 0xbe0fc80e4804b)))) (q (q (q (w 0xd657d84e501b9 0x9404b80230011 0x29b4017827b04de 0x8e154800b054a) (w 0x9e4012c0790011 0xa94536801104de 0x2045c2402f8016 0x22f41528a6d063a)) (q (w 0x7540178a5b10de 0x12e2a7804a805f 0x22ba027c35517f9 0x38402780dd0072) (w 0x9c1f8831d03ce 0xbc011800504f6 0x2c0088a6d00f2 0x9e413782a50552))) (q (q (w 0x1b9c1fa870a809f 0x1c1407e803904e6 0x27ac235811f030e 0xc74536810f0792) (w 0x12c0c34039863e 0x79c0a38483006a 0x4400280390342 0xd618f831d14da)) (q (w 0x3744f48537064d 0x15840458a4f00ee 0x13c18e8081006a 0x9bc13c827b00f2) (w 0x8c0058011000a 0x2e1528a6d005e 0x17c401340118012 0x21411f402385b2)))))))) (q (q (q (q (q (q (q (w 0x1fd416c80230562 0x8e008826f04f6 0x312013c09d0251 0x1c0c46088bf0a36) (w 0x159c4fc89e5151a 0x22f43f786a70aca 0x176451786d71556 0x232c46484cb0b2a)) (q (w 0x233c45c8839119a 0x1b446888c31122 0x12f40a789b903aa 0x24c628862100e2) (w 0xa6415a82a305aa 0x2740d0826b0e12 0x3152017c27b0946 0xc7410a8081019e))) (q (q (w 0x684137827b005e 0x9c04e806d0352 0x233427788c8804f 0x349414581d511a2) (w 0xcf457980d9005a 0xbe03686a708be 0x230445f87271329 0x75446188cf138a)) (q (w 0x27dc01787030a36 0xeac08480530c42 0x20405f800b030e 0x11a411b81db03ce) (w 0x1b4021831f063a 0x1fd403082d10e9a 0x9c137827b1422 0x277c11c89428017)))) (q (q (q (w 0x19bc0a287df0ac6 0x105c4ad85d9174a 0x5e44a680170556 0x93400d85ab12c6) (w 0x7c506807304a6 0x9c137827b03aa 0x8dc18f814f0016 0x9541d14017863a)) (q (w 0x9bc18e80170e9a 0x7ec0974017804e 0x2a34346859512ba 0x256c69e86d50fde) (w 0x16bc2e781d50996 0x358c0dc807d0b5a 0x1fd40ae83c10266 0xad415182d305a2))) (q (q (w 0x9ec1358709002e 0x5e005802704de 0x1b3416a8c250045 0x2e013800b002e) (w 0x5e04381b506ad 0x6e5138d5b0861 0x28941578403002e 0x1b3416a81d9184a)) (q (w 0x6c157401f8016 0x289400b800b0806 0xc7200bc00b055a 0x5c0ea88c70922) (w 0x95469f40178016 0x27c431401b8e12 0x257c64c80c102ce 0x34f424e895b0036))))) (q (q (q (q (w 0x1c040ea81b912ca 0x258c4a6884916f2 0x16c40d485ad0b5e 0xb4c15a801f0b56) (w 0x6e00b82d10596 0xb44165809d0195 0xbe0ea8d3c804f 0x132c38086850e09)) (q (w 0x230c41c83cf11a2 0x844057814f03aa 0x6c013802f05ea 0x5c15a82d30596) (w 0x1a005c00b003e 0x5e38485311802 0x1b3416a8c2506ad 0x77454c80a28037))) (q (q (w 0x9e1cc86e6803f 0x197c6aa800b0e15 0xd615482f4805f 0x89445d8d5b0725) (w 0xaa41538035063a 0xd60018009061e 0xfc01cc1ed0015 0x12e00481d90087)) (q (w 0x13e00480110085 0xd602780350095 0x2ac02a82770111 0xdfc0158b0510da) (w 0x37c0718175000a 0x1c2c6ad85650ace 0x236446d80650cbe 0xd445a803d11ca)))) (q (q (q (w 0x2407a830f061a 0x4d407340058006 0xd617a82f903ea 0xc3418784dd1169) (w 0x26e40b98c068097 0x206c25e88ef140a 0x94c12683fd011a 0x23941198055046e)) (q (w 0xa4c626404f91c2 0x13c112831d03ba 0x3d461f81fb02de 0xf40198065029e) (w 0x13e2b3865f0012 0x307c62780b111dd 0x2dac476851b026a 0x9dc0fa810b0632))) (q (q (w 0xbe441f8231188e 0x237c46e804f05ea 0x7b42b2856711c2 0x19432f814f0096) (w 0xf447288d911b6 0x24187830d116a 0x6d409e404f8006 0x14e15882af1a2a)) (q (w 0xb4401f809d0171 0x24a402982cb05aa 0x240278005005e 0x24021804e805f) (w 0x13c01c80088087 0xf5c09c84388073 0x8542368705002a 0x22bc18081db0102)))))) (q (q (q (q (q (w 0x231c1e7831d08d2 0x5616a82af0562 0x111c23680210e09 0x6841f888af05f2) (w 0x68418e846b0792 0x11a4011402185aa 0xe400a87690042 0xac41578d0504de)) (q (w 0x231c02182d507e2 0x3d4187802f117a 0xc004804f000a 0x560bd83f0800b) (w 0x17a010c25915c9 0xb2c005843302fe 0x382011cd2d04de 0x2b9402c81cf0032))) (q (q (w 0xa5c14f401985aa 0x4415681b50382 0xb545368d1500a6 0x4600882b0805f) (w 0xab201cc1a71661 0x3d400440118022 0x12027cc3f0087 0x158c0984053834a)) (q (w 0x16635a869a80ab 0x26a006c00d00fd 0x158c19c405b86f6 0x18632c80d480bf) (w 0xbdc38180a90d3d 0x1c629b837e80d7 0xfa039c11f0645 0x4c01f40778016)))) (q (q (q (w 0x1c37f401380ee 0xfe2d885af12c2 0x4a03bca11087d 0xfc4009401b8036) (w 0xf8c564881880f3 0x70c03c8183000a 0x1e600982d50022 0x1403c806f0005)) (q (w 0x4c017801880df 0x2b94009401980de 0x2e6c0388704805f 0xf2468a821505f2) (w 0x335c0ed86c30036 0x1b34612802f0022 0x4c00c801505aa 0x1c2c2e186e6802b))) (q (q (w 0x11ac382857b0b06 0xfc40ed81c30306 0x6400982d50022 0x4c16a831d002a) (w 0x140ea8bc2802b 0x8a4011801b0042 0x76c00a800b0e16 0x4c01782d50022)) (q (w 0x1c0c01e400b8086 0x5c008c0090016 0x1c2405a8a5e8027 0x246c01e401583f2) (w 0x6e00580088033 0x9ec01e40198032 0x7cc56987048043 0x340438487f50047))))) (q (q (q (q (w 0x54c00b8d050e12 0x19cc38240218042 0x1b6c157803c805f 0x784007802f0bbe) (w 0x128424f85cd0baa 0x1c2401086a50d3a 0x3e0a98019002e 0xf2010c1db00d1)) (q (w 0x9fc35240698036 0x5c13a406f88b6 0x7a4018407180d2 0x24010831d03ba) (w 0xcc40378a270336 0x4c34b849f0942 0x1c241898d048043 0x158c3438069007e))) (q (q (w 0x840ee86a50ace 0x2d3c0378cc680f3 0x157c03680d3002a 0x3e0108b4f001e) (w 0x3ac0108d050d49 0xfc00780db0056 0x159c2b1868700d2 0x3e0108b4f00de)) (q (w 0x1a401f832d0049 0x1bc2b385630d0e 0x3c25680790d4a 0x843528d050042) (w 0x68450783be801f 0x5603486eb0012 0xcfc323825114e5 0x1c2404c801509ea)))) (q (q (q (w 0x68403880190abe 0x5c0348705001e 0x3c24a86a51a0a 0x34140178a34801f) (w 0x54011843e802b 0x1a1c034803f001e 0x5c2b185670e12 0x5c34a8010801f)) (q (w 0xbc0344015801e 0x3c1e08017002a 0x1c0c34a8350802b 0x68403080088033) (w 0x2c50c4021802a 0x8601080090047 0x1c2400c824d04d9 0x2400a81a1002e))) (q (q (w 0x2c01e800f0042 0x157c53c400f8012 0x1af44bc40158036 0x5f41f240178d72) (w 0x34bc0bb885e8033 0xee415f899b18de 0xc7c0a78019109e 0x5c44788f1125e)) (q (w 0x1a9c35c82930d7a 0x157c2b185670026 0x240008015001e 0x12d432340018036) (w 0x4e1f18004801f 0x1a200ac2930e05 0x32c447440178dd6 0x1edc05283488033))))))) (q (q (q (q (q (q (w 0x964e1839e8043 0xae29989170691 0x23b2017c0010e15 0xfe004800b018e) (w 0x3a459880350e35 0x2daa01ac00b03f6 0x2e3401f406183f6 0x1f543d1801c80db)) (q (w 0x1be0818cb4803b 0xbc403b86bd00d5 0x8cc508801f03ba 0xc740198231005e) (w 0x191c19f836a803f 0x16c0cd87050062 0x340c03b82f1015a 0x2c1868d2a805f))) (q (q (w 0xdac04a805b8006 0xbc17b89c30062 0x1bac507800b01be 0x340c03b81e903ba) (w 0x77411681f9063a 0x197c122831d00ee 0x19743658d030ca6 0x9d40548058805f)) (q (w 0xc40808a848063 0x1b2c01781f305f2 0x7e00f831d0016 0x2c46c830d10ed) (w 0x1af465b401f803e 0x93412380770ea2 0x3a200fc01f04aa 0x16a017c333065e)))) (q (q (q (w 0x2d52018c01304a6 0x19c0c3837f0836 0x2a6400a813504e6 0xc842b28d7b00ee) (w 0x1c2c375831d141e 0x1bc32981f90126 0x2c02e803703f6 0x355400f8031063a)) (q (w 0x54282856880b7 0x34dc02480ed1532 0x7ec037865300b6 0xc418e805d006e) (w 0x5600f8a110016 0x7c00a81f30071 0xea00ac0230016 0x12a4082821b0052))) (q (q (w 0xc62d88390803f 0x23ba01ccafb182d 0xee06380090016 0x331400a86350071) (w 0xe616f81ab011a 0xfa024c457007d 0x1a1c25e405b8b3a 0x19e13f803e80bb)) (q (w 0x522035c6bf007d 0x1a1c36440718d0e 0x1e65a0803e80ef 0xfa03ecba3007d) (w 0x25ec01f407f9126 0x20e26f803e8103 0xfa042c359007d 0x1f0401f4087973a))))) (q (q (q (q (w 0x18e031803e8113 0x143a045c33b007d 0x1a1c08440938d0e 0x1ee03d803e812b) (w 0xfa04bc1b1007d 0x5b401f40998332 0x2760c6803e8137 0xfa050c275007d)) (q (w 0x1a1c59840a38446 0x1e003803e814b 0xfa02ac055007d 0x1a1c01b405f80be) (w 0x16602c803e806f 0xfa054c68701ad 0x401f40ab9836 0xd634380348003))) (q (q (w 0xfa015c02b007d 0x2cf401f4025804a 0x1be343806e807f 0x327200bc01711e1) (w 0x197410f40ad8092 0x914542806e815f 0x240c38253063a 0x1942c180431432)) (q (w 0x2c2c47440b180d2 0x32446f80030167 0x2c42698a190a7a 0x215c46c88e500d2) (w 0x15bc3d189e5000a 0x12cc28d858311c2 0x2ca058c065029e 0x1450c80030192)))) (q (q (q (w 0x2bec29e88df0a36 0x1e8c4f288d911ca 0x146c2c188e10ade 0xe032814f0966) (w 0xc00ac0150011 0x1194049400390ae 0x2ce50c80938012 0xe00b8003164e)) (q (w 0x239a00ac0150079 0x8dc11284ef015e 0x184149805d063a 0x1a9c03b862116d6) (w 0x13c00480110e0a 0x2c450c803d0086 0x12cc00188ef002a 0x5e19f843c8007))) (q (q (w 0x22d201ec14f00c9 0x2c29440618636 0x164c353808a80ef 0xd2c47382e9133a) (w 0x2be472808100be 0x28bc35386210e01 0x239c46d85d9133a 0x23ac057802b0042)) (q (w 0x14e429e8049075a 0x261c46c88e51406 0x15bc3d387650f46 0x86477803d0a36) (w 0xbe4623807b0989 0x31bc15a8047063a 0x2bec58188ef11c2 0x236401e84b309a6)))))) (q (q (q (q (q (w 0x19c04586a7010e 0x2d342d288e500da 0x402485130a36 0x206c12e80908057) (w 0x2394204840b11d6 0x11c5218570808f 0xd841414091807a 0x238429b807d004e)) (q (w 0xe2446d804d0122 0x20404288970696 0xe5c04c802b00c6 0x1ac5a683490a36) (w 0x236404b80790a26 0x19c04380490002 0x9e47285a500da 0x1f429a8bab0e09))) (q (q (w 0x12400084d71606 0x315c50c402b8106 0xac02c80170e16 0x22406988d90102) (w 0x12c44728513023e 0x5e03480490002 0x17c44b8041004d 0x26c5a68afb00c6)) (q (w 0x19c024800111b2 0x13a026c8e500da 0x1d942e888e7133a 0x1e9c04e835f11de) (w 0x1a42b78a0300b2 0x2bdc259802b11c2 0xf408f808900c6 0x2394024800111b2)))) (q (q (q (w 0x16628d808b0d4e 0x12cc2e88021004d 0x40318af7005a 0x2384472809b012e) (w 0x1fc026807d0a6e 0x1ec17c40278092 0x19c0138897005b 0x2e0a013c05900da)) (q (w 0x236c47083d5008e 0x20c015867f0692 0xd7c1b280290966 0x47c1a5808900c6) (w 0x1542898017072e 0xf40368087004e 0x12400088e511b2 0xecc68485a4802f))) (q (q (w 0x9e0008055002e 0xa602d804b16b1 0xed4652841311b5 0x15400b80290b4a) (w 0x9c02488710002 0x2d641ee80608053 0x2bdc01380290b32 0x225a013c0010092)) (q (w 0x144c02880270146 0x9e024800100aa 0x23940138a0300d1 0x4ac209402991b2) (w 0x47c0cb887115ee 0xac01680ac8057 0x48c2ad8021001a 0x199c470847b002e))))) (q (q (q (q (w 0x27425988db11b2 0xa419f811509b6 0x23940248001004e 0x23a430a82f88043) (w 0x23c4035839716be 0x8442b85410236 0x1e8c53f80170b26 0x236433388e100ae)) (q (w 0x9c01e84b311b6 0x8602188eb11ca 0x23944c080010175 0x9e010802711b2) (w 0x84013865b0089 0x10444b4021802e 0x8401f8063014e 0x22d2013c0490002))) (q (q (w 0x4c46d8075004a 0x9c03583bb10e2 0x96010806311b2 0x1ec03a82351169) (w 0x172c0068871112e 0x18c00b80250b4a 0x4010803f0102 0x182006c01311b6)) (q (w 0x5c009800d0d96 0x2404f8d2a801b 0x141f188711432 0x2c00a40038006) (w 0x6c02740138012 0x1a2c21d801e802f 0x64c0c38a8d01a6 0x276c00e8295023a)))) (q (q (q (w 0x313417b82f500e6 0x93435380311036 0xc7465a823704a6 0x5c032814f1a2a) (w 0xd400c800311b2 0x2c063804300e2 0x8c034856314aa 0xa4c049401b8ad6)) (q (w 0xdc0f98cb500de 0x7603480430016 0x6c470800f08a5 0x1c401a801d1a2a) (w 0x1a4063800314aa 0x8c2b180430016 0x2c04680b28007 0xbc01c400f8086))) (q (q (w 0x1a400780430126 0x3e0058a190016 0x19bc0f78d6d0fa9 0x25465a823716d6) (w 0x13e400c8d15063a 0x1dc01a85d9003a 0x1a4021800500e2 0x63c02980c7002e)) (q (w 0x8c01d80030016 0x3e45b54003801e 0x25465a831d0346 0x3c021805d003a) (w 0x1a4001865d0066 0x15c453c400f8046 0x19b43ef89df1446 0x23c05486210a36))))))))) (q (q (q (w 0x9140fd8237014a 0x14c001865d001e 0x53c0348023002e 0xbb2001c00b00ca) (w 0x2c0d08d150202 0xe0018012801f 0x1f6415a87650c51 0x17641268669063a)) (q (w 0x1884007803b189a 0x1c1405080ab0d4e 0x295400380770022 0x540298001001a) (w 0xf8c0348017018e 0x2864001800b000a 0x90016 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h55 h59 h61 h79 h93 h94 h95 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,Z2013,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u7 Z359 7),(R Z3973 u79 79),(R u7 Z359 7),(R u7 Z359 7)⟩,Z1285,(R u98 Z2160 98),(R Z2909 u128 128)⟩,⟨⟨Z610,Z4072,Z610,Z610⟩,Z1520,(R (R Z2302 u47 47) u61 61),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z822,(R u34 Z1815 34),Z2472,Z3684⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3906,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u31 (R u7 Z1137 7) 31),Z2045,Z2753⟩,⟨⟨(R u65 Z437 65),Z3996,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1365 u59 59),Z2209,(R Z2962 u123 123)⟩,⟨⟨(R Z666 u79 79),Z4100,(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2337,Z3341⟩,⟨(R u82 Z906 82),Z1866,Z2538,Z3756⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3928,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1201,Z2070,Z2799⟩,⟨⟨Z519,Z4024,Z519,Z519⟩,Z1407,Z2235,Z3003⟩,⟨⟨(R Z721 u94 94),Z4124,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u98 Z1736 98),Z2365,Z3493⟩,⟨Z960,Z1903,Z2624,Z3799⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3952,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1226,Z2114,Z2855⟩,⟨⟨(R Z563 u79 79),Z4041,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1436,Z2261,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z787,Z4148,Z787,Z787⟩,Z1782,(R u127 Z2416 127),Z3609⟩,⟨(R u82 Z1000 82),Z1955,Z2664,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),Z2019,Z2729⟩,⟨⟨Z372,(R Z3977 u79 79),Z372,Z372⟩,(R u18 Z1306 18),Z2170,Z2920⟩,⟨⟨Z617,Z4076,Z617,Z617⟩,(R u63 (R u31 Z1563 31) 63),Z2311,(R u127 Z3260 127)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),(R Z2482 u128 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3911,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1162,Z2052,Z2768⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1381,Z2218,Z2966⟩,⟨⟨Z687,Z4107,Z687,Z687⟩,(R u34 (R u1 Z1668 1) 34),Z2343,Z3397⟩,⟨(R u82 Z912 82),Z1874,(R u34 (R u18 Z2560 18) 34),Z3761⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3933,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1211,Z2080,Z2804⟩,⟨⟨Z525,Z4028,Z525,Z525⟩,Z1414,Z2241,Z3016⟩,⟨⟨(R u31 Z736 31),Z4131,(R u31 Z736 31),(R u31 Z736 31)⟩,(R u98 (R Z1745 u66 66) 98),Z2370,Z3500⟩,⟨Z964,(R u34 Z1916 34),Z2633,Z3805⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3960,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1234,(R u34 Z2125 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z571,Z4045,Z571,Z571⟩,Z1440,Z2268,(R Z3123 u128 128)⟩,⟨⟨Z792,Z4157,Z792,Z792⟩,Z1792,(R Z2430 u79 79),Z3632⟩,⟨(R u82 Z1010 82),Z1986,Z2680,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3895,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1109 82),Z2027,Z2739⟩,⟨⟨(R Z402 u71 71),Z3981,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1328 82),(R (R Z2195 u47 47) u59 59),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z627,Z4082,Z627,Z627⟩,(R u31 (R Z1574 u29 29) 31),(R Z2323 u125 125),Z3321⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),(R Z2487 u128 128),Z3722⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3917,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R Z1179 u71 71) u95 95),Z2056,Z2782⟩,⟨⟨(R u65 Z452 65),Z4014,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1392 u95 95) u123 123),(R Z2222 u123 123),Z2977⟩,⟨⟨Z695,Z4115,Z695,Z695⟩,(R u98 (R u65 Z1694 65) 98),Z2354,Z3439⟩,⟨Z938,Z1881,(R u98 (R u82 Z2587 82) 98),Z3765⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3940 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1215,Z2096,(R u127 Z2840 127)⟩,⟨⟨Z546,Z4032,Z546,Z546⟩,Z1425,Z2252,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,Z1754,Z2376,Z3546⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R Z2644 u123 123),Z3816⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z3964 u79 79),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1264,Z2140,Z2888⟩,⟨⟨Z590,Z4049,Z590,Z590⟩,(R u93 Z1490 93),Z2273,Z3196⟩,⟨⟨Z796,Z4162,Z796,Z796⟩,Z1796,(R (R Z2459 u47 47) u64 64),Z3642⟩,⟨(R Z1044 u29 29),Z1996,Z2691,Z3859⟩⟩⟩,⟨⟨⟨⟨Z88,Z3900,Z88,Z88⟩,(R Z1126 u94 94),Z2039,(R Z2748 u125 125)⟩,⟨⟨Z406,Z3987,Z406,Z406⟩,Z1341,Z2200,Z2958⟩,⟨⟨(R u93 Z652 93),Z4092,(R u93 Z652 93),(R u93 Z652 93)⟩,Z1649,(R Z2328 u125 125),Z3328⟩,⟨(R u18 (R Z900 u2 2) 18),Z1854,Z2512,Z3737⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3922,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1189,Z2063,Z2789⟩,⟨⟨(R Z507 u66 66),Z4020,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1400,Z2229,Z2995⟩,⟨⟨Z706,Z4120,Z706,Z706⟩,(R u98 Z1730 98),Z2361,Z3458⟩,⟨Z950,Z1894,(R (R Z2616 u55 55) u59 59),Z3786⟩⟩,⟨⟨⟨Z261,Z3946,Z261,Z261⟩,Z1222,Z2103,(R u127 Z2847 127)⟩,⟨⟨Z558,Z4037,Z558,Z558⟩,Z1429,Z2256,Z3111⟩,⟨⟨Z783,Z4140,Z783,Z783⟩,Z1777,Z2380,Z3579⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),Z2652,Z3828⟩⟩,⟨⟨⟨(R u7 Z326 7),(R Z3969 u79 79),(R u7 Z326 7),(R u7 Z326 7)⟩,(R u93 Z1273 93),(R u98 Z2152 98),Z2901⟩,⟨⟨Z595,Z4068,Z595,Z595⟩,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2281,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z818,Z4167,Z818,Z818⟩,(R u34 Z1803 34),Z2463,Z3675⟩,⟨(R u93 Z1063 93),(R Z2008 u71 71),Z2696,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3874,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),Z2014,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u7 Z361 7),(R Z3974 u79 79),(R u7 Z361 7),(R u7 Z361 7)⟩,Z1288,(R u98 Z2161 98),(R Z2910 u128 128)⟩,⟨⟨Z614,Z4073,Z614,Z614⟩,(R Z1521 u29 29),Z2303,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z823,(R u98 Z1826 98),Z2474,Z3686⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3907,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u31 (R u7 Z1146 7) 31),Z2046,Z2755⟩,⟨⟨(R u65 Z440 65),Z3998,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1369,Z2211,(R Z2963 u125 125)⟩,⟨⟨Z671,Z4102,Z671,Z671⟩,(R (R Z1657 u95 95) u128 128),Z2339,Z3384⟩,⟨(R u82 Z907 82),Z1867,Z2539,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3929,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1202,Z2074,Z2800⟩,⟨⟨Z520,Z4025,Z520,Z520⟩,Z1410,Z2236,Z3004⟩,⟨⟨(R Z722 u94 94),Z4126,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u98 Z1739 98),Z2367,Z3495⟩,⟨Z961,Z1904,Z2627,Z3800⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3954,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1227,Z2115,Z2859⟩,⟨⟨(R Z564 u79 79),Z4042,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1437,Z2262,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z788,Z4150,Z788,Z788⟩,Z1789,(R u127 Z2420 127),Z3613⟩,⟨(R u82 Z1007 82),Z1958,Z2665,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1094 18),Z2020,Z2730⟩,⟨⟨Z379,(R Z3978 u79 79),Z379,Z379⟩,(R u82 Z1316 82),Z2172,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,(R u63 (R u31 Z1571 31) 63),Z2315,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),(R Z2484 u128 128),Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3914,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1168,Z2053,Z2776⟩,⟨⟨(R u65 Z447 65),Z4008,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1388 u95 95),(R Z2219 u123 123),Z2968⟩,⟨⟨Z690,Z4109,Z690,Z690⟩,(R u34 (R u1 Z1669 1) 34),Z2345,Z3399⟩,⟨(R u82 Z914 82),Z1875,(R u98 (R u82 Z2577 82) 98),Z3762⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3935,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1212,Z2089,Z2805⟩,⟨⟨Z530,Z4029,Z530,Z530⟩,Z1421,Z2242,Z3017⟩,⟨⟨(R u31 (R u7 Z738 7) 31),Z4132,(R u31 (R u7 Z738 7) 31),(R u31 (R u7 Z738 7) 31)⟩,Z1746,Z2371,Z3505⟩,⟨Z966,(R u34 Z1918 34),Z2636,Z3806⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z3961 u79 79),(R u7 Z307 7),(R u7 Z307 7)⟩,Z1235,(R u34 Z2126 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z586,Z4046,Z586,Z586⟩,Z1441,Z2269,Z3177⟩,⟨⟨Z793,Z4158,Z793,Z793⟩,Z1793,Z2435,Z3635⟩,⟨(R u82 Z1011 82),Z1987,Z2681,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),Z2028,Z2742⟩,⟨⟨(R Z403 u71 71),Z3982,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1329 82),(R (R Z2196 u47 47) u59 59),Z2946⟩,⟨⟨Z633,Z4084,Z633,Z633⟩,Z1606,(R Z2325 u125 125),Z3323⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z2488,Z3724⟩⟩,⟨⟨⟨Z146,Z3918,Z146,Z146⟩,(R (R Z1180 u71 71) u95 95),Z2057,Z2783⟩,⟨⟨Z460,Z4016,Z460,Z460⟩,(R (R Z1393 u95 95) u123 123),Z2223,Z2978⟩,⟨⟨Z697,Z4117,Z697,Z697⟩,(R u98 (R u65 Z1695 65) 98),Z2356,Z3445⟩,⟨Z940,Z1886,Z2594,Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3942,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1216,Z2097,(R u127 Z2841 127)⟩,⟨⟨Z547,Z4033,Z547,Z547⟩,Z1426,Z2253,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z780,Z4137,Z780,Z780⟩,Z1763,Z2377,Z3553⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R Z2645 u123 123),Z3823⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3966 u79 79),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1265,(R u98 Z2145 98),Z2891⟩,⟨⟨Z591,Z4065,Z591,Z591⟩,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2274,Z3197⟩,⟨⟨Z797,Z4163,Z797,Z797⟩,Z1798,(R (R Z2460 u47 47) u64 64),Z3651⟩,⟨(R u93 Z1051 93),Z2005,Z2693,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,Z2040,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z414 1),Z3988,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u31 Z1342 31),Z2203,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u93 Z654 93),Z4094,(R u93 Z654 93),(R u93 Z654 93)⟩,(R (R Z1653 u94 94) u95 95),Z2329,Z3333⟩,⟨(R u82 Z901 82),Z1855,Z2513,Z3738⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3923,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1191,Z2064,Z2793⟩,⟨⟨(R Z509 u66 66),Z4021,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1401,Z2230,Z2997⟩,⟨⟨(R Z718 u94 94),Z4121,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u98 Z1731 98),Z2362,Z3488⟩,⟨Z951,Z1898,(R (R Z2619 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨Z262,Z3948,Z262,Z262⟩,Z1223,Z2106,(R u127 Z2849 127)⟩,⟨⟨(R Z559 u79 79),Z4038,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1430,Z2257,Z3112⟩,⟨⟨Z784,Z4142,Z784,Z784⟩,Z1779,Z2381,Z3601⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z2653,Z3829⟩⟩,⟨⟨⟨Z353,(R Z3970 u79 79),Z353,Z353⟩,(R u93 Z1274 93),(R u98 Z2154 98),(R Z2906 u128 128)⟩,⟨⟨Z597,Z4069,Z597,Z597⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2297 u47 47) u61 61),(R (R Z3201 u61 61) u64 64)⟩,⟨Z819,(R u34 Z1810 34),Z2465,Z3680⟩,⟨(R u93 Z1064 93),(R Z2009 u71 71),Z2697,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),Z2016,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z365,(R Z3975 u79 79),Z365,Z365⟩,(R u18 Z1297 18),(R u98 Z2163 98),(R Z2911 u128 128)⟩,⟨⟨Z615,Z4074,Z615,Z615⟩,(R u63 (R u31 Z1560 31) 63),Z2306,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R Z824 u79 79),(R u98 Z1827 98),Z2476,Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1156,Z2047,Z2757⟩,⟨⟨(R u65 Z441 65),Z4000,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1370,Z2214,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z674,Z4104,Z674,Z674⟩,(R u34 (R u1 Z1663 1) 34),Z2341,Z3385⟩,⟨(R u82 Z909 82),Z1868,(R u34 (R u18 Z2551 18) 34),Z3759⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3930,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1203,Z2076,Z2801⟩,⟨⟨Z521,Z4026,Z521,Z521⟩,Z1412,Z2239,Z3013⟩,⟨⟨(R Z723 u94 94),Z4128,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u98 Z1740 98),Z2368,Z3496⟩,⟨Z962,Z1905,Z2630,Z3801⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3957,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1228,Z2117,Z2872⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,Z1438,Z2265,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z789,Z4152,Z789,Z789⟩,Z1790,(R u127 Z2422 127),Z3619⟩,⟨(R u82 Z1008 82),Z1959,Z2671,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2021,Z2733⟩,⟨⟨Z395,(R Z3979 u79 79),Z395,Z395⟩,(R u82 Z1322 82),(R (R Z2191 u47 47) u59 59),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z622,Z4078,Z622,Z622⟩,(R u63 (R u31 Z1572 31) 63),Z2317,Z3317⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),(R Z2485 u128 128),Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3915,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1176 u71 71) u95 95),Z2054,Z2778⟩,⟨⟨(R u65 Z449 65),Z4010,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1389 u95 95) u123 123),(R Z2220 u123 123),Z2969⟩,⟨⟨Z691,Z4110,Z691,Z691⟩,(R u98 (R u65 Z1689 65) 98),Z2348,Z3436⟩,⟨(R u82 (R Z916 u66 66) 82),Z1877,(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3938,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1213,Z2091,(R u127 Z2834 127)⟩,⟨⟨Z541,Z4030,Z541,Z541⟩,Z1423,Z2243,Z3071⟩,⟨⟨(R u31 (R u7 Z741 7) 31),Z4134,(R u31 (R u7 Z741 7) 31),(R u31 (R u7 Z741 7) 31)⟩,Z1751,Z2374,Z3517⟩,⟨Z967,Z1929,(R Z2641 u123 123),Z3808⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z3962 u79 79),(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1256 u29 29),(R u34 Z2128 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z587,Z4047,Z587,Z587⟩,Z1444,Z2271,Z3194⟩,⟨⟨Z794,Z4160,Z794,Z794⟩,Z1794,(R (R Z2456 u47 47) u64 64),Z3639⟩,⟨Z1021,Z1990,Z2682,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3897 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1115 82),Z2030,Z2745⟩,⟨⟨(R Z404 u71 71),Z3983,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1334 82),Z2197,Z2947⟩,⟨⟨(R Z644 u29 29),Z4086,(R Z644 u29 29),(R Z644 u29 29)⟩,(R u31 Z1611 31),(R Z2326 u125 125),Z3325⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,Z2499,Z3733⟩⟩,⟨⟨⟨Z158,(R Z3919 u79 79),Z158,Z158⟩,(R (R Z1181 u71 71) u95 95),Z2059,Z2787⟩,⟨⟨Z471,Z4017,Z471,Z471⟩,Z1394,Z2224,Z2992⟩,⟨⟨Z701,Z4118,Z701,Z701⟩,(R u34 Z1719 34),Z2357,Z3446⟩,⟨Z948,Z1892,Z2597,Z3774⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3943,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1217,Z2100,(R u127 Z2843 127)⟩,⟨⟨Z548,Z4035,Z548,Z548⟩,Z1427,Z2254,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z781,Z4138,Z781,Z781⟩,Z1764,Z2378,Z3560⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),(R Z2646 u123 123),Z3826⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z3967 u79 79),(R u7 Z320 7),(R u7 Z320 7)⟩,(R u93 Z1267 93),(R u98 Z2148 98),Z2897⟩,⟨⟨Z592,Z4066,Z592,Z592⟩,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2275,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z815,Z4164,Z815,Z815⟩,Z1799,(R Z2461 u64 64),Z3661⟩,⟨(R u93 Z1057 93),(R Z2006 u71 71),Z2694,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3903,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u31 Z1131 31),Z2042,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z417 1),Z3992,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u31 Z1352 31),Z2205,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u93 Z663 93),Z4096,(R u93 Z663 93),(R u93 Z663 93)⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2332,Z3335⟩,⟨(R u82 Z902 82),Z1860,Z2525,Z3739⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3925,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1192,Z2065,Z2794⟩,⟨⟨(R Z510 u66 66),Z4022,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1402,Z2231,Z2998⟩,⟨⟨Z719,Z4122,Z719,Z719⟩,(R u98 Z1732 98),Z2363,Z3489⟩,⟨Z952,Z1900,(R (R Z2620 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨Z275,Z3950,Z275,Z275⟩,Z1224,Z2109,(R u127 Z2850 127)⟩,⟨⟨(R Z560 u79 79),Z4039,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1432,Z2258,Z3113⟩,⟨⟨Z785,Z4144,Z785,Z785⟩,Z1780,(R u127 Z2411 127),Z3602⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),Z2654,Z3830⟩⟩,⟨⟨⟨(R u7 Z356 7),(R Z3971 u79 79),(R u7 Z356 7),(R u7 Z356 7)⟩,Z1277,(R u98 Z2157 98),(R Z2907 u128 128)⟩,⟨⟨Z598,Z4070,Z598,Z598⟩,Z1516,(R (R Z2299 u47 47) u61 61),Z3220⟩,⟨Z820,(R u34 Z1811 34),Z2468,Z3682⟩,⟨(R u93 Z1069 93),(R Z2010 u71 71),Z2699,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z2017,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z366,(R Z3976 u79 79),Z366,Z366⟩,(R u18 Z1299 18),Z2166,Z2912⟩,⟨⟨Z616,Z4075,Z616,Z616⟩,(R u63 (R u31 Z1562 31) 63),Z2309,(R (R Z3228 u94 94) u125 125)⟩,⟨(R Z825 u79 79),(R u98 Z1828 98),Z2479,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1159,Z2051,Z2767⟩,⟨⟨(R u65 Z443 65),Z4004,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1375,(R Z2217 u123 123),Z2965⟩,⟨⟨Z676,Z4105,Z676,Z676⟩,(R u34 (R u1 Z1666 1) 34),Z2342,Z3395⟩,⟨(R u82 Z910 82),Z1872,(R u34 (R u18 Z2557 18) 34),Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3931,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1210,Z2077,Z2802⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,Z1413,Z2240,Z3015⟩,⟨⟨(R u31 Z727 31),Z4129,(R u31 Z727 31),(R u31 Z727 31)⟩,(R u98 Z1742 98),Z2369,Z3498⟩,⟨Z963,(R u34 Z1910 34),Z2632,Z3803⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3959,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1231,(R u34 Z2119 34),Z2878⟩,⟨⟨Z569,Z4044,Z569,Z569⟩,Z1439,Z2266,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z790,Z4155,Z790,Z790⟩,Z1791,(R u127 Z2425 127),Z3620⟩,⟨(R u82 Z1009 82),(R (R Z1979 u47 47) u55 55),Z2678,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1108 82),Z2025,Z2736⟩,⟨⟨Z398,(R Z3980 u79 79),Z398,Z398⟩,(R u82 Z1323 82),(R (R Z2193 u47 47) u59 59),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z625,Z4080,Z625,Z625⟩,(R u63 (R u31 Z1573 31) 63),Z2320,Z3319⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R Z2486 u128 128),Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1177 u95 95),Z2055,Z2781⟩,⟨⟨(R u65 Z450 65),Z4012,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1390 u95 95) u123 123),(R Z2221 u123 123),Z2972⟩,⟨⟨Z694,Z4113,Z694,Z694⟩,(R u98 (R u65 Z1692 65) 98),Z2349,Z3437⟩,⟨Z917,Z1880,(R u98 (R u82 Z2586 82) 98),Z3764⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3939,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1214,Z2093,(R u127 Z2837 127)⟩,⟨⟨Z542,Z4031,Z542,Z542⟩,Z1424,Z2250,Z3085⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,Z1752,Z2375,Z3524⟩,⟨Z970,(R u98 Z1932 98),(R Z2642 u123 123),Z3810⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z3963 u79 79),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u93 Z1262 93),(R u34 Z2134 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z588,Z4048,Z588,Z588⟩,Z1446,Z2272,Z3195⟩,⟨⟨Z795,Z4161,Z795,Z795⟩,Z1795,(R (R Z2458 u47 47) u64 64),Z3641⟩,⟨Z1023,Z1995,Z2690,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3899,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1121 82),Z2031,(R Z2747 u125 125)⟩,⟨⟨Z405,Z3984,Z405,Z405⟩,(R Z1337 u94 94),Z2198,Z2948⟩,⟨⟨(R u93 Z650 93),Z4090,(R u93 Z650 93),(R u93 Z650 93)⟩,(R Z1632 u64 64),(R Z2327 u125 125),Z3327⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2511,Z3735⟩⟩,⟨⟨⟨Z159,Z3921,Z159,Z159⟩,Z1182,Z2060,Z2788⟩,⟨⟨Z472,Z4019,Z472,Z472⟩,Z1397,Z2228,Z2994⟩,⟨⟨Z704,Z4119,Z704,Z704⟩,(R u34 (R Z1729 u2 2) 34),Z2358,Z3456⟩,⟨Z949,Z1893,(R (R Z2615 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨Z249,Z3944,Z249,Z249⟩,Z1218,Z2102,(R u127 Z2846 127)⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,Z1428,Z2255,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z782,Z4139,Z782,Z782⟩,Z1769,Z2379,Z3561⟩,⟨(R u18 Z983 18),(R u98 Z1942 98),Z2647,Z3827⟩⟩,⟨⟨⟨(R u7 Z323 7),(R Z3968 u79 79),(R u7 Z323 7),(R u7 Z323 7)⟩,(R u93 Z1268 93),(R u98 Z2151 98),Z2898⟩,⟨⟨Z594,Z4067,Z594,Z594⟩,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2276,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z817,Z4165,Z817,Z817⟩,(R u34 Z1802 34),Z2462,Z3670⟩,⟨(R u93 Z1058 93),(R Z2007 u71 71),Z2695,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3905,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u31 Z1134 31),Z2043,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z421 1),Z3994,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u31 Z1353 31),Z2207,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u93 Z664 93),Z4098,(R u93 Z664 93),(R u93 Z664 93)⟩,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2333,Z3339⟩,⟨(R u82 Z903 82),Z1862,Z2537,Z3745⟩⟩,⟨⟨⟨Z194,Z3927,Z194,Z194⟩,Z1198,Z2067,Z2795⟩,⟨⟨Z512,Z4023,Z512,Z512⟩,Z1404,Z2233,Z3001⟩,⟨⟨(R Z720 u94 94),Z4123,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u98 Z1735 98),Z2364,Z3491⟩,⟨Z953,Z1901,Z2623,Z3791⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,Z1225,Z2112,(R u127 Z2852 127)⟩,⟨⟨(R Z561 u79 79),Z4040,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1433,Z2259,Z3117⟩,⟨⟨Z786,Z4146,Z786,Z786⟩,Z1781,(R u127 Z2414 127),Z3603⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),Z2655,Z3831⟩⟩,⟨⟨⟨(R u7 Z357 7),(R Z3972 u79 79),(R u7 Z357 7),(R u7 Z357 7)⟩,(R u93 Z1280 93),(R u98 Z2158 98),Z2908⟩,⟨⟨Z604,Z4071,Z604,Z604⟩,Z1519,(R (R Z2300 u47 47) u61 61),(R (R Z3224 u125 125) u128 128)⟩,⟨Z821,(R u34 Z1813 34),Z2470,Z3683⟩,⟨Z1072,Z2011,Z2700,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
