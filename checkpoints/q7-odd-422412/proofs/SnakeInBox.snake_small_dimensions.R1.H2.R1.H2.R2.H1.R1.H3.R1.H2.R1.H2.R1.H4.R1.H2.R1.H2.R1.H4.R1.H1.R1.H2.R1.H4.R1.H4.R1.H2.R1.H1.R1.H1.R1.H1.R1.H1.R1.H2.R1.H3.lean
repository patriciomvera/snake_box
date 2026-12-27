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
private def s1779136 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136353804124246) (lf 155655) (lf 155655)) (lf 132504104607917) (lf 122609976631495) (lf 1711436585663037532)) (node (lf 792721505079361672) (lf 9150449853405299277976) (lf 123709890978005) (lf 3424599)) (node (lf 14832345237) (lf 127008023044231) (lf 66528037642343) (lf 9663922192)) (node (lf 3825606697) (lf 62128917192783) (lf 62129722695729) (lf 15704809578))) (node (node (node (lf 4764917767) (lf 136355146301546) (lf 4764917767) (lf 4764917767)) (lf 7852204085) (lf 53332287332377) (lf 3350935)) (node (lf 15944596496403) (lf 12953428125) (lf 1843297) (lf 3514795)) (node (lf 35736342732825) (lf 14564270217) (lf 8855486620552901755048) (lf 117657945423896)) (node (lf 129204361732267) (lf 132505178579089) (lf 1666395641519816786) (lf 128654538260526))) (node (node (lf 221195) (lf 100617327796375) (lf 136903762026649) (lf 3195173)) (node (lf 819738705199775878) (lf 12953460897) (lf 1013431976714698912) (lf 3285391)) (node (lf 352291) (lf 129207314768011) (lf 8781713157805590528170) (lf 286750)) (node (lf 1450157) (lf 120410953392339) (lf 68727329415221) (lf 131953610063926))) (node (node (lf 5301739527) (lf 101717107974297) (lf 122610245001371) (lf 3342661)) (node (lf 50029859676187) (lf 1876173) (lf 1941733) (lf 3408249)) (node (lf 1368103) (lf 122609573945547) (lf 132507057627309) (lf 16241279006)) (node (lf 62126769446959) (lf 14295916693) (lf 66528306077785) (lf 136352327729216)))) (node (node (node (node (lf 1335431) (lf 138553095848026) (lf 1335431) (lf 1335431)) (lf 132503030800529) (lf 972895731106496662) (lf 139104664527069)) (node (lf 3422724115) (lf 12013887643) (lf 123709890928797) (lf 3211609)) (node (lf 253979) (lf 8486466154191170060422) (lf 66528037642313) (lf 105562780467216)) (node (lf 11342766217) (lf 62128917192777) (lf 1657386792259289136) (lf 16912769148))) (node (node (node (lf 11208417415) (lf 138555109113976) (lf 11208417415) (lf 11208417415)) (lf 12148170901) (lf 66526963769369) (lf 3547567)) (node (lf 1237015) (lf 532535) (lf 1585320401323032608) (lf 3359079)) (node (lf 53330676293661) (lf 58829979639883) (lf 1630362445917470794) (lf 10469228572)) (node (lf 11745452171) (lf 132506252353681) (lf 134706483716307) (lf 138550143057966))) (node (node (lf 11476885643) (lf 101167352037526) (lf 136903761928345) (lf 3309863)) (node (lf 48929945346069) (lf 680003) (lf 63229100089443) (lf 3457393)) (node (lf 1466531) (lf 1679437) (lf 1941613) (lf 12885426206)) (node (lf 1433647) (lf 133605361377491) (lf 139104933028083) (lf 12885450816))) (node (node (lf 5301854219) (lf 136902151184567) (lf 990912328639266970) (lf 3162443)) (node (lf 10404368998033136959498) (lf 56630151028807) (lf 1612345848116297766) (lf 3506553)) (node (lf 127005338443943) (lf 131405532717255) (lf 16175194347) (lf 11678277678)) (node (lf 62126769446929) (lf 14832803989) (lf 1693419987324829752) (lf 15033983072)))) (node (node (node (node (lf 1597579) (lf 15436914790) (lf 1597579) (lf 1597579)) (lf 12282405043) (lf 53332287348821) (lf 139104597410012)) (node (lf 12013707411) (lf 1581213) (lf 9298154428528259072156) (lf 3473755)) (node (lf 35736342749213) (lf 99135754527527676485877768) (lf 132506789404873) (lf 15369109520)) (node (lf 15637815465) (lf 132505178595533) (lf 132507057660081) (lf 13087653934))) (node (node (lf 13745036271623) (lf 1482901) (lf 136903762043093) (lf 3211543)) (node (lf 47830836371475) (lf 450591) (lf 123710025179297) (lf 3506535)) (node (lf 106113677893777) (lf 99740291233316286277107722) (lf 131407546245347) (lf 105563585773596)) (node (lf 8633859947400709554314) (lf 1728595) (lf 134156727894226) (lf 113261912113206))) (node (node (lf 15944059559947) (lf 66524816023607) (lf 1794139) (lf 3391797)) (node (lf 84628054252200188107210772) (lf 1728707) (lf 8929260084949279064226) (lf 3359091)) (node (lf 1482915) (lf 15906480331) (lf 68727060930605) (lf 14362001438)) (node (lf 97318524510375) (lf 8929188018558074372242) (lf 139104664576181) (lf 119859653066816))) (node (node (lf 1187857) (lf 106115288703129) (lf 53332555816989) (lf 3359055)) (node (lf 14698111123) (lf 98530627489893313900199942) (lf 131407143526567) (lf 3375485)) (node (lf 100617059360903) (lf 1071978771065200842) (lf 16040943847) (lf 12886237248)) (node (lf 132503030849709) (lf 1540279456911474710) (lf 136904835801273) (lf 16107724912)))) (node (node (node (node (lf 1105927) (lf 16644874360) (lf 1105927) (lf 1105927)) (lf 16308953267) (lf 53332287348761) (lf 3195139)) (node (lf 14161207443) (lf 1417373) (lf 14967070935) (lf 3408225)) (node (lf 35736342749201) (lf 13490512009) (lf 136905372803241) (lf 95667712540696)) (node (lf 8560118009301034123400) (lf 123709085573265) (lf 1085498367919390896) (lf 123156980039726))) (node (node (lf 92919001325703) (lf 30239992635415) (lf 136903762043081) (lf 3277083)) (node (lf 100615582834823) (lf 4362477601) (lf 123709890896033) (lf 3441003)) (node (lf 123705863905425) (lf 129206375243915) (lf 130307900137643) (lf 15369207836)) (node (lf 11879686315) (lf 63228026216531) (lf 2007157) (lf 12214640694))) (node (node (lf 86321394720907) (lf 66524279119897) (lf 1558296054712582170) (lf 3178821)) (node (lf 7969822186296669536392) (lf 1745091) (lf 893029) (lf 3506547)) (node (lf 1482925) (lf 15906480269) (lf 132507057873069) (lf 1875998)) (node (lf 130853696299178) (lf 6241853525) (lf 9298276040563618513076) (lf 126456722931776))) (node (node (lf 3288604689) (lf 136902151184553) (lf 68725987057741) (lf 3490127)) (node (lf 15944730714125) (lf 127007083520135) (lf 1044962122311188646) (lf 3473789)) (node (lf 6715398561535624495238) (lf 53331750412365) (lf 16040911023) (lf 14631067738)) (node (lf 106114751783057) (lf 119311441748167) (lf 136904768684216) (lf 15369617486))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123159932829786) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132503030833297) (lf 122609976631447) (lf 208915598835820)) (node (lf 936845489248239752) (lf 1466539) (lf 123709890977997) (lf 3473751)) (node (lf 8117288054694580748428) (lf 8486466157489772093634) (lf 62129454243913) (lf 10939924496)) (node (lf 7046832169) (lf 53331750412305) (lf 1657386792527921232) (lf 16107462768))) (node (node (node (lf 4765048839) (lf 133057014022256) (lf 4765048839) (lf 4765048839)) (lf 11363716797751741530132) (lf 66526426865689) (lf 3449251)) (node (lf 29139004497941) (lf 16980123821) (lf 53332287299617) (lf 3162467)) (node (lf 53328528777241) (lf 1663051) (lf 9150634525732254580904) (lf 123155503644696)) (node (lf 11611234443) (lf 132506252353737) (lf 1666395641519816754) (lf 131953073193006))) (node (node (lf 614411) (lf 101167352135846) (lf 136904298930377) (lf 3227941)) (node (lf 963853893275631750) (lf 106115221553312) (lf 1013431976446263456) (lf 3375473)) (node (lf 811043) (lf 8043708269824413548682) (lf 1071986469458493610) (lf 1335326)) (node (lf 15906250925) (lf 133605092925651) (lf 68727597867093) (lf 133053121708086))) (node (node (lf 3154370577) (lf 136901614297269) (lf 999920078253867210) (lf 3162439)) (node (lf 50029725442067) (lf 1026937276964864194) (lf 2007269) (lf 3424633)) (node (lf 88858040197222780681601030) (lf 131405666967755) (lf 8855504637150434525356) (lf 16643981342)) (node (lf 62125695688721) (lf 14832836821) (lf 1693419988130267224) (lf 138551351017536)))) (node (node (node (node (lf 1597575) (lf 15369764960) (lf 1597575) (lf 1597575)) (lf 132504104607889) (lf 999917878962077846) (lf 16980549869)) (node (lf 1812127763) (lf 11946770586) (lf 139103322218701) (lf 3359067)) (node (lf 253975) (lf 1646665) (lf 66528037642281) (lf 13087408144)) (node (lf 15637749927) (lf 62127843385361) (lf 132507192107217) (lf 100067235512366))) (node (node (lf 13355901063) (lf 16443154611) (lf 66526426767385) (lf 3383707)) (node (lf 47830836387863) (lf 532527) (lf 1585320401054597152) (lf 3408231)) (node (lf 53330676293649) (lf 50033081278475) (lf 1630362445917470762) (lf 10940022812)) (node (lf 15772016811) (lf 8265082710607389065360) (lf 134706483716275) (lf 105565330604086))) (node (node (lf 13624369291) (lf 100617260679318) (lf 9150593986187843240136) (lf 3162411)) (node (lf 31338296188951) (lf 811075) (lf 106994141370980030466244642) (lf 3482023)) (node (lf 1859747) (lf 5436448843) (lf 68727060930667) (lf 548894)) (node (lf 3288719399) (lf 133605092909203) (lf 136905641320661) (lf 13087801408))) (node (node (lf 5301854215) (lf 101717107875993) (lf 999919527894007962) (lf 3244363)) (node (lf 10537361555) (lf 56630687899719) (lf 1612345848116068390) (lf 3539321)) (node (lf 100616656707719) (lf 8781650092566125297862) (lf 16175194343) (lf 12214255651)) (node (lf 91880723694654925561987088) (lf 16443416725) (lf 136905641238745) (lf 1876163)))) (node (node (node (node (lf 1335443) (lf 15705350250) (lf 1335443) (lf 1335443)) (lf 133602945179827) (lf 66526426882133) (lf 1958111)) (node (lf 14161191059) (lf 2072769) (lf 15101321435) (lf 3490139)) (node (lf 53328528793629) (lf 14027399367) (lf 132506789404841) (lf 136349106503696)) (node (lf 12416524425) (lf 123709085573321) (lf 1085498367919587536) (lf 113261375242286))) (node (node (lf 22541666230281) (lf 2007221) (lf 119311441764505) (lf 3490073)) (node (lf 47830836371463) (lf 385055) (lf 123710025113761) (lf 3309929)) (node (lf 123705863938193) (lf 129206509478091) (lf 131407546245323) (lf 13087506460)) (node (lf 1417261) (lf 50033618231379) (lf 134156727894194) (lf 117659958689846))) (node (node (lf 24740957921293) (lf 31339772715033) (lf 51133398278219) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 1859779) (lf 8929278099347788546210) (lf 3391859)) (node (lf 1417385) (lf 14832771277) (lf 110016382146554406048989228) (lf 14630469662)) (node (lf 131403384971431) (lf 8929206032956583854226) (lf 134706483601589) (lf 123158187999296))) (node (node (lf 3288473613) (lf 136902151184565) (lf 68725718605901) (lf 3408207)) (node (lf 14698111115) (lf 98531217785703672605851654) (lf 127008828350631) (lf 3391869)) (node (lf 127005875364007) (lf 1071978771065200838) (lf 16040943823) (lf 1597603)) (node (lf 106114751783081) (lf 1540279456911376406) (lf 136905574121688) (lf 16241942642)))) (node (node (node (node (lf 188423) (lf 16913309820) (lf 188423) (lf 188423)) (lf 133602945163411) (lf 66526426882121) (lf 3260675)) (node (lf 12013756563) (lf 2072749) (lf 14967070927) (lf 3440993)) (node (lf 53328528793617) (lf 14564335817) (lf 132506789159081) (lf 100065759117336)) (node (lf 1400875) (lf 132505178595473) (lf 1085498367650955440) (lf 11677769774))) (node (node (lf 92919001391241) (lf 101717107957927) (lf 136903762043033) (lf 3490077)) (node (lf 118209782161559) (lf 1441187618644951072) (lf 123709622460577) (lf 3457387)) (node (lf 123708011454617) (lf 129207314800843) (lf 131407411962027) (lf 131951865233436)) (node (lf 1417387) (lf 50033618214931) (lf 68727597867123) (lf 15369420854))) (node (node (lf 918828892453732493) (lf 66524816023577) (lf 1558295504352788506) (lf 3195205)) (node (lf 7969822190145161576584) (lf 1679561) (lf 958565) (lf 3309941)) (node (lf 1876141) (lf 1695823) (lf 139104127639757) (lf 15435874334)) (node (lf 130853696299174) (lf 14564368595) (lf 9298262528114529304756) (lf 128655746220096))) (node (node (lf 26939175837705) (lf 136902151184537) (lf 68725987057693) (lf 3342675)) (node (lf 10478164982626875818004) (lf 127008023109831) (lf 1071984270166769830) (lf 3506557)) (node (lf 8486322024707362447522) (lf 62127843434573) (lf 16040714415) (lf 15033720928)) (node (lf 132504104607919) (lf 119311441748119) (lf 1121530463204868280) (lf 131955220676686))))) (node (node (node (node (node (lf 1138823) (lf 15369715802) (lf 1138823) (lf 1138823)) (lf 106114751733905) (lf 999917878962176198) (lf 208915598835804)) (node (lf 936845490254913676) (lf 1466523) (lf 139103053766861) (lf 3490135)) (node (lf 2214846491) (lf 7896134315035445444742) (lf 62129454243881) (lf 95667175669776)) (node (lf 11879653543) (lf 62127843434513) (lf 1657386792527921200) (lf 16241680498))) (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 12416622771) (lf 66526963769417) (lf 3482023)) (node (lf 46731190542357) (lf 16980123805) (lf 1585320401323098192) (lf 3309923)) (node (lf 35736342732817) (lf 50033081294923) (lf 9150666052578913616040) (lf 15369175064)) (node (lf 15772000427) (lf 123709085524113) (lf 1666395641519685682) (lf 133052584837166))) (node (node (lf 5033385995) (lf 101167352135830) (lf 123709622395033) (lf 3309861)) (node (lf 963870386017198226) (lf 581699) (lf 1013430876934635680) (lf 3408241)) (node (lf 1368227) (lf 8634004080183119200394) (lf 1062978719843958954) (lf 11677319198)) (node (lf 1417357) (lf 133605361361107) (lf 68727597867061) (lf 136351656640566))) (node (node (lf 5301854225) (lf 106115288719529) (lf 999920078253867162) (lf 3211591)) (node (lf 50029725442059) (lf 1630279) (lf 1892455) (lf 3449251)) (node (lf 100617059377319) (lf 131405666967751) (lf 9298226494919463764140) (lf 16912449566)) (node (lf 62125695672337) (lf 16443449557) (lf 1693419988130267192) (lf 13826023502)))) (node (node (node (node (lf 1204363) (lf 136354475212896) (lf 1204363) (lf 1204363)) (lf 8855234388183685070992) (lf 999917328870719638) (lf 16980549853)) (node (lf 5570224147) (lf 1581237) (lf 123709890863261) (lf 3391835)) (node (lf 1318945) (lf 7047028807) (lf 108807751456828358694338600) (lf 113259361976336)) (node (lf 12416589993) (lf 62128917192721) (lf 132507192074449) (lf 105564793733166))) (node (node (lf 13356032135) (lf 1515701) (lf 103971162662587912732344344) (lf 3326221)) (node (lf 30238247673863) (lf 532511) (lf 12986944727638820388896) (lf 3424615)) (node (lf 88521223381137) (lf 58829979607051) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 129204361715851) (lf 8855378520966094717072) (lf 134706483585203) (lf 12214362166))) (node (node (lf 13624500363) (lf 1515577) (lf 8265118743802991411352) (lf 3309867)) (node (lf 84626873552489231146975240) (lf 1630403) (lf 133606435250403) (lf 3506545)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 62129722712109) (lf 1597470)) (node (lf 3154468903) (lf 133605361344659) (lf 136905641320629) (lf 113262583201856))) (node (node (lf 5301985311) (lf 136901614297257) (lf 1810525) (lf 3293515)) (node (lf 10537361547) (lf 56630687948871) (lf 1612345298024710182) (lf 3187075)) (node (lf 127005875314855) (lf 999913480378728646) (lf 16175194319) (lf 12215148598)) (node (lf 106114751783085) (lf 1761367) (lf 136905641238713) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 16108003440) (lf 1597587) (lf 1597587)) (lf 16308936883) (lf 53332287348809) (lf 1949918)) (node (lf 10403111059) (lf 1482909) (lf 15101321431) (lf 3318163)) (node (lf 18144022437905) (lf 14564270279) (lf 136904835915977) (lf 10200793112)) (node (lf 15637881001) (lf 132505178595529) (lf 1085498367919587504) (lf 117659421818926))) (node (node (lf 40133852274697) (lf 1499191) (lf 136904298930391) (lf 3522841)) (node (lf 84022336846697872777953286) (lf 1581121) (lf 123709890961617) (lf 3359083)) (node (lf 123708011454621) (lf 129207314784459) (lf 130307900334283) (lf 119857237147676)) (node (lf 3288703019) (lf 63227757764691) (lf 134156727763122) (lf 119858981978166))) (node (node (lf 42333143965709) (lf 66524279136281) (lf 1558296054712647754) (lf 3522881)) (node (lf 119307817394327) (lf 696397) (lf 827491) (lf 3424627)) (node (lf 1482921) (lf 15906513101) (lf 139104396091627) (lf 15033171998)) (node (lf 96768768688294) (lf 1744981) (lf 139104933028053) (lf 12885729344))) (node (node (lf 5435957261) (lf 136901614280857) (lf 68725718605853) (lf 3440975)) (node (lf 981870491076804746) (lf 127007486189767) (lf 1071984270166999238) (lf 3416479)) (node (lf 127005338427527) (lf 1071978770998051014) (lf 16040943791) (lf 13825761358)) (node (lf 97318524493969) (lf 1540278906820018198) (lf 136905574121656) (lf 16644595832)))) (node (node (node (node (lf 581639) (lf 131956831289446) (lf 581639) (lf 581639)) (lf 16308920467) (lf 66526426882073) (lf 3293443)) (node (lf 14161240211) (lf 2072733) (lf 14967038159) (lf 3473761)) (node (lf 53330676293663) (lf 15638077641) (lf 136904835670185) (lf 105563317338136)) (node (lf 10994466657705893576714) (lf 132506252353741) (lf 1085497268139327664) (lf 15369355310))) (node (node (lf 900803498022609030) (lf 101717107957911) (lf 136904298930389) (lf 3522845)) (node (lf 118209782145171) (lf 12953526449) (lf 1013431976714764496) (lf 3506539)) (node (lf 123708011454609) (lf 120410416439435) (lf 1071986469458690250) (lf 136349911810076)) (node (lf 11611234445) (lf 63227757748243) (lf 66528306159701) (lf 126456051843126))) (node (node (lf 2080514059) (lf 66524279021593) (lf 121510733439179) (lf 3227973)) (node (lf 7969822190145161560200) (lf 1745097) (lf 1876195) (lf 3252619)) (node (lf 1876149) (lf 44535523139655) (lf 139104127639725) (lf 15704342558)) (node (lf 130853629149350) (lf 14832804051) (lf 9298276040562678857908) (lf 131954281152576))) (node (node (lf 44531361882121) (lf 136901614182553) (lf 68725718556701) (lf 3359063)) (node (lf 10478164982626875817996) (lf 118211393151111) (lf 1071983720075411622) (lf 3539325)) (node (lf 8486285992611741450374) (lf 53331750412361) (lf 8855513644349823500462) (lf 1876131)) (node (lf 132503030849681) (lf 122610110881943) (lf 2072701) (lf 123159664394326))))) (node (node (node (node (node (lf 1204359) (lf 131956025983066) (lf 1204359) (lf 1204359)) (lf 132504104607913) (lf 999917878962176150) (lf 208915598770268)) (node (lf 7674638256168252833928) (lf 1400987) (lf 139103322218709) (lf 3539287)) (node (lf 2080595991) (lf 8486430125394151096454) (lf 66527500755017) (lf 100065222246416)) (node (lf 12416524455) (lf 62128917192781) (lf 1657386792527724592) (lf 16644333688))) (node (node (node (lf 13355786375) (lf 138554572243056) (lf 13355786375) (lf 13355786375)) (lf 1482931) (lf 53332287234073) (lf 3514795)) (node (lf 954862087519248530) (lf 1135012671294636188) (lf 1585320401323098144) (lf 3342691)) (node (lf 53328528777233) (lf 58829979623499) (lf 1925227) (lf 136349643374616)) (node (lf 129204227498123) (lf 132505178546321) (lf 1666395090623021106) (lf 136351119769646))) (node (node (lf 11476770955) (lf 828762948696850582) (lf 136904298930329) (lf 3326245)) (node (lf 1253401) (lf 614467) (lf 1859683) (lf 3441009)) (node (lf 1400995) (lf 8634058123378647646346) (lf 1071985919098699946) (lf 12214255646)) (node (lf 1941677) (lf 133604958691475) (lf 112434676543674628493180980) (lf 138550679928886))) (node (node (lf 5301985297) (lf 106115288719513) (lf 999920078253801626) (lf 3457353)) (node (lf 50029859659787) (lf 47834058006599) (lf 1612345848116297798) (lf 3473785)) (node (lf 96218610196615) (lf 122609439695047) (lf 9298240007367613317292) (lf 11677319203)) (node (lf 62125695639569) (lf 16443482325) (lf 1693419988130136120) (lf 14631329882)))) (node (node (node (node (lf 1335435) (lf 138553498501216) (lf 1335435) (lf 1335435)) (lf 1466419) (lf 1777753) (lf 16980484317)) (node (lf 10134659219) (lf 1581229) (lf 8265136760400524181660) (lf 3440987)) (node (lf 18144022470681) (lf 7047159881) (lf 136905372803303) (lf 123154966773776)) (node (lf 11879653513) (lf 123709085573325) (lf 132507057856721) (lf 11677491246))) (node (node (lf 891803995751907463) (lf 16443187381) (lf 123709622509781) (lf 3211535)) (node (lf 47832447000599) (lf 450607) (lf 123710025212113) (lf 3457383)) (node (lf 106113677893785) (lf 99739700883462732043010058) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 15771984011) (lf 8855446076609772716176) (lf 133605898215603) (lf 13087719478))) (node (node (lf 909820593553113227) (lf 31339772813337) (lf 9150562459341049888920) (lf 3211569)) (node (lf 84628054144109948558278664) (lf 1663171) (lf 8634112179769926238370) (lf 3539313)) (node (lf 1384611) (lf 14832738507) (lf 68727060930637) (lf 13825064990)) (node (lf 385063) (lf 8043744303020015894674) (lf 139104664576213) (lf 117660629778496))) (node (node (lf 9961593105864873558022) (lf 136901614297241) (lf 68725987057755) (lf 3342667)) (node (lf 14698127515) (lf 47834057990151) (lf 128108608643239) (lf 3219847)) (node (lf 127004935774343) (lf 1071971074416656582) (lf 16175194287) (lf 12885426211)) (node (lf 97318524526737) (lf 1540279456911474758) (lf 136905641107641) (lf 15705071722)))) (node (node (node (node (lf 873787397950750854) (lf 16242221170) (lf 873787397950750854) (lf 873787397950750854)) (lf 12282388627) (lf 66526963769431) (lf 3162371)) (node (lf 12013723795) (lf 2072757) (lf 15101321423) (lf 3375457)) (node (lf 53328528793625) (lf 15638012103) (lf 136904835915945) (lf 10939990040)) (node (lf 15637749897) (lf 132506252353743) (lf 8892402629997261095088) (lf 119858445107246))) (node (node (lf 92918464454791) (lf 3691405335) (lf 123709622509721) (lf 3244315)) (node (lf 100615582834835) (lf 4362543153) (lf 123709890961569) (lf 3391851)) (node (lf 106113677861009) (lf 120410282221707) (lf 130307900334251) (lf 123155772080156)) (node (lf 7315267629) (lf 47834460741651) (lf 133605831098546) (lf 123157516910646))) (node (node (lf 9887797121270329483274) (lf 66524816023605) (lf 1558296054712647706) (lf 3547567)) (node (lf 7969822190145161576596) (lf 11953940565911115726914) (lf 860261) (lf 3473779)) (node (lf 1876137) (lf 15906611405) (lf 132507057873101) (lf 827422)) (node (lf 1071953480082866342) (lf 7852433491) (lf 136905641074869) (lf 15369502784))) (node (node (lf 3288473609) (lf 106115288604825) (lf 68725987057749) (lf 3457359)) (node (lf 1286173) (lf 127008023060679) (lf 1071984270166999206) (lf 3441021)) (node (lf 127005875298439) (lf 1712209) (lf 16040911055) (lf 14362632278)) (node (lf 132503030849705) (lf 122610110882003) (lf 136905573990584) (lf 16913031292)))) (node (node (node (node (lf 2617434119) (lf 131957099724906) (lf 2617434119) (lf 2617434119)) (lf 8929043885775664726162) (lf 66526963769429) (lf 3326211)) (node (lf 14161436819) (lf 12953493661) (lf 1008928926708973774) (lf 3490145)) (node (lf 18143888220177) (lf 15638143177) (lf 9150666052579048063176) (lf 13087473688)) (node (lf 11745468587) (lf 123709085556881) (lf 1990771) (lf 126455514972206))) (node (node (lf 1138699) (lf 101717107859607) (lf 123709622493337) (lf 3178789)) (node (lf 118209782145159) (lf 12953526433) (lf 1013431976714764448) (lf 3309933)) (node (lf 1008894837687255184) (lf 129206509461643) (lf 1071986469458690218) (lf 138548935098396)) (node (lf 15906218155) (lf 102158438020455122562727954) (lf 68727329415253) (lf 128655075131446))) (node (node (lf 5301739531) (lf 106115288719541) (lf 122610245066955) (lf 3293509)) (node (lf 1269787) (lf 1745101) (lf 1908965) (lf 3375481)) (node (lf 1026919682631073954) (lf 1504246261309063238) (lf 130307900154029) (lf 16107044894)) (node (lf 1450033) (lf 16443416787) (lf 2039929) (lf 133053792796736))) (node (node (lf 114910844559497) (lf 7084382990303170461848) (lf 68725718491165) (lf 3408215)) (node (lf 10478164982626875768844) (lf 127007486173319) (lf 1908841) (lf 3383707)) (node (lf 1384489) (lf 62127843434569) (lf 1974385) (lf 15436374118)) (node (lf 106114751766673) (lf 119311441649815) (lf 68727329366109) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ae0f181e90f19 0x20ac38281e10e11 0x20b61c0835e83c3 0xdc2417c31b05c5) (w 0x1622418c3750626 0x1bfc35441e183c2 0x18a631486549067 0x1b1a32ac6e50dc5)) (q (w 0x20de37188358dca 0x1e2a41cc4cd09e9 0x1a6a41dc2ab0552 0x20fe371883d8dca) (w 0x1b7a420c5010bc5 0x1bfc34b48438dfe 0x211e41986de908b 0x2126280884109ce))) (q (q (w 0x53432f86950c89 0x1894357484b85ae 0x213e19d8462909b 0x20ba428c18b0a49) (w 0x1bfc3614853869a 0x215e0d581dc90ab 0x216605c81710491 0x1d1242dc2e506e5)) (q (w 0xac43a4485d8356 0x14040f0485f8f56 0x47408c870e83c3 0x52410e80168233) (w 0x218611785dc8e1f 0x160c431c8550d51 0x17a441b858490cb 0x762433c54b0a02)))) (q (q (q (w 0xf6c429486983e2 0x119c23284bf0982 0x5cc27b486b8926 0x21be138815e90db) (w 0x21c637986f50d31 0x18ac37848738952 0x21de350869e90eb 0x17ea43cc6cb0ced)) (q (w 0x138c40c827b088e 0x81c161487b89be 0x19e6350867890fb 0x21fe07580ed002d) (w 0x1a5c440c6ff0d15 0x1f9c3bc80169107 0x1f9e44086f08ef3 0x1fde3c487f7002d))) (q (q (w 0x1dc63e58771002d 0x1dee3bd87e9002d 0xb8a3f4c2fb06d5 0x21ba245c48b090e) (w 0x15ec30a486f84ee 0x1f342bd878c910b 0x22261c782e2910f 0x118a3bec77d002d)) (q (w 0x1a02445c2cf05a2 0x1bfc33e488d8dca 0xfcc448c6df111f 0x1ebc3b680169127) (w 0x225e4478696912b 0x57a44cc6f50de5 0x1a7c254489b8316 0x7cc0af46278c4e))))) (q (q (q (q (w 0x1db43c5889d851a 0x1e523b6c1c10f76 0x7043ff8777113a 0x1ea40f6815e913b) (w 0x1ea244fc81b0f12 0x57a44fc89f03e6 0xb5a3bbc7ff0eee 0x1e240af47ff8cb2)) (q (w 0xac43a247899036 0x1d1a451c78b1143 0x228c452c2b3055e 0x5343108646914f) (w 0x191e0d481dc8c43 0x1852454c2a90e8d 0x173444d48ab892a 0x5142fb85f909c6))) (q (q (w 0x22b627185b29137 0x22be16682d10819 0x150a458c2af0f19 0x22341f948b38356) (w 0x22de43a8670916b 0x76a45cc4cd0a7d 0x1bfc33848bb82e6 0x1a3245fc697117b)) (q (w 0x230633f868d8dea 0x1a0a461c2fb06e5 0x23161f984eb109a 0x17e4119819102bd) (w 0x90a463c1c10bee 0x21ec46381450292 0x4ec16185df088e 0x404053487b84ce)))) (q (q (q (w 0xc22080c23107d2 0x23c0804231859a 0x231e37286748203 0x23260b9857909f5) (w 0x5a465c17303b9 0x23362bd874d0c8e 0x1d12467c3b90fbd 0x1e32155c7490556)) (q (w 0xaae15582ad0566 0x191a468c50109d5 0x1e4400b48d38c26 0x1dd400b48d58ed2) (w 0x13243ae47758fca 0x8a405347e58ec2 0x137427185b08453 0x23660d481d891af))) (q (q (w 0x166a46dc14502f9 0xc7429148dd8316 0x76a46fc5990b2a 0x17d2470c16503e6) (w 0x912471c4df09c6 0x239e05b88e5842e 0x23a618d831f0b35 0x1e9a312c6250d91)) (q (w 0x200a475c795082e 0x200e39b880f08ea 0x203e0dd81c70a85 0x23b627083550acd) (w 0x1b7c35ac6ff0d69 0x1b5637286d491df 0xdca478c6ff0da1 0x61c0bd42fd85fa)))))) (q (q (q (q (q (w 0x23ce47886c282f7 0x17a243ac8750da1 0x188c37b48f58dbe 0x1592311c6e30c0a) (w 0x226437048f789c2 0x23ee0cf81d891f3 0x18fc30bc6ed0c2d 0x179a47ec14d0006)) (q (w 0x16ec3b145bd8b7a 0x240637a86d291ff 0x240e2d188f10dbd 0x1b4e36986f50d55) (w 0x1b1247fc8ff0ec9 0x16e430149059132 0x1e2c128878c920f 0x24262dd860484a3))) (q (q (w 0x13460a584dd09a1 0x151a485c47b0c01 0x19c2486c0490096 0x6ac0ec485590aa) (w 0x24460788464921f 0x762489c6cb0d75 0x245e0dd89158382 0x1ada48cc18503b1)) (q (w 0xf7c1e846b78dea 0xb3c168846a9237 0x19a63768668923b 0x1f7248fc3970979) (w 0x152c30349218b36 0x24960cd828a9247 0x11aa493c88f0d85 0x152c2c349298792)))) (q (q (q (w 0x24b637286ac9257 0x24be2bb82fb06e9 0xb8a3f4c5770fd1 0x120c23149318906) (w 0xa4016840c9267 0x24de02481d8926b 0x148a421c8430ce1 0x24e62c985990322)) (q (w 0x24ee1f2832105c5 0x185249ec3630c29 0x110c171493f8ada 0x18ac36885a09283) (w 0x250e42384e88da3 0x17cc2fc822f0bb5 0x251e37a867e928b 0x25260e081bb03a9))) (q (q (w 0x14824a5c5f70fc1 0x25362f985f7032a 0x23b21c9c3931111 0x15ec1ba4889838e) (w 0x9140c388da86eb 0x5a4a8c24b129f 0x101238bc71f0e2e 0xb0a38fc4c306ca)) (q (w 0x5641068953845a 0x1bc4303495582aa 0x185c32c462b8c56 0xc430bc2d70006) (w 0x34c05280a1006a 0x133a08fc11f01a2 0x17724abc5790aea 0x256e30689598466))))) (q (q (q (q (w 0xb8a0a7c14f002d 0x864125495d8746 0x130c1a984be92bf 0xb6c16f844f12c3) (w 0xf942b1861092c7 0x864145456385c6 0x97c0be824292cb 0x704161496782aa)) (q (w 0x130418d84be92d3 0xb8c1f286108637 0x133a2c5c39d0b16 0xc5418244cf89ba) (w 0x25b61c684aa92d7 0x57a4b7c6a10d99 0x92c11681a5030e 0x25c610c828b048a))) (q (q (w 0xdaa4b9c3e70b61 0x17da1b5c5730676 0x22e24bac5f3032a 0x2fc00b48b98ae2) (w 0xd3c2324977817a 0x8642db497988d6 0x13ce27984d092f7 0x25f609e839f0981)) (q (w 0xce019825d01a5 0x25fe192832b0c2d 0xd124c0c4cd0b61 0x260e23284630096) (w 0x184411681c702bd 0xeb24c2c5f712ea 0xb7425e84bf0266 0xd5c2b2498785be)))) (q (q (q (w 0x18ae315868a8acb 0x14a24c4c2070b29 0x143c2cd498b8a96 0x225c255498d8c26) (w 0xecc30b498f87e6 0xfcc1f780b11323 0x26461dd89909327 0x13b4273850502c5)) (q (w 0x1a44083845682c7 0x19240b186af0d96 0x25fc30e83d90d2a 0x2cc4c889930006) (w 0x2ce192832b05da 0x58e222843f05c5 0x2572192c43d1281 0x38422c43d9873a))) (q (q (w 0x70c2b246498652 0x1a422b2c59b0b26 0x116235dc6bb0d96 0x24640ee494188de) (w 0x220c25349198af6 0x25bc34f495d88ae 0x265610c85b29327 0x6142cd860b0acd)) (q (w 0x265e309817902a6 0x17e44ccc55d0bb9 0x265c0b6823b02be 0x13dc2d885b70456) (w 0xb7418b8313079e 0x184c29f830512d6 0x15642924997899a 0x174c2e5815f1337))))))) (q (q (q (q (q (q (w 0x57c2fb899a933b 0x16cc1ed82130476 0x62c171899d0b62 0xf3c20189709337) (w 0x267e3c8879d0ed2 0x16dc115899902bd 0xb7428a899f0b62 0x13f40c581791336)) (q (w 0x1e443ce876909ea 0xaaa4ccc4cd0c26 0x267e396899b8522 0x1a2c4a089a181c2) (w 0x11bc30086f10dfe 0xb8c2dc85cf0f52 0xbdc3a285b10f32 0x26644cb8401092a))) (q (q (w 0xce402585490f2e 0x14fc191833f0682 0x1e443ce87690a8e 0x250600684cd0c26) (w 0xd7a4cbc2b10f15 0x1c1245fc4ab117e 0x166c3d1499980ca 0x268e3098377070a)) (q (w 0x8944d2c55902bd 0x269e2fb8975129a 0x26a63c6827902bd 0x20f6340883d094d) (w 0x1a7c280896f0b05 0xddc1cd84ab0f46 0x1e643cf861306de 0xa94444496f892e)))) (q (q (q (w 0x10c44d385b4854b 0x45c3a249a78b96 0x172c4c089a69357 0x269e0d789649303) (w 0x1c6405d84330811 0x26b64d388a28867 0x5b44d7c51309ed 0x174c2e7815f0ace)) (q (w 0x13344a085b1034e 0x184c16f879d0ed2 0x26ce10c85b49363 0x1c6434f8429094d) (w 0x181405d86fb0d42 0xf942e784090f52 0x1cb42da84710b72 0x1e443b4887f0432))) (q (q (w 0x12543cc84990f2e 0x10244d584328813 0x26043d38307135a 0x1da424e84950f32) (w 0x228c4d887910f3a 0x1a9426584e68813 0x26062e589b28867 0x11bc30085b91365)) (q (w 0x155435087a90df6 0x25bc25583af0d3e 0x126c3cb82df0a92 0xebe1bb84970f32) (w 0x1e34396839b0549 0x46c08e81130e0a 0x26043d388eb075e 0x125c1b787450f32))))) (q (q (q (q (w 0x3cc24f42a58c26 0x4ec061439b8942 0x81c13282c3048a 0x203c153856702be) (w 0x8642da85d30b9e 0x1e6430982df10fe 0x1e443ce87690736 0xc244d682a5001a)) (q (w 0x228c4d887910812 0xa9402589ac854b 0x16dc29b828a854b 0x1c3c2db43098e1e) (w 0xc263c883088737 0x86c184809512a1 0xe6c26688a10f16 0x1da43c882a5002e))) (q (q (w 0x1ea414e872c8437 0x265a152c46f08e2 0x228a184c7450432 0xebe2e5839b9366) (w 0x14dc145899b01e9 0x1c002897b0432 0x5ac13582488813 0x1d1420489968943)) (q (w 0x102410d487f8936 0x10263a289970932 0x5ac2e9880f02bd 0x25be10c895f0b6a) (w 0x1c62330c66105ad 0x32c08680d781ae 0x129c1f9824d1303 0x1b8434c867f0bce)))) (q (q (q (w 0x11bc30086f30dea 0xf942e783eb0f52 0x251c1f949ab8b72 0x26ac30080a90de6) (w 0x16e42e787a908de 0x26ae3788602928f 0xfcc3d4867d0dfe 0x16d405485b90b9e)) (q (w 0x1e743b4821912de 0x2e44b749ad8a92 0x1da44d6841d0e32 0xbb43a289970f3a) (w 0x21fc3c984090f2a 0x86c30983af0f4e 0x25ec4cb44098f3e 0xa44396487f8e8a))) (q (q (w 0x21fa4d6c47b12df 0x26ba204c4090a6a 0x5be0af856702de 0x13d429ac02d09ed) (w 0x173c0b78153133a 0xb7c26685b10ba6 0x1da4309821b0812 0x15cc30a421b8f3a)) (q (w 0x25d44d2894c8813 0x139c42385e8933b 0x219427348478a02 0x26962c785f290cb) (w 0x16c44d8c5310c29 0x14041c08864936b 0x26e63508684936f 0x1cb24ddc1af0e1d)))))) (q (q (q (q (q (w 0x4e41d649bd88ea 0x26fe2b484bd097e 0x270638280650e89 0x5a4e1c86f0585) (w 0x101c1838097067e 0x14cc30a49c5880a 0x210441b8582938f 0x20de3cf87a30a02)) (q (w 0x272641d82930f19 0x101a4e5c0e10e89 0x25ea4e6c4050056 0xea44e049cf8b56) (w 0x26c64d885b693a3 0x86c4da821b139e 0x26d617687928437 0x1a0a10dc21b1145))) (q (q (w 0x12924e7c3f30d96 0x1a3a4e9c5831326 0x181a4eac6e30dca 0x275e34f86a10df6) (w 0x129427f840f0bf1 0x15cc3c983810b06 0x20ec3c6861504f2 0x276e2b9837093b3)) (q (w 0x27764e683070809 0x4340ef80850e09 0x92203cc58700f2 0x9b42fc49df8056) (w 0x89441d89a893c3 0x103c4e984ff0bea 0x1e8c3ce8769129a 0x103c27f89d29353)))) (q (q (q (w 0x278e4a6826d0bea 0x44c44d840f094d 0xa44132872d0486 0x1e2c146815f0bba) (w 0x1da43a282b10556 0x1bcc37a86990f3a 0xc242da85b90c02 0x1ea42af854908de)) (q (w 0x1e4410d82e30ab6 0x10d44a649e58f3a 0x27a621a84bc93cf 0x9144f5c02911b5) (w 0xc244d849ed8486 0x103c4e786ae9363 0x58444d80a909da 0x57c1368243048a))) (q (q (w 0x5544f549cf8b9a 0x21842ee8243048a 0x131c158878b139e 0xbb418485b50b6e) (w 0x12543c987450f2a 0x27943cc89b1092e 0x1e7c2ad855f0ed2 0x1e743c8821b05c6)) (q (w 0x16dc14485469363 0x27be27f886493cb 0xc242da89cf132d 0x279426389b70f4e) (w 0x1e643c9874505da 0x1264249849b0f2a 0x1e5c23184690c26 0xd442a487691362))))) (q (q (q (q (w 0x1e7c3d1855f06ae 0x1e4410d82e30aae 0xe044e949b18f3a 0x13dc01689ba93cb) (w 0x177428b84f513e3 0x16dc2a3822b02be 0x26c426685710b62 0xb8c1a8855b0abe)) (q (w 0x1e443ce87690436 0x26a62d689a88437 0x1bd434c86c513b1 0x1734300815f0de6) (w 0x26c63ce87690b72 0x185429889a90b65 0x276c3c983811362 0x26a63d1821b0a92))) (q (q (w 0x16b410989e302bd 0x1a6420784a49363 0x9b437a82431136 0x1734300815f0de6) (w 0xe044d885b30b72 0x1da429885730f26 0x1e8c10d85490f3a 0x276644184a89363)) (q (w 0x11bc4d489b10c29 0x156c1aa855f0f52 0x278e1ef894c9363 0x1e744d882e307b6) (w 0x1d124d8c21b0f22 0x1a7422b84a9020a 0x160c36486cb0d22 0x11bc2b987930702)))) (q (q (q (w 0x15242ad87a90c2a 0x1e9c280821b0762 0x1e7c3d187991362 0x160c49383ee93e7) (w 0x35a493c38105da 0x2a44c040cb8196 0x17a41f884ab049a 0x1b2c37386830d3a)) (q (w 0xdc41bb85830d92 0x23ac49387930ae6 0xf0c1f083db0f2a 0x1e9c28089f305c6) (w 0x1e443ce87a31362 0x1e7c10d83b10a92 0x15a430a40d78f32 0x35e4e380d71303))) (q (q (w 0x1a5c36180790955 0xe041f7867d0dfe 0x17e426589ee80f3 0x57c34a827d0d4a) (w 0x1c6416b85cd0cbe 0x105420c8411129a 0xbb403c840f082b 0x1e3c2b987930702)) (q (w 0x1e743cd87690ece 0xec42a485270b3e 0x26c63d1879f0436 0x11ec06c80b91351) (w 0xe4077872d014e 0x57c024827d002e 0x1da42d485cd0a8e 0x103c1ab8467079a)))))))) (q (q (q (q (q (q (q (w 0xbb403c84190e32 0x157c4d883710f26 0x156c3d483510692 0xd541ac85570f46) (w 0x1e743c883c505c6 0x1e542a483b10f3e 0x86c06b87970792 0x1e4207894d0f32)) (q (w 0x26c41b8879305da 0x1e8c1a883490abe 0x1e543cf835506b2 0x15241d887990792) (w 0x1e5c1e282e30aae 0x1e743c8821b01ae 0x249c4ed87928073 0xe43d388eb0a02))) (q (q (w 0xd442ab83550f46 0xf241e2879505c6 0x1e743cc80d70f2e 0x86c1d885490f22) (w 0xd5425e40398f3e 0x10d406bc2e306ae 0x241c2d949278786 0x1bc44518219120f)) (q (w 0x103c1f7867d0dfe 0xd5c1aa87a9097a 0x1e541d885490ab6 0xc944f149a98a62) (w 0x26d44d449b185c6 0x26c430a87950ae6 0x1e4410d8039124e 0x12f2493c79f0f3a)))) (q (q (q (w 0xc941ef83dd134a 0x1e74493855705c6 0x249e01c821b0f22 0x16ca4acc79d12b1) (w 0xb7c4ac89a58612 0x14c62ad853112b3 0xb5c35186ed0cb1 0x139c1bf85c30996)) (q (w 0x1b7c35885831082 0x1a1437f86a10d86 0xbb428083ef0cfa 0x249c29886148cb3) (w 0x1a8e09e82aa8a63 0x26a625f8927875a 0x18542b989b5897a 0x14c417183db07ba))) (q (q (w 0xe410d87910f3a 0x41422b40399302 0x1a6434581058952 0x1bcc37886f50dfe) (w 0x1a4434e81048a63 0x14042c186c90d96 0x18042dc894d0f4e 0x156c3d4846f0a62)) (q (w 0x1e4c3cb82e30702 0x12641e183f70e8a 0x15243c8879d093a 0xe43cf821b0762) (w 0x25c43c541058f46 0x1d143ce87690562 0x44c081872c8a63 0x2742984103821a))))) (q (q (q (q (w 0x126c345c3cf0132 0x41401c821b0f22 0x105447546c985be 0xe041768079081e) (w 0x157c1ac86c90f26 0x1d9c3c7834906aa 0x167c3ce879b0ed2 0x86c1d885490a4e)) (q (w 0x4143ca87a30f3e 0x10560e38566820b 0xaaa364c79d0bfa 0x271e3d489718526) (w 0x139a082c1050d92 0xb7c34546c98a02 0x1254249821b0f22 0x278e01c81050f32))) (q (q (w 0xdec34088350b05 0x1404176865907de 0x131409c87048cb3 0x125c3c983771346) (w 0x19c4191835e8273 0x1b0c26386ff0a8e 0x1c6409c858310ca 0x70c0df8659083a)) (q (w 0x1d9c3c785fd0ace 0x1524293879d0f36 0x125c3c982ed0c26 0x1e8c28084950f2a) (w 0xf743d3851f138e 0x278c17189b107b6 0xec42cf87910f3a 0xe408287990436)))) (q (q (q (w 0x8b44ce41058f3e 0xf7c1ed87690bee 0x1e44082855705c6 0x270a09cc21b0f3a) (w 0x1e3438287190416 0x43408e811b022e 0xfc232cc79d0ed2 0x41c340c69b111a)) (q (w 0x20d632c895d094e 0x11bc09c88eb0e8a 0xf143cb85590762 0xf0c3ca85550f52) (w 0x1e44082855705c6 0xaaa09cc21b0f3a 0x26762fb899d04e6 0x57c4d1c2650485))) (q (q (w 0x131c276828d02c2 0x1ac415582190b66 0xfbc3c586850d42 0x1d143ce87690562) (w 0x13142c882c29387 0x1c64155886f0276 0x26743d389c3083a 0x1e6424b879305da)) (q (w 0xe41d887690272 0xf741ef83db0ab2 0x155c17183c30f2a 0x86c3ce8791020a) (w 0x15c430a40398f3e 0x17e209cc039020b 0x21be28b84f7030e 0x1734171855f02bd)))))) (q (q (q (q (q (w 0x21bc2fb899d87be 0x27924e1c571099a 0x127427a879309fe 0x5b427b49e38802) (w 0xf744c249e58a2e 0x156c2e482e307b6 0x4340438704930b 0x1a6425284a7071a)) (q (w 0x11bc30086f30dea 0x151c1448466810f 0xf14171835106ae 0xb5a4f7c571099a) (w 0x21bc4ce465d8cba 0x103c01c8571099a 0x1da43ce87910436 0x6240c2808693e7))) (q (q (w 0x145c1aa835909ee 0x16e41ef899d05c6 0xe42b884cd0a92 0x1e4410d89850f52) (w 0x1052043c7690f3a 0x27c4f183cf05be 0x13342a480870b66 0x4e43d180390ae2)) (q (w 0x26143d4846f08a2 0x1da43ce87910436 0x9ec41d878c810f 0x1e5420c871904de) (w 0x57c2af82e30786 0x21bc4e185b3044a 0x1334043840f13e6 0x1e4410d80390ae2)))) (q (q (q (w 0x2672043c7690f3a 0xc142d984f50a2e 0x15c42668007013e 0xd0c0028940882b) (w 0xb7c2b381bf0a8e 0x125c24a8415079e 0x133422880870f32 0x86c4c280390ae2)) (q (w 0x4e43b4879d0f22 0x105611385b2810f 0x13d428b899d02be 0xec42a4807905ca) (w 0x86c01c8571099a 0x25063b4879d0f22 0x270c38c827502bd 0x2504207841910de))) (q (q (w 0x1e4c1aa855f06b2 0x126c3ca82e30f32 0x1e5c1e483c50926 0x1e743b48139010e) (w 0x15c4266821b0f22 0x1802043c7a30072 0xc1213ac583120a 0x13dc0168017067e)) (q (w 0x6fc292854709ea 0xc124a0c57102a6 0x261627a84f7005a 0x214427e499d89fe) (w 0x241c3d4485189ea 0xb8c1e7855b013e 0x86c2a487910f3a 0x241e2288039099a))))) (q (q (q (q (w 0xf1c4a089710acd 0x1bfc378890705be 0x1e5447583ef0cfa 0x1e443b481390802) (w 0x2144172821b0762 0xe42668571010e 0xdc44ce49078f3a 0x27bc2d985b90bc6)) (q (w 0xb8c1a883550792 0x25062668571078a 0x250424d80790f25 0xd6433e86ff0dbe) (w 0x23ac17183ef06aa 0x1e5c1e483c50f2a 0xec42a48791120e 0xb943d387a30436))) (q (q (w 0x13342b8808710a2 0x35a03cc79d0072 0x1e7420083c307f2 0x151a06bc21b0f22) (w 0xf7c1a185b30506 0x1400383cf05be 0x35c09c8497060a 0x214410d879108a2)) (q (w 0xe42668571010e 0x35e03c87990f3a 0x55400b85250a69 0x151c23385dd0092) (w 0xd442ad83570b66 0xf3424982e313de 0x1e6406b8797078a 0x1da4043885100f2)))) (q (q (q (w 0x133410d87910f3a 0x17ca03cc0390ae2 0xcfc1b840878a1e 0x144c10a815e81af) (w 0x4e62b884cd130a 0x1e6423788eb1069 0x4e408284970e8a 0x1e5c3ca85b3010e)) (q (w 0xf141e183db07be 0x15642ab87a905c6 0x1e743b480790aaa 0x133410d83b10f22) (w 0xf7c2f940398072 0x103410c80c080f3 0x16d42dc86048273 0x1a7c35086fb0272))) (q (q (w 0x272209cc46f094a 0x1ea42e485b50432 0x10ec20783070272 0x1e4c1c0879113ba) (w 0x257a09cc5730f46 0x24d4451821b817e 0x2f445141398272 0x4e40038307081a)) (q (w 0x184209cc7910ae6 0x4e430a443b8b92 0x103407989768273 0x24d410d4535860e) (w 0x1da4450878b0a6a 0x118c1a989db0f22 0x4e43cb8979066a 0x4e63ce879105c6))))))) (q (q (q (q (q (q (w 0x15cc1c9833306e1 0x4e43cc843513ba 0x4e63ce879105c6 0x90c14783fd1135) (w 0xaac10c8269048a 0x86e3a282b10f16 0x44c3a241398272 0x20d619a89328a6b)) (q (w 0x131c2da828f139d 0x241e155897b0432 0x187428186950865 0xeec00d80031322) (w 0x20b41f783f30656 0x1bfc35886710cfa 0x129434f86970d42 0x1482195c38105da))) (q (q (w 0x24ce2fc84338316 0x10243c982ed120d 0x1e543cf879d0ed2 0x1c1249ac8a30272) (w 0xe7c4e041338266 0x84c2da4941897a 0x239c226499d8b9a 0x90c014889b002e)) (q (w 0x6940d78269048a 0xac43c582ab0432 0x125c19987450a86 0x1e743c882e30ed2) (w 0x13124e1c6130072 0x4ce1bb83850266 0x1d1415889070f15 0x1da44e1879305da)))) (q (q (q (w 0x1e7c09c87950f3a 0x225c2524139926a 0x197c16b490787e6 0x139c34a82e9126b) (w 0x16c40a684c70c8a 0x16e42e185c50302 0x1b3442085e90b12 0x1a7c35086e90d62)) (q (w 0x14044e984a50aa2 0x96c38c49c38702 0x16dc11585dc939f 0xa342ee49db8b62) (w 0xac43c582190b6a 0x17f43ce87450556 0x91209cc9c70272 0x178a4f1c0bb04ce))) (q (q (w 0x278c38c49ef907e 0x27ce21a89dc93c7 0x265a4fac9810271 0x14640dc815f133a) (w 0x150c4cbc5930b32 0x15a419983910e8a 0xe43c882e30272 0x26624cec7690f3a)) (q (w 0x86c4fa49f78742 0x27d4228899d093e 0x173411385b48437 0x1464155820102be) (w 0x86c1ce85930b32 0x1e4417180390ed2 0x86e09c85690f3a 0x7c1dd83b312fd))))) (q (q (q (q (w 0x13b41af83ef0a0e 0x1ac4338867d09ce 0x1a7c34b86a10dfe 0x7e17684a5120e) (w 0xe861d089c10f25 0xe410d89390722 0x15a43ce879105c6 0x1da44cb421b8272)) (q (w 0x1e4c3a289f70f3a 0xcd42a186150936 0xe8449c43918ad2 0x1e5c1c889f50936) (w 0xb8c09c85690436 0x4e601c87910f3a 0x1c1210dc40913b9 0x47408d878d0416))) (q (q (w 0xe4635086928417 0x4e21d0c0f308d5 0x15cc29e43af875e 0xece4e689dd138a) (w 0xeee237854f0655 0x251c1dd89810f45 0x23ac204879305da 0x1e3c2d583b30f2a)) (q (w 0x1e443cd87690ece 0x1e9c01c85270b3e 0x1ea41f2879f075e 0x24e21d9c1390b9e) (w 0x21241bb87a30ad2 0x1e5447582ed003e 0x131c204879313ba 0x1e3c23783b30b6e)))) (q (q (q (w 0x1e443ce879b0ece 0xebc3d3879f0072 0x173c3d483e50b72 0x210c42043b38272) (w 0x2a40654507905a 0x1a0c2f383f3049a 0x43437f86cb0dbe 0xd7c45f86710cee)) (q (w 0x1e8c2b4893906ee 0x1e5447582ed0a0e 0xc8c19d879313ba 0x1e741d9879708c6) (w 0xebc3d380390f22 0xfac1f285b90f3e 0x86a065c13907ce 0x224c2f1421b8f22))) (q (q (w 0xbb4280841d0156 0x1e4c3d187190e8a 0x18542b98569137e 0x1e6410d87950767) (w 0xebc3d382df0196 0xf9c1f285b90f3e 0x153c4e940cb8272 0x164e09d82aa8437)) (q (w 0xd0a065c0cb0735 0x19c629f853d009a 0x1bd427f86e10bc5 0x181410486f30b2e) (w 0x1afc2a981b302be 0xb5c382865f0d2a 0xddc1be83790706 0xeec26387a3003e)))))) (q (q (q (q (q (w 0x1d9c3c787930ce2 0x1e443ce879b0ed2 0x7e23784510a4e 0xde623786f70c09) (w 0xdf63cf86c90f45 0x14044e183810435 0x26dc2ff88488437 0x1ab21ddc2ed0436)) (q (w 0xea44cc4553918e 0x1aa22ffc9390b2f 0x196427384ab108a 0x237c2ca815309fe) (w 0xeb232fc79f0f3a 0x131416180dd00fe 0x1e2c38c813b04ce 0x212415582b1083a))) (q (q (w 0x1e4c17687450f46 0x1d1426385ff0f3e 0x124c24b87930ce2 0x184c3d387910f3a) (w 0x131c191853c8bff 0xeee17683bb0a0e 0xb7c2cf801f128d 0x1ea42e985b907aa)) (q (w 0x7e3c982ed0b9e 0x22fc08181bd0cb1 0x14fc29e832308c2 0x57a081c7450c26) (w 0x131c32f82090406 0x7c3cb87450206 0x1e8c49c83770756 0x1e3c3c982ed0776)))) (q (q (q (w 0x1e743cd87690ece 0x1e6447586130f3e 0xf9c2e787a90bfe 0x16e42e983e507d6) (w 0x1e9c06587950736 0xebc01c813905be 0x1b8c3728378803f 0x40e3cf87a31082)) (q (w 0x26240c2824304a1 0x13fc2ca81b902be 0x1ba42f385e3049a 0x14f434f85ab0d42) (w 0xddc1b084a50a86 0x1e5c23781031272 0x1e64475801f0936 0xfac1f387a90bfe))) (q (q (w 0x16e42e983e50b9e 0x1e743b487950736 0x1e9c065861305be 0x7e01c8139075e) (w 0x1964105815311bd 0x278c3c541038f3a 0x86c15582b10852 0x1e6c3b3878f0f46)) (q (w 0x6f6237879f0e8a 0x1a7c35086fb0c09 0x24e408183770952 0x16ac3d4846f037a) (w 0x19c41cd85b90b9e 0x1e643a287930f2e 0x7c24a849d0932 0xebc3d380cb0c26))))) (q (q (q (q (w 0x1e443ce813905be 0xd34260401f8072 0x40e24586108197 0x185209cc2ed06bd) (w 0x125c48f41bd8926 0x7c266887e8407 0x82617d8404803f 0xb7c1ed83dd1369)) (q (w 0x15a400f85730c26 0x86e3c8868a8417 0xf2c24680f50515 0x82c17184830436) (w 0x16bc29d879d0f22 0x5842744251803e 0xafc35082430d62 0x115c15580c10d26))) (q (q (w 0x142c9828b01be 0x30630984c30816 0x1e2c0af82650489 0xaac158828f051a) (w 0xfec3ce87690e8a 0x1418380c106c3 0x1e5c10d83cb04a2 0xec423683530906)) (q (w 0x14ec2d784c70ae6 0x15a43d18501003e 0x1e4410582e30f3e 0x184c4a040c18f3a) (w 0x1e4c10d836104a3 0xb8c00f85af0ae6 0x3043ce87910416 0xe7c09d81e086c3)))) (q (q (q (w 0x12f425f871906ee 0x1a0c1f7840f083a 0x1abc37f86cb0d86 0x1e54176837d0d52) (w 0xb8c06083610792 0x184c3cf83b10416 0x7c26385730f26 0x15a43d1879d0f22)) (q (w 0x1e2c13482aa8183 0x13fc2fa820b9142 0x1a1435086b109ce 0x103c3ca82ed07de) (w 0x3043d3894d13ce 0xec43ce84c70b52 0x15cc3c9879f003e 0xf7c4d240c18ad2))) (q (q (w 0xde6060801f06c3 0x914125818702f9 0x26404f88a302fb 0x1da41bc83cf000e) (w 0xfba1bcc01f0f22 0x17f44ac43ab9122 0x116c06f828a875f 0x210437186e50d1e)) (q (w 0x1ea408185b90b5a 0x12f43d3840f075e 0xc8c1a7834d13d2 0x1e7c1d880390a8a) (w 0x3042b487a30c26 0xde41e182e30f2e 0x40e3ce8791003e 0x3d429889771145))))))))) (q (q (q (q (q (q (q (q (w 0x12341e58769035e 0xde41e182e30206 0xebe3ce8791003e 0x14c21ddc13d0e09) (w 0x4d43c580f512ee 0x1da43a282ab0562 0x1e4a1f5c1af0f22 0x92a128c57304a2)) (q (w 0x27240af817d02d6 0x7844aa85dd0376 0x1da42608377073e 0x1e8c3d386130f3a) (w 0x1b9436383eb0f3e 0x10d43d388410dc6 0x1e7c2dc85690f46 0x9441fd8251081e))) (q (q (w 0x40c1d783090b66 0xde41e183cb05c6 0x30400f87910f3a 0x5f624189408207) (w 0x78612280290485 0x1b7c42087a70bde 0x103c1f7867d0dfe 0xbb4450878b02fa)) (q (w 0x5c14485b30b72 0x120c2a284670092 0xf343ca82e3066a 0x1da408183c9078a) (w 0xec401c87910f3a 0x1e4c309879f003e 0x3042b487a30ae6 0x2c4059845a8183)))) (q (q (q (w 0xfbc1fa841b020e 0x1abc36586830d22 0x1e8c4d887a706fa 0x1e743cd87670f1e) (w 0x1e7c17683b10f22 0x9a42fb40b38562 0x2cc2cb89390207 0x1d1415582b10f16)) (q (w 0x131c30a84970f26 0x30401c83090b66 0xb8c1ef83db0f2e 0x1e5400f879d0f22) (w 0x41e16984d08167 0x13ca048c0910451 0x52c267417d859a 0x5e60a281788453))) (q (q (w 0x176a128c2d1079d 0x52c269437989c6 0xc0e1668302875f 0x87a182c2cd0609) (w 0xb441e9421f8292 0x6c60a381b0879f 0xf421a1c2cf0685 0xb3418343d185a2)) (q (w 0xf4e27185d8860f 0x17721f5c4e310c1 0xb3c1a3446189c6 0xd161678344868f) (w 0x147a167c2cf10a5 0x137c29044cf89be 0x134e26f852489a3 0x148a279c4e10acd))))) (q (q (q (q (w 0x1264494450789be 0x148624e87e88a3f 0x24ea0bdc14502f5 0xb4448d452389c6) (w 0x159e0a589568a4b 0x256a166c2cd12d5 0xad415545a987ce 0x16be24a89e88b57)) (q (w 0xcc226dc4db0b8d 0xb1c1974331858e 0xcbe26b850c858f 0x6721dfc2c9077d) (w 0xb14179419d8282 0xbc616282f085e7 0x23620a1c1430995 0x2e425044cb8af6))) (q (q (w 0x143624d884e8943 0x261a0a8c15112cd 0x1d0c46645c78912 0x12d625a858a8bb3) (w 0x5ba164c2c91321 0x1874001416f8012 0x176e30f80028b17 0xa2eec6190005)) (q (w 0x18fc0a640038c36 0x1866320814c8bff 0x53230dc6430299 0x1944111414d8c8a) (w 0xb5e32d82d68447 0x88a188c6670621 0x1b2c18842238dea 0x187635086328623)))) (q (q (q (w 0x18d230fc6a10c75 0x195c31e46338cae 0x18ee37686628c6b 0x177231ec6ed0c95) (w 0x1bbc30c45dd8dde 0xb5e37782d68c33 0x197230dc6dd0c35 0x1b04001463f8dba)) (q (w 0x190634a866c8007 0x24d22c5c6950b15 0x194c31646438d2a 0x176e32985da8c5b) (w 0x5a0a2c145002d 0x51c00b414b8296 0x5260a48016828f 0x5a322c743002d))) (q (q (w 0x1e1400b464b8efe 0x194e3c180168ca3 0x5a32bc72b002d 0x1e0400b46598f0e) (w 0x5e38180168cb7 0x57a004c00902bd 0x4c0af400f801e 0x57e3b9815e8027)) (q (w 0x50e26a82cb0285 0x8a2165c7eb0ef9 0x13741d744d585a6 0x159e26e8566875f) (w 0x52a2d4c4e30b51 0x1fac0af414b85a6 0x19163a6864482bf 0x1942325c7ed0c95)))))) (q (q (q (q (q (w 0x1fc432946518fe6 0x195e39986568ca7 0x196a32cc7f50cb1 0x1c2c00b465b8fde) (w 0xe8e1d184b4802f 0x2ca0b7c4e102dd 0x7c17183c3078a 0x86a059c79d0f22)) (q (w 0xb7c0de8615092a 0xeae1d588408437 0x7c05980c10435 0x4a060c1050167) (w 0x5e4122822f0376 0xc142d984fd0316 0x9440038099013e 0x124c4c2834305be))) (q (q (w 0x1340608495092e 0x133445c85710a7a 0x1e4401c801f0166 0x164c38c40b38f3a) (w 0x1e8c2a58837083a 0x4e2060c3770f42 0x86e3c981398652 0x12d63c8822910fd)) (q (w 0x8a41b0865d8166 0x1e443ce82e30166 0x197e346867286c3 0x86e1bb83970435) (w 0x1cb2331c2690f15 0x2692333c475026a 0x19b605987910452 0x19de00780090291)))) (q (q (q (w 0x16ca33ec0650f25 0x15f2342c251013e 0x25422bec39d071e 0x1cb2345c0070132) (w 0x1bc430246939396 0x1a4c34ac4571102 0x11b4246848b0f52 0x1e5c3ce8791097a)) (q (w 0x18542be83b10b72 0x2cc1b0866d0cba 0x61c15f82808917 0xfec122824b045e) (w 0x13044518593089e 0x6ec0d846938b52 0x274350c28b0d3f 0x1ab612886a9801a))) (q (q (w 0x15f42458693086a 0xd8416f80b30c2a 0x122e336865d0b5a 0x30a32ec13d1381) (w 0x17bc12182450052 0x12f44518593089e 0x18542d9857d0982 0x2cc3c882290612)) (q (w 0xf241b0848305be 0xfc21b0c48b079a 0x12d2245c5e71122 0x1ea21b0c0b306c2) (w 0xf744b944b58526 0x16cc1ef85b68afb 0x1cb2336c3090bdf 0x1e4c236848d0c92))))) (q (q (q (q (w 0x124c3cb8745092e 0xc2435685b68d27 0x1e44114866d0d5b 0x2cc1b08493092a) (w 0xd8609e89988453 0x1e4c336c5770c29 0x1afe2b586148d5f 0x8243c946c18f46)) (q (w 0xf741f3839a8d93 0xa8e15185628d97 0xc242da83e51369 0x1b2c1ad86150ad6) (w 0x1e44114879d05c6 0x1804333882a8ac7 0x199e36186f10b0e 0x158e11485630d5d))) (q (q (w 0x8a430a856b124d 0x158c1ed84bf097a 0x1e443ce82e30d96 0x11622b1c2290cda) (w 0xb9442846dd8fce 0x116c23982c88dc7 0x1aec4c542c988b2 0x1cb4239c4c70c92)) (q (w 0xca423684890afa 0x1a408482c88afb 0xb261af82ef05ce 0xddc1c283bb0989) (w 0x1af433c83910592 0xaac2f784c71316 0xca43b3879b0612 0xb8c3d187450afa)))) (q (q (q (w 0x12543ca87910f3a 0x124c3cb84970f26 0xeee05987a10ac6 0x37c14889bd08b1) (w 0x1adc297819b0516 0xd84262457d8d1a 0x1d1415585970cf3 0x1aee23a86488b2f)) (q (w 0xb8c1dd86cb0b2d 0x125c3c987910f3a 0xe6a1ddc9c70ac6 0xb8c1dd83db07ca) (w 0x1ab21cdc79d0f22 0xca4228874508e6 0xd8415543bb8f42 0xd3c1b844738e8a))) (q (q (w 0x1d1431586488ac7 0x1234396846d0a96 0xe6c11489410d82 0x12f22cbc0b30f42) (w 0x1e4c1c785770ac6 0x158e1cd82290b2e 0xb2435d81330e59 0x19cc35e83910d26)) (q (w 0xaac263857d1316 0x1d9c3cd83090d5a 0x12543ca845105be 0x125c3c983290e8a) (w 0x2cc2b1839b0f42 0x16d404c82508267 0x143c27785a90496 0xac43c586790aca))))))) (q (q (q (q (q (q (w 0x1e7418486ad0556 0x1d142fe84510452 0x4cc3d1839d0166 0x184c24a84970f26) (w 0x4ce1cd82df0ac6 0x244c2d984c71315 0x192421a86910b52 0xca43a283090776)) (q (w 0x1cb423680b30f42 0x4cc1cd82df091a 0x18542bb87930f46 0x25f44cc42c98452) (w 0x16d21ddc7450556 0xb241dd448d88c2 0x8a430a85770f26 0x1aec4b742c98736))) (q (q (w 0xca44c586bd0722 0x1e4c3a282ab098e 0xb2424a84970d5a 0x1e84228839b05be) (w 0x180a059c0b30f46 0xeee2c382c9920a 0x239c14682510919 0x30a2b1c44f04ce)) (q (w 0x9142e680130012 0x9a42fa82070402 0x158c287898d088e 0xc2415582b10f16) (w 0x1e7430a84950e8a 0x23522b1c2290ad6 0x159600780130012 0x158a2bec3b10b69)))) (q (q (q (w 0x17f409980b3073a 0x2ce228839b05be 0x1d14382866d0cf9 0x2cc4e3413392fa) (w 0x7040c885648167 0x165e35b85288ac7 0x120c2d581330f19 0x2352099c2290926)) (q (w 0x23522d4c0bd017e 0x1a7c4b246498602 0x2cc09987968cf3 0x1fc06e40b38736) (w 0x8dc2d2407f8586 0x1b7c44788f107ea 0x93413385e50f16 0xeac20e871900fe))) (q (q (w 0x14043c983ad05da 0x21d4300407f8f46 0x16ec264854b0b42 0x1e7c2b9807e8267) (w 0xee409987a10c2a 0x1fe3d1879f0b76 0x1e544ee871f0c29 0xfa41f1846d00fe)) (q (w 0x1e5c24387a907ba 0x1e443ce82e30902 0x12e425780b30f4a 0x162415b85e480ff) (w 0x1be437b86250caa 0x11b403f878d0c0a 0x1ea405987a50b76 0x1e443ce82e3090e))))) (q (q (q (q (w 0x1e7c3d1850106ee 0x168436a867480ff 0x1e84264821b046f 0x1e541dc86150ad2) (w 0x2cc3d2879113ba 0x115215bc3970f3e 0xf8c15b439b8cbe 0x2cc3d285bb07ba)) (q (w 0x1fc25784870f52 0xb8c24087970f4e 0x210203fc7910f3a 0xee420e845713aa) (w 0xfa644c86aa856f 0x13242a5837d0c02 0xb9430a85730f42 0xadc3ca89dd080a))) (q (q (w 0x4ec3a2871901c2 0x1cb41ee83e308da 0x16ec24087970912 0x121c3d480b30f4a) (w 0x1e7c3c8879d05c6 0x273c2f242b78f46 0x181437b86550b26 0x11b426182b70f1a)) (q (w 0x2cc3d285bb07c6 0x1e7417184870f52 0x1e7c3d185010f22 0x1bc42a48600856f) (w 0x115c3d088810ce2 0x1d141dc80e10266 0x184c24a84970f2a 0x1224396846d056e)))) (q (q (q (w 0x1e942dd84810f2e 0x1e7417184870f52 0x1e8c05981070f22 0x1f9c22b42b78f3e) (w 0xee4070860106fb 0x24e43ca87450a92 0x16ec3ce8613092a 0x12e605987a50f4e)) (q (w 0x197e22b88c107e1 0x1a461dc841d0156 0x1a443ca893f13b9 0x4ec3a2871901c2) (w 0x130c05987a507ba 0x1ea4244872d0972 0x11b42408797090e 0xb8c1f187a7056e))) (q (q (w 0x1fe03f87910f3a 0x1fc15bc5ab0f19 0x18043f3845480ff 0x1e843c9854b0652) (w 0x185425cc5710aee 0x180445b835e8d27 0x1e8234fc54b0652 0x1e4c172869f020a)) (q (w 0xee43ca8209080a 0x1ea423686ad8d26 0xf741f184af06ee 0x1e9c2dd84810f2e) (w 0x121c3d480b30f4a 0x1fc3c8879d05c6 0x1b243ca44af8f46 0x1ab438283b9070a)))))) (q (q (q (q (q (w 0x130c15b813d0d26 0x1e9c23687a90b76 0xade3d180b30f4a 0x15242a586710f41) (w 0x1bc42d08601098e 0x115c34788810daa 0x1e543a283b901c2 0xadc3098495092e)) (q (w 0xf741f1846d095e 0x12043cb84890e5a 0x2cc3d287a70b76 0x1e7417184870f52) (w 0xade3d1807f0f22 0x180426385490ce1 0x220436a86f10b42 0x122a257c4570d1e))) (q (q (w 0x38434a448b815e 0x12543ca87450772 0x16ec03f82b70d7e 0x121c3d4846d0f4e) (w 0x12043cb84890e5a 0x1e943c8879d05c6 0x165c339407f8166 0x13242a581390652)) (q (w 0x1e443c986710f42 0x9a445142b78f2e 0xf8c10585f68903 0x1e443ce82e307ce) (w 0xac4331407f80fe 0xebc371869e8417 0x16ec3ce87910f42 0x121e3d187a50f4e)))) (q (q (q (w 0xd1c002823106e5 0x21541af448986e2 0xecc3cf45978b06 0x1fc05987a50b76) (w 0x26843a243b3820a 0xecc3098497095e 0x16ec1dc84510f22 0xaaa1d9c0b30f4a)) (q (w 0x11d44cf4663826a 0xece3d387a90766 0xeca349c0e10d21 0x12544da43b392e2) (w 0x1254204869580fe 0x13ca1d9c3b30f2a 0x1ab62a3869f837e 0x11d424346b78a7a))) (q (q (w 0x266c15b872d0f3e 0x1e944b887a91112 0x1e441d787a308a2 0x125c3ca879306ee) (w 0x12fc2628613092a 0xade1d980b300fe 0x3843488475138d 0x164c38c84878e8a)) (q (w 0x2cc3d286630e5a 0x271c23a81328d23 0x16ac3c681350e5a 0xd943cf84050762) (w 0x1a443ca86950aee 0x2cc3d284bd0c2a 0x116a099c7a300fe 0x1cb433f80e10d1a))))) (q (q (q (q (w 0xca4055813507e2 0x1d1415583b9083a 0x125424b87950f26 0x1e942c987190266) (w 0x1e843d382b70166 0x26143cf41338766 0xece05783f0856f 0x189430885490b05)) (q (w 0xfbc2dd86830f52 0xeae28082ed0756 0x267c2dd84750971 0x1e7c2b882a30f52) (w 0x103c3d187930756 0x1e443ce82e307ca 0x20da1d5c3770772 0xa8c3d485bb0a96))) (q (q (w 0xeac2b985770f42 0x1e94260861506ee 0x103c3d1807f0166 0x1e74171842f0f2a) (w 0x13fc15b42a38f22 0x16842f18841098e 0x19fc44789010dbe 0x2ac3d483f10b76)) (q (w 0x184c24b874512e2 0x1e5405987a50f22 0xadc15182aa856f 0x10fc38c840f0f46) (w 0xb8c21787950772 0x2cc3d287910f3a 0x122a151c1330f4e 0x188c2f342b784aa)))) (q (q (q (w 0x122e2dd84750757 0xa8c33184870e59 0x10bc21f87950e32 0x1e443ce82e30266) (w 0x4ce05987a50f4e 0x1e4a151c6430d65 0x80c262848793a2 0x8da25cc13300fe)) (q (w 0x1ea410d84c90b76 0x15ac1d187a10f3e 0x1e4426086150ad2 0x27aa10dc3b90f3a) (w 0x9141218985040e 0x131c12684ff0586 0x16842f385e3041e 0x223c48086df0b4a))) (q (q (w 0xfc43c585bb0cfe 0x25c405582b10f52 0x86c30984970e8a 0x1e541dc840f0f22) (w 0x1c6403f80b30f4a 0x1e74171842f087e 0x1e9c25c82ab0f22 0x11d4349421b8266)) (q (w 0x4d43968745046f 0xe8e2c987190556 0x80c239c4730f25 0x12f410184868973) (w 0x12e603f84b8890f 0x1a0a262c4c90f41 0x13241f785291226 0x188e1dc832905da)))))))) (q (q (q (q (q (q (w 0x188c3c9856d0911 0x15543d086bf0f3e 0xe8c3d486110a92 0x114405987a500fe) (w 0x12ec25883e5081e 0xb8c25c842f0f2a 0x4cc10d87910f3a 0x124c25f41338f4e)) (q (w 0x18541b484048437 0x3021b4c3c108c6 0x16ec30a85730aee 0xda43ca89c70926) (w 0x86c35184bd075a 0x1e7417180b30f4a 0x306249807f0f22 0xbb4420884306bd))) (q (q (w 0x86c082879e8437 0xc8c3c887931306 0x16ec49e821b88c6 0x271c1bb84630f46) (w 0x103c05987a50982 0x3041ed842f0f2a 0x124c3c8879d05c6 0xe1410d436980fe)) (q (w 0x23bc4c5421b8f26 0xe8e2dd84c91082 0x1e7c2bb82ff10a1 0x14343d083af0746) (w 0x1e743c885bb0436 0xc8c3d187a70f4a 0x1c1446a84b508c6 0x1e341b486a301e2)))) (q (q (q (w 0x118c23285ab0096 0x103c21783db0f2a 0x1e7417180b30182 0x124c3d3807f0f22) (w 0x22d2060c1330f2e 0xd7c3a286750156 0x121a10dc4630646 0xbb410d43698926)) (q (w 0x13041bb83970f26 0x86e24986bf0f3e 0x1ae4446885b07e5 0x1e842a484c90a52) (w 0x1e4c2b6850d1272 0x1c143a280ab00ca 0xc8c10d86a30976 0x10fc3ca84630e32))) (q (q (w 0xda4207842f07b6 0xb8c06086bf0f3e 0x1e9403f87910f3a 0x4cc3cb84930166) (w 0x4ce1bb84c08183 0x86e2a8854f1095 0xda616181c10419 0x17dc16185d70ac5)) (q (w 0xac43c582690bf2 0xe8e3a2879d0556 0xe8a1e0c54b0b05 0x1e7417180c1087a) (w 0x16e425743a38f22 0x1cb42fb847501c2 0x1d14155813504d2 0x1e5c45187910c26))))) (q (q (q (q (w 0x18542b483ac885f 0xee43ca443f897a 0x1e9421f8495085e 0xb8c21e807f0166) (w 0xe8c35187910f3a 0x1022217c7970182 0x17540814487892e 0x121c21787a90556)) (q (w 0x1e443ce82e3087a 0x1b42217c0c11146 0x16e43ca86670772 0x26c44a684050992) (w 0x15dc1b2854b0f3e 0x12f430a87a306ee 0x1e9423984970406 0xb8c21e807f0166))) (q (q (w 0x1c1406087910f3a 0x1e843cb83a30d46 0x1e21b2c9c7085e 0x10fc1d689830b1a) (w 0x124c30a843d097a 0xd8c4d8846280f3 0x185403c82030aee 0x1a8c1b28493097a)) (q (w 0xb8c060843d00fe 0x1e61d187910f3a 0x17da03fc33b0d6d 0xbb427340c18b72) (w 0xd8e13485f88407 0x3841b2c47508ad 0x10be04f868a8747 0x159221fc6d50d1d)))) (q (q (q (w 0x192442844738f3a 0x22e42668571035e 0x7c1e580390f3a 0x14f419184548913) (w 0x7c26685710762 0x16240c085e4895f 0x152c30044b98a16 0x101404c83ce8ac7)) (q (w 0xb6c33845658816 0x188e2b888388b57 0x15c426685ab095d 0x14f2257c4510f22) (w 0x19262b885ab899a 0x8862f4822109b5 0x136e2e783c30b61 0x176a110c2210bc5))) (q (q (w 0x19ec1af80430036 0xfbc1f9808d077e 0xb8c1e2801e811b 0x14f21dfc79d0f22) (w 0x1852331c557066a 0x10c19846678932 0x21c4253467b86be 0x16ec2b1468b8c0a)) (q (w 0x3cc1a084668ac7 0x3cc1a084688d23 0x13f418b84f68d27 0x1a0634084a68d2b) (w 0x1ace233809d07a1 0xb7c2418335106a 0x3412846b98926 0x27c35446c18686)))))) (q (q (q (q (q (w 0x36c08080dc8d53 0xdec2a785828203 0xb7417b85648d93 0x1b561a284668d97) (w 0x29a371c2190485 0x23e06d80dd011e 0x1a7a372c47b0951 0x1a7e29e854706ae)) (q (w 0x1ffa376c5b90be9 0xcba334c67b0cd2 0x71404242a38546 0x13d40168178810b) (w 0x2c41fa432f89ee 0x155c29e40b1877a 0x10e421882e28ddf 0x11dc20884a48863))) (q (q (w 0x13d418a89848823 0x112422082e28873 0x1bce13d82c28883 0xd4e1f18353105d) (w 0xb8a359c6b308c5 0xc744a246f58ab6 0x176c33746ff85ba 0x19ec034806b0e07)) (q (w 0x672034c2ed0162 0x92a035c5ff0c7a 0xde2058c0bd042e 0x145c4f045ff8466) (w 0xb7416f80788c7b 0x13440aa83788e17 0x1bec1bb86268e3f 0x1cae10b88d48c4f)))) (q (q (q (w 0x1cce253888308b1 0xc5421c83f9003d 0x1e4431184cd0ae2 0x1da6437832e8e87) (w 0x1dce1ab835108c5 0x19043d183810cf5 0x50c29e86a50ad2 0x21e442684e7098e)) (q (w 0x1e7c17683ef0d06 0xec41a483350c92 0x149c00f8039077e 0xf021dfc7970b3e) (w 0x1c0c19843c18702 0x10c00d82d5076e 0x223c416808d07de 0x12944838697117a))) (q (q (w 0xa74247401b8702 0x1a142d840438876 0xcc610c89ec85ab 0x1fc34f82df0d65) (w 0xede0c884d080ff 0x10ee2bb82fb09e9 0x123e28c850f11b5 0x14361f383df0a19)) (q (w 0x12a21d9c4190765 0x1fa320c38d024e 0x84179407f8676 0x35a179c3f107de) (w 0xccc37740d78ae6 0xbf446a433b8ae6 0xb0a17ec57301ae 0x20fc2534685827e))))) (q (q (q (q (w 0x199616b86648ddf 0xb8a381c8f90bc5 0xf6c00f477d878e 0x144c4c4444b8896) (w 0x1e0610e828a8eff 0x185236dc6430db5 0x127446147838936 0xc7c42847858aee)) (q (w 0x27bc255478789ea 0xbca3c6c3890a12 0x1b62179c7ff0c76 0x127430a463b9372) (w 0x1fb64c985888fd3 0xdc23f7c3b907e1 0x83c12147f3892e 0xca41cd81388feb))) (q (q (w 0xe3e1c783248737 0x7043ffc28d08e5 0x17c4415c2c30322 0xc4403b81ea905b) (w 0x86c30c82e90c9e 0x1e3c3cd85bf0b82 0x160c2c481b70ece 0x37c29841b78c4a)) (q (w 0x1e541d883fb12ba 0x6dc3d2832b003e 0x1e3c3cd846f0c0a 0x226418f82b50ece) (w 0xf043d086c90d32 0x434255869d0c4a 0x7ae1c084ff081e 0x7c1df83c90f29)))) (q (q (q (w 0x11ec30281b70f4a 0x7ac3cb82910e5a 0x15c43cf84d102fe 0x189444c83c10f42) (w 0xe04255869d0d32 0x13fc20782b50f46 0x7ae30a810d063e 0xc4623d89d7094d)) (q (w 0x1e842a582910e5a 0x14c608687a30ae6 0x185429881eb0f25 0x103c3cc87a9105a) (w 0x14c614787fe83d7 0x5fc28b81b70f3d 0x11ec30282b50a62 0x1a6444c82910e5a))) (w 0x20ac08684ab0d3a 0xdbc4ff0702 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1271296301560332348942882221340195510901293090),(15,8966176081197418266670),(25,693282995252667918627511648273),(28,8966185102140568354862),(33,626472924476854022259917619404),(52,31243321878943707634555287773012210295862385197087),(53,247603725590029681966163705866),(60,1013422079767593006),(63,41875590804632092314949770240880984271),(66,936845491127451793),(67,1121530463808970968),(70,3813882065134267505692918882532686877061300258),(71,534854176828936409132123234440),(72,116560246309013),(88,118209782268051),(89,1094498417932353582),(96,136903694680181),(101,8302034753246612512928),(107,1058467972183089291),(128,8154433759264942268552),(129,1121530462130938039),(130,15772475614),(131,16242229475),(140,1008885485730537503),(143,3122240455364105195389349438561857214248787978),(153,1013431976714305617),(156,100949254004974105169363023),(161,194621209395299),(162,873790146729820294),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(166,14905419600110310195234),(167,873791246241448070),(168,69520355895311878990446726),(175,107214464712872),(177,8412728726838417309849),(183,5111756551216299013700069774164103),(188,819750800968704134),(189,1035929631336022183),(190,133056142303399),(206,1342097980676988938),(216,1053937981860438154),(219,2776759952454390688288228977676588908882288686),(222,15973753051),(240,101167352135815),(245,41875732781497806313521832814527758382),(257,13208337187768711700559),(260,8523395679932775022799),(261,9187347845151942098975),(269,20771479616325677961960456857401491490),(271,1089971177462849682),(272,931043344219167655751412547668),(273,15385107005820423782420),(276,8966153571445618622510),(280,1035945575462789254),(283,309521584070549423607439925273),(296,981902380739747986),(314,37783212016548400826384464),(337,2434149150677748508063339809095720),(338,783679667718283310),(341,1573038),(347,36574286084332234618626073),(355,12175256455500821782538),(356,202868284883052),(357,125903880405126),(358,977398780709625990),(359,1026940026280878283),(362,9003105606939157643476),(363,14499591248083033849922),(376,12027664488512367419398),(377,465523227633248939804593254790408115388482),(382,581898921780154155350516449326),(385,1035945575865450695),(386,963883583378350214),(387,1035941177416278150),(388,133602676686894),(392,4612172460519363706909),(397,1013431976714641568),(402,9187505493132019597506),(405,85315250605123499506184511839931206082456947326992418),(407,71939646596776408078729384),(408,8966153548904489402536),(413,1085496717980852429),(417,981897982156300426),(418,1053955576194228362),(419,1053962173263995018),(425,1026942225639678146),(432,68009198580250194114625567),(433,1121523865061171383),(434,12765709898993713258522),(436,72542670448848202592682128),(437,8670969634171249090758),(442,999912930287337647),(444,1135041812513849524),(446,1715922041670615066),(455,75264044999737504878420162),(456,3514715),(457,8412728724089973891266),(461,264950301641537240492568870991),(464,999919527894007947),(465,12765709898993713274909),(469,4612231017760148881464),(471,133056612294850),(473,12618009843415447429145),(475,1080992019110232241),(477,4612208498113818263600),(479,330793510776441123689822448584198598549550),(480,111225787599529900205940815),(487,1089990970819895442),(488,1089988771796639890),(489,1135043461982863540),(492,8892357587952331268290),(500,3121511),(501,1135043461982617785),(516,15772401871),(520,12987070831177098764368),(522,134156727894197),(535,1035943925054292115),(536,9187505488733838868674),(537,8855486620552901755047),(540,589329584920792354225089265858),(541,1044962122311327951),(543,3039579),(544,9187505488733100589209),(549,5030639291597363981055785493184558),(560,1135043461982617780),(569,810743601982406702),(576,1121502422503899182),(579,15772426447),(580,5030639293108927146994638110703662),(581,37783396492986990253768733),(582,76171477315273469722001586),(583,9187564044322335940742),(592,100616656593031),(599,57494040027610030316928122996325572654),(602,106114550038574),(604,113652604392412726822567977),(610,8633859916060064243758),(613,113811266068619),(615,1117024664621465800),(616,1080992019110232232),(617,1117024664621220008),(618,15705358563),(621,1139544311555875029),(633,1135039063399170220),(643,1117020816129196200),(646,1103511116020621519),(655,1094495120404332698),(656,1040449725382910154),(657,1103501219409182857),(658,1103514963975757970),(664,106114550399022),(666,783679664563691549),(681,2941263),(689,114852565094406983399596124),(690,73148203422957272563351750),(691,131406874820783),(702,134156727500883),(709,14942159955973048975366),(713,123706736386201),(715,34156139369251542462447686),(724,7932924206094562181166),(725,8966189606292300816586),(727,1121520017039089872),(734,13872496542212319518776),(739,72543851211628798608523421),(748,7637740267719808303134),(749,15089733908562725388294),(750,14499438098204019736582),(759,133605831123122),(767,138554908754132),(779,2028448957264014187361744988487686),(781,14647165183078376472610),(782,3514649),(783,3514653),(784,15089887040847405711394),(785,1094503917638443206),(786,3481969),(787,1715986363503575072),(788,3547457),(789,190773656911964),(790,3350797),(793,3547417),(794,3547421),(797,3039575),(798,1121523315305275561),(799,14647165200672710262850),(800,12987016787981905403921),(801,14942313105852063088706),(802,80273610948638),(803,130853629116555),(804,1094504467595583690),(805,1035908187906162790),(808,1089951383434608754),(809,1080944184179867760),(810,3449209),(811,702641815480746012),(812,1116972981198831736),(813,1053922586415644778),(814,8301904123565697523758),(815,27808651554922487624187926),(816,15052993570294320398402),(817,8892402629447102718157),(818,12064621030353373036610),(819,15973703895),(820,454634856505781752285016908601761049657410),(822,15503966415),(824,589330793994185921993159311554),(827,68915929865480813025755282),(828,8966171562752638926986),(829,827043686533867342118183862342),(830,927837183837200401),(832,29319845722928921511723030),(834,67706967170390784600113296),(837,4612208489316651565088),(838,3416411),(840,1058467972988493963),(841,1058466873409683595),(842,1071983720075436198),(847,76171182144862937690120394),(848,1053940181017772170),(849,123706736386193),(852,128657021845651),(854,623994324130726197704858894538),(855,1040453571390849070),(857,73148203431966121018425546),(858,3383659),(859,76171182144862937689981130),(860,8929282601297611768013),(861,104576695564619044209549341),(863,16175128798),(864,65894353330339971014951115),(868,13577366650333038239821),(869,73148535482366097423524041),(872,1860050425496748114),(873,3039591),(874,579423041886100374585972310154),(877,13761721485134651785282),(878,1715922041670549530),(881,133603012305062),(882,12987070831176628568093),(886,136904768422005),(887,1697910392007360544),(889,1121502421899804825),(890,76473302905787504613982402),(895,76171514204266814009647305),(897,1715937986267119704),(901,123709353738286),(903,1094481374092542086),(907,684627416971264024),(911,623995835435588178280642674888),(917,6752314570977768947758),(921,29319845736440269612777498),(929,601709892044926874090980360238),(948,616566079210716153310124359854),(950,869294795519344686),(952,864771402066083904),(953,1067475172176052429),(954,927821796849270862),(955,963869287847886934),(956,981864992377716826),(957,1008886590141939808),(958,73450656207258018903507091),(959,8892402629997193863337),(960,133602072543379),(961,15973703887),(962,127008023118031),(963,614090803816416130059611087046),(964,1135006073687965820),(966,36574286196927723263828000),(1010,1089999759597133854),(1011,3121499),(1012,15973671119),(1014,1589832797848731696),(1015,12618090910408166268950),(1017,1071980420332642506),(1018,101167352037427),(1019,1134987379708313724),(1023,869290397138223150),(1025,9298167939323382202461),(1031,130857655943341),(1045,8597052034243481567278),(1048,1071978770998051017),(1049,3383655),(1053,12215238721),(1054,1544788004676763680),(1056,13872496542763753201752),(1059,36574175471427834488602680),(1062,3481959),(1064,614090803816416130059610947782),(1067,130857655722150),(1068,828762948495417479),(1070,129204092256286),(1071,12886392896),(1073,3023207),(1074,34156139369264188121284678),(1075,309521583996834513706558095408),(1076,1085498363825463466),(1077,68917073743779359821660314),(1078,8781695141208057634991),(1079,9187550532427432263849),(1081,1715924790516776992),(1082,3121523),(1083,3514721),(1084,3481935),(1085,1121520015226888345),(1086,1085473625417785504),(1088,3383643),(1090,14899863727),(1091,1076465869292830766),(1093,122060556427459),(1094,3449175),(1095,3383639),(1098,819735405792378934),(1099,2892119),(1100,3416445),(1101,9187573042176412975271),(1102,963876435008340014),(1103,9298028306845622304814),(1105,12215238702),(1106,1490991),(1107,1491118),(1108,12214345758),(1109,15973753047),(1110,133606032556210),(1111,122060220686486),(1112,105564793733175),(1113,1071986469458493615),(1116,1094504467595583658),(1117,1071983717189550255),(1118,3383631),(1122,31435871735624143372337174),(1124,1044962120432017583),(1125,1071983717189542058),(1127,8929088872837496332352),(1128,13208413754460270542886),(1129,122607291908235),(1130,783706608773414958),(1131,16309330130),(1132,130853696299147),(1133,1035923583082487942),(1134,8892402614600339890343),(1135,614091106047893552814687125672),(1136,1071962826468614313),(1137,16711983288),(1138,101167351906451),(1139,101167351931027),(1140,1085498366644265136),(1141,9150548926544216793134),(1142,1135039063399211180),(1144,3383667),(1145,3039601),(1146,1855549573910167608),(1147,1135037413930401964),(1148,3121529),(1149,130853696299181),(1150,2028404384168011861222355525255174),(1151,1135043453391888414),(1152,3416435),(1153,1697920838911410226),(1154,3121521),(1156,1711436585998639196),(1157,14020088509751603503133),(1158,1071985919098314891),(1159,130857655730351),(1160,999920078253867155),(1161,3481963),(1162,130853629173930),(1163,15973343405),(1164,113811198918825),(1166,122060489121946),(1168,71939646493174924548374592),(1169,1711436585461702748),(1170,11946639403),(1173,13577366650333239574576),(1174,3449191),(1175,1040453574143369418),(1176,68917073748282960657318082),(1177,616566683599825468032359530663),(1179,1071953480082743435),(1183,16175055055),(1185,1697914241036337190),(1186,76171514204269013838266580),(1188,11745468582),(1189,9002983991055238496320),(1190,75264635363109006095352008),(1191,69519986937908557633470598),(1193,106115020226720),(1198,29319845736440270149648410),(1199,133602945056918),(1200,1013431976446238880),(1201,74961702850856956909060248),(1202,133602945089690),(1204,106115221528736),(1206,12987016787981636993041),(1208,2072750),(1210,136905573990569),(1212,999919527894032538),(1213,133605831098551),(1216,16175161566),(1217,579423041886100376785130193090),(1218,589329584920792352575284904130),(1221,13356005721448725102666),(1223,29319698144468883111936022),(1225,3023201),(1226,134156727894199),(1228,783705505301643295),(1229,1425565),(1233,869295345343209638),(1235,1094503914349478027),(1236,39881403965420174145682052027805925550),(1237,226507784880236),(1238,7121226907513036447790),(1239,8892402627248079052966),(1241,134156727763127),(1244,3514711),(1245,8966176072399915933830),(1254,999917878962176135),(1260,1562802403186180128),(1261,76171477315282266889027794),(1262,569519521424225367597751271618),(1263,896317493198766215),(1264,1121523865061089449),(1266,9187550532427431993513),(1270,8486331036855090659496),(1272,40380128167354433422094101580569010347),(1273,5050889511737605886570319717138626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1779136,get4 s1779136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1779136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfdc3cf832b0f29 0x6dc3d2801f095e 0xc7c3b3878f0f36 0x1e8436486971102) (w 0x11ec2c185490782 0x1a7431282910e5a 0x1e4c1c0810d0956 0x103c2f8882b09fe)) (q (w 0x145c034879e803f 0x1d141df85310f4a 0x7c3cb84990f2a 0x18941e086c90f42) (w 0x1a5c34e88bd111e 0x1e3c3c983810956 0x43418f84ff0ece 0x7e20785f11056))) (q (q (w 0xee4034c3090f49 0x1cb40c583a30486 0x1a5c44082910a62 0xac4152878b094e) (w 0x126c3ca87450f2e 0x20ac086801f093a 0x1ea43d185f103d6 0x112a00fc40f0f32)) (q (w 0x16ec3d087a50912 0x226430386050a96 0x1cb423d84a70d32 0x654161810d0522) (w 0x1e9c26784d30322 0x103c3cc87a90f46 0xde200fc01f063e 0x7ae2fa81b787ca)))) (q (q (q (w 0xc2415882430f15 0x11cc0c282a58e8a 0xefe11985f48657 0x1a2a1e0c3790be9) (w 0x1226396844b88f6 0x1a2a257c10d0522 0xcaa267c47b024e 0x12bc1bc82c30382)) (q (w 0x16e420787a9077e 0x1e6424085f507ca 0x21043cf43bf803e 0x1a6c30a86550ae2) (w 0x4c4382896d0b7f 0x16fc25345f1821a 0x4342f8872d08f6 0x14043f684aa8b7f))) (q (q (w 0x1d0c3c9879f0702 0x16fc2dd87a50812 0x1ffa2dfc10d081e 0x133c2f8c705040a) (w 0x1e942dd82910e5a 0x26b425246198382 0x14042c486cd10ee 0x1d0c3c9879f0702)) (q (w 0x77c20786190812 0x14d4253464f8586 0x1bec345c8770a6b 0x1cb423d86c98c0e) (w 0x193c3d0854b0522 0x50c273464f881e 0x86c31082e90d4e 0x1e4c3cf85e90302))))) (q (q (q (q (w 0x16fc20487430b02 0x103c3b3878f0f36 0x152c3d085510f4a 0x20cc44c86550c0e) (w 0x129c34b86990d36 0x16ec2e285c308f6 0x43414884af0e5a 0x1e9c20787990c9e)) (q (w 0x86c23b86048303 0x19542f384b904b2 0x1a6434d86251132 0x1c641c6896d0d3a) (w 0x1e6c098812f0e0a 0x16ec3c687670f1e 0x4342dd8489021a 0x1d0c1b385aa85d3))) (q (q (w 0xcaa1b3c6130c46 0x1e9c30c81c1051a 0x1b22195c799081e 0x13a223bc7a10a96) (w 0xa942d98161098e 0x1e7c28084898612 0x15242a587a106ce 0x1a6441988990c0e)) (q (w 0x11ec3d284a70d2e 0x12bc39685b90b76 0xcac161810d0522 0x103c3cc87a30302) (w 0xe0435741818f4e 0x152c34e86250b0e 0x1ba2195c8670f3e 0x93420785e90d16)))) (q (q (q (w 0x12e62dd83aa86cf 0x11da1b3c47b06cd 0xd9c280879f020a 0x103c148872d08f6) (w 0x170c10d860686cf 0x15f417944778b8a 0x1e4c24e87950612 0x86c2c38381070e)) (q (w 0x14242dc85c50b86 0x17a42f385010a16 0x1a6c44786250caa 0x1e3c3cd86970d3a) (w 0x16042f442f38ece 0x195417983878c0e 0x1a6434d87a51132 0x1cb423d85350972))) (q (q (w 0x181a29ac24d0522 0x188410d866108f2 0x14242e285c30366 0x17a42f384730a16) (w 0x226432a825f04ca 0xac434c869b0f16 0x4c4382874512da 0x9343b3878f0f36)) (q (w 0x14d41b341b3821a 0x7c1df87a70302 0x103c3cc87a90f46 0x17142e1821a803f) (w 0xd9e44c89088303 0xba430043bf8d32 0xa943d242e98b76 0x6142fd87a70b76)))))) (q (q (q (q (q (w 0x70414684730322 0x162229ac5b90586 0x18121c4c3890a12 0x14d634c88990a6a) (w 0x14d4252838d0be1 0x1e9a29ac2c30382 0x18142f085b90bee 0x1a6431288990b12)) (q (w 0x1c141c684a90d3a 0x11cc39682050226 0x77c3a2828d0522 0x26b429a82c30382) (w 0x12243cf45358f46 0x604152850902da 0xac4298878b02fe 0x1d9c3c7879b0e8a))) (q (q (w 0x1e9c17487a50b72 0x12bc30385b90bee 0x1a5c34c88331132 0x14d408687a3094e) (w 0xba63d48799003e 0x168a060c0c10c09 0x2f410782fd098a 0xa9412482430f4a)) (q (w 0x17e42dc879f0316 0x1e2c4ba863d093a 0x106415885310f2a 0x1c1409b87190e8a) (w 0xddc1c0838d0f26 0x1bec47888770952 0xbf608680c10de2 0x1a6444c84770c09)))) (q (q (q (w 0xe3429884a902fe 0x10a438c81370e0a 0xba417e87a7084a 0x1e8c3b3878f0f36) (w 0x1e6400f8535021a 0x1e643d489ad0f52 0x41419587a0803f 0x16ec3cf87a505e6)) (q (w 0x19542f485e70a02 0x19541c342e98d36 0x1a6434d82e91132 0x9dc042847285d3) (w 0x48c1bb87050e32 0xba425384a5024e 0xa4439684810f4e 0x26b412682bd045a))) (q (q (w 0x99c45140858f46 0x1e9c214871905e7 0x129a042c0850902 0x9343d487a305d2) (w 0x21424087a7021a 0xba63d48799003e 0x82e3a2820b0f4d 0xba423d872d0366)) (q (w 0x1e6400f80850f46 0x10a410540858f52 0x7c1798719010a 0x2640a2401f8f32) (w 0x10dc20540858052 0x82e2da87c28367 0x86a174c1ab0515 0x82a179c5090a16))))) (q (q (q (q (w 0x1eca105c5b90b76 0x19438342fd8832 0x4c00788948657 0x11c44ae43878f76) (w 0xe1e004838688ef 0x12061f283db0b61 0x1202244c1fd03b1 0xf6c12844af899a)) (q (w 0x142e0fd81da898b 0x1f0a29ac3e31261 0x223c47a45818b76 0x17861a683468b7f) (w 0x151c29f83510685 0x88636d82208be3 0x223c45e81390119 0xe1e3dd8386811b))) (q (q (w 0x1ab230cc6551081 0x16ca327c5ab099a 0x75a345c2150b9a 0xa341c346a782d2) (w 0xd5c2a146ad851e 0x251438f894c8d5f 0x54c0f888de8d93 0x1b4e36985a28d9b)) (q (w 0xf8e17183e308c9 0x1b6e0e08227054d 0x522374c2410515 0x17841b9471f812e) (w 0x101c18a830686e7 0x77c0ea45e1881a 0x1e2e1e485b68e87 0x9221f1c97907c5)))) (q (q (q (w 0x5140ee478d82e6 0x62c0bc47ed828e 0x87a0bcc4f509fa 0x13f210fc28b051a) (w 0x264c25644f585f6 0xb242c244ad9256 0x17e42fb84ff0b72 0x20b647188189057)) (q (w 0xbc6162866505e1 0x2042332c6ff0d91 0x1bfe26e84df0876 0x25d411682bf04fd) (w 0x18342ff482f8bee 0x119c1ab8544906b 0x71c2794357866a 0x101c17b83e2906f))) (q (q (w 0x180a41cc8af081a 0xf9c2fb483f91f2 0x23f21c7c393071e 0x3ea421c05100a6) (w 0x1512422c0e30142 0x18441a788498506 0x1174424434f8ab6 0x184c23346118c22)) (q (w 0x117c30a48498a8e 0xa1442445338a66 0x184429982830c1e 0xd3c168843105aa) (w 0x12042e485b30b62 0x10c21b827e8a67 0x20b4308829305aa 0x14cc0ae815709c2))))))) (q (q (q (q (q (q (w 0x16c41a785df0902 0x19da021c5c90b66 0x17cc11284df0536 0x27c02185f712ea) (w 0x17242d985b105a2 0x14fc1a885468087 0x19c036870084ff 0x1d3c031870c80db)) (q (w 0xc0c017406380da 0xc0e2238435018a 0x1eaa1a7c3850b11 0x16ca1a8c83b1162) (w 0x229401c45338506 0xce401781488c1f 0xfec1fc860f0a8a 0x65c219835705aa))) (q (q (w 0x184c2d9809f09a2 0xc7c171827f0aea 0x137c2d882d10902 0x65e29985b3050a) (w 0x1f4c3a4811b0e11 0xcd4241846686af 0xabc3dd43f98926 0x240c983028907)) (q (w 0xa240a485450abe 0x14d419a83f90d22 0x5ec1148483064a 0x121c24986150aea) (w 0x17d411282d10886 0x16c42d9809f032e 0x157c0d285448327 0xcd4226827d0cee)))) (q (q (q (w 0x8a611282db05c2 0x9ec3dd82a90fad 0x27c114844d05c6 0x314017427b85a2) (w 0x1e7c15787bc805f 0x15d40bd802e818b 0x117c1a086150292 0x1e4a017c09f05a2)) (q (w 0x18542048575055e 0xabc00f417b8f62 0x11e4334427d86a2 0x1f1c1c0801b0822) (w 0x1eb43dc87c10f6e 0x21e434b827d0ed6 0xbb41f78683111e 0x9f43d9401b881e))) (q (q (w 0x15cc062817b0036 0xbc35b86130aea 0xc2c18a84490642 0xf240c9822904f6) (w 0x10c2cf852708a2 0x17d424083b105a2 0x16cc2d8809f032e 0xa3c13c86768037)) (q (w 0x9f43dd8351044a 0x10d41fb86150aea 0x65c2fa801b05aa 0x16c404f82d10086) (w 0x1d7a00dc4810b66 0x85433b402f8562 0x10e4270855f0a2e 0x117c24d86490c9e))))) (q (q (q (q (w 0x4142b883f705aa 0x16c404f82d10086 0x6e00d84810b66 0x1474474818d0be9) (w 0x694270867705c6 0x117c29e85470d16 0x15a41fb82d50cc6 0xb44240801b1302)) (q (w 0x6e2d985b1013e 0x3162b485590a7d 0x19dc0d281c70a7d 0x137c4ba85f7044a) (w 0xb4404f801b0be6 0xc2200dc5b30b62 0x6c2d98575114a 0x9fc41b853e82f7))) (q (q (w 0x13cc16f82d48327 0x12434f853d08ce 0x276422c4197809a 0xacc034422588e2) (w 0x6742c5864c80d3 0x3c0048650833b 0x7b40044229902e 0x7b433b427b83e6)) (q (w 0x1d64009427d83e6 0x3c00486448553 0xac4154c2a90eb2 0x9c413382af870e) (w 0x5140eb427184ee 0x57c0078009028e 0x9c614782708607 0xc0a184c41712b9)))) (q (q (q (w 0x1d6447d83038026 0xc8615688a88617 0x704154435190be 0xca436e8922870f) (w 0xe1e1c3830a87ef 0x1f9447f89030bc9 0x1d8c10782190ec2 0x10e641f85e48823)) (q (w 0x16e447f85b30ec1 0x1d942a584110872 0xa6c3b185010eba 0x15bc2b3875b0ebe) (w 0xaa41c385750af2 0x984155824d0e9a 0x9c41a8826b04de 0x112600987708823))) (q (q (w 0x1f5c0cf81a90012 0x24007844888bf 0x15bc43444498fae 0x1122240c7dd08f3) (w 0x104415684838536 0x9c41a8826104d6 0x152c28084388a3b 0x1f842dd84810a67)) (q (w 0xfaa2acc2ad0fb2 0x1f7c2c5c5b30bde 0x93429384d50ab2 0x7622acc2ad0fc6) (w 0x15643ed860f8aea 0x156615681730476 0x16e42dd89950fbd 0x1f6c3ec87dd0a66)))))) (q (q (q (q (q (w 0x15d42bc856f0ace 0x1f8c0e0855903ae 0x1f8422f84490a3a 0x9ac20882ad0f96) (w 0xaac1a8826104de 0x75a130c271049a 0xd5447b426b8ade 0x179a137c5950b36)) (q (w 0xbb43e742718dde 0x61c0eb44118fb2 0xee4184451d831a 0x15662dd85328613) (w 0x76a308c56f0d99 0x61c0ea464d830e 0x11c439f4651831a 0x514125466988de))) (q (q (w 0x1ade2b385b28d3f 0x166a366c57b03b1 0x15e42f046dd87b2 0x11ac4bc83448ddf) (w 0x165e2a5859688d7 0x12aa386c1710495 0x15d42f844ab8706 0x1cd423d88088be3)) (q (w 0x15ac26a46698cd2 0x122c3d247358ad2 0x1cfe39687a90f4e 0x124625f89610921) (w 0x1eae23a83b90cbd 0xb0a404c83d0fdd 0x59c0ed476d8eda 0x1c6c130876c906f)))) (q (q (q (w 0x5d60ba81dc9077 0xd4241bc8370551 0xaa241ec2610586 0x7cc0f68849851a) (w 0xd444538715107a 0x20f4158883a907b 0x20ee45381c906a2 0x20f644a82b10c89)) (q (w 0x215a2f8c1ab0be1 0x103c261484b8aea 0x15f62dc857c909f 0x1eda334c6691005) (w 0x1f02401c7550562 0x23fc138402f805e 0x1ca43b084290246 0xe8c3da48538ec6))) (q (q (w 0x215615883b1079a 0x1f0c2dc870f0b6a 0x220444c89090c0a 0x10a425386970d32) (w 0x43c0068015000e 0xa4c3e3847b1076 0xd4414882b10e5e 0x216e13c82c290af)) (q (w 0x1b7c42a85810bcd 0xfc433f888f0d1a 0x24422c0c2b10762 0x11b423a87b50926) (w 0x82c10e87c290ab 0x160442a83ab0972 0x82e15880ab083a 0x54003870f0b15))))) (q (q (q (q (w 0x15643df4581801a 0x1ef42c085750f86 0x15bc2bc8567005e 0x82c3d984950c2a) (w 0x215c3db82c3049a 0xac43e3872f0f8a 0xa4400a883b114e 0xa34157885b0526)) (q (w 0x1d72105c351051e 0x15d4017875b0a66 0x1d6a2acc56f0af2 0x9bc017853309ee) (w 0x14740d5875d075e 0x1d943b088ff0ab2 0x61c3a3876304aa 0x19341574559832a))) (q (q (w 0x229c1a8828f051a 0x1ecc2b385808f67 0x5441d88a70ab2 0xa34157885b0526) (w 0xb0c1058351051e 0xa34157401586a2 0x54105c1ed03e6 0xd4200ac8a706a2)) (q (w 0x15bc2ca4581851a 0x17a42a482f30f82 0x1a6c44c86550c0e 0x129c2e185c50d32) (w 0x1eb4214847b04e2 0x9ba179c7b90ed6 0x170e135856f0356 0x11b423a886b0f69)))) (q (q (q (w 0x1ab22e2c7bb0f5e 0x193645383510c9a 0x160c2f48377109d 0x1be437b86250caa) (w 0x1adc14285c51246 0x152c2dc85bb0f86 0x1ef43df85330a02 0x193430985790aea)) (q (w 0xa44397824d0f5e 0x170c017885b0f8a 0xa3c3568187032a 0x1edc45385fd06a2) (w 0x65408787c505e6 0xa44356872f10b6 0xd4441d88a7049a 0x229c0e4876d0562))) (q (q (w 0x1f1a087c2b106a2 0xac41a8810f0526 0x7b40f982ae821f 0xd444538581021e) (w 0xd4410588a6821f 0x6a441b81468417 0xbce0ec874d033e 0x11b423a886b0ea5)) (q (w 0x19422c0c7590e9a 0x159c2c585c38506 0xaa442d855905e6 0xb0c1478293051a) (w 0x54087874d0416 0x56453883b06a2 0x6240408059054d 0x7d40a9815503aa)))))))) (q (q (q (q (q (q (q (w 0x7d40b381d480b3 0x191416180588103 0xb8a02cc08103ea 0x148a040c39f074a) (w 0x16542fa819906aa 0x9b428c81650bf2 0x6fc154410f8c26 0x1644087826b02cf)) (q (w 0x7c4154410f8e9a 0x564185420b83ee 0xa9e0e1857502a6 0x23fc3aa83250bed) (w 0x1d34303860308de 0x10ca185c7650eb2 0xe7e2fa85f7063e 0xde41f282dd1265))) (q (q (w 0x10ac10d43a5873e 0x1d6a291c25d04b2 0xc8c324855989d2 0x1bc4440883308aa) (w 0x50c3a9846f0c0a 0xec43ae859f0792 0x1d4c24c86908287 0x1bc4302846d08de)) (q (w 0x50c3b085a511e2 0x2420a1c3b10eba 0x36406d83e1025e 0x5840a18645004a) (w 0x2ec1228249013e 0x1c542078751085a 0xb5c34486430d4a 0x82a012c7570e96)))) (q (q (q (w 0x24615a82ab0466 0x16120a1c3810951 0x12540d942d78a02 0x10b61ec84bc8367) (w 0x18542ca810f0b35 0xaac2b781f702ca 0x43e15a85190642 0x43e08782930e91)) (q (w 0xaa215ac4050ea1 0x1162087c297021e 0x226433f43218652 0x17fc21e85f88b23) (w 0xf6436445c58bfa 0x15a42ba89a88bd3 0xb7c1f386710c26 0x171418e85eb0bd2))) (q (q (w 0x11442fe87590e9a 0xee41cd875d020e 0x11d43a7875b0ec2 0x12544f9439b86ee) (w 0x17141cd87508b8b 0x17ac2f483df0bda 0x54c476874d0eb2 0x121c2fe831d09a2)) (q (w 0x11d413a854b0eba 0x1d7c27f85b906ee 0x152c16485828737 0xe6c3a9850d0eba) (w 0x1d7c27f85b906ee 0x172c2ea8765072e 0x14363ac874d0726 0x9d22f4c0ef08c9))))) (q (q (q (q (w 0x152c29485a108a6 0x10243b0875d0fca 0x1ad447885e90ea6 0x1d240f485890d86) (w 0x1d942868729026a 0x1c042ea85cb07be 0xe4c1c784bf0ebe 0x1d3424b83970732)) (q (w 0x13fc2dc83770eb2 0xe3e3ad85eb0bda 0x1d743f2854b10c9 0x23b42e386130ce2) (w 0x13441cd81530e52 0xb7c22883770ebe 0x41c2ea8765087a 0x1d4417684ff0b96))) (q (q (w 0xb741ef874d0b8a 0xe663ad838f0e9e 0x1f9409c855309cd 0x1d1209cc2ed0eba) (w 0x18c15485410342 0xea428c858f0b1a 0x6861c785d70732 0xd543a285750a79)) (q (w 0x68404082e300c6 0x1d643a6835f0646 0xe3c3a7831d06ee 0x91c3a34081820e) (w 0xfd410780a90472 0x6860b083b90b4a 0xf3c2b28007060d 0x8e62e2849507be)))) (q (q (q (w 0x223449681a109d5 0x68633986751202 0xbb40d080810271 0x1d343b082390ea2) (w 0x13fc22885b906ee 0x1d6c2f5831d0bda 0x1312040c38f0e9e 0x26ec2db41398862)) (q (w 0x65a0d0c4cd0e9a 0x16b426286450936 0x5a44534197813e 0x1734154823982da) (w 0x9fc0d081970b66 0x156c2af84cd0ae2 0x12bc17183330c92 0x16ca123c74d0eb2))) (q (q (w 0x13da0cbc5b1032e 0x156c0cb85eb048e 0xb8c19d83330c92 0x15c43ac874d095e) (w 0xbd417f82fb099a 0x91e43782a8832f 0xcee26685710b9a 0xb5406bc49b01ad)) (q (w 0x192426682df06aa 0x2794154438f867e 0xe3c32780430426 0x21c04f8645067e) (w 0x15c40cb833b0b66 0x21e17f82fb099a 0x16ac32283330ef9 0x1d3404381bf034e)))))) (q (q (q (q (q (w 0xbd417f85710eb2 0xb8c1e38644810f 0x21c2a3827f067e 0x13342b887590e9a) (w 0x9fa043c2f505fe 0x16c42e582e30342 0x15c43ac874d010e 0x21e17a82ff099a)) (q (w 0x35e32280d704a1 0xf3416a823308c1 0xd542ad89db01ae 0x1d6416f83330c92) (w 0x26ec2a340d7899a 0x65e26685710e9a 0x17bc0cb833f0e1d 0xbd404380d705c6))) (q (q (w 0x1d643a682fb05fe 0x126441c4087899a 0xc14003825081af 0xc041e586448343) (w 0xb8c19a81a084a3 0x19c41e6864485eb 0x94417a82db05f2 0x13414185b70bde)) (q (w 0x15c43ac874d0a72 0x191217fc087099a 0xcce36083cd0682 0x276a036c08300d9) (w 0xbe419985b10c16 0x21c3ac82dd05ee 0x15c417f827f0a7e 0x35c1824335899a)))) (q (q (q (w 0x35e003809b012e 0x26140a980c509a5 0x35c322830102de 0xf142d885d30b9e) (w 0x17bc29f80870682 0xbfc13f833505c6 0x13343a687590ae2 0xa9c10c832e81af)) (q (w 0x14fc15480c509a6 0x15c413f82e30bde 0xcbe266874d0eb2 0x13cc289823909ed) (w 0x16c42e9832f02a6 0x1418283c309b6 0xcd417180d70686 0x1d3417f853f04fe))) (q (q (w 0x21c26685710eb2 0x13340cb85ee81af 0x35c0d78546832f 0x276a11cc4cd0ae2) (w 0xc0412881970dea 0x192426687590e9a 0x156c4ed419781ae 0x68626682e30342)) (q (w 0x19240df821502dd 0x17bc16f85710a8e 0xdec11042ff899a 0x189436f858306fe) (w 0x10741f78683111e 0xec41f080d90e2a 0x1d7c26985b1032a 0xbfc2fe85550b9e))))) (q (q (q (q (w 0xac0d083d5095e 0x261418284ff004e 0x1d3411c81970ea2 0x167c3ab874b0eb2) (w 0x1d3c17284cd0ae2 0x19242a48763010e 0x173c0b7419581ae 0xb7c1e285b10ba6)) (q (w 0x104c20d863e82df 0x223c33d83ef0cd6 0xe142c186c3117a 0x6441d880830e02) (w 0x156c3af84d313b6 0xd24331835906aa 0x13fc013816f05c6 0x1d343a88985060a))) (q (q (w 0x149c3ab874b0eb2 0x1d8c043874f05ca 0x151c32481bf0a92 0x1144266857101ae) (w 0x1240cb4027832a 0x151c0ca80270a3e 0x9e266857101ae 0x276c04d860908d1)) (q (w 0x1261e685b10b6e 0x36438a841d056d 0x16dc1d880850126 0x61c0b68747043a) (w 0x6fc3a685d10552 0x13342b885470c92 0x9143a3416f8b72 0x36438a841d056e)))) (q (q (q (w 0xec404f80850126 0x16e40b789db07d6 0x8e4322804905aa 0xbe418c86950ea2) (w 0x9c16e831505ee 0x1d343b180d70c92 0x9e26685710eb2 0x19242a381bf048d)) (q (w 0xb6c18a82f90666 0x172c04384cd0ae2 0x59a024c0270b9a 0x261413f86490a2e) (w 0x94402482e305ea 0x13342b887590e9a 0x9c2e685cb010e 0xaa428b89f08093))) (q (q (w 0x9c26685710e9a 0x1d34171827f034a 0x17342e585710eb2 0x24e26685b7004e) (w 0x16dc04982f90e1d 0x126266874d0092 0x1242d9821902f5 0x22e2024c027099a)) (q (w 0x2794154855d0376 0x172402185b30426 0xc12021c4cd0ae2 0x4142f984010a2a) (w 0x1d643a685b10272 0xd0413f800d000a 0x1240d385710a8e 0x24e04384cd004e))))))) (q (q (q (q (q (q (w 0x145434a823b0bf1 0x24c2e582e3062a 0x279415481a704fe 0x1243ac874d0426) (w 0x24e2668571004e 0x21bc3b482a70551 0x9fc17183150a2a 0x172c2e689bb0a7e)) (q (w 0x13342b887590e9a 0x24c0138049000a 0x13342b880930036 0x6240364093804e) (w 0xaa44768745030a 0x1d3c0df81ad008e 0xb8c17b833280db 0x1d643a6854704fe))) (q (q (w 0x12400280870ae2 0x133404985ef0b6e 0x1924043806c81af 0xaa428b84f7009a) (w 0x10c02480d7034e 0x9c04985b30b9a 0x21ba021c571099a 0x10c2ab82e311d2)) (q (w 0xaa428b84f7030a 0x35c02681a70c92 0x24c2d985ef0b9a 0x1d643a680270092) (w 0xb8a013c4cd0ae2 0x193a021c5570a22 0x174402184d305b6 0x84c2d985ef0b9a)))) (q (q (q (w 0x69c32481790552 0x1d34002804d035a 0x15c427e818b0eb2 0x1260138623099a) (w 0x276c0428245114d 0x1d342e887590ba6 0x1a2c20a822b045e 0x15c401384fd0092)) (q (w 0x72442e4049899a 0x69415440498092 0x15c427e818b0092 0x1260138623099a) (w 0x157415485d10829 0x9c31184fd0316 0x15c426680490a7e 0xa9c10c88a680db))) (q (q (w 0x134c16e84610b66 0x9c31184fd0316 0x1b413f84f302b2 0x15c426680490a7e) (w 0xb8c2e5801a80db 0x9fc01386230a2a 0x1d6426685710092 0xb8c2f782190e9a)) (q (w 0x1d643a6806d0a2a 0x12413f80270c46 0x17ba00dc4cd0ae2 0x31402182a9042a) (w 0x62c3ac874d0036 0x14fc013862309fa 0x6e2b884cd0092 0x9e1b6861306dd))))) (q (q (q (q (w 0x103c20b85f90ec5 0x12613482428087 0x134a036c8eb0f31 0x10743914087863a) (w 0x10644064093882e 0x1c82062c0930e4e 0xb0a06bc7fd0852 0xb7c1d640d984ca)) (q (w 0x15e4465413985ba 0x5be3f284e882cf 0x180a0bcc0bd0c89 0x15e430a417b90ea) (w 0x27720cbc75b032b 0x13a20d0c405062e 0x1aac27441a787d2 0x85626a85b6837f))) (q (q (w 0x8760a187e90e9d 0x1d3c3ae83f70ebd 0x8862bd85750ade 0x1b9211cc5750c29) (w 0x4bc3808729071a 0x1d42123c10d026e 0x10c12482518176 0xa7c1548191030a)) (q (w 0xade13382c30542 0xb56150829f0551 0xaa20d6c1ad03b1 0x18a100c2070402) (w 0xaa217ac3970752 0x169a13cc27904e6 0xbe61dc87ef0c76 0xbfe0c8818b03b5)))) (q (q (q (w 0xc0616d83471061 0xc16280821b0871 0x263a18ac2b10eb9 0x1194334431785da) (w 0xb9c151432f88da 0x1d52151c4d7058a 0x46608c87010256 0x159a095c2d3075d)) (q (w 0xb4404242c585a6 0xcce1f38834810b 0x22ca19ac4df0865 0x1274497433b8aea) (w 0xd2608c8356868f 0x1dfa049c09301ad 0x127410440d78ad6 0xd5600986768413))) (q (q (w 0x1a9a1abc49b0811 0x15dc27a43598af2 0xdbe05f870c86db 0x6b21bdc6130ddd) (w 0x222c4c141ad8aea 0xe3e46b89da86ff 0xe7a0a0c1410339 0xbb4151419d91c6)) (q (w 0x86e26c821a8547 0x60203fc57300fd 0x24741f1418189b2 0x14fc02683428733) (w 0x126c1b5404d8a7a 0xd560af83548687 0x18421b5c57b06f5 0x126c03f437b82b6)))))) (q (q (q (q (q (w 0x17bc23085b280ff 0xe7e41f85e28737 0xea6132825f0605 0x9121d7c3250205) (w 0x23da1e1c4950186 0x138402643c585b6 0xef430b42e185c2 0x99412f8472877b)) (q (w 0x137c2708594878f 0xc1e183840a8797 0x141a1e6c4b30c29 0x226449143c5878a) (w 0x6721f0c69907ab 0x2742db43e382e6 0xfae0b6819c87d3 0x134a200c3fb0185))) (q (q (w 0xfca209c4f70d2a 0x105617685010b7e 0x1c0220dc381062d 0xe041c28755027a) (w 0x4ce23681328867 0x2212230c4650ea5 0x126c3a944af892e 0x134e28785f4898b)) (q (w 0x90a26bc4710e65 0x8ac12244d98e3e 0x17d43b144db8bea 0x13ca27ac4ff0a02) (w 0x1fb213fc53f04fe 0x9ec283c00f0026 0x14360f681f302be 0x9ec00780130c95)))) (q (q (q (w 0x196213dc1f303da 0x2064004800f0026 0x7b412f82690a23 0xca422d41ed831a) (w 0x142e2b7850a8a27 0x9bc0fd856f121d 0xa34181850b0316 0x7ec1e5828f0526)) (q (w 0x6f43a9450b8ade 0x147e04a80f48a2b 0xc0a29cc49308cd 0x17fa29ec28f051a) (w 0x14641b185f507ca 0x8641aa82930a83 0xa3c13488e3044e 0x10022a9c50b114e))) (q (q (w 0x1cd42b4897b0d52 0xf341fe844c8803 0x10042cd861511d2 0x17d41f280d506f2) (w 0x9a414982c306c6 0xacc23940d5851a 0x806103828f0402 0x90c014848f01aa)) (q (w 0x229c1348553048a 0xff430a40d58a16 0xa3406a42078186 0x2354159864481ab) (w 0x1e5407083088803 0x1e9c3cb872d0f32 0xc42184c2b30f4a 0x1d8c39487550852))))) (q (q (q (q (w 0xe415987650e2a 0x1524086813f074e 0x1d440218310874f 0xacc3b287290eaa) (w 0x2ec24f83950072 0x16542cd8549074e 0x91412183310316 0xe6c26682c1057e)) (q (w 0x35445382190c2a 0x4342b4850b051a 0x2ec12240398522 0xa342858200872b) (w 0x3c00984008403 0x16a4124448f8012 0x13341528308899b 0x1c52152c8a70566))) (q (q (w 0x23fc22584290942 0x1ca43aa86e30ec2 0x5ac15287650ec6 0xa9633488a70802) (w 0x10a420b82510e29 0x1d543b088ff0896 0x9463b287630e52 0x16ec38c84290895)) (q (w 0x1cb43cc87a90176 0xacc18480690f4e 0x229c124824304a2 0x38411245538cd2) (w 0xacc3cb872d0f32 0x1d84439830a844b 0xc8c11287530eaa 0x15242ab83770a8e)))) (q (q (q (w 0x5b42ca859b020e 0x15a445385530316 0x6bc01c83d30cd2 0x123c148810d01aa) (w 0x15a410083cb051e 0x942112c50b051a 0x19a445380bd0612 0xa9410b8039048a)) (q (w 0x229c147848f044a 0xf2c14680d50a16 0xa4408685690402 0x13201cc293057e) (w 0x35c1cb839d020e 0xf32026c5690b32 0x107438140d78ad2 0x1d4423a88ff1212))) (q (q (w 0x1d4c39487610e2a 0x1e415987650ec6 0x166a112c4ff0a36 0x1342ab822501ae) (w 0xa4c2c9813501aa 0x8041e5828f091e 0x15a401c88ab051a 0x12cc46e404d8a16)) (q (w 0x123c02686150dc6 0x229c01c82bf051e 0x8041e5828d0a16 0x99424740398ad2) (w 0xf2c01c82c3051e 0xa3428588a70ad2 0xacc15440398402 0xa3c13283c7009b))))))))) (q (q (q (q (q (q (q (q (w 0xa3428588a70586 0x8642c540d78402 0x1360268472844b 0xa96146850b051e) (w 0xee43ca849d127d 0x220435d83a30f26 0xacc2dd86050de2 0x5b426a430988ea)) (q (w 0xe5e371830b8736 0x1cb418487a500d2 0x1e9c3d087970f52 0xe5a184c2650566) (w 0x37c49243978432 0xca410784590a5e 0x15b43f2874f0b46 0x62c0b6826f0eb6))) (q (q (w 0xe763b0875d02a6 0x1d443ad84950d7d 0x16942d183b90fca 0x229c2a98243041e) (w 0x23fc30286f111e2 0x1ca43a984750ec2 0x1ad4478839d0eca 0x23fc30286f11102)) (q (w 0x1ca423a83970ec2 0xa4418487530eca 0xe415282650526 0xa3406a850b114e) (w 0xe606b810d0402 0x1bc447887f50b45 0xa963b088ff114e 0x4f4249893f00c5)))) (q (q (q (w 0xa94302847b0eaa 0x1d843ad88ff0fca 0x3543a287650e52 0x35c14882930072) (w 0xfec1e842a58a16 0x124c3858465085a 0x1814236847b0f32 0xa142d188f10de2)) (q (w 0x90c124820f042e 0x16ec26487a50f22 0x1ea439687a50f3e 0xa9415987a70f42) (w 0xa4c01c80d5114e 0xa960ab850b0522 0x4ac152856b135d 0xec436886f0854b))) (q (q (w 0x152447b87730c06 0x3cc1a984648613 0x1e5412285a9080a 0xb94176820f0762) (w 0x23c427685a30b42 0xf621a9c7911066 0x181423d87990e16 0xc242ce83530de2)) (q (w 0x1e7c3c985bb0992 0x1e843d4872d0f4a 0x15b430987910f4e 0xbd43aa435384de) (w 0xacc378860508f6 0x101425d8250873b 0x83c1d88751048a 0x168c2d082e505da))))) (q (q (q (q (w 0xe7441988f109da 0x23fc3f283090b3a 0x1ca43b0875b0e9e 0x15b41a982b30eca) (w 0x62c0b6826f0c26 0x35445382a502c2 0xa3c1498039021a 0x142c06b82010522)) (q (w 0x24c22542a582ae 0x18c17a81370eaa 0x3543b180d7021a 0x260424c849b0566) (w 0xa4415987290072 0x1d6c159879e8127 0x1d9415987a885eb 0x23fc15280930613))) (q (q (w 0xa4c06a82b30ec2 0x164c3aa40938a16 0xd4e20e84170e2a 0x166427f8549073d) (w 0x23fc1a980930b36 0xacc3b187610ea2 0xa4c18480d701aa 0xa942b486670402)) (q (w 0x1b72049c50b0072 0x1ae438580790a36 0xe763c8856902ae 0xe743cc806d0895) (w 0x1e9c39687a50b76 0xa942b486670126 0xa4401c810d01aa 0x804149830901ae)))) (q (q (q (w 0x3cc0a7406d8a16 0x14dc1d3828b11ce 0xb4c2ca859b079a 0xe6c0b5818b0ad2) (w 0x1b410c86e3072e 0xe414680d5114e 0x35c10082910526 0x142c147804d0a16)) (q (w 0x11ec1384039851a 0xafc01c404d8852 0x15dc33e403981ae 0x24e14783c680db) (w 0x117420240d5914e 0xa141418313009e 0x90c02d8079099a 0x258425f84910f2a))) (q (q (w 0x1c2c207841d0986 0x3cc26640d7914e 0xc6c25f886b089e 0x12e439f846d0f2e) (w 0x81437187a501ae 0xa341488473030a 0xc2445382c30382 0x177c38587910f3a)) (q (w 0x1cac122414f818e 0x80626685a902d6 0x1e54055805d023d 0x1e5c3d086910402) (w 0x11b423a847f0a96 0xa341d5860308e6 0x18cc3c7879b0ece 0x179c37088990dd6)))))) (q (q (q (q (q (w 0xd3a02ec7050f46 0x15c43c982f50a02 0x17208fc8ab090e 0x1d1401c88a7051e) (w 0x1e4c3c2879e80bb 0x16141bb83850a02 0x47c3d0854b1256 0x1e741c98784823f)) (q (w 0x14043cf867d0f22 0x47c36386550bca 0x47e3ca870b0e8a 0x66427c83190079) (w 0x4ac2a5843909fe 0x1b8c30a85710f42 0x3cc3cb403d82da 0x83c302828b08ea))) (q (q (w 0x1b840d782231132 0xc142f287a10146 0xf417a85010a66 0xa342398201000a) (w 0x47c0ef81e7051e 0x107421584230f2a 0x4f4396870500ba 0xe43d1814f026a)) (q (w 0x1e3c3cd87670612 0xf606a80c7114e 0x1a41d8828d0919 0x223c3f783f10f4a) (w 0x107405585e70dbe 0x125424987950f2e 0x177c3858745007a 0x124c06586b2807b)))) (q (q (q (w 0x12e439f846d0f2e 0x1e94207843702c6 0x6140c786e3011e 0x704146829108e6) (w 0x1e7413085930586 0x1762ef870b0f22 0x229c02e803d0e31 0x1b8c1e0403d8612)) (q (w 0x1760aa81850322 0x9a4385828f0ffe 0x1e5c07087aa80d3 0x2a41e880cb92f2) (w 0x9243ca8217050a 0x103c21a84b10486 0x17d41d781030316 0x1e443ce83790f4a))) (q (q (w 0x1cb414682690e16 0x110c44d40d58522 0x11cc06a86e30166 0x1a414782c3051a) (w 0x121c33e406984d2 0x1d1445383970167 0x13240d38602823f 0xbb4462414f8a96)) (q (w 0x13cc2a24163883a 0xbc20d3c34107f2 0xe141c5841d0846 0x160c42080230696) (w 0x189432a84e70a52 0x1be437b88330d6a 0x13240a786030de2 0x140405987a10a96))))) (q (q (q (q (w 0x1d1418487a305ea 0x8e3d287a70f36 0x124c3ca82370f2d 0x1b430a80b3892a) (w 0x1c6408f87a50046 0x4ec39684730e0a 0xb0c148828d027a 0x1e9c01e824d051e)) (q (w 0x229c184874500d2 0xac06140238072 0x1b430a84fb092a 0x90c1248705042e) (w 0x11cc0c282050322 0x229c3a281c1051a 0x125c1664201818e 0x10dc036861509f6))) (q (q (w 0x64425080dd0e0a 0x29c0c28205031e 0x704146829108e6 0x80438c859311ce) (w 0x1b63858745114e 0x1e4c1bb84970981 0x18141a7858908da 0x1b8437388990c4a)) (q (w 0xa44047840f1082 0x23e280870b0b26 0x189430281330b11 0x210437086e71132) (w 0xa4439680b301ae 0xbd428081df0582 0xf4126802300da 0xc243a280690f4e)))) (q (q (q (w 0x29e01c87a3114e 0x16142c4838b0435 0x210429186028167 0x1b1436388990caa) (w 0x964280847d0166 0x210421185228167 0x1b1c44c86550c02 0x29c38c40d78d8a)) (q (w 0x54c0c2818f011e 0x1e8c17a81df02aa 0x8c03687a500e2 0x1a43d3803d049a) (w 0xc2401c88a70e8a 0x1e842b9853e811f 0x16141a7854b0f26 0x1c6412e80b301ae))) (q (q (w 0x70c09a813b0e5a 0x23c10683690372 0x1e3c3cd8767020e 0x1b417a850103be) (w 0x1e9c01e824d0046 0x229c184874500d2 0x23e03880390f46 0x29e19881850dc5)) (q (w 0x2ce2d084530ac5 0x35e10281ff0ffd 0x1b4053808f0e0a 0x1e9c01e824d0046) (w 0x1d1418488a700d2 0xf604982c28047 0x1e92034c13d01ae 0x17437187a70b76))))))) (q (q (q (q (q (q (w 0xf415e8369030a 0x1b8c1f5811e807b 0x16ec3d3405d914e 0x11cc02e87a501aa) (w 0x1c142dc828f051a 0x8c3858069007a 0xe445383090e8a 0x8c034803d057e)) (q (w 0xe445383090e16 0xb1415e853c8047 0x994134822509ba 0x137416283a8807b) (w 0x205c2dd881a80bb 0x16ec11440699032 0x3c00986590fee 0xa3c036c0690012))) (q (q (w 0xf4132826904be 0x7b41d4408f8046 0xea2049c2691032 0x2cc4c540d58a1a) (w 0x1b8435a88f11132 0x140426485e50dbe 0x206c40288111026 0x14fa059c815102e)) (q (w 0x41c27080b30356 0x93401c809301aa 0x14cc32d409384be 0x1fdc32c864b0ca6) (w 0x356004800f0026 0x15d406a80b31031 0x97c12680390126 0x8c01e826504d2)))) (q (q (q (w 0x52a049c28f011e 0x1374004800f0026 0x24e0de80928167 0xe404981730825) (w 0xa3c05982690046 0x160a049c25f04ca 0x1894273898b06ba 0x1b7c37388330d6a)) (q (w 0x152c26485010bca 0x206440b881b1022 0x35440987f9102a 0x24c2bc85750af6) (w 0x99401e808f051e 0xe4126825f04d2 0x8441aa40238046 0x23e1ef8378807b))) (q (q (w 0xa0c0eb81650a79 0x1efa049c15703e6 0x23cc2c240d5862a 0x35e26485010b46) (w 0x37639482b10e5d 0x47e3a982b10f69 0x1f12099c57902e9 0x1d820a5c7c30b76)) (q (w 0x17f40a582b111fe 0x1ec4158874e8297 0xe14158870682eb 0xe401780150866) (w 0x1f9410141b986a2 0x1ef20dec7510eb6 0x10520e1c75b0562 0x95405781ed883a))))) (q (q (q (q (w 0x1c543a387630ea2 0x8061a88039005e 0x762101c06502e9 0x6ac1a880150582) (w 0x152c06a88a70aea 0x8361a88039005e 0xe040dc813d1005 0xd4401c802f002a)) (q (w 0xb0430788a68373 0x229a111c01506a2 0x1f940e142598d9a 0x54160825884bb) (w 0x6d40a0425986a2 0xd7c2968587003a 0x38c45e86b50c4a 0xfdc37886f901ca))) (q (q (w 0xbc45284751246 0x6e410683510072 0x35412c81750652 0xa441a8401d8446) (w 0x284051884281cb 0x18e20a0c0fd01f6 0x33a001c0e90006 0x3fc03d85f9081e)) (q (w 0x104001808b0142 0x140403087630282 0xa3415783590386 0x1c0438a82bf051e) (w 0x13fc401813d0276 0x160c0a181df0306 0x18d431288770b0e 0x1bf437c86fb0c66)))) (q (q (q (w 0x5408688a71246 0x8341a88039005e 0x5d40dc822301aa 0x743ab874104b2) (w 0x1063a580e501ba 0x13d43a882ed0b2d 0x87c0e185ad0792 0xabc191809f06b2)) (q (w 0x119415f828d0582 0x229c145828f0a72 0xd4401c802f002a 0x5d40dc822301aa) (w 0x11b400e811f04b2 0x374020847b1006 0x52a030c74b01ca 0x11b411181bd0b5e))) (q (q (w 0x374020847b1006 0x180c361883301ca 0x6e42c186c51132 0xe4017825902ea) (w 0x16c204fc20d06a2 0xbb404641838792 0x27c2cf81830ea2 0x1b1444c86030b72)) (q (w 0xe401785830d86 0x6e406a820d06a2 0x47c3a0825902ea 0x374020847d003a) (w 0x139426a874b01ca 0x1dc067408d8446 0x18942ed85870142 0x1a1c341805f0c66)))))) (q (q (q (q (q (w 0x1d4405782a307e6 0x14143b186610b5e 0x43404685010a06 0x6e41068039005e) (w 0x1d5c3a0825902ea 0x11f423f846d0e8e 0x4ec38a813d0e02 0x374020847b1006)) (q (w 0x541a8874b01ca 0x17c099875a80bf 0x200c45384bd081e 0x64020846d08f6) (w 0x18407880f3107a 0x39406e801d023e 0xafc2fc40198e96 0x17e3ac82e3063a))) (q (q (w 0xec4301859107e9 0xd344a684630b72 0x804176805f05b6 0x1d4405781330386) (w 0x1d640ba820d114e 0x222c09d87150e8e 0x3c4079883d08da 0x12ec00e811f00c2)) (q (w 0x200c09e80190272 0x39406e804108f6 0xe412c80150e96 0xf244e6405f86a2) (w 0x140412a843880ef 0xe4017814b0ec6 0x2363a3820d06a2 0x18542bc81c30cca)))) (q (q (q (w 0xd4401c88a70bfa 0x4e402f80770eb2 0x3cc41e80190976 0x96401c806101e2) (w 0x1c5409e801d023e 0x10423d88030276 0xd443a580e501ba 0x11ec4018493002a)) (q (w 0x37400e811f0082 0xcaa00cc74b01ca 0x5d41a88015027a 0x6600c82b104b2) (w 0x200c23d83e10285 0x5d407280dd0032 0x43411180d504b2 0xd4401c802f002a))) (q (q (w 0x1c6c24e82fc8033 0x15ec383813706e2 0xc8c0ba8377071a 0x14b40a184a9094e) (w 0x1bc437d86b510ee 0xbc00a810d1246 0x66c10683510072 0x229c00c81ab01aa)) (q (w 0x11ec14880dc803b 0x229a00ec351003a 0x80a020c175095e 0x4f438388a7095e) (w 0x541a8801d1006 0x2b40a0401d8e8e 0x4d409d80dd0e2a 0x4341a884a91006))))) (q (q (q (q (w 0x1d5c3a0874b002a 0x1e2c12e405f8562 0xa240578751032a 0x4ec24984670e2a) (w 0x11ec23a8803023e 0x640d5801506a2 0x131c00e82b1114e 0x3bc233406188da)) (q (w 0x11bc3a8811f0932 0x4d438a8803015e 0x11b403080dd025e 0x161c19181e700be) (w 0x189443b852b0a5a 0x1be437d86350d6a 0xbc00a86fd0de2 0x66c10683510072))) (q (q (w 0x229c00c81ab01aa 0x20ba02fc01d0562 0x13540c1808d086a 0x2bc3a881950386) (w 0x47c09d84930e2a 0x37423d84751006 0x248c30185b901ca 0xd4401c802f002a)) (q (w 0x640d580d5041a 0x18600e82b1114e 0xe340ba84af1005 0x54030805f0866) (w 0x229c1a88039005e 0x3ea02fc01d0562 0x248c06486fd0c6a 0x37438a847b0622)))) (q (q (q (w 0x4f409881371006 0x54086805f0e02 0x8341a88039005e 0x229c00c81ab01aa) (w 0x1ba02fc01d0562 0xc317806f8652 0x1d2c45280ad0bba 0x74158808b0e82)) (q (w 0x1bc435a852d008a 0x354106819b00c2 0x17c45380190356 0x4ec123880280bf) (w 0xd4401c802f002a 0x1c5203bc01d0562 0x1bec43b807700be 0x17e00e82b100c2))) (q (q (w 0x3fc03e807b0b0d 0x18630f861d019a 0x1bc435a806f0a59 0xd4401c802f1246) (w 0x6ac06a820d0336 0x177431788a70032 0xac445287410e96 0x6e4495406f803a)) (q (w 0x50402a81e7058e 0x19bc037800301fa 0x1d2c00a810d0bb6 0x189430f87570e82) (w 0x1bc435a852d0df2 0xd4401c802f1246 0x6ac06a820d0336 0xac438088a70032)))))))) (q (q (q (q (q (w 0x1cc2c34003803a 0x188433782c70372 0x14c02a824f04a6 0x28442280ff00c2) (w 0x1d5c3a0810d0006 0x1be4312861f00be 0x248c37886b50a5a 0x66c1a88039005e)) (q (w 0x640d580d5041a 0x741588701114e 0x14407e4003802a 0x1d44954051808a) (w 0x1be431280fd00e6 0xd4401c802f1246 0x229c00c81ab01aa 0x1c0400a810d0c3e))) (q (q (w 0x10202ac01d0562 0x186c31b80e90652 0x14c030824f04a6 0xd4401c802f01f2) (w 0xac43ab874101aa 0x54086861f00a2 0xd1c3a840418002 0x140c18683f30eb6)) (q (w 0x190c1c58583061e 0x3a4194832702ea 0x79430d814d0c6e 0xd4401c802f03ce) (w 0x26e43ab87410e96 0x15ec3f940538646 0x24ac1bb843302ea 0x3fc05280a300a6)))) (q (q (q (w 0xc00080550082 0x434380813f00a2 0x17c00e82b1002a 0x1be4312861f018e) (w 0x1bc435a852d0646 0xd4401c802f1246 0x6ac06a820d0336 0x607b88a70032)) (q (w 0x1d442bd849d06e1 0x50c20c837702ea 0x4f440184a70952 0xbc00a810d114e) (w 0x12a2001c3510072 0x37409a8803071a 0xc8c00187010002 0x248c37886b50a5a))) (q (q (w 0xe40178015021a 0x3540cd820d06a2 0xac445380190356 0xbfc2fd4001803a) (w 0xd142bd839307be 0xabc2328539069a 0x6a413c828d050e 0x229c00c819f0356)) (q (w 0x222c00e82b10eb2 0xe1a88493097a 0x14cc04685b90305 0x1d440ca81c309aa) (w 0xc3b1841d04aa 0x35401c802f081e 0xac445380190356 0x1062498351003a))))) (q (q (w 0x5340f28867032d 0x34c05180350c86 0x43412a803301a2 0xd4401c802f002a) (w 0x229c00c81ab01aa 0xac43ab87410e96 0xe62019c05f003a 0x1d441f883b1050e)) (q (w 0x1d8c00184350886 0x124c38080410066 0x11f4401811f027a 0x11b423d847f08ea) (w 0x5430e89b90002 0xac43ac83510032 0x39406e805f003a 0x3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1932237766403268633),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(10,1491104),(11,657604719695413264),(12,12215206013),(13,133606435250206),(14,12214837302),(15,9298240000218438680622),(17,9298172429181061095470),(18,97095365812904748616307336393935014787217562870113478958685339672),(19,114363102478534),(23,16107618416),(28,1974465),(30,1026921332368310440),(33,8560117965864955469854),(36,1121502422369714342),(38,309521584107469916310260129817),(44,5111622834951455229097265597653022),(46,68613661539609205741576364),(49,13825605679),(52,1135043461781430389),(53,247603725590029681966163705866),(54,76171477310752275358351477),(59,193526261555325),(60,1013422079767593006),(63,623994928667413969166757707983),(64,5050926655077125077272603241701406),(66,116009685147786),(67,1117024664621293736),(71,1135041812513841332),(72,1103514411735719966),(73,8781519474431156936873),(83,8966153548904489427118),(88,118209782268051),(89,124806650757288),(96,14020647011086079336540),(98,1117015863091470423),(101,20280677075272578413384448996602813945916785139734),(106,15704965226),(107,2454458798891753094050231674617904),(108,869295345208991904),(110,12215091228),(114,1491101),(128,8154433759264942268552),(129,1121530462130938039),(130,15772475614),(131,16242229475),(135,1139547611097038878),(140,123154966519841),(143,14631223386),(149,16242262243),(161,12987016787981905813536),(162,873790146729820294),(163,873792345753075846),(164,873796743799586950),(167,309520072913373995512789524518),(168,69520355895311878990446726),(175,107214464712872),(177,299612925378793142669138927638),(179,127005875364010),(183,108207790133540480881049630),(186,13825917006),(188,7932924193449306013726),(189,203967796510828),(190,133056142303399),(192,2535600817311215543840439949131810),(201,9298240007917839073450),(202,15503966383),(206,9187577558973266985127),(208,576949579732942313738684973250),(211,41875550227429857472329841547200905355),(214,129204428857483),(216,1053937981860438154),(217,1013428126947156118),(219,1135041812513890484),(222,886438216774531133957932179486),(223,1873554626503786534),(240,101167352135815),(245,76171514204269013099806900),(246,299615645461887275585989976086),(259,8781627543777904312454),(260,1040450275608510671),(261,1085466478122491934),(262,12214837357),(266,1094503367748239538),(269,2535581007851665260734022372622370),(270,871581726675783695750366756894),(272,72239774645400428595101722),(274,9298276039463032791223),(276,8929034874177625145458),(280,1035945575462789254),(283,309521584070549423607439925273),(284,15772401839),(291,871568124268244830591187165214),(296,5111781311527983547725648088006686),(304,1515673),(309,1085464278964977830),(311,76171219038350535755694252),(314,37783212016548400826384464),(317,69521647212432485109850214),(318,564559297937638673671957897362),(319,76171182144862937689718954),(339,1067482316048539678),(340,98967590600734),(341,1573038),(346,8191327261708562120734),(347,477900169424069408243508256798),(354,16040878255),(356,202868284883052),(357,125903880405126),(358,977398780709625990),(359,1026940026280878283),(362,106114147655710),(363,13577348635934797389872),(368,8781708650907428405454),(372,129204563075226),(377,8781460923787441750046),(380,34760233285634986286137366),(383,130857521504425),(384,71939720343215909902033034),(385,71939498793112749145948328),(387,569519521424225365398324953222),(388,16912859260),(389,5111781311830583937523975525310631),(392,4612172460519363706909),(395,255044967790932805512935505942),(397,1013431976714641568),(400,12765628834750780792858),(402,9187505493132019597506),(407,76170591776981236353024093),(408,8966153548904489402536),(409,16443654365),(410,1080992019110232231),(413,129758144315567),(417,1058466322915647686),(420,123158188392481),(423,13577312602188029493265),(424,1573046),(425,6420192083717357494302),(426,1026919683100868776),(427,15772377295),(432,68009198580250194114625567),(433,1121523865061171383),(434,12765709898993713258522),(435,1878069772211347548),(436,72542670448848202592682128),(437,8818512056613516525702),(438,1040455773166624934),(439,968374537145409671),(441,589330189051624733917589323914),(442,999912930287337647),(444,1135041812513849524),(445,9150670557827942441133),(446,1715922041670615066),(447,70730351792736862400528588),(451,1071955679106105374),(452,13577348635934058946608),(455,9298276039463033012434),(456,3514715),(458,968375087236792473),(459,623996742166819328860989325481),(461,9298276039463032750258),(464,999919527894007947),(465,12765709898993713274909),(466,5111783787408652626005323712725159),(471,616567892451844588970341572791),(473,12618009843415447429145),(475,1080992019110232241),(477,4612208498113818263600),(478,156546505898356639173873874174679359504390),(479,1589839396059635804),(481,557140422082090715004756181126),(482,623996741945458426917663637672),(483,7121276478999942758446),(485,132507124932784),(487,1089990970819895442),(488,1089988771796639890),(489,1135043461982863540),(490,1878069771674411100),(492,8892357587952331268290),(496,1589839395522699356),(497,75264635363083714307678375),(500,1094498966211616915),(507,37783101309053563839307802),(512,95667310641286),(516,15772401871),(520,8486466149785069477952),(521,74962256325246109491724454),(522,299615645461891783585207615510),(525,279805582297415733729370046486),(535,1035943925054292115),(536,9187505488733838868674),(537,7121168354119737008158),(541,1044962122311327951),(543,3039579),(544,9187505488733100589209),(548,864790096045736000),(549,4612208489316382670877),(559,7084360468456138932288),(560,8191345276104118845470),(565,70730351788228314701971594),(569,810743601982406702),(571,29319808829438021958082586),(572,132502896615594),(576,7084337949358422884416),(577,1139516270921973824),(579,15772426447),(580,1085498363825438865),(581,37783396492986990253768733),(583,1026919682765324456),(592,100616656593031),(597,12986944725439192760337),(598,2535581007247682056356713288040480),(599,15101190319),(602,106114550038574),(610,122609438769182),(613,113811266068619),(615,4612208489316382646289),(616,1080992019110232232),(617,1121530463808970936),(618,15705358563),(619,29319808829433623911571482),(620,58639691477378641496719494),(621,9187523484988258820246),(634,9002839832431151603742),(643,589328374629706489465985630342),(646,8781677105915740168367),(648,1116991675178483832),(649,12765628834200420999194),(650,130856983937054),(654,1071958427885191337),(655,981870491076845706),(656,1040449725382910154),(658,1103514963975757970),(664,106114550399022),(666,68917073748282960992862402),(670,8781677105915471716520),(672,623997044361412274516124950697),(684,13208904641871515795486),(689,114852565094406983399596124),(702,133602609111123),(704,68007981005049546466902045),(709,9298276039463032791218),(713,123706736386201),(734,13872496542212319518776),(737,101716839489705),(748,7637740267719808303134),(750,14499438098204019736582),(752,69521425950599287017750662),(760,8670987648019868278922),(779,2028448957264014187361744988487686),(780,15532703509397612847192),(786,3481969),(787,1715986363503575072),(788,3547457),(789,190773656911964),(790,3350797),(793,3547417),(794,3547421),(798,1121523315305275561),(800,12987016787981905403921),(802,80273610948638),(803,130853629116555),(805,1035908187906162790),(808,101716571013289),(809,1080944184179867760),(810,3449209),(811,702641815480746012),(813,1053922586415644778),(814,8301904123565697523758),(815,27808651554922487624187926),(816,15052993570294320398402),(820,1135030266030686301),(822,15503966415),(828,8966171562752638926986),(830,927837183837200401),(832,29319845722928921511723030),(834,67706967170390784600113296),(838,3416411),(841,1058466873409683595),(847,58639654561363699512197254),(848,1053940181017772170),(849,123706736386193),(855,8781708646507972477098),(857,73148203431966121018425546),(858,3383659),(861,104576695564619044209549341),(863,16175128798),(869,73148535482366097423524041),(873,1616856045618741298),(874,579423041886100374585972310154),(877,1135012671227568284),(881,133603012305062),(884,824252201505603735),(886,136904768422005),(889,1121502421899804825),(895,125908511481958),(901,123709353738286),(907,684627416971264024),(911,873796744135131270),(929,96218677297201),(952,864771402066083904),(954,927821796849270862),(955,963869287847886934),(956,981864992377716826),(957,1008886590141939808),(960,133602072543379),(961,15973703887),(963,614090803816416130059611087046),(964,1135006073687965820),(966,1040432681274695830),(1010,1089999759597133854),(1011,3121499),(1015,12618090910408166268950),(1018,101167352037427),(1023,869290397138223150),(1025,15033876576),(1028,284755528881373903497283764246),(1031,130857655943341),(1045,75263602093181567148851248),(1046,15369437304),(1049,3383655),(1056,13872496542763753201752),(1059,36574175471427834488602680),(1060,106114416181278),(1061,15772016806),(1062,3481959),(1064,614090803816416130059610947782),(1065,5111781311525474403186864887676953),(1068,828762948495417479),(1069,1121502421899878560),(1073,3023207),(1078,8781695141208057634991),(1083,3514721),(1085,1121520015226888345),(1086,1085473625417785504),(1088,3383643),(1091,1076465869292830766),(1094,3449175),(1095,3383639),(1099,2892119),(1100,3416445),(1101,9187573042176412975271),(1102,963876435008340014),(1103,9298028306845622304814),(1107,1491118),(1109,15973753047),(1110,133606032556210),(1117,1071983717189550255),(1122,31435871735624143372337174),(1124,1044962120432017583),(1127,8929088872837496332352),(1128,13208413754460270542886),(1129,122607291908235),(1130,783706608773414958),(1132,130853696299147),(1133,1035923583082487942),(1135,614091106047893552814687125672),(1136,1071962826468614313),(1137,16711983288),(1138,101167351906451),(1139,101167351931027),(1142,1135039063399211180),(1144,3383667),(1149,130853696299181),(1151,1135043453391888414),(1154,3121521),(1156,1711436585998639196),(1157,14020088509751603503133),(1158,1071985919098314891),(1161,3481963),(1162,130853629173930),(1163,15973343405),(1164,113811198918825),(1168,71939646493174924548374592),(1169,1711436585461702748),(1173,13577366650333239574576),(1179,1071953480082743435),(1185,1697914241036337190),(1188,11745468582),(1189,9002983991055238496320),(1191,69519986937908557633470598),(1193,106115020226720),(1199,133602945056918),(1200,1013431976446238880),(1201,74961702850856956909060248),(1202,133602945089690),(1204,106115221528736),(1206,12987016787981636993041),(1208,2072750),(1213,133605831098551),(1216,16175161566),(1221,13356005721448725102666),(1226,134156727894199),(1228,783705505301643295),(1229,1425565),(1233,869295345343209638),(1235,1094503914349478027),(1237,226507784880236),(1241,134156727763127),(1244,3514711),(1263,896317493198766215),(1264,1121523865061089449),(1270,8486331036855090659496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1779136 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64249828708cd 0x11d44018003823e 0x248c191846d08f6 0x435e86fb0a5a) (w 0xe401780e501ba 0x3540cd820d06a2 0x645380190356 0x4d406e84750005)) (q (w 0x1ad42968323002a 0x834236819b0d2e 0x434c88991246 0x229c00c81ab01aa) (w 0xe1a88039005e 0xec424c83b30ea1 0x374077846908ce 0x200c237847b023e))) (q (q (w 0x248c191846d0006 0x223c35a88990a5a 0xbc00086970d32 0x66c10683510072) (w 0x229c00c81ab01aa 0xf52000c01d0562 0x200c06e869908f6 0x1c5409d812f00ee)) (q (w 0x35400e82b10002 0xe401780190356 0x61a888a7002a 0xec3a880bb01b5) (w 0xa343b182a9082e 0xe20786f3051e 0x6610281ff1091 0x4a43a480038006)))) (q (q (q (w 0x98425484a5021a 0x6600c82c2803b 0x434094802f8e92 0x412380028067) (w 0x7bc154400384c2 0x924108816505e6 0x10c3a8403b848a 0x77c2c280bb09fe)) (q (w 0xec05c86450996 0x15ec49186f90c4a 0x129c47380030556 0x741c0874f0066) (w 0x152c1f086410e02 0x5f2001c2610002 0x203c47680271136 0xcfc2a385430486))) (q (q (w 0xf200ec573035e 0xaac31e8027851e 0x86412081070bb2 0x105c2a38763003a) (w 0x19143a881af067e 0x1d642fe80b90176 0x98400088e7081e 0xcfc2a3401d8ae6)) (q (w 0x5dc27781a50802 0x62c1d2803d02e6 0x1d4420b80430ec6 0x1d642fe8615093a) (w 0x410882190ae6 0x239c00e82450492 0x14fa00ec2610002 0xaac1538173020e))))) (q (q (q (q (w 0x9fc0b681068067 0xca020c219007a 0x1d642fe8041051e 0xce0d780010432) (w 0x101c2a4854f0049 0x1094280875104ea 0x1d8c47f8417083e 0x15c4155875b074a)) (q (w 0x17f401986130aea 0x83c20782610eb2 0x90410c87610422 0x1c542bf875d0002) (w 0x128401382aa804b 0x1d64012864502e2 0x438a826111ce 0xbb44dc83f4804b))) (q (q (w 0x4142d2875b0db2 0x1a4c3a9849f0772 0x16e41bc852507ce 0x1d443b0874f0bee) (w 0x1060ee82aa804f 0x1d4420b80270ec5 0x2a405c80bb0c8a 0x86410880250492)) (q (w 0x239c20785fd041e 0x1d3c1c082610002 0x15fc001875d003a 0xe92012c7550e2a) (w 0x62c11985750662 0x10c2fb8615020a 0x1d8c14580f3093e 0x1d443228417035e)))) (q (q (q (w 0x91412183950172 0x103c473801d004a 0x9843ac80010bfa 0x1c54001875d0afe) (w 0xbc380401d8eaa 0x112c267810d0252 0x49c00c8700804b 0x16d43b0402f821a)) (q (w 0x1d22028c3b10772 0x2d2017c129005e 0x38c01085dd0c62 0x1a041f78455008a) (w 0x1a5c440888f08ee 0x16e42254021894e 0x1d2c11a802100a2 0x9841ca87510e82))) (q (q (w 0x1d82010c0010e2a 0xec41eb85b5077a 0x16e43ab87410e96 0xb9c177803f0d02) (w 0x2e43a783f30c8a 0x239c12283570152 0x1d4c01283110a9e 0x129c34b888f0042)) (q (w 0x1d44001875d005e 0x438a8261072a 0x1161a083a08043 0x2e412481770749) (w 0xe942b8803280a7 0x84410c87590bfa 0x1abc22040338002 0x1a4c02280270c26)))))) (q (q (q (q (q (w 0x1d4c1d883570682 0x2ec3a887ef0d02 0x6bc01982490152 0x1d8c02986450022) (w 0x129c34b83bf111e 0x84410b8761005e 0x74010820f0432 0x17f42bf80030eba)) (q (w 0x9843aa87590002 0x82c0ec40038e2a 0x15bc010c211003b 0x401c82ab0352) (w 0x1440798752804f 0x1d4405486810516 0x16e40138395048a 0x4a413080010896))) (q (q (w 0xe415581a90e92 0x1d3c04884ca804f 0x1bc441984eb05da 0x13fc2fb85b90c0a) (w 0x105c021875b0ec6 0x90c3a8816102e6 0xaac3a48261072a 0xce000840f0072)) (q (w 0xcc108820b05e5 0x1d54000800d004e 0x9e01c82ab0ade 0x10e47388590c89) (w 0x1d7c01c82ab004e 0x1c5413080010006 0x1160b281dc8007 0x1a643b188990181)))) (q (q (q (w 0x1d3c3a88143082e 0x98412485d90176 0x4207800d000a 0x14e14c803c80a3) (w 0x1440b286e9048a 0x3b413087590ebe 0xca028c0010352 0x6a4028856f0042)) (q (w 0x241449540218002 0x1222028c9230067 0x41c0c940558ade 0x1443ae89a70aea) (w 0xae40b380550ebe 0x128c15b87490692 0x17f40d48021021a 0x3b438a87550002))) (q (q (w 0xada010c0030e52 0x401082ab025e 0xc39487150eaa 0x17e0b381068043) (w 0x1d744d385750326 0xd241c681e9095a 0x1d5400085fd0e02 0x1d7c15581a90e92)) (q (w 0x14e029828a80c3 0x3b4006875900b2 0x82c46c40598352 0xaac14a80610ade) (w 0x4b402c406181da 0x8414882ab00c2 0x1c5413080010bfa 0x2010c0030e52))))) (q (q (q (q (w 0x8438a82610086 0xe00187291336 0x860ff82050079 0x86c44782eb07e5) (w 0xc441da85c10d2e 0x10643408025094e 0x94428b87510eb6 0x9240cc80a9017e)) (q (w 0xf40bf816b006e 0x1d642fe8021051e 0xe43af87410e96 0x48c00082190ec2) (w 0x8600187550e52 0x242430286ed0ec5 0x22642c484ff006f 0xe3434e86990c4a))) (q (q (w 0x84380864103c6 0x1d143aa899b0e52 0x1d8415580390ebe 0x214a010c0010432) (w 0x934134826505aa 0x42fe82190042 0x8615580030eaa 0x24132816b0485)) (q (w 0x1d64000828d051e 0xaac32280210c8a 0x1a6444c80368043 0x1c0437186410ec2) (w 0xaa400c81850322 0xa3414782bd0582 0x1d54000899b0e52 0xde15580390ebe)))) (q (q (q (w 0x99400180c70d09 0xaac147828d0552 0x131c2ac40598002 0x8642d9801b0396) (w 0x18943b085090712 0xefc2dc81811066 0x129c22586970d3a 0x1d043a580010852)) (q (w 0xaa40bf81230e8a 0x152c3ae828f051a 0x6e15580390ebe 0x30c2a283390861) (w 0x145c3718249020e 0x142fb85f50316 0x15c07f40618022 0x198431a80a30c5a))) (q (q (w 0x109c21086fd0436 0x1842dc80250c0a 0x15443ae801b0ec6 0x1d642a4854b0a9e) (w 0x1d7c3ab87410e96 0x9940bf803f0072 0x4147828d0552 0x15e06382ab0246)) (q (w 0x1d6c371857302dd 0x13fc0c5821d0396 0xd8c415863d0e9e 0x21dc3a887630286) (w 0x103c20c84291066 0x181c18886f10df6 0x99402c807100ae 0x4146828f0552))))))) (q (q (q (q (q (q (w 0xaac01c875f0e8a 0x1ca409180370042 0xaac14880030eaa 0xde04a828a8043) (w 0xaa41328057848a 0x8410b828d051e 0xe92010c2ab0002 0x6c2dc87630b6a)) (q (w 0x1d4420c83110896 0x90c05e809902da 0xaa40918265048a 0xa44146828f0e52) (w 0xaac01c87590bfa 0xc3aa8001042e 0x131c11287608037 0x1ad444c852b0ac6))) (q (q (w 0x42fe86970d32 0x1ca2030c54b0ec6 0xaac091806f8522 0x248c313808280e3) (w 0x624023829100b2 0xa3c15481b1030a 0x1d7c0008243051a 0x8403882ab0072)) (q (w 0xa0c3ae87550006 0xa412240478042 0x91202cc2190dc6 0x1ce014816b007a) (w 0x1cc03ac2830485 0x11c0d781a50c8a 0x8400d87590002 0x129c030875c8037)))) (q (q (q (w 0x1d8c1548429034a 0x6c12f826904ca 0x1d7c010819b00e2 0x1d5400082ab0072) (w 0x5c432240038006 0x15d40d589148037 0xf413182428043 0xaa2023c7590552)) (q (w 0x1c61468061851e 0xaaa03bc5f50316 0xaaa03dc0390416 0x7040ea407d851e) (w 0x1f64a4807c8107 0x22e29586b51355 0x2363ae854b0fca 0xaa2048c1db0555))) (q (q (w 0x67c0488165045a 0x11a048c3510556 0x22ac3aa404784da 0x1c5420e84290ea2) (w 0x18612f8060813f 0x162c3b088ff0119 0x67c0e9803d008e 0x15d42fe87590336)) (q (w 0x1d6c2b7875f058a 0x11e03082ab0af2 0x1d4a045c4c90115 0x5c432280f306ca) (w 0x1ca4378888103aa 0x37c1d8809d0c06 0x25944bd82990382 0x15d43ae854b058a))))) (q (q (q (q (w 0x752046c56f0ebe 0xfda050c2ab0476 0x3c432240a388ea 0x5c4051875301e6) (w 0x28414581d501be 0xaa414c81c10e52 0x1d743a78047045a 0x15bc2ba857b0ebe)) (q (w 0xe1a023c0610556 0x11c03082ab045a 0x18620e87ee808f 0x8b4050c29b0551) (w 0x75a023c0470eca 0xaac0c681870122 0x1d42048c04704ca 0xbb442340a583da))) (q (q (w 0x194415540ad883a 0x5e2057c04704ca 0x92c05480a506de 0x1d3c05781a90506) (w 0x15e42bd875f0eb6 0xaac3b180910ade 0x11c0c3826504da 0x11e1308715049a)) (q (w 0x11c1a882bf0029 0x41498764802b 0x44322404786a2 0x59c4b840918016) (w 0x6440ea40a5808e 0x25c40b285f9015f 0x11c14b829b0552 0x59405740b5802a)))) (q (q (q (w 0xa5c14d82a912e2 0x111c06140c1808e 0x25b43aa80c7886a 0x168c09286d910ee) (w 0x212c0fa87e50e02 0x1ca4149874903aa 0x1d84087875f053a 0x83c12480970dc6)) (q (w 0xaa44b881650486 0x2943ad82970536 0x17d42dc80b5081e 0x32602380150182) (w 0x184c3f282f908c1 0x77442587510a4a 0x2a43718761017e 0x90c1078249012e))) (q (q (w 0x18340648015008e 0x2d420780c10bea 0x90c14280a50eb6 0xa6c4b882a902ca) (w 0x2960238015052e 0x1b8c121821103d5 0x2d60528047002a 0x1d54001847b00dd)) (q (w 0x8640db406f8556 0x306061824509b6 0x17d40378435088e 0x2943b28047002a) (w 0x111c06085f48193 0x8441bc40c1886a 0x23448b40cd8432 0x16e43b281b70552)))))) (q (q (q (q (q (w 0x17d41198047014a 0x11c05a80c902ca 0x1cc12140b5802a 0xf940db80cd02b2) (w 0x1d6405a80590bea 0x2d60528047002a 0x5dc0ce80390555 0x15cc3f240c982e2)) (q (w 0x1d4c03382f90e9e 0x1a8c30a84650e02 0xf4422684b70962 0x1d143a88761081e) (w 0x1d5423d800280cf 0xa443948067087a 0x6443ad885b050a 0xaac03e82a90a2e))) (q (q (w 0x2fc0548059063e 0x84410782490172 0x542f580c90486 0x1ec1db4067808e) (w 0x844033816703aa 0x11c00a80c90486 0xc7c2f580a50eca 0x82c1354067816a)) (q (w 0xc7c05784d080f7 0x32428b82a88193 0x84405a807b00fa 0x1f602380150486) (w 0x92403e80c700dd 0x2943b28047002a 0x1dc155407d80ce 0x2d403e85eb002a)))) (q (q (q (w 0xf642b0859880ef 0x12aa064c325087a 0x21dc06487550232 0x1f943a784e90d62) (w 0x1c0410580210996 0xec10c8211007a 0x11c00a8759048a 0x1d242b7840f0122)) (q (w 0x15bc00e403b8072 0x11ec0138206803b 0x1d5400e82950e52 0xec2b780a50eca) (w 0x541f181730eb6 0x5840c580770bd6 0x2d427f80670c8a 0xec063807d008e))) (q (q (w 0x1dc1f181730eb6 0x191403e81610316 0x2d427f85eb00ce 0x13a2013c047002a) (w 0x8cc00e403b8da6 0x7600a80270bee 0xb74154808d06f1 0x17dc26885b90466)) (q (w 0x11c00a85790bf2 0x7448a80a50eca 0x542fb401d804e 0x9c00e82a90466) (w 0x740228046803b 0x1b5c42681bc808b 0x1f941ef85a30342 0x1d3c27f85b906f2))))) (q (q (q (q (w 0x15d42fc85f70eb6 0x11430985790af6 0x1b8c1218761041e 0x5400e815502ca) (w 0x9c04880a5008e 0xc04084bc803b 0x40c232875308ea 0x11602382ab06c6)) (q (w 0x152c0a781cd0115 0x114309827f0eba 0xa4419983df0e52 0x1d841bc8107050a) (w 0x62c3ad86e30486 0x540aa81530c7a 0x1d7c3a280a50eca 0x13fc08185b90072))) (q (q (w 0x11c00e82ab06c6 0x1c41554027804e 0xaa200ec027003a 0xa3c14683a502da) (w 0x11c00a87590072 0x11610b8056804f 0x760238015003a 0x19e23a837d1211)) (q (w 0x1de3b282970141 0x11c10b801500ad 0x19e1dc806680af 0xa44076801b0555) (w 0x15242c2401b808e 0x1be43ae86250a8a 0x23fc484814f020e 0x1d6c28087650b3e)))) (q (q (q (w 0xd3a03ec01d0ec6 0x131c3a784e910c6 0x1d841cb839b0ae6 0x1c0430a81e300fa) (w 0x164c35185010786 0x6140b682c30eb6 0x1d7c154847500de 0xe4147828d0eca)) (q (w 0x1d8c155874512e2 0x6c3948161003a 0x191407987530096 0x11c12182450052) (w 0x1f61458057002a 0xcec22b85490c55 0x16cc2da84d50762 0x96c09082ba8103))) (q (q (w 0x1bf41ca86290e2a 0x1d8403389090ea2 0xa3411987490102 0x24540ec82a903be) (w 0x743b184750442 0x12c00d872901be 0xa432280f30ea6 0x5941458057048a)) (q (w 0x11c121807d02e6 0x1f40b28077002a 0x6e02380150486 0x1aa03bc5750a8d) (w 0x14bc29482570a9a 0x1b0c31486b50576 0x1c04092834f0d9e 0x1d5c3a081d503ea)))))))) (q (q (q (q (q (q (q (w 0x5fc0e4801d0ec6 0x142ec874f007e 0x11c0b2874300ae 0x16c2428466807f) (w 0x754027861303ea 0xc8c194875303ba 0x212c3ae87e5007e 0x15c00285d90e9e)) (q (w 0x59414987490e52 0x1d8c3ad8501008e 0x1f94056403f803a 0x212c3a8825b0e9e) (w 0x10c05f87151232 0x1d8c3ad803f0c8a 0xa4c3a48057003a 0x11c0b280150492))) (q (q (w 0x1ec3af804702ce 0xa7414d803d02ca 0x11c10882190eb2 0x35a01fc01b050a) (w 0x1d6c0ef875d0a96 0x1d7c0b381d51096 0x844107876300f6 0x1d8401f88ff0eca)) (q (w 0x74023801b0432 0x14041bd875e80b7 0x168c36b884d09d2 0x1d6c01081c70fca) (w 0x5840b28173007a 0x1d6401f88ff00b6 0x1d84107801d0ec6 0x86023801b0432)))) (q (q (q (w 0xd3c23a83670d89 0x1c043a7875303c6 0x1a8c13f8573034e 0x14040a782c30eba) (w 0x19143ad810700de 0x5840b5818502da 0x15c3b18047002a 0x1d8447f87650e8a)) (q (w 0xaac01c875f003a 0xb9417682b4807f 0x15c0e788d080af 0x16942f183b1081e) (w 0x1bdc41988f10caa 0xe43af85010de2 0x1604351806280af 0x743b180571212))) (q (q (w 0x1d3c15587450ec2 0x1d54017825080af 0x184c2b9824900ae 0x543ad810704fe) (w 0x1d941558039008e 0x1ca400e876111fe 0x11d428a8754805f 0x23c4378890908f6)) (q (w 0x15c40c984c70b46 0xaac01c8763005e 0x743b088ff0eca 0x164c161402f8e52) (w 0x6442f1809f00de 0x743b184f709fe 0x14202bc0150556 0x16040ef8701070a))))) (q (q (q (q (w 0x1d7c00a82c30032 0x78c1dd40198072 0x6435184330e02 0xe43af854b0e8a) (w 0xcbc00140198556 0x184c2bb874f0032 0x1f941d8875b00ae 0x23c432a85a30b4a)) (q (w 0x152c30186f10dee 0xfc017875d0256 0x23fc3af8729007a 0xe4148828f0eca) (w 0x1d8401082ab12e2 0x6c1078219050a 0xe00e80470eb2 0x1d6c00cc501029d))) (q (q (w 0xa343af82a902da 0x5840238039051e 0x16ec00c401b8b76 0x9c00d87628033) (w 0x1d5200ec7650ec2 0x103c0608021804a 0xe5c2d9889b0b72 0x6bc3ae84d5003a)) (q (w 0x1d9412280290c8a 0x5b4148872912e2 0xaac14682a90316 0x90c00181bb03a6) (w 0x58a00ec015008e 0x9c1e9876309ea 0x14ec2b9897b0e9e 0x2640d887150ea2)))) (q (q (q (w 0x7400688e7017a 0x1d7c154816d0eb6 0xaac4b88039051a 0x5840e980a90376) (w 0x11c00a8243048a 0x7600182830006 0x90a012c16503b5 0xaac023801502e2)) (q (w 0x9ba017c0030506 0x7430a403f878a 0x1d3c3f784c480a3 0x231435882ed1372) (w 0x17dc27f840f09d2 0x1d4a02bc0150bea 0x96c20e848b0926 0x14402b876304a2))) (q (q (w 0xa543b287290242 0x2a415482970466 0x91438a816102ca 0x11c00a80430486) (w 0x1d840d4819f0e92 0xaac0d587e50506 0x2f412240438006 0x15e0b9824280a3)) (q (w 0x1443a880430eb6 0x54141802f0c8a 0xc15581a9008e 0x5cc0428214805f) (w 0xbc10c86e3048a 0x5415581a90356 0x2102017c003008e 0x7404f85011286)))))) (q (q (q (q (q (w 0x10e01780390ebe 0x226c20784b10041 0x54371802f0586 0x1d8c30a8021808e) (w 0x6140b6875b0086 0x16e439487650552 0xa44149828d098e 0x2dc2db85b50376)) (q (w 0x9140b080850c8a 0x11c00a86e300b2 0x10e017801d0006 0x10c0178293004d) (w 0x1d3c03f875280b7 0x234448482ed08ea 0x1b7c37088331132 0x1d4416183531082))) (q (q (w 0x1d6c083864500a2 0x6140b6816b0eba 0x23fc154801b02ca 0xa4c14687290eca) (w 0x16c3b181bb0522 0xc023801502c2 0x1d8401780390ebe 0x11c00a82430086)) (q (w 0xf2021c0030506 0x16e122824902da 0xe5c3b0801b0485 0xa3414982a90eca) (w 0x68c0178047002a 0xc02181af0eba 0x6e00182830bbe 0x5b401085b90339)))) (q (q (q (w 0x1ca43b28027030a 0xa44149824300e2 0x6c3b186150506 0xbc01c80430346) (w 0x540238003003a 0x115c2be86048007 0x6e0f58362802b 0x762fa81b70bf1)) (q (w 0xb0c25f818f0201 0x5ec2d140218276 0xbe1198994804f 0x1c9400780130e2d) (w 0x196a021c7250012 0x204c009800f0012 0x4c004814680d7 0x8b40c3815f00df))) (q (q (w 0xe6a038c24b048a 0x1ee13482650166 0x4c00780090ee9 0xf2c181407d8ff2) (w 0x4c004877a8103 0x3c00b408b801e 0x22e405808a802f 0x3c00980090c95)) (q (w 0x4c114408d9022 0x27e15680028123 0x90a050c2b30005 0x1f401181650126) (w 0x184c146828f0526 0x1e4c04f87cd02ea 0xb641c740938142 0x6c2052c2d305a2))))) (q (q (q (q (w 0x2452056c2c50a76 0x11bc25440b58352 0x32619e80848183 0x52067c4470bed) (w 0x17da00ac8990d1a 0x30206ac5cd04e6 0x15d40ed40c1871a 0x376162861481b7)) (q (w 0x38e0ce822b0749 0x396113822d0485 0x14a074c19f0079 0x3c34f40f781da) (w 0xf40af80130012 0x3ee0f788fa81f3 0x402382b10f8d 0x3f6119800e808f))) (q (q (w 0x9207fc51709f5 0x3c037410183ea 0x3c07a406f82be 0x205c04840f58026) (w 0x40e0a282428123 0xa2a087c009001e 0x17e207ac06f01ea 0xf44f641198a1e)) (q (w 0x48614b800e823f 0x5a07ac35501e9 0x43a00bc0090026 0x524081410f86aa) (w 0x2400986568207 0x4c3294125801e 0x17d2093c00f0012 0x44c398412d8b9a)))) (q (q (q (w 0x39c196845a825f 0x4c63f3860081cf 0x43a099c0ed0ee1 0x7a087c15f0026) (w 0x28400f41398072 0x184c17080f4827f 0x2dc0a241418166 0x2de122824303c2)) (q (w 0xaac4b880a10271 0x47408b871c8273 0x3c0048778822f 0x205409341438026) (w 0x50e4028142824f 0x1cf200bc711002d 0x6a0a5c82908f6 0x5540c281910dc6))) (q (q (w 0x99443e401b84ca 0x53e4168354829b 0x1e044bd853b0cf1 0x30c006842f012a) (w 0x16430a824502da 0xd0a0a9c2190dc6 0xb42f0415986ee 0x102a0b1c249081a)) (q (w 0xc2c4d1416b8f0e 0x97c03d416f82aa 0xbec37f816a80f7 0x1b2c064852082d7) (w 0x1e1c42880870412 0x139417d86ff0876 0x13940b540878826 0x238c147811e8193))))))) (q (q (q (q (q (q (w 0x9942a0411f84d2 0x4c0a2804882d7 0xac1ff82cc82eb 0x4de09b871282ef) (w 0x185414684f10735 0x13da0bcc2190dc6 0x4920bdc16d0322 0x125c04941258e72)) (q (w 0x5f6408827a8127 0x3f20bfc57910d9 0x9dc01040fd89c6 0x6062bc88ba8043) (w 0x5aa0c1c61303b5 0xf2c46f416b8526 0x8e05080228313 0x1c2026c1230099))) (q (q (w 0x127406440718376 0x48e47183a48193 0x38a0c7c155072d 0x127404340e391c6) (w 0x4942a5890a810f 0x1ac093878900da 0xf7416f86d48327 0x3620cbc46b07a2)) (q (w 0x54c4f640d9840a 0x15c410c828f00f6 0xcc2b141538c2a 0xa7c15085108067) (w 0xa3c14685108333 0xa3c14680908343 0x130416786b28347 0x3c0ba41a58a6a)))) (q (q (q (w 0x6c0af814f0012 0x9a447185df051a 0x5e4053401b8382 0x864147807a814f) (w 0xac27c879e82eb 0x85c10780c301ae 0x152c12182490b26 0x7c3d387a10b76)) (q (w 0x6140c887a50f46 0x5540ef81f3113e 0x75206bc12b04ca 0x59412181a78506) (w 0x5843fa8026835f 0x642dd854b0992 0x1e9c3d087a90f3e 0x6bc0d8c7a50f46))) (q (q (w 0x35e13280a101ae 0x11ac44780610f2d 0x1c6430180050de2 0x16ec2a580c307a2) (w 0x1ea43ca870b0b26 0x1e8c00f87a70f42 0x25c05485790f4a 0x92430a866d050a)) (q (w 0x28406b816d0486 0x384033409784ca 0xb940ac879281af 0xfcc1a785890f2e) (w 0x1b9c447862500c2 0x140405588410dbe 0x1c643cf8745083a 0x1c142dd8593020a))))) (q (q (q (q (w 0x1e8c00f87a70f2a 0x7cc44f82050f4a 0x25c0aa80a103be 0x36e0b280da80c3) (w 0x35c3cb4155803e 0x35e3d287a90e5a 0x1d1406b807f0cf9 0x36c3d387950e0a)) (q (w 0x41c0aa8135027a 0x41403080970142 0x1340924061812e 0x1fe03687890086) (w 0x25e0b985790825 0x1b43c484170895 0xa3c04581250eee 0x36e0868291051a))) (q (q (w 0xc4432081370189 0x1cf430386fb10ee 0x20a4406810d0296 0x2094410854b0332) (w 0x31606d88011052 0x9fa06dc5bb0895 0x4362ba828f0356 0x7c0ca8107018a)) (q (w 0x232062c0610142 0x180c37b86551082 0x49c021854b083a 0x1ac3bb806d0f12) (w 0x68409ac28d051e 0xa3c0868472826f 0x52e0838137051a 0x4ec0a581810a61)))) (q (q (q (w 0x28403082c1018a 0xfe01f818880c3 0x22a030c03900c1 0x43409b40c580fe) (w 0x52e083813783e6 0x994045807f0a21 0x254c161828f049a 0x105c30c407f8296)) (q (w 0x1444036817d0dee 0x2274093808b0326 0xa3c0f9828d021a 0x41c03f82670586) (w 0x1840ca8291003e 0x1b8203fc0a1003e 0xc6c420846d06ce 0x1c6403c85bb083a))) (q (q (w 0x1e9c3d487950f3e 0x258c05087a50f46 0x41c09b806100fe 0x123c06c8704826f) (w 0xcc3c98969070a 0x11b4336828d0046 0x1e9c3d480790636 0x1e843d287a30f3a)) (q (w 0x258c09b8105032a 0x77c03f80610142 0x1d140d280d68067 0x1c2c2988021088a) (w 0x2843c8879d0f4e 0xb5a010c06100fe 0x434035854b0592 0x49c0ef810702fa)))))) (q (q (q (q (q (w 0x1e60e0828d03e6 0x7cc0d0806d032a 0xa3444e889f0042 0xa4405080330382) (w 0x65408681348043 0x9941e3805d0a22 0x254c161828f04ce 0x8603080a10042)) (q (w 0x202019c5750a7d 0x1ffc0fd856f12a6 0x184010828f029a 0x5e44f640218142) (w 0x164c0a98023031e 0x29c161405d8432 0x17600f805d02ea 0xb14030c28d0735))) (q (q (w 0x28430a821900ba 0x5bc4f6405d8042 0x185410c82250ade 0x8402e898109aa) (w 0x6c2010c05d0d7e 0x176050801f0046 0xd8429880d91331 0x2843c9801f0e8a)) (q (w 0x18202ec05d0812 0x6fa03fc21909aa 0x1e7c23a8501002a 0x1e5c3d187a70f52) (w 0x37c07980a10e5a 0xe6c4d380ed098e 0x1440a8814502c2 0xa3c03d80590dc6)))) (q (q (q (w 0x17410c80a500fe 0x2044007405d8042 0x1ac04881030032 0x90c0b0816502be) (w 0x9a03dc36f00a2 0x2042013c5bb0992 0x1ac048803d0032 0xa0c0ea816102ca)) (q (w 0x6bc3c4407b80f6 0x6bc093407b80f6 0x6bc0d0407b80f6 0x84160828d00f6) (w 0x1e203dc05d051e 0x7cc44f81a100da 0xa3c03d82c3051a 0x31203cc05d0392))) (q (q (w 0x97c126828f0522 0x9940d0802304ca 0x864030407980f2 0x17411c84d500f2) (w 0x86405081b080bb 0x8402e8267072a 0x1404264803a80c3 0x49c036803d1022)) (q (w 0x594288806b0122 0x8441078061051e 0x86405d824902c2 0x8402e8267072a) (w 0xb40d9813e8077 0x2ec124818511b6 0x4ec09f402d84ce 0xec11c802d0586))))) (q (q (q (q (w 0xb6010805d04ce 0x21a01dc3ad0985 0x10ec1b680c90316 0x19743c9405d8aee) (w 0x4ac02e80a1003e 0x186010802d020a 0x60203cc023003d 0x18404b857902f6)) (q (w 0x18601681050256 0xa341cd828f0165 0x1ee082821902de 0xea030c02d00c2) (w 0x13e417b83ff12c2 0x55c0b6819100b6 0x81416181c106d2 0x284161801f0a62))) (q (q (w 0xb4082812b00ba 0x1e2010c0610042 0xb403d80210142 0x8601c802d032a) (w 0x85c028402d8526 0x14608d896c8077 0x1f7a02ec19f00dd 0x45c00140619012)) (q (w 0x8644a7895e80f3 0x1fe14d812080f7 0x4ca040c4711011 0x1d24089873101d6) (w 0x2960978748810f 0x29e0d582170515 0x294094811d0e51 0x31608e8644814b)))) (q (q (q (w 0x1f6c3e885130f99 0x21c07580c48193 0xf6c1834087814a 0x3162f083cf05ba) (w 0x7dc06bc16503ad 0x10443e640d98ade 0x26e04d83e881d7 0x21e05280ed010d)) (q (w 0x76c0ee818d00b9 0xdfc19b846280bb 0x4160fe87088207 0xc82086c0650e11) (w 0x1d5208bc54b0262 0x2943e987370222 0x4460048506814b 0x3fe2bc816901fd))) (q (q (w 0x185a08dc00d0d41 0x7d4086411d864e 0x4a60f983548243 0x92c1b780bd028d) (w 0x4c61168244825f 0x92207cc0f9007a 0x184c07c81650a3a 0x4ce12081dc81f3)) (q (w 0x1cc061828d0025 0x238c01e82450092 0x4e134828f02d6 0x9240ea826d01d1) (w 0x3a605f817106de 0x30a077c0ef00a5 0xb209ac005001a 0x21ec010413786c6))))))))) (q (q (q (q (q (q (q (q (w 0x9630980248043 0x19fc34681090191 0x3261ad810b07ea 0x114417685270e92) (w 0xec44d987de8277 0x1f5c116805c8297 0x1054443814d8556 0x2ac12680a10fba)) (q (w 0x5463a482610e3a 0xd401880890239 0x34429780e70b7a 0x244c34686df01a6) (w 0x1a0c33f888f0c66 0xee43f782f90d0e 0x1f32018c1150156 0xc43e880650f06))) (q (q (w 0x76c0cd81fd0e12 0x13240a8856f03ba 0x8bc3f089950fbe 0x1f243b787d504c6) (w 0x1f6412687db06a2 0x1c74155884b09aa 0x432018c74904c2 0x2260ea803583de)) (q (w 0x1f84136844908be 0x15bc44387dd082a 0x2843eb803100ba 0x1f6412683510556) (w 0x1d24130871d0156 0x117c04488868063 0x98c136805d0892 0x1f5c018841d0fc2)))) (q (q (q (w 0xd4415580a10e92 0x245a018c2610e3a 0x27414540d186d6 0x117c224821701a2) (w 0x5c40a2803b04c6 0xd4415581650f96 0x34e116828081a3 0xec130816501a2)) (q (w 0x1f2c1558171028a 0x38426b40d186a2 0x924108805c81cf 0x476309824b022b) (w 0x4740b282950891 0xd4415587d70532 0x51c05e80d082a3 0xd440b887cb0352))) (q (q (w 0x10a406d40bd8556 0x1f843ef87310fc6 0xa5414b80870e3a 0x100c05d85f71366) (w 0x8b4119828b07fa 0x112401e80bd01f2 0xaac3eb817102ca 0x184c020408786a2)) (q (w 0x2fc08a4041810e 0x1040d48147025e 0x1f2c3eb80870162 0x10630983510556) (w 0x1d2403280fb0e11 0x12743e686130556 0x147c14540418082 0x184c0cf8299016a))))) (q (q (q (q (w 0x19a44d98060810f 0xa5c14a84190466 0x21405b871d00f2 0x112411f80a90f9e) (w 0x1f440208241010e 0xaac0b287cb0fa6 0x52c23b406186a2 0x105c4a540798102)) (q (w 0x29406f8079081e 0x3f407b828b0e62 0x90404380610352 0x1f3c3eb80a9047e) (w 0x5943e987d10082 0x3e2030c3510556 0xaac3eb81a9122e 0x1352043c61306a2))) (q (q (w 0x8bc4bd8449101e 0x1e43ef83230762 0x106404080e708ee 0x914130871d0156) (w 0x3840438145042e 0x1840a88731014a 0x1f2c0b8817302ca 0x184c1a882ab0e92)) (q (w 0x1f4c3e880410f9e 0xfc444b805080c3 0xee420c87dd0e12 0x117c38e81f703ea) (w 0x4cc42c81830fbe 0x8f438f82190422 0xd4415587490f96 0x2a402087cf0c26)))) (q (q (q (w 0x90c072805c8083 0x4743e886130082 0x191c3eb82ab06a2 0x1f4c30982ab00c2) (w 0xd440a682428083 0x40408640518c26 0x1f5c028821106aa 0x126c3e683510e92)) (q (w 0x184c0ee819f0082 0x85c01b40518556 0xb944648410806f 0xc5c1bb892080c3) (w 0x1d2203cc6130836 0x41403c40818216 0xc5c27f87dd0706 0x1f4c04088c50836))) (q (q (w 0x1f640b087cd0f9e 0xaac028817301d6 0x10424d849906a2 0x1dc448b80fc80f3) (w 0x1f8413088e70bee 0x103c20c84170e3a 0x12643e787d30c26 0x1440b281710082)) (q (w 0x3ba040c3510556 0x29414a808788be 0x1440b2808100f2 0xd4415587d70082) (w 0x1aac00a87de8083 0x1f8423a88d100ce 0x1cc406787e30fba 0x8cc14b81a900aa)))))) (q (q (q (q (q (w 0x1f2c0a280c3052a 0x91424987d10f9e 0x1f64121816103c2 0xaac1a8805701d6) (w 0x560208497092a 0x135409d802f119d 0x5401b81ab0fb6 0x112402b82450fb2)) (q (w 0x42438480fb007a 0xaac3a487d700ca 0x1f3c049861306a2 0x10424987d1092a) (w 0x8b448b8448802b 0x5630982ab002a 0x540b281210305 0xaac3a480410126))) (q (q (w 0x6440c0401586a2 0x322017c41100c2 0x11443a4802f1096 0x1b8c3ef87cf0772) (w 0xbe1a882ab02ca 0xaaa020c37306e9 0x277c11840519232 0xbfc180804102fe)) (q (w 0x1440d481ab0256 0x114401787cd110e 0x59437180150142 0x1852017c3510556) (w 0xaac2bd8041802a 0x85c144819680c3 0x3c404c846a80cf 0x184033824280f3)))) (q (q (q (w 0x59437180150352 0xbc3e883510556 0x1d2409081d4805f 0xbc02887cd02ca) (w 0x59442582ab06a2 0x1d22017c3510556 0x6a448c87cd0242 0x1dc40d481d50556)) (q (w 0xbc01d8249017e 0xbe1a882ab02ca 0x38413580a30fb9 0x9043f187310db6) (w 0x1f5c145807f00a6 0xaac0d483510e92 0x1f7402a810c80a3 0xaac0d487490146))) (q (q (w 0x18614b848280ab 0x3b439880550fc6 0x752028c05101be 0x1fc12080558db6) (w 0x1f4407980ef0516 0xbc1a887d700a2 0x4ca040c2ab0352 0x2432052c5750352)) (q (w 0x15d4052828b00be 0x6a41a880810fb6 0x58c3e7405f8556 0x116a040c3b10772) (w 0xca404085a7087e 0x1f4403b87db0992 0x5406f80f30096 0x1e3408387d906b6))))) (q (q (q (q (w 0x1f7c02f8245041e 0x12e1a882ab0352 0x91401e81c5009d 0xbc3eb83510352) (w 0x262c240404f8556 0x1b5c489804f0646 0x6b43ed84c90fc6 0x14c12286db007a)) (q (w 0xbc3eb807f0352 0xd44155878d0fb2 0xf8c0ea404f8fbe 0x16e42dd87e108f2) (w 0x1f6c264804f0b46 0x14c3f186db035a 0x1e343ec804b00fe 0x17c122803d041e))) (q (q (w 0xd4415581a90fbe 0x1f42025c02f0fae 0xa2c079804f80a2 0xaac0d483510432) (w 0x14411c87da80a3 0xaac0258219048a 0x12e017801506a2 0x2544bd80a709a9)) (q (w 0x1b8c3b88173010a 0xee409d405180b2 0x17c43e787db00b3 0x1dc43ec81070076) (w 0xd44155817102e6 0x1f7c228804b06b6 0xec05f877080bf 0x1f642bc84fc8077)))) (q (q (q (w 0x212c3ed812b00b2 0x13643ef82ab0056 0x14402f803b0f9e 0x12c1a882ab0f96) (w 0xac12283508057 0x86402f824880b3 0xae1a8802b00b2 0x1dc202cc24906a1)) (q (w 0x12c02c817111ca 0x1e202cc3510556 0x22202fc0f1014e 0x1d243eb803d00ce) (w 0x17c3b881711096 0xaac1a8801506b6 0x17c3b881710486 0x1f4402c80510076))) (q (q (w 0xaac1ad804b0056 0xae017801506a2 0x28401588870081 0xaac0e980408057) (w 0x9842ef80d2805f 0x12bc075403b8056 0x106444687d307ea 0xaac1d1865f0d1e)) (q (w 0x98438e87cf0156 0x12e23a87490056 0xee43ef80dd0b6d 0x3c404e87d10096) (w 0xa64398828b01be 0xec3f082630892 0x1f3c01780610fc6 0x5cc0b280d1028a))))))) (q (q (q (q (q (q (w 0xaac3e5824b02e2 0xbe015801506a2 0x9b4025845f02cd 0x8dc07083b90fc2) (w 0x8643ef82110556 0x1d2438e83ed06a2 0xee01582610e62 0x1f5c018857900b9)) (q (w 0xbc11d82110556 0x21a025c02b06a2 0x170c14040518fae 0xaac01582610422) (w 0x2202cc351005e 0x16413680e9006a 0x1d243eb805d110e 0x8ec10882ab0142))) (q (q (w 0x85c3e581490056 0x12c3e78351005e 0xbe48b82aa8013 0x1f5c017822d001d) (w 0x240d4802b0ca2 0x8ec02a400f8556 0x3cc028807f0516 0x8b432883510fae)) (q (w 0xac15580090352 0x1f8c01d87ce805f 0x1fc1458053018a 0x1400a87d712ca) (w 0x19441a88167001a 0x15ec00481a90056 0x5601787d10556 0x1cc403080a30fc5)))) (q (q (q (w 0x1f4400a80df01da 0x15bc44387dd005e 0xac32880a1001e 0x3e15580090352) (w 0x15d411680b50891 0x6a4328800f0fb6 0x2601582ab0012 0xd44004823f0061)) (q (w 0xaac02085790056 0x3cc328804e801f 0x2fc3b881a90516 0x2411e823f0162) (w 0x284443802b06a2 0xaac02085750fb6 0x2400787ce8013 0x4f41614009813e))) (q (q (w 0x184c28681da801f 0x3e102800e802b 0x92015c28f0011 0xa4414680f5113e) (w 0xa4c023881b051e 0x28425a80a10926 0x14c40078998804b 0x8c04980030142)) (q (w 0x3e01280010bfa 0x94000861311c1 0x2654034400f801e 0x138c47180e1022e) (w 0x2cc092847500d6 0x49c0a1814101ea 0xa3c0078291051a 0x942fe80010046))))) (q (q (q (q (w 0x125c00180930072 0x9cc09640018926 0x134c0db8118801f 0xf409881268047) (w 0x960158165102a 0x9a4016402f8492 0x9401788d30012 0x944a48126805f)) (q (w 0xa0c0384031845a 0xbc40a80310ca2 0x22012c0250492 0x22017c12704ca) (w 0xae015802f04be 0xa3c093402f8486 0xbc0b28009051a 0x184c0168008805f))) (q (q (w 0x94017824103ba 0x21426a897a805f 0x6a40d586e302e6 0xa3447081108063) (w 0x67c40a87f10012 0x74c03a4035805e 0xbe015802f006a 0xd61f18233024d)) (q (w 0x1fc438f824302ca 0xac017828f004a 0x10613e81a68077 0x1c01482430422) (w 0x9440a87f10076 0x201a01dc0090056 0x60c39d81030d76 0x9f41488827011e)))) (q (q (q (w 0x1b641c880090526 0x212c40f84c90b46 0x3440a87f1103a 0x83c411875f0076) (w 0x16e43fd82430422 0x12e01586e30666 0x13e31e817701fd 0x13c02580af0be9)) (q (w 0xec0d480251232 0xf2012c02b005e 0x6a440a80250106 0x9601582430076) (w 0x594004828f0069 0x96015802f004a 0x6e134801b0585 0xd52015c6130a79))) (q (q (w 0x84406c826b03e2 0x5600a8008806b 0x4a201dc2170801 0xa0c0ea8009051e) (w 0xb2c12082110076 0x5ac08f403b842e 0x90410880148097 0x2200ac23d11c6)) (q (w 0xa4c00f404f8002 0x284155801300a3 0x13c00a80bf0432 0x14200ac03b0172) (w 0x4c47180410142 0x84410b82190012 0x2e411e800b0482 0x32a009c03b017e)))))) (q (q (q (q (q (w 0x17dc1d7872d081e 0xc2406682850522 0x1e943ca83d10526 0x86405080030e16) (w 0x10400a80bf0152 0xec005801311c6 0x85c108823d0482 0xa4c004400b8012)) (q (w 0x560d480348027 0x4c011804b0011 0x238c00a82190422 0x4e120800b047a) (w 0x84410b80410011 0x8f447180110482 0x1c2c00f40158016 0x10d42fb4023819a))) (q (q (w 0x4c11e801f0046 0x1406189710556 0x1600a82170016 0x85c43d804100a1) (w 0x2c00882410422 0x1411e88e30026 0x72002c0a10012 0x38a005c26d0a32)) (q (w 0x9b4005824900b6 0x14108821906aa 0x3641e5853c8017 0xa0c309813903f6) (w 0x1ac2a580268023 0x53c04b827f1022 0xd543c480910166 0x35a009c20f0c26)))) (q (q (q (w 0x184c017801303e6 0x4409f82110432 0x46149828f0506 0x132440981ab0065) (w 0x179c36f88f10b46 0x2842148811078e 0x10c26f84e109ee 0x2cc045851100da)) (q (w 0x99c13283550122 0x184c008824d0476 0xa3c1088219041e 0x20b400540118526) (w 0xa4c00885df04d2 0x5940874011851e 0x4e1478139051a 0x4402485df105a))) (q (q (w 0x4c121401584d2 0x6440a40138022 0x29c0e8803f00d6 0x5843098095008a) (w 0x13744ca80911036 0x20640ab815d09c6 0x30400b401d9022 0x7e44028113102a)) (q (w 0x24dc079875903f6 0x740a281a90516 0x11ec48486fb10ee 0x90c30982910e72) (w 0x2443f581e1048a 0xa3c0ae84dd132a 0x138c149881b02ae 0x2064050879d00ae))))) (q (q (q (q (w 0x5400880131016 0x13414887388023 0x2654149806d1036 0x56c40c880b0e4a) (w 0x93400a84dd09c6 0x44132825f04ce 0x99415e802a8027 0xa3c05083c6802b)) (q (w 0x460088013002a 0x177c134882d021d 0x61c116806e8027 0x5e149801a802b) (w 0x594147828d00f9 0xc00482b30f26 0x7614680088037 0x62c0168435026d))) (q (q (w 0x11cc0498021026a 0xe4159801f11aa 0x8601480030012 0x15ec25780110c29) (w 0x7414780210047 0x6c0048293012a 0x46a00dc2410516 0x1e4c00f8021090e)) (q (w 0xa4c12080390566 0xa3400d828f050e 0x68200ec0030012 0x2340d1806b0032) (w 0xba401881230f12 0x74012817302ca 0xa4c143828f051a 0x9040b080090072)))) (q (q (q (w 0x4200cc01b047e 0x12400dc02d0126 0x1400d401d8012 0x6400e401f8012) (w 0xa4c0234019803e 0x660048019003b 0xf200ec01d0011 0x924122828f02ca)) (q (w 0x994147807c803f 0x8c3fc801f04be 0x7e004801d0032 0x6e004801b0039) (w 0x91414782930015 0x7c3ce801b04d2 0x2400e80190566 0xc7c19a40198006))) (q (q (w 0x84c06a800f0092 0x160028248801f 0xda00dc2690092 0x2cc456401f8376) (w 0x8644b281bb002a 0x25ea00ac22d030e 0xdc04c801f015a 0x54125400d801a)) (q (w 0x1ea00ac219048a 0x5404d82c509e2 0x864003800d0496 0x160028242800f) (w 0xb2006c0390011 0x401640158022 0x4e0098001802a 0x1c1200ac0170001)))))))) (q (q (q (w 0x4f400c835b00c6 0x9a40028173002a 0xa3400940178002 0x194001401f851e) (w 0x1852001c019002e 0x91425880c7000e 0x2c091818b13c2 0xa3c146801f00e6)) (q (w 0x20b400a80050006 0xa4c00082690bbe 0x16149813f0007 0x4a003c01b0001) (w 0x594000800f051e 0xc0088195000e 0x8cc0ce400b800a 0x440ca800b0246))) (w 0xa4c00380050006 0x74006800104d2 0x12 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h55 h59 h61 h79 h93 h94 h95 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4122,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1223,Z2207,(R (R Z3198 u61 61) u64 64)⟩,⟨(R Z400 u71 71),Z1446,Z2356,Z3719⟩,⟨(R u94 Z716 94),Z1792,Z2652,(R Z3897 u79 79)⟩,⟨(R u18 Z981 18),Z2019,Z2872,Z4008⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4160,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1303 18),Z2236,Z3328⟩,⟨Z460,(R u94 Z1540 94),Z2435,Z3763⟩,⟨Z789,(R u98 Z1840 98),Z2696,Z3929⟩,⟨Z1053,Z2053,(R (R Z2933 u59 59) u61 61),Z4029⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1381,Z2265,Z3489⟩,⟨(R Z559 u79 79),(R u94 Z1646 94),(R Z2485 u128 128),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),Z1898,Z2749,(R Z3961 u79 79)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2091,Z2972,Z4046⟩⟩,⟨⟨(R u7 Z307 7),Z1423,Z2317,Z3641⟩,⟨Z622,(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3859⟩,⟨Z917,Z1986,Z2795,(R Z3978 u79 79)⟩,⟨Z1191,(R u98 Z2152 98),Z3085,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1227,(R Z2220 u123 123),Z3220⟩,⟨(R u1 Z414 1),(R u93 Z1490 93),Z2368,Z3726⟩,⟨(R u31 (R u7 Z738 7) 31),Z1796,Z2664,Z3903⟩,⟨(R u82 Z999 82),Z2028,(R (R Z2884 u55 55) u64 64),Z4016⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4167,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1322 82),Z2242,Z3339⟩,⟨Z512,(R u63 (R u31 Z1560 31) 63),(R (R Z2459 u47 47) u64 64),Z3784⟩,⟨Z793,Z1866,(R (R Z2721 u55 55) u61 61),(R Z3940 u79 79)⟩,⟨(R u93 Z1063 93),Z2057,Z2946,Z4033⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1392 u95 95) u123 123),Z2269,Z3505⟩,⟨Z569,(R u34 (R u1 Z1668 1) 34),Z2499,Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,Z2753,(R Z3966 u79 79)⟩,⟨Z1129,Z2102,Z2992,Z4065⟩⟩,⟨⟨(R u7 Z315 7),Z1427,(R Z2327 u125 125),Z3661⟩,⟨(R Z644 u29 29),Z1752,(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨Z950,Z1996,(R u127 Z2834 127),Z3982⟩,⟨Z1202,(R u98 Z2161 98),(R (R Z3096 u59 59) u64 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4142,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1262 93),Z2224,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z440 65),(R u94 (R u93 Z1529 93) 94),Z2380,Z3738⟩,⟨Z780,Z1824,Z2679,Z3911⟩,⟨(R u82 Z1009 82),Z2040,Z2901,Z4021⟩⟩,⟨⟨Z146,(R u94 (R u82 Z1331 82) 94),Z2252,Z3424⟩,⟨Z525,(R u63 (R u31 Z1572 31) 63),Z2468,Z3791⟩,⟨Z817,Z1877,Z2727,Z3946⟩,⟨Z1072,Z2064,(R (R Z2959 u123 123) u125 125),Z4038⟩⟩,⟨⟨Z249,Z1401,Z2276,Z3564⟩,⟨Z588,(R u98 (R u65 Z1694 65) 98),Z2538,Z3833⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),Z2768,(R Z3970 u79 79)⟩,⟨Z1156,Z2114,Z2998,Z4069⟩⟩,⟨⟨Z353,Z1432,Z2333,Z3680⟩,⟨(R u93 Z663 93),Z1768,Z2633,Z3873⟩,⟨Z960,(R Z2008 u71 71),(R u127 Z2843 127),Z3988⟩,⟨Z1212,(R (R Z2193 u47 47) u59 59),Z3117,Z4096⟩⟩⟩,⟨⟨⟨⟨Z88,Z4150,Z88,Z88⟩,(R u93 Z1274 93),Z2230,Z3319⟩,⟨(R u65 Z447 65),(R u94 (R u93 Z1534 93) 94),(R u127 Z2420 127),Z3759⟩,⟨Z785,(R u98 Z1829 98),Z2691,Z3922⟩,⟨Z1021,Z2046,(R Z2909 u128 128),Z4025⟩⟩,⟨⟨Z175,Z1355,Z2257,Z3446⟩,⟨Z546,(R u31 Z1614 31),Z2476,Z3805⟩,⟨Z821,Z1888,Z2736,Z3954⟩,⟨(R u82 Z1103 82),Z2076,Z2965,Z4042⟩⟩,⟨⟨Z275,Z1410,(R (R Z2300 u47 47) u61 61),Z3632⟩,⟨Z615,(R u98 Z1732 98),(R u34 (R u18 Z2560 18) 34),Z3840⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),Z2783,(R Z3974 u79 79)⟩,⟨(R (R Z1179 u71 71) u95 95),(R u34 Z2128 34),Z3013,Z4073⟩⟩,⟨⟨(R u7 Z361 7),Z1438,Z2343,Z3686⟩,⟨Z676,Z1782,(R Z2644 u123 123),Z3877⟩,⟨Z964,Z2013,(R u127 Z2850 127),Z3998⟩,⟨Z1216,Z2198,(R (R Z3122 u123 123) u128 128),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4124,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1224,Z2209,(R (R (R Z3199 u30 30) u61 61) u64 64)⟩,⟨(R Z402 u71 71),(R u94 (R u93 Z1478 93) 94),Z2357,Z3721⟩,⟨Z719,Z1793,Z2653,Z3899⟩,⟨(R u18 Z983 18),Z2020,(R (R Z2880 u55 55) u64 64),Z4010⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4162,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1311 u30 30),Z2239,Z3333⟩,⟨Z471,(R u94 Z1541 94),Z2453,Z3765⟩,⟨Z790,Z1852,Z2697,Z3931⟩,⟨(R u93 Z1057 93),Z2054,(R (R Z2934 u59 59) u61 61),Z4030⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1389 u95 95) u123 123),Z2266,Z3491⟩,⟨(R Z560 u79 79),(R (R Z1657 u95 95) u128 128),(R Z2486 u128 128),Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),Z1900,(R Z2750 u125 125),(R Z3962 u79 79)⟩,⟨(R u82 Z1115 82),Z2093,Z2977,Z4047⟩⟩,⟨⟨(R u7 Z308 7),Z1424,(R Z2323 u125 125),Z3642⟩,⟨Z625,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨Z938,Z1987,Z2802,(R Z3979 u79 79)⟩,⟨Z1192,(R u98 Z2154 98),(R (R Z3092 u59 59) u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1228,(R Z2221 u123 123),(R u94 Z3221 94)⟩,⟨(R u1 Z417 1),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2369,Z3733⟩,⟨(R u31 (R u7 Z741 7) 31),Z1799,Z2665,Z3905⟩,⟨(R u82 Z1000 82),Z2030,Z2888,Z4017⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1323 82),Z2243,Z3341⟩,⟨Z519,(R u63 (R u31 Z1562 31) 63),(R (R Z2460 u47 47) u64 64),Z3786⟩,⟨Z797,Z1867,(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨(R u93 Z1064 93),Z2059,Z2947,Z4035⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1393 u95 95) u123 123),Z2270,Z3517⟩,⟨Z571,(R u34 (R u1 Z1669 1) 34),Z2513,Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),Z2755,(R Z3967 u79 79)⟩,⟨(R u31 Z1134 31),Z2106,Z2994,Z4066⟩⟩,⟨⟨(R u7 Z318 7),Z1428,(R Z2328 u125 125),Z3665⟩,⟨(R u93 Z650 93),Z1754,(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z951,Z2005,(R u127 Z2837 127),Z3983⟩,⟨Z1203,(R u98 Z2163 98),Z3111,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1265,Z2226,(R u127 Z3260 127)⟩,⟨(R u65 Z441 65),(R u94 (R u93 Z1530 93) 94),(R u127 Z2411 127),Z3739⟩,⟨Z781,(R u98 Z1826 98),Z2680,Z3916⟩,⟨(R u82 Z1010 82),Z2042,(R Z2906 u128 128),Z4022⟩⟩,⟨⟨Z158,(R u94 (R u82 Z1332 82) 94),Z2253,Z3437⟩,⟨Z530,(R u63 (R u31 Z1573 31) 63),Z2470,Z3799⟩,⟨Z818,Z1881,Z2729,Z3948⟩,⟨Z1076,Z2065,(R (R Z2960 u123 123) u125 125),Z4039⟩⟩,⟨⟨Z261,Z1402,Z2281,Z3613⟩,⟨Z590,(R u98 (R u65 Z1695 65) 98),Z2539,Z3835⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z2776,(R Z3971 u79 79)⟩,⟨Z1168,Z2115,Z3001,Z4070⟩⟩,⟨⟨(R u7 Z356 7),Z1433,Z2337,Z3682⟩,⟨(R u93 Z664 93),Z1769,Z2636,Z3874⟩,⟨Z961,(R Z2009 u71 71),(R u127 Z2846 127),Z3992⟩,⟨Z1213,(R (R Z2195 u47 47) u59 59),(R (R Z3118 u123 123) u128 128),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4152,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1277,Z2231,Z3323⟩,⟨(R u65 Z449 65),(R u94 (R u93 Z1535 93) 94),(R u127 Z2422 127),Z3760⟩,⟨Z786,(R u98 Z1836 98),Z2692,Z3923⟩,⟨Z1023,Z2047,(R Z2910 u128 128),Z4026⟩⟩,⟨⟨Z184,Z1369,Z2259,Z3456⟩,⟨Z548,(R (R Z1632 u30 30) u64 64),Z2479,Z3806⟩,⟨Z822,Z1892,Z2739,Z3957⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2077,Z2966,Z4043⟩⟩,⟨⟨(R Z299 u66 66),Z1413,(R (R Z2302 u47 47) u61 61),Z3633⟩,⟨Z616,(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨(R u82 Z912 82),Z1958,Z2787,(R Z3975 u79 79)⟩,⟨(R (R Z1180 u71 71) u95 95),(R u98 Z2145 98),Z3016,Z4074⟩⟩,⟨⟨Z365,Z1439,Z2345,Z3706⟩,⟨(R Z694 u30 30),Z1789,(R Z2645 u123 123),Z3878⟩,⟨Z965,Z2014,(R u127 Z2852 127),Z4000⟩,⟨Z1217,Z2200,(R Z3123 u128 128),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4126,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1225,(R Z2217 u123 123),(R (R (R Z3200 u30 30) u61 61) u64 64)⟩,⟨(R Z403 u71 71),(R u94 (R u93 Z1479 93) 94),Z2363,Z3722⟩,⟨(R u31 Z727 31),Z1794,Z2654,Z3900⟩,⟨(R u82 Z997 82),Z2021,(R (R Z2881 u55 55) u64 64),Z4012⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1316 82),Z2240,Z3335⟩,⟨Z472,(R u94 Z1542 94),(R (R Z2456 u47 47) u64 64),Z3773⟩,⟨Z791,Z1854,Z2699,Z3933⟩,⟨(R u93 Z1058 93),Z2055,(R (R Z2935 u59 59) u61 61),Z4031⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1390 u95 95) u123 123),Z2267,Z3495⟩,⟨(R Z561 u79 79),(R u34 (R u1 Z1663 1) 34),(R Z2487 u128 128),Z3827⟩,⟨(R u82 (R u65 Z859 65) 82),Z1901,(R Z2751 u125 125),(R Z3963 u79 79)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2096,Z2978,Z4048⟩⟩,⟨⟨(R u7 Z309 7),Z1425,(R Z2325 u125 125),Z3644⟩,⟨Z627,Z1746,Z2594,Z3861⟩,⟨Z948,Z1990,Z2804,(R Z3980 u79 79)⟩,⟨Z1198,(R u98 Z2157 98),(R (R Z3093 u59 59) u64 64),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4139,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1231,(R Z2222 u123 123),(R u94 Z3222 94)⟩,⟨(R u1 Z421 1),(R u94 (R u93 Z1527 93) 94),Z2370,Z3735⟩,⟨Z777,(R u34 Z1802 34),Z2671,Z3906⟩,⟨(R u82 Z1007 82),Z2031,Z2891,Z4019⟩⟩,⟨⟨(R u65 Z130 65),(R u94 (R u82 Z1325 82) 94),Z2245,Z3380⟩,⟨Z520,(R u63 (R u31 Z1563 31) 63),(R Z2461 u64 64),Z3787⟩,⟨Z814,Z1872,(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨Z1065,Z2060,Z2948,Z4036⟩⟩,⟨⟨(R u65 Z239 65),Z1394,Z2271,Z3524⟩,⟨Z586,(R u98 (R u65 Z1689 65) 98),Z2525,Z3831⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2757,(R Z3968 u79 79)⟩,⟨(R u31 Z1140 31),Z2109,Z2995,Z4067⟩⟩,⟨⟨(R u7 Z320 7),Z1429,Z2329,Z3668⟩,⟨(R u93 Z652 93),Z1763,(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z952,(R Z2006 u71 71),(R u127 Z2840 127),Z3984⟩,⟨Z1210,Z2170,Z3112,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1268 93),Z2228,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z443 65),(R u94 (R u93 Z1532 93) 94),(R u127 Z2414 127),Z3756⟩,⟨Z782,(R u98 Z1827 98),Z2681,(R Z3919 u79 79)⟩,⟨(R u82 Z1011 82),Z2043,(R Z2907 u128 128),Z4023⟩⟩,⟨⟨Z159,Z1341,Z2255,Z3439⟩,⟨Z533,Z1606,Z2472,Z3801⟩,⟨Z819,Z1886,Z2732,Z3951⟩,⟨(R u18 Z1077 18),Z2067,(R (R Z2961 u123 123) u125 125),Z4040⟩⟩,⟨⟨Z262,Z1404,(R (R Z2297 u47 47) u61 61),Z3619⟩,⟨Z598,(R u34 Z1723 34),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z2781,(R Z3972 u79 79)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2117,Z3003,Z4071⟩⟩,⟨⟨(R u7 Z357 7),Z1436,Z2339,Z3683⟩,⟨(R Z666 u79 79),Z1778,(R Z2641 u123 123),Z3875⟩,⟨Z962,(R Z2010 u71 71),(R u127 Z2847 127),Z3994⟩,⟨Z1214,(R (R Z2196 u47 47) u59 59),(R (R Z3119 u123 123) u128 128),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4154,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u93 Z1280 93),Z2233,Z3325⟩,⟨(R u65 Z450 65),(R u94 (R u93 Z1536 93) 94),(R u127 Z2425 127),Z3761⟩,⟨Z787,(R u98 Z1837 98),Z2693,Z3925⟩,⟨(R Z1044 u29 29),Z2051,(R Z2911 u128 128),Z4027⟩⟩,⟨⟨(R Z189 u66 66),Z1370,Z2261,Z3458⟩,⟨Z554,(R u94 Z1643 94),(R Z2482 u128 128),Z3808⟩,⟨Z823,Z1893,(R Z2747 u125 125),Z3959⟩,⟨(R u82 Z1108 82),Z2080,Z2968,Z4044⟩⟩,⟨⟨(R u7 Z302 7),Z1414,Z2307,Z3635⟩,⟨Z617,(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨(R u82 Z914 82),Z1959,Z2788,(R Z3976 u79 79)⟩,⟨(R (R Z1181 u71 71) u95 95),(R u98 Z2148 98),Z3017,Z4075⟩⟩,⟨⟨Z366,Z1440,Z2348,Z3716⟩,⟨(R Z695 u30 30),Z1790,(R Z2646 u123 123),Z3879⟩,⟨Z966,Z2016,Z2855,Z4004⟩,⟨Z1218,Z2203,Z3177,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1226,(R Z2219 u123 123),(R (R (R Z3201 u30 30) u61 61) u64 64)⟩,⟨Z405,(R u94 (R u93 Z1481 93) 94),Z2367,Z3724⟩,⟨(R u31 Z736 31),Z1795,Z2655,Z3901⟩,⟨(R u82 Z998 82),Z2025,(R (R Z2883 u55 55) u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2241,Z3337⟩,⟨(R Z510 u66 66),(R u94 Z1552 94),(R (R Z2458 u47 47) u64 64),Z3774⟩,⟨Z792,Z1860,Z2700,Z3938⟩,⟨Z1059,Z2056,(R (R Z2938 u59 59) u61 61),Z4032⟩⟩,⟨⟨(R u65 Z226 65),(R Z1391 u123 123),Z2268,Z3496⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),Z2488,Z3828⟩,⟨(R u82 (R u65 Z862 65) 82),Z1903,(R Z2752 u125 125),(R Z3964 u79 79)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2100,Z2990,Z4049⟩⟩,⟨⟨(R u7 Z310 7),Z1426,(R Z2326 u125 125),Z3656⟩,⟨Z633,Z1751,(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨Z949,Z1995,Z2805,Z3981⟩,⟨Z1201,(R u98 Z2160 98),(R (R Z3094 u59 59) u64 64),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4140,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1235,Z2223,(R u94 Z3223 94)⟩,⟨(R u65 Z434 65),(R u94 (R u93 Z1528 93) 94),Z2377,Z3737⟩,⟨Z778,(R u34 Z1813 34),Z2678,Z3909⟩,⟨(R u82 Z1008 82),Z2039,Z2897,Z4020⟩⟩,⟨⟨(R Z139 u71 71),(R u82 Z1329 82),Z2250,Z3384⟩,⟨Z522,(R u63 (R u31 Z1571 31) 63),Z2463,Z3789⟩,⟨Z815,Z1874,(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R u93 Z1069 93),Z2063,Z2958,Z4037⟩⟩,⟨⟨(R Z244 u71 71),Z1397,Z2273,Z3546⟩,⟨Z587,(R u98 (R u65 Z1692 65) 98),Z2537,Z3832⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z2767,(R Z3969 u79 79)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2112,Z2997,Z4068⟩⟩,⟨⟨(R u7 Z326 7),Z1430,Z2332,Z3670⟩,⟨(R u93 Z654 93),Z1764,Z2624,Z3868⟩,⟨Z953,(R Z2007 u71 71),(R u127 Z2841 127),Z3987⟩,⟨Z1211,(R (R Z2191 u47 47) u59 59),Z3113,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4148,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u93 Z1273 93),Z2229,Z3317⟩,⟨(R u65 Z446 65),(R u94 (R u93 Z1533 93) 94),(R u127 Z2416 127),Z3758⟩,⟨Z784,(R u98 Z1828 98),Z2682,Z3921⟩,⟨(R u82 Z1012 82),Z2045,Z2908,Z4024⟩⟩,⟨⟨Z173,(R u31 Z1353 31),Z2256,Z3445⟩,⟨Z541,(R u31 Z1611 31),Z2474,Z3803⟩,⟨Z820,Z1887,Z2733,Z3952⟩,⟨(R u18 Z1089 18),Z2068,(R (R Z2964 u123 123) u125 125),Z4041⟩⟩,⟨⟨(R Z270 u2 2),Z1407,(R (R Z2299 u47 47) u61 61),Z3620⟩,⟨Z614,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3839⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z2782,(R Z3973 u79 79)⟩,⟨(R Z1177 u95 95),(R u34 Z2125 34),Z3007,Z4072⟩⟩,⟨⟨(R u7 Z359 7),Z1437,Z2341,Z3684⟩,⟨Z671,Z1780,(R Z2642 u123 123),Z3876⟩,⟨Z963,Z2011,(R u127 Z2849 127),Z3996⟩,⟨Z1215,Z2197,(R (R Z3120 u123 123) u128 128),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4158,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1285,Z2235,Z3327⟩,⟨(R u65 Z452 65),(R u94 Z1538 94),(R Z2430 u79 79),Z3762⟩,⟨Z788,(R u98 Z1839 98),Z2694,Z3927⟩,⟨(R u93 Z1051 93),Z2052,Z2912,Z4028⟩⟩,⟨⟨Z194,Z1375,Z2262,Z3488⟩,⟨Z558,(R u94 Z1644 94),(R Z2484 u128 128),Z3816⟩,⟨(R Z825 u79 79),Z1894,(R Z2748 u125 125),Z3960⟩,⟨(R u82 Z1109 82),Z2089,Z2971,Z4045⟩⟩,⟨⟨(R u7 Z304 7),Z1421,Z2313,Z3639⟩,⟨Z618,(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1979 u47 47) u55 55),Z2789,(R Z3977 u79 79)⟩,⟨Z1182,(R u98 Z2151 98),Z3071,Z4076⟩⟩,⟨⟨Z398,Z1441,Z2349,Z3718⟩,⟨(R Z697 u30 30),Z1791,Z2647,Z3881⟩,⟨Z970,Z2017,Z2859,Z4006⟩,⟨Z1222,Z2205,Z3194,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
