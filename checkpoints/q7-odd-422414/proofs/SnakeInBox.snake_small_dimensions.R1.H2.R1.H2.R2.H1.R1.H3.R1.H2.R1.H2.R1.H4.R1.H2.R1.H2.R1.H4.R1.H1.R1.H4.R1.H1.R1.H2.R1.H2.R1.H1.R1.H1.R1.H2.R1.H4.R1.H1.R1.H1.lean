import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 133053121708086) (lf 548871) (lf 548871)) (lf 1026919682631073954) (lf 7047094345) (lf 16712130791)) (node (node (lf 792721505079361672) (lf 16242221170) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446929) (lf 102158438020455122562727954) (lf 3408159)) (node (lf 84628054252200188107210760) (lf 1396146124410372118) (lf 999920078253867162) (lf 3375457)) (node (lf 1288047087694594062) (lf 102816283967642) (lf 136905372803273) (lf 100066027552796))) (node (node (node (lf 2617434119) (lf 119859653066816) (lf 2617434119) (lf 2617434119)) (lf 7046766631) (lf 14698520779) (lf 136905775456473)) (node (lf 10403094675) (lf 132504104607889) (lf 14564368595) (lf 3359031)) (node (lf 32437673631771) (lf 66524279136309) (lf 14832803997) (lf 3539315)) (node (lf 18144022437905) (lf 12685107373) (lf 925803) (lf 102265185058846))) (node (node (node (lf 900812294115631238) (lf 16241279043) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831861259) (lf 14027432077) (lf 15839494332)) (node (lf 99516339658901) (lf 133603213631667) (lf 53332287348821) (lf 3440961)) (node (lf 102814874558603) (lf 106115288719529) (lf 133056209641634) (lf 10939924496)) (node (lf 88521357631633) (lf 106115557171377) (lf 1990771) (lf 12483584058))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 12396716465226405969936) (lf 3547567)) (node (lf 84022336846697872777953286) (lf 7852171285) (lf 51133398278219) (lf 3162451)) (node (lf 85837127663781805736280076) (lf 9150418326558640242840) (lf 128108608413863) (lf 10939990040)) (node (lf 811043) (lf 1745097) (lf 1108019114164240562) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 12482953274) (lf 1335431) (lf 1335431)) (lf 11342766215) (lf 14564270279) (lf 16577781943)) (node (node (lf 936845490254913672) (lf 131956831289446) (lf 936845490254913672) (lf 936845490254913672)) (lf 12953460905) (lf 133055538430163) (lf 3178789)) (node (lf 101715631349911) (lf 135802102669463) (lf 1810525) (lf 3539297)) (node (lf 122606218076311) (lf 35738222026781) (lf 8855486620552901755048) (lf 10469687324))) (node (node (node (lf 11208302727) (lf 126456722931776) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 5436448843) (lf 1121531563521933528)) (node (lf 12013723795) (lf 32439284424723) (lf 14832836821) (lf 3522871)) (node (lf 50029725442059) (lf 66524279136297) (lf 14967070879) (lf 3408249)) (node (lf 53328528793617) (lf 106115557073053) (lf 7584161873) (lf 119857371365406))) (node (node (node (lf 5033271307) (lf 827478) (lf 5033271307) (lf 5033271307)) (lf 102815948431499) (lf 14966988999) (lf 2015454)) (node (lf 1237015) (lf 8929061901273753084066) (lf 66526426882073) (lf 3178821)) (node (lf 120407194820755) (lf 136901614297257) (lf 1876195) (lf 9664380944)) (node (lf 106113677910161) (lf 106115490054320) (lf 1666395641519685682) (lf 1335382))) (node (node (node (lf 95118293082253) (lf 1876064) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 14027399313) (lf 3244303)) (node (lf 100615985504407) (lf 16443154611) (lf 12765561280206010400794) (lf 3424599)) (node (lf 103914386186381) (lf 33539064487963) (lf 1108013067185963174) (lf 10201096216)) (node (lf 1859747) (lf 1876181) (lf 13724904574675183108148) (lf 16644333688)))) (node (node (node (node (lf 89070240874630) (lf 15369453626) (lf 89070240874630) (lf 89070240874630)) (lf 12282290311) (lf 15638077641) (lf 1693419988130267224)) (node (node (lf 3422724115) (lf 16241279082) (lf 3422724115) (lf 3422724115)) (lf 16174817457) (lf 1744981) (lf 3326245)) (node (lf 6789122479188201341064) (lf 828762948696850582) (lf 53332555767837) (lf 3309929)) (node (lf 122056529404058) (lf 11658617006051033448476) (lf 7181459499) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 136352327729216) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 5436448781) (lf 1121530463204868280)) (node (lf 14161436819) (lf 92487031319405306755432466) (lf 14832803989) (lf 3440955)) (node (lf 50029859659787) (lf 35737953443865) (lf 1585320401323098192) (lf 3539321)) (node (lf 35736342732817) (lf 12684992669) (lf 132507057856689) (lf 126454441230366))) (node (node (node (lf 2885902347) (lf 16107044950) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 14899871946) (lf 3227907)) (node (lf 47830836387863) (lf 1482805) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 120409073868947) (lf 136901614280857) (lf 1892455) (lf 126453501706256)) (node (lf 106113677861009) (lf 581699) (lf 134706483716275) (lf 1335392))) (node (node (node (lf 17043571204103) (lf 16241279072) (lf 17043571204103) (lf 17043571204103)) (lf 1441962) (lf 1080978823225868432) (lf 3375385)) (node (lf 711652314142883974) (lf 12685058197) (lf 122610379350227) (lf 3359067)) (node (lf 6936696433977169445004) (lf 1414162721943142426) (lf 1908841) (lf 15369175064)) (node (lf 1417379) (lf 15503794375) (lf 16443662549) (lf 12214517814)))) (node (node (node (node (lf 4764803079) (lf 133053390143546) (lf 4764803079) (lf 4764803079)) (lf 8486322021408760414342) (lf 15638012041) (lf 13872496542763149099064)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 132503030833297) (lf 5973385237) (lf 3326251)) (node (lf 7969822190145161560200) (lf 1107986675685179542) (lf 121510733455517) (lf 3359091)) (node (lf 18144022470681) (lf 12953559227) (lf 16175177933) (lf 136349911810076))) (node (node (node (lf 84122371432583) (lf 1876035) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 15906480331) (lf 15906611389)) (node (lf 10182981059645553156114) (lf 102816485367955) (lf 1540279456911474710) (lf 3277117)) (node (lf 102815008792731) (lf 94300641436780481642561560) (lf 1859683) (lf 3383707)) (node (lf 53328528744465) (lf 1441187618913452064) (lf 132506990739632) (lf 136350046027806))) (node (node (node (lf 11476770955) (lf 14630559834) (lf 11476770955) (lf 11476770955)) (lf 12684992683) (lf 62128917192781) (lf 3326211)) (node (lf 30238650327047) (lf 3825639445) (lf 119311240331416) (lf 3162443)) (node (lf 8043618172539877081226) (lf 136901614182553) (lf 128108608643271) (lf 136349106503696)) (node (lf 864779649611399312) (lf 598083) (lf 1108019665061036210) (lf 15436374118))) (node (node (node (lf 44533509398537) (lf 1876074) (lf 44533509398537) (lf 44533509398537)) (lf 35737416605713) (lf 63228026200147) (lf 3391773)) (node (lf 819742003734659206) (lf 11437233557518980268054) (lf 121510733373595) (lf 3539291)) (node (lf 8117414155484147122316) (lf 846779546229620890) (lf 132506789404873) (lf 133051108442136)) (node (lf 1876137) (lf 1646665) (lf 16712114357) (lf 15369420854))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136351656640566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 5436416009) (lf 16712130743)) (node (node (lf 936836693155217544) (lf 16643981413) (lf 936836693155217544) (lf 936836693155217544)) (lf 12953460909) (lf 133605361361107) (lf 3440927)) (node (lf 84628054252200188107194376) (lf 101717107957927) (lf 999920078253801626) (lf 3440993)) (node (lf 1288047087694561294) (lf 1548349) (lf 136905372803241) (lf 102265050841116))) (node (node (node (lf 4764917767) (lf 12885688384) (lf 4764917767) (lf 4764917767)) (lf 3825606697) (lf 13758980235) (lf 136905641238745)) (node (lf 12013707411) (lf 8855301943827363070096) (lf 14832804051) (lf 3408183)) (node (lf 50029859676187) (lf 35737953558569) (lf 14832738461) (lf 3309941)) (node (lf 35736342749209) (lf 12685107357) (lf 925799) (lf 105563719991326))) (node (node (node (lf 900812294652502150) (lf 16643981379) (lf 900812294652502150) (lf 900812294652502150)) (lf 10994736873683535806474) (lf 15906611405) (lf 134156258083004)) (node (lf 117108525703317) (lf 133602945163411) (lf 53332287348809) (lf 3506497)) (node (lf 120407060603019) (lf 106115288719513) (lf 827491) (lf 100065222246416)) (node (lf 106113677910173) (lf 106115557171361) (lf 64329148424243) (lf 12885426211))) (node (node (node (lf 909820593553113227) (lf 133055537627226) (lf 909820593553113227) (lf 909820593553113227)) (lf 15906250925) (lf 16174948557) (lf 3211529)) (node (lf 87421443301523) (lf 12416622771) (lf 51133398278171) (lf 3277139)) (node (lf 85837127663781805736230924) (lf 9150449853405433495704) (lf 127008828350631) (lf 100065759117336)) (node (lf 1368227) (lf 1876169) (lf 2007157) (lf 16241279011)))) (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 15503532199) (lf 15638012103) (lf 1117028513516142774)) (node (node (lf 7674638256168252833928) (lf 133056342933606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879653521) (lf 119860996235410) (lf 3195173)) (node (lf 119307817394327) (lf 100617327796375) (lf 53332555817045) (lf 3162467)) (node (lf 87971601793174) (lf 33539064504349) (lf 9150634525732254580904) (lf 119857237147676))) (node (node (node (lf 13355786375) (lf 12885770304) (lf 13355786375) (lf 13355786375)) (lf 7046766601) (lf 6241755211) (lf 1121531563521933496)) (node (lf 14161207443) (lf 63225878470707) (lf 16443449557) (lf 3211577)) (node (lf 50031738724379) (lf 66524279136281) (lf 1826975) (lf 3424633)) (node (lf 53330676293663) (lf 12953559213) (lf 7584161841) (lf 10603986974))) (node (node (node (lf 1812062219) (lf 1876054) (lf 1812062219) (lf 1812062219)) (lf 12550758539) (lf 14966939847) (lf 3162371)) (node (lf 17044108140563) (lf 8929043885775664726162) (lf 53332287332377) (lf 3195205)) (node (lf 102815008776331) (lf 136901614297241) (lf 1908965) (lf 119856431841296)) (node (lf 88521223381137) (lf 106115490054304) (lf 1666395090623021106) (lf 14630469667))) (node (node (node (lf 918828891648401546) (lf 15435874400) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879669927) (lf 16174948497) (lf 3178773)) (node (lf 100615582834823) (lf 12685090997) (lf 1558296054712647706) (lf 3490135)) (node (lf 121506572230797) (lf 1414163272303001642) (lf 1044962122311188646) (lf 10201251864)) (node (lf 368681) (lf 125358554317000) (lf 16712114419) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 15503646887) (lf 14027399305) (lf 1693419988130267192)) (node (node (lf 5570207763) (lf 16643981418) (lf 5570207763) (lf 5570207763)) (lf 16174686353) (lf 5973385299) (lf 3162407)) (node (lf 7969714099905612644488) (lf 1107986675685277862) (lf 53332555702301) (lf 3457387)) (node (lf 122056529404054) (lf 106115557187765) (lf 7181262891) (lf 10469851164))) (node (node (node (lf 891803995751907463) (lf 704579) (lf 891803995751907463) (lf 891803995751907463)) (lf 15637749927) (lf 100344827939109294114947084) (lf 16443613405)) (node (lf 7748434236364146507923) (lf 102816619602099) (lf 9003002018649834406036) (lf 3473723)) (node (lf 50031738740763) (lf 66524816023593) (lf 1585320401323098144) (lf 3187075)) (node (lf 53328528777233) (lf 7084401006900703232156) (lf 132507057660081) (lf 10604068894))) (node (node (node (lf 5033385995) (lf 16241279062) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 14899871942) (lf 3260675)) (node (lf 47832447000599) (lf 4094074931) (lf 136903762026649) (lf 3342661)) (node (lf 120409073868939) (lf 106115288604825) (lf 7047274567) (lf 9664544784)) (node (lf 725166411895472272) (lf 614467) (lf 134706483585203) (lf 1876003))) (node (node (node (lf 1215980696489771014) (lf 16643981408) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 1441958) (lf 1728595) (lf 3424537)) (node (lf 819742003801809042) (lf 16443220149) (lf 122610379350171) (lf 3391835)) (node (lf 8117288054694580748428) (lf 103916399648939) (lf 66528037642343) (lf 126454038577176)) (node (lf 1482915) (lf 13490512007) (lf 16443662517) (lf 119858981978166)))) (node (node (node (node (lf 1543626759) (lf 136351925076026) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 8560262142083443769480) (lf 136905775554793)) (node (lf 5570256915) (lf 106114751733905) (lf 7852499029) (lf 3162419)) (node (lf 1269787) (lf 1107986125593821334) (lf 14832853197) (lf 3391859)) (node (lf 18144022470673) (lf 103916399665309) (lf 16175177901) (lf 10603487262))) (node (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 13758980237) (lf 16376496348)) (node (lf 86321931657363) (lf 133603213615283) (lf 1540279456911376406) (lf 3350935)) (node (lf 120407194837147) (lf 106115288719541) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 53330676293657) (lf 1441187618913386528) (lf 132506990543024) (lf 12214255651))) (node (node (node (lf 13624254603) (lf 15369715802) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 53331750395921) (lf 3350935)) (node (lf 47830836371463) (lf 7852204085) (lf 136354006204568) (lf 3342667)) (node (lf 1286173) (lf 7084382990303170461848) (lf 128108608643239) (lf 85772107743256)) (node (lf 319523) (lf 630857) (lf 1108019665060905138) (lf 868387))) (node (node (node (lf 114910844559501) (lf 16107044965) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446957) (lf 63228026216531) (lf 3490077)) (node (lf 1253401) (lf 1396146674501828646) (lf 122610245066907) (lf 3244381)) (node (lf 8117414157133615890572) (lf 103366643826858) (lf 132506789404841) (lf 136349643374616)) (node (lf 1482925) (lf 5436416071) (lf 16443416757) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 105565599039546) (lf 1138823) (lf 1138823)) (lf 10847144904496058220550) (lf 7047028745) (lf 16577880295)) (node (node (lf 936845489248239752) (lf 16644874360) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879686289) (lf 120410819158163) (lf 3490079)) (node (lf 84122774184073) (lf 101717107957911) (lf 990912328639266970) (lf 3490145)) (node (lf 88521357615255) (lf 35738222026805) (lf 132506789159081) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 12885729344) (lf 4765048839) (lf 4765048839)) (lf 3288670217) (lf 14698504331) (lf 136905641238713)) (node (lf 14161191059) (lf 1466419) (lf 16443416787) (lf 3424567)) (node (lf 50029725442067) (lf 35737953558553) (lf 995415378645057692) (lf 3252619)) (node (lf 53328528793625) (lf 106115557138589) (lf 876647) (lf 10603749406))) (node (node (node (lf 1138699) (lf 14630469718) (lf 1138699) (lf 1138699)) (lf 12550774955) (lf 15906480269) (lf 134156258083004)) (node (lf 117110136316053) (lf 133603213598867) (lf 66526963769431) (lf 3522881)) (node (lf 120409073885339) (lf 136902151184567) (lf 860261) (lf 102264245534736)) (node (lf 88521357598865) (lf 106115557105825) (lf 1666395641519816786) (lf 12886237248))) (node (node (node (lf 42333143965709) (lf 136354072559706) (lf 42333143965709) (lf 42333143965709)) (lf 12684992653) (lf 14027432081) (lf 3260681)) (node (lf 100615582834835) (lf 12685058227) (lf 51133398212635) (lf 3359063)) (node (lf 121506840682651) (lf 9150449853405299277976) (lf 135805189808295) (lf 102264782405656)) (node (lf 1400995) (lf 1745101) (lf 66528306159701) (lf 16241680498)))) (node (node (node (node (lf 1335435) (lf 12483035194) (lf 1335435) (lf 1335435)) (lf 100616656707719) (lf 13490512009) (lf 2039929)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 16174686377) (lf 133055135768722) (lf 3260709)) (node (lf 101715094462601) (lf 135801968418983) (lf 53332555817037) (lf 3178857)) (node (lf 999887088878043286) (lf 33539064438813) (lf 9150666052578913616040) (lf 10469769244))) (node (node (node (lf 11208417415) (lf 131954281152576) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 5167996941) (lf 1121531563521802424)) (node (lf 12013756563) (lf 63225610002451) (lf 14564368533) (lf 3359035)) (node (lf 32437673615379) (lf 35737953542169) (lf 53332555800657) (lf 3449251)) (node (lf 35736342732825) (lf 12953559197) (lf 7583965233) (lf 10604027934))) (node (node (node (lf 2885804043) (lf 15435874390) (lf 2885804043) (lf 2885804043)) (lf 837764100167843978) (lf 122059750981830) (lf 3187075)) (node (lf 17044108140551) (lf 8929061900174174208146) (lf 66526963769417) (lf 3227973)) (node (lf 120407194820747) (lf 106115288703129) (lf 1941733) (lf 9664462864)) (node (lf 106113677893785) (lf 106115489988768) (lf 135806129692883) (lf 14631067738))) (node (node (node (lf 918828892453707914) (lf 868448) (lf 918828892453707914) (lf 918828892453707914)) (lf 11812552870) (lf 132505178579089) (lf 3277077)) (node (lf 100615985488019) (lf 12416622741) (lf 1558296054712582170) (lf 3539287)) (node (lf 121508719730843) (lf 1414163272303001626) (lf 1108013067185733798) (lf 119856968712216)) (node (lf 10773348927599370633250) (lf 1630279) (lf 136905641320661) (lf 105565330604086)))) (node (node (node (node (lf 1006706695) (lf 12483117114) (lf 1006706695) (lf 1006706695)) (lf 15503515783) (lf 15638143177) (lf 1693419988130136120)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 6241820755) (lf 3309863)) (node (lf 7969822190145161576596) (lf 1107986675685277846) (lf 12839352759550854397980) (lf 3285391)) (node (lf 122056462254230) (lf 106115557187757) (lf 13355929156955920744490) (lf 131951865233436))) (node (node (node (lf 1122313) (lf 14630469699) (lf 1122313) (lf 1122313)) (lf 12416589993) (lf 14027432139) (lf 16443613373)) (node (lf 1220629) (lf 100617462112403) (lf 1540279456911474758) (lf 3506491)) (node (lf 87421711769747) (lf 66524816023577) (lf 1585320401323032608) (lf 3219847)) (node (lf 53330676293661) (lf 1581121) (lf 132506789224625) (lf 131951999451166))) (node (node (node (lf 5033517067) (lf 16643981398) (lf 5033517067) (lf 5033517067)) (lf 3288702989) (lf 14899822790) (lf 3285391)) (node (lf 30238650327059) (lf 7852171315) (lf 136903761928345) (lf 3211591)) (node (lf 8043492070650799079562) (lf 136902151184553) (lf 7047274535) (lf 131951059927056)) (node (lf 864779649745649808) (lf 680003) (lf 133605898215603) (lf 1876131))) (node (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 1392806) (lf 50033618231379) (lf 3490073)) (node (lf 819738705199775878) (lf 9002857885867424759956) (lf 121510733439179) (lf 3440987)) (node (lf 8117414157133615939732) (lf 103916399583387) (lf 108807456308923179341512744) (lf 10201415704)) (node (lf 1417385) (lf 15503777927) (lf 134706483601589) (lf 12214599734)))) (node (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 1663051) (lf 136905775554777)) (node (lf 5570453523) (lf 132504104607913) (lf 6241820693) (lf 3277107)) (node (lf 17044376608787) (lf 1515577) (lf 121510733389981) (lf 3424627)) (node (lf 35736342749213) (lf 12685107381) (lf 15906480301) (lf 10940039198))) (node (node (node (lf 110511187435657) (lf 868419) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 14832771277) (lf 16376496316)) (node (lf 117108257235091) (lf 133602810945683) (lf 1540278906820018198) (lf 3375425)) (node (lf 102814874558611) (lf 101717107974297) (lf 126459139874978) (lf 85771570872336)) (node (lf 53330676293649) (lf 1441187618644951072) (lf 132506722107568) (lf 12215148598))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 53331750363153) (lf 3449251)) (node (lf 47832447049751) (lf 4094074901) (lf 136354006106264) (lf 3375437)) (node (lf 51131384569877) (lf 9150449853405433594024) (lf 135805324288199) (lf 86871619387416)) (node (lf 352291) (lf 11953940565911115726914) (lf 9076897096180008894642) (lf 1335402))) (node (node (node (lf 114910844559497) (lf 16108003440) (lf 114910844559497) (lf 114910844559497)) (lf 35737416572945) (lf 50033618214931) (lf 3522845)) (node (lf 48932092846101) (lf 1396146674501828630) (lf 120410684874907) (lf 3342685)) (node (lf 1302559) (lf 103366643826842) (lf 136904835915977) (lf 86871887822876)) (node (lf 1876141) (lf 7047028807) (lf 9150688575524852891828) (lf 12214681654))))) (node (node (node (node (node (lf 1204359) (lf 12482797626) (lf 1204359) (lf 1204359)) (lf 12282306727) (lf 14027399367) (lf 16577880247)) (node (node (lf 936845490254913676) (lf 15435907174) (lf 936845490254913676) (lf 936845490254913676)) (lf 16174686381) (lf 133605361344659) (lf 3522847)) (node (lf 101715094462613) (lf 101717107859607) (lf 999919527894007962) (lf 3514795)) (node (lf 122606352326807) (lf 35738222026797) (lf 136904835670185) (lf 10469531676))) (node (node (node (lf 10134560903) (lf 15369502784) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 119860459298954) (lf 136904835801273)) (node (lf 10403111059) (lf 63225878454323) (lf 14295916693) (lf 3506487)) (node (lf 32437539397643) (lf 66524816023607) (lf 1827035) (lf 3375481)) (node (lf 35736342749201) (lf 12953559221) (lf 1974385) (lf 10603905054))) (node (node (node (lf 1006739467) (lf 786518) (lf 1006739467) (lf 1006739467)) (lf 11611234443) (lf 14027415751) (lf 2023647)) (node (lf 954862087519248530) (lf 6863008549520194945170) (lf 53332287348761) (lf 3547567)) (node (lf 102815008776339) (lf 101717107875993) (lf 958565) (lf 105562780467216)) (node (lf 106113677910169) (lf 869298094524989600) (lf 1666395641519816754) (lf 704547))) (node (node (node (lf 86321394720907) (lf 827488) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 16174948553) (lf 3211535)) (node (lf 87421443301511) (lf 12148170901) (lf 1558296054712647754) (lf 3408215)) (node (lf 121506572230805) (lf 1531963) (lf 1108013067185963206) (lf 105563317338136)) (node (lf 1466531) (lf 1876173) (lf 66528306159669) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 12483076154) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 14564335817) (lf 66528305946681)) (node (node (lf 1812111379) (lf 16107044970) (lf 1812111379) (lf 1812111379)) (lf 12953460881) (lf 133055538421906) (lf 3309861)) (node (lf 119307817394313) (lf 135801968320663) (lf 53332555816989) (lf 3211625)) (node (lf 999887088878043286) (lf 35738221912093) (lf 7181459531) (lf 15369207836))) (node (node (node (lf 13355901063) (lf 133053792796736) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 6241787981) (lf 1121531562716496056)) (node (lf 14161240211) (lf 92487031301390908245950482) (lf 16443482325) (lf 3391803)) (node (lf 32437673615371) (lf 66524816023605) (lf 53332555800609) (lf 3506553)) (node (lf 53328528777241) (lf 12685058205) (lf 132507057856721) (lf 15369224222))) (node (node (node (lf 5033287691) (lf 868438) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 13960298694) (lf 3195139)) (node (lf 30238650343447) (lf 8929061901273685835922) (lf 66526963769369) (lf 3260741)) (node (lf 120409073901723) (lf 136902151184565) (lf 2007269) (lf 15369109520)) (node (lf 106113677893777) (lf 106115221553312) (lf 135806129692851) (lf 786467))) (node (node (node (lf 17043571204107) (lf 16107044960) (lf 17043571204107) (lf 17043571204107)) (lf 11812552870) (lf 132505178546321) (lf 3277079)) (node (lf 100615985488007) (lf 16443187381) (lf 1558295504352788506) (lf 3293529)) (node (lf 121508719763613) (lf 1414163272302936090) (lf 1108012517094375590) (lf 10201333784)) (node (lf 1384611) (lf 12027736542807803314182) (lf 136905641320629) (lf 12214362166)))) (node (node (node (node (lf 2617319431) (lf 131953878499386) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 14564270217) (lf 1693419987324829752)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 7852433491) (lf 3309867)) (node (lf 7969822186296669536392) (lf 9076626847213796245654) (lf 14832853205) (lf 3482023)) (node (lf 1318945) (lf 106115557187741) (lf 1941613) (lf 133051376877596))) (node (node (node (lf 9740205152083120300038) (lf 786499) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879653513) (lf 14832738507) (lf 16443482301)) (node (lf 10182981059645284720658) (lf 133602945179827) (lf 12617969311018801217558) (lf 3522875)) (node (lf 87421711769739) (lf 66524279021593) (lf 1585320401054597152) (lf 3416479)) (node (lf 35736342700049) (lf 11806208974138999439392) (lf 132506990739664) (lf 133051511095326))) (node (node (node (lf 10403029131) (lf 14630518874) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 1712209) (lf 3293443)) (node (lf 47830836371475) (lf 4094107701) (lf 136354006204616) (lf 3342663)) (node (lf 8043618171440365453450) (lf 136902151184537) (lf 6913024039) (lf 133050571571216)) (node (lf 864779649745617040) (lf 811075) (lf 1108019665061036242) (lf 15435874339))) (node (node (node (lf 44531361898509) (lf 868453) (lf 44531361898509) (lf 44531361898509)) (lf 1450033) (lf 63227757764691) (lf 3522841)) (node (lf 819742003801809030) (lf 1499191) (lf 121510733439131) (lf 3490139)) (node (lf 8117414157133615939724) (lf 102816351084699) (lf 136905372803303) (lf 131951596797976)) (node (lf 1482921) (lf 126457260597382) (lf 16712114389) (lf 12214640694)))) (node (node (node (node (lf 4764852231) (lf 12885606464) (lf 4764852231) (lf 4764852231)) (lf 3825541159) (lf 12175328511995280900106) (lf 136905775554745)) (node (lf 10134659219) (lf 132503030800529) (lf 7852433429) (lf 3309875)) (node (lf 17044376608779) (lf 35737953558581) (lf 14832853149) (lf 3506547)) (node (lf 53328528793629) (lf 103916399599773) (lf 1080994217999302828) (lf 100066161770526))) (node (node (node (lf 756688309946753158) (lf 16107044931) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831877675) (lf 15906513101) (lf 16376365244)) (node (lf 117110136283283) (lf 102816619585683) (lf 1777753) (lf 3408193)) (node (lf 120407060603027) (lf 136901614297269) (lf 1089997568963535010) (lf 86871082516496)) (node (lf 88521357631641) (lf 11806208974138999439392) (lf 1085497268139327664) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 14630600794) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 62128917192721) (lf 3514795)) (node (lf 47832446984199) (lf 7852236853) (lf 1794139) (lf 3211601)) (node (lf 85837127663781805736280084) (lf 9150449853405433594008) (lf 135805324288167) (lf 10200834072)) (node (lf 417827) (lf 1679561) (lf 1099011914909499570) (lf 16107044899))) (node (node (node (lf 114910844690577) (lf 16241279077) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 3359007)) (node (lf 84628054252200188107210772) (lf 1396146674501730326) (lf 999920078253867210) (lf 3318163)) (node (lf 1288047087694594070) (lf 103366643761306) (lf 136904835915945) (lf 10940022812)) (node (lf 1876149) (lf 5973352521) (lf 16712130803) (lf 131953610063926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x114244dc40f07d5 0x19fa44ec455080e 0x227e35e867f8e72 0x4cc0bf48a182fe) (w 0x1ee440d81ab1147 0x29c1be48a590ca 0x1b1633086c4914f 0x46c1be48a9877a)) (q (w 0x22b6396872a9157 0xef430988af8d82 0x22ce099880c9163 0x1cac45ac72d0e05) (w 0x185445bc5370e57 0x22ee0d585369173 0x1c0245ec5730c21 0x1ce439348bf8cfe))) (q (q (w 0x1ab639c86ac9183 0x230e3da845f0e7d 0x7b436886ff0d1d 0x1a82463c3dd118b) (w 0xc7418a48c19182 0x114c21a889a9193 0x23361ef84269197 0x1196232846907d5)) (q (w 0xdea234c6610d0d 0x143c3ca46878582 0x37445148cf90c2 0x1e52469c1ab11a3) (w 0xe243c548d58712 0x32418a48d78772 0x236e073819291b3 0x237622f81b90a6d)))) (q (q (q (w 0x168446fc5a51111 0x238e099818091c3 0x1d32465c8cb08a9 0x42472c1ab034e) (w 0x1a6a473c1e7058a 0xc9c17d469b8e66 0x102c2b0858a91d3 0x22ae1c188aa91d7)) (q (w 0x23b60d280cf0305 0x23be12c825d0c79 0x15a2478c6ad0d79 0x180c2bb88f38426) (w 0x20c441687ed1052 0x23de2f585da91eb 0x201247cc34d0401 0xdf247dc3ad0746))) (q (q (w 0x1f2400848fd8746 0x1c16383870491ff 0x240e29a89018d86 0x14d232ec65d0d49) (w 0x1ce437846a5917e 0x1ad2482c7010de3 0x1cdc35749078cbe 0x1bda484c6810d5f)) (q (w 0x1f340084907920e 0x240e48183ba8f9b 0x423e2c7c50021 0x1f04008490b8fa2) (w 0x243609a81370f83 0x7b433687150d19 0xd4c47c490f816e 0x146c210850291f3))))) (q (q (q (q (w 0x244e109826c9223 0x4248ac9010775 0x245e1f587d58faa 0x1852350c7390d41) (w 0x1b141dd4919915e 0x247635086bc9237 0xa941b6491f85fe 0x248e32f86a69243)) (q (w 0x18ea492c68505fe 0x1ba2493c54d0a9e 0x24ae34189298e5a 0x1ce4372492d8976) (w 0x1a0a497c7270dcb 0x29c07c49318cba 0x1ef63de80109267 0xeac49ac2830799))) (q (q (w 0x1fc41938854926f 0x84c18d4939903e 0x24f628d83ea9277 0x1fd43f884c51005) (w 0x25063728700927f 0x21ca32fc65f0d09 0x1a163fa8823064e 0x7b435587350d15)) (q (w 0x250e14182008d57 0x1a3415886550d39 0x212c3e482008cab 0x251636483dc8f93) (w 0x251e0f281e706f5 0x25262a6854f0c79 0xf3247cc94711f2 0x196c34849478756)))) (q (q (q (w 0xb64462465b83da 0x92c13a469187ba 0x252e3038648918b 0x14024a6c4250a05) (w 0x38c0c7494f8156 0x254e2f5862c92a3 0xdea4a1c2891285 0x25561ca83c904ae)) (q (w 0xdf24abc54f0bb1 0x1741bd49598732 0x16642db495b86fa 0x257e0a5819492bb) (w 0xf224b0c52b0329 0x1abc35149638522 0x259e2f585d892cb 0x1b9c4b4c7370de5))) (q (q (w 0x25b623d84ea92d7 0x25be2ff85eb0c51 0x25c642885771099 0x15b24b9c5990b75) (w 0x251a4bac20b0af6 0x1f4443482011286 0x250e14b83cc8fa3 0x109427f49478756)) (q (w 0x1ed42d087b292ef 0x25ee109856c92f3 0x1844bec21304e9 0x25fe229845107ee) (w 0x1e424c0c47b10b9 0x20624c1c8130712 0x424c2c7970712 0x215a4c3c7a1118a)))))) (q (q (q (q (q (w 0x9c24c4c78d0246 0x10442c5498b8496 0x223a4c6c5bb0b72 0x9ca4c7c5a50b46) (w 0x1e424c8c2070512 0x264e40987b10242 0x26562a5854f0c55 0x265e20784150b79)) (q (w 0x106e23385790835 0x26661f083e508e1 0xd7a4cdc3f508a5 0x1c721afc36303ee) (w 0x1ce438c43638e5a 0x7d40fd835c8e33 0x1ce622b84528e3b 0x2676426860510a5))) (q (q (w 0x267e17182eb06f9 0xee44d0c8f106d9 0x2696399864a9347 0x269e0f680030d12) (w 0x18524d4c5710c25 0x133c30a49ab8bca 0x1c6e39b871a935b 0x1024d7c2770b75)) (q (w 0x180442649b1882e 0x17fc42949b390aa 0xa4dbc855136b 0xfda325c64d0c96) (w 0xbc229464d880e 0x5244a781949373 0x230430b494f8c8e 0x193422849bb85fe)))) (q (q (q (w 0x95c126464d88aa 0x26fe13a8273137b 0x9d24e0c3830771 0x26fc4e1c1e303ca) (w 0xc94193877a937f 0x271e478836e938b 0xfaa4e4c14f0a01 0x198435b49cb88ce)) (q (w 0x1ade19589ac8cc3 0x1a1419581c70edd 0xef24d6c87305ee 0x8f413a49cd864e) (w 0x18fa4e8c203139f 0x27562f189d38706 0x1e8a4b2c96505f5 0x182429f49d7864e))) (q (q (w 0x145c49e453f8c0e 0x247648e82fc927b 0x14024ecc2e90c7d 0x1c5c38949db82a2) (w 0x1904179863a8e27 0x97413182708e2f 0x277e12f827093bb 0x277432089e184b2)) (q (w 0x2796116827093c7 0x9d4116802d0431 0x17413a49e784e2 0xdb24f5c9bf13d3) (w 0x71c3b549ed8556 0x27be17b89390656 0x2024f8c4a50919 0x119c22949f38536))))) (q (q (q (q (w 0x27de2d9859e93eb 0x16f24fcc5790b6d 0x12bc32049fb84ee 0x1b2439986e093fb) (w 0x27fe2f186148dc3 0x9ca36cc7330db1 0xe6431f4a0184ee 0x28162fb863e9407)) (q (w 0x20c2503c20305fd 0xfc42b34a098656 0x283601681949417 0xfaa507c4fd0329) (w 0x7ec1514a118952 0x16ec11c858a9427 0x97c1d94a158b6e 0x28660fa8364942f))) (q (q (w 0x4250dc4c90c29 0xbac1e647618ec2 0x26943644a1d879e 0x42364c3dd0006) (w 0x8d41b041ef83de 0xc6a4d2c3cd0796 0xb041c04a1f8582 0x288e1c186409443)) (q (w 0xdb2512c4ab0c75 0x4ac3c44a278cc2 0x152429e4a29908a 0x28ae48a85328a7b) (w 0x175a516c45f0a6d 0x17fc4a94a2f895e 0x18a411d862c92a7 0x195632a81ec9463)))) (q (q (q (w 0x5fc519c8bf0a65 0x141c21b8500946b 0x28e6068817e946f 0xc5251dc2c10bc1) (w 0x1cdc3404a3d856a 0x1044203856c947f 0x290e484836e9483 0x291617e89310305)) (q (w 0xdf248cc9190771 0x178c3084a47829e 0x29262b385d70ae2 0x10a525c29d0b71) (w 0x16f2015c02b081a 0x250429b4a4d8aee 0xf2a528c4bb149f 0x28fc3794a53839a))) (q (q (w 0x4cc27688a30de7 0x2956300862a947f 0x9dc52bc5710b79 0xcd41de861714b3) (w 0x44123820094b7 0xdea52ec2150416 0x14da52fc2e905e6 0x298e0c08a61917e)) (q (w 0x185a532c12102fd 0x22de2b984cf116e 0x28e406884c71259 0x27964f2827494cf) (w 0x14ca534c05f08a1 0x29b62758a6b920a 0x107c32c86bb0db5 0x7140c94a6f8006))))))) (q (q (q (q (q (q (w 0x29ce16085d894e3 0x62a53ac13b0321 0x248c3754a77838a 0xbf253cc2fd1247) (w 0x29ee0bf89319262 0x14ca53ec3ad0795 0x60a374c6e9116a 0x5fa45ac4b91256)) (q (w 0x24b40bf4a6194c2 0x15a253fc0dd125b 0xf72540c20f0af6 0xeb452946d38da6) (w 0x2a162d786289507 0x1baa543c5ff0c91 0x1b1c35446eb8e0e 0x113a544c3010d53))) (q (q (w 0x3740bf4a8b87ee 0x1b4437f8722951b 0xc62547c3dd0bd2 0x2ac18a4a91846a) (w 0x15a4117862e9527 0x83c2b44a958afe 0x1b3636683dc952f 0x18a254cc3f50add)) (q (w 0x17ac31d4a9b8aee 0x2a7e1198588953b 0x2a862f782b70bb5 0x14c2551c13309d9) (w 0xf72552c4bb1282 0x1cac30846d18da2 0x2aa61b9863c954f 0x1204370c6e107b9)))) (q (q (q (w 0x1bde38386f69557 0xbf2556c1530a0d 0x145c31d4aaf81ba 0x2ace1c183c89563) (w 0x14da55ac39706f9 0x15dc2db4ab788ae 0xc5401683129573 0x14f60f4853c9577)) (q (w 0x17f2166c1e70599 0x7a42a045fd8a9e 0xb2e0f382ca8a83 0x862126c1e50499) (w 0x79c167421983c6 0x23ae2a588ea859f 0xb1a164c1e70591 0x15342cf42c783ce))) (q (q (w 0x16262a585888b3f 0x162a2c6c54b0b19 0x149c488458b8a96 0x25ee304897a9223) (w 0x26f255ec52b08a1 0x7a429f49bd83ca 0x2afe29584548a7f 0x2a6a51dc6071475)) (q (w 0x181c50f4a9b8c02 0x7760ee8242943f 0x17a2121c5450ae9 0xf4c20f45758a8e) (w 0xac60ef82b0883f 0x1202157c1df055d 0xf5423f448187aa 0x8160ed820488ff))))) (q (q (q (q (w 0x14ea1f7c3d107dd 0xfc420d453b83c2 0x17a629389768837 0x27da4bbc52b1419) (w 0xe6447c49f78a9a 0x27be4f7885491f3 0x2a524e1c9c313cd 0x79452e49e78c02)) (q (w 0x29761e98a6e941b 0x228a4c3c79d130d 0x195c0014a6f8342 0x196632c80028caf) (w 0xa327c64f0005 0x194c00146518ca2 0x194e34481ec8007 0x7b2344c68b03d9))) (q (q (w 0x1a3c0f6468b8d1a 0x1a3636583dc83db 0x10ca1eec6cf07b9 0x1cdc33c44338dba) (w 0x19ce39686728cf3 0x19ea33ac7070ce9 0x1b1c33b467b8e0e 0x19f6363867c8cef)) (q (w 0x1a4a347c7330e15 0x1cd432746938e66 0x1a2639a86888c9f 0x1942346c7350d19) (w 0x1c9436646518e4a 0x199638a86648d8f 0x1a2a001c7150005 0x1c541ee468b8e2a)))) (q (q (q (w 0x1b2e37f86ee87bb 0x1b4232bc6ff0cad 0x1aec34c46cd8dfe 0x196635d86588d33) (w 0x420f1c1e30021 0x7a400841f383e6 0x7960f2801083d3 0x420f3c1e70021)) (q (w 0x1e7400841f183e2 0x1b3e3ec80108d77 0x42368c7e50021 0x1dfc00846dd8fc2) (w 0x1bfe3f480108ddf 0x42383c7dd0021 0x2410040118e82 0x3600682008013))) (q (q (w 0x14ea007c00f0401 0x1502100c54307ae 0x8cc475453b8a92 0x10fe21f89f68a83) (w 0x299a385c00512fd 0x1abc1b64715834a 0x3400481e68e4b 0x1cce1c483b88e5b)) (q (w 0x1a7a39ac4430b75 0x24bc25c469f8cae 0x108422847378c2a 0x1c9639286808e83) (w 0x2a323bfc8ad0c2d 0x166450a479d8246 0x1f762518a2e8fb3 0x1f862ec84a50bc1)))))) (q (q (q (q (q (w 0x1f9631f82670b3d 0x2a6a3f4c13906f9 0xea41e648eb8bda 0x27de055848a92ff) (w 0x185a50ac0b10915 0x55a457c3bd115e 0xa944644a2f800e 0x299e1cc86409193)) (q (w 0xee254ac31d1565 0x34c39b4ab38d8a 0x2b0637984ea8e6f 0x2b0e00283f708a5) (w 0x18fa562c451084e 0xaac53d4ac7894a 0x2b2e1d1863e9593 0x2362566c0d30971))) (q (q (w 0xcac39b48d9854a 0xee44ea86148e6f 0x1bb437286c50e4e 0x2b3e304864893ab) (w 0x1c3e344870f0485 0x19fc45686bd14b5 0x1f9431d4ad18d06 0x18ea569c5f70fcb)) (q (w 0xbcc2fe4ad58bee 0x2b662b885b695af 0x2b5e31d8ad70c81 0x11fa56dc1b51455) (w 0x8a4121447f8dc2 0x148429183ea8453 0x28962548a248dc3 0x6ec1dc4add95ae)))) (q (q (q (w 0x2b861d683cc95bf 0xf32571c47309d5 0x2b9e1d68ae58542 0x2ba62dd84110b71) (w 0x15d2575c59907d5 0xb6e308861705b6 0x18522bac5f30bb1 0x1452114c6110452)) (q (w 0x14ca363c6c70df6 0x1c2237dc3b91202 0x23e452949019566 0x1a541024ab38732) (w 0x2bbe302864895db 0x102e2b7840b0ad1 0xdf2578c39906fd 0x5141be4af38c6e))) (q (q (w 0x2bde1c48ada95eb 0xe041bf82e50595 0x1a96352817e95f3 0x123257dc14106fd) (w 0xc4a57ec503015e 0x192257fc6070582 0x14641f54b018c02 0x166431d45198a3a)) (q (w 0xc6417182cc8a3b 0x15f42b34b038636 0x135426983ea960b 0x12a421e889a960f) (w 0x2bf657e84fe9137 0x18aa584c13f0a01 0x18fa585c5f9067e 0xb2a586c5f9073a))))) (q (q (q (q (w 0x2c3e1bd837f015a 0x2c460d280d114a1 0x18b2589c2bf0635 0xacc1be4b15867e) (w 0x16743204b178736 0x17fc2f78b148b3b 0x2c66133863e962b 0x17fc2eb8aef0a79)) (q (w 0x2c76067817e9637 0x2c7e221843909fd 0x18b2590c43d07d5 0xb041be4b238696) (w 0x17bc15d85da964b 0x2ca60348080964f 0x2a72595c59b0c79 0x1762596c3eb0b32))) (q (q (w 0xf2250ac5d7142a 0x7040c84b2f872a 0x2bf62108afc9663 0x297436b83db07dd) (w 0x8c02980950cb2 0x12e425a84e709d6 0xf6e10e88c680a7 0x107a36bc4a507d5)) (q (w 0x2b3236cc9450db2 0x2b4c1f54acd898e 0x2bf61f28afc95a7 0xfaa599c6330c51) (w 0xdf256ac93d15aa 0xfba59ac2e905e6 0xfbe25c84b50046 0xef2029c47b00a5)))) (q (q (q (w 0x14ca2d5c6170b56 0xf84292472b8e56 0x9ec13f865a966f 0x2ce61cc837a84f7) (w 0xbf259dc3f11279 0x3740c14b3d8b86 0x2d060e783ca967f 0x272a5a1c5710ad9)) (q (w 0x22a438449cb88c6 0xf7c1f284d6968b 0x115402f8190968f 0x282e2bc8a0a9693) (w 0x1c0437286f100a5 0x1b3439140538a66 0x27fe18e89fe8e47 0x1ce25a5c4c50a6d))) (q (q (w 0x12142804b4d87da 0x2d4610b8a98969f 0x15b2584c4871611 0x190210bc21707ea) (w 0x8b42b64b538872 0x2a9e553853696ab 0x2b5a5abc6eb0e3d 0x18ba5acc3e50b32)) (q (w 0x2d6e300857f06b2 0x1922582c3f11609 0xf942cf4b5d8a4e 0x2d8623d84b896bf) (w 0xdf25b1c47b0969 0x3b40c74b6591ce 0x139c4b584bc96cf 0x2dae204845296d3)))))))) (q (q (q (q (q (q (q (w 0x18fa5b6c5f90c59 0x33c5224b6f8bf2 0x2dce2f9863e96e3 0x2dd61f584430b6d) (w 0x18ba5bbc0b10919 0x188c2db4b7986aa 0x18f25bdc5990c76 0x180c3244b7d84c6)) (q (w 0x2e0621d806a96ff 0x78a5c1c12b09d5 0x14da5c2c02d0156 0xdfa5c3c335168a) (w 0x24c4874b898496 0x95407e849905b2 0x5840af84eb0446 0x19f437883b90776))) (q (q (w 0xe2438487010d8a 0x10c424c869081fb 0x5840af822304aa 0x1a4609a87bc8933) (w 0x1202487c1b50fe9 0xcd44014b8b8dc6 0x2e3e02e81e4971b 0x9c25c8c28f04e5)) (q (w 0x4dc3484b93847a 0x2e560d987f48d23 0x2e5e26783350df5 0x2e66096812f0cb1) (w 0x13a629a890509d1 0xee25cdc50f15ed 0x1e7a196c385065a 0x14dc45d81970326)))) (q (q (q (w 0xb941c04b9d8c8e 0x1fea5d0c37f173f 0x24525d1c7fd0b4a 0x1fac5ce8389036a) (w 0x4fc0a880a70f02 0x180410a893f0f7a 0x9c413b82751746 0x114c22b87f5084a)) (q (w 0x289408b4b9d8c8e 0x343de40c5818a 0x1e025d2c7f9001e 0x142428c87eb15ee) (w 0x1fcc5ce850106fe 0x32425c847308f6 0x1d8c1f58041018a 0xe0c22a846308ce))) (q (q (w 0xef41dd831d066a 0x1c2438086c50dca 0x1fe422b85b30a6e 0x6f43f882770c8e) (w 0xa443f682930e86 0x8b41438ba50fea 0x176a062c27104ea 0x18fc00582e50916)) (q (w 0x113c2f98527084e 0x14ec10a8ba515de 0x16dc13185670ada 0x191c4654b9d851a) (w 0x16943fd8b9d174f 0xf7c3fc87fd132e 0x103c204841507c2 0x1ffc2d087fc973b))))) (q (q (q (q (w 0x2eae2848b9d1753 0xdfc3788aa30fd5 0x109c299805f0e02 0x1fb422781ab083a) (w 0x2e74148826b0c72 0x16f42db879f0fe6 0xf7c25f852b0a4e 0x2eac2078409082a)) (q (w 0x232c3fe85a10ffe 0x10541f087f90ada 0x1fe45d387fb0812 0x1ff2465c40907c2) (w 0x1fd44658b9d8b4a 0x2e9e148826c9197 0x15dc2db8439089d 0x1fec2d087ff168e))) (q (q (w 0x18fa5d5c7fd0b4a 0x2794143800d05ca 0x149c213806104e2 0x1ffc3fc85db089e) (w 0x2eb632387fd0b42 0x2b725d7c50f14d9 0x109c03082710b62 0x14ec2b38577089e)) (q (w 0x12a425584a1175a 0x191c2938bab07d6 0x16943ff87fb08a6 0x232c3fc87fd0b42) (w 0x2eae0048ba495bb 0x16ec1e7826706a6 0x1e0415083cd074a 0x67c3b187430fda)))) (q (q (q (w 0x1fe40d281a90356 0x157c1364bad832e 0x12ac25085d69763 0x2ed61d186409767) (w 0x2ede23d8a5d09dd 0x8542ed82e51749 0x25d42b3856d0a76 0xe9c0ea81109773)) (q (w 0x1045d282eb075e 0x12e410582150192 0x200429d847b0ad6 0x180430284dd0fe2) (w 0x18fc2d7859b1772 0x16943fd889b144a 0xfac25084ab095a 0x5f43fc88cb08c6))) (q (q (w 0x6a429b87010dca 0x1fd425f846b0e86 0x16843ff8add08ae 0x16d41394bb98ffa) (w 0x9c25dec55b1777 0x42c07a4bbf850e 0x2c02f8191032a 0x14ac55f8427000a)) (q (w 0x118c26f8bb90f3e 0x2b743fe85a10ffe 0x52407181949773 0xcc08781929783) (w 0x2f043de821501ce 0x43c58084dc821f 0x16943fd8abf084a 0x2ee43f985271196)))))) (q (q (q (q (q (w 0x2c6c29d410f8ffa 0x2c6e2bb86010ace 0x8545decbbd0ad9 0x14042ed80ad0f7a) (w 0x2892524c5271492 0x292429d85670b5e 0x6a429b8703115a 0x11ac3a1810f0f3e)) (q (w 0x200c22b87f5097e 0x2ee43f985271636 0x118c1f584ab0942 0x1ffc2d287fb1196) (w 0x2b7444d87fd0b42 0x157c5dd410f8ff2 0x27764ee85b89493 0x3140a8826b049a))) (q (q (w 0x29242b582150f7a 0x181428088010a76 0x2c6c40184bf021e 0x12845dc87f30a4e) (w 0x232c23183eb0956 0x16843ff85a50ff6 0x1fe456e889b0ffa 0x43e2128454818b)) (q (w 0x2ee43f98527018a 0xfac25085e8818b 0x114444d88cb08c6 0x2b765d487f90a4e) (w 0x9ca58dc4a10915 0x289432485b30aca 0x232c23183eb018a 0x86413a4bb98ff2)))) (q (q (q (w 0x2ee45d14bbb93ca 0x1bb25dcc4511752 0x18fc5b183831236 0x12a42558bb31002) (w 0x2bac06283ed097e 0x158c2b087ed0b6e 0x9c413a82770522 0x1fc406288cb0ff2)) (q (w 0x135c2bb895c8ac7 0x246e46587f907d6 0x13845d985390b29 0x12d45b185331002) (w 0x1ad438986eb0e0a 0x165c1c1836f0d66 0x12a42558a250c7e 0x1ff43f581331236))) (q (q (w 0x2eb42b1823d0496 0x2b743f983ed097e 0x232c2248a8b0c8e 0x1e7c06287f1000a) (w 0x2ea45dc87f50a56 0x158e2b2864889c3 0x1fec03080c504ea 0x138422587fd0b4a)) (q (w 0x250445d444b818a 0x15842d8826e89c3 0x10417581108b2b 0xa441498ba503aa) (w 0x9342ca85bd051a 0x1d8c512863f0b36 0x4fc499879f0e2a 0xfb4280811b0292))))) (q (q (q (q (w 0x1ef43f885a10ffe 0x1ff42d287fb07ea 0x111c3fa85270896 0x128425584ad018a) (w 0x1fe4465842107d6 0x10841f584a113b6 0xfd43de88cb0ff2 0x3143fe85a50ff6)) (q (w 0x13fa2cac5270896 0x1ef42ca8503015e 0x1ff42d287fb07ea 0x24f4293844b018a) (w 0x135a27fc8cb0ff2 0x226c1f584431572 0x1ffc46587f90952 0x1ff42d287fb0b42))) (q (q (w 0x1ace1d7863e8b2b 0x143c3c0859b174a 0x2d8c5d988008e27 0x1c4c29987010dca) (w 0x16f42ae857b0ab2 0xfb425f83bb04ee 0x1fc41fa85a10ffe 0x3143fe85a50ff6)) (q (w 0x12ac2ca84ff0fe6 0xb141b687ea8abb 0x138c30285db054a 0x2d8c25a85331002) (w 0x1b0c35686e50e0a 0x15744d747138d7a 0x12fc3fa87130776 0x1fc42d087ff07da)))) (q (q (q (w 0x16943fd83f50f7a 0x1fcc22580c50ffa 0xfac25084ab09fe 0x9ca2aec7f91196) (w 0x1c4e14885bd0ac2 0xfac25585950c7d 0xe0c2cac7f91196 0x1fec38987ed0aba)) (q (w 0x1ff42d087ff0b4a 0x6ac3fa455d818a 0x1e7c38987ed0aba 0x3145a38427157a) (w 0x1fec2d087ff0896 0x112e27f87fd0b4a 0x1fb43c0829115c1 0x14dc0cb81bd0366))) (q (q (w 0x20045b186e50e02 0x11ac3fa874315de 0xfb425f84570892 0x1fec3f885a10ffe) (w 0x1fcc06287fd0b4a 0xbac2ca44ff89fe 0x18042cc85f90c56 0xfd41468ba51572)) (q (w 0x15dc2de8287018a 0x13fc22585a50ff6 0x3163fe85a10ffe 0x15a2225c29304e5) (w 0x128428044ff8416 0x114a2aec6470952 0x142429945958c8e 0x232e25089f68e27))))))) (q (q (q (q (q (q (w 0x246e29e85df0c15 0x139a4aec435084d 0x12d24d7c533120a 0x18fa4fbc4ef12d6) (w 0x51c3de4a258a12 0x17c0ca4a8b8296 0x136c1f084dc95bb 0xb6e39182da89b7)) (q (w 0x1fd226ec7f91755 0xf3a391c79f034a 0x2e9614d8aeb86a6 0xe945d5c34d0795) (w 0x25fe14a897e975b 0x5d25dcc2c506f9 0x24fa5e1c3a3027a 0x8dc0154bc58c02))) (q (q (w 0x862015c083010e 0xbc07a42378aca 0x2f261198218978f 0x2f2e15d85ef0bb1) (w 0x9b25e6c1c9079d 0x2b41bd4bcf8416 0x97c2dd4bd186fe 0x5d4132806a97a7)) (q (w 0xd4c26e426582e6 0x48c0c04bd5869a 0x2f661f883ea97af 0x6cc3be4bdb9222) (w 0x2f7e49e850097bb 0x26ea5f0c2e90595 0x159c2b785710406 0x7d4143898c97c7)))) (q (q (q (w 0x271e4e383ba97cb 0x2f9e13a830b0701 0x79a48fc91f0779 0x128c5904be98152) (w 0x101c5f5c5070a06 0x8640fa824c97db 0xb1a5f7c9bf1776 0x2fc62f085d705d2)) (q (w 0x2afc4aec95d08a5 0x2be61258af897e7 0x9d25fac2130631 0x7625fbc1e503c6) (w 0x1845dd4bf98522 0x247e192891e97f7 0x2ff61c481b10775 0x15b24b2c96506d9))) (q (q (w 0x147c3c44bff882a 0x11545f684509803 0x300e0a6819097db 0x18fc31e84430a49) (w 0x301e15585c8980b 0x11c2604c9951109 0xaac17d4c0b887a 0x303e174863c981b)) (q (w 0x150e1eb8543134d 0x6524ecc2e513b1 0x23fa608c1490156 0x140a609c0ef01da) (w 0x2ab6556848d0946 0x3056002800b01e9 0xf2431e82630b3d 0x30661f989f4982f))))) (q (q (q (q (w 0x306e1f5848317bd 0xf8428b8ac717bd 0x30762bb8568958f 0x16da60fc40907ed) (w 0x37425c4c218b02 0x1e8c0d487469847 0x4843ca4c259046 0x18aa613c8170f6a)) (q (w 0x3745224c29846a 0x1d5c147882e9857 0x3400486d0985b 0xa0c0044c2f9102) (w 0x243e04c318512 0x25423e0c811001a 0x78c13649518292 0x340048c3383ca))) (q (q (w 0x30de2628a6c986b 0x1f0261cc47b14d9 0x14ac0c947c1801e 0x30d60078c349877) (w 0x1aea61ec24504e1 0x3c3d78009001a 0x12bc2fe4c3f8f5e 0x1f12620c6410c7a)) (q (w 0x92c0048c43801e 0x310a622c827048a 0x310e4138009001a 0x311e10880eb0635) (w 0x38c624c1470329 0x313614382729897 0x1f12395c72b0c29 0xdea627c1470296)))) (q (q (q (w 0x8bc1364c5185d6 0xfb42b74c53846a 0x30de23d8c3698ab 0x122a62bc3a1161d) (w 0x27f42fe4c598946 0x316e477825d13fb 0x18ea58ccb190c75 0xf9c1f4854d0a4a)) (q (w 0x166c5f24c5d8a9e 0x9144f0837e97cb 0x31461718c5098bf 0x22de0dc845f116d) (w 0x3186406850f0f05 0x22631c50f0f01 0xdf2632c34f06aa 0x9241bf4c678596))) (q (q (w 0x319e4cf8c668493 0x2d82634c5eb0c79 0x1a4c38646e98dd2 0x224220806c8e1b) (w 0x110c2cf44418102 0xbbc635c63f0c7a 0x31be117827298db 0xf3a48dc6051235)) (q (w 0x181429e4c7186aa 0x2bc2ef8c738bb6 0x13dc62c4c759772 0x9ca63cc5df18ef) (w 0x8241394c7b842a 0x92c0f28c3f18fb 0x9ca63fc271048a 0xa1c61f4c81805a)))))) (q (q (q (q (q (w 0x12bc5904c83851a 0x97432088ef1643 0xe841bd4c8584b2 0x169410987b0990f) (w 0x18b420a8a9e9913 0x8d42dc4a9f8c56 0x297c02e837c9917 0x9b2646c2e905e6)) (q (w 0x31ba647c25d04c6 0xa7c61f4c91846a 0xf40894c938532 0x325e1cc83c8992b) (w 0x2c8631e8b210c81 0x2ba264cc5770b71 0x2a9a64dc59b050e 0x1ee42f187a7098a))) (q (q (w 0x115c28b8ad50c76 0x1eac3d789cb08c6 0x1eca553c5b90ae2 0x1bc41b784ed0b26) (w 0x14d438487010cc2 0x2a9c3d4850f0256 0x115c39f81b10f56 0xec43be825f0706)) (q (w 0xeac1d087a10f46 0x1ebc2cd8c9b1642 0xe7431e4aa788d6 0x16943d84c9d8bf2) (w 0x14ca650c601193f 0x1d743d181bb168a 0x12fc583831d069e 0x1ebc65086290c56)))) (q (q (q (w 0x322a5a2c5090bf2 0x160c518862f0c66 0x160c11a85bc9943 0x32963d7889b1947) (w 0x329431586330b6d 0x160c3d78ca11136 0x1ec42d287b29943 0x3284653c601194b)) (q (w 0x32a61aa8c969943 0x327a655c4570b79 0x1ecc29d822f0ad2 0x329c2f585830c5e) (w 0x32b654d8ca4994f 0x16bc31d4ca7994e 0x30fc2fc8cac995f 0x15dc6524ca7994e))) (q (q (w 0x32c631c85b6995b 0x1eac2de82771689 0x1ebc44d87b30b32 0x226c2fc8cb10c7a) (w 0x328461f4b458f5e 0x2d166568ca7168a 0x14da650cc830b79 0xe0c3d581bd122a)) (q (w 0x115c25f87af1642 0x16cc39f87a3081e 0x328413b8c93053a 0x18ac301879e922b) (w 0x1b141dc831d064a 0x324e0dd85370e12 0xd5464fca55193d 0x18fc1c18c930f46))))) (q (q (q (q (w 0xfac3ae87ab0bee 0x16e42cc87b3160e 0x115c25f87af122a 0x329c61f8ca1081e) (w 0x327a48acb45195a 0x17e43d9863f05d6 0x24566568b45122a 0xfaa5a2c46b03a5)) (q (w 0x9dc4544c9388de 0x327e0a285009153 0x1cda650c57f0ad1 0x2a9c2dd47378992) (w 0x200c2648762954f 0x32b6208858c994f 0x32c626284c90edd 0x32c43bd84c710e5))) (q (q (w 0x211c267876a9967 0x174c05882cc996b 0x5340f145d385d2 0x32d442a4cb78292) (w 0xba41894cb99966 0x21b426387749977 0x1de42638870997b 0xa0c1d583c8997f)) (q (w 0x330e1418c3e9983 0xc6418980a90599 0xea41d28c3e859b 0x331e222806a998b) (w 0x5d40bd864100ae 0xa7414b8c3e9993 0xd541a78c3e9997 0x2d845ab85ca999b)))) (q (q (q (w 0x8cc1394b5788f6 0x2272668c239199f 0x2c72669c3df084e 0x191c0ca4b1d8332) (w 0x335607682bf062a 0x30d266bc2b906f9 0x33662a4853d0416 0xfa42a584d90c51)) (q (w 0x2fa266dc3e30a9e 0x33761be837f0496 0x1eaa34cc6990db5 0x1b6e472873f037a) (w 0x1372472c05b00d9 0x46266fc2950536 0x17ec1f54ce18182 0xe240da890299c7))) (q (q (w 0x38c07387bc99cb 0x105420c811899cf 0xf9426c4ce98b16 0x30542138ceb87be) (w 0x14fe2a4853e99db 0x2e0221fc263087d 0x180c5854b8180b6 0x2c163008b049617)) (q (w 0x30925eac34317a9 0x7345d64c258db6 0x2e960e88ba4975b 0x266a11bc031046d) (w 0x18245e24cef8a56 0x32c66588cb4978b 0x339a4b3c5ff12cd 0x180c5504cb581d2))))))))) (q (q (q (q (q (q (q (q (w 0x2ac62f88ab09543 0x2cc25e0c5291781 0x14a453a4b318a56 0x1cb6007872c94eb) (w 0x3082608c5291821 0x39c5384c2188ce 0x2546294895099cf 0x2daa5f2c1fd17c9)) (q (w 0x14ac5a44b6b881e 0x7860f085429693 0x2c4223fc3d508fd 0xf4c36c4543898e) (w 0x2b1e1f48ac68db3 0x2fca54fc995153d 0x149c5f64b118a56 0x3cc00380f697db))) (q (q (w 0x3de2ff8bca81e7 0x2be25e5c2c518e9 0x149c3a04af98016 0x2e5e0dd8b968e83) (w 0x3f2087c527021d 0x9742cf40fd8256 0x1944334807297e7 0x17c27c84268ca3)) (q (w 0x1f0640887c08cd3 0x64a63ac3a70795 0x14ac3244cf1805a 0x143c0958c3899e7) (w 0x28be0028a2e9873 0x33d601885611791 0xcec67bc3a70791 0x30d419d83c899f3)))) (q (q (q (w 0x33f60768a3c99f7 0x208a67fc20304e5 0x14a43244d0194a2 0x152c2a685b89a07) (w 0x84c103898c9a0b 0x34262f5862a9a0f 0x2a7a685c5eb153d 0x7c254fc6030426)) (q (w 0xadc1618c43048e 0x343e66983f69a1b 0x1843264d119622 0x180c54f83189a27) (w 0xfb420e89f6953f 0x1741384d1588a2 0x15a4205858c9a2f 0x346609b81908817))) (q (q (w 0x30fa68dc3ab0f91 0x3a40c74d1d874e 0x29f60e18a7c9a3f 0x348607680ef17ed) (w 0x2fd2691c2f30c55 0x33141e54bf58c12 0x34960078bf6998b 0xa0c1448c31001a)) (q (w 0x3400786fe9863 0x2fb2693c8850012 0x2d844234d29884a 0x34b64388d2b90ae) (w 0x1b2553c59b154d 0x15042294d2f888a 0xe4c61a4d3184e6 0x166c3204d33872a))))) (q (q (q (q (w 0x166c4fe8b2a9a6b 0x3400781e89a6f 0x1cb269cc5490012 0x3c0f14d3b8566) (w 0x2cbe1418b2e9a7b 0xf2235cc68b0d71 0x35061aa8d3f8512 0x1fc26a1c0d116c1)) (q (w 0x149c2834ca7994e 0x47c08e86588a0f 0x47e22f8534823b 0x9c26a2c6070bb5) (w 0xacc1bc4d478526 0xb418a43798736 0x9b26a4c2c115fe 0x7ec6364d4b848a))) (q (q (w 0x35362d8863c98db 0x31ac6208b5f0bf9 0xfce1f9844e96bf 0xde26a7c21104e9) (w 0x98c62043798282 0x84c1894d5196be 0x2d826aac6091aa7 0x2d142de4d578dca)) (q (w 0x356e1448bce9ab3 0x26ea6aec5a30f61 0x26ee19584c901a6 0xbf26afc35514a9) (w 0xd2469c4d618556 0xe741be4d63867e 0x3400787609acb 0x1dc63b880090ee2)))) (q (q (q (w 0x3c00680090e0d 0x81c18c4d6790f2 0x2f426b4c647068e 0x240f24d6b848a) (w 0x2c842dd4d6d801e 0x35c6090878a9adf 0x240f181e5174d 0x30245d3c00f001a)) (q (w 0x258c1d383ab0c1a 0x35d62d28d669ae7 0x35de1d383ab0d9e 0x246bcc2911a09) (w 0x35ee4b183ab074e 0x13645a480f90221 0x18c415083c50082 0x152c68283f7018e))) (q (q (w 0x341f1854f07d2 0x180c30083ad1aee 0x258c1d583a71ae6 0x35e400740c79af6) (w 0x258c1d383ab018e 0x2c0038bee818f 0x258c1cc86030c02 0x18ac31a8a4a97df)) (q (w 0x31c4b1858317de 0x34262ff8d0897df 0x18d46b9cb070c61 0x74c2de84630b72) (w 0x258c63881f9075a 0x35de0638583053a 0x55c0ca8bc708a9 0x143264d7b8a56)))))) (q (q (q (q (q (w 0x6526bdc52b1af6 0x35ec213805f19da 0x9341384ced8a56 0x128467685e91af7) (w 0x357c3188b7f09b2 0x119c2dc86350c72 0xe6429585bd08c6 0x71c5f783ad0756)) (q (w 0x258c2c18c711aee 0x35622f4c0c7053a 0x17a40e481d1075a 0x31c14e858318e2) (w 0x4cc6b840c792c6 0x2fbe2d288128bd3 0xd3c2a6859b174d 0x18f25d3c0c706aa))) (q (q (w 0x341461a4ced8732 0x31c1aa834f0522 0x80c11e826c9ab3 0x16e43128b2a9abf) (w 0x35641d58297018e 0x33c3b540c7974e 0x143c3e64ba781ba 0x3c00486ef1216)) (q (w 0x244854d59801a 0x1cea6b8c00d001e 0x1aa6bbc1b3035e 0x15e0bd817500ae) (w 0x1df26bec0051af5 0x1e0a6bfc12b0266 0x35f410c4d818246 0x20226c2c22f1b07)))) (q (q (q (w 0x361e3b287a101a2 0x2e9c3b180d10fe1 0x6840d2874c974f 0x362e00680109b13) (w 0x1b3a6b8c8691ae1 0x21d4006800f0012 0x30be0078c2e9b1b 0xbfa6c7c46b0b79)) (q (w 0x48458e4d9181ba 0x36560e483cc9b27 0x365e19281a30771 0xdac1b6805103b9) (w 0x2de62bf8b789b33 0x21b46cdc5a110dd 0x354e3238d529b3b 0x18fa603c47b180d))) (q (q (w 0x21143c48d9f8a3e 0x153c2a586289b43 0x369614783cc9b47 0x369e1bd830304d9) (w 0xf326a2c2c11a89 0x7ec50c4da9852a 0x89c00c89a69433 0xef408084bb0c2e)) (q (w 0x1b1433b86e5115a 0xe1c38487010e06 0x1c0a6d5cb970a66 0x10bc07f85370ce6) (w 0x1bf433585150172 0x4b40998b990c96 0x19c228ac121025e 0x7c08081830cfe))))) (q (q (q (q (w 0x12ec24a85150032 0x36ac28489d50972 0x216441a87cb01a2 0x68c096812f0266) (w 0xb8433980fe8a2b 0xe1419689190d82 0x211442b80d10a2a 0x3ec65881a30266)) (q (w 0x324490831a8a2b 0x8bc33f86ad02fe 0xe1419683650d7a 0xd7c0d1864705a2) (w 0x40a168c3b501f6 0x1b4c33584030172 0x14dc02686590c96 0x19cc382818106de))) (q (q (w 0x1434285867f0d5a 0x1af436086c30a1e 0x32c0d183b9172e 0x86c4634103819a) (w 0xbbc30c83650802 0x1434285863f0bc6 0x1c1429985370a12 0xc7436086c3115a)) (q (w 0x1ca10dc3b50c1a 0x193c329866704fa 0x32c066804f0c96 0x1bc40bf81811546) (w 0x14cc384870108d2 0x31bc1b240cd8346 0x334284863f05de 0xe1c10d83bd04ee)))) (q (q (q (w 0xed4306831d0706 0x212441981a301f6 0x19fc0bf40cd8f8e 0xee408188a08437) (w 0x1f1c4238845019a 0x32c40d188331092 0xc7428a82d101f6 0x116c53040cd8c1a)) (q (w 0x1a2c1ee80370f9e 0xe1c05c866d0cca 0x6404983d50712 0x1514113849f080a) (w 0x12e425d83b9077a 0x185c30a810101fe 0x22b433989290d7a 0x34451c86830cfe))) (q (q (w 0x32c428a82d1019a 0x68c07d860d063a 0x1fc45d38ac88033 0x213c2d088508127) (w 0x323a081c59b019b 0x98c04342d18426 0xcd456f445b84d2 0x64409b88fe8a2b)) (q (w 0x19962e082cc8c33 0x335a37ec2151531 0x7ac1024921827a 0xaac60680211b32) (w 0x7ae35686a11ac2 0x2a662b48cd10815 0xc8619483210cb5 0x23fa194c1391661))))))) (q (q (q (q (q (q (w 0x8f41b84ac9827a 0x1a4e349820495bf 0x323e0108b998ca6 0x11426ccc21104e5) (w 0x15dc52a4dab884a 0x32861058ca09b5b 0x36be14682870f91 0x7aa6d8c6a91819)) (q (w 0x14432b86950d2e 0x7ae0d5884680a3 0x258234bc03108a9 0xdb46d9c0c90236) (w 0xaac35086ad1ac2 0x25401080509b6b 0x3584606836d06d6 0xee435e86a10d5a))) (q (q (w 0x1c3412140518556 0x17447f4095840a 0x38c09a818a8e1b 0x17843f0848a9b6f) (w 0x9c4640870c9b73 0x2e4c1b7470d814e 0xea41a987c89727 0x7345d683cd079e)) (q (w 0x36f63308b929b77 0x2eb414482830f91 0x1e243b58dbb9b76 0x2bba6dfc19f034a) (w 0x37062d1884d0a56 0x365a6e1c5a512e1 0x1dac5d38325123a 0xb8c4b1491d8fe2)))) (q (q (q (w 0x16844274dc585ca 0x372614680cc9b8f 0x372e1d783b10f91 0x36125c9c6ad1725) (w 0x1b826e6c2730836 0x373e2cd864115d2 0x21326e8c84b019a 0x213c13985a50416)) (q (w 0x375610582729ba7 0x374c3e44dd7909a 0x376e2218b069bb3 0x26743788ae30bb5) (w 0xef409985a50d7a 0x147c18e8845109e 0x30431f82f50a12 0x170414387c90be6))) (q (q (w 0x2b8e6e48dcb04ee 0x332130c26102e1 0x104c2de4ae395c6 0x167c4cb8dcd0832) (w 0x18f417a86e10a46 0x1f242f980c10c7e 0x2b8c6e98dcb1ba2 0x1e9c40f88091096)) (q (w 0x1ce03a807295c7 0x19e40b0807719c9 0x37361c483bb0d7e 0x192445d84cd136d) (w 0x2114369852708ba 0x373428785130a22 0x199c0398749108e 0x36402686590c9e))))) (q (q (q (q (w 0x29940c0836f01aa 0x1b0c33f86ad0e0a 0x212441983bb0d7a 0x4841c485c10f8e) (w 0x1e2440f87f104ee 0x1ce40487a715c6 0x14f222ecae91279 0x24e468489670aee)) (q (w 0x2e4c35e464f863a 0x4841c4864f0772 0x33440f88090f12 0x1ce03987a715c6) (w 0x2152327cdc91b95 0x18fc2f185eb0d6e 0x211428f864f8c9e 0x1b0433f88ad1146))) (q (q (w 0xc9442383bd0d7a 0x199e3f8865984ee 0xedc35e867f1639 0x199c3c483890242) (w 0x1fc419287a704ee 0x199e6e98dca876f 0x14cc15484cb08fd 0x197438084eb05fa)) (q (w 0x1a0c33f842912d2 0x228c51f86a50d02 0x1b8442283f90266 0x17cc31f85090a3e) (w 0x21246e98dd10f92 0x199c2e088091096 0x1dac1928ba7108e 0x2e9c1db87f1103e)))) (q (q (q (w 0x207c039876b0f4e 0x1af46cb42a99012 0xe240908b1d0cfe 0x1cc3b582a90f12) (w 0x1e9c40f87f11012 0xaa62d2884e80e7 0x11fe10583b7909a 0x1f22265c03d0111)) (q (w 0x1e9a571cdcb16e6 0x2e0a32cc7f10cb2 0x2c0449c4dcd8a1e 0x168c028884d0a4e) (w 0x207c3e388330b42 0x171a028c8530fe2 0x178c42785918b22 0x21441468dcb0c7e))) (q (q (w 0xdac099884500a2 0x1af4356871906da 0x214c155881f0776 0x37763d382770fe2) (w 0x35842aa8221191d 0x215449c861311d2 0x214c15587c71092 0x207c1c283870fe2)) (q (w 0x15a46e38970991f 0x80c2ab884d1366 0x6022abc60d0a72 0x7840978371009a) (w 0xc8c0f0c0d501b2 0x323c2ab8c0d0602 0x22b44e985e30b8e 0x19fc35086ad0e32)))))) (q (q (q (q (q (w 0x214c15586bd0d82 0x207c1c283870fe2 0x155c0f0830092e3 0x1a8435687190b8e) (w 0x78642982ab0cfe 0x18bc3a484bf1459 0xa3411c828b10a2 0xa1c0664557908e)) (q (w 0x274e2d189b28b8f 0x1f24146855710a2 0x17e40f087010b8e 0xc9c191863f0bc6) (w 0x25c41de831d1272 0xe1c1c182770fe2 0x1e9c0f0c81f070a 0x17e43e445579bba))) (q (q (w 0x214449c8da11b9e 0x11fc0288c0d1b96 0x8f4422826d0406 0x1ab45c9836b0266) (w 0x214c155884b0d42 0x18fa028c15b0fe2 0x160c2dc49718cce 0x37625c9cdcb0c6a)) (q (w 0x17e44258b931b9e 0x323e2d2884c9727 0x25c46e38b9310a1 0x14435e83b91272) (w 0x16f2028c81f1012 0xfac426857908ce 0x1f2442785fb0b4a 0x25c64258dd30b32)))) (q (q (q (w 0x18fc3208103019a 0x2e625c9c0510706 0x23a46b08021043a 0x861c283870556) (w 0x16642c18b070c5d 0x155c5c94b9986b2 0x2e4e03987a71012 0x368640f82770775)) (q (w 0x11fc32486011b05 0x16b44284d8384e6 0x12fc58388bb0b32 0x191c45dc62d108e) (w 0x212c31d88ef1b06 0x9743204dcb84e2 0x372c2fc87c904b2 0x372e139847f04e2))) (q (q (w 0x22ee42588bb0c75 0x2e646eec59b0f91 0x372c49c4b999096 0x1c141dc83bb063a) (w 0x1ad435686bd1b42 0x1fc442982ab06da 0x207c3c483890242 0x1e9c5c98da19012)) (q (w 0x37245714b9380e6 0x4843c485570b8e 0xeec35e86ad06da 0x155e3d3881f04ee) (w 0x1ab44748d5f06d5 0x24e41dc86bd0d42 0x207c3f8880910aa 0x2e6406645c7854a))))) (q (q (q (q (w 0x17fc54e863f075e 0x14602885c70bd6 0x24e42f585ff1175 0x1af41dc83bb063a) (w 0xdb435a86ad0e0a 0x1443c48da10242 0x1e9c40f88090aae 0x2b8a028cb93054a)) (q (w 0x331a2abcdd11ba6 0x5d40bc86450396 0x2b405181fb05d2 0xb3e16782c90016) (w 0x5e40e58269198d 0x2c05680a302ea 0x17442e785d317e2 0x1e24167863f0c82))) (q (q (w 0x2e4c02883830712 0x214a028c81f1012 0x202415282ab00e6 0x24743d340738fe2) (w 0x2e9c32c81e08147 0xe243c4876b0f4e 0x155a0f0c81f0146 0x28c1c487890706)) (q (w 0x1cc02881e1103e 0x25c42cf42cf9012 0x24c08d85050872 0x197c45188450206) (w 0x178c2e484730d4e 0x2e9c6b086a30e36 0x18fc32088090fe2 0xe0c0f082cf10a6)))) (q (q (q (w 0x1443b583250146 0x1e9c40f87f11012 0x10a4364405180e6 0x36402780a38926) (w 0x13ac299853501aa 0x1c1445188e31546 0xdb435a865f0dee 0x21141fc88470266)) (q (w 0x2124419851f0dc2 0x14243d387c71096 0xb3e09089a083c3 0x35406c80470c95) (w 0x194c0908a650302 0x19ec32f816104aa 0xc8c18f836d0d6a 0x212441983bb0772))) (q (q (w 0x142440f87f10f8e 0x7843c482cf0242 0x28a023c7a70fe2 0x14d406a80d9009a) (w 0xdc455184eb0a66 0x1bc4382817f0302 0x1af4361867f0d5a 0x241c55140a38266)) (q (w 0x192c026804f06e2 0x5fc0c080d501b2 0x11e4268404f8266 0x25a438084eb0a66) (w 0x214c02786810cfe 0x194c0f686cb12a6 0x24e4193832309aa 0x1f1c4248833063a)))))))) (q (q (q (q (q (q (q (w 0x4cc1fc80fb0fe2 0x11bc26540d5903e 0x9fc3a488510396 0x20cc027865304fa) (w 0x13e13b87c71092 0x9ec36f827d08c1 0x1b34369868d03da 0x14cc29a84930852)) (q (w 0x25a43808aa309d6 0xef402786810cfe 0x211c09980a301aa 0x147c370884507f2) (w 0xe1c1c483850f12 0x212c4248833008e 0x1e9c40f87f10f8e 0x124c1ed40478a12))) (q (q (w 0x13ac17c8533070e 0x365c19683bd0852 0x1a944b4865d0e02 0x1a04341867f0146) (w 0x211c09988a3147e 0x147c370884507f2 0x1f1c42588491066 0x364a027c3250a12)) (q (w 0x1e241c481210e4a 0x11c3b58ba7009e 0x1fc4404807300a2 0x155a023c7a7103e) (w 0x7ac023404f8cce 0x1f22023c81f0f4e 0x19042f982631b92 0x193c42340518c7e)))) (q (q (q (w 0x642039c6c1115a 0x36d435e40a38a56 0x78642980d58772 0x211a0f5c0e71875) (w 0x186213dc76b0376 0x14ac13fcdb711b6 0x9ee0cb827b059f 0x9fa167c1bf059d)) (q (w 0xb3c023427f837e 0x9dc03983bc859f 0x2b7a039c76b064a 0x80c4b082750236) (w 0xaac6b08c0d0192 0x1a84356807310a6 0xc9413b83bd0d7a 0x115c52d40738ed6))) (q (q (w 0x237429b885105f3 0x1a8438286bd0e4e 0x9cc1018c0d0d4e 0x1dac19288551972) (w 0x40c12643db908e 0x214460a82191932 0x46c140819512ee 0x1abc35e8371077a)) (q (w 0x11fc60686a30d42 0x9c4139823d0406 0x7043a483db0556 0x1dac192804f10a6) (w 0x207c02382cf00e6 0x642027c8090fe2 0x13c081c1930e1a 0xb3c40480730a56))))) (q (q (q (q (w 0x9ec3f88047103e 0x214a027c047103e 0x36b449c80d515de 0x207c3f885a5109a) (w 0xbcc17582a3109e 0x11c12f83b303ee 0x202402787890712 0x38c4f84073903e)) (q (w 0x28a431f89610a02 0x214c155836d0236 0x1ab41c487f100a2 0x7143a48bfd0d7a) (w 0x1cc3c4881f04ee 0x13c4048047038a 0x214213dc0470a56 0xb3e14988531b82))) (q (q (w 0x1fc41b680730556 0xeec35e86ad008e 0x202402787890712 0x214c0288277103e) (w 0x1fc40c8811b13da 0x1af4356827b008e 0x13c3c483890776 0x14ac13b881f1012)) (q (w 0x6d4423427b808e 0x1e2440f827b07b7 0xb3c039427b809e 0x20241c4804701aa) (w 0x1dac0d687f1064a 0x13c3c4881f04f6 0x1cc02881e080e7 0x6b43f88325008e)))) (q (q (q (w 0x1e241c4827b0ed6 0x14ac40f8809009e 0x2bbc1db4051808e 0x24e44f08d8280e7) (w 0x1e241c4804701aa 0x1fc4028881f009e 0x786039880910a6 0x15cc428859b12e1)) (q (w 0xee436088ad0c26 0x178c2f588551272 0x2bbc31f8641109a 0x202402787890712) (w 0x7860f08051103e 0x35449c89e31b05 0x13c3c48389008e 0x214c3f88051103e))) (q (q (w 0x18fa028c80903c2 0xf6c02840d58bd6 0x14ac0278789103e 0xc9c4db404f808e) (w 0x1b1433083b913da 0x28a40da85350e12 0x2ba422b893d108e 0x142442585bb0c92)) (q (w 0x71408140518f12 0x1c1429a845f0e92 0x2e5c1dc876b0d86 0x40e40f88551272) (w 0x78630689d30c91 0x17e44278a9b191d 0x9ee143828d0f92 0x704598816b0055)))))) (q (q (q (q (q (w 0x214422f874908a6 0x12fc65c845704f6 0x1b0c38285330a6a 0x6ec2848277077a) (w 0xae13f876b108e 0x16943848db11339 0x3614318427b8a66 0x9ec65c85811536)) (q (w 0x192442782730406 0x265c57486330b36 0x6ec42586e10a12 0x1dac192802b108e) (w 0x11c02787f104fe 0xef2167c809103e 0x214c36286a90042 0x14cc6e085a30e12))) (q (q (w 0x212442a81031972 0xc9442381bb0f8e 0x7843f8881f0ed6 0xc9401582cf10a2) (w 0x1fc4404827f0ed6 0x13c2848047103e 0x9d403089be8043 0x114c2288649046e)) (q (w 0x14246728457051a 0x843c48847009e 0xae13b881f1012 0x29c27c8a6902ad) (w 0x55e22881930322 0xc943248db51369 0x55c0e2876b1972 0xac428845f0e92)))) (q (q (q (w 0x2bdc22b83bb0d7a 0x1fc44238ce5036a 0xe240278509008e 0x207c40480210f12) (w 0x157c5e4402b84ee 0x166c13985bd1afa 0x14d4028864908ae 0xee442886c30e0a)) (q (w 0x1fc442381b50206 0xe240278509008e 0x207c40480210f12 0x26ca010c9390056) (w 0x8430686490552 0x1af435689ec8043 0x11c29580208057 0x2e9c53788448043))) (q (q (w 0x11e6dd851f0ed6 0x13e44e8c0b08a1 0x14601082910199 0xf24081c2ef0c7d) (w 0xeac6ec4157874e 0x84028815704ff 0x3346488ddc8553 0x841e481570c82)) (q (w 0x2baa0abc0510552 0xe9c13f42a9838e 0xb3e010805104ff 0x228c6c98c011089) (w 0x32e4299870908d2 0x14243f8876b174e 0x2ba46b743f9908e 0x334425859b08c3))))) (q (q (q (q (w 0xfe41a683530f92 0x20246df82cf0792 0x211c0ab80510042 0x21442b98dd6819b) (w 0x22b430b85711496 0xcac0d785330e06 0x1e24154876b1972 0xeac1d686390f92)) (q (w 0x21544238509074e 0x9cc101827a859f 0x32e44048649109e 0xf340cb81c713de) (w 0x211c06687a7059e 0x142402880210fe2 0x149c422405182ae 0x33429587a684f7))) (q (q (w 0x784428405180a2 0x305a066c52b018e 0x376c31641e1886e 0x78402786470c7a) (w 0x1c24234804703a6 0x17e41a785350796 0x1d243e4845f074e 0x212c144828f0506)) (q (w 0x36fc06388510a12 0x9fc023c7a7108e 0x2024010805102ae 0x4cc22f86a4809f) (w 0x147c0e788450e92 0x9c20f0c7a70a12 0x24c42985eb11de 0x2e9c0f087890242)))) (q (q (q (w 0xc741a783570f92 0x13c1e683c91a82 0x20244238dbf008e 0x8402880c710a2) (w 0x14406681570f4e 0x110c1f540218042 0x26a2023c5bb132e 0xd3c1e5404f915a)) (q (w 0x24e347820080a3 0x346a066c5f71395 0x24f431f4157874e 0x80605882c683c3) (w 0x1e9a13fc5f10c7d 0x12a402342cf974e 0x177c0578c78808f 0x11b62368c9287f3))) (q (q (w 0x9ca23cc069010d 0x31343e4447f8426 0x84c00c876b067a 0x32442d2884d0a4e) (w 0x844048649109e 0xdb200cc7a710aa 0x19fc35688a311b2 0x124e09983bb0d7a)) (q (w 0xb9429d8d4d11e5 0xa343e482b705d2 0x84c23f8313050e 0x6442785a5109a) (w 0x18241db40198042 0x18f200cc0210032 0x9ca268c2ef05d6 0x644284505840e))))))) (q (q (q (q (q (q (w 0x33cc3048c8e8033 0x207c0108019109e 0x36bc6e18b0a8033 0x155e427802110a2) (w 0x213c010847f191d 0x666e380190aae 0x155e304823b152d 0x2892237c46f13f1)) (q (w 0x182454045738706 0x174e3708a048b8f 0xc4a30cc5f918d5 0xb32322c2e505d6) (w 0xcf4670464f840e 0x1f240ab8da88cb3 0x8400c833b0682 0xf3c14d81568ccf))) (q (q (w 0x55e00c86670796 0x199e470898f110d 0xac2347c3270f01 0xe7c26e469f8d3e) (w 0x331c0bc46cb8736 0x172623d85c88dbf 0xc6a386c24b15f5 0x3c004800d03c6)) (q (w 0x363a392c6471a76 0x9741bf47c78af6 0xf5425e484984ce 0x9dc67f48bb87a2) (w 0x77c04c869e91b3 0x1a7e13e83bc8133 0x247606e89311519 0x308a1c8c6b90721)))) (q (q (q (w 0x168443046b98dca 0x25c6646800c9263 0x13624c7c1231469 0x18b431584a9082a) (w 0x9141428270882b 0x27145c687629343 0x271450487669353 0x2e9c069875c9367)) (q (w 0x26de1458504936b 0x191c1038a9104e5 0x274e3238aba938b 0x18b24f7c00d1ad9) (w 0x191c502c5f906a2 0x28963238da29413 0x28ca514c5eb1429 0x552519c79d0a1e))) (q (q (w 0x190251ac00f001a 0x292e37083eb0b32 0x29be1d0839d1ae1 0x2d0a540c3ed16c5) (w 0xcf43924a9787da 0x2aee3238315068e 0x30ba4c7c50f131d 0xe8469a4adf9102)) (q (w 0x1d64193874295c7 0x2d0e2c285bc95f7 0xc4a511c5091445 0x240068b8d83c6) (w 0xb044248c409727 0x21264a4837d0e5a 0x2e6636785a50e0d 0xe025f8c57710dd))))) (q (q (q (q (w 0xe025fec72d13de 0x1b4a51ac9ef146a 0x2aea288c5130a22 0xc9c37d4abb9a76) (w 0x14245b74c01898a 0x305e1d88d349817 0x1842617c20f0599 0x18ba2a3c5470a8a)) (q (w 0x3743f946118aee 0x2a243764c79908a 0x11e614c84789513 0x2b22646c5091619) (w 0x1a40bb4ac98282 0x140038154991f 0x331e01d80809927 0x92251ac72d1469))) (q (q (w 0x3c6c54249873e 0xe845fe4ce18012 0xba43964bfd873a 0x11e6235847899cb) (w 0x323a67fc1330fd5 0x160c3174c8f8762 0x34d606081109a37 0x16761d885230b39)) (q (w 0x2e4e323872d1725 0x353606083af02e9 0x2025c6c1e71719 0xa7c3e34d5f80ce) (w 0xa7c2c28d8e8f8f 0x50409e890a853f 0x149c29587a89adb 0x6d40de873c9adf)))) (q (q (q (w 0x36166078c409b07 0x346a6c5c0e50d75 0x18b268dc64706b2 0x185a6c9c3510bde) (w 0x30fa6d0c327098a 0x1e626d8c39f0736 0xc9c693468f8d1e 0x131437d4db589ba)) (q (w 0x2400786ee8df7 0x4dc53b4dbf801a 0x2400786dc94ef 0x20fc4634dc1801a) (w 0x1762463c7df10f6 0x80632385d70402 0x18aa19cc6ab0671 0x80c62a46ab8bde))) (q (q (w 0x370e0cf878498ab 0x263a6e4c50f0f09 0x5043e2498f833e 0x374612b89ee9b97) (w 0x34da6e9c19f0f05 0x31c4494dd78756 0x376e47c8c969bb3 0x3776396800f1b71)) (q (w 0x377e1d583a71a71 0x37860cf81a90e79 0x378e1d583a71a4d 0x37960fd83a718d5) (w 0x36e26f3c02d0225 0x191c6ee4de98e5a 0xbcc2ec4ddd8a52 0x37726f5c64705ca)))))) (q (q (q (q (q (w 0xe9c5d54ddd9a72 0x2e4e0078b929757 0x2f766f08bdd0e7d 0x1b726f6c19f14c9) (w 0x1e326f7c6cf0b46 0x118c2dd419b8336 0x28ce0cf8a329be3 0x7ec6f9c5f318d5)) (q (w 0x37de2628a329beb 0x1df26fcc3951b51 0x256c0aa4dfb8a1e 0x105431f4dfd86fa) (w 0x20b2700c5f91bff 0x1d9a701c7770376 0x1d72702c1ab034a 0x267a703c1ab0376))) (q (q (w 0x34e46f44e098272 0x243e64de9801e 0xb323e6c00f001a 0x191c107857f1a12) (w 0x6940cf875a859b 0x1d740d7877c9c17 0x21f46e04e0b9c16 0x2194099881a9b83)) (q (w 0x1f3642d87cc9c1b 0x36525b6c33f16d9 0x27bc59c4e0f852a 0x1dac0dc87489673) (w 0x384e3a78ce09c23 0x35dc3ad81b90e79 0x1dc40d78dbe9aef 0x383e1d58e0e9c2b)))) (q (q (q (w 0x31c21f9c42707e5 0x1d72638c29b039e 0x1cea70bc1a90372 0x385e70b873f034a) (w 0x1e5270cc4c70ee5 0x1e3a70dc777035e 0x385670a8771035e 0x38760e78295078d)) (q (w 0x259a5a0c3ad1681 0xe9c6ef8e1f8e5a 0x377e2f580d51632 0x254c5d9858709b1) (w 0x7ec6eb45879a12 0x388649588a29baf 0x2b1c5bb4e2396c2 0x51428f8c9f06fa))) (q (q (w 0x327e1d48e1c96ef 0x16f24bfc1cf12fd 0x18246174e1d8ac2 0x2469e4c2f83ee) (w 0x2df46354d3d801a 0x3186630880a96fb 0x37843a78bad19c1 0x39451e4ce18352)) (q (w 0x2994451878a947b 0x83c11c85689bc3 0x1e3c6df4e258c12 0x1ddc26388509b7f) (w 0x32f665e884e9c4f 0x2d9a714c57d09b1 0x104c0214b678292 0x250a209c081010e))))) (q (q (q (q (w 0x10dc33449438752 0x34be1348d2e8cd3 0x2de2715c52b1831 0xe6c4904b798c02) (w 0x26d617b89b49243 0x114a124c1410491 0xbac6364e2d8a56 0x36de0df8db698db)) (q (w 0x375a4b8c54f12e1 0x70468c4dd7818e 0x300e2948c028383 0x229a642c1fd1909) (w 0x34144c648a78152 0x34de0fd8d36931b 0x34c266ac14719a9 0xd241664d318a56))) (q (q (w 0x342e2ff8d0a859b 0x373a5bbc3a316ed 0x14ac6884dcf83fa 0xb6e2a382da9a23) (w 0x352253ac1c314e9 0x181c5394d498c0e 0x23ce30488f294e7 0xb32593c5ff164d)) (q (w 0x341402342cd83ee 0x373e1d88dce808f 0xf444208b631065 0x38c612e89ee9c5f) (w 0x2eba59cc72d1671 0x272c56c4e338256 0x18fc5ac8ce295b3 0x1d9271ac1ff127a)))) (q (q (q (w 0x31d271bc7450372 0x289c37c4e398676 0x38ee0688a64944f 0x349a71ec0ef1875) (w 0x20ca71fc3950726 0xafc0f34e419176 0x1824109840a9c87 0x2024262880c9c8b)) (q (w 0x391e05480f09013 0x222a644cc890f65 0x1eaa724c8910b4a 0x66e5ee874d0336) (w 0x1dcc3c88e3b0f61 0x24d271dc84d1026 0x2fbc40a49358752 0x1e442d2879297df))) (q (q (w 0x21742d2885e9c97 0x393e0cc878c9c9b 0xf22327c1f70c9d 0x4841b64e518506) (w 0x205c2d188129ca7 0x395e2d1886a9cab 0x168c6c64e5990de 0x13144374e5b9b82)) (q (w 0x206a72ec89710a2 0xa241e74e5f9012 0x398e28788649cc3 0x39966bf85e90f51) (w 0x341467c89911869 0x399e333829117ca 0x399a6d4c3ab1b51 0xfb42a14e67959e)))))))))) (q (q (q (q (q (w 0x28b60d48a2c9cd3 0x39ae07880a719b9 0x39b6189826b06f5 0x27ba735cc811cd5) (w 0x34ec7364e6f848a 0x39c665b81909cdb 0x1dfa739c5a31119 0x104a73ac6830aa6)) (q (w 0x1e8a209c27104b6 0x1d1a73bce051c0e 0x6ec3b04e798372 0x20140dd87649cf7) (w 0x343e68784529cfb 0x39fe0cb80e90325 0x29cc6dc86370a05 0xdf41c0853d00c2))) (q (q (w 0x3a0628786e894e7 0x29ce30382c114e5 0x67c3c2813d1b95 0x29ca627cc4f0f46) (w 0xafc0f24a738016 0x362a6e5c37f06fa 0x260c5154d8b81d2 0x39e673c87669d07)) (q (w 0x1d9a742c1970321 0x64c3c280e9035e 0x190a743c197026e 0x370c3d14e898dc2) (w 0x3a2e26280189b87 0x3a3609b80e90eb5 0x32747c5a31051 0x1c0455b4e918076)))) (q (q (q (w 0x13bc1f686f108a6 0x193420e8e9393ee 0x1b1445685aa9d2b 0x22ba2d5c7090e06) (w 0x16ac29b85ad0b52 0x22be6e488208b57 0x370c0da81ab0ef9 0x372628f85009b87)) (q (w 0x3a5e41481ab0f61 0x44274cc3a31b95 0x1aea4d8c1151362 0x313c09e8e9b8356) (w 0x3a6c3e24c4f9b86 0x1f1473f8e7a9d37 0x3b607689609cf7 0x36f613b8dbd0e11))) (q (q (w 0x1c5273fc03d0105 0x1bfa74eca391cea 0x20aa74fc1470296 0x143c7254ea18b4a) (w 0x347e0df8d1e9d47 0x32941258be712bd 0x3a86750882897cf 0x143c0918c37076d)) (q (w 0x29ce5398e491c96 0x139c1f6841d08a9 0x1c0437286f116c6 0x1c3261bc47b0a66) (w 0x39345f38a730746 0x2f9e030845094e7 0x19bc66a879b0005 0x14541dc80e1063a))))) (q (q (w 0x8c5cc8dcb0706 0x2d8c0948123024a 0x1b143728a6d1c5e 0x1c2438086e908f6) (w 0x14cc1db8e491c96 0x29cc7508ea305ee 0x8e5398e991cce 0x8c070c4c5076d)) (q (w 0x1dd2011ce4d1296 0x1dca092c7b31a3e 0x4942d287b11a3e 0x228c29b845714b6) (w 0x1b1423487010e4e 0x13145b086ed0dca 0x24b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,12886425686),(16,12483739734),(17,337598327793684502478847123884352557817888),(21,11843327642267988451354),(35,1085489020795486384),(39,1896143544348737592),(40,1121502422705283232),(41,156547503123621811077211596800598703620128),(43,544755279439118145865691332752),(57,16309272662),(73,213862125977699),(74,33853797224871842992676870),(76,282270278373146871828672757766),(81,10738720922),(98,14564114486),(99,16712081601),(102,1121531013564760273),(106,136905506914492),(112,126451958161497),(118,100615985512595),(121,100066162573463),(123,1121529913046163637),(126,58654213782778251633642296189116481565),(129,120958897037493),(135,14698463371),(142,123615100178952994481725446),(143,12987016787981905428497),(146,1477497828107904896459954261916908550906468858188446040086),(171,102265319989334),(205,86871888756769),(224,999886538987937931),(238,1342130966025822218),(240,1099003668102447292),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,87971601784967),(246,14905419600110310195234),(247,92918531571846),(248,95117554827398),(249,99515601338502),(256,73753441132048326315131060),(258,1324114368224616454),(267,1108013067185610887),(268,1035927981128999046),(269,1860004240370647062),(276,931039717331005828323848421448),(283,1112498521582665895),(289,13282160193960348811304),(292,102815948316811),(294,102266125508746),(304,56826044448500371395133588),(306,544755278406032920444406988938),(317,14966014038),(319,133605428469948),(335,132504641413265),(340,869291496448450713),(343,11289920813158069854226),(344,11289920815357093109778),(355,837769598330101906),(356,1089973376620331187),(357,1089971177462849682),(358,9187519002829309534377),(359,819742003801276439),(360,130307631538349),(365,7626485626920758319577906935300162),(380,7626978365440415862988649202450457),(400,123617129618052973334986786),(404,102815008792721),(406,11806208973589042167833),(412,2434136759790973803798492227059736),(431,1116998273120780440),(433,3449203),(444,6899906541816393212043),(456,247606446115881701997610811420),(475,1884246),(493,47283362340893),(494,14794739153262386675778),(503,103375185313602399407587400),(505,8043717277023533613191),(508,9003105606939358675099),(517,74962477695182193261084838),(521,53199119393185895722131590),(522,9187586568370941001880),(525,1085494518286459016),(527,1486246156249423882),(537,124523344331401877609070604),(543,15906513073),(544,53199082463666751790989448),(549,16174596241),(557,1067467472507240593),(558,8892393618399221735600),(560,1085497267870728368),(562,125358554357905),(564,3547423),(566,1085492868750647441),(567,1085497268072161425),(572,1085462628690796689),(575,15503646896),(576,12470512453668838203410),(585,40877493286866794838342464823359701023),(588,212523165492200682788326650029407069528578917757329434),(613,7674750854956036858001),(616,15839207605),(621,16644776088),(622,819754099772031030),(624,12654903332112488210463),(628,240188176272891670371462545434),(639,1108013067185963177),(642,12282364073),(643,120410617757850),(648,123314123386407213708361757),(652,1026942225773822109),(654,134156593627341),(669,1982691),(670,1884387),(671,16577749175),(672,136355079839911),(673,3579060207452397232153),(675,206716307021912),(683,1040455771153162409),(686,1112509519048122522),(689,127008492806311),(697,16375324733),(698,1108019114164002994),(707,75264709163593897839239320),(708,1080992019110232232),(709,1117020816129196200),(710,1117024664621220008),(712,13651113095330942828587),(714,16577593542),(718,13758734493),(719,131957301805228),(725,36574175444400737622622240),(739,1085494518957400233),(740,13651113095329869389874),(745,9187505486533808849053),(756,981870484633411611),(766,1117027414004367540),(776,9187586566722344911032),(780,1121528261228535980),(802,1107989424464371878),(805,14351864145614343323654),(806,126458737016966),(807,9076888057641853968553),(808,19948530483311984024567814),(809,14315123789751604543522),(810,2312442300355490579888528234397714),(811,14942159955973048975366),(812,65288746582760457151651976),(813,15089887040847405711394),(814,3449143),(815,3514655),(816,3547451),(818,74355800923858063028699251),(819,1966310),(820,14832722075),(825,3449113),(826,3514649),(827,3547417),(828,3416349),(829,3514653),(830,3547421),(831,3383583),(834,1116998272918749241),(835,1094478076094898346),(836,14499591230488700059682),(837,14794739135668052885538),(838,14499591248083033849922),(839,9150404801458388541468),(840,6715331001493094449206),(841,1751956332824813574),(843,122059348041863),(844,2711851),(845,3186995),(847,11806208971938969419793),(848,3383607),(850,29319845686869884500394006),(852,3547447),(853,9187586567821923385525),(854,3383611),(855,3416379),(857,134155184021661),(859,13872496542762679066649),(860,15237406969485557424159),(861,711649014735487006),(866,3547457),(867,247616118703174372530829410332),(868,2028448957264014187361744988487686),(869,6973711533059362496566),(870,14942313105852063088706),(871,1035908187906162790),(872,1089951383434608754),(873,15052993570294320398402),(875,1103507267192979656),(876,32040223946946570214768650),(877,86871082803233),(878,1080944184179867760),(879,4807475826508591366795195292188810),(880,125359158263965),(882,3383639),(884,284755528881373903497283764246),(885,3514711),(887,702641815480746012),(888,3383643),(889,2842911),(891,3514715),(893,299610809352780439751368310816),(894,135255434215559),(895,1116972981198831736),(898,3514721),(899,80273610948714),(901,999913479908810891),(902,103366643654795),(903,2271889873848535090615370251567138),(905,1585388571379564576),(906,3579060201952221806617),(907,15839494325),(908,3383667),(909,3416435),(910,1116998273120780461),(913,819741997224173593),(914,564568062428483462197262221462),(917,36574286124867380446691360),(918,1026919683100868776),(921,11806208973589243494429),(922,1085489020191482032),(923,4464634531228745654297),(924,14899789905),(928,14698545357),(944,684627416971264024),(952,810742502202212376),(959,1896081970556502072),(974,86441553801710807428620317),(990,819735405792378934),(992,837768498281513018),(994,864771402066083904),(995,132506654679185),(996,98967590600790),(998,981883686357368922),(1000,869293695404605536),(1002,125903880405126),(1004,74962293182703809416765640),(1006,1108019114164330709),(1008,1108019114164265138),(1010,134156526518476),(1012,846779546229530781),(1028,102262702284858),(1060,74960337634152471336386714),(1101,125359158403281),(1102,14899822793),(1103,2629919),(1104,1445673074652561430),(1105,10551947470165694996502),(1106,5801383230797183359292692140400662),(1107,103366643605651),(1108,1950155949793017888),(1109,102816283074587),(1110,3449209),(1111,8043645193034236928064),(1112,36574286156377732283760672),(1113,837722313356206107),(1114,26599578134303431016497166),(1115,36574175471427282584936465),(1116,36574286124865180886564896),(1117,188022327369750),(1118,13872496542763753201752),(1119,2892063),(1120,3088695),(1121,8855148803293056737310),(1122,12550717579),(1123,594245071879327059109264850984),(1124,1107986123713880115),(1125,119861331779735),(1126,119860392173706),(1127,8855419025868775497821),(1128,86441553801713007995387935),(1129,708131022280062442320593084447),(1130,8855139778499468304443),(1131,792347517355601883927392223264),(1132,401447),(1133,999887088878035079),(1134,12987016787981636935697),(1135,131956831289451),(1136,16108011627),(1137,10551947470165694996494),(1138,918845935957803149),(1139,1094477525801844870),(1140,11437526296992653131814),(1141,9187573055923462799573),(1142,10551974489564368805902),(1143,16375980203),(1144,2629947),(1145,127558852821175),(1146,68311392898444387619962934),(1147,1121531563454644402),(1148,869297544836251801),(1149,103914385440826),(1150,102816283861146),(1151,80273610948694),(1152,1589806406616678432),(1153,29319845686888028388589600),(1154,2892123),(1155,2842939),(1156,2580767),(1157,80273610948704),(1158,6862904954082770862138),(1159,819690869933482013),(1160,14698520730),(1161,127005875372202),(1162,1121528809910419486),(1163,7822338331537795268742),(1164,36574286084320138514333728),(1165,74962514606691335185809586),(1166,26296202859679909463449626),(1167,19647073926779507122053142),(1168,102816485187731),(1169,2810167),(1170,1292563883072208918),(1171,1876188),(1172,3449175),(1173,2810143),(1174,26599578080260235488083990),(1175,3088727),(1176,131956025942106),(1177,819742004003135622),(1178,106114483224733),(1179,12953428128),(1180,1116998272918667321),(1181,1108012514208530582),(1182,125359158419656),(1183,136351656386614),(1184,2892119),(1185,1085473624679514269),(1186,14315123807345938333762),(1187,132504104575136),(1188,1876156),(1189,16309272759),(1190,999920078253408395),(1191,1112510068937711763),(1192,986376289995923603),(1193,136905506881720),(1194,869297544769192109),(1195,1108019114365698226),(1196,106115422896282),(1197,103366643826827),(1198,999918977668399242),(1199,999901932284985483),(1200,10671571094),(1201,132504104698040),(1202,18136064262251954405949466),(1203,136905506963634),(1204,3416411),(1205,2842967),(1206,12765664863547799822362),(1207,136905507012824),(1208,1103484724587069579),(1209,132505111470256),(1210,1108018014988058793),(1211,91819892490375),(1212,16107421726),(1213,127558852591799),(1214,15503646890),(1215,106114483200145),(1216,8486484121853924925523),(1217,8486340029205837258813),(1218,8929061886975671803965),(1219,6125030681486037565470),(1220,981870487116439579),(1221,12550799499),(1222,9150670557827942449320),(1223,3579078226246335963158),(1224,12953510057),(1225,8486340030308973068315),(1226,136905708314808),(1227,132505715417264),(1228,131955691233424),(1229,127008492880007),(1230,135797337276502),(1231,102816753819802),(1232,12550774929),(1233,19647258443769736931311642),(1234,74960522106096258303393944),(1235,2028404384168011861222355525255174),(1236,1116992773347090489),(1237,13872496542212319518776),(1238,9150310227517561577527),(1239,29319845736440270149992480),(1240,455612715245090992391564951686),(1241,1116998270905163831),(1242,711652309847171095),(1243,12282306705),(1244,122059750563975),(1245,4464580488031405129753),(1246,102266461053066),(1247,12483608714),(1248,1441255788969918496),(1249,126456052400279),(1250,122607828803734),(1251,19647258443765338347929626),(1252,8191345281055680061599),(1253,132506453704913),(1254,11806461178466844147744),(1255,1359915),(1256,352295),(1257,1004403884255756423),(1258,103673506144330821719752736),(1259,7084261359569871495198),(1260,14765433011),(1261,8191345281055680061587),(1262,132506721845421),(1263,12684992682),(1264,1548461),(1265,1802413),(1266,1392809),(1267,1121523315976634537),(1268,11141341323),(1269,12483608731),(1270,11585073225236054728730),(1271,1026919682631098536),(1272,134706416476306),(1273,7121204408759574691976),(1274,132506050961606),(1275,27506309415048039130251290),(1276,1085497268072218825),(1277,132506722107441),(1278,9150688575525389566132),(1279,1693488162481840216),(1280,1359921),(1281,134155184119995),(1282,1121531561642467481),(1283,1396207697464320022),(1284,1121518917258748057),(1285,1108018014988288201),(1286,8523422681736376803474),(1287,8191340773057536188566),(1288,1026942225639637192),(1289,8855301946026721869968),(1290,9076897096180008960212),(1291,7084401006900703273116),(1292,1116998273120706712),(1293,13872496542762007986201),(1294,106115020226720),(1295,1094477526070509718),(1296,1094477526070542490),(1297,15838453821),(1298,136904567415000),(1299,1562782060006227994),(1300,9187586567821521010900),(1301,29319845722916825407553568),(1302,12987016787981636984849),(1303,981886983818403975),(1304,1121531563521802409),(1305,29319808829440772280672285),(1306,564566551271195428713596698780),(1307,999919527894032538),(1308,10551929440923711389721),(1309,1094498968359362743),(1310,9076626847213997465747),(1311,27808651491856696322809878),(1312,1108012515953549478),(1313,1292566082363932698),(1314,16926990841650492131688462),(1315,986391685037965471),(1316,1112521614749917393),(1317,8892357580804700209309),(1318,1121528813870252208),(1319,1544788004408262688),(1320,29319698144468883111936022),(1321,869298094524833945),(1322,1121530463204991160),(1323,132505111232617),(1324,132505110650929),(1325,7626978365443625745080110658355225),(1326,32039338462675541940060166),(1327,134702725243050),(1328,29319698112917294823981078),(1329,29319698112917294823981070),(1330,10551803340134145040406),(1331,129757137608891),(1332,122059750596747),(1333,1562802403186245664),(1334,29319845736440270149648410),(1335,103916399558752),(1336,999886538719543441),(1338,120409476554909),(1339,5866771764703841624203),(1340,1544765462205054998),(1341,16926990841650492131721238),(1342,106115221414045),(1343,26599578080272879938953242),(1344,12618469225971206258775),(1345,106115221397657),(1346,75264709168105747360973009),(1347,16712098014),(1348,1544764912113598486),(1349,6899902026121131114550),(1350,10551929453568162258970),(1351,289712427268365160154757873716),(1352,9076622340315030012054),(1353,9076748444953826705555),(1354,106114683740217),(1355,1108012513067081799),(1356,9150693078025170075814),(1357,1121530463808970968),(1358,136905507045596),(1359,9187577558970179969174),(1360,1121529911972389045),(1361,12765561280205473407007),(1362,29319845722928921377816598),(1363,1085464278830661662),(1364,1099008064001302699),(1365,2312442310028077872559061452996626),(1366,599230082477696399194557923467),(1367,11437373169657520209951),(1368,133606502260949),(1369,869297543963713689),(1370,869297544366366874),(1371,1585381974309797920),(1372,1121528814205984976),(1373,564568062428483457798947152022),(1374,13960298655),(1375,13557612703),(1376,1292583676697788442),(1377,1035949974046179467),(1378,8486502192884397736136),(1379,999919528095219866),(1380,842259452384034902),(1381,134155184070813),(1382,12618009843415447429145),(1383,15503966391),(1384,710650428004830577800832614425),(1385,9187559537977016811720),(1386,9187541523578440220872),(1387,1117025764334338260),(1388,1085497267870924905),(1389,29319845722916825407553565),(1390,999910728378007691),(1391,1089970077414260850),(1392,106114684551325),(1393,132505916629165),(1394,1085473625686147217),(1395,1085473623807074449),(1396,132506990485680),(1397,869291496448458905),(1398,1819510327235371014),(1399,16309346526),(1400,106115422830746),(1401,1103503417291456666),(1402,986391685037965469),(1403,29319845722916825340444701),(1404,1089973926375932043),(1405,9150404794861318774800),(1406,1089993170380087501),(1407,1094477526137757862),(1408,16711999710),(1409,74357866968201516813566098),(1410,136904701657289),(1411,1121521666105114777),(1412,8966117539901095518355),(1413,136904768413877),(1414,136903963140277),(1415,8929070911221921120426),(1416,119860056285322),(1417,9076640358011872919699),(1418,1121529912375042229),(1419,842273747780214938),(1420,16376365229),(1421,119861331779730),(1422,10551785325185745502233),(1423,1067475172176052429),(1424,1062974870412394684),(1425,9187586568370605449369),(1426,1094478076094898330),(1427,1121529911972421813),(1428,6494033124652764766344),(1429,134156593365165),(1430,75264598474123358255087816),(1431,106115422945453),(1432,87421711761553),(1433,9187586564523388805336),(1434,134702725243034),(1435,995415378108162204),(1436,8412584595156056244392),(1437,1040456873081004231),(1438,93696068076206599713513494),(1439,10551929453568162258958),(1440,106115221397649),(1441,1085481872895901865),(1442,8892271984371414827160),(1443,16644776141),(1444,108862389870731),(1445,12987052816778589241376),(1446,14898831431),(1447,8191345281055881117843),(1448,1108012517094252679),(1449,120960038035644),(1450,9076843046385531363497),(1451,34760233285634986286137366),(1452,1117025764669882573),(1453,1121523315305160857),(1454,2015451),(1455,9150675063623774535852),(1456,12618090910408166268950),(1457,12618090910408166268998),(1458,8965964399367460831366),(1459,8191340757661487718547),(1460,27808651550416138681237526),(1461,14899945673),(1462,1121531561642483893),(1463,136903963148469),(1464,16926990841650492131713038),(1465,133605428265141),(1466,72846340947973834312122568),(1467,1089993170312716445),(1468,1121523315305357481),(1469,9187564037178396377293),(1470,134156526256305),(1471,16711925943),(1472,111611974123661),(1473,12765561280206010277917),(1474,116009685147786),(1475,299610809205174961963494801433),(1476,103366643630219),(1477,14757908718808822603794),(1478,9076626847211648532614),(1479,94018647244934),(1480,12953370769),(1481,68916999794653686249390248),(1482,819684821210210321),(1483,4464548965583463874585),(1484,126453636219014),(1485,29319808829428677921341469),(1486,12214657078),(1487,851283146058317978),(1488,102816485294234),(1489,15436529718),(1490,106114214731921),(1491,100065758928919),(1492,16107618358),(1493,106115020095641),(1494,106115020071065),(1495,29319808829438021958082586),(1496,1112517216568737962),(1497,1108019114164297941),(1498,129757137559709),(1499,470969905621178990970151087914569603039238),(1500,1094478076094660755),(1501,126456052400262),(1502,74357830277399544768020646),(1503,16174653610),(1504,120407194804371),(1505,8117409653533988520083),(1506,135805188907062),(1507,896316391606640786),(1508,1049465169229701254),(1509,1099011912359174291),(1510,869295894964723857),(1511,127005405561001),(1512,103366643761299),(1513,1085497266528559277),(1514,869296444452053046),(1515,10551947455322220896270),(1516,1040456872476901575),(1517,8523422703179605270682),(1518,711654512695975969),(1519,8412715217139449528474),(1520,1103514961828012178),(1521,4990044759108075033841701747089430),(1522,136355616964781),(1523,122059750727819),(1524,98416425255046),(1525,68916963058805820916039834),(1526,125359024062618),(1527,15436562490),(1528,1121524415822954592),(1529,131957301805227),(1530,127005942538390),(1531,9799024774),(1532,8892127869183204720784),(1533,1035939526940385414),(1534,1026924631440031898),(1535,9076838535089524097190),(1536,299610809352780439751368302624),(1537,120407261962379),(1538,1098998170074448028),(1539,111829918476942290041921591),(1540,135255299653752),(1541,136901815607389),(1542,11437499272096421175334),(1543,129754990026931),(1544,120410684514451),(1545,824246153117778006),(1546,100065759912075),(1547,132505916514461),(1548,132506050961543),(1549,73450656256805861410275482),(1550,9187586566722344992934),(1551,126458401448070),(1552,136905372827849),(1553,12617969311018801094687),(1554,105563720646689),(1555,8855274911783164182555),(1556,9187586568371679142057),(1557,26296202859679909463449614),(1558,1089968424253653008),(1559,8929264565456276480169),(1560,125357279051953),(1561,96766822269062),(1562,1026919682899542184),(1563,549680137639105494143040413728),(1564,284755528844466903999347687453),(1565,10738720918),(1566,12550799533),(1567,810742502202261534),(1568,1117025764334076084),(1569,864790096045736000),(1570,7084391996402309595200),(1571,1107986125593714823),(1572,999901932284985491),(1573,999901932285010067),(1574,16174653606),(1575,475425498197522270584937652257),(1576,102816753819818),(1577,12416532649),(1578,1108012517093335079),(1579,8929066404873380405418),(1580,121510666330258),(1581,9150675035035935285419),(1582,15369715868),(1583,12550774938),(1584,981886983817895994),(1585,6715317457704702402614),(1586,9187505475537685807239),(1587,73146948904731627220058258),(1588,136905507045564),(1589,134156526256300),(1590,16107643061),(1591,12416581801),(1592,1121502421430018193),(1593,1099011914976608434),(1594,106115221594272),(1595,121510196109458),(1596,981884780364947479),(1597,15503589511),(1598,11812544647),(1599,6899893028267926634526),(1600,11812397191),(1601,1085466478122352670),(1602,114912388292779),(1603,102816283992234),(1604,100616522416158),(1605,1085497268139139241),(1606,136901748498525),(1607,8117346603139205382289),(1608,1515689),(1609,981871590655615111),(1610,65289410570967669760229521),(1611,106115422945456),(1612,1121528814205984944),(1613,16174882989),(1614,136905036882101),(1615,869295894763380881),(1616,1121531562649469097),(1617,1121528812326559913),(1618,15436333086),(1619,1116992773347287094),(1620,1121502422638133417),(1621,132506721845329),(1622,1117024664621293736),(1623,1099010815867715793),(1624,10201538649),(1625,136349643120727),(1626,716156463526002742),(1627,986380138286637190),(1628,16644243545),(1629,9076901567341157327014),(1630,10201415769),(1631,1089954680358510679),(1632,12953518253),(1633,7121253957702868254750),(1634,58337459954917691727519774),(1635,6494015110253986848908),(1636,66497856829283426775498896),(1637,8892199937224012447774),(1638,9187347845151808798750),(1639,15637807273),(1640,1908905),(1641,122060422062218),(1643,846779546430816403),(1644,1022416083272171687),(1645,136905708314776),(1646,846779544618852486),(1647,7121262966551994310710),(1648,477896845173195353846318374943),(1649,1103507266723184821),(1650,1103507265045233832),(1651,999886538719502471),(1652,614088687900872197106937569428),(1653,14564303000),(1654,134156257861819),(1655,127007552954503),(1656,999890937235890311),(1657,2015391),(1658,128106460790951),(1659,106115221594288),(1660,106115154485424),(1661,68915893008023661917339816),(1662,9076626847213997514899),(1663,6863008500583537827867),(1664,475395574663711342685961060374),(1665,16510574751),(1666,16175112368),(1667,74962293209725405503029415),(1668,136905507012792),(1669,9187573055373639614631),(1670,601696894284350885131875041344),(1671,8486502192884397195398),(1672,1035947771734081670),(1673,1035949971562651782),(1674,549708248927542820059138899994),(1675,11812429963),(1676,999887088878067851),(1677,9187564038827596390553),(1678,7121294487350735519774),(1680,100615985488010),(1681,9187586561771723751605),(1682,8412526040113757634694),(1683,1116991675178483832),(1684,125359023669387),(1685,12618554794364461842454),(1686,12618662937380367564822),(1687,130302598029450),(1688,1117020814652604575),(1689,8412584596256037666984),(1690,55617266144289887205113992),(1691,1117025764669620397),(1692,124806650757288),(1693,8412557571359201657000),(1694,1026919682631073959),(1695,106115490054313),(1696,136902151209129),(1697,103367400738063698075312153),(1698,1099011913835569335),(1699,16174629009),(1700,1094477526137757831),(1701,102816149774502),(1702,8117382631936224346265),(1703,12282314887),(1704,9150675063623774535857),(1705,1040454121818611890),(1706,127005942538418),(1707,15237528568874922598422),(1708,68916815309192502525001821),(1709,127006546411689),(1710,126454441320478),(1711,6493974576207536152712),(1712,11437499272096421175318),(1713,1121521114201645228),(1714,102816485359770),(1715,98967590600810),(1716,1004403333560213654),(1717,103366643785875),(1718,842259452384034912),(1719,14966013982),(1720,98967590600800),(1721,75264635327079107953885337),(1722,98967590600807),(1723,702645114417979425),(1724,16175112385),(1725,102266393952394),(1726,102266393952391),(1727,711654509138894875),(1728,6862891406993494630427),(1729,702640713217089569),(1730,1117025764334076083),(1731,837756402310529047),(1732,79167052046361),(1733,6752197464743073595422),(1734,1035926881885814886),(1735,132506721845393),(1736,11437373169657520111647),(1737,9187586567820849619097),(1738,869298093987979409),(1739,11806208974138932191257),(1740,12282364039),(1741,16107004000),(1742,1966176),(1743,134155116970141),(1744,113643491624268673533354039),(1745,136905708314840),(1746,106115489857681),(1747,6936818046562217623722),(1748,106114483224721),(1749,122060489228427),(1750,1121530463808970936),(1751,132503232192598),(1752,6973711525362110013470),(1753,10670530583),(1754,74960116241692341310070841),(1755,87421711753363),(1756,9076892583233995554962),(1757,106113409425494),(1758,1589803657770442778),(1759,810742502202245148),(1760,1080962878159519856),(1761,864778000343506977),(1762,132504104640691),(1763,925782),(1764,999919527893639322),(1765,6936818045460759527558),(1766,12765583798204147130397),(1767,132502963724445),(1768,1026919682966642856),(1769,6862891410292029530143),(1770,15503589545),(1771,133057081778349),(1772,132504104140906),(1773,869297544232272025),(1774,73450656261288018413158559),(1775,9187573048775898833064),(1776,86446239585456102966550550),(1777,1116998823144915064),(1778,134156526297269),(1779,65288156192370657376403591),(1780,74357904050860090975420584),(1781,1094498969231794357),(1782,10551974491763392094230),(1783,1080990364205138054),(1784,132506990518448),(1785,1094506663464313004),(1786,133606770442421),(1787,36573585121568230725640221),(1788,869297544030847121),(1789,5829873742166643925022),(1790,65893393987040002270527634),(1791,9187586568368726409368),(1792,9187586537582132371608),(1793,8855301930079440609313),(1794,864774697848676383),(1795,711652310518341665),(1796,842274847291859101),(1797,711654513232846881),(1798,9150566947541339070491),(1799,106114483216529),(1800,684626314707779617),(1801,810742502202146832),(1802,54408008319310178454085665),(1803,711652313672720417),(1804,8486186877131357364311),(1805,8855139800492855271457),(1806,8892371089404491858087),(1807,75264598415575460902961320),(1808,12654876294568583880726),(1809,284753715345052498618726211606),(1810,1040455771018895529),(1811,1080947480969617497),(1812,9187528014428691398808),(1813,132504641331335),(1814,13960265887),(1816,1067478468093370536),(1817,29319808829438023770046493),(1818,74962330125726604397609141),(1819,6862873421734660751393),(1820,106115154485408),(1821,708171222568765808353030750240),(1822,100616052662407),(1823,9150454359204419666040),(1824,22951780374),(1825,842273747645841542),(1826,9150666051479267631272),(1827,806231204919697542),(1828,16242229362),(1829,15436316700),(1830,15436824666),(1831,702614320642777113),(1832,106115490054317),(1833,11584825526706189361181),(1834,131956831895610),(1835,15435964512),(1836,16108011616),(1837,1080990366487117992),(1838,136355548889177),(1839,136351924822074),(1840,106115221495968),(1841,9150566911255912357917),(1842,981871590654828571),(1843,136354341593271),(1844,7342241038334381252633),(1845,6936818041612737380503),(1846,4990037319982638490630465030291624),(1847,1026923531458666664),(1848,8191340748865394696326),(1849,136354877866097),(1850,10588976090494949449784),(1851,864778000075071521),(1852,7084234350619175419937),(1853,4503170356299979389727996321210401),(1854,7084387477404552478753),(1855,7674750846159474008204),(1856,284755528844466903997535723542),(1857,38219077793270734001204855832526061600),(1858,122056462254113),(1859,4503170356299979430260940240060449),(1860,9003074082840069505181),(1861,864793391157485657),(1862,55314223010125689078906904),(1863,126456723021888),(1864,68915413320603656676008073),(1865,4502935119884601612937659345535002),(1866,38219807905545592354129923719903313946),(1867,8486367051903113371681),(1868,6899906528621179781254),(1869,58034269170230913495998497),(1870,20106662764622995899104731524757667865),(1871,9150427321111833264248),(1872,15436611648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c0998a5d1d25 0x16943ed87b301b6 0x4cc74a4045808a 0x11428ac7b10253) (w 0x392c09280c9032a 0x30dc23d850f0a1a 0x13145f78ea11c92 0xccc34f40458032)) (q (w 0x22b435e82f8824b 0x4cc341867f14c2 0x399c02242f99146 0xfaa022c6670046) (w 0x252c022466f8fb2 0x14161468504808b 0x169407681290f65 0x1145cc8bef098a))) (q (q (w 0x8c733801908f6 0x4a407685148253 0x2fbc7248b9908f6 0x399c00c84c5008a) (w 0x118c33740238046 0x35d46c6404587ca 0x145619a8e9c8253 0x9b2011c94b0045)) (q (w 0x3932337c28d040e 0x2e246e540238046 0x2c2128aac8d3f 0x117631c845c8fb3) (w 0x29761f589cb1685 0x1172539c5051885 0x142451582771a0a 0xa345a14b898706)))) (q (q (q (w 0x121400783eb1396 0x14045ac89271732 0xe7453987d91712 0x8c7338be50d3e) (w 0x45234fc0e10cce 0x2c454947d98396 0x12d41f6845294e7 0x272c2294a9388e6)) (q (w 0x10945cc84851687 0x347e1f6892719ab 0x1b9425a83ed19a9 0x249c28180190e02) (w 0x12d266ac50108e6 0x347e23980191a3e 0x1036204840d022d 0xcd43ba8d7588a6))) (q (q (w 0x275468f4dcb863a 0x121405283eb1b96 0x16942128b990156 0x3a8428089270a06) (w 0xcd46ba87729a3f 0xfac54989d5063a 0x2e640558485014a 0x14dc22b8d1f084a)) (q (w 0x642628ea119aa 0x2d6449385030a02 0x8c333869f1cce 0x4844b08c889527) (w 0x30d417a80b502be 0x9cc103830d061e 0x341449e8ae90c66 0x2bdc1dc8277063a))))) (q (q (q (q (w 0x2fbc7258b890712 0x1b1428f86491d42 0x142429987090cfa 0x2f9400c84c51526) (w 0x8c3338e670d3e 0x30dc1db40239296 0x39347248e4b0a1e 0xc360118b990282)) (q (w 0x143c536847b076d 0x4f47268e491c96 0x384011811b061a 0x5440a98b9881c3) (w 0x9c2070c02301c2 0x11ec74a430d84ee 0x46c00c8e4d1c92 0x8c73380e11d16))) (q (q (w 0x75e0eb8056861f 0x193233ec8a90e11 0xc3457b469f80be 0x114c20683f69153) (w 0x14543ba440d867a 0x2b4471d45158b4a 0x6420685150ee6 0x249c00780a1014e)) (q (w 0x4fc72588a90a12 0x46c5f78e671d42 0x3845f2824d0cde 0x2e640a48ca50cce) (w 0x103618780230d3e 0x9c42fd843f0c75 0x249c007840d1396 0x19bc72588a90a12)))) (q (q (q (w 0x1a7c5cc824d027e 0x399c5f78ea117ca 0xc3c07086670046 0x252c0708e671d16) (w 0x2b405785e08047 0x6f40dd873a81c3 0x10360d58c42861f 0x64c0da81bb1d19)) (q (w 0x313a28ac1971d0e 0x1bba337cdc30282 0x14543e2813b036a 0x4ee0cb8b671d0a) (w 0x65c033846b010d 0x399c61282931b86 0x2a4e25083ea9153 0x3a14612846b1a1d))) (q (q (w 0x199c0118e851152 0x6ac65248a99cce 0x1e140d9874695ef 0x29c0c94b899b06) (w 0x65c28a8e7b186f 0x313e01e83f68a2b 0x65c23584530112 0x145461282931cee)) (q (w 0x199c0118e671152 0x1ebc0d588268a2b 0x2bdc7338ea09153 0x399c01185150276) (w 0x4ee2d288928047 0x2bde0118515911a 0x1ad41dc88c906d9 0x8d415148c98d86)))))) (q (q (q (q (q (w 0x343e10889be99ab 0x9cc13a82351cdd 0x35d612583809a3f 0x2ab600581531559) (w 0x25325a7c149169d 0x15342db494d829a 0x29a42814d838a96 0x155c6174dcb884a)) (q (w 0x2ab62128aac985f 0xbfc167c9b5059d 0x38be0028426936b 0x26fc12681f5046d) (w 0x128c25785dc9c77 0x51c0a586dc9cf7 0x3a1e1258bba9d0b 0x176a746c87d07d5))) (q (q (w 0x26cc3f6491b9236 0x69c0ce873c9367 0x3a4e09984ea8e7b 0x1eaa74ac8a30de6) (w 0x362670b876f1b12 0x385e43681ab1055 0x1d4a74ec1ab1041 0x3a743d44ea3837a)) (q (w 0x385e70b87b29d3b 0x1e2a028c3a500a1 0x1e8a752c7a9033a 0x6663c287670332) (w 0x1dd2753c1a30eb5 0x2282754c82b0376 0x21b2755cd97019e 0x17bc54d4ea39d46)))) (q (q (q (w 0x1dbc0db874c9d5b 0x3a7442b41b7861e 0x10f621e8734861f 0x3a9a39ac0511ae1) (w 0xd4c7304e9d833a 0x3a9e754886c9cc3 0x208c3c6819d0f55 0x24940bf4dc39b86)) (q (w 0x2cde1ef8b36924b 0x208a329c32f0ca5 0x36220dbc1b71cf2 0x369273cc1971b4a) (w 0x23544164ea9839e 0x3abe4d483bc91ab 0x1df2758cae51b11 0x66474e875d035a))) (q (q (w 0xaec122872c8333 0x2d963868b64835b 0x6b61bf81ad06f9 0x30ce0a0813d1865) (w 0x2c9402e813d03c9 0x7941bd4e9d8d0e 0x1c345b288e7027a 0x926124800c96cb)) (q (w 0x1cfa759c24b03c9 0xef239fc77d0362 0x6d4437430d861a 0x6ac3dc4eb58f2a) (w 0x6ac3cf4eb790e6 0x30f447c4eb98fea 0x3aee1cc89630522 0x1a1a70fcd391c3d))))) (q (q (q (q (w 0xc5275ecb2500ba 0x1cf439f4ebf9196 0x9dc101826e8e7b 0x1b1435483bd05fe) (w 0xc7415289a284df 0x1cfe1098bf50636 0x1c9469d8c510629 0x81c62983189347)) (q (w 0xde41244ec19346 0x2cb64938b2c86f3 0xb3e5d382cf0f3d 0x12f22eecebf0bb9) (w 0x228c6c04ebf9256 0xd3c5874d8182fe 0x39ba761cc970732 0x32a4761834f1292))) (q (q (w 0x5ca654cc970732 0x17dc54d417380ce 0x3b0e2cc8c989cdf 0x3b161dd827708fd) (w 0x18b2198c3310cb5 0x15ca763c33f1976 0x109436845738bc6 0x3b2629384511336)) (q (w 0x18bc31685810dad 0x3b2e09081808daf 0x32ee19f8cbb1b59 0x3b36002800b01e1) (w 0x3b3e24a809b0d91 0x127624e808f0d91 0x2932364c59b17a5 0x218a5e9cab904c6)))) (q (q (q (w 0x23c0bf4ed18a4e 0x1b42047c0cb01fe 0x339c065c18f026a 0x15c46d04a7794ee) (w 0x29dc3ab4ed3915a 0x1de40da8797037a 0x65c0d587b70376 0x39c0e086d094ef)) (q (w 0x1e5c3ab8a7701c6 0x6d40de87b70ef2 0x346253bc1ab0376 0x38c3684ed5832e) (w 0x1ec4cd4ed781ce 0x168c176888b02f6 0x383c63283cd134a 0x2b9444a888114fa))) (q (q (w 0x5a44f98ade80f7 0x2020b4c3a9074a 0x5a403d816b051e 0x1b440c880ef004e) (w 0x1d5c53b882f032e 0x3b5476b87790372 0x1ec053819080f7 0x2eac56f407b832e)) (q (w 0x17413882950536 0x1de43ab8ed70322 0x1ec3cb81af0366 0x1ee53b882f032e) (w 0x30b4040810d079d 0x2b7a086c757105e 0x3040408c9f0536 0x432082c105020e))))))) (q (q (q (q (q (q (w 0x41e3ab877900ce 0x464086c34d15bd 0x5ec44d82950536 0x220408280830102) (w 0x2b7c1a68b408103 0x222e3cb80690536 0xf1c086c3530219 0x5a404080691116)) (q (w 0x29c08386d1004e 0x1e5c3ab8779105e 0x4345a08796804f 0x331a040c79700d2) (w 0xea41d28adf0536 0x1e5c040810502e2 0x67c3bc8757004e 0x1ec3db81a50352))) (q (q (w 0x9e53b882f032e 0x22a03dc10d1681 0x1ea040c1131136 0x67c3ab879712fe) (w 0x1ee53b882f0352 0x1ec082c1930f6d 0x41203dc027032e 0x9c03d8779034a)) (q (w 0x5ac0414027832e 0x9e013887080f7 0x13b2082c33d15bd 0x2b844174107920a) (w 0x65c0cf81ab0f2e 0x5ae1778d1e82d3 0x3592445cb611041 0x29c1c04905814e)))) (q (q (q (w 0x11524f9c2bf134b 0x18242b7495d92ba 0x2d06185827494ef 0xafc0f14c658496) (w 0x331e18c83150422 0x3247bc5ff11ed 0x3b561258c5f13ca 0x34061f684571a01)) (q (w 0x11c253bc21314ed 0xcf418a4ed980fe 0x315425e4edb8c8e 0x191c32e89290602) (w 0x160c61485bc98ab 0x48448e4c298c8e 0x248c25d4edd8556 0x3b863758b629dbf))) (q (q (w 0x18fa771c47b09dd 0x13443164ee585d6 0x1ee2773c6470bf2 0x2c343e44ee9922a) (w 0x1bcc2774eeb8032 0x2c8e3018b228de7 0x349600680091a49 0x1142776c28713b9)) (q (w 0x27ba777cbe7084e 0x17dc318823509a2 0x95c2da85b31396 0x9340028d129de3) (w 0x2c3e6288b0e9a27 0x3bce31885af1641 0x16f42cc85811589 0x18f2562c5bb149a))))) (q (q (q (q (w 0x189656285b10c4a 0x2cca77ac9091519 0x368c49e8c210b02 0x160c65186309667) (w 0x29a45f380629def 0xa941b84063884a 0x3bee2ff85d69df3 0x114c60f8e2f08a1)) (q (w 0x176c29f891a9c5f 0x34c3f6453f8bbe 0x26a44d9491b8ece 0x28a62ff8a289367) (w 0x5fa4b2c2ab12c9 0x11cc08d84b91256 0x2c7e21c8b1f0a06 0x16f277ecc6f1869))) (q (q (w 0x14ec4f34eff8b02 0x18c24f3c58312de 0x16bc6b385f91dca 0x4cc37988e29e03) (w 0x3c1665786309e07 0x32662cd82871931 0x242cc8b05122d 0x2ae469c800f001a)) (q (w 0x153c2fc89cb17a6 0x279e54d8e6f13ce 0x3c00680091731 0x166c65185f91cdf) (w 0x360c2db862f0c52 0x360c2cd8e6e8c53 0x39ba317c6290b06 0x328e31485831b06)))) (q (q (q (w 0x18bc65182870b75 0x14ac6498c668c5f 0x9ca651c007158a 0x39ec6518f078432) (w 0x1b842d88c050a7a 0x360c5868c9d1666 0xb8c31485830b02 0x17e4316833f05d6)) (q (w 0x160c7834b338c5e 0x18bc2fc862d067e 0x35ea602c6290b62 0x2cce31781fb1666) (w 0x18b417581e10c49 0x18a42c0862f0bf2 0x1459946259b06 0x189477385b1180a))) (q (q (w 0x109a312c6290c5e 0x18ec21bcac3086e 0x160430d85b108a2 0x186e3128647158a) (w 0x114421380051775 0x18be0078b988c53 0x166477786030c51 0x189430d85b70c8e)) (q (w 0x18cc77b461b93ce 0x18a66c1800f129e 0x241f585f71ded 0x18a45cc8d831832) (w 0x1d043238451084a 0x18a630d89e70c4a 0x2b0e1f5893d169d 0x18c44cf824d1775)))))) (q (q (q (q (q (w 0x7cc0a48ac30b02 0x1d0430186471b06 0x17e44f386250c36 0x283c2594ac58c52) (w 0x78422982f1005e 0x38ac22883eb127a 0x360c31485f9158a 0x191c30d8dab0e82)) (q (w 0x2b52314c9e70c4a 0x16c41384ac59842 0x2c34175824d0c62 0x3bdc31f8d830012) (w 0x12ca599c59b0bee 0xbc617881f3090a 0x18fc77b8b330c5e 0xfac49e84250bee))) (q (q (w 0x2b142cd864708a2 0x12ce6c186250e82 0x372c5cc828d001d 0x16f42cd86471b06) (w 0x3bdc006862e9667 0x166c6c18b330c66 0x13d433480b28c5f 0x10942834b3388a2)) (q (w 0x2ccc0f9848d14d2 0xbac1a8863f01e6 0x17e431882e305da 0xf842c08c190c5e) (w 0x2b142cd86290966 0x17fc301861b0e82 0x360c4f386250c8e 0x35c46428bbe85db)))) (q (q (q (w 0xee436187050a6a 0x12ce1c1846708ae 0x309425989e11885 0x2c8431d850908d6) (w 0x18b4542831d09a2 0x28944e585f71462 0x21b2259c4670c8e 0x3632283c86b0b4a)) (q (w 0x18e4780861b8b4a 0xec409446258b36 0x341456a8a348c53 0x310c1d983bb04ee) (w 0x11ac612846308ce 0x1b1431489e10706 0x189422b85350e12 0xbb4283846b184a))) (q (q (w 0x1ccc3c6462593ce 0x2c82317c823101a 0x4a423381fd0b36 0x119c2e989ca944b) (w 0xbb43128a248ba7 0x3244318462593ce 0x7e44e585f70b06 0x9c2312c2ed0c4a)) (q (w 0x202a512c5b51a26 0x28943184ad59b02 0x17e425982eb073a 0x378456a44b383f6) (w 0x1a9408d899f144b 0x115c29a870908d2 0xd4419f82cf0a0e 0x12cc2e981e11de6))))) (q (q (q (q (w 0x7ec0ff85f9122a 0x11ac61284670c4a 0x332259c2ed13ce 0x32441ad40cd8a9e) (w 0xee475045d385d6 0xe84512867f0d7a 0x174c1ac86291ab2 0x174e175831d0706)) (q (w 0x14246ac859b0c75 0xd6416746258c52 0xbac61285d30c4a 0x1ea41d88dfa8ba7) (w 0x18342e98ee90f56 0x18962d98efc8ba7 0x118c2e98ac51632 0x18fc78282eb08d6))) (q (q (w 0x18ea2e9c509019a 0x3342e98603150a 0x12cc28489270a12 0x240a259c2ed13ce) (w 0x14241c181bd04ee 0x21a44a4874f1a0a 0x18c22e9c827124e 0x25da314c5831916)) (q (w 0x16d41398bc9145e 0x11ac2e98467127a 0xebc1ce863108ae 0x2dfc2e98e6f05d6) (w 0x18a422b846b0a56 0x18a64f086390c6e 0x6540c881091829 0x18c629580050d3e)))) (q (q (q (w 0x119c13885b31641 0x18a422b846b0ba6 0x8bc11b895c8e9f 0x3bc477982730c62) (w 0x2dfc32480cd127a 0x18a43a784670a56 0x18a622b846b0ba6 0x1892318c0cd0c7d)) (q (w 0x192430f863b0b36 0x14ac0668f0505d6 0x11ac2e986290c62 0x279c17684b308ae) (w 0xbb63018b6c819b 0x3aaa2e9c2871879 0x34425c461f8346 0x1a640ee46258992))) (q (q (w 0x94402a842b083e 0xdc41b68e9309de 0x1c8438f86610dee 0x9ca0eec1330b96) (w 0x68c51c441f9862 0x11a41dc88ab0857 0x34fa314c1a30d8a 0x39b41e446318682)) (q (w 0xe4c59786470c62 0xe5c754469983fe 0x22ae23585ba8e9f 0x211a481c29104e1) (w 0x16f44f3c4570a6a 0x2a1601c8088945f 0x2b1647f8ac919ad 0x55a56acaeb1a65)))))))) (q (q (q (q (q (q (q (w 0x6bc4234157832e 0x2cce3c483530ed6 0x1e9a1edc3db103d 0x6bc0d287891c12) (w 0xf2c1a6876b108e 0x2d3e0ab81970726 0xf341e783971665 0x37e45a787c90536)) (q (w 0xf6c0abc19702ae 0x33741cd8ed4872f 0x62c6db80e711fe 0x6ac3b587a70272) (w 0xe5c3c488470376 0x212c0ab8019103e 0x36ec3c44157832e 0x6f40d98e11103e))) (q (q (w 0x55e0ab8749108e 0x16f21cbc8a10779 0x8741c843db8af6 0xbac691439184a6) (w 0x30a425f8ab68e93 0x2b8c2f58eeb12de 0xa0c13848a182ae 0xd3c3554ab7848a)) (q (w 0x2bc27d848a8d57 0x37ac1be85e10fc2 0x10845ec44fb8576 0x2b8e232845108a6) (w 0x2bf2599cc5b161d 0x85413a4afd8a4e 0x2db64cc844e969f 0xba45af8d4113dd)))) (q (q (q (w 0x18625e4c24518d6 0x36bc6ea461983f6 0x191c7774bd98f92 0x9cc2d885b30ad2) (w 0x28bc2878846980b 0x15042274a2f82ae 0x30141358a2f0b5e 0x5443c48845084e)) (q (w 0xae46b28bd1158a 0xe742cc80070016 0x256a517c59b17b2 0x85447488ff054a) (w 0x16c41394ac58406 0x92c47f83f50ad6 0xe745178ac504ea 0x28be306859b17b2))) (q (q (w 0x178c2fd8ad90c25 0x9145ec839d0c7a 0x28bc36088ad1096 0x1af435086c30e0a) (w 0x2b160ab8327077a 0x2b661ce8a5f0c79 0x2b1456c8c5717b1 0x846e38851145e)) (q (w 0x1b0c38286bd0d42 0x1fc40ab8327077a 0x13446204a2f876e 0x53c2b18c04958b) (w 0x2c743d3852b157e 0x32c4299870908d2 0x5943348789108e 0xbbc08d8a030a12))))) (q (q (q (q (w 0x16641db8bd9133e 0xf24138876b158a 0x158e75d8399079a 0x28bc40f8dd70522) (w 0x371c42887f102ae 0x158a517c60d0042 0x21443f881571bae 0x9dc30680211b8e)) (q (w 0x159422a4563945e 0x301613986470fe3 0x15062a084490b79 0x15042b385af089d) (w 0x19a4602864904e6 0x13444cf82ef0c7e 0x214438e8bd9073a 0x2ff238ec0211b8e))) (q (q (w 0x16bc590827106ea 0x1664213844e8b5f 0x159c2bc85af0b76 0x2d74139820b0a82) (w 0x16be4c5884b0c92 0xae42fd80bf05e9 0x272c2cd8bd9073a 0x157c47f85bd0b72)) (q (w 0x9cc4c5884b042a 0x214430685af0e3a 0x28bc13b80211b8e 0x89c38740bf8ac6) (w 0x2fe05f83b68ac7 0xd4420484a909b1 0x1f242fc8a551536 0x15dc2e985671dd6)))) (q (q (q (w 0x31c1db86011942 0x214401080bf10aa 0x22c205fc53b1b8e 0x16ec2db82770ae2) (w 0x13e02786c08b5f 0x327422185b11ae5 0xf22387cb0d0bf2 0x1f241cc829d18de)) (q (w 0x1c766e388510042 0x371c42885d30041 0x14fc5e58c769163 0xaec2f98d651406) (w 0x31c1cc88b10e3a 0x8405f8dc710a2 0x6b463b853e8e3b 0x22c65e581f70576))) (q (q (w 0x9c41258c7d11fd 0x2f2c45887c91b5e 0x297247fc84b0c7e 0x36bc2f8884b0b32) (w 0x1f246d784610be6 0x2fc42588ff0be6 0x11866e388510042 0x23fe518889b1851)) (q (w 0x6b459384f318b1 0x19245e588ff0f92 0x11842ff85eb01aa 0x2fc6e388511096) (w 0x240445044618042 0x342447f831d108e 0x55c2ff85830c92 0x472279c81f1096)))))) (q (q (q (q (q (w 0x3660c0818301b2 0x55c29a850f04f5 0xfac1b987e08303 0xf6c2c282710a7a) (w 0x604423427b8b7a 0x212c323827b08ae 0x36bc1d18789017e 0x371c4288021073a)) (q (w 0x24e41dc86c30e0a 0x1c7440f81570706 0x2fc279851d00e6 0xe0c0108dc710a2) (w 0x279c2dd40738e3a 0x1c1403985090c72 0x13cc49c83b90d86 0x1c7440f80bf02ae))) (q (q (w 0x841ce8daf0706 0xee2039cdc710a2 0x215449c85b9009e 0x1cc2f185eb0c6a) (w 0xe0c1ce87c91b5e 0x21440ab802108c2 0x1c7440f80bf1b8e 0x846e388510ba6)) (q (w 0x13dc057848a8043 0xd344b1404f8946 0xe7c1cd8c3480e7 0x35843078c06817f) (w 0x1be435480dd1846 0x11ec37a83631252 0x191c21b84508303 0xd8e46b882084f7)))) (q (q (q (w 0x10de35e872714b5 0x272a230c7f91675 0x114c2d087ff0a2e 0x14a43fe87f908c2) (w 0x13ce0c3864888c3 0xf341e582351ba1 0x114c21f8c808b0b 0x61c27985cf0c7a)) (q (w 0x2bc43fc82bb0b0a 0xe641be8be9005e 0x325c6e28b7c89e7 0x13cc63382cb17c2) (w 0xb2e1cc837d0152 0x2f1c165806108a9 0xe64578837d0152 0x270a165c1c70c8e))) (q (q (w 0x13ce1258af90c0a 0x14fc68886371391 0x161632386050bfe 0x11843f98e810fe9) (w 0x6440cb816f0f02 0x9dc1df46398c8e 0x159437682730d8a 0x27243f98b1116c2)) (q (w 0x180465389b30c72 0x2ac2c288011746 0x1ef45f483830fda 0x65c1658021196a) (w 0x64406484f319ba 0xefe3238a8b12c2 0x13ce2da8cd10545 0x1616302853b0ad5))))) (q (q (q (q (w 0x18e63238b7703b1 0x6b237ac4c70a6d 0x1fe414681d90d96 0x1ffc45b87f48d97) (w 0x17fc40189b30d96 0x13cc2c287fb0c72 0x1d8c4b082cb12ba 0x191c0c8807f0e86)) (q (w 0x14dc4a08b608597 0xb2c4df44f3898e 0x32044dc827504ae 0x25844bb80e7005e) (w 0x32b2165c0050c8e 0x15ac2da863999a2 0x1ffc2d187fa8d97 0x143c08385348df3))) (q (q (w 0x35f421f8716820f 0x26fc10489e309ba 0x16544ae84f9000a 0x144df803108aa) (w 0x2c82104c6470596 0x334c3fc84f9887e 0x9d41ba82730c8e 0x140a78b110062)) (q (w 0x2d4a2cac2cb0412 0x1654777845104f6 0xfd4018827506ea 0x8240a78b1119a6) (w 0x82632380050596 0xb2e5dd856504e9 0x114416580611c75 0x2a922cac64708a6)))) (q (q (q (w 0x1e043fa8bc50a1e 0x344c3f98021037e 0x6445f580c9178e 0x2c02e8195048e) (w 0x101c16584471c76 0x115c32387f907da 0xb2e10483bf0b2a 0x7d44a784610431)) (q (w 0x9343de89bf084e 0xb2c22a843500c2 0x8241df85950c8e 0x109c230894e880f) (w 0x2f1471944618f7a 0x6fc23d87810fea 0x109460a81970fe6 0x118402f8b49032a))) (q (q (w 0x2eec30288010042 0xb2c22a8435080e 0xefc3f586470b2a 0xa3463e42098412) (w 0x94c16e89a68597 0x23c07f8225002a 0x23e0c18101077a 0xee413c827d0ca5)) (q (w 0x1d3c41642798776 0x67c0d587550f2a 0x24ea13ec86f0352 0x67439943bf8c12) (w 0x11861098666880f 0x16561ce83a11b81 0x194e09e81410db9 0x2d7a38ec4611189))))))) (q (q (q (q (q (q (w 0x9d23a7c26d06e6 0x7d43a78d5106e6 0x9b412f8d508e9f 0x180c3a78dc1048a) (w 0xacc2308a1f198e 0x21f468f471d8e3a 0x118438e82b30e9f 0x22861df86668e3b)) (q (w 0xd1c6e0471d8e3a 0x31b45af48b7867a 0x23e04783b891af 0x1d3e38e83070e9d) (w 0x12ec30b8a970ccd 0x1af436086e5115a 0x13247358277077a 0x68c44b80c910a2))) (q (q (w 0xc7469087770f6a 0x231438e83070612 0xbac45b871d060e 0xc263a7833b105a) (w 0xc2419f83491b81 0xc241228c868613 0x1652184c71d060a 0xdea2cac275040e)) (q (w 0x165638e85951682 0x199a3a7c1ab10dd 0x231632488b78c12 0x84c5c2853d1475) (w 0x199a47fc24b15fe 0x22dc1898d3b1c4a 0x14ec122887d04e6 0x165438e830911fe)))) (q (q (q (w 0x3a94410430988c2 0x12ec63c87a88b2b 0xc9c402471d96c6 0x16541b148b79036) (w 0x4cc40b43639016 0x3814411459590c2 0x1846300861091ff 0x17341be86370a01)) (q (w 0x399a2e6c6470b9e 0x170469b45cf8c06 0x24e62cd898c9203 0xa345e7493b83ea) (w 0x270e6998cfa934f 0x369a34cc33b0d31 0x2cbc1418245072a 0x279e4918d6093c7))) (q (q (w 0x296e0698a2f8976 0x7b252ecebf02fd 0x2c1c3084a8b870a 0xc9419387791132) (w 0x214a54bc881063a 0x4843cb4aa581ba 0x2cbe0e58c9495e3 0x44408a84171421)) (q (w 0x1fa61d187e8882f 0x1ea508c6e51599 0xfb4528407b82ca 0x22e0e8808a9677) (w 0x1cb2023c89b008d 0xa343334b53850e 0x14ec6e88e2516ef 0xacc1608d991a9e))))) (q (q (q (q (w 0xc1430189951c86 0x1eac0d188fe979f 0x1cea5ecce770ede 0x10ec472473b898e) (w 0x222e445881e8877 0x2722472cb0701e1 0x389c43749c98a52 0x2f3e6328bce97d7)) (q (w 0x336a5fec8a910d1 0x265630189950696 0xe644a486310e59 0x2e4a602c9e30566) (w 0xc4c4aa8699040e 0x33b234ccc050c8e 0x1a644aac54f0a9a 0x27bc1e0837a8d33))) (q (q (w 0xd0419d89e31386 0xd06602869912aa 0xba46a989630ccd 0x2e4a34cc63d09a2) (w 0x178c39549559982 0x37724e1c955063a 0x270c0cb8e79126e 0x27f44aa83431972)) (q (w 0x18f432085090d32 0x285234cc9490c62 0x191c3ee85d709e2 0x30d41e08b9289e3) (w 0x1f742938c5c8fbb 0xeac1d683a71322 0x26443ee46998d32 0x1f762a683ab074e)))) (q (q (q (w 0xa440f1840b1bdd 0x3c61a800d1a72 0x21824aac6470012 0xba46f249c38dd2) (w 0xc4c34c87dd12c6 0x1b7a4f1c33b0c8e 0x29c04f82f50c66 0x33f451e831503a6)) (q (w 0x27e3238b8d056a 0xcec4b1846113c5 0x1f742a6863112aa 0x166c33342b58d32) (w 0x1a6415a82d185a2 0x219406888a2856b 0x11a429585270f72 0xd0440d85330e12))) (q (q (w 0x14243bd8937032e 0x190465c82b510aa 0x33041a183ab05a2 0xd0e0bf87b885a3) (w 0x11860cb80c9030e 0x11a42308bf51ce5 0x225c3ac811f0e12 0x33e40cb8963051e)) (q (w 0x18c46938e390676 0x378a08fc2d1056a 0x354c73944619322 0x225c08f850913b2) (w 0x18c4693833b12c6 0x47e15a82d108c2 0x4ac3dc8a7d0f31 0xcec40d811f0266)))))) (q (q (q (q (q (w 0xd0423086311a4e 0x219208fc2b505a2 0x47e15a811f0a4e 0xf3a15ac2b71db5) (w 0xd1466042d1838e 0x341a318c11f08c3 0x107e20f827104ba 0x107a318c6311b39)) (q (w 0x18c414181fd03f6 0x26446b8441f88c2 0x215a230c41f074e 0x354a318c8a30a4e) (w 0x11844b18e59181e 0x107c4c88d710676 0xadc29d8e4488c3 0x191c1098d531d8e))) (q (q (w 0x35c40858e570676 0x18ce437841f1322 0x27e0c38ecd013d 0x9d44e9823d1df1) (w 0x18cc04f46998422 0x1a642308cf9078a 0x1a0435788570266 0x61c3d580c90c62)) (q (w 0x26446b8833b032e 0x27e1a0880d083e 0x35c404f829119f1 0x27e293841f1322) (w 0x35c404f828f19f1 0x35c204fc41f1322 0x61e20f89911c72 0xc545fa8dc51cb1)))) (q (q (q (w 0x35c419d8187013e 0x27e20f86471322 0x37141748a9f023d 0xcec04f8647062a) (w 0xd0608f809e830f 0xbb42fc810b1bfd 0xcec1e283410c8e 0x61e71c8cf9030e)) (q (w 0xd1460489911725 0x107c08f86470c1a 0x27ba04fc187013e 0x36b208fc22f133e) (w 0x2c520c3c33f0bde 0xcfc15b85ef0bba 0xd0606984ba8677 0x6b45e44345898e))) (q (q (w 0x9d4148828906fa 0x61466e89771902 0x262c64081e2883f 0xf9c238446184e6) (w 0x337420f89b907c6 0x14ac2308291078a 0x6420c2c1850392 0x64220fc52b186e)) (q (w 0x14ac0e4828f1a2e 0x1744be869e8bbb 0x173e32385ce8c63 0x13e644e84f908a1) (w 0x19a4533843917e5 0x30c4174837d09f2 0xe6455b8c6b04e6 0x173e2e7864889f3))))) (q (q (q (q (w 0x10d622a843508a5 0x64a319c5eb16f9 0x27c2e746998392 0x173e5e78318813f) (w 0x1a7e4f98259114d 0x47c36fcd3912ad 0xb043038a2104b2 0x7923eec2eb045e)) (q (w 0x2c9244ec687114e 0x181c18a831b0fba 0x146c57e47dd8582 0x255e0fd8c5692ab) (w 0x167a28dc51b16b1 0x190a4c8cbf312ae 0xe8456f49e38bf6 0xf842fb81e093e7))) (q (q (w 0x28f6262853293fb 0x173e30185cf0625 0x16f2533c6011941 0x3bc0ca4a9f8b06) (w 0xd242e74afd829e 0x229c0ca420d841a 0x227675e889c964b 0x27ba5acc54d1c61)) (q (w 0xe9c6fa46df8dbe 0x2f3e6e48dc29793 0xf1a35cc4730d71 0x2bd214dc29b06a6) (w 0x14a45b34af58746 0x2fce0758d8a96cf 0x332602c5eb1df5 0x74414d4c09818e)))) (q (q (q (w 0x2536293894c8537 0x36aa607c247177d 0x17fc19d4c378a4e 0x27f61f489fc8677) (w 0x3b1a556c5271559 0x180c65d4c578c06 0x13ee32384fa98b7 0x2c82023cd05008d)) (q (w 0x14a47384b219292 0x268e32389a298bb 0x158a632c6471d81 0xddc5a045638a8a) (w 0xbc617982f09683 0x3b52179c3d51d9d 0x17fc2c34c678296 0x104e0fa84128b0f))) (q (q (w 0x2c7a599c3a11665 0x17fc3554b1f8886 0x8e30680228d57 0x18c2031c52700c5) (w 0x14a45614631800a 0x104e14284129587 0x1c3a599c1fb1665 0x182439f470f86a2)) (q (w 0xd4c1a680088e7f 0x17842e685de98db 0x178607381948b9b 0x109a63bc57f0a79) (w 0x275425c4c858872 0xfe40278c72990f 0xfe61cc837d1406 0x34e2639c4c50e55))))))))) (q (q (q (q (q (q (q (q (w 0x35d2645c3a1073a 0x115c3524c9582a6 0x275e4eb879e992f 0x1bee3d186fb0f55) (w 0xe42650cc8b0c7d 0x4ac3c6439185a6 0x2dce1d38b729947 0x2ce61cc89491671)) (q (w 0x1b5e00588e50dad 0x1dba472ce7d1019 0x1cb2653ce0b1c9e 0x73449a4cb193b2) (w 0x336e1d18b649977 0x9d2116c22d1521 0x1ed2548c9bf048e 0x5dc6e1427d84fa))) (q (q (w 0x3adc4184ced832e 0x275e4eb87b899f3 0x225a45bc8b70fd5 0x33ee3ff882d064e) (w 0x2a7267ec1971269 0x31f2133c0d504ce 0x8e42db4a9d8516 0x33641394d078b76)) (q (w 0x2f2c6fe4cd983ea 0x2f2e15d82ef05d6 0x26fa359c5f30d65 0xbbc7724d11842a) (w 0x2d4e1468b529a43 0x348e6c48bad0335 0x34ce0a681490f89 0x34fe2f08bc10f89)))) (q (q (q (w 0x35064df82151d41 0x209c5ef814f1a66 0x33ba6a9c3e10a56 0x1c0429b8ea108ae) (w 0x207c2638acd0dca 0x354c23984850f8a 0x354e4118767032e 0x14ac22889b9141d)) (q (w 0x13d45da81d8941f 0x26fc55f807f087e 0x25844bb802f1902 0x283e60887c5141e) (w 0x1a5e27e8697137d 0x30443e28a0f029e 0x37240ec4a0f8a56 0x34fc4dc8c8100fe))) (q (q (w 0x2ed629589610146 0x2ed65da814f1a81 0x20b26a0c02d137d 0x3a842d083f113ea) (w 0x1fb46a98a3707d6 0x28c69f80ed1056 0x209c5da8d330f8a 0x34fc50749f58a56)) (q (w 0x27d2507c9f50a56 0x53c699814d0d2e 0x34a450746978a56 0x350234bc8270d2e) (w 0x64c0a78d33029a 0x1a5e29586970322 0x27d618089230979 0x28a507ce8f1059))))) (q (q (q (q (w 0x1ec2085c9610216 0x33da5dac7fb01ba 0x5a267bc28f069e 0x5a60d481ab185a) (w 0x2dd6254889b16e9 0x6600c809f0041 0x1e3441181b10e99 0xa3454f41b19712)) (q (w 0x2bc05688f6953f 0x276454985da9713 0x1f8448b4a938be6 0x1cb40048d39001e) (w 0x126248bca93001a 0x9540b1449987fe 0x1b4c336865b016e 0xa2c61f40b787ba))) (q (q (w 0xe8c0cc4163850a 0x36945ec41998732 0x2220ccc1970332 0x229c5e181131136) (w 0x44e1d187af0176 0xec0b18dc318fe 0x6646ed81970332 0xa6a12ac1f502c6)) (q (w 0x7dc12a4a938732 0x30b670587aa84ab 0xf341c98395187d 0x6646e1828f1526) (w 0xa4c4bc4393832e 0x2a1408980f8872b 0x11b401e8b2f0cb2 0x1ebc29086e1008e)))) (q (q (q (w 0x11b454241138182 0x2b2c5e185fb0d76 0x3041ca89790226 0x44e6d8870d0f5e) (w 0x1aec1cac0391651 0x44c0b18c3f1ad6 0x9541c98db10e1a 0x27b2089c1970332)) (q (w 0x11ec39b4199920e 0xe4e002895c84ab 0x241e40b85a11029 0x20ac3fe89cd1125) (w 0x16be19385ae939b 0xa8a549c39d1be9 0x2f0e0fc81fd1b06 0x202c0918d7f0f05))) (q (q (w 0x24ac31245e98bd2 0x2b06560817e9257 0x10da518c5eb1461 0x2a544f644378992) (w 0x197434086af1ac2 0xc944104a958d06 0x33fc3f94c7f8eda 0x34ce10785ce99ff)) (q (w 0x34fe3da819d0f29 0x14ca6a9c0dd1005 0xeec1dc85350932 0x19fc33c86bd0e02) (w 0x19426acc3890d02 0x12403b80970036 0x5842758aa30a6a 0x232433d86f70e0a)))))) (q (q (q (q (q (w 0x35645128bd70192 0xe2409584df0c8e 0x210c43288730a1e 0x27c41888830fce) (w 0x12629387991036 0x1244018a8d0031 0x1263cc881b0242 0x11ec5b0896b1705)) (q (w 0x25e6b48aba80ef 0x1b943508b3d0971 0xfac4e58efe8cf7 0x368c1758e1e92d7) (w 0xbae06a89531462 0x1d9a13fc52104fd 0x2aee3ad876f036a 0x2e0e3fa891d0f55))) (q (q (w 0x9d45dd80310725 0x100c24e43938a56 0x236c0718b8e97af 0x29c653881911a8e) (w 0xbaa5c7c33d1885 0x4d43e242eb84ce 0x604749418f831e 0xe46f34d5988f6)) (q (w 0x35ce073818c9ad3 0x35d641685a11055 0x8441398d7b8526 0x35fe04f87c5013e) (w 0x1f126c0c5a11059 0x37426c1c09f1a1e 0x18245a84d8b867a 0x366629d8ea116a3)))) (q (q (q (w 0xf940eb4da3813e 0x128c2538bcb0c8a 0x311c2958d1f0916 0x252c6a482c11a8a) (w 0x9d4122809f0c0e 0x8446a4816b0422 0x27c4138da302d7 0x149c4a58d9883af)) (q (w 0x1f146bf8d8303ae 0x16943b941d7813e 0x19fc2158bcb8eea 0x1cf41de8ca50d7a) (w 0x267c19e811b028a 0x9cc13b831d1a3e 0x22345c3886a8e7b 0x2e1c4364d498ee6))) (q (q (w 0x35242d288930eea 0x26e422b86db1966 0x9dc159831101d6 0x252c29d8b5104e6) (w 0x35425c3c2110b9e 0x3492188c31106e6 0x9d41228b8716ee 0x252c29d8b5104e6)) (q (w 0x84457e873d0422 0x149c4a5853b16a2 0x21d42d288788e7b 0x149c4a5853b16a2) (w 0x2bf439e83b695fb 0x149c4a5853b16a2 0xacc1b2473d83ae 0x2e1e4938cb095fb))))) (q (q (q (q (w 0x14ec6a4cb510ccd 0x84422585271296 0x1cf600380050e7a 0x27c0cb8e3d1849) (w 0xf7c20883f29aa3 0x131425a43f3800a 0x9cc1228cd49aff 0x335604f821104ea)) (q (w 0xa8c01781f70621 0x9cc2e7824512ba 0x1404f821104ea 0xc4666a873d1296) (w 0x21344468b4b10d5 0x2c841ce812899ab 0x1147774129887e 0x2b3c04f81291786))) (q (q (w 0xa3413a82451832 0xc4439e821104e6 0x313469d404596fe 0x265410686470636) (w 0x347a094c211008a 0x4a401685cf067e 0x9141514129932a 0x27c108827504e6)) (q (w 0x2122094c20d0252 0x2d041b986670a0a 0x1af2106c9d30566 0x392472683b71aae) (w 0xc7418283bd1b72 0x191c00380c9041a 0x83665c853d04ee 0x27146638afd0635)))) (q (q (q (w 0x191c002809f041a 0x2522106c21104e6 0x3ac623809706e6 0x8361228647041a) (w 0x2d442a5816b0a75 0x84413a820d042e 0x1400381d70252 0x1146a886470e7a)) (q (w 0xc6c11d8d3a808b 0x21c2094c54b0632 0x1ee20b5c7b714c2 0x2264432877b1a86) (w 0x68c3dc420d90aa 0x1d3c3da43058ef6 0xc661f9858c8623 0xc643338609042d))) (q (q (w 0x1cf410889b70896 0x358c6a44217808a 0x8444d0844b0b9e 0x26fc022c045042e) (w 0x388a108c211000a 0x146874217897e 0x2bc05587dc8633 0xb043038a3b1b72)) (q (w 0xc6e0028e86815f 0x284a1f9ca8d0ef9 0x8ec205473d83ee 0x8c10c474f8ad2) (w 0x15b23eec0290462 0x4dc0c644198832 0x319c1258b9e9093 0x34e460e499599ba))))))) (q (q (q (q (q (q (w 0xea400749c59a7a 0x386443543a5874a 0x284e125897c93a7 0x8251dc2b71b71) (w 0x2b541e64afd81a6 0x2d063028d0295ab 0x1b425a8c1470da1 0x51455a4b9f87ea)) (q (w 0x2ad603c8100828b 0x26764ce84c51131 0x214a065ced70195 0x34640654bc3898a) (w 0x291a065c1bf11b6 0x291e05489db02de 0x27243688e2b0a31 0x19224e4c881148e))) (q (q (w 0xfd4523c5b50b0a 0x2e143688ec908c2 0x1fa2230c9c91822 0x118458883f517d2) (w 0x224472485a1112a 0x2c42230c1390146 0x11840ec47e9829e 0x26e4139818500fe)) (q (w 0xbc01687e90322 0x2fe20c2ced7000e 0x2b7a3f4c2730896 0x7644d089c99aca) (w 0x22543f4820b12b2 0x22442308e490b42 0x51c0518ed717d2 0x26520c2c1850da2)))) (q (q (q (w 0x6140a580051102 0x39244be80f8830b 0x614125800b000a 0x11861dd882e830b) (w 0x2d3c3688be91349 0xa3413949959c92 0x27244d2c20b1343 0x224472485a1112a)) (q (w 0x29c5f48995048a 0x22520c2c1850da2 0x16844dc856b0b6a 0xbc448853b1c92) (w 0x6144cacc81005a 0x272619582fe830b 0x2b7c2d089a51129 0x2b7a5fcc2451122))) (q (q (w 0x168444a89a5050e 0x38742294c119122 0x9dc1488460988f 0xd06264834088c3) (w 0x22624f9c39d13e5 0x200454b83271d86 0x2a940bf4c6788fe 0x39242af8b5c998f)) (q (w 0x3922687c5bd04e6 0x14da633c3b918ce 0x14ac62384571786 0x392466382730f6e) (w 0x27c40087050cbe 0x20bc06388991a87 0x1af4230887118ce 0x319e1b786b50d5a))))) (q (q (q (q (w 0x20047168cc70f6d 0x9cc72482130ac2 0x2f0c44c45618b7a 0x14dc5e1c4bf1812) (w 0x21c42b084571a93 0x214a6a8c65f0e0a 0x32c3bc8d5781a6 0x2a5c3db82ff0a56)) (q (w 0x80c1098801198e 0x1584724846304e6 0x115c6a488709b07 0x1b842fd863e9a93) (w 0x8cc2bc8adf07d6 0x9cc724859b0b32 0x1c046a485bb0b7a 0x35443538d830cfe))) (q (q (w 0x8ce1c18881130a 0x434698865d1369 0x158469b82030d06 0x200406385bd04e6) (w 0x4364b1831d013e 0x80c3bc8d5705fd 0x331c3db8273038e 0xc7404f8801079a)) (q (w 0x21c46a186a712c6 0x35222b0c0c71132 0x4342b0867f0e02 0x4361c18233105e) (w 0x119c4e586e113c5 0xa1c56f88810b66 0x16bc4004233851a 0x17e41748d551132)))) (q (q (q (w 0x190c72485e305de 0x1b844fc8e4885d3 0xa44417888105d2 0xba6146828715be) (w 0x21c41f683450ef1 0x1edc2958e2d0196 0x1af433f86e5198e 0x20044298a97077a)) (q (w 0x166429d8e4911e6 0x261411982e90b62 0x43413b8291105e 0x4361b38c670706) (w 0xc7454b8d551001 0x158659085ba85d3 0x168444845af95d2 0x190e08685fb912a))) (q (q (w 0x26d61a586030629 0x3482082c3470209 0x2bc440c49e38a12 0x3b424fcc39d075e) (w 0x97c1bf88190266 0x206254bc11b04ae 0x149c4318133187a 0xae43684a97952e)) (q (w 0xdf47248bf918f6 0x3922578c98b06fe 0xe6c1388bf997f2 0x48c3cb811b15e2) (w 0x2bc676881331032 0x1de4400810517e9 0x41606480d101ba 0xdfc29d826b0ad1)))))) (q (q (q (q (q (w 0x2e7c2b74c678c8e 0x2be413582b90a76 0xe6c58b837f06fa 0x48c09987971032) (w 0x3b44578811b0c8e 0x2bc454b828d15be 0xb6a54bce490bf6 0x2984285850d07f6)) (q (w 0x15c42628a3d125a 0x210452685bd1132 0x2a0c3cb4af182d2 0xba42878cbf105e) (w 0x115c23186a502d6 0x1c0418082a515e2 0x19fc18e88ad0cba 0x37454689250d06))) (q (q (w 0x80c10988951002 0x5a444882730b42 0x149c438886310a6 0x5a67248a9702fa) (w 0x131444c83510c21 0x288a0b5c4bf197e 0x159c23085330b62 0x19fc1f686bd0e02)) (q (w 0x4140b5817f125a 0x69c29d887110a6 0xa343ab882f15be 0x191c14382930522) (w 0x17ec0b48e49152e 0xba617183be82d3 0x1eda168c29105a1 0x25720b4c1690a56)))) (q (q (q (w 0x2672230c45500c2 0x114a2fdc5510c02 0x1b4244cc27319ea 0x218c324894d129e) (w 0x5ac56d8b9b0a12 0xa444178853130a 0x16846088b4f112a 0x5a40ad88911c92)) (q (w 0x247a4a6c36704ee 0x80c400882f1aae 0x225413a897d0522 0x9c4488e490b42) (w 0x26163bc827702d2 0x8f44a687970196 0x190e0b480270c86 0x53c0a38b9f12b9))) (q (q (w 0x6144af8e4912c2 0x2b3c60a494d82d2 0x5a409587970196 0x2064321811b12c2) (w 0x2afa4afce49129a 0x3b2421284571676 0x214c0b5895f10c6 0x392460880270da2)) (q (w 0x32444885a1112a 0x190c08d8961132a 0x257e0b4894d1032 0x2c07189bd1309) (w 0x190c08d896112be 0x3d2321c94d1032 0x343c48884671586 0x46c095896110c6))))) (q (q (q (q (w 0x5a40138881021a 0x24463cb8271047a 0x6144c58b5112c1 0x22642de494d82d2) (w 0x1a9c3828d491133 0x70c417832505fe 0x244408d80a315fa 0x20044a68819021a)) (q (w 0x168463d8213112a 0x9cc10188911c92 0x5a40138271047a 0x2582417c7790c86) (w 0x2572488c169030a 0x51c36882730062 0x5a44c58911029e 0x8f408649118c86))) (q (q (w 0x22442d08271112a 0x20643218169004e 0x257e08d894d9222 0x218c4c2c06117d9) (w 0x9c44b0812b1dae 0x244440c895f129a 0x190c41780cb0f2e 0x3e2065c1691102)) (q (w 0x31ec00582730426 0x15e423385be8c87 0x4cc0bc88630a32 0x43412c825d04b6) (w 0x9c4408819049a 0x359212dc23d02d2 0x96c2dfcbf90572 0x225406587b70176)))) (q (q (q (w 0x31ec36888910b42 0x16fc368425b9c92 0x4322dfce4918f6 0x1e5c2df88190242) (w 0x1edc0b4802704b6 0x22442d088950196 0x5ac528410d847a 0x200442983ed154a)) (q (w 0x2834109845708aa 0x2c1398be700c2 0x5a40138881021a 0x225472480cb0f6e) (w 0x214a086c8910b42 0x18422b84551cd2 0x32c3db816917ce 0xc26f8b8a84b7))) (q (q (w 0x308c00f806f08c2 0x11a437288010306 0xfb4384870114ee 0x150c29b84910eae) (w 0x1f8c22b89cb08d6 0x5a401388811082 0x168444a8e490a76 0x32c3db80d11122)) (q (w 0x5a462382728b7f 0x392444885a1112a 0x1b440468cbf0b7e 0x392463d877904b6) (w 0x1922086c10d10a6 0x434138425b82d2 0xfec5788aaa821b 0x12ec24a8457085e)))))))) (q (q (q (q (q (q (q (w 0x17ec61185370a66 0x22442d0889504b6 0x19fc45689290e02 0x200466380dd0d06) (w 0x29c0568853077e 0x210463d86d1011a 0x1edc0b4802710fe 0x43468b811b0196)) (q (w 0x7dc4f9410d9c92 0x96e0868e491822 0x1b441fa8a471335 0x9ac12d837d0572) (w 0x267c5fa8af91742 0x22540868e491822 0x5a40c288910b42 0x16845e18894830b))) (q (q (w 0x2d3429b425b9122 0x19fc49487010976 0x46c0c245bf8d06 0x214c08285bf02fe) (w 0x1edc0b4802704b6 0x392460881fb0196 0x2f6c2294185821a 0x218c4fc8233158e)) (q (w 0x2994451811b0f2e 0x9c44085bf02fe 0x5ac0c2881902d2 0x41444885a1112a) (w 0x1edc0868c1103f6 0x9e4298e490196 0x4a2065c23916a9 0x182410988f31a96)))) (q (q (q (w 0x9e0138870820b 0xbdc30685a111e9 0x27c29d882b0aa2 0x4cc262892c821b) (w 0x20843d18823184a 0x16d40318abd103e 0x20c420580638526 0x18458180c9021a)) (q (w 0x9cc4df800b00b2 0x84c3048805185e 0x14ec53b83ed11e6 0x38946404169813e) (w 0xddc69d812919ba 0x209c0b4824506e6 0x14ec47982130c12 0x24140f94129813e))) (q (q (w 0x5a604f824b188a 0x9340f880e51431 0x184031416b813e 0x1d3c0b5827300b2) (w 0x201406488f31062 0x3554017855702d2 0x29dc1f68129077e 0x27c30482130a76)) (q (w 0x2d4a031c97d021a 0x4366aa847f056e 0x2af455f81971a01 0x3c4264852b0322) (w 0x140648767103e 0x4a6030805d0016 0x347c4cf80a703ad 0x209c4df8aff143e))))) (q (q (q (q (w 0x8d45c74169813e 0x4346c0416b813e 0x20ac41380f102d6 0x2c002827304ae) (w 0x25f4109806302d2 0x3a4094416b813e 0x84c031816902d6 0x3432094c09f12fa)) (q (w 0x18c30483bf045a 0x27c109827312fa 0x310c0c382a282d7 0x14146c04185813e) (w 0x5ac0948831030a 0x18c4158169000a 0x84c139897d04ae 0x27c6bd4129813e))) (q (q (w 0x4a610982730252 0x363a0b4cccf0b79 0x35043b0416b8526 0x6440c980a70272) (w 0x229a0c2c52b1a32 0x14344a241d78736 0x61455d422d8a16 0x65c3b78e07076a)) (q (w 0x8ce0638776830b 0x31c44bf80510ee1 0xd844d28b5e80a3 0x16843ba425b9666) (w 0x10e02180848aaf 0xddc59c85f307f1 0xe644a4811f045e 0xf2455b827104e6)))) (q (q (q (w 0x37cc59c40858732 0x21414882890506 0xe6463540858732 0x252427c411f8522) (w 0x102c33343f98732 0x14ec13583f90c8e 0x2ce408f8a5f0bf2 0x47e04282910512)) (q (w 0x74c6498b450085 0x34840b28b371a5e 0x149c6378b39133e 0xf2447c83cd0a56) (w 0x1fc413940438732 0x267c1778a030cd2 0x10c324860b04b6 0x235c12588f9158a))) (q (q (w 0xf2404f8ca9161e 0x10e1cc8085023e 0x214021824512ad 0x18042b44043813e) (w 0x1ddc06987fe810b 0x96e2958698823f 0x21921ccc67b0e01 0x12f423d876d0992)) (q (w 0x34c69643f98976 0x233c4e144c98ede 0x19c208fc86f023e 0x2bbc01344f98d42) (w 0x17ee2a78ce48ad3 0x5fa334c52717bd 0x17cc0134699952a 0x1b462e08c408be7)))))) (q (q (q (q (q (w 0xdb2319c633004d 0x9a153c38b054e 0x1684449438b91ee 0x21ca3abc8970e9f) (w 0x31923b0c799033e 0x1de65e8888513c2 0x8c425f81171971 0x200c10c8a3318a6)) (q (w 0x1c2a882750ef2 0x2da08bc85510e6 0xee421682d90446 0x5840af84ed0776) (w 0x19e44b486bd1062 0x1304340867f0086 0x28cc54684c70986 0x45c44683bf1006))) (q (q (w 0x46c3f388831086 0x28405680a7011a 0x21540a387b90ec2 0x21cc2878bd10706) (w 0x544432813d0f32 0x2b042878872816f 0x200c06e856908f6 0x4ec44683bf10aa)) (q (w 0x1e644328761016e 0x51c09e81510f72 0x2de08d80a7015a 0x11ec04e838f0ca9) (w 0x12f41dd8323063e 0x24a435e88310602 0x1a0c33f80430cba 0xfb406e8a8d124a)))) (q (q (q (w 0x9d422a88030406 0x21543b088650f32 0x54c0a0805f0c62 0x2d3c74f86ff0f72) (w 0xd9c08d87e71106 0x145402fc27104ee 0x38fc1dd8830813b 0xc04152837b0706)) (q (w 0x1a0c33f865d0d7a 0x27841ce8d26822f 0x5064be85148277 0x145209dc13b06fd) (w 0x45c1a1415f969e 0x57c5dd41178a56 0x200c101811700be 0x9c413b811b0282))) (q (q (w 0x17e13a813b016e 0x2f445d089df1a4d 0x4ea05bc9e5016e 0x354c42a411793ca) (w 0x17c04e80c91346 0x97c693839b0ec2 0x2dc13889e5110a 0x17c06e8854813b)) (q (w 0xa3c3ac405f93ca 0x1dec18281a11062 0x1bfc01680290222 0x17c0cb87610e1a) (w 0x34ec17182e71006 0x9c44f288851a4e 0x2741bd827502fa 0x3612014c0b7022e))))) (q (q (q (q (w 0x69c02f88030d0e 0xa1413188310eb2 0x2741bd8029156e 0x21ca014c11704e2) (w 0x107422b8197020e 0x115422988651876 0x9d401680310f32 0x3a7c09c852b029e)) (q (w 0x45c08d80290f72 0x2f4c75689c48053 0x2762ff8d9280bf 0x20c43b38d1b00bd) (w 0x12fc26284c708ae 0x48c06e8a330d4a 0x4a441088af0fda 0x16847508527105a))) (q (q (w 0x1e8c3238dc31056 0x208c40f88270f0a 0x18f41318c3c816f 0x329a083cd391916) (w 0x5f40cb88ff126a 0x45e0c287668223 0x1440d28ccd1989 0x382c6c48cfd18e2)) (q (w 0xadc0b14051832e 0x58a09dcd5508fe 0x506142828b081a 0x57e14582851a49) (w 0x15a0b1cd690431 0xe6c69c40578186 0x69e30380268343 0x9a111c5ff004d)))) (q (q (q (w 0xaec0134231856e 0xaee15e8026856f 0x9a15ec5ef004d 0x176401342d98bea) (w 0xd0e2eb8026860b 0x9a1c7c5db004d 0x17042fe440d8bbe 0x13b64738026885b)) (q (w 0x9a29dc5c10a75 0x175401345d18ba2 0x175e2f580268bab 0x9a2ecc5f1004d) (w 0x170424444838906 0x12362e0848c8913 0x9a247c5c1091d 0x18140134487890e))) (q (q (w 0x177e2e0860a8bb7 0xb22160c2c1004d 0x17b401342c98b82 0xb1616280268bd7) (w 0x27c2161c2c3004d 0x252c01345ed8b82 0x17c655080268bdf 0x9a2fac5c115ad)) (q (w 0x1f8401345fd91d6 0x181655880268bff 0x9a303ca15004d 0x2ecc013460b962a) (w 0x1d8658480268eb3 0x9a3bcc5c11605 0x306c01340f781ee 0x1ede2e08af88f2f))))))) (q (q (q (q (w 0x9a3f0cbb9004d 0x1a1c01347e392ce 0x1fc657f80268d0f 0x9a400cc69004d) (w 0x17045af45758aea 0x209e6a280269033 0x9a417cd09004d 0x3540134841964e)) (q (w 0x214e4a9802681ab 0x9a431cdb9004d 0x37d401342018402 0x21fe2e08e3490e3) (w 0x9a440c5c11bad 0x161c01348919bbe 0x225668580268b0f 0x146a327c5c10c9d))) (q (q (w 0x1704617451b8b82 0x22be2e08aac914f 0x9a070c0e1004d 0x3a7401348d796ca) (w 0x6b60d6802691cf 0x9a475cead004d 0x37a401348f59442 0x23e6514802691ef)) (q (w 0x9a47fcc05004d 0x25bc013453f8a7e 0x24465968026920b 0x9a4a5c5c117c1) (w 0x1aac01344fb89f6 0x22c645880268d57 0x9a4a6c5c11321 0x13c40134187830e)))) (q (q (q (w 0x1b7e36f802689e3 0x9a4a9ca87004d 0x17044aa489d913a 0x17362e6802692ab) (w 0x255a19dc33b004d 0x99c01349578b82 0x257e5c4802684cf 0x9a4b3ca93004d)) (q (w 0x387c013496f99b6 0x26465b980269317 0x9a359c6b3004d 0x245c01349959462) (w 0x9fe13f8026922f 0x8324ceca3b004d 0x2d04013420d8b82 0xbae17580269347))) (q (q (w 0x319a057c0af004d 0x170403149c38b82 0x436086802680c7 0x9a264c5c10991) (w 0x17c01345c19792 0x27604e802680bf 0x9a15ac2b5004d 0x4ec01340b7816e)) (q (w 0x4ee57d8746804f 0x191c17785fb0625 0x205a3a3c1fb03ee 0x398c43948d591aa) (w 0x324f8c79913bf 0x4f9c28b050a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,1523798),(16,1491030),(17,8486502173637977514081),(19,69822255308809562913390622),(20,136351992594552),(21,11843327642267988451354),(33,1581243),(34,12550856839),(35,132505983983792),(36,708176664100139236426242064415),(39,14832787611),(40,9187347830307059146785),(41,156547503123621811077211596800598703620128),(43,4462657536922256616090412386558096),(47,5050929130654898397141053784522866),(49,127005874872384),(57,1085473625686319257),(59,284754017687192385712879280150),(61,8154397715624180719752),(64,37887480728195765903539943364824760456),(66,1121523866068074662),(69,62871263855890825760309384),(71,239478555724302879372056982676053456799775627191435274),(73,213862125977699),(74,33853797224871842992676870),(75,68916999808164484594475158),(76,282270278373146871828672757766),(78,1121515066619011186),(79,1581239),(81,10738720922),(87,1017933375104016498),(91,8228112634874803667008),(95,8412566580757278294173),(98,14564114486),(99,16712081601),(101,1108012515215155369),(102,136905372664000),(106,136903963148402),(108,8296213649545309759541139105619982),(112,1108009763550158962),(118,100615985512595),(121,100066162573463),(123,1121520564580032626),(126,58654213782778251633642296189116481565),(129,120958897037493),(130,8523413678386218139798),(131,1099003116198985896),(133,119307683184793),(134,8892371100398601560178),(135,14698463371),(136,779206302714044447),(137,842260001467932702),(139,105563317084184),(142,123615100178952994481725446),(143,39881261889498400266438196853694193696),(146,11806461178465904492561),(148,15503646784),(157,9150449851753615007760),(160,58035080966592741019230241),(162,986394433817034909),(171,704545),(175,125356406612113),(177,4665489053949179132450127045886097),(180,132505111232681),(181,16175136913),(185,66496823744058005491163275),(192,859166961513258265664530341919),(194,83567246057496),(195,9187564043223428407410),(199,4503170349348655976490071806230592),(204,12802558334100885135386),(205,86871888756769),(208,8375673092609590755485),(211,16577388658),(214,8412562077157113938034),(216,105563586428961),(219,105563317993505),(224,999886538987937931),(235,842272646657925267),(238,284758249185828961997027688479),(240,1099003668102447292),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,87971601784967),(246,14905419600110310195234),(247,92918531571846),(248,95117554827398),(249,99515601338502),(256,73752813929218680074698866),(258,1324114368224616454),(260,135801901146166),(262,846825948315508283489259511896),(264,1499271),(267,537300737024868226915453100054),(268,1035927981128999046),(269,1860004240370647062),(273,16712130674),(276,931039717331005828323848421448),(278,117269494288334069109948482),(280,100617462112370),(281,1121502420288798744),(283,1112498521582665895),(289,13282160193960348811304),(292,8412557569709195894923),(294,102266125508746),(298,36574286205931623916429337),(301,106113543618705),(304,56826044448500371395133588),(306,544755278406032920444406988938),(307,136903963025522),(311,130872492159033435205402646),(316,7870367244415686452791706793541649),(317,9113727521837480018120),(318,1080966725510234145),(319,117110606110834),(333,869298093518168209),(335,132504641413265),(339,11585073224685896048666),(340,869291496448450713),(343,11289920813158069854226),(344,11289920815357093109778),(346,8228072115122340020338),(347,102816485367922),(349,99517816004722),(350,136905640812658),(352,102816619585650),(353,100617327632498),(354,102816350888050),(355,837769598330101906),(356,837769598330101875),(357,16174620807),(358,9187519002829309534377),(359,100066162573335),(360,1085473625417703577),(364,134704470073458),(365,7626485626920758319577906935300162),(372,1040433231030558870),(373,1121531561911189618),(374,136903694672053),(376,544759813944144032382082695302),(377,2028471242300489109506482273075206),(380,328052308252839988871399135960322678136854),(386,1108019663919792242),(388,131953946189936),(390,1441245343609454624),(391,981890282486972449),(392,1080950779504238625),(396,12483747975),(397,126456388042891),(400,123617129618052973334986786),(404,102815008792721),(406,11806208973589042167833),(408,1012665177679264893948108488729),(412,2434136759790973803798492227059736),(413,9187496482082192269426),(416,12618117929805699014681),(417,1108019663920054386),(418,12618009843414642122777),(431,1116998273120780440),(433,792347518684199853932508037176),(444,68915671624569631903293579),(453,136903291977842),(455,1108019662846050418),(456,247606446115877201146695401500),(457,1035947773277847711),(458,53199119357155449502834823),(459,19647110820264355939172374),(460,874021033058849703535061688342),(466,8412584596254762442899),(475,1884246),(479,127005875388566),(493,1085494517749383337),(494,14794739153262386675778),(503,103375185313602399407587400),(505,708149460796888289498378764314),(508,846825948315481241548315213846),(515,11806208973589243486237),(517,74962477695182193261084838),(518,1099002567986659442),(521,779210706667053190),(522,9187586568370941001880),(523,564567458592767445992035500180),(524,9076838526293229486217),(525,1085494518286459016),(527,10738720915),(533,10551929459065653248025),(534,1117027411990839411),(537,124523344331401877609070604),(538,14899847366),(539,1020135437826175645975857856537),(541,111611974221965),(542,132505983885488),(543,15906513073),(544,53199082463666751790989448),(549,16174596241),(557,1067467472507240593),(558,8892357585753777610928),(560,122060422037675),(562,125358554357905),(564,3547423),(566,1085492868750647441),(567,1085497268072161425),(572,1085462628690796689),(575,15503646896),(576,12470512453668838203410),(577,120410819158130),(579,120410684416114),(580,119860996235379),(582,116562393710707),(583,119860928594035),(585,40877493286866794838342464823359701023),(588,25942769225122153660669548427196984680334556897306),(590,16617236399593237087901235419493253126),(601,1121528812863488158),(612,846816878936697270468338180151),(613,7674750854956036858001),(616,15839207605),(621,16644776088),(622,819754099772031030),(624,12654903332112488210463),(628,240188176272891670371462545434),(630,842271545871089778),(632,1099002568859426930),(633,284755528844462396549617623062),(636,2547993),(637,1017936123883069554),(639,1108013067185963177),(642,16174735529),(643,1884256),(648,123314123386407213708361757),(650,16644882552),(652,1026942225773822109),(653,1117025213437550707),(654,134156593627341),(669,1859699),(670,1884387),(671,1117026862100791410),(672,9150670550679036493991),(673,3579060207452397232153),(675,206716307021912),(683,10201473048),(686,1112509519048122522),(688,1085497265991680176),(689,277330306866150144393750085666),(692,15503966322),(697,7852499005),(698,1108009765295243378),(706,1112516666813104294),(707,9187496463389554835570),(708,1080992019110232232),(709,1117020816129196200),(710,1117024664621220008),(712,13651113095330942828587),(714,8855419042361449373723),(718,13758734493),(719,131957301805228),(725,36574175444400737622622240),(727,132506990379184),(735,86748618348615918531379222),(736,131954348826738),(739,1085494518957400233),(740,13651113095329869389874),(742,68312389427989571186147442),(743,1121499123901980838),(744,134705409581170),(745,16174768301),(746,124808731189362),(747,16712114290),(748,16443416690),(749,16577781874),(750,106113543577739),(751,1117028512710443123),(752,999886538786676871),(756,8043618172539943247899),(757,136905641074802),(758,134704335569011),(759,14899667058),(760,1121511768218574962),(761,16443154546),(762,1117022464725647475),(765,134702188298408),(766,9187564043225643262066),(767,1108009767442727026),(770,129757070663794),(771,9076897086833623203954),(773,1121515066753458290),(776,1121528813870317752),(780,136905305325749),(781,1035926881885814891),(783,2398346975798534291481),(786,12618117929806504124441),(788,1072112597870639041122626953241),(791,96721149956649937485103136),(792,122058072875147),(793,1121528261228503154),(796,136355549880529),(801,1040428281550266507),(802,1107989424464371878),(805,14351864145614343323654),(806,126458737016966),(807,9076635854963142369395),(808,19948530483311984024567814),(809,8855279414832968810608),(810,2312442300355490579888528234397714),(811,14942159955973048975366),(812,65288746582760457151651976),(813,15089887040847405711394),(814,3449143),(815,3514655),(816,3547451),(818,74355800923858063028699251),(819,1966310),(820,1026941125658214554),(823,58035339135439730027274273),(825,3449113),(826,3514649),(827,3547417),(828,3416349),(829,1022573837773095336522956595222),(830,1589867979603378208),(831,3383583),(834,1116998272918749241),(835,846779546565165170),(836,14499591230488700059682),(837,14794739135668052885538),(838,14499591248083033849922),(839,9150404801458388541468),(840,6715331001493094449206),(841,1751956332824813574),(843,120409409445952),(844,3914940843157395123115444261830678),(845,3186995),(847,842273747243294867),(848,3383607),(850,29319845686869884500394006),(852,3547447),(853,1121523863517569138),(854,3383611),(855,3416379),(857,120958427046002),(859,13872496542762679066649),(860,15237960912789815353375),(861,711649014735487006),(866,3547457),(867,247616118703174372530829410332),(868,132505111339181),(869,74961924229797490684469414),(870,14942313105852063088706),(871,1035908187906162790),(872,1117022462577901683),(873,15052993570294320398402),(875,338962116102750374688943691648751771934854),(876,32040223946946570214768650),(877,86871082803233),(878,1080944184179867760),(879,74355579535901532831940722),(880,125359158263965),(882,3383639),(884,284755528881373903497283764246),(885,3514711),(887,702641815480746012),(888,3383643),(889,1292583126337929242),(890,12986944724889504055321),(891,3514715),(892,131956831862838),(893,3894613869526935537662992150954014),(894,135255434215559),(895,1116972981198831736),(898,3514721),(899,80273610948714),(901,999913479908810891),(902,103366643654795),(903,75264524628577725655163033),(905,1585388571379564576),(906,3579060201952221806617),(907,15839494325),(908,3383667),(909,3416435),(910,846816880043695580120248672326),(913,819741997224173593),(914,564568062428483462197262221462),(917,36574286124867380446691360),(918,1026919683100868776),(921,11806208973589243494429),(922,75262753488934623635546208),(923,4464634531228745654297),(924,14899789905),(925,5608458770086332391440),(926,1080969475833340048),(927,571983612040409045366091284506),(928,14698545357),(931,1103504516534673574),(932,1121531562716274869),(935,16643981425),(939,16644964472),(940,1108009767711449202),(944,8191345281052122964082),(952,810742502202212376),(956,74355800919345115539062899),(959,1896081970556502072),(971,68916963058803072002375794),(974,86441553801710807428620317),(987,842273196212314227),(990,819735405792378934),(992,837768498281513018),(994,864771402066083904),(995,132506654679185),(996,98967590600790),(998,981883686357368922),(1000,869293695404605536),(1002,125903880405126),(1004,65288783368158364753363089),(1006,8486502164842085818465),(1008,846779544618819698),(1009,136904365719666),(1010,134156526518476),(1012,1085458780467200152),(1016,842274297670320242),(1024,136905036890226),(1028,102262702284858),(1036,9150666027836680536179),(1043,1098993770350174322),(1047,136904768422002),(1056,1121511768487010418),(1060,8191075032089131925643),(1065,136903694680178),(1073,9076816017639599128690),(1080,131954013282418),(1087,74962293133148819010527347),(1088,132504104575091),(1093,103371201222221288081719318),(1096,9187505490381629620338),(1098,9187559539074112217202),(1100,1085489569947107504),(1101,125359158403281),(1102,6936818045460558168178),(1103,2629919),(1104,131953677713558),(1105,10551947470165694996502),(1106,5801383230797183359292692140400662),(1107,8523413677836462268531),(1108,1031429878388105249),(1109,132506990280849),(1110,3449209),(1111,120409073737843),(1112,614092012373255805225470959730),(1113,837722313356206107),(1114,26599578134303431016497166),(1115,9150449853955188408377),(1116,36574286124865180886564896),(1117,188022327369750),(1118,13872496542763753201752),(1119,2892063),(1120,3088695),(1121,8855148803293056737310),(1122,16107946167),(1123,594245071879327059109264850984),(1124,8681480432176133911903036615426074),(1125,119861331779735),(1126,119860392173706),(1127,8855419025868775497821),(1128,86441553801713007995387935),(1129,708131022280062442320593084447),(1130,8855301948774091194429),(1131,846779544820039794),(1132,401447),(1133,999887088878035079),(1134,12987016787981636935697),(1135,131956831289451),(1136,16108011627),(1137,10551947470165694996494),(1138,864793393237540897),(1139,6936818045460960821362),(1140,11437526296992653131814),(1141,9187564043225642999922),(1142,10551974489564368805902),(1143,16375980203),(1144,2629947),(1145,127558852821175),(1146,842273747041992818),(1147,74357350603480992157335666),(1148,1121520566660661362),(1149,103914385440826),(1150,102816283861146),(1151,136904365981810),(1152,1117025211356913779),(1153,16174817450),(1154,136904768684146),(1155,16107651130),(1156,2580767),(1157,80273610948704),(1158,6862904954082770862138),(1159,819690869933482013),(1160,9187564037178060767346),(1161,127005875372202),(1162,1121528809910419486),(1163,4990037329655151942273259061706866),(1164,36574286084320138514333728),(1165,7084369463005371957271),(1166,26296202859679909463449626),(1167,19647073926779507122053142),(1168,102816485187731),(1169,2810167),(1170,16926990787607296603275286),(1171,1876188),(1172,3449175),(1173,10588976081698453446681),(1174,26599578080260235488083990),(1175,3088727),(1176,131956025942106),(1177,819742004003135622),(1178,106114483224733),(1179,12953428128),(1180,9150670554525783662760),(1181,1117025214175510701),(1182,125359158419656),(1183,136351656386614),(1184,2892119),(1185,1085473624679514269),(1186,14315123807345938333762),(1187,132504104575136),(1188,1876156),(1189,1103481976277581939),(1190,8855504620655008465011),(1191,1112510068937711763),(1192,986376289995923603),(1193,16711925874),(1194,14698520691),(1195,842273197487636595),(1196,106115422896282),(1197,103366643826827),(1198,122060422037642),(1199,136899600736370),(1200,10671571094),(1201,132504104698040),(1202,34758831188952601950732314),(1203,131953946173554),(1204,3416411),(1205,9187564041576107311280),(1206,12765664863547799822362),(1207,102814874386546),(1208,1103484724587069579),(1209,132505111470256),(1210,1108018014988058793),(1211,91819892490375),(1212,16107421726),(1213,127558852591799),(1214,15503646890),(1215,106114483200145),(1216,8486484121853924925523),(1217,8486340029205837258813),(1218,1026941123040592011),(1219,6125030681486037565470),(1220,981870487116439579),(1221,9187505468389987778674),(1222,9150670557827942449320),(1223,3579078226246335963158),(1224,120959232548978),(1225,8486340030308973068315),(1226,1121531561642369138),(1227,132505715417264),(1228,131955691233424),(1229,127008492880007),(1230,74357276816506347190370418),(1231,102816753819802),(1232,16174620838),(1233,127008291151986),(1234,16175128745),(1235,132506654687401),(1236,1116992773347090489),(1237,13872496542212319518776),(1238,9150310227517561577527),(1239,29319845736440270149992480),(1240,455612715245090992391564951686),(1241,1116998272919207993),(1242,1121496924475826326),(1243,12282306705),(1244,122059750563975),(1245,4464580488031405129753),(1246,102266461053066),(1247,12483608714),(1248,1441255788969918496),(1249,574474001922593828808655323251),(1250,616568497394396776992341328040),(1251,19647258443765338347929626),(1252,11437526291493953937430),(1253,132506453704913),(1254,96723216019022085041291296),(1255,1359915),(1256,352295),(1257,1035911484024758359),(1258,103673506144330821719752736),(1259,9150449851754554531870),(1260,14765433011),(1261,8191345281055680061587),(1262,132506721845421),(1263,1117012562409136157),(1264,1548461),(1265,12416622685),(1266,1392809),(1267,12654984380961251581974),(1268,11141341323),(1269,12483608731),(1270,11585073225236054728730),(1271,1026919682631098536),(1272,1117012564825276509),(1273,1026919682966429835),(1274,26297162157928486757777430),(1275,27506309415048039130251290),(1277,132506722107441),(1278,136903896244412),(1279,1693488162481840216),(1280,1359921),(1281,134155184119995),(1282,1121531561642467481),(1283,1396207697464320022),(1284,1121518917258748057),(1285,1108018014988288201),(1286,8523422681736376803474),(1287,131956831944768),(1288,15237447501882203758617),(1289,127006143864971),(1291,7084401006900703273116),(1293,13872496542762007986201),(1294,106115020226720),(1298,86446239720617418101612566),(1299,1562782060006227994),(1301,29319845722916825407553568),(1302,12987016787981636984849),(1303,284752808613717738307371589654),(1305,29319808829440772280672285),(1306,564566551271195428713596698780),(1307,999919527894032538),(1308,10551929440923711389721),(1310,12987052816778924843040),(1311,27808651491856696322809878),(1312,1108012515953549478),(1313,1292566082363932698),(1314,16926990841650492131688462),(1316,1112521614749917393),(1317,8892357580804700209309),(1318,1121528813870252208),(1319,1544788004408262688),(1320,29319698144468883111936022),(1321,869298094524833945),(1322,1121530463204991160),(1323,132505111232617),(1324,132505110650929),(1325,284752808613717738307371589657),(1326,26297162157915841098891286),(1327,134702725243050),(1328,29319698112917294823981078),(1329,29319698112917294823981070),(1330,10551803340134145040406),(1331,136904701657257),(1332,122059750596747),(1333,1562802403186245664),(1334,29319845736440270149648410),(1335,103916399558752),(1336,8892330530616881914001),(1337,1108001519159402643),(1338,120409476554909),(1339,127008761233591),(1340,1544765462205054998),(1341,16926990841650492131721238),(1342,106115221414045),(1343,26599578080272879938953242),(1344,12618469225971206258775),(1345,106115221397657),(1346,7674638256168789745799),(1348,1544764912113598486),(1349,1000285777286429109445917474850),(1350,10551929453568162258970),(1351,289712427268365160154757873716),(1352,12483666086),(1356,9150693078025170075814),(1357,1121530463808970968),(1358,11342585991),(1359,136905372598441),(1361,12765561280205473407007),(1363,1085464278830661662),(1364,1099008064001302699),(1367,11437373169657520209951),(1369,869297543963713689),(1370,5679292590952196048860084468629521),(1371,12953542829),(1372,1121528814205984976),(1374,13960298655),(1375,13557612703),(1376,27808651527870649867649046),(1379,999919528095219866),(1380,842259452384034902),(1381,134155184070813),(1382,12618009843415447429145),(1383,15503966391),(1384,710650428004830577800832614425),(1385,9187559537977016811720),(1386,8412584595155787710617),(1388,129754922918058),(1390,999910728378007691),(1392,106114684551325),(1393,8523422704829342580881),(1394,1085473625686147217),(1395,1085473623807074449),(1396,132506990485680),(1397,869291496448458905),(1398,1819510327235371014),(1401,1103503417291456666),(1402,120409074057373),(1403,9150621010532305518689),(1406,100059249319959),(1408,16711999710),(1410,136904701657289),(1411,1121521666105114777),(1413,136904768413877),(1414,136903963140277),(1416,119860056285322),(1417,9076640358011872919699),(1419,842273747780214938),(1420,16376365229),(1421,119861331779730),(1422,10551785325185745502233),(1423,4807480787639140784653320109416470),(1424,129756399468732),(1425,1121530462130856089),(1426,8191201148271995338899),(1428,6494033124652764766344),(1429,134156593365165),(1431,65289410557456870878118033),(1432,87421711761553),(1434,134702725243034),(1435,121510666248348),(1436,869297544500707496),(1438,93696068076206599713513494),(1439,10551929453568162258958),(1441,1085492869421760710),(1443,16644776141),(1444,108862389870731),(1445,12987052816778589241376),(1446,14898831431),(1447,15503540359),(1449,1085492866602918065),(1451,34760233285634986286137366),(1452,130304208887976),(1453,1121523315305160857),(1454,2015451),(1456,12618090910408166268950),(1457,12618090910408166268998),(1459,986388934446801043),(1460,27808651550416138681237526),(1461,14899945673),(1462,1080981022114889872),(1463,136903963148469),(1464,16926990841650492131713038),(1466,8892375604000712237256),(1467,15436488873),(1468,1121523315305357481),(1469,9187564037178396377293),(1470,134156526256305),(1471,16711925943),(1472,111611974123661),(1473,450657930411919904025178538010),(1474,116009685147786),(1475,120958292951208),(1478,9076626847211648532614),(1480,12953370769),(1481,68916999794653686249390248),(1482,819684821210210321),(1483,4464548965583463874585),(1484,126453636219014),(1485,29319808829428677921341469),(1486,12214657078),(1488,102816485294234),(1489,15436529718),(1490,106114214731921),(1491,100065758928919),(1492,16107618358),(1493,106115020095641),(1494,106115020071065),(1495,29319808829438021958082586),(1496,1112517216568737962),(1498,8486322015906839584791),(1499,470969905621178990970151087914569603039238),(1501,126456052400262),(1502,74357830277399544768020646),(1503,16174653610),(1504,120407194804371),(1506,135805188907062),(1507,896316391606640786),(1509,15436283928),(1510,869295894964723857),(1511,67103463608377689448333345),(1512,103366643761299),(1513,1121528813870252205),(1514,869296444452053046),(1515,136128400686889749762659555718424179056646),(1516,105563720712225),(1517,8523422703179605270682),(1518,711654512695975969),(1519,8412715217139449528474),(1521,4990044759108075033841701747089430),(1522,136355616964781),(1524,98416425255046),(1525,131951596798041),(1526,125359024062618),(1527,15436562490),(1528,1121524415822954592),(1529,824242854582894622),(1530,127005942538390),(1531,9799024774),(1533,1035939526940385414),(1534,125906967576609),(1535,9076838535089524097190),(1536,299610809352780439751368302624),(1537,120407261962379),(1539,111829918476942290041921591),(1540,16712081624),(1541,136901815607389),(1542,11437499272096421175334),(1543,16174653579),(1545,824246153117778006),(1546,100065759912075),(1547,132505916514461),(1548,132506050961543),(1550,9187586566722344992934),(1551,126458401448070),(1552,136905372827849),(1553,12617969311018801094687),(1554,105563720646689),(1555,8855274911783164182555),(1556,9187577559522553233577),(1557,26296202859679909463449614),(1558,711654513232322590),(1560,125357279051953),(1561,842269897878888582),(1562,1026919682899542184),(1563,14698545291),(1564,284755528844466903999347687453),(1565,10738720918),(1567,810742502202261534),(1569,864790096045736000),(1570,7084391996402309595200),(1572,999901932284985491),(1573,999901932285010067),(1574,16174653606),(1575,8486398574354611904646),(1576,102816753819818),(1578,8539466439748039542110470267093014),(1579,1121515066753458342),(1580,121510666330258),(1581,9187564043223428407462),(1582,986380138353778822),(1583,12550774938),(1584,981886983817895994),(1585,6715317457704702402614),(1589,134156526256300),(1590,8412584594056007590023),(1592,1121502421430018193),(1593,36574286124867380379582496),(1594,106115221594272),(1595,136904835883177),(1596,981884780364947479),(1597,15503589511),(1598,11812544647),(1599,8043645190834743615543),(1600,11812397191),(1601,1085466478122352670),(1602,130306759286922),(1603,4462429720892452689616495507144726),(1604,100616522416158),(1606,136901748498525),(1607,8117346603139205382289),(1608,1515689),(1610,120409074057355),(1611,63169953157563434016129046),(1612,136905372786861),(1613,16174882989),(1614,136905036882101),(1615,869295894763380881),(1616,1099003118413635752),(1617,702614324535320603),(1618,15436333086),(1619,711654513232322591),(1621,132506721845329),(1622,1117024664621293736),(1623,1099010815867715793),(1624,1026941673333424296),(1625,136349643120727),(1626,716156463526002742),(1627,986380138286637190),(1628,16644243545),(1629,106114483200153),(1630,10201415769),(1632,12953518253),(1633,7121253957702868254750),(1636,66497856829283426775498896),(1637,8892199937224012447774),(1639,15637807273),(1640,1908905),(1641,122060422062218),(1642,12987624847049795174432),(1643,846779546430816403),(1644,124806650790057),(1646,846779544618852486),(1647,7121262966551994310710),(1648,477896845173195353846318374943),(1649,1103507266723184821),(1651,999886538719502471),(1652,614088687900872197106937569428),(1653,14564303000),(1654,66498004475292510776819745),(1655,127007552954503),(1656,999890937235890311),(1657,2015391),(1659,136902151151761),(1660,1116998271308333089),(1661,9150666030035837517881),(1662,106114483200033),(1663,8043618185727237677083),(1665,16510574751),(1666,16175112368),(1667,132506990543017),(1672,127006076387463),(1673,1035949972569555115),(1674,549708248927542820059138899994),(1675,11812429963),(1676,999887088878067851),(1677,9187564038827596390553),(1678,7121294487350735519774),(1679,1026923531794284710),(1680,14765465781),(1681,869294244489199649),(1682,125356406571176),(1683,1116991675178483832),(1684,125359023669387),(1685,12618554794364461842454),(1689,9187518983037966016681),(1690,55617266144289887205113992),(1692,124806650757288),(1694,1026919682631073959),(1695,8855148809891133005857),(1696,102264715952263),(1699,16174629009),(1702,8117382631936224346265),(1703,12282314887),(1706,127005942538418),(1708,299616249518986732075724759071),(1709,127006546411689),(1710,126454441320478),(1711,6493974576207536152712),(1712,11437499272096421175318),(1713,1121521114201645228),(1714,102816485359770),(1715,98967590600810),(1717,103366643785875),(1718,842259452384034912),(1719,14966013982),(1720,98967590600800),(1721,8191075032088930623623),(1722,16107700288),(1723,702645114417979425),(1724,16175112385),(1726,102266393952391),(1727,12618117935304398225478),(1728,131954281111616),(1731,837756402310529047),(1732,86871620321313),(1733,68915597837597185557201049),(1734,1035926881885814886),(1736,11437373169657520111647),(1738,869298093987979409),(1739,11806208974138932191257),(1741,16107004000),(1742,1966176),(1743,134155116970141),(1744,113643491624268673533354039),(1746,106115489857681),(1748,106114483224721),(1750,1121530463808970936),(1752,6973711525362110013470),(1753,10670530583),(1754,74960116241692341310070841),(1758,1589803657770442778),(1759,810742502202245148),(1760,1080962878159519856),(1761,105563720744993),(1764,999919527893639322),(1766,12765583798204147130397),(1767,132502963724445),(1768,1026919682966642856),(1769,6862891410292029530143),(1770,15503589545),(1772,132504104140906),(1778,134156526297269),(1782,10551974491763392094230),(1784,132506990518448),(1787,36573585121568230725640221),(1791,9187586568368726409368),(1792,9187586537582132371608),(1793,8855301930079440609313),(1797,711654513232846881),(1798,9150566947541339070491),(1799,106114483216529),(1801,810742502202146832),(1802,54408008319310178454085665),(1803,105563720335393),(1805,8855139800492855271457),(1808,12654876294568583880726),(1809,284753715345052498618726211606),(1810,1040455771018895529),(1811,1080947480969617497),(1812,9187528014428691398808),(1814,13960265887),(1815,8486502192885001748684),(1817,29319808829438023770046493),(1819,6862873421734660751393),(1824,22951780374),(1825,842273747645841542),(1826,9150666051479267631272),(1827,806231204919697542),(1829,15436316700),(1830,15436824666),(1832,106115490054317),(1833,11584825526706189361181),(1834,131956831895610),(1836,16108011616),(1837,1080990366487117992),(1838,136355548889177),(1839,136351924822074),(1840,106114214789273),(1842,981871590654828571),(1849,136354877866097),(1850,10588976090494949449784),(1852,869298092779962401),(1855,7674750846159474008204),(1856,284755528844466903997535723542),(1857,38219077793270734001204855832526061600),(1858,8855279415932480438384),(1860,9003074082840069505181),(1861,864793391157485657),(1862,1080980472493310064),(1864,68915413320603656676008073),(1866,27808651527885493341773846),(1867,8486367051903113371681),(1868,6899906528621179781254),(1869,58034269170230913495998497),(1871,9150427321111833264248),(1872,15436611648),(1873,79171951271969),(1875,105563317682209),(1876,106115489833105),(1879,96723215973969593341706272),(1880,72844901921758561143291937),(1881,102815814008966),(1882,1080949679992610849),(1884,819741997962543137),(1889,1121528813870227632),(1890,11806956639297712128032),(1893,10551803340134145040398),(1894,86871620378763),(1897,127248039242166956353658935),(1900,8855378519866314465441),(1901,8228072115124017766550),(1902,284752505349182113926925770781),(1903,1400667868462891030),(1904,15827824379233628250182),(1905,12765664862997775466522),(1908,1085462078800461854),(1910,16175136941),(1914,11621840609843316252698),(1921,27506087995559712257204238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6524fccd110f89 0x36f42994a15826e 0x1a846b04a199456 0x27641be4a1f8d7a) (w 0x338a4ecc1fb049a 0x7fc320863f0b32 0x215c26288649443 0x38cc07e85349447)) (q (w 0x21cc41887990a1e 0x3f640d88830fce 0x131451e894116c5 0x24c442f4a298a1e) (w 0x28e423d892a9263 0x137449b835c9257 0x28c612289569457 0x10c3f64a3b89ba))) (q (q (w 0x82c1458272948f 0x1e040d787f48517 0x2a4e1d68ea8950f 0x6bc3f687430f02) (w 0x1d8c3fa81bb0372 0xf2c1d38cde8373 0x2a567078bd5179a 0x65c54a8b950e85)) (q (w 0x67c3fa4a978372 0x2a8454b879e9543 0x28aa54bc90f0fda 0x29f45d6835706a6) (w 0x6a40de879f0fda 0x1e043fa81b9032e 0x2ec3de4a2b952e 0x32d2424c849165e)))) (q (q (q (w 0x1fe437088490382 0x39c0b38b2e8383 0x1fe437081c11ae6 0x1ee03d8d728383) (w 0x63404180671969 0x70444d807b0d22 0x14ac3fc86e1007a 0xf2c4bf8bd480f7)) (q (w 0x1ec75c87ed075a 0x2a5c3c08a2b0e86 0x1fb203dc1970372 0x1a42041ceb91526) (w 0x13720c6c19119ce 0xec3488c8f1a9a 0x357c65a403b8072 0x62e6a6818b02be))) (q (q (w 0x1fe40af8b2909b9 0x6e46908d348373 0x62c3488189153a 0x65c041803b031a) (w 0x1e7a01dc7f900f6 0x243c55087ed152a 0xee0cb803b0f02 0x20e01d8a870ec5)) (q (w 0x29f46ca810319bd 0x6ec3fa4103875a 0x1d8c03d81030fda 0x1d8c39180830076) (w 0x28ac3a1403b8076 0x24dc692403b8076 0x1ee5d2828f143a 0x20e1f284b1082d))))) (q (q (q (q (w 0x40e0fe8c9b1279 0x24ea0c4c5db1275 0x272c364418b84be 0x18140fe81030c82) (w 0x188c604418d8b36 0x190458c825f0b72 0x2032081c59b0206 0x62c48041b9836a)) (q (w 0x6c20c5c18d0206 0x3bd401041c19a8e 0xbdc5ef811b13da 0x7046818aa70a4e) (w 0x24f458c85f5094a 0xe0c44081fd1762 0x16e457482590762 0x24040c5825f0b36))) (q (q (w 0x24620c5c18d0206 0x2c640e085e31cbe 0x206c40288b708ba 0x22040fe82f70316) (w 0x9641d883a10706 0x634081890104be 0xec412c81c08207 0x65c4a389010317)) (q (w 0x65c4a3818a831b 0x166c14c85ae8317 0x7042958c248383 0x62e0cb89470316) (w 0x7062cd82870b5d 0x70412f81890c91 0x1e0a0c4c18d0316 0x373a0c5c8050372)))) (q (q (q (w 0x2cdc2b0418d850e 0xeac14b859b0c82 0x202451987a08373 0x843c1880b101a) (w 0x40c0dc41c185ee 0x131471943ab831a 0x91c13843b188f6 0x1586651885688bb)) (q (w 0x9c2095c12b10c9 0x4ac3cc45f584b2 0x166c2fa85ae8257 0x346436745af850e) (w 0x3a5c3c8852b083e 0x20a40cb886b036a 0x2c1c4e589728beb 0x22343b98c0909a6))) (q (q (w 0x188e43a8327064a 0x3a5c0dd81eb0ee5 0xed40cb85f510d6 0x1a462cc8df08beb) (w 0x3a0469e83af0f21 0x9cc31f8b1910ba 0x11c25f8b7f0a4e 0x160c29e84a111fe)) (q (w 0x3444b585f70c56 0x1ec443a8691109a 0x21ac2c1c60319e6 0xed419a888d019a) (w 0x188c3fd831d0bea 0x189c4ee8d8c819b 0x1dcc2c18349067e 0x21d4348886b160e)))))) (q (q (q (q (q (w 0x1b144e081e08b07 0x14dc279870910ba 0xebc5b7462390ea 0x1ec476e87910c4f) (w 0x18845868cf31026 0x115c54f85bd1b1a 0x1fec2d780d30c46 0x21ac06688ff0b06)) (q (w 0x1dcc42685f70942 0x11c4cb8b0712d6 0x17d429e88750d22 0x2bf2023cc09097e) (w 0x88c2ba40cd85ee 0x33417e8d61054a 0x18ea066c8130a7a 0x3343fd8b0b0b62))) (q (q (w 0x1c142998509161a 0xef435e86c30d42 0x9dc2fa8c09097e 0xa1c1468d8d0bf2) (w 0x3360638829008e 0x14243708e8310d5 0x16c42c08c9d0c76 0x21d419287fb1616)) (q (w 0x9dc2fa8c09097e 0xa1c1468d8d0bf2 0x199c0638829008e 0x15d4066886a8aeb) (w 0xebc74440cd8cce 0x204c42e8b9b0f22 0x272c43585990e82 0x134c26a8b070e1e)))) (q (q (q (w 0x36342fc80cd0ee6 0x11c13b828d050e 0x31c6048829097e 0x3092023c66710ea) (w 0xebc67640cd9a46 0x102422745759b86 0x19640b1844a8b07 0x109c00785830836)) (q (w 0x11b428f800b0b36 0x148c01e80bb0a42 0x3a0b1c6e1053e 0x308414c8ce909a2) (w 0x58c23788ab0b6e 0x11b43708197053e 0x2ec2908c2517fa 0xd4c007416397b2))) (q (q (w 0x252414cc417069a 0x1ac05d8171014e 0xeb40c48ae71b12 0x65c2918163018e) (w 0x67c3c741638016 0x22a14fc8690f5e 0xa8423683eb007a 0x11be6ac853e8117)) (q (w 0x2ac3c480430f06 0x1e64005800717d2 0x2f414c44d1818e 0x12bc28b878b09a2) (w 0x2c284806d0116 0x10f6150843c89a3 0x55c021846f0381 0x215c439829917d2))))) (q (q (q (q (w 0x2f425184af0a2e 0x329c268808b033e 0x1b414f80070a12 0x2c0cb819b087a) (w 0x27c01d80c70312 0x14fa237c1631b86 0x10c0e084c500ee 0x1ea40648be902ae)) (q (w 0x128c25785170532 0x1df4705808b017a 0x1b42378ee90f56 0xec0c4829f087a) (w 0x370c0cd809f018e 0x65c003800b02c6 0xe408c406d8a12 0xd4c006407798da))) (q (q (w 0xe9c748408b869a 0x1aec04583c70232 0x1de25484b100ee 0x1dc23684cb07d5) (w 0xa7c03687ab1c16 0x65c0cd843d0542 0x1de6e180c70312 0x1bba05ec08b079d)) (q (w 0x11020b1c90b033e 0x329c05e81630072 0x31c150818900ee 0x65c6e1819b053e) (w 0x6a4008403980da 0xa741e340119216 0x3040088c6d0012 0x564572806b02e2)))) (q (q (q (w 0x148c28f806d032e 0x62401c8ab3075a 0x22c1e5406b818e 0xe41d6819700d6) (w 0x3ac2035c0c70312 0x1de0cb8039075a 0x65c044406b80d6 0xa4c6128bd9007a)) (q (w 0xfac612846d184a 0x56601c85210a46 0x2eb4665406b80d6 0xf1c63686ba82c7) (w 0x1dc0c48163017a 0x1ac0ac80c7075a 0x1ae01c806d032e 0x22a4036c3ad1291))) (q (q (w 0xe601c806b10d2 0x2412035c06d053d 0x398461f406d8afa 0x2f62048bfe80ef) (w 0x1dda0acc17d194d 0xc7453c41638aae 0x2fac53e82ab16c2 0x10c3da881710c2)) (q (w 0x2d8446e874a8313 0xa6637587051a56 0x35c214fce371019 0xa642638cb9069e) (w 0xc7414f8d610d4e 0x36941e683cb046a 0xeb40cb8189126a 0x27c01d80d30086))))))) (q (q (q (q (q (q (w 0x6cc6df418982ae 0x398468e42999c26 0x78a14fcda5126e 0x112c542808700ce) (w 0x334469242a18526 0x11062508488887b 0x47a172c2e50591 0xe9c6ff411f9c4e)) (q (w 0x3582236c34f0bf2 0x11be3fa880d01a6 0x1c641dc83690b95 0x1c24380858f0d8a) (w 0x28f45368053135e 0x159a244c4c508f6 0x12c632384a38a76 0x1e52265c14b0f6d))) (q (q (w 0x3732268c8171c66 0x1e543ff88d50332 0x3b0c1f54199902e 0x1cec3a6452189ae) (w 0x1ba42848c868a47 0x11be354846e8aaf 0x1bac38285330991 0x160e2958ace8afb)) (q (w 0x3a322fac1471649 0xf8c1358d050b42 0x25821f1c3e907ce 0x359c1f1838117d2) (w 0x51c2fa839d1a7a 0x82c10a84cb03c6 0xee21f1c5830a56 0xfd458845f5864e)))) (q (q (q (w 0x3aba311c14f1d3e 0x12f462586ed0d8a 0xfb41fa847b1d66 0x6540648b1110ca) (w 0x76232cc52b0c46 0x312c4a7851715c6 0xfd436545178322 0xe8c28b46c999de)) (q (w 0x6440cb8cdd0cb2 0x22144188623032a 0x14ac75986010996 0x1fa42d08dc08c47) (w 0x312c28b81f910f2 0x107c59283a3073a 0x26944164517828e 0x17d44e685a1188a))) (q (q (w 0xfb41fc86ed0d8a 0x65c06485171622 0x107c0ca8383073a 0x312c3118147164a) (w 0x9cc13b86c91d66 0x8241f1853b04ea 0x842658cf30c02 0x51e29580430b06)) (q (w 0x1f521f1c53b0df9 0xa644a88c0319ce 0x7fc0cb8e1500d6 0x21a432381fd03f2) (w 0x153c31e83ad0a4a 0xf9c1f489270a9a 0xf9e6bc866680d7 0xf1405143e98bb6))))) (q (q (q (q (w 0x48411e87af04e2 0x19844f6836b0236 0x22143e48a3d0e12 0xfa415583e70c02) (w 0xeb43fc878f00d6 0x7f40fc81ff013e 0x153c31e838310d2 0x204449385090a9a)) (q (w 0x36d424487c880d7 0x21d43008609110a 0x7f40fc81ff0b4a 0xf1643488390fa6) (w 0x15a41e280a317f9 0x310c32385a510ea 0x21e40fe81ff03f2 0x5b40b7851f10b6))) (q (q (w 0x7fc408806b0766 0x15342a7863d03fa 0x186a035c9270a12 0x7f40ff81f90c02) (w 0x1fe4600884a82db 0x6d449385090706 0x153c31e83a30f1e 0x2ce462188690a9a)) (q (w 0x7f40ff81f900d6 0x186a035c16d110a 0x7fc0fc806b0c12 0x8a035c87903fa) (w 0x1124324416d8632 0x169443a856703f3 0x16dc035854910f2 0x16aa035c54d0a96)))) (q (q (q (w 0x21e20fec327098a 0x1ae035887d0b42 0x7fe2f788af091d 0x1ac1f286d71331) (w 0xf1610880f08767 0xcf418943e78156 0x2c6465888f71912 0xf9c03589790a0a)) (q (w 0x3164245848f094a 0xfa605586470a4e 0x18241a580270765 0x502013cbf301d6) (w 0x13145288c250aea 0x1641f680270f72 0x25f422b827308c2 0x324318870b0426))) (q (q (w 0x1eac5f987a7013e 0x123c24583e118b2 0x9e1f48ca50156 0x2fcc01386311309) (w 0x1ac1f48ca512fa 0x185a013c0ab078a 0x113a02cc4b9125e 0x4cc379414188ca)) (q (w 0x3ac5cc43b39146 0x7a2075c0ab07ce 0xf16304856f0422 0x14ec520848307d5) (w 0x15bc29389b9086a 0xf1407543e780d6 0x462075cb850156 0x1ac4f9807d067a)))))) (q (q (q (q (q (w 0xf1629e899c80fb 0x9c422e864313de 0x3b340d389b700fa 0x2a4447b407d80d6) (w 0x46419e83071a3e 0x1f44cc85050082 0x129c1f08b1b000a 0x2ac24781a70916)) (q (w 0x10603580eb1d9a 0x162c77683c50019 0xf844cc8505021a 0x218a03ec06b034e) (w 0x11fc08cc30b0a7a 0x18b403e807f04e6 0x2c6c22780410212 0x123c0d3848b094a))) (q (q (w 0x1060758ecd0156 0x1844be811904e9 0x123c0d380eb0082 0x1ac0a040418156) (w 0x3ac087804080c3 0x1f61a588528083 0x1fe03584f71a51 0x46c0a18dc314b9)) (q (w 0x27c239807f0a06 0x64212852707da 0x9c064852703fe 0x5ca03fc0410156) (w 0x3acc47a40eb8396 0x5fc08d80eb144a 0x4665098018821f 0x370c075805d12f9)))) (q (q (q (w 0x12f43768469021e 0x6ac41640eb813e 0x11cc0758118821f 0x123c2538c5907da) (w 0x3ae24583e107ee 0xa8c2ea8c911aa9 0x84c13982471532 0x4660d3809f12fa)) (q (w 0x9cc2828d8b0219 0x1ac08c897d0426 0xf841fb80eb00fa 0x1fc58d848b091e) (w 0xbc07880270192 0x23da013c0410156 0x7c40f7848f034e 0x104017802703e6))) (q (q (w 0x8a03ec06b0156 0x149c0f286ff12fa 0xd2c5c6407f9216 0x9c03e807f0c06) (w 0x2ac020802f01e2 0x10611182ea804f 0x26e424189cb0ccd 0x9c05580f90a4e)) (q (w 0x10fc139407d80d6 0xb403e85ed0c76 0xbc22a84f51372 0x9c29380ab01f2) (w 0x1fe52784b880fb 0x11c2075c46b0fc9 0x3ae20880eb195e 0x3aa08cc2650335))))) (q (q (q (q (w 0xf9c2c285db0bda 0x115421a84f500fa 0xbc293802d1372 0x1f601380ab01f2) (w 0x3ae43085a310b9 0xbc002842716d9 0x122c1f2802701f2 0x20c20a0c0ab00fa)) (q (w 0x65c08c4143914a 0x5ce29e84fa8233 0xa342da8dd10ada 0x191c6408275137e) (w 0x142138455089e 0x504035802f005a 0xf94247802701f2 0x506055807d0916))) (q (q (w 0x12e2123c02d0895 0xf94213426589c2 0xbc22a80050916 0x9c05580f900fa) (w 0x140b989be8547 0x57c04e858d0ada 0xa8c3238c81153a 0x123c1f08141048e)) (q (w 0xbc03e8b1b0916 0x2ac07c80f3005a 0x1aea013c06b004e 0x6943b240118022) (w 0xecc3f5407d8f42 0x39fc1f540f98fe6 0x1194030842300b6 0x272c4dc405b80d6)))) (q (q (q (w 0x7fc609406180d6 0x9c29580ab0032 0x11741098d128283 0x91e295827104e6) (w 0xa8e0358d290915 0xf841f28ed90e15 0x18c40c882470546 0x14ac0558bf703fe)) (q (w 0x12da175c02701de 0x2e02183c5371282 0x2fda185c43b1662 0x9c07783c58156) (w 0x104624785ee87d3 0x148c03f4423986e 0x11cc22b846b036e 0x14ac05580c90846))) (q (q (w 0xbac0a080e9013e 0xcea03fc02707d2 0x109429e8af7091e 0x32e219dc45512f6) (w 0xfb41fb83071536 0x1c2c22b85b50676 0xa8c1f084a1094a 0x18c460782471a4a)) (q (w 0x11cc06481bd0a0a 0xbac0a080ef01d2 0x9c29583e903fe 0xa8e035807f0156) (w 0xc1a19dc4250821 0x114422a845707da 0x6dc3b384c70676 0xfa403f80750546)))))))) (q (q (q (q (q (q (q (w 0x14ac05584730192 0x50401380e9013e 0xef413b824680eb 0x12dc19a86ed0d8a) (w 0x129454d8cb310e6 0x114432689cb0942 0xbac0a084730192 0x3a43b7809f1046)) (q (w 0x3bc03a890b03fe 0x1ac05580270a56 0x122c1f0870a80ff 0x242c2958447084a) (w 0x9c07780ab00ea 0x1fc23581b68283 0x14ac1f6814108a2 0x9c17580e9013e))) (q (q (w 0x1fc19d845480ff 0x2ac07780751216 0x1b4203ac0270a56 0x1e421982b10b2e) (w 0xdc032838902ba 0x1a7433186d30172 0x1a2432d82f50cda 0x127c15280910d16)) (q (w 0x94c16f8405016a 0x3fc17e82270706 0x1aa475785f50202 0x1b942f186c50cee) (w 0x12e439b80590dda 0x324659835f10e6 0x219c41b87cf08e6 0x1fd43b78823064a)))) (q (q (q (w 0x4e05580f50026 0x13d42508c090fc9 0xde247848d12aa 0x14ac03084a11811) (w 0x13d462c4065804e 0xde2f6803680f3 0x175c31d84390fc9 0x2ac03c8065006e)) (q (w 0x107405580f50026 0x4e03a802100ea 0x26e425c8457149d 0x32401080f51972) (w 0x9c29580ab08e6 0xe6c0bc403780ea 0xb2c4f7830b0fd2 0x26fc13a8c4d0146))) (q (q (w 0x10d4253842709fa 0x1e4016802f00c2 0x14ac05580f5182a 0x1960358075004e) (w 0xdc213860107cd 0xb4009852b086a 0x3d460a802f004e 0x19433380ab00ea)) (q (w 0xf94210848a8027 0x64401687e880cb 0x14ac055807501ea 0x26642294079804e) (w 0xbc013852b00f2 0x1e6055807501ea 0x2d7201bc0371b39 0x123403080370446))))) (q (q (q (q (w 0x29d40c881c900f2 0x3054032842709fa 0x1d429580ab01ea 0x109a009c0270026) (w 0x14ac2b4403797f6 0x1d4073803700c3 0x9c0098065091e 0x10945fb40378156)) (q (w 0x2ac00980e7006e 0x1ac5f68013804e 0x9c0098abe806f 0x1940178bf680cb) (w 0x9c0558037029a 0x1960df8d18806f 0xfdc2478061004d 0x2ac01b848b07c2))) (q (q (w 0x9c0098abf005e 0x109c27e81908027 0xf140178455086a 0x4c0cb80270a56) (w 0x1d60cb8b48806f 0xf8403a856907ed 0x14ac055848f0916 0x4c0138037000a)) (q (w 0x4c0cb8c0280eb 0x4e01b8075004e 0x9e14881cd15c1 0x283201bc06b07d5) (w 0x1ac007407580d6 0x36035800c801f 0x2b4a004c06b0011 0x1ac44d407980d6)))) (q (q (q (w 0x2d6035851880ff 0x1b82073c06b160d 0x1ac5f640e980d6 0x506035872c81df) (w 0x2f6a0a6c06b0f2d 0x1ac4e5415d80d6 0x6de0358c3482f3 0x1c920e4c06b1861)) (q (w 0x1ac51a41ff80d6 0x91e03589ee844f 0x2242151c06b1725 0x1ac0d642df80d6) (w 0x9260358248835b 0x2020f0c06b03c1 0x1ac692408180d6 0xc1e03588f685d7))) (q (q (w 0x374205fc06b017d 0x1ac20b430b80d6 0xd7e03584648677 0xde21e2c06b1161) (w 0x1ac69e437980d6 0x25e035809687c3 0x25aa1f2c06b1315 0x1ac52543e780d6)) (q (w 0xfae0358b7487d3 0x2b8a208c06b16a5 0x1ac48b441780d6 0x10ce0358ad48847) (w 0x2d0a21ac06b1389 0x1ac1d2443980d6 0x57e035815e874b 0x43221dc06b0cd1)))))) (q (q (q (q (q (w 0x1ac02f410d80d6 0x111e03589f280bf 0x20a03dc06b00f5 0x1ac045408380d6) (w 0x10f6035843c8117 0x5c2035c06b0a41 0x34c4e440c18182 0xf3c64881b688cb)) (q (w 0x70c4a18471943a 0x123650e87d08917 0xeae04f83ab0fe9 0x2c68b80f50329) (w 0x14ac138824d1afa 0x12340e383ab032b 0x1236148809f1922 0xaac2b089a310d5))) (q (q (w 0x1abc1b5836f0b4a 0x31c4d682ff0d46 0x8f41398afd0406 0x27c3fa886d1206) (w 0xb443b783cf0916 0x12341e48383101a 0x10c4368d9b0522 0xf3c64887d085a3)) (q (w 0x122e6ce8291143a 0xeac1d38dd51ae1 0xeae14889630a0e 0x4cc3c68d9f10ad) (w 0x9cc10189250242 0x1cc177876f019e 0x1eac4068c911ae2 0xc74148819705a2)))) (q (q (q (w 0x16bc24583ab0786 0x366c021809f0fea 0x268436f42d190da 0xe041be82450736) (w 0x2abc6c882a50406 0x9dc63d88d68757 0x1af41dc83bd0706 0x11a1d5c3ab0d42)) (q (w 0x20bc2d285a117e2 0xf0e436831d0d0a 0x374203889f14c9 0x184023419d833a) (w 0xe2a203c86d0b4a 0x24943fa448b88e6 0x1dbc6b1820301a2 0xc744238b05017a))) (q (q (w 0xe41f580e70266 0x1eac6d685771656 0x1684203886f1812 0x88c06a88010886) (w 0x203443688570bae 0x3fc5eb8100880f 0xd420d4443885e 0x1c2433b810112f2)) (q (w 0x185c2b8897b059e 0xfc438188ad0eba 0xcac3cf4035994a 0xfc401a857912f6) (w 0xd63ae8979194a 0x1d743d382cf09e5 0x123e6ae87b4891b 0x73465d8bad00ed))))) (q (q (q (q (w 0x129602187a080ef 0x27da089c1130db5 0x4cc1d98b690a5e 0x20dc41a883301ba) (w 0x191c2958b5d0f4a 0x201c1ea83d307a2 0x131416844a78086 0x172c38f86eb096a)) (q (w 0x20cc30082ab1086 0xf5c1e886490ad2 0x10c253880707aa 0x41108094894f) (w 0x368441b400187b2 0x1aa43938d910002 0x37445d86ed0dca 0xc9c2d781470f4a))) (q (q (w 0x192430088331086 0x129c40e85510b4e 0xe243c340018ad2 0x64c08d81bf13da) (w 0x34c3d2876912c2 0x1bac45d80c901ba 0x172c390871f0cc2 0x2561ea83d70556)) (q (w 0x12fc421845700bd 0x38cc28784c509d2 0x32dc3c38837106a 0x65c0df82150416) (w 0x64c3b4811b13d6 0xf4c06480d312c2 0x201c04a85db07aa 0x17e00084a7103a)))) (q (q (q (w 0x13bc10a8cb71069 0xf541e9811b13d6 0xc9c39987868443 0x4243088843037e) (w 0x201c253881d0216 0x426051819712c2 0x1da44df8325140d 0x8844b08109182a)) (q (w 0x1b9c36286a912d2 0xbdc02f88bb0dda 0x17e00084a7103a 0x365c2158369155d) (w 0xda41dc4109864a 0x2abc41b81ab151a 0x15dc417410b903a 0x42c18e83271086))) (q (q (w 0x1bb436284690d52 0x17c3d280dd1176 0x201c253881d012a 0x25ba000c8330002) (w 0x46c2e281ad0596 0xe8c5658a8d0bc6 0x201c3c384690e36 0x142428786ed0dce)) (q (w 0x2da40d588bb0766 0x20d441b883301ba 0x429585270f4a 0xf4c1e884a7103a) (w 0x1bb2000c3d507ae 0xef440e405f84de 0x15c42de82770522 0x1c9c29b861708ae))))))) (q (q (q (q (q (q (w 0x1bb437286c50e02 0xf541e884c5096a 0x42e2d2883c812b 0x600082219076) (w 0xf661ea83d11afd 0x20f2253c7011459 0x425bc83f0b42 0x1fbc0d38b5c8003)) (q (w 0x15dc48244bd8002 0x1acc60b83068997 0x69c284850f0f0e 0x12f441a80010fde) (w 0x14c4262883289c3 0x138427386f10e02 0x12f441a83d507a6 0x456787ee87a7))) (q (q (w 0x2540d587a489c3 0x434324831d0a56 0x69c04f881d106e 0x210c41980010fde) (w 0x7e42b640958996 0x69c1e9857b041e 0x20dc22b80010fde 0x358c3ac41f99086)) (q (w 0x15dc4888267105e 0x69c03f840f03f2 0x1fe04a80010fde 0x2f4c1f28235105d) (w 0x61e2bb8187149a 0x43f781a7060d 0x232c1df41f9897a 0x7e411885f3071e)))) (q (q (q (w 0x25425e81a7046a 0x166c2de80010fde 0x1fbc086807f0b6e 0x2c6421141f98002) (w 0x135c5a384ab0952 0x61c0fc85790af6 0x1fbc0d3809500fe 0x1d64303407f8002)) (q (w 0x12dc03f8220812b 0x61e2958d1880ff 0x42c41d852b09c1 0x1da41a58bf48217) (w 0xf6406484c71086 0xf444198e41096a 0x7e600087ef07aa 0x7e2107c3891ca5))) (q (q (w 0xa942e5871f0dd6 0x20dc03f83d507ae 0x28041de407f8442 0x1bb40fc43d18d8a) (w 0x1fc6aa831d07a2 0x207408587a50356 0x1fbc1098837013e 0x208a000c2210002)) (q (w 0xb0c0f1407f8086 0x3840aa410b8bfe 0x7e61cd8cd681c3 0xee20d0c1a10359) (w 0x205a110c17f113e 0x179c2b143d38612 0x28921eac6170c2a 0xf5e1b38e651486))))) (q (q (q (q (w 0x20ba1ecca4302fd 0xf621acc35919a2 0x31dc41743e58266 0x1124614440f8b0e) (w 0x2f426c84a900f2 0x175c4ca8ceb0ada 0x103c117823b0c8e 0x1d6447c407986b2)) (q (w 0x1e429e40bd8c8e 0x1e63238995017a 0x2a3a04ac6470129 0x8be000850d0a16) (w 0x5021acc8cf10dd 0xdfc62f8eb303f2 0x71c5d541f986fa 0x108e29e84f0881f))) (q (q (w 0x2002254c5d704ce 0xa342de44ab84c6 0x142451e886e896f 0x131e188882c897b) (w 0x21ba265c28f1059 0x135e3ca87b5033e 0x167a270c60116b9 0x370425e871712aa)) (q (w 0x19fc14482830e02 0x214406e8a8d0d32 0x1ed426b84e1112e 0x54409f811b102e) (w 0x2a3442844e78292 0x34fc10786b50cbe 0x1ed408d84e7105a 0xaac09f87950292)))) (q (q (q (w 0x139e3ff8151102e 0x139a274c5690ccd 0x199c05680a7077e 0x139c29384e889cf) (w 0x13de2438dc909cf 0x135c53288bf1479 0x142443784f70f2a 0x205c24384e70a02)) (q (w 0x21443da80dd112e 0x13dc4d1866689ef 0x355227bc9530ffe 0x21bc3338c73063a) (w 0x1404284838b112e 0xe3c2f184e710a2 0x121c27b82c3034e 0x65c5b3831089fb))) (q (q (w 0x13dc04f882d09fa 0x176c579838e8623 0xc4427685cd0a7a 0x139c00580070a02) (w 0x2352188c527090e 0x88227bcdc91bca 0x2f3c613882d19f6 0x372430c8de509ee)) (q (w 0xb244b087b501ba 0x199c56787ff05ca 0x149c003800b17d2 0x214418880b109ce) (w 0x199c1448dd48593 0x2aa44f28dc085cb 0x28dc15f894d0572 0xb2427383110a4e)))))) (q (q (q (q (q (w 0xb2415f8a310162 0xe0c2fa40b18622 0x6ac0a2882c857f 0x199a0a2c7b509ae) (w 0x3ba164c5271602 0x2c1472e44f789ce 0x1214611803709fb 0x1084428851788e6)) (q (w 0x51439c85348a33 0x1424382852710de 0x5141f8843a828b 0x1ed427b851913b6) (w 0xe0429d8245028e 0x1ffc293831109ce 0x10ea290c0b10dd6 0x1bac25d84fd09ce))) (q (q (w 0x21443ff87b501ba 0xda21dc3110a76 0xae4257842d160a 0x10ec1f681450162) (w 0x14ec210852713b6 0x108429d85170622 0x1ffc3da86eb0622 0x25820a2c4f710a2)) (q (w 0x18dc66e443b8156 0x276c003852112c2 0x149c27381450876 0x10ee27a80ee828b) (w 0x14da27ac5271189 0x1c0443781191cba 0x146422986e508ae 0x222420b8b0507e2)))) (q (q (q (w 0xdc27a87ff0b4a 0x1214293800b0842 0x2ac4b087b5014a 0x139c29d888f0876) (w 0x149c21d85030622 0x149c6e440a589ce 0x1bd208cc4e7014a 0x65c4378345169a)) (q (w 0x1a9c375870510a2 0x26fc3bb82030602 0x28c4b080c901c6 0xaac27385270016) (w 0xe9220bc311102e 0x10ee0e68a531cc2 0x138428084bd112d 0x2144546867f0e02))) (q (q (w 0x135c61385270cce 0x29420b87b50232 0x13d43ff411989ce 0x372426b41198232) (w 0x2942738197083e 0xb942fd44178a4e 0x256408c8ab70162 0x1b0a172c11909ce)) (q (w 0xc241dc8667028a 0xb9441684170232 0x5141648cfa828b 0x139c184837d0706) (w 0x237a0a2c2e50232 0x12bc2168037160a 0x223c0a280b10572 0x28dc4ed83110a76))))) (q (q (q (q (w 0x139c05285270232 0x37b4484820e814b 0xd4c1a68dc08163 0x51650f87328233) (w 0x2322164c0e312c1 0x1824172c5330e0a 0x233c0da86671d16 0x23544168795102e)) (q (w 0x26d44378897013e 0x3a14056811b01c6 0xb2409a80a5000e 0x4d40528358815b) (w 0x96c3aa43098592 0x1e5475a81b3105a 0x11ec0cc431190de 0x2354600889712be))) (q (q (w 0x3a1408d8861105a 0x21443ff80a5000e 0x21bc07181350622 0x2b616480ad0612) (w 0x2b605681c7083d 0x380a030c0610ccd 0x6263bb817d0312 0x1b1433b8ab50779)) (q (w 0x13cc41686ed064a 0x3243ff81c316c2 0x21844b080ed0146 0x4d40568777014a) (w 0x6244288e270eaa 0x2cc405280ad00c2 0x3122076c86f026a 0x14ac37484d10192)))) (q (q (q (w 0x21bc5f588cf1c36 0x184428847b015a 0x18607680a510c2 0x2c003813d1d31) (w 0x3b638d8c06815b 0x22543f1855b105d 0xb0c4504189862e 0x3444c7419981ca)) (q (w 0x1ddc437885117d6 0x1ed405288610f2a 0x8ba164c19900c2 0x286c38a861707fa) (w 0x22b443d8897066a 0x19fc38085330d06 0xc260d588510856 0x1f8c0558d630311))) (q (q (w 0xcb4184838b04ce 0x14cc28480ad102e 0x10ac33f86bd0e02 0x1ddc164885117d6) (w 0x69c41681ab0332 0x294430809f0586 0x2ae43780610f6a 0xdb461182a50915)) (q (w 0x2b2c1c184bf102e 0x233c2eb80d50082 0x24a434086af0a12 0x3a5432a40ad8d06) (w 0xe2c169821d08e6 0x93c15283b9077a 0x37046c8891d105a 0x214c502831d06ae))))))))) (q (q (q (q (q (q (q (q (w 0x37443d87df132a 0x1af4341865d0446 0x12fc5f58a8d0cfe 0x19fc38080ad0a66) (w 0x21444378861151a 0x1e541ab843a815b 0x6940cf882d0eee 0x29404680ad0356)) (q (w 0x1ed405587ff10de 0xeb414d418980c2 0x14241d68cc88333 0x2a3433f87010a66) (w 0x28cc3ca87550352 0xaec2f982f4833f 0x67c0cc83a51b82 0x28cc3ca81cd0176))) (q (q (w 0x218443781891cba 0x214405587ff014a 0x9820ccc0610f6a 0xea44d883c7014e) (w 0x1c0cc81f5193e 0x28cc3ca81cd0176 0x218443781891cba 0x214405587ff014a)) (q (w 0x8ba0ccc0610f6a 0x1c0430a853305aa 0x1a0c33f83fb115a 0x2a3453f8a61123a) (w 0xf4074419f81ba 0x5ec0b880a70102 0x6a43aa829500d2 0xd4c08c83a5033e)))) (q (q (q (w 0x21ec0e68199063a 0x28cc3ca80bb112e 0x218443781891cba 0x214405587ff014a) (w 0x67a01ec0610f6a 0x21ec4168cfb0356 0x67a040c8970ffe 0xf43bb81a50656)) (q (w 0x62444b8e5d0102 0x294430887b10a2 0x1ffc43780610f6a 0x1004117403d8156) (w 0x185430b853305aa 0x1a0c33f88ad0e02 0x2ae0bf8a6114f6 0x195a001c0010005))) (q (q (w 0x436341198002 0x66600083dc8313 0x251210ec0010d99 0x436942238002) (w 0xa56000868c84c3 0x14a15dc0010c95 0x416d40538002 0x476000811c8587)) (q (w 0x262164c0010a21 0x424e40998002 0x36600080d885a7 0x1942047c001011d) (w 0x424c42db8002 0x8b6000822c85eb 0x110a184c0010911 0x46c0bf40018002))))) (q (q (q (q (w 0xc5e1ab88528623 0x621acc2a505f9 0x2b2400c437d86ce 0xe963008c1c8717) (w 0x30b21eec17d0bd1 0x180421a415982b2 0x105e0fb8cd887fb 0x211a085c1a70215)) (q (w 0x27a407741a78992 0x1432684550aca 0x149c3248527084a 0x275c37d87b881df) (w 0x25e406e8ba8884b 0x10d62d087928857 0x88a21dc32b0001 0xbf44d582ad0576))) (q (q (w 0xcfc5398b1a855b 0x316a221c60b0be2 0x2cf430a44898426 0x84c225448b864e) (w 0xae01583ba8933 0xecc357859306e1 0x247400c43b38d02 0x12762ca88170556)) (q (w 0x100c00a850d05a5 0x40407f85330a6e 0x12c35386750e0a 0x6945b882fd14f6) (w 0x4c400042d3819e 0x23b42998537002a 0x197c382810102fe 0x606781a50cea)))) (q (q (q (w 0x4c428685c314d9 0x1a6c15d81990562 0x127c05c866b0cda 0x3fc20280170122) (w 0x5616a81a50202 0x143420082ad0131 0x14cc29b8131003a 0x19fc384817f11da)) (q (w 0xb5400a86710cee 0x1a9c35b861705fe 0x33c16980010e5e 0xf4a00ac4cf034a) (w 0x694338867f1146 0x1ed409983d28123 0x143428588c68133 0xef42998253044a))) (q (q (w 0x19fc16e86bd0e02 0x29840bf82210806 0x24408080ff0132 0x20b426787b5034a) (w 0x28740db4091813e 0x16f411d83608133 0x89614883cf143a 0x14ac11dccf117ed)) (q (w 0x65c6bb841f030e 0xa4c265425381f6 0x96c0168bf6855b 0x1e1420f85dd04b7) (w 0xac60dd81af032e 0x96e20f818704b5 0x61c19489f91d41 0x94c158825b083e)))))) (q (q (q (q (q (w 0x3a9a129c1bb032e 0x9cc14782ad0b42 0x28c09c89ea84b7 0x94c12d8d77032e) (w 0x2620ddc0fb0376 0x3ec10a820b0826 0x36245c88ca5051e 0x3ec0cb81bb17b2)) (q (w 0x4e46a04099834a 0x107c051819317ee 0x4e60cb852b030e 0x384a0ddc29d15d5) (w 0x6a45d689351cc2 0x1dc09c8d89032e 0xa6209cc1391b12 0x35dc0dd834d128e))) (q (q (w 0xa620d4c1970272 0xf3c1e58297074e 0x35dc0cb81bb0352 0x16843a941a98272) (w 0x1e520ddc1a90eaa 0x6ec0d98253886a 0x2fda09cc1390352 0x61e0c381eb083e)) (q (w 0x309404c8117032e 0x63a0d4c1390362 0x43c3da418f91b6 0x20140d587a0821f) (w 0x45617381148377 0xdfa12dc0cf14f5 0x96a14bc25704be 0xba45fa425b8656)))) (q (q (q (w 0x23a44e883708533 0x96e155825a853b 0xab64f688f10be9 0xbea039c3a700e5) (w 0xf24136831d0406 0x27b41b88383047a 0xac615586a70d6a 0xebc16ac0e91441)) (q (w 0xb341a48d3285bb 0xb9e0af8272859b 0xba641081331009 0x82c10a80bf03f1) (w 0xa141418c24817f 0x2f746708076850b 0xf34142c28f050a 0x1e8217dc1971cc2))) (q (q (w 0x39944b243299ba6 0x96413682030652 0xf3c0db831d0752 0x39841c18433143a) (w 0xa1404f803b032e 0xe3a136c1971cc2 0x42142c2ef05c6 0x21aa006c009001a)) (q (w 0x6ec40640119d2e 0x9d411a830a8377 0x87c19c423584e6 0x4dc09a870685c7) (w 0x6d43c981eb1662 0x20ac70b8ea71d46 0x4de1d68135832e 0x4dc0cb828f078d))))) (q (q (q (q (w 0x25fc6b341b5826a 0x4dc14d81b5069a 0x2643ba4137826a 0x1dd209bc1a9026e) (w 0x6cc0d7875300f6 0x65c09a81370f26 0x22c63a8d6680f7 0x107c0f589370e0e)) (q (w 0x199a045c1c71cc2 0x16a41144137818e 0x18fc44985e30586 0x8741d6871101aa) (w 0x14cc24a85090a1a 0x24a438083fb0972 0x19fc5308a7f115a 0x205446881330d06))) (q (q (w 0x21dc4c787930086 0x1ff442780dd00f6 0x217c04587b3013e 0x131418b889281ab) (w 0x154406a84bf035f 0x13146ec40d5909e 0x199c01387931466 0x27c3fe884f01aa)) (q (w 0x35642f808b0f66 0x143c18e8a830f25 0xaac0998e95123a 0x35423d8043102a) (w 0x213c06e807b10be 0x22c3d9809f0ffa 0x167c2938b1e81ab 0xce46608963098a)))) (q (q (q (w 0xb5c128821f0c82 0x27b41b883010706 0x1a0c18e86af0cba 0x1f6c546891d0d02) (w 0x3ec1da807b10ee 0x22c3d9884f01ba 0x27c3fe88150556 0x31c2cf41b381aa)) (q (w 0x30c1348445085a 0x5d40bb86410c7e 0x1e4c0e683ad1a9a 0x1ecc0d9811b0242) (w 0xb8a0bac8150116 0xa9c1808a3d071a 0x1abc32e870113da 0x3b7434086830cfe))) (q (q (w 0x147c3c981211bda 0x21dc3ed81750a12 0x37407d83b500f6 0x35404587b3109e) (w 0x27c3fe88150556 0x114c1f68a2e81f7 0xbca0bac4570a5a 0x308c29b83fb003e)) (q (w 0x30ac02580dd145e 0x1a9c38286eb123a 0x3ea0bbc2ab155e 0x39846b340fb8086) (w 0x3ec4c881cd126e 0x13144ff41b38a12 0x359c4498cc11632 0x142407d899105be))))))) (q (q (q (q (q (q (w 0x1e4c6f68683115a 0x37402188150366 0x1ecc04f87fd109e 0x35f45dd41b38116) (w 0xa2429385691a26 0x35407d81b303ea 0x3520d9c09f0086 0x22f444741b58a4e)) (q (w 0x254c229889302f2 0x15a4443422987da 0x1c0c45681b50452 0x1b8c24084970922) (w 0x7c3ed804b0006 0x26c07d84bb167e 0x137c3848469151a 0x1c0437284b901aa))) (q (q (w 0x3740d9807b0a66 0x22c3d9809f0ffa 0x6bc4274003909e 0xe00184bf01f6) (w 0x1c1437a408b997a 0x199a04dc6a708ae 0x180409b40d58522 0xd6429f40fb8c92)) (q (w 0x31cc38485e30d52 0x96c3d941378a66 0x276c08d8149102a 0x358440a41498a02) (w 0x178c3768a030d52 0x34c1958737159a 0x27c3fe80030eea 0x85402189ea835f)))) (q (q (q (w 0x11cc28081490e0e 0x213c077807b035e 0x1dd407d88930ad2 0x52604f87fd0006) (w 0x1424299839918e5 0x22c03d85690292 0x34c07d88930656 0x1ff40018775109e)) (q (w 0x24e46894149813e 0x26ea0d7c271199e 0x115c1018a510aa6 0x34c0d785bd04e6) (w 0x3542d1888f0086 0x1ec4278149110e 0x1dd407d88930116 0x22e04f87fd0006))) (q (q (w 0x22a06acea90ea5 0x305456e408b8a4e 0x3ee588852b157e 0x29841d6845f01a9) (w 0x1ec51981330f26 0x1dd4069808b10be 0x35604f87fd0006 0x205406a8cf30f65)) (q (w 0x223c33386010086 0x35642788931bb2 0x8ac11685550d25 0x28f430b8403002e) (w 0x1c04393810108ca 0x1bb437286770d52 0xcac069834114a2 0x3584099819e8293))))) (q (q (q (q (w 0x28cc00080150d4e 0x5241f680fb0f66 0x21dc3ed80d50656 0x34c045885f00f6) (w 0x1ff40018775109e 0xeb44b1408b813e 0xc65e808a81ab 0x22e21781888007)) (q (w 0x1b1407dc2bf0c7d 0x14dc45c87090bc6 0x185c22b8a588367 0x1af43938537139a) (w 0x358435386a10e0a 0x16ac447860d05ee 0x6d6001882b00f6 0xc02114c8d905fd))) (q (q (w 0xa64167422b8556 0x168465e42518192 0x9a6295875c84b7 0x12fc604825b17d5) (w 0x13c420425b9972 0x13e2788107133e 0x841c582491d31 0x175c027429b8032)) (q (w 0x18b2020c04110a6 0x13e323899f166a 0xeda153cb6110c9 0x2c5c14d853b0b8e) (w 0x1e2414dc0190716 0x643d38045131e 0x41215fc845108e 0xef41db853b04ee)))) (q (q (q (w 0x143c29987090d8a 0x114064829b0f12 0x214400c8845057e 0x27c40f83350b56) (w 0x2154293852b108e 0xa942f185c8820b 0x14243cc88fd1596 0x1ba474081430236)) (q (w 0x3442348a390e36 0x8343dc86ed0dce 0x27c43988650a56 0x155a14dc25b020a) (w 0x19dc04742bf88f6 0x4bc16bc6c508d2 0xb7e37a8a610e12 0x12ec29d83ed14ed))) (q (q (w 0xb7c22b84370dca 0x21643d4880b10c2 0xcd42d582bf0f96 0xafc72642e38252) (w 0x27c1718ea1066a 0x15ba171c52b04b6 0x12d41f6853b1912 0x1544184850913aa)) (q (w 0x27c3d1879b0c8e 0xcd465287a908f6 0x34404f8d870f46 0x96c082829b05c6) (w 0x1bb41fc42e38a56 0x84c53b83d107da 0xcd415f8e4d0a76 0x4a475042ef84b6)))))) (q (q (q (q (q (w 0x41404f82ef05e7 0x261a177c29b04b6 0xd9c3238c891626 0x3240688309808a) (w 0xb8c12d810505de 0xb5c37642e38a56 0x24ac19a84b90262 0x1eac411847b01a2)) (q (w 0x1f3c43388570a56 0x41404f829b05c6 0xb4a082c52704b6 0x23f402182a51366) (w 0x2a34451811b1036 0x1bb451984690f32 0x14ac10687b901a6 0x219444187e71006))) (q (q (w 0x836082802104b6 0x112438e86e5086d 0x14ec7268be307da 0x191c15f87f310c2) (w 0x96c4d485ab0042 0x10c3f5429b859e 0x1e7c3f9892b0266 0xb4e010832b1366)) (q (w 0x151407c87bf0029 0x24ac02c84e50266 0x3e623d86e91d02 0x15f437a842f02ed) (w 0x202c6b086a70e0a 0x3e43e588590fe6 0xb5e4f38b6081f3 0x3e43cf87a90f42)))) (q (q (q (w 0x2094740801485c7 0x1e8c41087c30fda 0xb4c17183670086 0x8412d82cf0536) (w 0x836295820d020a 0x19c4234808f00fd 0x19ec376880d0d7a 0xcac0d381330262)) (q (w 0x1fd44958255059e 0x215c29587ab10e6 0x96c10687cf10ce 0x41629381050042) (w 0x34ac376807f08dd 0x27c01d832b0a4e 0x21cc5ec81a301a2 0x55c04c852b0f56))) (q (q (w 0x239a03fc25b020a 0xcc407f41058746 0x19b41b680b9070e 0x1a6c0cc8261055e) (w 0x8b423a847d085e 0xfec25c832d0a66 0x19cc49486bd0e02 0x19fc38a8a610d5e)) (q (w 0x50c09986810d06 0x1f9c44182f71036 0x3444c7809f1062 0x41205cc7b910ca) (w 0x263c3cc80b9008a 0x219442a87b901a2 0x27c17940b98a56 0xa6400982848287))))) (q (q (q (q (w 0x191c0868c9106ca 0x3440484199813e 0x640cc80918f6a 0x68e19a825b0b56) (w 0x16ac0d1819910c1 0xbe20d1c33504b6 0x2446528bef01a2 0x393419a85ab0032)) (q (w 0x2e40a1825b0346 0x209a048c07f04b6 0x29b40a1c5e308e6 0x48e28781230e56) (w 0xcd409181050f11 0x27c40f88450f4e 0x18940a18a1a8247 0xb0431486ed0e62))) (q (q (w 0xe0c44e4143866a 0x1df42878309172e 0x1ea40a18045020a 0xbcc02281230286) (w 0x1fc05c809f0122 0xd92022c52b04b6 0x8c404f810d1922 0x11629380448123)) (q (w 0x24b205cc52b0f55 0x34409988a31cea 0x211c435852b0f56 0x16840cc886e820b) (w 0x96c406810510da 0x208c439833500fe 0x4160228857013e 0x1fc08281430171)))) (q (q (q (w 0x1144118873108e 0x2f62022c527013e 0x11404f80b98a56 0x249446c8eae808b) (w 0x1ee400081330d86 0x200c40d80d30a56 0x96c43288830fce 0x41602289a90042)) (q (w 0x1e8400ac15b0029 0x1fac3df880f0382 0x1ed42ca80808247 0x1acc01a87128287) (w 0x2e5a01ac25b05ba 0xd43be850f0712 0x5241f68975060e 0x1e7c3d68ca50b5e))) (q (q (w 0x136c091814305f2 0x4142d583b50c8e 0x1fc4d4825b0042 0x2e5a01ac045059e) (w 0x941b486730876 0xbfc17e83450d82 0x1a84372812f0212 0x115c5688437151a)) (q (w 0x1fcc405893105be 0xd43e588590f52 0x26a4010825b059e 0x284201ac105008a) (w 0x14cc09b870108e6 0xd62958034820b 0x1c442d485530485 0x11d4286821d0586)))))))) (q (q (q (q (q (w 0x1c041fd84b90a66 0x1c5453088ad1252 0x228c09986830cfe 0x1fdc3f987eb0f3e) (w 0x151a0a4c32b066e 0x4cc34180ab115a 0x5c21d40ab9146 0x1c0408082ff0a66)) (q (w 0x1b9409786770d52 0xd1453f85430dda 0xb84201822e802f 0x40429985471436) (w 0x19dc380872701fe 0xd1452886ed0dca 0x1acc1f040ff81a6 0x16ec13985090b36))) (q (q (w 0xfb422b853312ea 0x1e6453f8a610e02 0x225c44682910cfe 0x1694451898f0266) (w 0x206c44987b90b42 0x191c43288031062 0x295c30b41018042 0x298414888ad08ae)) (q (w 0x2ea445181330d06 0x1fcc3f587ed0f3e 0x264460b8d388347 0x32943be8be312ea) (w 0x143c1f687a312f2 0x191c09180ff0156 0x142401081490346 0x16bc4c8830681ff)))) (q (q (q (w 0x5c1f689750c8e 0x208440589311c9a 0x3fc3e588590f52 0x5240d181050a12) (w 0x96c32382cf0202 0xd4022802100fe 0x8a475740178a56 0x1ee400086c30d4e)) (q (w 0x219444187e71006 0xd616789a904b6 0xfd4019841907d1 0xe8c4b7827f042a) (w 0x1e043fd80338c8e 0x1ff45d4898f0b4a 0x1fc12d87f30f3e 0x11400b80f3059e))) (q (q (w 0x2b4401983f281ff 0x40404089788203 0x6cc643845709c6 0x143c28485ab076a) (w 0x2b4454641018042 0x115c2718ca50cce 0x14240d98c870202 0x472080c021020a)) (q (w 0x2c7416480d9003e 0xd143c58ad107f6 0x6cc4ea803308ae 0x393442c87cb0a12) (w 0x41408087a91262 0xb3c079803501fe 0x5c010807f04b6 0xd629580451352))))) (q (q (q (q (w 0x20c206cc0431041 0x11452340ff8086 0x1e8a080c035002e 0x1f0c41280b7002a) (w 0x14ac1b380430656 0x5c03f80ff0202 0x5c01a80d9006a 0xe0c13f8178802b)) (q (w 0x67430f8ad10f1a 0x208c3d588a30266 0x1684168852b10de 0x34c42b880d10da) (w 0x5e01087f50656 0xfb41018bbd17c5 0x1e7453f892515a2 0x215c323878d1312))) (q (q (w 0x14ac3d580d30656 0x8545de8ad0806b 0x35b454686fd07ea 0x1eac01a83ab0236) (w 0xb44295886f1046 0x5c43685070b42 0x5443987f50656 0x8403f825b0c8e)) (q (w 0xe7c0d64015808a 0x5201ac1a1002f 0x11604c80158a4e 0x11429582d117b1) (w 0xe241724015802a 0x12e2022c6470a1e 0x22b432e89290916 0x355460b8b8680ff)))) (q (q (q (w 0x16943bb87730a0a 0x26a43ad85090b42 0xafc4c786e9063a 0x1dd43b5877b04b6) (w 0x6143b7852b0eba 0x26600a85270eda 0x2694128836517e9 0x16842d287770ee6)) (q (w 0x1dd404c80c9059e 0x26600a852b0ece 0x3cc05580330ec9 0x1d6c0cc87631366) (w 0x2643bd825b131e 0x1db43b381850ede 0x1ddc295875d0a4e 0x1dd42d287730b42))) (w 0x2441df4033802a 0x1dcc01980c9059e 0x14ac2d085a50eee 0xce04c80150eea))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,71281879755114352782148243267682295833),(1,12952879201),(4,98967590600839),(6,54408008319311277563445281),(7,98967590600851),(8,1035933478015516705),(9,1728663),(10,136354408366105),(11,6899861498672421486706),(12,1523798),(16,1491030),(17,8486502173637977514081),(19,132504104444057),(20,136351992594552),(21,284745856294081232413839851546),(25,136354408693912),(26,8375664074963968802930),(27,14228750536),(28,132505983500321),(29,12214255649),(30,1080944732324888602),(32,9187482970184066859122),(33,1581243),(34,303562280426482317781604067737259405975578),(35,16711991398),(36,708176664100139236426242064415),(39,9187482970184066965658),(40,9187347830307059146785),(41,19109802627395240610011181250072821792),(43,4462657536922256616090412386558096),(44,36573843362474465589395478),(45,7822311287950268309643),(47,103671661217704278774513686),(48,131952066846832),(49,127005874872384),(50,999886538988003467),(53,8892371094353166794928),(54,1121523315305422962),(57,132504104640665),(58,1040430481446068370),(59,869281600038445086),(60,1121518917392867442),(61,7114334241),(62,6862900447730471485473),(63,1042382087327481035551121268758),(64,2765619107595204950145381918234197714673066010),(65,8154420248466060157078),(66,1121523866068074662),(69,30226576990133590732374044),(71,29233222134314316329594321042099601097795785900042),(73,213862125977699),(74,9003029044096224927858),(75,8228090130621636223126),(77,11474816119501614219289),(78,1121515066619011186),(79,1581239),(81,10738720922),(82,131956093378672),(85,164715609056293214607369159134857245483030),(86,41377089686886698591635946963743227922),(87,1017933375104016498),(88,29318849468124207614500886),(90,121510733349021),(91,8228112634874803667008),(92,122608432644129),(94,9187496484833320444018),(95,8523238031952362840218),(96,56826191963904516446953612),(98,14564114486),(99,16712081601),(101,1108012515215155369),(102,99516406693921),(106,132504104665245),(112,609134811680707392449539031154),(115,136903761952921),(116,14832697501),(117,131956832157786),(118,126034796857414182844719159),(119,1794187),(121,100066162573463),(123,1121520564580032626),(124,163143958738434756716927394128416786034158370822496278),(125,96723068571136747075199008),(126,5030513006901506387877722153680928),(129,132505849405495),(131,1099003116198985896),(132,6491138682434297600114784385359897),(133,68312167945452498931728498),(134,1085494516138827890),(135,8855301933377975492641),(136,779206302714044447),(137,842259996099223582),(138,65288783476259050132545686),(139,105563317084184),(140,1823976541990764550),(143,39881261889498400266438196854298173472),(146,11806461178465904492561),(148,15503646784),(149,9150566931048664883227),(154,105560230600737),(155,2765578261912896728989583330810762017353498646),(156,106112536551457),(157,9150449851753615007760),(160,98968060395688),(161,22655951764810948106870121524594267815397166874711),(162,284745856257174233466464870422),(163,1040434329803808883),(166,8191340769209044123762),(171,704545),(172,86871888822305),(174,1040451924674535578),(175,12081045649),(177,16107372568),(180,132505111232681),(181,16175136913),(182,8486502175290533290081),(185,1035950522392551538),(186,36888409600324313771947506150050029590),(187,10505658187620803681588654651823965248114730991647),(188,16174973137),(192,859166961513258265664530341919),(195,87971601817753),(196,30226576990133590396829724),(197,864793393505976353),(198,16174653597),(199,4503170349348655976491721879011392),(202,6863008547320701903000),(205,86871888756769),(206,26296534919090934823247901),(207,1349350269887736214376939605601358411091664922),(212,9664471073),(214,846779545558401138),(215,74962293196215708749873328),(216,105563586428961),(217,4462429723612572668230359314784288),(218,2454456320291001043248023547076630),(219,98967859069096),(220,1085487369917145244),(221,864793393640194081),(224,65893320069447221126840375),(228,12953485489),(235,842272646657925267),(238,284758249185828961997027688479),(240,134155117068476),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(245,87971601784967),(246,14905419600110310195234),(247,92918531571846),(248,95117554827398),(249,99515601338502),(252,6936818037214623776902),(254,36574175444400187866800160),(255,67404514350056843261575318),(256,73752813929218680074698866),(258,1324114368224616454),(260,135801901146166),(263,11584848044704326213661),(264,1499271),(267,537300737024868226915453100054),(268,1035927981128999046),(269,1860004240370647062),(270,1824012830304206920),(272,19647258430245742634549270),(273,1747451636638908488),(274,74962293083605374415929496),(275,65893357062023359596052636),(277,11437499272096353927190),(278,14315123814493904920648),(280,100617462112370),(281,1121502420288798744),(282,12416614566),(283,1112498521582665895),(285,8191106557836413517962),(291,98967590625448),(292,842272097640358027),(294,102266125508746),(297,16107405340),(301,1245273),(306,240186967199498103152007438358),(307,136903963025522),(308,122605747290136),(310,539800194772803118437390622753),(311,130872492159033435205402646),(316,7870367244415686452791706793541649),(317,9113727521837480018120),(318,1080966725510234145),(319,117110606110834),(322,1108000969470681202),(325,15503532177),(330,1769969634775760968),(331,102816216883354),(332,127005875413142),(334,777520040886643778650464731162),(335,7121163875263953641502),(336,72845455197978333260431505),(337,8228076619823291138216),(339,846825948315337126360306606102),(340,869291496448450713),(342,299616248522722925113529073690),(344,129362183934674533876162586),(346,8228072115122340020338),(347,102816485367922),(349,1751918947952836614),(350,136905640812658),(351,20106906153539146450547647743141347350),(352,102816619585650),(354,102816350888050),(355,837769598330101906),(356,15052993577442286829597),(357,16174620807),(358,1121523315775037609),(359,100066162573335),(360,1581152),(362,1085477473977016477),(363,284753715345052498620337020950),(364,134704470073458),(365,1254459670602641915910),(366,132504574402717),(367,9135466939254122107373613117001444179679960571926),(371,12080955537),(372,8043645209524696244251),(373,12081004712),(374,136903694672053),(376,544759813944144032382082695302),(378,3166841946426044148029137236295895989476368410),(381,7121289976053519622177),(386,1108019663919792242),(387,9076779967951456764018),(388,8228090130620696674334),(389,98967926169768),(390,1441245343609454624),(391,981890282486972449),(392,1288114707726852118),(396,12483747975),(397,126456388042891),(400,123617129618052973334986786),(413,66800678634040638034854036),(417,1108019663920054386),(418,12618009843414642122777),(431,14228791441),(433,792347518684199853932508037176),(444,6899906535768945041547),(446,704571),(455,1108019662846050418),(456,247606446115877201146695401500),(457,1035947773277847711),(458,53199119357155449502834823),(459,19647110820264355939172374),(466,1121528813870399654),(472,299616249703454172812820086813),(473,47688224791941319975341748846529298454),(475,1884246),(479,127005875388566),(481,864791191664459833),(482,74962403822613863385702514),(488,1950149902479065120),(490,511804786755282129721090455014657052999714),(491,4421956529798799172582221770121238),(492,18136064199188913963876374),(493,1085494517749383337),(494,981886983817388059),(496,98967590600871),(497,135255433470067),(498,27505276271257128777539606),(499,1121528812595151024),(500,1085484071852146845),(501,1085495068377948360),(503,103375185313602399407587400),(510,9187564043223227007144),(515,75264155648660805281267808),(517,74962477695182193261084838),(518,1099002567986659442),(519,106115020087449),(520,132503232209073),(522,9187586568370941001880),(523,15235154089),(525,1085494518286459016),(527,10738720915),(529,1099004767882682482),(530,5030513005692654229136397750763550),(533,1080963976730959895),(540,132506051051718),(542,15637840044),(543,15906513073),(544,119861331779699),(545,9187586554074739679346),(547,98967925956747),(549,16174596241),(557,1067467472507240593),(558,11812577419),(560,122060422037675),(564,3547423),(566,1121531560098963608),(568,106114684649632),(572,1085462628690796689),(575,15503646896),(577,120410819158130),(579,120410684416114),(580,1121528813870047413),(582,3691789782860442530717326695989278),(583,131956831666206),(585,40877493286866794838342464823359701023),(588,132506654793873),(590,4868318102952823195198354429837343),(593,1108013067185733747),(594,106113475756062),(595,15200626076826783178769),(596,1121522766019141746),(597,1121499673187950706),(600,1044962122109862003),(601,1121528812863488158),(603,132506722107561),(611,1080969474289303585),(616,4868238865723254535751849076211744),(621,16644776088),(622,819754099772031030),(628,16107946098),(630,842271545871089778),(633,284755528844462396549617623062),(636,2547993),(637,1017936123883069554),(639,1108013067185963177),(642,16174735529),(643,1884256),(650,16644882552),(653,1117025213437550707),(654,134156593627341),(669,1859699),(670,1884387),(671,1117026862100791410),(672,9150670550679036493991),(675,206716307021912),(686,1112509519048122522),(688,981870487116668955),(689,277330306866150144393750085666),(692,15503966322),(697,7852499005),(708,1080992019110232232),(710,1117024664621220008),(712,13651113095330942828587),(718,13758734493),(725,36574175444400737622622240),(727,1974445),(735,86748618348615918531379222),(736,131954348826738),(742,68312389427989571186147442),(743,1121499123901980838),(744,134705409581170),(745,16174768301),(747,16712114290),(748,16443416690),(751,1117028512710443123),(752,999886538786676871),(757,136905641074802),(758,134704335569011),(759,14899667058),(761,16443154546),(762,11806461178467179749408),(766,9187564043225643262066),(767,1108009767442727026),(770,129757070663794),(787,136903963091101),(791,96721149956649937485103136),(793,1121528261228503154),(796,136355549880529),(801,1040428281550266507),(802,1107989424464371878),(807,9076635854963142369395),(809,8855279414832968810608),(814,3449143),(815,3514655),(816,3547451),(818,74355800923858063028699251),(819,1966310),(823,58035339135439730027274273),(826,3514649),(827,3547417),(828,3416349),(830,1589867979603378208),(831,3383583),(834,1116998272918749241),(835,846779546565165170),(839,9150404801458388541468),(840,16174915760),(843,120409409445952),(844,3914940843157395123115444261830678),(847,842273747243294867),(848,3383607),(850,29319845686869884500394006),(852,3547447),(853,1121523863517569138),(854,3383611),(855,3416379),(857,120958427046002),(860,15237960912789815353375),(861,711649014735487006),(866,3547457),(876,32040223946946570214768650),(878,1080944184179867760),(882,3383639),(884,284755528881373903497283764246),(888,3383643),(891,3514715),(892,131956831862838),(894,135255434215559),(895,1116972981198831736),(898,3514721),(902,103366643654795),(909,3416435),(910,846816880043695580120248672326),(921,11806208973589243494429),(922,75262753488934623635546208),(924,14899789905),(926,1080969475833340048),(927,571983612040409045366091284506),(928,14698545357),(931,1103504516534673574),(932,1121531562716274869),(935,16643981425),(939,16644964472),(944,8191345281052122964082),(952,810742502202212376),(956,74355800919345115539062899),(959,1896081970556502072),(974,86441553801710807428620317),(987,842273196212314227),(990,819735405792378934),(992,837768498281513018),(994,864771402066083904),(995,132506654679185),(998,981883686357368922),(1004,65288783368158364753363089),(1006,8486502164842085818465),(1008,846779544618819698),(1010,134156526518476),(1012,1085458780467200152),(1016,842274297670320242),(1036,9150666027836680536179),(1056,1121511768487010418),(1073,9076816017639599128690),(1080,131954013282418),(1087,74962293133148819010527347),(1088,132504104575091),(1093,103371201222221288081719318),(1100,1085489569947107504),(1105,10551947470165694996502),(1107,8523413677836462268531),(1109,132506990280849),(1110,3449209),(1113,837722313356206107),(1114,26599578134303431016497166),(1115,9150449853955188408377),(1119,2892063),(1120,3088695),(1121,8855148803293056737310),(1123,594245071879327059109264850984),(1124,8681480432176133911903036615426074),(1126,119860392173706),(1127,8855419025868775497821),(1128,86441553801713007995387935),(1129,708131022280062442320593084447),(1131,846779544820039794),(1136,16108011627),(1137,10551947470165694996494),(1138,864793393237540897),(1141,9187564043225642999922),(1143,16375980203),(1145,127558852821175),(1149,103914385440826),(1150,102816283861146),(1152,1117025211356913779),(1155,16107651130),(1157,80273610948704),(1158,6862904954082770862138),(1161,127005875372202),(1162,1121528809910419486),(1164,36574286084320138514333728),(1165,7084369463005371957271),(1166,26296202859679909463449626),(1167,19647073926779507122053142),(1168,102816485187731),(1169,2810167),(1172,3449175),(1174,26599578080260235488083990),(1176,16107913306),(1177,819742004003135622),(1183,136351656386614),(1187,132504104575136),(1189,1103481976277581939),(1193,16711925874),(1194,14698520691),(1195,842273197487636595),(1197,103366643826827),(1198,122060422037642),(1200,10671571094),(1201,132504104698040),(1203,131953946173554),(1204,3416411),(1206,12765664863547799822362),(1207,102814874386546),(1208,1103484724587069579),(1211,91819892490375),(1212,16107421726),(1214,15503646890),(1215,106114483200145),(1216,8486484121853924925523),(1217,8486340029205837258813),(1219,6125030681486037565470),(1220,981870487116439579),(1222,9150670557827942449320),(1223,3579078226246335963158),(1225,8486340030308973068315),(1229,127008492880007),(1231,102816753819802),(1234,16175128745),(1235,132506654687401),(1236,1116992773347090489),(1239,29319845736440270149992480),(1240,455612715245090992391564951686),(1241,1116998272919207993),(1243,12282306705),(1244,122059750563975),(1246,102266461053066),(1247,12483608714),(1249,574474001922593828808655323251),(1251,19647258443765338347929626),(1255,1359915),(1256,352295),(1257,1035911484024758359),(1259,9150449851754554531870),(1260,8117414168679427555466),(1263,1117012562409136157),(1264,1548461),(1265,12416622685),(1266,1392809),(1269,12483608731),(1270,11585073225236054728730),(1272,1117012564825276509),(1274,26297162157928486757777430),(1277,132506722107441),(1278,136903896244412),(1283,1396207697464320022),(1284,1121518917258748057),(1285,1108018014988288201),(1287,131956831944768),(1290,999886538987978891),(1291,7084401006900703273116),(1292,240188176162134633739417026586),(1294,106115020226720),(1296,1085488469898657973),(1297,1117012560395837527),(1298,86446239720617418101612566),(1299,1562782060006227994),(1300,299616249703454172813558284317),(1302,12987016787981636984849),(1304,102816552427635),(1305,29319808829440772280672285),(1308,10551929440923711389721),(1309,6899902037666875465782),(1310,12987052816778924843040),(1311,27808651491856696322809878),(1314,16926990841650492131688462),(1316,1112521614749917393),(1318,1121528813870252208),(1322,1121530463204991160),(1325,284752808613717738307371589657),(1327,134702725243050),(1328,29319698112917294823981078),(1329,29319698112917294823981070),(1331,136904701657257),(1332,122059750596747),(1333,1562802403186245664),(1334,29319845736440270149648410),(1335,103916399558752),(1336,8892330530616881914001),(1341,16926990841650492131721238),(1343,26599578080272879938953242),(1344,12618469225971206258775),(1346,7674638256168789745799),(1348,1544764912113598486),(1349,1000285777286429109445917474850),(1350,10551929453568162258970),(1352,12483666086),(1356,9150693078025170075814),(1357,1121530463808970968),(1359,136905372598441),(1361,12765561280205473407007),(1367,11437373169657520209951),(1372,1121528814205984976),(1374,13960298655),(1376,27808651527870649867649046),(1379,999919528095219866),(1381,134155184070813),(1382,12618009843415447429145),(1383,15503966391),(1388,129754922918058),(1398,1819510327235371014),(1402,120409074057373),(1403,9150621010532305518689),(1408,16711999710),(1410,136904701657289),(1413,136904768413877),(1416,119860056285322),(1421,119861331779730),(1424,129756399468732),(1425,1121530462130856089),(1432,87421711761553),(1439,10551929453568162258958),(1444,108862389870731),(1445,12987052816778589241376),(1447,15503540359),(1451,34760233285634986286137366),(1452,130304208887976),(1453,1121523315305160857),(1454,2015451),(1456,12618090910408166268950),(1461,14899945673),(1467,15436488873),(1468,1121523315305357481),(1469,9187564037178396377293),(1470,134156526256305),(1471,16711925943),(1473,450657930411919904025178538010),(1475,120958292951208),(1484,126453636219014),(1485,29319808829428677921341469),(1486,12214657078),(1488,102816485294234),(1489,15436529718),(1490,106114214731921),(1491,100065758928919),(1492,16107618358),(1493,106115020095641),(1494,106115020071065),(1495,29319808829438021958082586),(1498,8486322015906839584791),(1499,470969905621178990970151087914569603039238),(1501,126456052400262),(1503,16174653610),(1504,120407194804371),(1506,135805188907062),(1507,896316391606640786),(1509,15436283928),(1512,103366643761299),(1513,1121528813870252205),(1516,105563720712225),(1521,4990044759108075033841701747089430),(1522,136355616964781),(1527,15436562490),(1529,824242854582894622),(1530,127005942538390),(1531,9799024774),(1536,299610809352780439751368302624),(1540,16712081624),(1541,136901815607389),(1542,11437499272096421175334),(1546,100065759912075),(1547,132505916514461),(1548,132506050961543),(1551,126458401448070),(1552,136905372827849),(1553,12617969311018801094687),(1554,105563720646689),(1561,842269897878888582),(1564,284755528844466903999347687453),(1565,10738720918),(1567,810742502202261534),(1569,864790096045736000),(1575,8486398574354611904646),(1576,102816753819818),(1578,8539466439748039542110470267093014),(1579,1121515066753458342),(1582,986380138353778822),(1583,12550774938),(1584,981886983817895994),(1585,6715317457704702402614),(1589,134156526256300),(1592,1121502421430018193),(1596,981884780364947479),(1597,15503589511),(1598,11812544647),(1599,8043645190834743615543),(1600,11812397191),(1601,1085466478122352670),(1602,130306759286922),(1603,4462429720892452689616495507144726),(1604,100616522416158),(1606,136901748498525),(1608,1515689),(1610,120409074057355),(1611,63169953157563434016129046),(1612,136905372786861),(1616,1099003118413635752),(1618,15436333086),(1621,132506721845329),(1622,1117024664621293736),(1628,16644243545),(1629,106114483200153),(1632,12953518253),(1633,7121253957702868254750),(1641,122060422062218),(1642,12987624847049795174432),(1646,846779544618852486),(1653,14564303000),(1657,2015391),(1659,136902151151761),(1660,1116998271308333089),(1661,9150666030035837517881),(1662,106114483200033),(1663,8043618185727237677083),(1667,132506990543017),(1672,127006076387463),(1673,1035949972569555115),(1674,549708248927542820059138899994),(1675,11812429963),(1677,9187564038827596390553),(1683,1116991675178483832),(1685,12618554794364461842454),(1699,16174629009),(1703,12282314887),(1706,127005942538418),(1709,127006546411689),(1712,11437499272096421175318),(1714,102816485359770),(1715,98967590600810),(1717,103366643785875),(1718,842259452384034912),(1719,14966013982),(1720,98967590600800),(1722,16107700288),(1726,102266393952391),(1728,131954281111616),(1732,86871620321313),(1734,1035926881885814886),(1741,16107004000),(1742,1966176),(1744,113643491624268673533354039),(1748,106114483224721),(1750,1121530463808970936),(1752,6973711525362110013470),(1753,10670530583),(1754,74960116241692341310070841),(1761,105563720744993),(1764,999919527893639322),(1766,12765583798204147130397),(1767,132502963724445),(1782,10551974491763392094230),(1787,36573585121568230725640221),(1791,9187586568368726409368),(1792,9187586537582132371608),(1793,8855301930079440609313),(1798,9150566947541339070491),(1803,105563720335393),(1808,12654876294568583880726),(1809,284753715345052498618726211606),(1810,1040455771018895529),(1812,9187528014428691398808),(1814,13960265887),(1815,8486502192885001748684),(1817,29319808829438023770046493),(1825,842273747645841542),(1826,9150666051479267631272),(1827,806231204919697542),(1829,15436316700),(1830,15436824666),(1832,106115490054317),(1834,131956831895610),(1836,16108011616),(1837,1080990366487117992),(1838,136355548889177),(1839,136351924822074),(1840,106114214789273),(1842,981871590654828571),(1849,136354877866097),(1852,869298092779962401),(1856,284755528844466903997535723542),(1869,58034269170230913495998497),(1872,15436611648),(1876,106115489833105),(1881,102815814008966),(1882,1080949679992610849),(1890,11806956639297712128032),(1893,10551803340134145040398),(1894,86871620378763),(1897,127248039242166956353658935),(1901,8228072115124017766550),(1902,284752505349182113926925770781),(1903,1400667868462891030),(1904,15827824379233628250182),(1905,12765664862997775466522),(1908,1085462078800461854),(1921,27506087995559712257204238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f8c3ad831d01a9 0x1db43b785411466 0x1dcc1488b5d04e6 0x191c2d085a50eee) (w 0x1dd43bd876b04b6 0xb3c3ae853b0ec6 0xcc04f80150a56 0xf2418e80aa8123)) (q (w 0x1dec02183ad0eca 0x16843bb82910122 0x1dbc519875b059e 0x1dac295875d04b6) (w 0x1dd43238b5d0eda 0x54019809f0ec6 0x8942358d888123 0x1dd40be85a10eee))) (q (q (w 0x65c019809f002a 0x5600a82690122 0xc32019c3830441 0xca048c8ef0d8a) (w 0x21ac40684070266 0x244384853310ae 0x99c2848415063a 0x5412d86470bae)) (q (w 0x36b42f581788067 0x95c6a7409197a6 0x11fc6aa80a901e2 0x191c221409997ea) (w 0x35628482668153 0x191c2eb83a11bfd 0x1de206cc35b002a 0x191c1f0800f01e2)))) (q (q (q (w 0xa647238d5481ff 0x392c7408e4c8203 0x33ac3f283af0aee 0xbb458584151bfe) (w 0xcfc12d86470bf2 0x6406880ff002a 0x193a07fc17d0422 0x2032082c6470692)) (q (w 0x3fc69588571c42 0x41400c80d104b6 0x5f404c40ff802a 0x39347118bee820b) (w 0x34412d8105023b 0x8d2082c0ff0032 0x474091c1fb0426 0x64068825b020a))) (q (q (w 0xcc09440ff81fe 0x191c05483070aa2 0x14ca082c01500f2 0x22fc00a825b01aa) (w 0x141c72680d11146 0x191c054830717de 0x344082801500f2 0x23a06ac0ff0032)) (q (w 0x19dc1928a390262 0x1efc40786c508d2 0x388c37687eb100a 0x23a07fc0d116c2) (w 0x4bc33a865f0d7a 0x358453d86a70d42 0x1fcc40583250556 0x3fc3e588591042))))) (q (q (q (q (w 0x9dc1f340ff81a2 0xa1436184a1077a 0x23ac6d6800119d6 0x1efc4078907064a) (w 0x96c3f5880d100a 0x600a82bd0c8e 0xa942ad89cf06e1 0xa141a1838f14aa)) (q (w 0x1abc49484b908e6 0x4cc45186810d06 0x64068825b0002 0x600a82bd0c8e) (w 0x12e400589bd00bd 0x115c2398b1b149a 0x23ac6d682df050a 0x202c42b8931064a))) (q (q (w 0x1f2c42c88210fe6 0xaf406886470002 0x96c00c80d501fe 0x281c1e84001802a) (w 0x31419282fc80bf 0xa141c7862d054a 0x197449484b908e6 0x5415e825b0c8e)) (q (w 0x3444518bee820b 0x13e4047411d8032 0x1fcc4058c7f0212 0x28e402587cb10b2) (w 0x1a0c08e80d10306 0x475081050d82 0x6406a80ff01a2 0xcc415400184b6)))) (q (q (q (w 0x12e423e80ad0b42 0x228c09986831252 0x5412d89311752 0x154404889070032) (w 0x1e41ad8647060e 0xc1c06884a9002a 0x3fc03c80010c8e 0x5412d801901aa)) (q (w 0x84419f81008003 0x7fa025c0150067 0xb34047c00f01e2 0x12e00a82110096) (w 0x262056c69f01e1 0x128a06ac17d0246 0x35402540ff8892 0x3a04283404b82fa))) (q (q (w 0x3c40eb8e4b1c9a 0x191c19f82b3062a 0x35600a821104b6 0x3c62e782070545) (w 0x3540788349011d 0x34400a83b70422 0x23e025817d076e 0x23c1228bbf0ccd)) (q (w 0x2ca025c0010096 0x110426c84ad0572 0x2e8402787b703ca 0x2d84498408f802a) (w 0x1a0c25889290aee 0x46c4968a3907da 0x96c29d8b05011e 0x3cc5d38021002a)))))) (q (q (q (q (q (w 0x432383e30096 0x299c175408f82fa 0x23e00a808f0a76 0x39342838c8d0dd1) (w 0x84000801504b6 0xbaa059c04b174e 0x199c2798457153e 0x540598e4d0a0e)) (q (w 0x23c0258ba70042 0x12e02580011462 0x8441df80ad060d 0x1e432382c10152) (w 0x38a4315408f802a 0x46c027899f0942 0x12e437684691472 0x191c15e884108e6))) (q (q (w 0x2e9c010801504b6 0x2ce06c8306815b 0x4323808f015a 0x5f400a804b00f2) (w 0x2b629e80ae811f 0x2b4059853d01ed 0x12c03c80010c8e 0x6293808f002a)) (q (w 0x1aa46468d610f41 0xc9456686e90dda 0x1eac019879f059e 0x262019c7a708f6) (w 0xb3461f8213046a 0xbfa025c52b002a 0xef46b082fd0722 0x1bb436286a90772)))) (q (q (q (w 0xb3c1928acd1d02 0x11ec019804b0f3e 0x1e6c3d18d6f0f56 0x96c29587a70f5a) (w 0x3292019c001002a 0xce00080330a56 0x1b141de82771225 0x1054299831d0e12)) (q (w 0x175c13388ef0a12 0x1eac00a825b0c8e 0x25e448a80148097 0x12c1ad8090811f) (w 0x1e44bc808f03f6 0x1e8c00a80330a4e 0x14ac65280010a56 0x1faa000c0b90002))) (q (q (w 0x3802019c79f1c46 0x28943e083ad069e 0x10c00a86471c46 0x96c5b086ed08d2) (w 0x230a025c09f0042 0x1eac61f848d19ee 0x31c04f82cf0096 0x14e4582404b802a)) (q (w 0x178c2fb85c509b2 0x2de41aa857f0c56 0x2d84373871b0096 0x5412d864708f6) (w 0x12e04f82cf0042 0x23e00a864708d9 0x205c4bf8a2d0e89 0x11a47118a25101a))))) (q (q (q (q (w 0x2d8437287010dda 0x12c4bc809f0042 0x31c04f82cf04b6 0x31c4988043002a) (w 0x7a2025c001002a 0x117409985a1007a 0xb44001828318f6 0x25e41008907060e)) (q (w 0x31c2eb8043011e 0x5403c809f0c8e 0x23e64c8014807b 0x266025803d0001) (w 0x2be35585771261 0x2bc183808f1261 0x191c02580790132 0x149c2958001002a))) (q (q (w 0x199c06380148097 0x1cd2025c04b0002 0x5646c48cfd18e2 0x65c000801500a2) (w 0x52000c52b0096 0x302c374404b9616 0x191c3a4804b059e 0x1db43b5852b002a)) (q (w 0x1d6a025c25b0002 0x14c284850f0c4e 0x12c2bb87770b42 0x1dac2a8875f002a) (w 0x12e12d80010eda 0xb3c1328457153d 0x1dac00a825b059a 0x23e000852b0eba)))) (q (q (q (w 0x23c3b880ff17a5 0x400a86470aee 0x1db423d804b02c6 0x1dac08b87670ede) (w 0x45e585270002 0x1284181838e8097 0x5e42b685eb0bfa 0x2445e9835b0892)) (q (w 0x15dc00086470ee2 0xfc4227408f802a 0x2c26c8179084e 0x33ac1428b1b0942) (w 0x23c15e88eb1b5a 0x5402580790c8e 0x45e5800102c6 0x10c3b2404b8a4e))) (q (q (w 0x1db2047c76b1c46 0x144167808f0a4e 0x5412d852b0eba 0x12c04f80010ede) (w 0x14401e804a80a3 0xf629580010eda 0xf43b985a30465 0x149c00a804b0002)) (q (w 0x81408c86948003 0xf662f82ea802b 0x2824000404b809e 0x1464598856809f) (w 0x12644db853b0815 0x18f2047c6470426 0xc2c048c7470c8a 0x102c04cc97d0b62))))))) (q (q (q (q (q (q (w 0x14ec47982730472 0xafa057c6470426 0x201445b87eb01ba 0x844058e5f1036) (w 0x4f44f88ac08167 0x349c15c8d650236 0x11ec01482451d66 0x24fc51184c501ba)) (q (w 0x7e205cc0210a4e 0x1bb434784690622 0x845b082bf131e 0x4f46318a6c81a3) (w 0x35615c8d650236 0x1c3462881d50229 0x1ef47598d4712b6 0xe7406880c901aa))) (q (q (w 0x2cc4d280b90a56 0x4323853b0dfa 0x11ec06287ed1006 0x2bc01085270fe6) (w 0x149c05989a51476 0x1fc15340d1815e 0x27645d040d59252 0x14cc08d85090f6e)) (q (w 0xe74341870302fe 0x24a406a888a81b3 0xf606c803c81ab 0x354341817f0236) (w 0x269405c80d101ba 0x191c29d86fd0042 0x2e629380af0166 0x34672e84c50e9d)))) (q (q (q (w 0x46c1058c5f07c1 0x1a0c06c817f1532 0x2ea421580d101aa 0x8429d80b30172) (w 0x149c2958647015e 0xa1c04882ea815f 0x23cc45382730b62 0x191c1b382130a76)) (q (w 0x2ce4538e448123 0x2461b380910a76 0x4cc441822d1581 0x131426180dd08f6) (w 0x2e61be893f1446 0x11ec4688c550d05 0x288c06e80f38556 0x282a07bc37d127e))) (q (q (w 0xb743c040ff8c8e 0x4063f9847b1c66 0x1b0419382dd06c5 0x388c06a88651042) (w 0xdf41b3810101ba 0xa1c6e787808203 0x1fcc26e847b1c66 0x1504139410586fa)) (q (w 0x1f34193828717c6 0x37471188651042 0x3dc07f8101020a 0x14ac323853b134a) (w 0x2bc048837d0a4e 0x4160fe88608203 0x3442158e231261 0x2bc1be80910202))))) (q (q (q (q (w 0x21ba048c5270a56 0x9cc2d08e250132 0x84c29d886d11e6 0x142456040998c8e) (w 0x29bc16e8a211312 0x37442b847b10ae 0x35c2057c8470fea 0x388a057c0af0ba6)) (q (w 0x3fc057880d01ee 0x21b42d0886f134a 0x2643fa80dd0a76 0x149c048884710ae) (w 0x24c410b89068123 0x32400c848918ae 0x84c5fa85cf0cca 0x149c00086470696))) (q (q (w 0x2be07486268133 0x3de0628c091751 0x13e0278a311acd 0x46c32988cf1581) (w 0x241c02785a10096 0x191c37e85271812 0x3dc06e853b14ce 0x24404c802108f6)) (q (w 0x2ae42cc80e68097 0xf4483404f8002 0x14dc08d8457009e 0x24a4234870102fe) (w 0x12fc5b086ed0dca 0x37429d8a670096 0x24404c802101ee 0xfb4494871c807b)))) (q (q (q (w 0xff42b384bf01b2 0x24c42e985771812 0x149c295803d1016 0x37429d8a670c8e) (w 0x24404c802101ee 0x29fc08d89c2807b 0x35c41f6806b0e92 0x174c2b384bf09a6)) (q (w 0x168443785771812 0x3dc01e880d10da 0x2c1404c80210c8e 0x244000853b14ce) (w 0x10ac0798930807b 0x14ec010852b1752 0xaac544871c8097 0x12fc06283ed01ba))) (q (q (w 0xe9460485670406 0x14ec01e804b0aee 0x191c04880990042 0x261a01ec5270a56) (w 0x4109830901ca 0x3b4c381404f8f42 0x143c1f68a3d0ace 0x7ca035c6471452)) (q (w 0x174c3868c3f1242 0x1e7c035877d1b62 0x35bc3d387a1009e 0x25e44d286470dfa) (w 0x320a027c53b0a56 0x2304606406b85ba 0x275c3cf85710c2e 0x15041018c890ace)))))) (q (q (q (q (q (w 0x38cc3be806b04e6 0x14ec4bc80ff009e 0x1e8c32387b9098a 0x1e9c6b7847b0f56) (w 0x2dea027c52b007a 0x134c07383eb02f2 0x25e45828c090aee 0x401e804f0a76)) (q (w 0x1ac41b8403d8a56 0x112c61980be809f 0x13a035c27d0526 0xaac7718c550b26) (w 0x1ac0dd81330302 0xc3c01d847b01ba 0x1684293808f0dfa 0x191c67c8e170a76))) (q (q (w 0xf46128dc302ae 0x15dc0b5404f8a56 0x13c70b85a1098e 0x13e295803d184a) (w 0x21c22d80670499 0xa4c23588ab04e2 0x13c3d1811312f2 0xf40cb8dc3184a)) (q (w 0x374115403d8a56 0x191c1a3864e809f 0x39cc72e406b8002 0x16ac3da408f898a) (w 0x2463d187b913ae 0x3b6a04cc0dd1c45 0x29b40648509170e 0x363400080bf9c46)))) (q (q (q (w 0xbb444640f38266 0x363407984bf098a 0x1ec442e89811026 0x131405f40f38032) (w 0x4cc23d8d670002 0xb747198792817f 0x2c2c2598581097e 0x359c23d80bf1126)) (q (w 0x16946528bef1c9a 0x1ac00c803d01e6 0x39a035c52b0a4e 0xa1c5f284b30d22) (w 0x14ac01e800100d6 0x297a035c03d0a0e 0x92c01440bf83ca 0x25c405f40f38dfe))) (q (q (w 0xd2c68d8b2301e2 0x39425f84c501e6 0x392a05fc001012e 0x3a0412589e506f2) (w 0x39405f8e4d1732 0x84429380970192 0x141c2e98001076e 0x5a2035c03d00d6)) (q (w 0x3745ce4097851a 0x145205fcca5176a 0x39625f84c50966 0x393465280bf1c46) (w 0x845f785270a56 0xf4283806b007a 0x14ac072850681e3 0x3960358021007a))))) (q (q (q (q (w 0x364175843d096d 0x2d84132892908ae 0x329405f847b01ca 0x3a84293852b1c9a) (w 0x8407885d30a0e 0xf4333803d00d6 0xa84005824c80d7 0x46a3846b08f2)) (q (w 0x1694295801081b3 0x141c035803d026a 0xf60218011807a 0x1ae50e8da9036d) (w 0x3961478ba503a2 0x32ec006c00f0019 0x65c73080cd0336 0xa3c03540f18002))) (q (q (w 0x65c73080f100d7 0x3de039800081e7 0x22040db40ff8022 0x2694008829101fe) (w 0x27c025890681ff 0x149c01e80ff0022 0x5f4008800101e6 0x26341ab8e50807b)) (q (w 0x9c40db8b5904b2 0xf92025c0010522 0x2fbc05f8e4d047a 0x35f44b183831776) (w 0x3dc02581f506a6 0xf40be809f0042 0x3fe00080110522 0x2e940e88a1d0095)))) (q (q (q (w 0x3fa080c0010522 0x9c080819b0a4e 0x401e817d0022 0xdc44e8804e81ff) (w 0x1a0434186af0cba 0x395437c8a8d0556 0x4404f802107ba 0x396a080c0ff007a)) (q (w 0x2eb465d81cd1cc2 0x401e80110202 0x6da01ec52701fe 0x207fc27104b2) (w 0x10c01e40f381e6 0xf60be801101e6 0x12fc2628a090f71 0x1e843be847b1c66))) (q (q (w 0x27c01087ab0f52 0x40088bad007a 0x3ce0008011081e 0x1ee41588b5b1985) (w 0x373425f84c50dee 0x1df423d8e651c66 0x1ea43cf80770f42 0x27c010852b0f56)) (q (w 0x3cc000803d0022 0x1df41d887b88203 0x31c3d587a90f42 0x84148804b0552) (w 0x401e8011013e 0x123a025c10101e6 0x40401e804b0a56 0x12c29580768097)))))))) (q (q (q (q (q (q (q (w 0x149c000803d0022 0x1eac13682fa8097 0x14ac000803d0022 0xa7c07840f38096) (w 0x12c0cb80f30a52 0x10c000803d0022 0x8c418940118022 0x43238213067a)) (q (w 0x12fc04e403d8022 0x7043c1881b1466 0x4406880b0fd6 0x2862025c0190022) (w 0x1e0449f83890a1e 0x131405540f187ba 0x3ce06e868f0f32 0x1a940ef888305e9))) (q (q (w 0x28cc05883270776 0x3cc0ce83890a1e 0x1a0433f86790d7a 0x4407880dd151a) (w 0x36b2078c3dd0032 0x440008351057a 0x2194193819c81e7 0x1e32080c7f30f16)) (q (w 0x3c43fa8685033a 0x18ca078c0190202 0x1af413b83bb0706 0x2a342ad867f04e6) (w 0x3cc062809514aa 0x3c41a8809d057a 0x64000803d0096 0x40600883dd016e)))) (q (q (q (w 0x324084c23517e9 0x20341098e5f131e 0xd2c08689068227 0x4440587830226) (w 0x8d408641138002 0x1b62086c2130022 0x164c22c81159106 0x13042618e5d00aa)) (q (w 0xf6451f86a5098a 0x143c39f80c9131e 0x2dc00c82530712 0x404086811307ba) (w 0x32410d41178022 0xe24762873f0d7a 0x45c498411d8f1a 0x404089810d023a))) (q (q (w 0x44e00880b707ba 0x1e423f830b04e9 0x40400882130226 0x1fac0e0881a8227) (w 0x2dc08ec0f1022f 0x2f4a091c1130022 0x318448380dd192e 0xf7400c880d0fd6)) (q (w 0x10c42d688c68263 0x58435284c10986 0x1a0433c850f1466 0xc8c1dd83c3151a) (w 0x94c0ce8389063e 0x10ac546867f0d7a 0x4c464c8ba91262 0x48c03c8307049e))))) (q (q (q (q (w 0x6432381010226 0x4061ee8011016e 0x8c400985f3071d 0x440008647056a) (w 0x14145f283068227 0x1e52091c0110c8e 0x452098c7910b46 0x10a423a84c500aa)) (q (w 0x263c51f83d907fe 0x15628786a51582 0x11432f84c50091 0x191c02a80c91192) (w 0x238407583890032 0x48c72c83dd0262 0x44254404597de 0x15603c8049860e))) (q (q (w 0x443238113008a 0xaf429e8094808b 0x12c0788115813a 0x2dc08080450002) (w 0x11408e404b8022 0x3c600880b70202 0x2fc725838907ad 0x12aa08ec271047a)) (q (w 0xc1c5f7811d142e 0x11402580f100f2 0x2dc00c86470202 0x2a4418340458022) (w 0x191c109803d0022 0x17441c18b7c8097 0x9dc71289310926 0x12c1a38d5508fe)))) (q (q (q (w 0x191c0948011120e 0x2de000803d021a 0x2dc08981230ccd 0x2a4323805481e3) (w 0x15605b80f10022 0x16f4384826b04dd 0x119c2bc8a3d0ada 0x1acc16e850907e2)) (q (w 0x2a606e80110c8e 0x2de09b86b90e01 0x3c600c80a91035 0x17a080c9a50f81) (w 0x634080405f8d52 0x397c0fe814301e2 0x1fac402881b116e 0x11402a8019101a))) (q (q (w 0x107422740f18022 0x14241f884671546 0x40600886b305ba 0x24fc469868112d2) (w 0x4042848a6a823b 0x474091c0110d66 0x1314091411d8032 0x47600c811d1062)) (q (w 0x48e00883af10e1 0x404091411d823a 0x1fd4468868112d2 0xc1a080c019023a) (w 0x4432389a5031a 0x224c0fe882a823b 0x2ea406880810b42 0x4cc0088019023a)))))) (q (q (q (q (q (w 0x4746ce41298202 0x15407881010252 0x2a408e40f1808a 0x21940fe832710c2) (w 0x3c441088570fe6 0x2a602a8019008a 0x1c2461184e31479 0x3740cf805f0dda)) (q (w 0x203c40d88b71cbe 0x4440687eb100a 0x17cc21140f18032 0x5e2080c0110d66) (w 0x105c04b82010bb2 0x445f28307051a 0x7f444640978c8e 0x20437c8a0f0b46))) (q (q (w 0x1140808097011e 0x4cc05480190022 0x2a4283805501e2 0xfec24a808a8103) (w 0x12ec6118537147a 0xc9c02f86ed0e12 0x1fcc63c88651446 0x204410885910ae)) (q (w 0x154022815b0032 0x3cc64c830680ab 0x17e00880790c8e 0x1cf40e5805b137d) (w 0x29542ac855b04e6 0xaf41a884d3012a 0x4008805f013a 0x3a4073806c80b7)))) (q (q (q (w 0x4400082670b3a 0x16e323805b060e 0x44022805500f2 0x27426a80ae80db) (w 0x1b402480110002 0x191c022805500f2 0x42c1af40458022 0x9cc024c0870a7a)) (q (w 0xc1c0af806908ba 0x8444db804b0226 0x446e181970c8e 0x364091404b984a) (w 0x1146128dc3032e 0x24cc041835e80ab 0x27840b8817b010e 0xf8405d835d00d2))) (q (q (w 0x9c413980750416 0x65c02a815f18f6 0x12c0008c251b86 0x364333404b808a) (w 0x30946e181970096 0x16c6e1404b808a 0x440258079008a 0x4408a800080ab)) (q (w 0x1174024821880b7 0xc1c139839500d2 0x1e402a805b02be 0x65c6e18c250096) (w 0x440008647008a 0xe242878424808b 0x16f2024c7ab0f46 0x15e423385330cfa))))) (q (q (q (q (w 0x1df435982dd0a12 0xf44eb80910092 0x1ee426287a30022 0x190c5f9404b8f56) (w 0x2e6c024873f04ee 0x43be8e650712 0x1ee426287a90f46 0x4344bc40558f56)) (q (w 0x16c08e809080b7 0x1e843d4804b00aa 0x1eac00c87b9098a 0x12e0228ca5008a) (w 0x370c61280d912f1 0x12e022804b032e 0x12c022805f12f1 0x18ac774858880ab))) (q (q (w 0x27415e835109aa 0x1834000864703f6 0x30fa02dc01100f2 0x4403c805b0952) (w 0x116025804500aa 0x3dc025c0110b81 0x6e40db4055808a 0x40138291134a)) (q (w 0x24c202dc055008a 0x2ea412980d11466 0xb4404f801900d3 0xc1a02dc04500b6) (w 0x1b665d81cd1cc2 0x44323805500b6 0x25a02dc0450002 0x154022805b013e)))) (q (q (q (w 0x4c451986f880eb 0x16c00c80eb011e 0x3964022809f00ea 0x154036807500b6) (w 0x11400080110c8e 0x3dc0dc8c3e80ab 0x32940008077134a 0x156022805512f2)) (q (w 0x191c0258cc1060d 0x4403c805f0022 0x4022805506ae 0x15406380448097) (w 0x116295804b0cce 0x84c01e82350fe1 0xf14650403d8022 0x4427d839d0be6))) (q (q (w 0x12c2e982268097 0x26c202ac045134a 0x1a4010405b83aa 0x1544bc8045007a) (w 0x2694025804480bf 0x12c2e983068097 0x1140088647134a 0x1634466844e8097)) (q (w 0xfd410a856d195a 0x7dc1cd870d11ae 0x235a034c0110c8e 0xc1c122839f169e) (w 0x1a603480110c8e 0x191c1fa80cb18f9 0x12c034806d92de 0x14ac022801100be))))))) (q (q (q (q (q (q (w 0x7dc01a84fa8097 0x41c05e40358022 0x4403c80410bae 0x4407989668083) (w 0x1140258041008a 0x248458d809c8097 0x17e00880011082 0x1a1a03ac01102e5)) (q (w 0x1de122801113c2 0xa5c12f8d6b02a9 0x91403b831b04e2 0x1d40088647060e) (w 0x20e00880ac8103 0xc140bc86351a0d 0x7bc16287e10bfe 0xc6c323828d18fa))) (q (q (w 0x38433380110106 0x204041831b0a7a 0x12c02280110c8e 0x59419d40818a56) (w 0x42ce864102ce 0x7c413a802d073e 0xe7c6b581ad06ba 0x1dc13882630492)) (q (w 0x1d43238307048a 0x44022804b0102 0x11402580750082 0x7bc5bb8c7c8003) (w 0x12c00080830636 0x1c4b74001808a 0x11404080110002 0x191c00b83068003)))) (q (q (q (w 0x3cc02a40178022 0x443685a110de 0xc3402086848097 0x11401e8823048a) (w 0xa043a640418002 0x1a14173886f077a 0x89c03c820b134a 0x19fc35e804b0082)) (q (w 0x211c3c68dc30f3a 0x1fd43d588571046 0x40228011007a 0xa4c61283968083) (w 0x1a140348c7b04ee 0xd402f88d70236 0x1fd406e88230736 0x211c0228011007a))) (q (q (w 0xd602080010f56 0x35c46b68245169d 0x40228035002e 0x114020806d0082) (w 0x14ac00085070022 0x629380450086 0x220a008c2bb04f1 0xa6408440178a8e)) (q (w 0xe2415640358426 0x10600085ee807b 0x62022c001159d 0x5f4187404b81ba) (w 0x24a4540844c80ab 0x298c341841d08ae 0x11ec09988e31e06 0x4324405f8002))))) (q (q (q (q (w 0x15c44fd83bc80d3 0x99402c86c108ae 0x206c4068e5f00fe 0x6423d801901ba) (w 0x11440287eb116e 0xaac06e83b280b3 0x20c4401889311a6 0x1b623d813310e6)) (q (w 0x131415583271705 0x34542294075927e 0xe1c54540778002 0xaec08c8279024a) (w 0x1d0c384806f0d8a 0x1dc22b846b1696 0x1eec06b80db00be 0x26471187f50fee))) (q (q (w 0x11ec099817d00ea 0x206262809880f3 0x1b403c87ed1046 0x16602280590032) (w 0xf6a036c0010ad1 0x1642b44079851a 0x10041ea40598002 0x215c5118da11696)) (q (w 0xe1c43283270f96 0x1af439385f5077a 0x2abc35386a10e0a 0xc9c2d385510032) (w 0x1fcc155882110ca 0x15a402c880b008a 0x126461240598002 0x35c2041c05902fa)))) (q (q (q (w 0x1f1c01c86b3182e 0x1acc60b8c42810f 0x114201cc7c70072 0x22e0c08ee3083a) (w 0x1540dd8cf900a2 0xec0be8c2508d6 0x1640d581570106 0x22c418408f8002)) (q (w 0x15404782e9100a 0xec0be8c2508d6 0x402c81570106 0x6ac0438dc280ab) (w 0x1640be8c2500aa 0x309402a8dc30072 0x6201cc17d00b2 0x33ec24e4055898a))) (q (q (w 0x16602280390ffe 0x206c45b85ab1019 0x24c05c40839cbe 0x6423d809903ba) (w 0x21e40182ab10e6 0x16404185a10aa2 0x1bc45db408b808a 0x1c403780d70a1a)) (q (w 0x17c71180530e02 0x117c00c893f1696 0xc9c342813b0f76 0x14e04181330aa2) (w 0x1d3402fc1fd0031 0x28b43fa406f8e86 0x228c00c807501ba 0x1af4361867f0e0a)))))) (q (q (q (q (q (w 0x14c0378281077a 0x14e041813302fa 0xd7c3c080c30fb1 0x388c03b8e330192) (w 0x31400c893f08f6 0xc7419389a90d0a 0x16ac3fa406f8266 0x1bc00c80750132)) (q (w 0x20c099808b00a6 0x1140be80590b42 0x215c02f87f280a7 0xe4029886510c2) (w 0x168470b4053808a 0xe40d5886f02fa 0x20400c405380a6 0x1a0430780ec80b3))) (q (q (w 0x6404c88d1123a 0xe40298d7480bf 0x1914060403980da 0x111c02e80671d9a) (w 0x9cc4df897d006a 0x37403f40358426 0x206c51e880c80a7 0x5e40ae845280cf)) (q (w 0x409f8dc9090a 0x1bc5a786fe80df 0x200c0778103049a 0x6406e80b10f32) (w 0x206c43988030556 0x185203ac039008a 0x1cc42fa80670ae6 0x14c13786c10e06)))) (q (q (q (w 0x40c126801901ba 0x1fac45b8e5f01de 0x19e03a8039008a 0x9340378b4f0f79) (w 0xe0c1c489010f02 0x6c765408381de 0x19fc0f681191bda 0x271c35e823f0482)) (q (w 0x288200dc1210776 0x15e46da803705e2 0x1e42dd85bd0b36 0x28f45a5850908ae) (w 0x4416d407981de 0x3b2c1b780db009a 0x1b1423486611bda 0x6c13b80790e12))) (q (q (w 0x23403787810242 0xcbc19980ef0f7a 0x344419387bb0fee 0xc9c3fe80c50106) (w 0x19c00c80ef0d0a 0xe428d8075008a 0x131406e81b48023 0xfba00dc86d0ffa)) (q (w 0xa5410786d50b86 0x2d2c200842f0312 0x22b43828617147a 0x1b0c2f286ad0dca) (w 0xee448c86bd0d82 0x137c2a887f70106 0x2d2a026c019098a 0x14c3818a3d02ea))))) (q (q (q (q (w 0x64262804d01ba 0x17b407d404d8002 0x147c0378dc90d7a 0x2abc3c6811b0d42) (w 0x1fd41558edd1706 0x44026800102fa 0xe402280670032 0x29436e401180ea)) (q (w 0xc9c00d804d8b42 0x241c00c8d110eae 0x3bc02280111752 0x182401a40118072) (w 0xd66e18c25032e 0x11ac01a82931131 0x4008817d184a 0x4470b81ab1b36))) (q (q (w 0xc84164401182fa 0x1c044f68a3d071a 0x1a0433f83fb0d5e 0x3b746f68a7f14c2) (w 0xd606e84c50242 0x4210846308a1 0xd4037878480cf 0x1fb468887c50032)) (q (w 0x1f0c01c80ef00c6 0x208c4188805104a 0x1bc74d40358022 0x370c612846b1336) (w 0xe4077817d006a 0x360400080111046 0x42b480111056 0x131405b8a3c8023)))) (q (q (q (w 0x445f7403581ba 0x18e00885148073 0x2e8c000801102da 0x393203ac0110a0e) (w 0x1d4008806300b2 0x16600885070072 0x6203ac00102d9 0x6e5d183270036)) (q (w 0x1abc38d859106e1 0x184c266856280f3 0x1afc39483bd0c2a 0x147c31f85e300f2) (w 0xe0c1c283871306 0x1f5c19382ab055a 0x131464340798b4a 0x6428f847301ba))) (q (q (w 0x1e408d89931b92 0x2e8c193801b0b4a 0x169c008817d00ea 0x401c805900c6) (w 0xa7200dc0110a0e 0x114a02cc6a10d5a 0x6c33340638002 0x44750401b8022)) (q (w 0x10e200dc01b00f3 0x321432040838002 0x131419380aa8117 0x141c7268ba3017e) (w 0xe4020817d0032 0x4428a80110036 0x11cc2f1853e8083 0x1acc6438615058e))))))))) (q (q (q (q (q (q (q (q (w 0x142472587310ec2 0x131401a819d04de 0x2e8c1938019017e 0x141c000817d00ea) (w 0x14540778be5049a 0x6c02080110072 0x6e03c80110cce 0x2245428c4f00c5)) (q (w 0x309472c829308d6 0x65c008817d17b2 0x208a01ac01b0356 0xa4c22580890fba) (w 0x20c45078c2508d6 0x4400d8197006a 0x2c0200dc00102fa 0x45bf40358002))) (q (q (w 0x87c0ed80148073 0xaac6b0812d0602 0xc743bf8702802b 0x16e44b18b4b0ae2) (w 0x93412e825908ae 0x2ea414882711132 0x200c49f8001013e 0x10600c80ef013e)) (q (w 0x94217821d15d9 0x14dc299847707f6 0x5e45a80170976 0x46c1268259158d) (w 0x226434c827102f2 0x34445fb80a50522 0x3bc04f80030b42 0x64020800101ba)))) (q (q (q (w 0x10604f87f4804b 0x21b2012c02505a1 0x9403640038006 0x9c4081824c804b) (w 0xa4404f87eb01de 0x5a012c025120e 0x24a4380804f043e 0x1a0c33f88ad0cba)) (q (w 0xaac06e8b3f148a 0x1a9c3828a2c802f 0x4b4097801505b6 0x7c76f8300809f) (w 0x27c5d4401d803a 0x21840408896803f 0x16fc0278a8c80eb 0x5c04c801d0f96))) (q (q (w 0x7600082ab01ba 0x7451184c5010d 0x6400f80750b42 0x760128551013e) (w 0x3aa437284a70e89 0x45c23d88fb1846 0x202c0be83b50032 0x397c40b809f0fd6)) (q (w 0x42b48025003a 0x251c1d68056803b 0x7340bc846308d6 0x38cc284878100ee) (w 0xcc23d82cf14da 0x1fac49f87f319fe 0x7e00c817d013e 0x9c3b6832b01f1))))) (q (q (q (q (w 0x38341ee8133098a 0x37404f82910d32 0x64012801d003e 0x115c14888988067) (w 0x2d8437287010a6e 0x374019880b1cbe 0x9404f8019003e 0x42b48001003a)) (q (w 0x4cc155805e803b 0x10449889070eae 0x1a6200fc025003a 0x10400c80dd00a2) (w 0x7c1488025003a 0x42b4801d101a 0x3200ec0011602 0xa241478283019a))) (q (q (w 0x1ea006c197079e 0x3bc1688d11009a 0x163c5ab401f803a 0x1ec068818109de) (w 0xb443ab813308f6 0xaac0ab80dd1262 0x4e2012c09f0076 0xce406807d01ca)) (q (w 0x7c00e817d004a 0x4441e081b6803f 0xd5c1aa834f1cf2 0x5f41da801f001a) (w 0x16bc0db401f803a 0x1abc1b5823d1ab6 0xc741c18d610d46 0xa4400683cd143a)))) (q (q (q (w 0x3740cb817d0556 0x740ab809f0076 0x740be8033003e 0x7e03d886c803b) (w 0x76000801d0ad1 0xd541a781110ee1 0x5f400683b506ae 0xce00e8666804b)) (q (w 0x1c444c809b0029 0x5600080cf025e 0x274c00a80c7002d 0x1d4401387730032) (w 0xc09085a51c96 0x7404f80330522 0x540258698802b 0x27c5d180330522))) (q (q (w 0x119c0a64015803a 0x254c03381af0b7a 0x7408d81331c9a 0x400a80330522) (w 0x6bc6558cd4802b 0x19fc38080c70002 0x542d2804b02fe 0xcc1488003003a)) (q (w 0x5600e809f1746 0x5e000846b1131 0xcc04f8291002a 0x5400e8506802b) (w 0x287464880fe802b 0x5f4148800d079a 0x3600a8033032e 0x36006801d17dd)))))) (q (q (q (q (q (w 0x28c20f823b13d5 0xe4c02e80158002 0xa44238401d8146 0x16bc61f40278b5e) (w 0xa441e78a1d1922 0x3d2019c00d12f2 0x345c0c981c91756 0x54002800b0322)) (q (w 0x160008033013e 0x1b72019c00d12f1 0x47c00c403b9a22 0x1684030803b01de) (w 0x71c001809f11c2 0xb4400280330386 0x329200cc00109d2 0xa440ca400d801a))) (q (q (w 0x340e3809f0067 0x10600c85af000a 0x1402025c00108a9 0x4534404d8002) (w 0x1460008b6a809f 0x26e202bc0011831 0x4669405d8002 0x19e000873880bf)) (q (w 0x2bda011c0010045 0x468940718002 0x1de0008e2e80eb 0x178203cc00112b9) (w 0x4538407b8002 0x206000846080fb 0x192043c0011131 0x450a40658002)))) (q (q (q (w 0x23e00089528113 0xb52000c001031d 0xf8401f84db0836 0xa4463d82730416) (w 0x140e681cf075a 0x642d780c70082 0xf8403981d2807f 0xa4413980170416)) (q (w 0x104002809f007e 0xca01fc0190b5e 0x1404f803f038e 0x52002c0190b5e) (w 0x65c006801d01de 0x1aa006c09f000a 0xb440cb81a90516 0x1a2002c005001a))) (q (q (w 0x27d2006c79f0412 0x80c49883ed08f6 0x177c03440198192 0xce0df8186803b) (w 0xfe6b08db300b1 0x7ac00080e30f89 0x1d144868b308003 0x23940c581bd03d6)) (q (w 0x65c002880d100a 0xfb420e804a8083 0x5e14980168097 0x1e8a02cc1c500f9) (w 0x1314048406b8d2e 0x2192039c7b90f56 0x3054044407d820a 0x1f603e88568123))))) (q (q (q (q (w 0x3f41c485ad0055 0x15472e87990256 0x8403e847b000a 0x7f43cc402b85ee) (w 0x11ec01584d11c66 0xae17b802100fa 0x21cc3c685610079 0x6fc000402b8056)) (q (w 0x248c17f400180ca 0x1402081ba807b 0x1f60028d748083 0x24e2d081fd10d9) (w 0xac048c0330121 0x24c030803b01de 0x444bc8757120e 0xbdc3338021000a))) (q (q (w 0x46333803500fa 0xae4bc81ab1b39 0x27ac07780191691 0xac05180151876) (w 0x65c0ab89070556 0x43a008c07d0022 0x21bc75a8e030066 0x566ba801f0b42)) (q (w 0x46008806d0ccd 0x8200cc9eb12c1 0x600087851872 0x26cc010891b05ad) (w 0x15403588210002 0x1e8c418880505ee 0x222a000c0050036 0xb462e83011246)))) (q (q (q (w 0x131406489eb0406 0x65c0ab8c3b0146 0x20c440282ab0002 0x14411801b0f46) (w 0x40368ea08003 0x34445fb4001800a 0x26ba015c0ef1782 0x318423d8a290096)) (q (w 0x1e0c010802b1016 0x10440682f70066 0x9c413b891e8077 0x12e4df824d0406) (w 0x14cc04880ef18c1 0x34c03f87030096 0x397c01d87650042 0xbdc406804117de))) (q (q (w 0x206c00080110b5e 0xee002801b0f42 0xaec30b84010445 0x126c09388ad0366) (w 0x1b0406f85090a26 0x51460082ad1232 0x1bc3be83890e66 0x3bc68886bb011a)) (q (w 0x1eb43cd89d70022 0x1ee4000802100aa 0xbdc01d80050036 0x16f423382dc8083) (w 0x1a44d2855f187e 0x6c00885af04e6 0x1400d8ca5000a 0x14dc1f6806680c3))))))) (q (q (q (q (q (q (w 0x1b0c37287050e3a 0x18413b83bd0d7a 0x1043d480490efa 0x1540108017184a) (w 0x1eac4eb87b9194a 0x4002801b05ee 0x202020c03b0022 0x2c0778089178e)) (q (w 0x16bc17b8271049a 0x1a8401f400b8022 0x2a01fc3270556 0x1ccc13b8e4b0066) (w 0xc9c01f86bd077a 0x10401d80010a2a 0x2445a5862e8017 0x9c4043824d08ae))) (q (q (w 0x1af438083bd04ee 0xbdc002803f0042 0x10419380110b5e 0x25b201fc0010076) (w 0x21940958389144e 0xcc015879913be 0x12c04887988057 0x26cc3bd80d3028a)) (q (w 0x2c01f80210056 0x442d782f7000a 0x10401d82ab0002 0x19402c81b08003) (w 0x27ac01681e301ea 0x65c61d80a3014e 0xbdc00280410002 0x1b465240018022)))) (q (q (q (w 0x2e00080050036 0x38b4041843f0c09 0x279413a8393046e 0x16bc17b807504e2) (w 0x2c008806900da 0xc746d640018002 0xff410185f9181a 0x16bc29d8a67010a)) (q (w 0x2abc010400b8aee 0x82015c2ab05ee 0x14cc29b842f02ee 0x2fbc01586a70e0a) (w 0x302425f87db10ee 0x402385a5011e 0x62015c2f70022 0x30346b082030192))) (q (q (w 0x115c13b80868033 0x1c1435e8537077a 0x245400c86a70d42 0x1475085af0056) (w 0x23c60484bf17de 0x6617b80110002 0x188404c8cf31229 0x118c4aa85b710be)) (q (w 0x1dd407380210b32 0x12fc0478019064a 0x141c5f785a51812 0xbdc0028ea1008e) (w 0x6600080110b5e 0x1d94069803d0689 0x3b843b6402b901a 0xac0058a5b0d4e))))) (q (q (q (q (w 0xc741a881e10042 0x2a6c6d684bf0812 0xfb41fe85f90e92 0x2142b384ff0406) (w 0x18042d782f70a76 0x1b400880010aee 0x11a008c0190017 0x44000801f0b4a)) (q (w 0xf7c1f5851c8003 0x600580008023 0x429d80b31751 0x2e333806d0cce) (w 0x2c01c80010df1 0x6401a800a8033 0x1e402f83f68017 0x40628c088033))) (q (q (w 0x3400580050036 0x14dc28340018002 0x141a002c67f0e02 0x418c800b80e2) (w 0x2006c0010072 0x242a000c00d008a 0xd9c000400d8046 0x7e02180008037)) (q (w 0x92011c94b18d5 0xae40004025834a 0xb615b80008057 0x2019c39d0001) (w 0x54c000403b89da 0xfe0a88000807b 0x2020c14f0001 0xddc00040438296)))) (q (q (q (w 0x12609e8000808f 0x2025c37b0001 0xe0400040558746 0x186122800080b3) (w 0x2032c24b0001 0xdd4000406b86e6 0x1c65e8800080df 0x203acc5f0001)) (q (w 0x3594000407d99ba 0x2066b6800080ff 0x2041c66f0001 0x2b640004085835a) (w 0x22664a8000810f 0x2046caf50001 0x255c000408f8b9a 0x25656580008123))) (q (q (w 0x204bc31b0001 0xa400040999742 0x26e4b780008053 0x204eceb30001) (w 0x6c252409f828e 0x29e72180008037 0xbaa000c8fd0001 0x9416840a993ca)) (q (w 0xfc02c401b8036 0xa410880a7001a 0x1fc123400d81de 0xa60468dc2804b) (w 0xb2c02b887f0011 0xda046c6670b5e 0xde0bc80570e82 0x23c243848303ca)))))) (q (q (q (q (q (w 0x14f400e80650cce 0x120c16c840c811f 0x2616580370012 0x74047803f03ca) (w 0x14f403286670b5e 0xec1658084811f 0x23c023806b003a 0x9c201dc66700ca)) (q (w 0x2a2016c02d0822 0x2a2032c5af0132 0x199c01d85af0066 0x12c04681e6810b) (w 0x19401e803f010a 0x2e62032c03b0cce 0x164044803f0012 0x194016853d0b5e))) (q (q (w 0x18a004c6670076 0x157401b8179183e 0x2403480c70966 0x27f401b402d8cce) (w 0x24333806f03ca 0xde016803f01de 0x2a341f680670009 0x12cc25f80c514fe)) (q (w 0x9c414885af122a 0x84016811b006e 0x3092016c0090cce 0x2400b802d0036) (w 0x1414007401b8cce 0x79403080a700fe 0x3bc1088039001a 0x32007c01b0cce)))) (q (q (q (w 0xf401f821103ca 0x3600d8039001e 0x1e2007c02b1031 0xfa200dc2730062) (w 0x15404d827f00ae 0x14546fb8e4a805b 0x2e8c652802d1c9a 0x199c006801d0042)) (q (w 0x39343ce8e4a805b 0x25403b8457000a 0x18841f580110042 0x12fc06280510c3a) (w 0x141a002c9151812 0x340348005005a 0x3092002c6670b5e 0x5c0028197004e))) (q (q (w 0x84400540058cce 0x1401c80050017 0x2af413d808a800b 0x10fc590400d80be) (w 0x6400d805f001a 0x14f40238863001b 0xbc4b0806f000e 0x25c1c98b110032)) (q (w 0x2c002801d0012 0x5c06381d8800f 0x2fdc0b78bc10cce 0x28c077800700fa) (w 0x1044b08013009a 0x2d43f44009800a 0x320421f86671842 0x244bb807b00ba))))) (q (q (q (q (w 0x28c4b08013009a 0x260028041000e 0x2584588802f0031 0x2e0048005012e) (w 0x14021800d00d1 0x2c004839300de 0x160038039000a 0x1e04c80750151)) (q (w 0x24c2d080031ae9 0xe0108ba90eae 0x294001801f0051 0x28cc00082528007) (w 0x35d4049886f1cba 0x1cc5d487571262 0x52000c021003e 0x60018001003e))) (q (q (w 0xfd403186390ad5 0x404e8003842a 0x1403680050a76 0x184011400180b2) (w 0x1ac030800f00d6 0x1c002806d0002 0x24404c81408003 0x15ac5248062800f)) (q (w 0x2610a83f50dfa 0x403089a50049 0x2404e802b000a 0x400289a5048e) (w 0x162005c53b00c2 0x1400589a7000e 0x6002806d0002 0x35d402980931cb9)))) (q (q (q (w 0x845d48a8d0d06 0x4010811b00e6 0x370a003c757003e 0x274024800b803e) (w 0x1c29d80050006 0x2404e40038002 0x14ec0008005007e 0x278c275400d8006)) (q (w 0x32e4511805b08f6 0x1a0434180d512d2 0x2eba007ca8d01ba 0x1e045e287f508f6) (w 0x3e010800f0fe6 0x1eac23d84c5175d 0x3c3dc87a90efa 0x5c08d801f00d2))) (q (q (w 0x24cc03089a5048e 0x284024800d0042 0xc29d8009013a 0x272004c001000a) (w 0x3094024829318f6 0x240cb80271b86 0x1b400080050006 0x13c0f34003800a)) (q (w 0x21c02580710b66 0x24413880a90066 0x1c0008005169e 0x20c04040078006) (w 0x145a7801f0016 0x1b400080070006 0xd40028045000a 0x27c0364001800a)))))))) (q (w 0xe000800500c2 0x140018091013d 0xe002806d0002 0x404f806112f9) (w 0x1403680050006 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h59 h71 h87 h95 h97 h103 h107 h112 h117 h125 h126 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4047,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),(R u127 Z3049 127)⟩,⟨⟨(R Z400 u71 71),Z4148,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1202,Z2089,Z3462⟩,⟨Z590,(R (R Z1367 u31 31) u59 59),(R Z2325 u125 125),Z3758⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),Z2690,Z3944⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z974 18),(R u103 Z1880 103),Z3105⟩,⟨(R u65 Z437 65),Z1228,(R u98 Z2145 98),Z3572⟩,⟨Z621,Z1398,(R u126 Z2374 126),Z3841⟩,⟨Z782,(R u126 Z1535 126),(R u63 (R u55 Z2808 55) 63),Z3965⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4097,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1043,(R u98 Z1944 98),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z497,Z1274,Z2224,Z3616⟩,⟨Z652,Z1425,(R (R Z2539 u97 97) u117 117),Z3899⟩,⟨Z805,Z1643,Z2912,Z3986⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),(R Z2034 u39 39),Z3339⟩,⟨Z533,(R u18 Z1308 18),Z2281,Z3697⟩,⟨Z695,Z1444,Z2630,Z3921⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R Z2964 u125 125),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4054 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u87 Z949 87),(R u98 Z1827 98),(R u127 Z3062 127)⟩,⟨⟨(R Z404 u71 71),Z4154,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u87 Z1213 87),(R (R Z2111 u97 97) u107 107),Z3488⟩,⟨Z597,Z1377,Z2329,Z3764⟩,⟨Z763,Z1503,Z2696,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4073,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),(R u34 Z1906 34),(R Z3118 u128 128)⟩,⟨(R u65 Z446 65),Z1247,(R u98 Z2154 98),Z3579⟩,⟨Z627,Z1403,(R u127 Z2424 127),Z3859⟩,⟨Z786,Z1540,(R u55 Z2865 55),Z3971⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4116 u107 107),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1057,(R u103 Z1989 103),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z512,Z1283,Z2233,Z3632⟩,⟨Z657,Z1429,(R u98 (R u82 Z2577 82) 98),(R Z3907 u107 107)⟩,⟨Z811,(R (R Z1654 u95 95) u128 128),(R (R Z2935 u59 59) u61 61),(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z287,(R Z4134 u112 112),Z287,Z287⟩,(R u82 Z1121 82),(R u103 Z2044 103),Z3385⟩,⟨Z544,(R u82 Z1323 82),(R Z2298 u47 47),Z3719⟩,⟨Z705,Z1453,(R Z2642 u119 119),Z3926⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),(R Z2990 u62 62),Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4058,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u87 Z960 87),(R u98 Z1837 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4159 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u87 Z1217 87),Z2117,Z3496⟩,⟨Z612,(R Z1388 u95 95),Z2342,Z3799⟩,⟨(R (R Z774 u71 71) u95 95),(R Z1525 u62 62),(R u55 Z2713 55),Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),(R u34 Z1918 34),(R Z3123 u128 128)⟩,⟨(R u65 Z452 65),Z1260,(R u98 Z2161 98),Z3593⟩,⟨Z633,Z1411,(R (R Z2456 u47 47) u64 64),Z3864⟩,⟨Z791,(R u126 Z1546 126),Z2898,Z3975⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4120 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R (R u103 (R Z2008 u71 71) 103) u119 119),Z3321⟩,⟨Z519,Z1288,Z2247,Z3639⟩,⟨Z663,Z1436,Z2594,Z3912⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),Z2947,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z305,(R Z4138 u112 112),Z305,Z305⟩,(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),(R Z2063 u112 112),Z3432⟩,⟨(R Z560 u107 107),(R u82 Z1331 82),Z2303,Z3733⟩,⟨Z718,(R (R Z1473 u31 31) u61 61),Z2647,Z3933⟩,⟨(R u82 Z902 82),(R u103 Z1778 103),(R u126 Z2997 126),(R Z4039 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4062,(R u1 Z92 1),(R u1 Z92 1)⟩,Z967,(R u98 Z1841 98),(R Z3097 u64 64)⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1224,(R u34 Z2132 34),Z3525⟩,⟨Z617,(R Z1392 u95 95),Z2362,Z3833⟩,⟨Z778,(R u126 Z1530 126),(R u126 Z2793 126),Z3959⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,(R u82 Z1009 82),(R u98 Z1937 98),(R u126 Z3223 126)⟩,⟨(R Z484 u2 2),Z1267,(R (R Z2193 u47 47) u59 59),Z3602⟩,⟨Z647,Z1420,Z2488,Z3881⟩,⟨Z795,(R (R Z1629 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4125,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1107 82),Z2025,Z3327⟩,⟨Z529,(R u18 Z1302 18),(R (R Z2271 u107 107) u112 112),Z3661⟩,⟨Z670,Z1440,Z2623,Z3916⟩,⟨(R Z829 u112 112),(R u34 Z1714 34),(R Z2960 u125 125),Z4006⟩⟩,⟨⟨⟨Z372,(R Z4144 u117 117),Z372,Z372⟩,Z1196,Z2070,Z3452⟩,⟨(R Z564 u107 107),(R Z1362 u31 31),Z2311,Z3741⟩,⟨Z722,(R Z1494 u95 95),Z2679,Z3937⟩,⟨(R u82 Z909 82),Z1799,(R u126 Z3004 126),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4048,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u34 Z1812 34),(R u127 Z3051 127)⟩,⟨⟨(R Z401 u71 71),Z4149,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u87 Z1210 87),Z2096,Z3463⟩,⟨Z591,Z1369,(R Z2326 u125 125),Z3760⟩,⟨(R (R Z749 u31 31) u47 47),Z1500,Z2691,Z3945⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4070 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z981 18),(R u103 Z1882 103),Z3111⟩,⟨(R u65 Z440 65),Z1234,(R u98 Z2148 98),Z3574⟩,⟨Z622,Z1399,(R u126 Z2375 126),Z3848⟩,⟨Z783,(R u126 Z1536 126),(R u63 (R u55 Z2811 55) 63),Z3966⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4099,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1046 u23 23),(R u98 Z1948 98),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z498,Z1277,Z2228,Z3618⟩,⟨Z653,Z1426,(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z806,Z1644,Z2922,Z3987⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4130,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1115 82),(R u103 Z2040 103),Z3352⟩,⟨Z539,(R u82 Z1316 82),Z2283,Z3703⟩,⟨Z697,Z1445,Z2636,Z3923⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2965,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z950 87),(R u98 Z1828 98),(R Z3068 u107 107)⟩,⟨⟨Z405,Z4155,Z405,Z405⟩,(R u87 Z1214 87),(R (R Z2112 u97 97) u107 107),Z3489⟩,⟨Z598,Z1381,Z2330,Z3765⟩,⟨(R (R Z771 u71 71) u95 95),Z1506,Z2697,Z3951⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4074 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z986 18),(R u34 Z1910 34),(R Z3119 u128 128)⟩,⟨(R u65 Z447 65),Z1248,(R u98 Z2157 98),Z3582⟩,⟨Z628,Z1404,(R u127 (R u103 Z2428 103) 127),Z3860⟩,⟨Z787,(R u126 Z1541 126),(R u55 Z2866 55),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4117 u107 107),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u87 Z1063 87),(R u103 Z1995 103),Z3317⟩,⟨Z513,Z1285,Z2236,Z3633⟩,⟨Z658,Z1430,(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨Z814,(R (R Z1655 u95 95) u128 128),(R (R Z2938 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4135 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u87 Z1156 87),(R u103 Z2047 103),Z3412⟩,⟨Z546,(R u82 Z1325 82),(R (R Z2299 u47 47) u61 61),Z3722⟩,⟨Z706,(R (R Z1469 u31 31) u61 61),(R Z2643 u119 119),(R Z3929 u107 107)⟩,⟨(R u18 Z890 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2992 126),Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R u87 Z961 87),(R u98 Z1838 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z415 1),(R Z4160 u117 117),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u87 Z1218 87),(R u34 Z2119 34),Z3498⟩,⟨Z613,(R Z1389 u95 95),Z2344,Z3806⟩,⟨(R (R Z775 u71 71) u95 95),Z1527,(R u55 Z2716 55),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4081 u107 107),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1000 82),Z1929,(R u126 Z3220 126)⟩,⟨Z455,Z1262,Z2166,Z3594⟩,⟨Z634,Z1412,(R (R Z2458 u47 47) u64 64),Z3866⟩,⟨Z792,Z1547,Z2901,(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4121 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R (R u103 (R Z2009 u71 71) 103) u119 119),Z3323⟩,⟨Z522,(R u18 Z1293 18),Z2265,Z3641⟩,⟨Z664,Z1437,(R u55 Z2600 55),(R Z3913 u117 117)⟩,⟨(R Z825 u112 112),(R u34 (R u1 Z1666 1) 34),Z2948,Z4002⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),(R Z4139 u112 112),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),Z2064,Z3434⟩,⟨(R Z561 u107 107),(R u82 Z1332 82),Z2306,Z3735⟩,⟨Z719,Z1478,Z2652,Z3934⟩,⟨(R u82 Z903 82),(R u103 Z1779 103),(R u126 Z2998 126),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,Z1850,Z3099⟩,⟨(R u1 Z424 1),Z1225,(R u34 Z2134 34),Z3553⟩,⟨Z618,(R Z1393 u95 95),(R u126 Z2363 126),Z3835⟩,⟨Z779,Z1532,(R u126 Z2794 126),Z3961⟩⟩,⟨⟨⟨Z184,Z4091,Z184,Z184⟩,(R u82 Z1011 82),(R u98 Z1938 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z486,Z1268,(R (R Z2195 u47 47) u59 59),Z3613⟩,⟨Z648,Z1421,Z2511,Z3895⟩,⟨Z796,(R (R Z1630 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4126,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),Z2026,Z3328⟩,⟨Z530,(R u18 Z1303 18),(R (R Z2272 u107 107) u112 112),Z3670⟩,⟨Z671,Z1441,Z2624,Z3918⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1719 34),(R Z2961 u125 125),(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z395,Z4145,Z395,Z395⟩,Z1197,Z2076,Z3456⟩,⟨Z565,(R (R Z1363 u31 31) u59 59),Z2315,Z3745⟩,⟨Z723,(R (R Z1495 u95 95) u125 125),Z2680,Z3938⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),(R u126 Z3010 126),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4050,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z940 u23 23),(R u34 Z1815 34),(R u127 Z3055 127)⟩,⟨⟨(R Z402 u71 71),Z4150,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u87 Z1211 87),Z2097,Z3465⟩,⟨Z593,Z1370,(R Z2327 u125 125),Z3762⟩,⟨Z751,Z1501,Z2692,Z3946⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z982 18),(R u103 Z1893 103),Z3112⟩,⟨(R u65 Z441 65),Z1235,(R u98 Z2151 98),Z3575⟩,⟨Z625,Z1400,(R Z2377 u112 112),Z3854⟩,⟨Z784,Z1538,(R u63 (R u55 Z2817 55) 63),Z3967⟩⟩,⟨⟨⟨Z194,(R Z4114 u107 107),Z194,Z194⟩,(R u87 Z1051 87),(R u98 Z1950 98),(R (R u126 Z3229 126) u128 128)⟩,⟨Z501,Z1280,Z2229,Z3619⟩,⟨Z654,Z1427,(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z808,Z1646,(R (R Z2933 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨Z262,Z4131,Z262,Z262⟩,(R u82 Z1119 82),(R u103 Z2041 103),Z3355⟩,⟨Z541,(R u82 Z1319 82),Z2285,Z3716⟩,⟨Z701,Z1446,Z2640,Z3924⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2968,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4056 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z951,(R u98 Z1829 98),Z3071⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,(R u87 Z1215 87),(R (R Z2114 u97 97) u107 107),Z3493⟩,⟨Z599,Z1382,Z2331,Z3793⟩,⟨(R Z772 u71 71),Z1508,Z2699,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4075,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),(R u34 Z1912 34),(R Z3120 u128 128)⟩,⟨(R u65 Z449 65),Z1251,(R u98 Z2158 98),Z3589⟩,⟨Z630,Z1406,Z2446,Z3861⟩,⟨Z789,(R u126 Z1542 126),(R u55 Z2869 55),Z3973⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4118 u107 107),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1074 u117 117),(R (R u103 Z2005 103) u119 119),Z3318⟩,⟨Z517,Z1286,Z2240,Z3635⟩,⟨Z659,Z1432,(R u98 (R u82 Z2586 82) 98),(R Z3909 u112 112)⟩,⟨Z815,(R (R Z1656 u95 95) u128 128),Z2941,Z3998⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4136 u112 112) u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2053,Z3417⟩,⟨Z550,(R u82 Z1328 82),(R (R Z2300 u47 47) u61 61),Z3724⟩,⟨Z707,(R (R Z1470 u31 31) u61 61),(R Z2645 u119 119),Z3930⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,Z2994,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4060 u117 117),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u87 Z962 87),(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,(R u34 Z2122 34),Z3505⟩,⟨Z614,(R Z1390 u95 95),(R Z2354 u62 62),Z3823⟩,⟨(R (R Z776 u71 71) u95 95),Z1528,(R Z2725 u61 61),Z3957⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R u82 Z1007 82),(R u98 Z1932 98),(R u126 Z3221 126)⟩,⟨Z459,Z1264,(R (R Z2191 u47 47) u59 59),Z3595⟩,⟨Z645,Z1413,(R (R Z2459 u47 47) u64 64),Z3868⟩,⟨Z793,Z1606,Z2904,Z3977⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4122 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1088 18),(R (R u103 (R Z2010 u71 71) 103) u119 119),Z3324⟩,⟨Z524,(R u18 Z1297 18),Z2269,Z3644⟩,⟨Z666,Z1438,(R u55 Z2601 55),Z3914⟩,⟨(R Z827 u112 112),(R u34 (R u1 Z1668 1) 34),Z2958,Z4004⟩⟩,⟨⟨⟨Z353,Z4142,Z353,Z353⟩,(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),Z2065,Z3437⟩,⟨(R Z562 u107 107),Z1337,Z2307,Z3737⟩,⟨Z720,Z1481,Z2670,(R Z3935 u117 117)⟩,⟨(R u82 Z906 82),(R u103 Z1791 103),Z3001,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4065,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),Z1852,Z3100⟩,⟨(R u1 Z426 1),Z1226,(R u34 Z2135 34),Z3559⟩,⟨Z619,Z1394,Z2364,Z3837⟩,⟨Z780,(R u126 Z1533 126),(R u126 Z2799 126),Z3962⟩⟩,⟨⟨⟨Z185,(R Z4093 u117 117),Z185,Z185⟩,Z1023,(R u98 Z1942 98),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z489,Z1271,(R (R Z2196 u47 47) u59 59),Z3614⟩,⟨Z650,Z1423,(R (R Z2537 u97 97) u117 117),Z3896⟩,⟨Z797,(R (R Z1631 u31 31) u64 64),(R (R Z2910 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z2029,Z3333⟩,⟨Z531,(R u18 Z1305 18),(R (R Z2274 u107 107) u112 112),Z3671⟩,⟨Z690,Z1442,Z2628,Z3919⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),Z2962,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z398,Z4146,Z398,Z398⟩,Z1199,Z2077,Z3458⟩,⟨Z581,(R (R Z1364 u31 31) u59 59),Z2320,Z3749⟩,⟨Z724,(R (R Z1496 u95 95) u125 125),Z2681,Z3940⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),Z3015,(R Z4045 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z948 87),(R u98 Z1826 98),(R u127 Z3057 127)⟩,⟨⟨(R Z403 u71 71),(R Z4153 u117 117),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u87 Z1212 87),Z2109,Z3467⟩,⟨Z594,Z1375,(R Z2328 u125 125),Z3763⟩,⟨Z757,Z1502,Z2693,Z3947⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4072,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),(R (R Z1903 u97 97) u117 117),Z3117⟩,⟨(R u65 Z443 65),Z1242,(R u98 Z2152 98),Z3578⟩,⟨Z626,Z1401,(R u127 (R u103 Z2422 103) 127),Z3858⟩,⟨Z785,(R u126 Z1539 126),Z2859,(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4115 u107 107) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u87 Z1052 87),(R u103 Z1985 103),(R u127 Z3258 127)⟩,⟨(R Z510 u66 66),Z1282,Z2230,Z3620⟩,⟨Z656,Z1428,(R u34 (R u18 Z2561 18) 34),Z3903⟩,⟨Z809,(R Z1653 u95 95),(R (R Z2934 u59 59) u61 61),(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z275,(R Z4133 u112 112),Z275,Z275⟩,(R u82 Z1120 82),(R u103 Z2043 103),Z3384⟩,⟨Z543,(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨Z704,Z1447,(R Z2641 u119 119),Z3925⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2969,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u98 Z1836 98),Z3087⟩,⟨⟨(R u1 Z411 1),(R Z4158 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u87 Z1216 87),(R (R Z2116 u97 97) u107 107),Z3495⟩,⟨Z609,Z1387,Z2333,Z3794⟩,⟨(R Z773 u95 95),Z1514,(R u55 Z2712 55),Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),(R u34 Z1916 34),(R Z3122 u128 128)⟩,⟨(R u65 Z450 65),Z1259,(R u98 Z2160 98),Z3591⟩,⟨Z632,Z1407,Z2448,Z3863⟩,⟨Z790,(R u126 Z1545 126),Z2897,Z3974⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4119 u107 107) u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3319⟩,⟨Z518,Z1287,Z2242,Z3637⟩,⟨Z660,Z1433,(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨Z817,(R (R Z1657 u95 95) u128 128),Z2942,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z302,(R Z4137 u112 112),Z302,Z302⟩,(R (R u87 (R Z1178 u71 71) 87) u119 119),Z2056,Z3427⟩,⟨Z555,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3730⟩,⟨Z713,(R (R Z1471 u31 31) u61 61),(R Z2646 u119 119),(R Z3931 u112 112)⟩,⟨(R u82 Z901 82),(R Z1769 u39 39),Z2995,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4061,(R u1 Z91 1),(R u1 Z91 1)⟩,Z963,(R u98 Z1840 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1223,(R u34 Z2125 34),Z3524⟩,⟨Z615,Z1391,(R u126 Z2361 126),Z3830⟩,⟨Z777,Z1529,Z2753,Z3958⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4085 u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1008 82),(R u98 Z1936 98),(R u126 Z3222 126)⟩,⟨(R Z483 u2 2),Z1265,(R Z2192 u47 47),Z3596⟩,⟨Z646,Z1414,(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨Z794,(R Z1627 u31 31),(R (R Z2906 u119 119) u128 128),Z3978⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4124 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),Z2011,Z3325⟩,⟨Z525,(R u18 Z1299 18),(R (R Z2270 u107 107) u112 112),Z3651⟩,⟨Z669,Z1439,(R u55 Z2607 55),Z3915⟩,⟨(R Z828 u112 112),(R u34 (R u1 Z1669 1) 34),(R Z2959 u125 125),Z4005⟩⟩,⟨⟨⟨Z357,(R Z4143 u117 117),Z357,Z357⟩,Z1182,Z2067,Z3439⟩,⟨(R Z563 u107 107),Z1341,Z2309,Z3739⟩,⟨Z721,Z1490,Z2678,Z3936⟩,⟨(R u82 Z907 82),(R (R Z1796 u97 97) u107 107),(R u126 Z3003 126),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4068 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z972 18),(R Z1875 u39 39),Z3101⟩,⟨(R u65 Z434 65),Z1227,(R u34 Z2137 34),Z3560⟩,⟨Z620,Z1395,(R u126 Z2365 126),Z3840⟩,⟨Z781,Z1534,(R Z2802 u117 117),Z3964⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4095,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1032,(R u98 Z1943 98),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z495,Z1273,Z2223,Z3615⟩,⟨Z651,Z1424,(R Z2538 u97 97),Z3897⟩,⟨Z804,(R Z1632 u64 64),(R Z2911 u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4128 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),Z2031,Z3337⟩,⟨Z532,(R u18 Z1306 18),Z2276,Z3690⟩,⟨Z694,Z1443,Z2629,Z3920⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R Z2963 u125 125),Z4009⟩⟩,⟨⟨⟨Z399,Z4147,Z399,Z399⟩,Z1200,Z2088,Z3460⟩,⟨Z588,(R (R Z1366 u31 31) u59 59),(R Z2323 u125 125),Z3756⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1497 u95 95) u125 125),Z2682,Z3942⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),(R u127 Z3045 127),Z4046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
