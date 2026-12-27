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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136349643374616) (lf 90119) (lf 90119)) (lf 88521223381137) (lf 614467) (lf 24562761830)) (node (node (lf 44531361898509) (lf 136351656640566) (lf 44531361898509) (lf 44531361898509)) (lf 102815948431499) (lf 14027415751) (lf 136905775554745)) (node (node (lf 87421443301523) (lf 136355683172466) (lf 87421443301523) (lf 87421443301523)) (lf 133602945163411) (lf 66526426882073) (lf 3244331)) (node (lf 8043618172539877081226) (lf 136902151184565) (lf 1908965) (lf 3309923))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (lf 368681) (lf 1630279) (lf 64329148424243)) (node (node (lf 1204243) (lf 12885729344) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 14027432081) (lf 15839494332)) (node (lf 84628054252200188107210772) (lf 16443154611) (lf 1558295504352788506) (lf 3277117)) (node (lf 121508719730829) (lf 1414163272302936090) (lf 135805190037671) (lf 3506547))) (node (node (node (lf 92919001325703) (lf 12482723875) (lf 92919001325703) (lf 92919001325703)) (lf 10847144904496058220550) (lf 15638012103) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 827478) (lf 12013723795) (lf 12013723795)) (lf 62126769446929) (lf 133605361344659) (lf 3547567)) (node (lf 1269787) (lf 135802102669479) (lf 53332555817037) (lf 3293511)) (node (lf 999887088878043286) (lf 106115557187757) (lf 132506789404873) (lf 83572547584016))) (node (node (node (lf 10403029131) (lf 16107462768) (lf 10403029131) (lf 10403029131)) (lf 3288670217) (lf 14698504331) (lf 9150688575524852891828)) (node (node (lf 117110136316053) (lf 16107044960) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607889) (lf 14832836821) (lf 3490077)) (node (lf 120407194837147) (lf 35737953542169) (lf 1826975) (lf 3440987)) (node (lf 18143888220177) (lf 1581121) (lf 15839543466) (lf 85772107743256)))) (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 725166411895472272) (lf 630851) (lf 7583965233)) (node (node (lf 82209907429036952849072140) (lf 119859250413626) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1400971) (lf 13960298694) (lf 1121531563521933528)) (node (lf 100615582834823) (lf 8929061900174174208146) (lf 66526963769369) (lf 3277107)) (node (lf 85837127663781805736280084) (lf 136902151184537) (lf 57731273482311) (lf 3309929))) (node (node (node (lf 4765048839) (lf 10603749406) (lf 4765048839) (lf 4765048839)) (lf 1482915) (lf 15503777927) (lf 1666395090623021106)) (node (node (lf 5570207763) (lf 133053792796736) (lf 5570207763) (lf 5570207763)) (lf 15906218125) (lf 132505178579089) (lf 2015454)) (node (lf 84122774184073) (lf 12685058197) (lf 121510733439131) (lf 3440961)) (node (lf 8117414157133615939724) (lf 103366643826858) (lf 1108013067185963174) (lf 3309941))) (node (node (node (lf 900812294115631238) (lf 548899) (lf 900812294115631238) (lf 900812294115631238)) (lf 100616656707719) (lf 14027399305) (lf 66528306159669)) (node (node (lf 14161436819) (lf 16241279062) (lf 14161436819) (lf 14161436819)) (lf 12953460905) (lf 1744981) (lf 3211535)) (node (lf 50031738724379) (lf 1107986675685277846) (lf 12839352759550854397980) (lf 3342667)) (node (lf 122056462254230) (lf 12685107381) (lf 136905372803273) (lf 100065222246416))) (node (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (lf 12416524455) (lf 5167996941) (lf 16577880295)) (node (node (lf 17044108140563) (lf 15436914790) (lf 17044108140563) (lf 17044108140563)) (lf 63225878470707) (lf 48934106587159) (lf 3440927)) (node (lf 120407060603019) (lf 66524816023577) (lf 1585320401323098144) (lf 3277149)) (node (lf 53328528777233) (lf 1441187618913452064) (lf 15168258218) (lf 100065759117336)))) (node (node (node (node (lf 1335435) (lf 119857237147676) (lf 1335435) (lf 1335435)) (lf 319523) (lf 11953940565911115726914) (lf 132507057660081)) (node (node (lf 114909770817673) (lf 126456320278586) (lf 114909770817673) (lf 114909770817673)) (lf 4094009387) (lf 1712209) (lf 1121530463204868280)) (node (lf 819742003801809042) (lf 7852171315) (lf 136354006204616) (lf 3424567)) (node (lf 121506840682651) (lf 9150449853405433594008) (lf 6913024039) (lf 3285391))) (node (node (node (lf 11208417415) (lf 10604027934) (lf 11208417415) (lf 11208417415)) (lf 1482925) (lf 5973286983) (lf 134706483716275)) (node (node (lf 3422773267) (lf 786499) (lf 3422773267) (lf 3422773267)) (lf 1441962) (lf 50033618231379) (lf 3227907)) (node (lf 101715094462601) (lf 1499191) (lf 120410684874907) (lf 3178821)) (node (lf 1288047087694594070) (lf 1548349) (lf 1908841) (lf 3424633))) (node (node (node (lf 2885787659) (lf 14630469667) (lf 2885787659) (lf 2885787659)) (lf 15503515783) (lf 1663051) (lf 136905641320661)) (node (node (lf 46731190542357) (lf 15369715802) (lf 46731190542357) (lf 46731190542357)) (lf 16174817457) (lf 6241853525) (lf 3178773)) (node (lf 50029859659787) (lf 1515577) (lf 14832853197) (lf 3408215)) (node (lf 35736342749213) (lf 106115557138589) (lf 8855486620552901755048) (lf 9664380944))) (node (node (node (lf 95118293082253) (lf 12214517814) (lf 95118293082253) (lf 95118293082253)) (lf 11879653513) (lf 14832738507) (lf 2039929)) (node (node (lf 47832447000599) (lf 16242221170) (lf 47832447000599) (lf 47832447000599)) (lf 92487031319405306755432466) (lf 1540278906820018198) (lf 3178789)) (node (lf 102815008776331) (lf 136901614297269) (lf 1859683) (lf 3408225)) (node (lf 53330676293657) (lf 106115557105825) (lf 16175177901) (lf 10201251864)))) (node (node (node (node (lf 1006706695) (lf 131951865233436) (lf 1006706695) (lf 1006706695)) (lf 1368227) (lf 1745101) (lf 1085497268139327664)) (node (node (lf 936836693155217544) (lf 12885450816) (lf 936836693155217544) (lf 936836693155217544)) (lf 11879686315) (lf 53331750363153) (lf 15906611389)) (node (lf 1253401) (lf 7852171285) (lf 51133398212635) (lf 3391803)) (node (lf 121508719730843) (lf 1531963) (lf 135805324288199) (lf 3482023))) (node (node (node (lf 1122313) (lf 133051511095326) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 5436416009) (lf 133605898215603)) (node (node (lf 10403094675) (lf 16241279043) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 50033618214931) (lf 3350935)) (node (lf 7969822190145161576596) (lf 1396146674501730326) (lf 990912328639266970) (lf 3293509)) (node (lf 122606352326811) (lf 33539064438813) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 5033287691) (lf 1876131) (lf 5033287691) (lf 5033287691)) (lf 3288670247) (lf 14698520779) (lf 16712114389)) (node (node (lf 117108257235091) (lf 136354072559706) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833297) (lf 14564368595) (lf 3490073)) (node (lf 85232590957988797898440714) (lf 35737953558553) (lf 14832738461) (lf 3539287)) (node (lf 53328528793625) (lf 12953559197) (lf 15906660523) (lf 126453501706256))) (node (node (node (lf 17043571204107) (lf 15369420854) (lf 17043571204107) (lf 17043571204107)) (lf 1342096881098178570) (lf 14027432077) (lf 1693419988130136120)) (node (node (lf 30238650327047) (lf 133056342933606) (lf 30238650327047) (lf 30238650327047)) (lf 133603213615283) (lf 53332287348809) (lf 3309861)) (node (lf 120409073868939) (lf 101717107875993) (lf 827491) (lf 3514795)) (node (lf 106113677910173) (lf 106115490054304) (lf 16175177933) (lf 15369175064))))) (node (node (node (node (node (lf 548871) (lf 86871887822876) (lf 548871) (lf 548871)) (lf 106113677893785) (lf 680003) (lf 1974385)) (node (node (lf 44533509398543) (lf 105565599039546) (lf 44533509398543) (lf 44533509398543)) (lf 12550774955) (lf 14966989003) (lf 136905775456441)) (node (lf 100615582834835) (lf 6863008549520194945170) (lf 66526963769429) (lf 3309867)) (node (lf 1286173) (lf 136901614280857) (lf 1941733) (lf 3342691))) (node (node (node (lf 4764852231) (lf 100066161770526) (lf 4764852231) (lf 4764852231)) (lf 10773348927599370633250) (lf 12027736542807803314182) (lf 1666395641519816786)) (node (node (lf 1543675923) (lf 15369502784) (lf 1543675923) (lf 1543675923)) (lf 11879686285) (lf 16174948553) (lf 134156258083004)) (node (lf 84628054252200188107210760) (lf 12685090997) (lf 122610379350227) (lf 3350935)) (node (lf 6936696433977169445004) (lf 1414162721943142426) (lf 127008828350631) (lf 3539315))) (node (node (node (lf 92919001391241) (lf 12483584058) (lf 92919001391241) (lf 92919001391241)) (lf 12282306727) (lf 13490512009) (lf 1108019114164240562)) (node (node (lf 14161207443) (lf 1876054) (lf 14161207443) (lf 14161207443)) (lf 12953460909) (lf 119860996235410) (lf 3383707)) (node (lf 32437673631771) (lf 100617327796375) (lf 53332555816989) (lf 3342663)) (node (lf 999887088878043286) (lf 106115557187741) (lf 132506789404841) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 16241279011) (lf 13624254603) (lf 13624254603)) (lf 7046832169) (lf 1679437) (lf 16712130803)) (node (node (lf 954848893111279762) (lf 16241279072) (lf 954848893111279762) (lf 954848893111279762)) (lf 8855301943827363070096) (lf 16443449557) (lf 3522845)) (node (lf 102814874558611) (lf 66524816023605) (lf 53332555800657) (lf 3490139)) (node (lf 35736342732825) (lf 35738222010417) (lf 129757540335786) (lf 86871619387416)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 864779649745649808) (lf 696387) (lf 13577312604388730732592)) (node (node (lf 82209907429036952849055752) (lf 12483035194) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550758539) (lf 14899871946) (lf 1121531563521933496)) (node (lf 100615985488019) (lf 8929061901273685835922) (lf 103972048106303450790821912) (lf 3309875)) (node (lf 85837127663781805736280076) (lf 136901614182553) (lf 7047274567) (lf 3162479))) (node (node (node (lf 10134560903) (lf 10603905054) (lf 10134560903) (lf 10134560903)) (lf 1417385) (lf 126457260597382) (lf 135806129692883)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (lf 11879669927) (lf 132505178546321) (lf 3162371)) (node (lf 101715094462613) (lf 16443220149) (lf 121510733373595) (lf 3506497)) (node (lf 8117414155484147122316) (lf 103366643826842) (lf 1044962122311188646) (lf 3342709))) (node (node (node (lf 900812294652502150) (lf 1335363) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875314855) (lf 15638143177) (lf 13724904574675183108148)) (node (node (lf 7748434236364146507923) (lf 16643981398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879653521) (lf 5973385299) (lf 3244303)) (node (lf 32437673615379) (lf 9076626847213796245654) (lf 12839366271999003951132) (lf 3211601)) (node (lf 1318945) (lf 103916399599773) (lf 136905372803241) (lf 102264245534736))) (node (node (node (lf 909820593553113227) (lf 102266795671606) (lf 909820593553113227) (lf 909820593553113227)) (lf 11342766217) (lf 6241787981) (lf 16577880247)) (node (node (lf 17044108140551) (lf 16107044965) (lf 17044108140551) (lf 17044108140551)) (lf 63225610002451) (lf 1540279456911474758) (lf 3473695)) (node (lf 120409073885339) (lf 66524279021593) (lf 1585320401323032608) (lf 3342685)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 1941613) (lf 102264782405656)))) (node (node (node (node (lf 1335443) (lf 10469769244) (lf 1335443) (lf 1335443)) (lf 352291) (lf 1679561) (lf 132506789224625)) (node (node (lf 114910844559497) (lf 131953878499386) (lf 114910844559497) (lf 114910844559497)) (lf 3020251149) (lf 62128917192781) (lf 16443613405)) (node (lf 819738705199775878) (lf 3825639445) (lf 119311240331416) (lf 3506487)) (node (lf 121506572230805) (lf 9150418326558640242840) (lf 6912794663) (lf 3309935))) (node (node (node (lf 13355901063) (lf 15369224222) (lf 13355901063) (lf 13355901063)) (lf 1876141) (lf 7047028807) (lf 134706483585203)) (node (node (lf 5570256915) (lf 827459) (lf 5570256915) (lf 5570256915)) (lf 1441958) (lf 63227757764691) (lf 3285391)) (node (lf 119309428007049) (lf 11437233557518980268054) (lf 999920078253867210) (lf 3195205)) (node (lf 1288047087694594062) (lf 35738222026805) (lf 66528037642343) (lf 3449251))) (node (node (node (lf 5033271307) (lf 14631067738) (lf 5033271307) (lf 5033271307)) (lf 127005875298439) (lf 1486229663507824650) (lf 136905641320629)) (node (node (lf 10182981059645284720658) (lf 126458467762266) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16174686353) (lf 5973385237) (lf 3277077)) (node (lf 50031738740763) (lf 35737953558581) (lf 121510733389981) (lf 3424599)) (node (lf 53328528793629) (lf 12953559221) (lf 9150634525732254580904) (lf 119856431841296))) (node (node (node (lf 112710479126669) (lf 119858981978166) (lf 112710479126669) (lf 112710479126669)) (lf 15637815465) (lf 13758980237) (lf 66528305946681)) (node (node (lf 30238650327059) (lf 16643981413) (lf 30238650327059) (lf 30238650327059)) (lf 102816619602099) (lf 1777753) (lf 3195173)) (node (lf 120407194820747) (lf 106115288719529) (lf 13060754226330580041762) (lf 3440993)) (node (lf 53330676293649) (lf 106115288670369) (lf 1941709) (lf 119856968712216)))) (node (node (node (node (lf 2617319431) (lf 133051376877596) (lf 2617319431) (lf 2617319431)) (lf 1400995) (lf 1876173) (lf 132506990543024)) (node (node (lf 936845490254913676) (lf 12885606464) (lf 936845490254913676) (lf 936845490254913676)) (lf 12684992683) (lf 62128917192721) (lf 16376496348)) (node (lf 48932092846103) (lf 12416622771) (lf 1558296054712647754) (lf 3440955)) (node (lf 121506840682645) (lf 33539064487963) (lf 135805324288167) (lf 3359091))) (node (node (node (lf 9740205152083120300038) (lf 136350046027806) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 56628540153895) (lf 7047028745) (lf 1108019665061036242)) (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 102158438002440724053245970) (lf 3449251)) (node (lf 7969822186296669536392) (lf 1396146124410372118) (lf 999919527894007962) (lf 3342661)) (node (lf 122606352326807) (lf 35738221912093) (lf 66528037642281) (lf 3219847))) (node (node (node (lf 2885902347) (lf 15435874339) (lf 2885902347) (lf 2885902347)) (lf 3825541159) (lf 1794251) (lf 16712114357)) (node (node (lf 99516339626131) (lf 827488) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 14832804051) (lf 3522841)) (node (lf 87421711769747) (lf 66524816023607) (lf 995415378645057692) (lf 3293529)) (node (lf 35736342749201) (lf 12685058205) (lf 15906463915) (lf 131951059927056))) (node (node (node (lf 17043571204103) (lf 126456051843126) (lf 17043571204103) (lf 17043571204103)) (lf 12550774955) (lf 15906611405) (lf 1693419987324829752)) (node (node (lf 47830836371463) (lf 136354877866086) (lf 47830836371463) (lf 47830836371463)) (lf 133602810945683) (lf 66526963769431) (lf 3326245)) (node (lf 6862900449933387776138) (lf 136901614297257) (lf 860261) (lf 3539297)) (node (lf 88521357598865) (lf 106115489988768) (lf 16175177901) (lf 126454038577176))))) (node (node (node (node (node (lf 548875) (lf 10940022812) (lf 548875) (lf 548875)) (lf 106113677893777) (lf 811075) (lf 7584161873)) (node (node (lf 44533509398537) (lf 12482797626) (lf 44533509398537) (lf 44533509398537)) (lf 12550758539) (lf 14966988999) (lf 136905641238745)) (node (lf 87421443301511) (lf 8929061901273753084066) (lf 53332287332377) (lf 3326251)) (node (lf 51129237069845) (lf 106115288604825) (lf 2007269) (lf 3457383))) (node (node (node (lf 2617434119) (lf 102265185058846) (lf 2617434119) (lf 2617434119)) (lf 1384611) (lf 15503794375) (lf 1666395641519816754)) (node (node (lf 1812111379) (lf 126456722931776) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 14027399313) (lf 134156258083004)) (node (lf 84628054252200188107194376) (lf 12416622741) (lf 122610379350219) (lf 3375425)) (node (lf 8117288054694580748428) (lf 103916399648939) (lf 135805189808295) (lf 3178869))) (node (node (node (lf 110511187435657) (lf 12885426211) (lf 110511187435657) (lf 110511187435657)) (lf 11342766215) (lf 14564335817) (lf 2007157)) (node (node (lf 12013756563) (lf 15435874390) (lf 12013756563) (lf 12013756563)) (lf 11879686289) (lf 133055135768722) (lf 3211529)) (node (lf 50029859676187) (lf 828762948696850582) (lf 53332555767837) (lf 3162443)) (node (lf 122056529404058) (lf 12953559227) (lf 136904835915977) (lf 86871082516496))) (node (node (node (lf 11476885643) (lf 16241680498) (lf 11476885643) (lf 11476885643)) (lf 7046766601) (lf 5436448843) (lf 16712130791)) (node (node (lf 954862087519248530) (lf 16643981408) (lf 954862087519248530) (lf 954862087519248530)) (lf 1466419) (lf 16443482325) (lf 3359007)) (node (lf 120407060603027) (lf 35737953443865) (lf 53332555800609) (lf 3539291)) (node (lf 53328528777241) (lf 11806208974138999439392) (lf 15839346858) (lf 10200834072)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 864779649745617040) (lf 630857) (lf 132507057856721)) (node (node (lf 97316510998665) (lf 12483076154) (lf 97316510998665) (lf 97316510998665)) (lf 1417261) (lf 14899871942) (lf 1121531563521802424)) (node (lf 100615985488007) (lf 1482805) (lf 136903762026649) (lf 3359031)) (node (lf 85837127663781805736230924) (lf 7084382990303170461848) (lf 7047274535) (lf 3211631))) (node (node (node (lf 11208302727) (lf 119857371365406) (lf 11208302727) (lf 11208302727)) (lf 1482921) (lf 1646665) (lf 135806129692851)) (node (node (lf 3422740499) (lf 704579) (lf 3422740499) (lf 3422740499)) (lf 11812552870) (lf 1080978823225868432) (lf 3187075)) (node (lf 101715631349911) (lf 16443154581) (lf 122610245066955) (lf 3522881)) (node (lf 8117414157133615890572) (lf 103366643761306) (lf 1108013067185733798) (lf 3252619))) (node (node (node (lf 1138699) (lf 704547) (lf 1138699) (lf 1138699)) (lf 12282290311) (lf 14564270217) (lf 13724918087123332661300)) (node (node (lf 1220629) (lf 14630518874) (lf 1220629) (lf 1220629)) (lf 16174686377) (lf 6241820755) (lf 3457297)) (node (lf 50029859659795) (lf 1107986675685179542) (lf 14832853205) (lf 3162451)) (node (lf 18144022470681) (lf 12685107373) (lf 132506789159081) (lf 105562780467216))) (node (node (node (lf 42333143965709) (lf 105565330604086) (lf 42333143965709) (lf 42333143965709)) (lf 15637749927) (lf 5436448781) (lf 16577781943)) (node (node (lf 30238650343447) (lf 16108003440) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 1540279456911474710) (lf 3490079)) (node (lf 102815008776339) (lf 106115288719541) (lf 1585320401054597152) (lf 3318163)) (node (lf 35736342700049) (lf 1441187618644951072) (lf 1974509) (lf 105563317338136)))) (node (node (node (node (lf 89070240874630) (lf 15369207836) (lf 89070240874630) (lf 89070240874630)) (lf 417827) (lf 1745097) (lf 132506990739664)) (node (node (lf 114910844690577) (lf 133053390143546) (lf 114910844690577) (lf 114910844690577)) (lf 4094042157) (lf 53331750395921) (lf 16443613373)) (node (lf 819742003801809030) (lf 7852204085) (lf 1794139) (lf 3522871)) (node (lf 103914386186381) (lf 9150449853405433495704) (lf 13208337187768711561254) (lf 3342703))) (node (node (node (lf 13356032135) (lf 126454441230366) (lf 13356032135) (lf 13356032135)) (lf 1876149) (lf 5973352521) (lf 135805995344083)) (node (node (lf 5570453523) (lf 15435874371) (lf 5570453523) (lf 5570453523)) (lf 1392806) (lf 63228026200147) (lf 3293443)) (node (lf 6789122479188201341064) (lf 1396146674501828646) (lf 999920078253867162) (lf 3227973)) (node (lf 1288047087694561294) (lf 35738222026797) (lf 66527500755017) (lf 3506553))) (node (node (node (lf 1812062219) (lf 786467) (lf 1812062219) (lf 1812062219)) (lf 8486322021408760414342) (lf 14698520779) (lf 16443662549)) (node (node (lf 10182981059645553156114) (lf 131956025983066) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 106114751766673) (lf 6241820693) (lf 3375385)) (node (lf 50031738707987) (lf 66524279136309) (lf 14832853149) (lf 3473751)) (node (lf 18144022437905) (lf 106115557073053) (lf 9150666052578913616040) (lf 9664462864))) (node (node (node (lf 918828891648401546) (lf 12214599734) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637881001) (lf 14832771277) (lf 1693419988130267224)) (node (node (lf 47830836371475) (lf 16644874360) (lf 47830836371475) (lf 47830836371475)) (lf 100617462112403) (lf 53332287348821) (lf 3227941)) (node (lf 120409073901723) (lf 106115288719513) (lf 16309346531) (lf 3473761)) (node (lf 88521357631641) (lf 869298094524989600) (lf 1941677) (lf 10201333784)))) (node (node (node (node (lf 4764803079) (lf 136349911810076) (lf 4764803079) (lf 4764803079)) (lf 1466531) (lf 1876181) (lf 132506722107568)) (node (node (lf 936845490254913672) (lf 119859653066816) (lf 936845490254913672) (lf 936845490254913672)) (lf 11611234445) (lf 12396716465226405969936) (lf 16376496316)) (node (lf 48932092846101) (lf 12685058227) (lf 1558296054712647706) (lf 3506491)) (node (lf 103914654638221) (lf 1414163272303001642) (lf 128108608413863) (lf 3391859))) (node (node (node (lf 9740205152083657170950) (lf 12214255651) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 56628540137479) (lf 14027399367) (lf 1108019665061036210)) (node (node (lf 14161191059) (lf 14630469718) (lf 14161191059) (lf 14161191059)) (lf 35737416572945) (lf 133605361361107) (lf 3482023)) (node (lf 7969822190145161576584) (lf 101717107957927) (lf 1810525) (lf 3162439)) (node (lf 122606218076311) (lf 11658617006051033448476) (lf 108807456308923179341512744) (lf 3416479))) (node (node (node (lf 5033385995) (lf 15436374118) (lf 5033385995) (lf 5033385995)) (lf 7046766631) (lf 14698504331) (lf 136905641074869)) (node (node (lf 99516339658901) (lf 1876064) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 16443416787) (lf 3244315)) (node (lf 87421711769739) (lf 66524279136297) (lf 1827035) (lf 3359067)) (node (lf 53328528793617) (lf 12684992669) (lf 15235375275) (lf 133050571571216))) (node (node (node (lf 1215980696489771014) (lf 131953610063926) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 11611234443) (lf 14832738445) (lf 13872496542763149099064)) (node (node (lf 47832447049751) (lf 133057014022256) (lf 47832447049751) (lf 47832447049751)) (lf 102816619585683) (lf 53332287348761) (lf 3162407)) (node (lf 8043492070650799079562) (lf 136901614297241) (lf 958565) (lf 3162467)) (node (lf 106113677910169) (lf 106115221553312) (lf 15906480301) (lf 131951596797976))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 100066027552796) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677861009) (lf 598083) (lf 7584161841)) (node (node (lf 82208726765350394861289480) (lf 12482953274) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1532075) (lf 122059750981830) (lf 136905641238713)) (node (lf 100615985504407) (lf 8929043885775664726162) (lf 66526963769417) (lf 3162419)) (node (lf 85837127537679366701088780) (lf 136902151184553) (lf 1892455) (lf 3211625))) (node (node (node (lf 4764917767) (lf 105563719991326) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 13490512007) (lf 1666395641519685682)) (node (node (lf 3422724115) (lf 131954281152576) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 16174948497) (lf 2023647)) (node (lf 88520954929301) (lf 16443187381) (lf 121510733439179) (lf 3408193)) (node (lf 8117414157133615939732) (lf 103916399583387) (lf 1108013067185963206) (lf 3277173))) (node (node (node (lf 110512261177481) (lf 12886237248) (lf 110512261177481) (lf 110512261177481)) (lf 15503532199) (lf 15638077641) (lf 66528306159701)) (node (node (lf 14161240211) (lf 16107044950) (lf 14161240211) (lf 14161240211)) (lf 16174686381) (lf 133055538421906) (lf 3260681)) (node (lf 50029725442067) (lf 1107986675685277862) (lf 53332555702301) (lf 3260747)) (node (lf 122056529404054) (lf 103916399665309) (lf 136904835915945) (lf 10939924496))) (node (node (node (lf 13624369291) (lf 16643981347) (lf 13624369291) (lf 13624369291)) (lf 11879653543) (lf 6241755211) (lf 16712130743)) (node (node (lf 1237015) (lf 15435874405) (lf 1237015) (lf 1237015)) (lf 32439284424723) (lf 14832803989) (lf 3408159)) (node (lf 102814874558603) (lf 66524816023593) (lf 1585320401323098192) (lf 3244381)) (node (lf 35736342732817) (lf 1441187618913452080) (lf 129757540335786) (lf 10939990040)))) (node (node (node (node (lf 1204363) (lf 10469687324) (lf 1204363) (lf 1204363)) (lf 864779649611399312) (lf 696397) (lf 132507057856689)) (node (node (lf 114910844559501) (lf 15369453626) (lf 114910844559501) (lf 114910844559501)) (lf 3288703019) (lf 14899822790) (lf 1121531562716496056)) (node (lf 711652314142883974) (lf 4094074931) (lf 136903761928345) (lf 3408183)) (node (lf 103914654638235) (lf 9150449853405433594024) (lf 6913024071) (lf 3244399))) (node (node (node (lf 13355786375) (lf 10603986974) (lf 13355786375) (lf 13355786375)) (lf 1876137) (lf 5436416071) (lf 134706483716307)) (node (node (lf 5570224147) (lf 14630469699) (lf 5570224147) (lf 5570224147)) (lf 11812552870) (lf 1728595) (lf 3195139)) (node (lf 119307817394327) (lf 9002857885867424759956) (lf 122610245066907) (lf 3547567)) (node (lf 1302559) (lf 102816283967642) (lf 1108012517094375590) (lf 3375481))) (node (node (node (lf 1006739467) (lf 1335382) (lf 1006739467) (lf 1006739467)) (lf 15503646887) (lf 15638012041) (lf 16712114419)) (node (node (lf 15944596496403) (lf 14630559834) (lf 15944596496403) (lf 15944596496403)) (lf 12953460881) (lf 7852433491) (lf 3522833)) (node (lf 32437673615371) (lf 1107986125593821334) (lf 121510733455517) (lf 3359063)) (node (lf 18144022470673) (lf 12685107357) (lf 136904835670185) (lf 9664225296))) (node (node (node (lf 86321394720907) (lf 12214362166) (lf 86321394720907) (lf 86321394720907)) (lf 12416589993) (lf 14027432139) (lf 1117028513516142774)) (node (node (lf 47830836387863) (lf 16241279077) (lf 47830836387863) (lf 47830836387863)) (lf 92487031301390908245950482) (lf 1540279456911376406) (lf 3522847)) (node (lf 120407194820755) (lf 101717107974297) (lf 12986944727638820388896) (lf 3375457)) (node (lf 53328528744465) (lf 106115557171377) (lf 16175177933) (lf 10201096216)))) (node (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 811043) (lf 1876169) (lf 132506990739632)) (node (node (lf 792721505079361672) (lf 136351925076026) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288702989) (lf 62128917192777) (lf 16443482301)) (node (lf 819742003734659206) (lf 4094074901) (lf 51133398278171) (lf 3359035)) (node (lf 121506572230797) (lf 9150449853405299277976) (lf 128108608643239) (lf 3457393))) (node (node (node (lf 891803995751907463) (lf 131951999451166) (lf 891803995751907463) (lf 891803995751907463)) (lf 1026919682631073954) (lf 7047094345) (lf 135805995212979)) (node (node (lf 10134659219) (lf 16107044931) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 63228026216531) (lf 3326211)) (node (lf 7969714099905612644488) (lf 1396146674501828630) (lf 999920078253801626) (lf 3260741)) (node (lf 88521357615255) (lf 35738222026781) (lf 66527500754985) (lf 3539321))) (node (node (node (lf 2885804043) (lf 1335392) (lf 2885804043) (lf 2885804043)) (lf 1384489) (lf 1679563) (lf 16443662517)) (node (node (lf 86321931657363) (lf 133055537627226) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 7852433429) (lf 3424537)) (node (lf 50031738707979) (lf 35737953558569) (lf 14832803997) (lf 3490135)) (node (lf 35736342749209) (lf 12953559213) (lf 15906660555) (lf 15369109520))) (node (node (node (lf 918828892453707914) (lf 12214640694) (lf 918828892453707914) (lf 918828892453707914)) (lf 1400875) (lf 15906513101) (lf 1693419988130267192)) (node (node (lf 47832446984211) (lf 131956831289446) (lf 47832446984211) (lf 47832446984211)) (lf 133602945179827) (lf 48934106603545) (lf 3260709)) (node (lf 120409073868947) (lf 136902151184567) (lf 1089997568963535010) (lf 3490145)) (node (lf 88521357631633) (lf 106115490054320) (lf 15906480301) (lf 10201374744)))) (node (node (node (node (lf 1543626759) (lf 10603487262) (lf 1543626759) (lf 1543626759)) (lf 1859747) (lf 125358554317000) (lf 1990771)) (node (node (lf 7674638256168252833928) (lf 12885688384) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218155) (lf 16174948557) (lf 16376365244)) (node (lf 48932092911641) (lf 12148170901) (lf 1558296054712582170) (lf 3522875)) (node (lf 121508719763613) (lf 1414163272303001626) (lf 135805190037703) (lf 3424627))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 10846928731713944436742) (lf 14564270279) (lf 1108019665060905138)) (node (node (lf 10403111059) (lf 786518) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 133604958691475) (lf 3514795)) (node (lf 7969822190145161560200) (lf 101717107859607) (lf 53332555817045) (lf 3211591)) (node (lf 87971601793174) (lf 106115557187765) (lf 136905372803303) (lf 3383707))) (node (node (node (lf 5033517067) (lf 16107044899) (lf 5033517067) (lf 5033517067)) (lf 3825606697) (lf 1663115) (lf 16443416757)) (node (node (lf 117108525703317) (lf 15435874400) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 14295916693) (lf 3391773)) (node (lf 102815008792731) (lf 66524279136281) (lf 14967070879) (lf 3391835)) (node (lf 53330676293663) (lf 7084401006900703232156) (lf 15839543498) (lf 136349106503696))) (node (node (node (lf 1187857) (lf 133053121708086) (lf 1187857) (lf 1187857)) (lf 1417387) (lf 15906480269) (lf 136905775554793)) (node (node (lf 47832446984199) (lf 136355548954736) (lf 47832446984199) (lf 47832446984199)) (lf 133603213631667) (lf 48934106505241) (lf 3309863)) (node (lf 8043618171440365453450) (lf 106115288703129) (lf 1876195) (lf 3228003)) (node (lf 106113677910161) (lf 581699) (lf 925799) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122a481c445083d 0x1b92482c48f087a 0x241e39286e58f7e 0x16cc47249098362) (w 0x14243fe490b91be 0x6c2486c8ff11c2 0x225c0ef890f82a6 0xeaa488c8d91076)) (q (w 0x12842454913817e 0x1cb6360872c922b 0x1afc395491787da 0xeaa48cc6ed07da) (w 0x1ecc3d8491b8282 0x19dc48fc729123b 0x54c445492187da 0x19e436087b69247))) (q (q (w 0x15d42d349258dde 0x24a63d98772924f 0x24ae2b687b18f62 0x77c2b6492d8cf2) (w 0x234c0a98890925f 0x24ce372876e9263 0x1dba49ac7bf0f5d 0x1efc38b49378f7e)) (q (w 0x1f6249cc76f0e2f 0x1f1249dc8f70936 0x1be249ec8370936 0x24fe11187390eda) (w 0x1af43c249418822 0x24d649a870c8f0b 0xd224a1c45b0a65 0x9b42ea494586a2)))) (q (q (q (w 0x25262378902928f 0x129420f494b891a 0x1b04377494d8942 0x253e14382b48ddf) (w 0x2546084824d0699 0x20624a9c2ff0751 0x243a4aac8d50a86 0x25660ef895781fa)) (q (w 0x20924adc3b71031 0x39c1a4495d850e 0x258608281c692bf 0x258e24d81ef0ad9) (w 0x123a4b2c1530365 0x76c3ea494b9296 0x7d4407496783be 0x142445e87f10a86))) (q (q (w 0x72c2b6856b09f6 0x1c1e3dc870692d3 0x174a4b5c35b0669 0x246a4b6c4410b3a) (w 0x3b40da491b8762 0xc6c181496f83b2 0xa6c14f869c92e3 0x25d638b872492e7)) (q (w 0x17b430a4977873a 0x25ee12785a892f3 0x177a4bec64f0c7d 0xdfc11b497f8bda) (w 0xf641e788829303 0x26161e783aa9307 0x4d24c3c84f0029 0x1de43bb498986f2))))) (q (q (q (q (w 0x15ac4c5c72b0eef 0x1aee35d8710931b 0x1d72388c9330ad5 0x263e3b7875d8f7e) (w 0x1c624c8c6bf0e39 0x264e37387198f7a 0x524c8c9910ec5 0x26341f5485390a6)) (q (w 0x211e4238014932b 0x5242bc8570029 0x1e4437b48439086 0x265e06982230da6) (w 0xf5c35082a507f5 0x26061c289809333 0xfaa4cdc24f0559 0x216400a499d9316))) (q (q (w 0x1c324cfc41f10b3 0x247c33c49a18f7e 0x269639683ea9347 0xce44d3c9a10e49) (w 0x26ae172839e9353 0xce44d6c6bf0e25 0x161434d49af8dda 0x1ecc3a949b18b06)) (q (w 0x13bc4dac6e91367 0x1d3e3df874e936f 0x1aec37449b98f5e 0x26f605f81169377) (w 0xfea41fc83f0029 0x27061eb89bf8586 0x226c438835b1195 0x2716127834e9387)))) (q (q (q (w 0x22024e3c551083d 0x272643a887109f6 0x1bb24e5c74f0edd 0xd6c47246bf8d7e) (w 0x1c22376c875113e 0x1ace37b82f10d66 0x1c26461884f046d 0xea2427c7310821)) (q (w 0x1a724e6c21b043a 0x26044e7c5830b0a 0x1ae437d4981939a 0xc4c49f46b98446) (w 0x19ac35446fb8822 0xea419e82b4927f 0x4040e149cd84f6 0x274e327868c93a3))) (q (q (w 0xf041fb82990751 0x275e2c2863c93ab 0xa1c15649d98afe 0x27760b881c893b7) (w 0x7224efc2870bc9 0xb441fb49e18ac2 0x279638c870e93c7 0x17824f3c64f0c79)) (q (w 0x1ef43af49e98aea 0x14744f6c75113d7 0x27c625b851c93df 0x27ce331864f0d11) (w 0x27d61eb82d707f5 0xad24fbc9b70369 0x12dc46949f9849e 0x205a4fec8f913f7)))))) (q (q (q (q (q (w 0x22524ffc891076e 0x2332500c81b076e 0x18ea501c813028a 0x174a502c57f0b0a) (w 0x281e30d8617088e 0x282612182c90565 0xefc505c2f30751 0x16042c2868a941b)) (q (w 0x1af635e8796941f 0x1e5e14d82a70bc9 0x284620a84190959 0xe441c9826f07f5) (w 0x1232509c3270d02 0x8b41c84a158852 0x8c41c94391872a 0x1ecc3cf43958456))) (q (q (w 0x1efe3df879a8f3f 0x1e7450bc7bd0e1d 0x286e17283a89433 0x232250ec4910919) (w 0xeaa50fc8c50cd2 0xe7a510c31b0646 0x28961f48a2392ea 0x1bc4513c7b90d55)) (q (w 0x19da514c223000e 0x191c33c4a2b8b62 0x28b628486788c8f 0x186a3cec7bd0f39) (w 0x1e6c3124a2f856e 0x113402446c38d86 0x232c33288c48f37 0x28ce33188c89463)))) (q (q (q (w 0x1aac0034a359196 0x10f421546ab8d5a 0x15be284856e8d5b 0x215a51bc0330919) (w 0x24d433d4a3982de 0x1ab42454a3b8672 0x86c15a46ad891e 0xd6c4004a3d8432)) (q (w 0x25d41d04a3f86b2 0x290e251841e9483 0x177a360c6c10e3d 0xd7c516471f88b6) (w 0x87c2bf8576945b 0x19403385e8948b 0xd7c0fe87f4948f 0x292647283310dda))) (q (q (w 0x1782525c45b091d 0x9dc15a4a4d8bda 0xd41594a4f8472 0x1a84272855a94a3) (w 0x295614382b094a7 0x1a7a529ca530d39 0x29663228a578762 0x1a6a52dc9e50669)) (q (w 0xd6c4134a5d8bda 0x21d433388e494bf 0x298e333887094c3 0x15da532c2e90c51) (w 0x15da533c6650cc6 0x271a2bbc66b0cda 0x29a629989c78a9a 0x1a7a535c9a7066d))))) (q (q (q (q (w 0xcac34d4a6d8642 0xa941584a6f8d42 0xa841584a71853e 0xac253ac29b14e7) (w 0xc412a4a7784ce 0x29e615882b504ce 0xe7a53dc0650569 0x7f43f84a7d85d2)) (q (w 0x29fe19889c306be 0x25a540c4dd0989 0x128c2464a8385b6 0x2a1e2e08614950b) (w 0x1d32544c4e50d41 0x19e23a6c7310f72 0x1ee43a24a8b8c8a 0x2a3635381c68e8b))) (q (q (w 0x2582547c2b70565 0x16c433d4a918d4e 0x2a561e2869e9527 0xce254bc6590d3d) (w 0xd7c4554a998472 0x2a7601881c89537 0x107a54fc5310391 0x9cc2e94aa189c2)) (q (w 0xf7a551c6150c36 0x285c3af4aa58542 0x2a9e26d841e942f 0x1742554c5010cf1) (w 0x2aae344868d04ea 0xad2556c2730d1d 0x1f9c00a4aaf8512 0xff419183fa8fcf)))) (q (q (q (w 0x1c51387309563 0xc741fc47318822 0x52513c9710606 0x9bc1c94225844a) (w 0xeba559c3fb07f2 0x138c34d4ab585fe 0x22f40a4880e956f 0x8bc023841e9573)) (q (w 0x26764ce8568808f 0x18ea55dc49b0ad9 0x198c4e94abd89ca 0x2afe22d848693a7) (w 0x2b0634482750d19 0x15a2359c6b30445 0x2b160d88ac39266 0x190a563c0ef0361))) (q (q (w 0x168c5224ac985fe 0x2b3617a83489597 0xcda567c7bd0dcd 0x12dc174851d142e) (w 0x2b464c983a0942f 0x6d2569c143158e 0xfa256ac3371376 0xb7430b49a39346)) (q (w 0xbc221804a95af 0x2b662df861c8887 0x13bc56dc9cb0ad9 0x2b7e10183f895bb) (w 0x243c3afcacf0ebd 0x1cc2567c1530a3e 0x1a2a570c4b90962 0x16c430e4ae38cca))))))) (q (q (q (q (q (q (w 0xda41f6867b056e 0x5413e823695cb 0xea2573c251048e 0x15b2574c3210656) (w 0x2bb60d98aeb9266 0x19ea577c1430361 0x24ae2d985091256 0x2b1c07784fd136d)) (q (w 0x29de53b82b495e3 0x15a2579c0670915 0x1e8257ac51d131e 0x2bde3b186230ef2) (w 0x114c35b87230e91 0x17cc2ef4af9800e 0x71a57ec45715f7 0x7ec0df4aff83f6))) (q (q (w 0x26b64d687569603 0x26ec19b4b03866e 0xfe2582c1b11377 0x24a42b44b0787b2) (w 0x26d40da47538ea6 0x2bac0d8492989da 0x26de4db81b095d7 0xa2c55a4b0981fa)) (q (w 0x2c3632a863a9617 0x2c3e12483790699 0x1c3239dc73b0821 0x12442b5470d926e) (w 0x2c4633186a8926f 0x1c523abc7790ead 0x10ac24447158e5e 0x2c562f9841e9627)))) (q (q (q (w 0x6c258bc98f0ad5 0x1db43d44b1981fa 0x2c6e208864b0e72 0x13b258ec26f0699) (w 0xd2258fc7731366 0x9a43474b218186 0x194c17b863c9647 0x1cd639a8410964b)) (q (w 0x16ba593c4290b5d 0x1a224a3c5a7128e 0x193c34d4b298b7e 0x2cb613685d09657) (w 0x2cbe32982f70c7d 0x1042598c1530a3d 0x1d3420847398e72 0x1d8e3bc87628e9b))) (q (q (w 0xcda599c1790a75 0x247c1f44b3581fa 0x177a59cc67b166f 0xec41fb4b3b88a2) (w 0x2cfe2ee848e967b 0x18525a0c4910ad9 0xc41a34b438b7e 0x8741844b458692)) (q (w 0x19862c286608613 0x952183c21d060d 0x87418542558432 0x25b62c0896c8617) (w 0xc0a182c21d0609 0x16042e84303843a 0x17562c085d48ba3 0x25c22e9c5810ba5))))) (q (q (q (q (w 0x15842454971843a 0x299e10f8a66968f 0x123a2bbc21f0aed 0x19ac5644b498ac2) (w 0x2ca63328b289593 0x16f213cc21304f1 0x15f432545bd8af6 0x114e20084528c97)) (q (w 0xbc2326c57d0c99 0x85417742f1842a 0xbb610a82ec85df 0x12ea11fc211047d) (w 0x84412044bb8806 0x108e1ff84228483 0x2a722b9c2170ae5 0x4245874a9d8ac2))) (q (q (w 0x250e2ae8942961f 0x232a4c0c3c51301 0x28f453c4a7f94fe 0x289e10e8a26947b) (w 0x2be253cc21b15cd 0x100c5704ae78802 0x2be60ea890e95c3 0x1a35ac6b5000d)) (q (w 0x1abc00346b78d6e 0x1e35880068d5f 0x88a358c6f10445 0x1bd411146f18de6) (w 0x1bd637b82228de7 0x1042111c6f90445 0x1cdc20846f78e66 0x1be63c786008823)))) (q (q (q (w 0x1802399c78d0c01 0x1e5430047378f26 0x18063c586008f1b 0x1b5a36fc7bd0dbd) (w 0x1e6436646d78f66 0x1b663bc86d88d9b 0x1b3a370c7790dc1 0x1cbc36d46cf8e5e)) (q (w 0x1b8e39786e28db7 0x1cf2397c7b90ef9 0x1ee437e473d8f72 0x18063dc86008dfb) (w 0x1bc2357c7bb0d5d 0x1eec37b46f18f76 0x1de63d6877e8def 0x1bca003c7ad000d))) (q (q (w 0x1eb439a46f38f5a 0x1b1e3c886c68e6b 0x1bd23a3c7910e8d 0x1e4420846f58f22) (w 0x1d063b687408823 0x1ad23adc76d0eb5 0x1db439c46b58eda 0x1c1639187048e73)) (q (w 0x5235bc7230d6d 0x8a400a42198432 0x87e10f80148453 0x5210dc21b0029) (w 0x89c00a421d843a 0x1c8e4258014844f 0x523b6c8210029 0x219400a477d90ba)))))) (q (q (q (q (q (w 0x1e2e43080148eff 0x523c7c8050029 0x1f1c00a479190d2 0x360068236802b) (w 0x8da008c011046d 0x10142b940138026 0x9b44b642378af2 0x1e4e0e68ad28ae7)) (q (w 0x8623cac1d915e1 0x1c641cf4799806a 0x44006821c8f5b 0x1ee61db83e88f67) (w 0x25023ddc47b0c35 0x1c2a2dac5b50b6e 0x26e427645b78d6a 0x115424547bd8cf2))) (q (q (w 0x1eb63d686e68f8f 0x2c62402c91d0cf5 0x17e45514821828a 0x217626d8abc9097) (w 0x218631e84dd0c85 0x130a432c3d507f5 0x32426148698186 0xfb448f867a92db)) (q (w 0x185415b85b1123f 0x12bc31f4abd8c36 0x2c0bf4ad385ca 0x2516172894495e3) (w 0xfa259ec3511679 0x27b42764b4b8e5a 0x12dc28080ef0a3a 0x1ef607887bc969b)))) (q (q (q (w 0x1a7a5a7c75f0a39 0xba45824b5189ba 0x2d561e7869e96a7 0x257a5abc0f109d9) (w 0xd7c3de495f85ca 0xfa452c86788f7b 0x1d643a7872d0f5e 0x2d6e33686a896b3)) (q (w 0x1e1e37887870b79 0x2b1a5aec45b0a6d 0x196434d4b5f83aa 0x2d8e2f8861696c3) (w 0x1a825b2c6450d19 0xcac3304b678656 0x2bde57b851a96d3 0x2da634d8b690d41))) (q (q (w 0x12ea5b5c1eb1339 0x156420f44bb8e9a 0x138455b474d8aae 0x2db60f883e8956f) (w 0xfea5b7c3d907f5 0x2dce1ec8b7185c2 0x2dd6220843d0c29 0x2dde30d84470c2d)) (q (w 0x192a5bcc5750bbd 0xc5633a867b062a 0xbdc325c6570c79 0x1cd43b3854896f7) (w 0x2dfe3c0823696fb 0x2e062f784590bbd 0x2e0e1f4898b0ad1 0x2b7a5c2cb4b0ef5))))) (q (q (q (q (w 0x90256fc3c51302 0x17b459d4b878dfe 0x2e2633486a89677 0x2e2e2d784410b51) (w 0x15a25c6c3c50759 0xedc5b54b1f963e 0x8fe37e823e96d7 0xeb45c7c31d060d)) (q (w 0x1c440d84b91875e 0x111422589788e23 0x195c17c863c9727 0xa2c0b383ac972b) (w 0x14dc06384c4972f 0x249e33489269733 0x2e6e33582ff068d 0x107a5cec6650d51))) (q (q (w 0x9e22a7c5530a9e 0x1a6a2a9c6f30e02 0xc6c18446f38bf2 0x94c380c34f069a) (w 0x17bc2ef4b9f821a 0x2e8e2e285a69743 0x2e96287850d083d 0x240a5d3c38907f9)) (q (w 0x14ca481c4e108ea 0x1e5c3504b999732 0x2c543504ba98bea 0x2eae0b28534962b) (w 0x2eb632d83710d15 0x1a8257dc45915f5 0x1a7a5d7c5f5079a 0x2ece32d8bb18792)))) (q (q (q (w 0xea41d680c5060d 0x7640778adc860f 0x2ede1b8868c976b 0x2ee62fa83dd0d41) (w 0x172c30b826f0d1d 0x10c09e4bbb8bda 0x17f62fe86a0977b 0x146a5dfc3b50d61)) (q (w 0x194c5db4bc18eba 0xa9c34f4bb78cc6 0x2f1607681b09787 0x1a325e3c475083d) (w 0xbfc1d54bc986fa 0x194c17c863e9797 0x2f3e0388096979b 0x2cac34e83cf0ab5))) (q (q (w 0x17ec34e4bd18c9e 0x107c2fc8b2a97a7 0x18ec4b6863c97ab 0x2f5e1e083f692db) (w 0x17425ecc1f70389 0x13644a14bdb84e6 0x2f7e481869a97bb 0x2e625f0c5f91749)) (q (w 0x240c52e445588aa 0x1d0c206842297c7 0x17405586b715ce 0x13ac28d851d004e) (w 0x9644a0405d89da 0x213c3a28452881b 0x1d1652285de8e87 0x188c31483110c99)))))))) (q (q (q (q (q (q (q (w 0x2f9e2fa869c97cb 0x1e045f2c23717c9 0x2fa620887390f4e 0x2fae27284dd1285) (w 0x11525abc4fd16ad 0x2d8420f44558832 0xbc09d4b61938e 0x108a017c42b0066)) (q (w 0x9e27684eb004e 0x1d1202ec4b700b9 0x2f72211c4510b0e 0x271c52e474589c2) (w 0x181c1f64bdd97d6 0x115c5d04beb8cf6 0x1ec63d885689743 0x1c7a5f6c4150ab5))) (q (q (w 0xafc35c471f8bda 0x2fbe1f682bb8576 0xcda5f8c3c50751 0x3f40da4bf38c42) (w 0x174211851a97eb 0x108e3ae874f096e 0x2a825fbc20507f1 0x16c42d64bf988e2)) (q (w 0x2ff622f848a97f7 0x290a48ac4571229 0x115c2454a43893e 0x2e4c55b841e97ff) (w 0x245c3bd4c018bda 0x104c20c8510922f 0x301603381c49807 0x7e41fd4c07891e)))) (q (q (q (w 0x2a9e2388aa69813 0x1dbc3a7875d00b9 0x302e2ff805d8ad2 0x108e2b484230edd) (w 0x15b23d4c7390f51 0x108450e4c0d89f6 0x303e214848e943b 0x16b25d5c4c11755)) (q (w 0x1cf40134c1184ce 0x1d5c3d0473d909e 0x1cf65f4873d1827 0x19942e3838b0d1d) (w 0x2e8e2128ba297d3 0x107a60ac55d0d51 0x2cac5514c1788ee 0x2baa60cc41f0bf2))) (q (q (w 0x12dc2764c1b8922 0x307e25b84ea983b 0x13c2610c10b0385 0xe82611c51b13da) (w 0x196c3464c259322 0x30a632d869e984f 0x1a7a615c0ed15a9 0x195c34e4c2d8cae)) (q (w 0x30c60788a16985f 0x1a3a619c0c90989 0x199c3544c35870e 0x11ce2398074986f) (w 0x1a3a61cc1490a39 0x15d44a34c3b8cce 0xc40618218987b 0x150c1e78806987f))))) (q (q (q (q (w 0x310e14485e49883 0x245e1b489170ad9 0x134c18980a9132d 0x147412f8297023a) (w 0xfa41f5818b0312 0x1dbc39686e30eba 0x1bea08ec3b70ef6 0x97c14b846d09a6)) (q (w 0x20fa269c18b0312 0x7ac43a46fb82b6 0x31161b48880932f 0x86a623c287075d) (w 0x15d42f44c4980ca 0x313616782b29897 0xac2627c54310e9 0x13644a54c5184ee))) (q (q (w 0x1bee0ae86fa98a7 0x21c262ac1e910e9 0x315e08087e909fa 0x316628483691705) (w 0x316e0a5814f0d6d 0x5360a681510d69 0x74c43683d9100d 0x150c5b54c5d83be)) (q (w 0xecc1b083e898bf 0xeb418e83ae86c3 0x4c008883e98c3 0x25e443e4c6390f2) (w 0x319e353894a98cb 0x31a621f841510f2 0x14fc2a086710e79 0x21c44398b69096e)))) (q (q (q (w 0x1234244855d0bae 0x17fc29e887710de 0x249c63485a710fe 0x2e4c43e85ff10f6) (w 0x112c216841509e6 0x27239ec445087e 0x77c3e4886d059e 0x21cc21181cb03ba)) (q (w 0x15742eb882310e2 0x21fc24684890ac2 0x13cc41e886f124e 0x169c39e844d088a) (w 0x108e43d843f0896 0x108a39ecb3110d5 0x10fc20a887918ce 0x108c2ff8c648847))) (q (q (w 0x108e43a84450896 0x2bd25b4c2d10559 0x346314b938a86 0x138c26c863a98cb) (w 0x21e422b8c0098cf 0x15742614c698912 0x18ec22b80c9090e 0x319c342841f0c7a)) (q (w 0x249c3348575187a 0x31ae22b8488987b 0x176c1ed8a7718c9 0x201c55b869f1772) (w 0x138c27088790a86 0xff2636c74510e6 0x1fa4167809d0266 0x7740ec886d0f92)))))) (q (q (q (q (q (w 0x31b460581cb03be 0x208c43a88710912 0x21cc41e886f0ac2 0x21fc635841f0e8a) (w 0x13cc2ff887b187a 0x31a443e88790846 0xa240354133891a 0x30f652e887c9817)) (q (w 0x1a92634c2870759 0x1dec39683eb0762 0x184443681f30ada 0x31be24882b705a2) (w 0x127c20f84e317c5 0x2f8e43c84230266 0x21c43b784b71781 0x11442798c6d0ace))) (q (q (w 0x2e2443f874510e6 0x21ec0998bc18922 0x21f44a5848f0bfe 0x21d42b0887917c6) (w 0x4cc5e0848e97c7 0x29142f44bc190ea 0x31b452a873c98e3 0x1d74247845118de)) (q (w 0x1f240ee856d0ede 0x21ec2ff887d094e 0x240c24884f31782 0x2f8c41188790266) (w 0xac239ec4e310ea 0xa1c4ef8bc18c22 0x30f62ff8c3c98db 0x201a637c57518cd)))) (q (q (q (w 0x1fa41d883db0f26 0x1754631850d0d3e 0x944306829f04ee 0x16bc2ef85e904da) (w 0x4cc48184230b4e 0x138c5f1882310f2 0x1dec4d2886c98c7 0xac42b682b7059e)) (q (w 0x1a7c2ec83b118ba 0x240c24884f3156e 0x269625684e310f2 0x10642118c631802) (w 0x138c2418c3d10f6 0x240c5f1882310ea 0x21c4353813310f2 0x26942f44c3d8e7a))) (q (q (w 0x30f4435828718da 0x21d45f188230846 0x4cc39e84830832 0x12dc57385208e7b) (w 0x21c443f80f5134b 0x54c03c807b16f2 0x1d744358965121e 0x1dec3b789df0dde)) (q (w 0x17fc0ee8abb10f6 0x11dc250887d0f92 0x107c4a48463093e 0x108c279883d10f2) (w 0x1cf45f188230266 0x1d144a5413390ea 0x21ca250c8790aba 0xaca099c4a10266))))) (q (q (q (q (w 0xb1c15844a18c26 0x12862cd84a08e7b 0x130a2cdc45d091d 0x168c15a494989b2) (w 0xa242f481331297 0x2f8e43e85ff10f6 0x1aa430885a50565 0x127c20f8133156e)) (q (w 0xad261ec8790846 0xa2462eca7704aa 0x122c5f18c3d18c7 0x252c2f44be38012) (w 0x2f8c2428b130512 0x117c00481330846 0x2c4e3348c6e9297 0x317c40385591831))) (q (q (w 0x21b42ae887510e6 0x21ac15b82d10d52 0x2a8c4ef861b14ce 0x2e8424f85ef148a) (w 0x21e443d85ff10fa 0x1a925f1c4570832 0x188c1d8853d0c8a 0x27ac3ce83a10a3a)) (q (w 0x12dc3ac87510d82 0x15744398153183e 0x21fc13b886b0d52 0x17944ef85710b3e) (w 0x21c421085df16f2 0x27ba60ccb471046 0x30624f7cc1f096e 0x108c5f184570be6)))) (q (q (q (w 0x24ba60cc13309e6 0x2e746014c3d9396 0x13cc5f18c19090a 0xad25f1c1330846) (w 0x77c2a54c198bb6 0x1d1c07d8769121e 0x119c02f845315ce 0x54c4f785210742)) (q (w 0xf3c1ec886b10da 0x1bbc25b883d0306 0x1d444f587590d82 0x27ba3a3c3b1183e) (w 0x1d1c4038145189e 0x21ec214883f0142 0x300434f887d0bfe 0x4cc21084f310e2))) (q (q (w 0x138c27084c91296 0x2f8c20f874510e6 0x1d1e43f88790846 0x21ec2ff8c0110f9) (w 0x313e43c8be31297 0x714637c96910e9 0x122c1d084910282 0x2adc34f8c190762)) (q (w 0xad413b828710d6 0x2e7435488810b4a 0x1b042b084e309c2 0x307c3a7876f0eb2) (w 0x21cc3a3882310e2 0x108c5f1841f0e8a 0x108443f84f310f2 0xad2099cc4f0266))))))) (q (q (q (q (q (q (w 0x2c4c4a54747806a 0x21e45f1841f0266 0x187c56541338846 0x14dc06385328847) (w 0x2f8e1ed869e9297 0xaca4fbc0ef13ed 0x91c2d44c1985a6 0x31ce353848c989f)) (q (w 0x146a434c4d910d1 0x13aa63ac569131e 0x20fa63bc52113da 0xc5263cc17102da) (w 0x21e463247a98f52 0x208c0ec887498cb 0x31f61c283fc98f7 0xdfc1fc4c7f85b6))) (q (q (w 0x2192641c3d11903 0x58c0d3486585aa 0xf441fc4c85879e 0x26c1388442990f) (w 0x298c44044438132 0x952531c50909fa 0xcc0894c898b4a 0x323613682549917)) (q (w 0xab2647c1ff07f9 0x3141d44c91848e 0xa8430d4c93875a 0xdfc1c28c64992b) (w 0x32660a281b2992f 0x14d264dc1e91005 0x286419c4c9d938e 0x1a3c32283510c46)))) (q (q (q (w 0x8e451d4c9f8d12 0x169e2d385af0b62 0x328611582c7140d 0xfb2651ca4107d5) (w 0x30410e49a99352 0x14dc26d8bc6994b 0x10f621e8ca78a76 0x190c31d83210605)) (q (w 0x32ae1428b909953 0xad2656c24f0699 0x83a657c21b0432 0xd644d4420f85a2) (w 0x235425387d29353 0x32ce0f887f29963 0x32d61db81e707d5 0xe7a51cc1731471))) (q (q (w 0x15544074a5b94b6 0x123c21e848a996f 0x32e60b981c4887b 0x1a7c34e847b0ab5) (w 0x32f617486269977 0x12b265fca0f11e9 0xba419a4cc188ea 0x3316190869c9987)) (q (w 0x331e20285791451 0x29b2664c2e90739 0x332e1848a6d863a 0x23f2666c29b0d41) (w 0x30c0e44ccf8936 0x42c4c34cd182de 0x136c29b4cd3821a 0x44a599cb33098a))))) (q (q (q (q (w 0x329266ac009001e 0x335e1a68347021a 0x238a66cc4db0989 0x109c5424cdb8c7e) (w 0x15345a88c9c950b 0x16fc2d44b51882a 0x3376220842a993b 0x33e0a380cf0311)) (q (w 0xc0a0a3c5c90c29 0x11c418e85e7074a 0x337e2f9869b0d3a 0x1a7429383a50bcd) (w 0x14b435445e78d36 0x1aa4291869e8a5b 0x25c429685e9074a 0x107c225896d0d16))) (q (q (w 0x18f431d80c919be 0xe963318c670c9e 0x160c18185e717a1 0x337c63383a5046a) (w 0x198c31e863b0192 0xf3434e43a58c9e 0xc6c2c087b30bea 0x1a34560868912e2)) (q (w 0x18f431d80c9074a 0x13b21d2c6630c9e 0x7743e6452d81fa 0x20622f3c89f104e) (w 0x25c644988370286 0x17825e8c26f0d15 0x3f456a4cdf8be2 0x1f7416788a899c3)))) (q (q (q (w 0x44006877e99c7 0xb0c0064ce591e2 0x344214ce78592 0x2742421c88f0022) (w 0x86415649d182de 0x33a6008800d0436 0x2bd2675cc930ed9 0x4c4214ced896e)) (q (w 0x33be29e86a09087 0xeb2678c561038d 0x4c6744cf382e2 0x33d613d82b099d3) (w 0x20cc00680110ed9 0x198267bc8330026 0x1a8467cc69d09ca 0x44009884699f7))) (q (q (w 0x72267ec8a3001a 0x34060808cff82da 0x211a3d8c7b10cf1 0xda681c16d02e2) (w 0x15d42d74d058852 0x34262ba85a89a0f 0xab2685c3230751 0x2eba686c26f04d2)) (q (w 0x2ebe1e685f519f2 0xc1a67cc4210b5d 0x136c2614d0f879a 0x198654486609a23) (w 0xad2544cbc30d35 0x156c34d4bc384fe 0x161420d841d0b06 0x34562fd8ca09a27)))))) (q (q (q (q (q (w 0x9fc68bc5f50bc1 0x9ec53a83ac9a33 0x342e18d8d0a9a37 0x222c0b8816d10ad) (w 0x24ae24d892a9a3b 0x150c4044d1f83de 0x150c4034d219116 0x185a692c8751a47)) (q (w 0xe1c0064d278bda 0xa041d64d298702 0x34ae327869c8503 0x1da3a9c7531839) (w 0x11e604b809d08f2 0x342a696c3bf07f1 0xc7c1d44d2f850e 0x34ce13482b29a63))) (q (q (w 0x68c0d3847d00e9 0x34d614385e888fb 0x71c69bc031129d 0x34ee1438d0c9a73) (w 0xfe269ec38707f9 0x3442697c3bf1a5e 0xaca69fc6410a52 0x9141594d4184a2)) (q (w 0xa1410d8cf71a87 0xaca6a2c2b104f6 0xd1c6528d478062 0x33da6a4c6a7069a) (w 0x2f1a6a5c2cd058e 0x9fc66f4bc789ca 0x4c6a6ca4519bf 0x2cb26a7c30105ea)))) (q (q (q (w 0x2cb6345868d0896 0xab26a8c26f0c2d 0x34ca6a9c29f054a 0xb7c67b4d5584de) (w 0x11409b4d5785b2 0x356e1e283f69ab3 0x2d9e2f68b6714b9 0x2f1e34e8bc70d41)) (q (w 0x1a726aec5bf0c2d 0x17b46afc65b0792 0x358e6a58d269ac3 0x172c6934d658b96) (w 0x35966b28cf69acf 0x8b46b14d699ac2 0xdec61d4d638b96 0x35b62f6869c9ad7))) (q (q (w 0x35be32d86910646 0x34421a84fd0975 0x15ac2b482e908da 0x30e4067818b0312) (w 0x1d7436f8777073e 0x1c94393872b0e2e 0x200c1db814907d2 0x14f44e3874d105a)) (q (w 0x208c41781f10d3e 0xe0c1b888270fc6 0x20cc1a883230702 0x172432d88311052) (w 0xe7c1d88d6c819f 0x52461c87650d82 0x1d344168803096e 0x20e4419853d138e))))) (q (q (q (q (w 0x183434d40d194ba 0x20e417480d088db 0x199c33188231056 0x35bc2e480cf0d1a) (w 0x20946b18cf70cb6 0x1a1452e40cf9ad2 0x209c5178c5e81a3 0x107c2fc869d07a6)) (q (w 0x240c270882d1006 0x20bc06889c70e9a 0x172c2e4868519ee 0x13cc6b488251066) (w 0x240c4bc40d1819e 0x33e06880cf1066 0x2972068c65b0d35 0x33e0678d650cb6))) (q (q (w 0x14d2517c4ab083d 0x10fc4934c5f82d6 0x17cc5bc4d638896 0x171c2d44b7988ae) (w 0x35a61d881aa9acb 0x35be22f82890bd1 0x2c342ba84bf0eda 0x10a42128b79083e)) (q (w 0x2c362ba86691066 0x1db23dec5010f79 0x18ec31e80c904a2 0x19a42d786570cd2) (w 0x2de61448b0d0aea 0x9b45bc827f19ed 0x249c2ba86690b5e 0x117c3b64b79961a)))) (q (q (q (w 0x2c3433485af04a2 0x35c62ba8b790bd2 0xbec6b9c5f519ed 0x249c33485af04da) (w 0x15d45bc85e1161a 0x195c6b942fb9ae2 0x2de42f082fb0c7a 0x2c3449385af04da)) (q (w 0x122a17dc6690aea 0xf743524b0d88b6 0x12dc6114b798e9a 0x35c622385d49847) (w 0x35ce086824d006d 0x35d627d85010fe9 0x35d440084fd11c9 0x22fc28487f09aef))) (q (q (w 0xb241b983fc9af3 0x18cc06483089af7 0x35e446546338642 0xc841a34d779aee) (w 0x1ffc27e88e29afb 0xb0c1eb83f69aff 0x360e1618cf69b03 0xd341a380c10611)) (q (w 0xf541e88cf69b0b 0x362614482b09b0f 0x33da6c5c47f00e9 0x33da6c6c2dd05ae) (w 0x20e26c7c3870702 0x304c3144d9185f6 0xaca6c9c4b7183a 0x190a6cac27304da))))))))) (q (q (q (q (q (q (q (q (w 0x7345e24d978cc6 0x16042898688978b 0x366620b8585083a 0xeac1d682851949) (w 0x1d2638287489b37 0x259c3e281f3105d 0xb5416d8c6492cf 0x367e32f841e9b3b)) (q (w 0x36861db81eb1329 0x368e0808105107d 0x174c225844f027d 0x104c20c85129b4b) (w 0x299e2bf8a669b4f 0x11ca2bbc57f0aed 0x199c5d6406380c6 0x2e8e3328ba288e7))) (q (q (w 0x179a5d6c375192d 0x80c64145e792ce 0x31fe1038c7e9907 0x35e2644c0351911) (w 0x198c4f34c979aea 0x35d60838da293cf 0x2f62597c667165d 0x42c62b4bd98ac2)) (q (w 0x1ece00987b298af 0x51a668c55f19a1 0x41457f41478946 0x27462af89d09af3) (w 0x1cf268ac2331a29 0x1584603473d84fe 0x85e10b8cc6980f 0x12ea5d7c231175d)))) (q (q (q (w 0x2c5cf44bb8806 0x2ed627e8bb4973f 0x2d423a1c4010e85 0x283c5964b51883a) (w 0x2de61198b78965b 0x16d221ec55d0879 0x2c08a45b58af6 0x157455f41118222)) (q (w 0x2afe3368b9e822b 0x32aa5cfc2331941 0x15743e34ca1801e 0x31660f88c588f8f) (w 0x4722cdc55d0b35 0x81c088411d8292 0x1b2c03e4cab83fe 0x223c42146cb800e))) (q (q (w 0x331e12687009087 0x5ee004800b02f5 0x71a6d1c3d307f1 0x56c23e4da98062) (w 0x36e00783d101b6 0x33b223ec5610d51 0x2bc2676c5430292 0x116c21e4af18012)) (q (w 0xd42ce8c8c9b57 0x36b61e983f68b3b 0xdb41fb4daf86da 0xdc41a44db199d2) (w 0x42c5664db38cce 0x36de11c82b29b6b 0x36e633580c50611 0x36ee2c085830c2d))))) (q (q (q (q (w 0xa9c14d899b173d 0x93c1218a069b7b 0x3706327868a9b7f 0x30826e1c64f1659) (w 0x93c5964c2182b6 0x2cb6333834d0cce 0x122c210845118ed 0x371e0f2880a9b8b)) (q (w 0x17526e4c0650561 0x4a5c5c5a91716 0x5740e24dcb9b6a 0x373e1eb87089b9b) (w 0x33da6e8c85d12d9 0x7e45834dd387a6 0xa841528cee960f 0x321e0fc8c869bab))) (q (q (w 0x335e66b824d0431 0x375e085810d195d 0x372c66b4dd9838e 0x376e195868a9b97) (w 0xfe2656c66d1959 0xa246ec4d879b0e 0x4c6574dd98d4e 0xb2467380111bbb)) (q (w 0x4c3be4ddf8586 0xb241618ce70022 0x93408683449bc3 0x4400987909bc7) (w 0x1ab26f2c8f5001a 0x37a60048de788be 0x22fa6f5c45d0879 0x238c6f6c8cd183a)))) (q (q (q (w 0x37c630885de9bdf 0x37ce1e083bf19d1 0x1a826fac5d90c2d 0x12dc3114df78bf6) (w 0x17ec3308bd29bf3 0x44009821e9bf7 0x1eca6fec57f001a 0x4c10c4dff85e6)) (q (w 0x2f5e1618bd69c03 0x123a390c6f50e41 0xb241fb4a5194a2 0x5f2702c3871c07) (w 0x381e64983ad00ce 0x14ea704c0ef1839 0x126c2b54e0b8aba 0x383e22f85e89c1b))) (q (q (w 0xac2708c66b0c7d 0x37fc1a44e1385a6 0x307270ac0310492 0x126c4964e178a02) (w 0x386e2958e069c33 0x387622384450d1d 0xad270fc4270911 0x93c1a34e21849a)) (q (w 0x37fa712c66d1c47 0x19b41a4834d0496 0x38a62ff88349c4f 0xd7c28080f11475) (w 0x38ae17483369477 0x38b61b8837b1bf9 0x38be085810d0fcd 0x1fe400880130fcd)))))) (q (q (q (q (q (w 0xd32718c7f9001a 0x38ce35383790486 0x86a71ac27b1925 0x186a71bc013001a) (w 0xbd41a34e39978e 0x38f60a188109c77 0x3410c821b16d1 0x32fc5b4c0130022)) (q (w 0x278c1e983d70ce2 0x37f410d8a4c9c7f 0x36ea720c3d307ae 0xf4c0068e4385a2) (w 0x4d2722c9e307ae 0x1242898c07022e 0x39434882e107e2 0x10742c08dbb0856))) (q (q (w 0x390400884170b0a 0x38fc333866507b2 0x39144f183d707a6 0x394721801281cb) (w 0x3964f183d307ae 0x39607282dd1acd 0x38f26b3c6631b81 0x17ec5b44dc182a6)) (q (w 0x3941c383810b06 0x38f61e2869c96d3 0xe041688dbb19d1 0xab271fc0e5070e) (w 0x2f4a720c23904ee 0xb5c07286170d0e 0x3965b48e3f07ae 0x2da607e80ed0fe1)))) (q (q (q (w 0x1e3c42b854310a5 0x2f4e0088013001a 0x44009800d10ad 0x1e3c0f480149c7f) (w 0x7a40f287c09c8b 0x69c03080749c8f 0x54c4014061835a 0x5144044e498292)) (q (w 0x209407788869c97 0x3bc4384e4d8fd6 0x1f525b4cb690fd2 0x52727c1d503b2) (w 0x237471f4e518022 0x4c006877c9c7f 0x3392729c8e90022 0x129c30e4ce58026))) (q (q (w 0x221c07e886a9cab 0x2f1272cc66b1caf 0x3f419c4925924a 0x39760a18bc49cb7) (w 0x345a72fc1ff07f5 0xa0c4a94d178506 0x398e4838b189cc3 0x39961ac81d707d1)) (q (w 0xe741cf805b04f1 0x30d62e38c349ccf 0x2d9a711c6a71c45 0x12dc65e4e698a7a) (w 0x203c2aa869e997b 0x16043444e6b917a 0xb3c1fd4e6d8b0a 0xea419e82ac9cdf))))) (q (q (q (q (w 0x384617f8e109ce3 0x147a739c2d507f5 0x15745864c25984a 0x98c00e8a28961b) (w 0xfb409184ef0cf6 0x1cb436d874f123a 0xed43bd876f0ee6 0x1dca73acc590ad2)) (q (w 0x11ac090856d0dae 0x1dac368854901aa 0x52c0a98c5b0d56 0x1b523b5c143029e) (w 0x8c09181b50dca 0x13bc266876b003a 0x39d429e8b5909da 0x233c457885101de))) (q (q (w 0x75c0a5814f02a6 0xc6436b81208ed7 0xecc1b089a30e52 0x22f446680ef0ed6) (w 0x46464b81d702a6 0x39c4d5834e8ed7 0x9a437287170362 0xecc1b083970e4a)) (q (w 0xe440eb86a7061a 0x4921c8c3e10232 0x1cec368843901aa 0x15b402b86b70d56) (w 0x1b5c3bb81b30742 0x150429f86e50e2e 0x1c94394872b0a86 0x3a40eb83e918b2)))) (q (q (q (w 0x95c4a0412581d6 0xc9c33e8397086e 0x150429f869f0c8a 0x1ddc2b4856d0a7a) (w 0xd44394872b123a 0x1f233ec3e10ce2 0x1abc35886c9057a 0x3a407580590d56)) (q (w 0x1d740d881b31662 0x15a43bd876f0dde 0x34cc1cb40eb83ae 0x3ac29e869f064e) (w 0xed433e83ed056e 0xf8433883510762 0x230445681d70232 0x1b940d840eb909a))) (q (q (w 0xfa409289088cfb 0x213445f88bd01d6 0x325c0eb88ad1182 0xd443b583910232) (w 0x125457540eb8ce2 0x1bd4208803b10aa 0xed406a86d30d8e 0x740548403076e)) (q (w 0x15ec13184d70876 0x13b427783e907da 0x19ec33c81230242 0x247436b89b30e4a) (w 0x3bc56386e90dca 0x325c3b5839101d6 0x75c08c867106a2 0x21c45b48b52803b))))))) (q (q (q (q (q (q (w 0x232c6bb89168077 0x2db2054c7f1117e 0x5744c340eb86d2 0x57c0e24125838a) (w 0xb1416587088723 0x1bd617b87088d8f 0x94c3b5c1090699 0x26ae30f8d84922f)) (q (w 0x902593c251164d 0x330c0128e670442 0x1c5c4d08e2b05d2 0x316e012824096db) (w 0x325e2d48d951715 0x261a73ac27f0e11 0x2fc6234e7782c6 0x39ee13b83a29cf3))) (q (q (w 0x231273ec5b31189 0x1bf41204e7f8aea 0x94740c6b10dfb 0x3a1613f89e89d07) (w 0x252a743c251130d 0x9341594e8988b6 0x3a360a786aa9d17 0x3592571c5bf15c5)) (q (w 0x3a3e2ba8d65848e 0x3a4616682c70e11 0x17bc749c4570bc9 0x1bfc3818b6c9d2b) (w 0x261a5b6c05b0d6a 0x77c45f4e9788ba 0x3a6e0a089e09d33 0x1c5c715839f01ce)))) (q (q (q (w 0x2db274ec2e91342 0xe7c1ce80ab004a 0x268438b8e2b1986 0x2ae17483e90e4a) (w 0x6fa5b6c065130d 0x130a74fc10102b6 0x2db2750c64310c2 0x2db605f82b11a8e)) (q (w 0x1c22628cc510741 0xfec1fe83d5070a 0x3142751c2031906 0x230c6d54ea58d82) (w 0x3a8c1a8803b0282 0x3a9e44388c907ee 0x320c16482c30e11 0x203c3f88ea39d46))) (q (q (w 0x203a754c1d303b2 0x7540e787f11906 0xb3c16187d10e12 0x15845c44eab8592) (w 0x1a32756c5ff118a 0x3862757c6530702 0x399270cc8bf1aee 0x1fc45b4835914d6)) (q (w 0x8e44b54a6b90e2 0xb0c18d87089d63 0x3ace1fd83f90592 0x3ad618e831b13c5) (w 0x17fc4628a1f1a11 0xb341398267118e 0xf743844eb78c3e 0x12ec28e4eb987b6))))) (q (q (q (q (w 0x232c281849502a6 0x26742b588bd085a 0x14f42aa874d0706 0x195c06e869f065e) (w 0x1f4430f88c31182 0x1ddc392875d0402 0x3aee45f83eb0e56 0x1a84463853d1c19)) (q (w 0x3aec38482a5058e 0x1cac3bb8eb71d72 0x8043e882b707d6 0x1c5c6284ebb917e) (w 0x359c2e588c698a3 0xfac1a889c30582 0x3a5a75ec89b07d2 0xacc21e8bab048a))) (q (q (w 0x349a122c8c30aba 0x91445e4bab8b86 0x3af43928c5102a6 0x3a5e0cf818f1d72) (w 0x1a346958be1118d 0x270c160864f0cc6 0x230c1f483eb06a2 0x9143844be19136)) (q (w 0x155434f86571772 0x31440a08153117a 0x1f4474b8be10e4a 0xb9c51142458402) (w 0xadc75d83eb0296 0x91644d8871048a 0x8c432b8d6d05c5 0x26341f64be18402)))) (q (q (q (w 0x270c29e8e978936 0xb1c69586a1118e 0x3adc5f08709054a 0x22fc10087d1056e) (w 0xb0474b4be19136 0x14f41a885ed118e 0x37434f869d065e 0x22fc10087d10cae)) (q (w 0x3aee5bb874c9d2f 0x3afe2fd8ebd8d42 0x17fc46285f51d09 0x3a164618ebf118e) (w 0x3af646185ed1d79 0x3b0646282470565 0x3af4761c8c70bfe 0x3a5c762ce850e12))) (q (q (w 0x221c12283b117c2 0x11ec5d242459136 0x3a5e3228a2a97c3 0x35b2122c2451055) (w 0x3ae416387090cae 0xa8c0d14ec79d6e 0x3a84063870901ae 0x30542ba86430c96)) (q (w 0x231c2ff88c5143e 0x187c75b8eb91d8e 0x1a6c32a8a428547 0x17b430d8b770e9a) (w 0x192a761cec31186 0x17fc4628a1f0aea 0x195c34e85ed118e 0x3b0c75c8e850e12)))))) (q (q (q (q (q (w 0x916122861f0546 0x1e6a03ec07f00f9 0xca409c8135005a 0x2046d0407f8646) (w 0xfac39386df0316 0x141c51a42a3876e 0x157424c86a9125e 0x151c2a288bd0e76)) (q (w 0x1f4445f82a30a86 0x1adc35786c900fa 0xe8407980f900ae 0x1c5c3bb8aef0366) (w 0xfac392872b0dca 0x187c42688c1115a 0x21c415b8143076e 0x20ac122880f1136))) (q (q (w 0x2ddc4e3407d910e 0x297423a861a8547 0x198c3468ba50bda 0x230c1a889c30c9e) (w 0xfa462887248a8b 0x203c0a183b70a8a 0x270a2a2c89b110e 0x23141f4857513ce)) (q (w 0x226c62885ff0e4a 0x192e291863e8a8f 0xedc2a28547118d 0x221c40781431136) (w 0x1f603e882b048a 0x232a122ceb71d71 0x1a7c322864f145a 0x22f42aa8245848a)))) (q (q (q (w 0x1ca4372891d121e 0xd6445f83ed0e4a 0x151e4388545856e 0xf9439286e51789) (w 0x151c40783b70286 0x21c41ac882b056e 0x151e7618eb887cb 0x15a417385050975)) (q (w 0x1aec3b7851d066e 0x1ba4372846513d6 0x243c56787110dce 0x1d3445e842d02a6) (w 0x195c34f853d0aaa 0x23047618e850e12 0x151c30f88871186 0x1fc41ac8b69117e))) (q (q (w 0x2da41f288711136 0x226c03e87f11056 0x1c9473242e7910e 0xedc0a18bc50dca) (w 0x1f43f882e7101e 0x20ac44d8871110e 0x17fc69388c680fb 0xb9e123826d118a)) (q (w 0x2721f2c5ff1189 0x30b438444bb808a 0x151441545059d72 0x150c61c454590e2) (w 0x1e6e2ff8e7e8d93 0x23142ae8b9d1385 0x213445685ff0156 0x2ae46488711136))))) (q (q (q (q (w 0xb1c1668b670e11 0x54c45e80ab118e 0xfac3928717073e 0x21c446482e91136) (w 0x19325e2c82b056e 0x97474144cf899e 0x19dc4b58e2b0b1a 0x213446088cb1386)) (q (w 0xed443888c905d2 0x1c22326c89b0766 0x28c42d482731772 0x15c411c8591118a) (w 0x15c0d94e7f8ce2 0x3e410b814f0746 0xcec1ab8e8381e6 0x193432d8e7f1986))) (q (q (w 0x247452b86450c4a 0x1b944d087170f7e 0x232417487250e52 0x226c1d983b510e2) (w 0x39fc741833a94af 0x268438b87bf0c4a 0x39fe46482e90dca 0x1a3c3e884f31575)) (q (w 0xb3413982cb118e 0x17fc5184e83917e 0xb3474188c71d8f 0x39fc3b78bb90e12) (w 0xd5c34f86450cb6 0xfb41a889c306b6 0xec415b887114ae 0x295e44d83b3076a)))) (q (q (q (w 0x1c225e2cbc51056 0x270c7358ebf0cb6 0x2ac6618eb9118e 0x22f4156823905ce) (w 0x31441ce815304ee 0xba446189a10e2e 0x2ae0c188711192 0x3ae4628c2e70565)) (q (w 0x172c30b4e6b8d3e 0x39fe75e8eb90d2a 0x13cc741cbe90e11 0x1824462892f1772) (w 0x39fc4634ebd8bfe 0x270c735865b1d7a 0x1c943b783e907d6 0x2ae44d88870156))) (q (q (w 0x54c25785351179 0x1efc1cf86270282 0x2ac45f4e6b8e2e 0x23145d18b148157) (w 0x39fc32c88c70bfe 0x1914312864d0ae2 0x26843df891d0d3e 0xba446187250e52)) (q (w 0xec444388711192 0x1ebc11b86c28c9b 0x181c15d86770f06 0x230446589c307da) (w 0x181e2ff889b109a 0x181c5d2865b1d05 0x231c2ff88c50be6 0xba44618bb90bda)))))))) (q (q (q (q (q (q (q (w 0x191444388711192 0xec4326869f0d42 0x221c44d80ab0766 0x9412c8e808c0f) (w 0xed4174896b1c56 0x2e9434740258766 0xe2c2fc85cb0c9b 0x221c5e286068d87)) (q (w 0xfaa303c07d1056 0x123a3c1c89b056e 0xac43548c890bb6 0x231a58ac2b305ce) (w 0x2e9449785f90c12 0x24be34688bf09e6 0x230c34d8b150d4e 0xa6c14f86a09d07))) (q (q (w 0xac4741865b0e12 0x1a6a173c2b305ce 0x1c22497c8c3125e 0x230c3618e838bf6) (w 0xd4417389c28d87 0x1e0c3bb83e907d6 0xe7c38e87170e4a 0x50c43888c905d2)) (q (w 0x221c44d880f076e 0x1f4415860705cf 0x2ee475b85048c0f 0xe7c0a1880f178a) (w 0xadc1f587250e2e 0xe723c1c82b1136 0x268438b896b1c82 0x232c4e183e90e4a)))) (q (q (q (w 0xb9444d8871110e 0x231c3cd863a978b 0xf6c18186c30192 0x193c3318b2b0d3e) (w 0x24ba055c0ab178a 0xd444e1864f0cc6 0x1ddc39283e907d6 0x50c1cf871d0e2e)) (q (w 0x1e0c055880f05ce 0xb94415889b110e 0x3b0c28240ab8c0e 0x8046c542e79d0a) (w 0xc840d381ab0d4a 0x3c06280bb0462 0x362a185c30b060a 0x69c0d582010552))) (q (q (w 0x32a400780c50176 0x1a84318862d0c66 0xedc407830b0d3e 0x221c30380ab0762) (w 0x1f446440ab9136 0x21c444382e505d2 0x2ee535882a80fb 0x20ac5b4854514ad)) (q (w 0x2ec1db880f0fe2 0xec417342a99136 0x226c05d83b7101e 0x221c03e80ab0552) (w 0x15162ed82b08617 0x22f401d81410a72 0x12bc38986bf121e 0x1c3c3ce86450c4e))))) (q (q (q (q (w 0x221c4388b691c56 0xc2c464869f0d42 0xd6405d83b10552 0x21c444380ab0fe2) (w 0x2ae03e882b1136 0x2ee26584650e61 0x15ac07980f900b2 0x2594598851d0ad2)) (q (w 0x1afc3b18777121e 0x22fc0a9839f0e3a 0x15543a688bd085a 0x213446188c1115a) (w 0x288a154c53d1056 0x13c355430b8286 0x2bbc0d980f301f2 0x62c14b86b10286))) (q (q (w 0xe7c38e86e10d7e 0xfac1f4835706a6 0x21c442688c1115a 0xc2c0a1853d1136) (w 0x20ac43882a9101e 0x3e402b80ba809f 0x14742b4856b01e6 0x6c40d983a31662)) (q (w 0x1b9438b875d0eee 0x2ee0a987250e56 0x1641d189911661 0x3cc07c86ab00ae) (w 0xaa60a981b10366 0x14742b484b50a15 0x1b9c37289eb0ede 0x1d6c4e988c90552)))) (q (q (q (w 0xd5c28786b10446 0x22b41a889c306b6 0x464438884d1182 0xc2e44d8153085a) (w 0x231c10084ab0975 0x1ac415e82bf0fa2 0x213446088ad0552 0xaf424e42bf856e)) (q (w 0x1bdc11182bb0e96 0x132c23287390e76 0x2cc428e85690ad6 0x1b9c37289eb0ede) (w 0x2ec18583ed057e 0x22f421688bf02a6 0xecc40785550e9a 0x22b402783b5076e))) (q (q (w 0x21c442688c31182 0x13e29e882b1136 0x15a41da84cb0819 0xfb4232851d0666) (w 0x1aec3b78e6506c2 0x1b9405d871113d6 0x243c56786e70dd2 0x22f421688bf02a6)) (q (w 0x230445685550e9a 0xd6429e884d1186 0x50c3d68e5c8177 0x2da405d880f076e) (w 0x1f4055804f0fe2 0x20ac44d8871110e 0x1f62a382e6809f 0x226c4158e99009d)))))) (q (q (q (q (q (w 0xa9475b8708809f 0x2ae34f86a10cae 0x1ca448e8245117d 0x9162b081c48177) (w 0xafe1f48e9d0e49 0x41467842e79192 0x1fc40f888be8617 0x3a7c4b081248667)) (q (w 0xccc206c561024b 0x7d420643338396 0x4960fa8124881b 0xfb2206c40d009d) (w 0x1fc41ac82b70176 0x12760a08e7a8177 0x39c11c89e1056a 0x23241748e2b1986))) (q (q (w 0x1c944d087170176 0x1fc41ac82b707da 0x12d63228a5c8177 0x15b4463849115c9) (w 0x1ddc39287af12c6 0x8e466187131342 0xd644658d770566 0x2972265c8bf0fe2)) (q (w 0xfb416088c71cfe 0x8e466189a10e4a 0x7dc3e884cb0566 0x1fc41ac807d1192) (w 0x226c027840d0176 0x71203ec88710e2 0x1f4265c1c716da 0x103444380bb0ac2)))) (q (q (q (w 0xccc438804f1136 0xb8a03ec04f1136 0xf7c116832b14ba 0x2a0205dc07d0542) (w 0x1a7c4f085350202 0xba41cf81411572 0xedc43880ab1192 0x1f4465a87250e2e)) (q (w 0x203c44d82b703f6 0x221c02781fb0176 0xcce027856100fa 0xb4c4648ead118d) (w 0xe7c05d82e9081b 0x1c9438b804f10e2 0x1f440783b707d6 0x2ac15b889b110e))) (q (q (w 0x7140a08a7d1192 0x1c5c199804f10e2 0x203c1db83eb0e4a 0xadc44d888700fa) (w 0x22fa199c04f0ac2 0x226c199850b83d6 0x2ea199c07d101e 0xedc02782bf081a)) (q (w 0x78c4388359110e 0x203c44d83330fe2 0x2ac17340bb80fa 0x21c41ac804f0176) (w 0xedc19987f103c6 0x226c443807d101e 0x231c5b383de8157 0x13c03e8ead14ea))))) (q (q (q (q (w 0x2c5406883de8177 0x13c15f89c314ea 0x226c03e880f076e 0x221c46488710156) (w 0x2c5435040bb8176 0x1a7a055c0bb0156 0x142c05540bb8c9e 0x158403e880f1136)) (q (w 0x1664551407d809e 0x124430a8c7316ea 0x2ae46188bf1b42 0xfa453e835b1469) (w 0x15ac3bd872d0d82 0x271c45f8ab903d6 0x186c3548b770922 0x346407853d1186))) (q (q (w 0x126c3e881fb0995 0x1fc439587770ad6 0x232c4e18c5907d2 0x3b1c35442bf9136) (w 0x17244bc42e78ce2 0x2f640cb84428667 0x126c3e8848d03ee 0x35dc2488333118e)) (q (w 0x1cac3bb85690ad6 0x1d3429e82b707da 0x1fc445f81f11186 0x17b45bb4333824a) (w 0xccc461874d081b 0x21c409287f106b2 0x110e44d804f00fa 0x1cb438a802507d9)))) (q (q (q (w 0x3ab42ff877b1192 0x232c15f8d770ad2 0x22fc0f8884d1182 0x21c444d87f106b2) (w 0xccc22188c705ce 0x221c09287f106b2 0x14f4027889b10e2 0x17b4055402580fa)) (q (w 0x1f429e88871136 0x28cc13b8cc88157 0x1aa464480ab056a 0x124443882cd091a) (w 0x1c5c03e853d1b42 0x22fc0f583eb0e4a 0x221c012880f076e 0x5fa055c2b71136))) (q (q (w 0x71405f852b15e6 0x28ca199c48b038e 0x35dc1ac86a91d3a 0x1f4419981fb0fe2) (w 0x1c9405588c70936 0x7ac5b5849107d6 0x13c43888bf1b42 0x203c1db807d0a7a)) (q (w 0xadc44d8887004a 0x231c2f680d08157 0x22fc0f582bf01a3 0x1f429e804f10e2) (w 0x221c012880f076e 0x34215fc0ab1136 0xedc03e887105ce 0x226c15f80ab110e))))))) (q (q (q (q (q (q (w 0x29f2012c025101e 0x9203ec7250e2e 0x38aa012c04f0ac2 0x23241af8abb0e1a) (w 0x14143f88b691aee 0xb2446588711d46 0x1f4416888c70586 0x13e45f8eab059e)) (q (w 0x147c0458469109d 0x1b3c3ae80390552 0x1dec3b7813b0dde 0x150c388856b01ce) (w 0x116c5cc40398286 0xba401c808b917a 0x232427985070a06 0xcb4193892d1c32))) (q (q (w 0x1a7c32286570cbe 0x232c42688c1115a 0xe646388bf0936 0x39ac15483b90d61) (w 0x15ac3bd876f0dde 0x213446088ad0a86 0xd74464808b05d2 0xe432286570cbe)) (q (w 0x21c4027880f0d3e 0xf4c18688cb056e 0x3aac16182c90e12 0xb3c3e888bf0936) (w 0x22f201cc2d1118e 0x15543f88b6915f2 0x3304245408b9d46 0x116c45e40ab920a)))) (q (q (q (w 0x2ac068c4511662 0x14f42b5876f0eba 0x1f4445f849b0072 0x3aac16888c7059e) (w 0x11fc0d640399056 0xc9c19286a500c2 0xaa61e98b0703f2 0xfe40fe8a7f1c31)) (q (w 0x7a434f8645064e 0xf4c46582a9101e 0x2322154c7d1117e 0x39c75687151c56) (w 0x7bc2b781c70ef6 0x7e475183510fe2 0x14f43e8849b160e 0x147c22880aa857f))) (q (q (w 0x1dbc3ae88bd1572 0x14f440781e90ad6 0x22fc46387d10936 0xcb422d80aa865b) (w 0x22fc15482bf065b 0xb3c16182c90e12 0xe446582d1118e 0xe60128871110e)) (q (w 0x1c2215fc3270d3d 0xfdc1ca82bf1aaa 0xcce01283d91d46 0xd761e982bf07ed) (w 0x17b43bd89370c35 0x221c0a185431d4a 0xf5c6288708872b 0x9401c835d0887))))) (q (q (q (q (w 0x132e6aa8e8288ff 0x2492282c5f50e11 0x14141c287f11aee 0x21c434f86a10c8a) (w 0x203c0a1835d1196 0xfdc1a888870666 0xe423f8535804a 0x151e0fe8c7c8a73)) (q (w 0xfdc0fe8d550725 0x20ac1ae847f07f6 0xd7601c80250a72 0xe4221c3d30885) (w 0x32dc45e447f804a 0x1dec377890f1cba 0x1fc45b48d770ad2 0x14e645f853d10e2))) (q (q (w 0x17ec2b7cb771c71 0x2e2473e46079186 0x247432286610cee 0x126c2b587730d3a) (w 0x1f4430388c70a0a 0xdfc1c282070e12 0xfec1fb83510a72 0x944438ea908fe)) (q (w 0x22fc1ae853d0072 0x16cc760447f9196 0x19ec2d88ad7118e 0x7942b48773123a) (w 0x151c3f88d7706be 0xf6434c8709101e 0x22fc29e83d307ae 0x349c19645b39196)))) (q (q (q (w 0x1dcc48e867b0b62 0x7f453f8d770ad2 0xfec72f81cb03f2 0x22fc23f882b0b66) (w 0x232c0128871110e 0xe61ae853d0072 0x1e41dc85bb042d 0x6cc53e86250c16)) (q (w 0x1bbc36087bf0d7a 0x1dbc3ba80f301f2 0x150c2b587110ef6 0x203c0a1855d117a) (w 0xaa424d882b009e 0xb3c3e882b7117e 0xc3446582d1118e 0x72c35085eb0c8a))) (q (q (w 0x2324174832707f2 0x1c241e9869f0cae 0x13e43882c30592 0x3a94463877b1c19) (w 0x221c0a18543072a 0x85c2ae88bc842f 0xe141fe82070fa2 0xf4c38483b11d52)) (q (w 0x36dc19c421787ae 0xd7c72e86e90d76 0x203c10b87f116d2 0x13c43883330a6a) (w 0x22fc44380250072 0x1584415404f9196 0x13e01c804f0553 0x103c03680d3030d)))))) (q (q (q (q (q (w 0x22f43688b3115ce 0x3e403c855d0d56 0x50c57781b301e6 0x203c37786e30eba) (w 0x464751877b0ede 0x22b475585390ad6 0xc3429e8871109a 0x126c16482c30e12)) (q (w 0x1f4416888c7117e 0x203a0c3c2a9059e 0x213a10bcea3042e 0x1574355855b08c6) (w 0x141c28181b300f2 0x3cc07c892d0dde 0x1c4432284e50ef6 0x141424d869d0ad6))) (q (q (w 0x1f443848607118e 0x81c1a8837f070a 0x50c10b83fb07ee 0x3aa429c8ea3101e) (w 0x21c442688c1115a 0xe402781870a7a 0x232c45f8887004a 0x30a201cc0390552)) (q (w 0xb24161870907a6 0x9401c8443009f 0x22f4753880e81e7 0x232401d81530286) (w 0xfdc05d83510712 0x13c4158ea901e6 0x9401c88bf110e 0x39417388c6809f)))) (q (q (q (w 0xe402780f38ac2 0x14f4068404f804a 0x1a745f0868c81a3 0x82406880ab0d4e) (w 0x1dbc377875d0116 0xe042b583f90ef6 0x1c2424d83d30cb6 0xb2416782c30fa2)) (q (w 0x394463853d1186 0x22e41588bf1d52 0x9401c804f0886 0x126c38840d1910e) (w 0x81445e87d102a6 0x3e6415853d0aaa 0x232432789730561 0x3e440781430076))) (q (q (w 0xe041c4870916d2 0xfec1fb8e0506a2 0x22fc754808b01a2 0xe407288c7110e) (w 0x3cc027882b004a 0x28aa012c0250072 0x52c7464039923a 0x13e1c083f88077)) (q (w 0xf9a045c72f046d 0x196452140d192ee 0x1894267862881e7 0x1ae439787ab046e) (w 0x15d41d240f98d62 0x18f474b85a8830f 0x373a10bc6690aea 0x271c34f42e787a6))))) (q (q (q (q (w 0xc0e0648302865b 0x2d72199c6550d3d 0x17b430d435d8aaa 0xee65b4882a872b) (w 0xf9e32080c71a7d 0x103e1b8837b0e11 0x1792221c6671649 0x28ba231c299054a)) (q (w 0x57466b447f8952 0x141613f82b0899f 0x32b445e80e7121d 0x221c2ff88c5182a) (w 0x93c1594535804a 0x3a7c26781be8a73 0xdbc38444cf820e 0x243c3f880e71c66))) (q (q (w 0x345460a88bd003a 0x16ce4658025110e 0x85c66f82750de9 0x16cc127857512f6) (w 0x1c9439486e5123a 0x9435483511196 0x1a8475d880e842f 0xfb41d883b7056e)) (q (w 0x230c2f6821707d2 0x36f210bc351110e 0xde43848dfb058e 0xa8c34d45b386de) (w 0x24b40548645056e 0x35dc00e8abd0922 0x1aa42f685b30fe2 0x9445f88871186)))) (q (w 0x20ac10b83511196 0x243c4af839e842f 0xfac39286e50e2e 0xb3476242a382a6) (w 0x1a7440786570e12 0x17b444383b1076e 0xb77 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,552187150804288878460564398105),(18,12483739734),(19,103375185313602399407587400),(23,69521204522110359302250644),(28,1896143544348737592),(29,117570471193471488694116358),(35,954875282531164297),(39,1121502422705283232),(46,19109721485375914416294164928141738016),(48,544755279439118145865691332752),(49,111611974123661),(62,11843327642267988451354),(63,467996044942069503757403734160),(69,26106183779),(84,74959009013658969316917280),(85,1080985971192316048),(93,136905506914492),(103,1121528809910419486),(104,19647258443769736931442730),(109,477899565403894972799394144400),(114,16712081601),(117,11806461196059701379097),(121,1121531013564760273),(124,61479228978961837655872615892151238690),(136,100066162573463),(138,14698545350),(142,58654213782778251633642296189116481565),(146,999886538988003414),(153,14564114486),(163,136905372827849),(166,122407096840658888262115334),(189,837756402579759239),(195,136905507004598),(263,8892127869183204720784),(267,5030646721049586326063794671329312),(268,91819019944070),(269,94018043199622),(270,98416089710726),(271,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(283,23757373539),(287,1751929944545746950),(288,1324114368224616454),(290,10738720922),(298,1035927981128999046),(316,163830185680906),(320,846779545893945483),(337,40877493286866794838342464823359701023),(340,14965981214),(349,123616834470152191827386402),(351,120958897037493),(371,106115557032022),(374,11289668611578937106450),(375,11289920813158069854226),(376,11289920815357093109778),(381,133606166216734),(385,950361788171845811),(386,1089973376620331187),(387,8929070911221921120426),(388,1089973376486105234),(389,87971601784967),(394,113652751966364216383438932),(406,1099003668102447292),(409,133605428469948),(430,122060488810650),(432,11806208973589042167833),(456,999901932352168093),(458,16174940336),(466,136905506963638),(476,819742003801276439),(498,15435964502),(499,9003105606939358675099),(518,16174882992),(519,1121498024323154006),(520,14794739153262386675778),(529,124807925784691),(542,125359024062618),(545,1121529913046130869),(553,181424519471114),(554,1089993170380087501),(561,13557440685),(566,1099010815867715793),(569,136904768413877),(572,53199082463666751790989448),(574,2015391),(575,1085492868750647441),(590,1414224301640867890),(592,1112521614749917393),(602,16175038581),(605,7674750854956036858001),(613,1085497814740795478),(615,74355727132365522770043033),(617,212523165492200682788326650029407069528578917757329434),(642,1441965),(645,47283362340893),(662,12617969311018801094687),(666,708176058272161336816111452191),(668,15503646896),(674,15906463920),(675,869291496448450713),(679,1026942225773822109),(681,30225064149931420949954570),(695,1085497267870728368),(697,136355079839911),(699,16577749175),(717,14698463371),(718,128106460790951),(723,4990044759108075033841701747089430),(729,74962330125707911558799446),(730,2454431560583041301546289728946210),(731,11326598117525976858630),(733,73451135709996344830074941),(734,13282160193960348811304),(744,1080992019110232232),(745,1117020816129196200),(746,1117024664621220008),(755,105563720646689),(766,120960037912749),(768,26106265702),(803,13872496542212319518776),(805,74357941011904984335999154),(806,75264709114055402792091801),(816,9150688575525389566132),(830,1860004240370647062),(853,14351864145614343323654),(854,126458737016966),(855,14499438098204019736582),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,3449143),(862,3481969),(863,3514655),(864,3547451),(867,98967925956694),(868,12765583798204147130397),(869,19948530483311984024567814),(870,3481873),(875,3449113),(876,3514649),(877,3547417),(879,3416349),(880,3514653),(882,3383583),(886,1116998272918749241),(887,3547423),(888,14499591230488700059682),(889,134156593627341),(891,14499591248083033849922),(892,26576027750),(893,6715331001493094449206),(894,1751956332824813574),(896,74357866968201516813566098),(898,3350827),(899,3186995),(900,98967590600790),(904,29319845686869884500394006),(906,3547447),(907,3383611),(908,3416379),(911,16175087835),(912,11695686131284848214050),(913,80273610948675),(918,3547457),(919,3187043),(920,2028448957264014187361744988487686),(921,26307592294),(922,14647165200672710262850),(923,27112898662),(924,14942313105852063088706),(925,15052993570294320398402),(926,1974445),(928,3318087),(929,3689727158897085054986),(930,14698619093),(931,13356056711),(932,2711851),(934,125359158263965),(935,3383639),(937,284755528881373903497283764246),(939,3514711),(942,3383643),(943,2842911),(945,3514715),(949,9076626847212990832775),(950,711649014735487006),(955,3514721),(956,3252579),(958,1035908187906162790),(959,1089951383434608754),(962,3481959),(963,2271889873848535090615370251567138),(965,1080944184179867760),(966,27381334118),(967,702641815480746012),(968,1116972981198831736),(969,26296350451642499535708185),(970,3579060201952221806617),(971,13557538989),(972,109412615340170),(974,3416435),(975,3449203),(980,62476170255734852596722090179832643650),(982,1292566082363998234),(984,36574286124867380446691360),(985,1026919683100868776),(988,11806208973589243494429),(989,1085489020191482032),(990,4464634531228745654297),(991,3383667),(995,14698545357),(1011,684627416971264024),(1026,1896081970556502072),(1040,86441553801710807428620317),(1055,819735405792378934),(1057,837768498281513018),(1059,864771402066083904),(1061,74962293182703809416765640),(1063,14315123807345938333762),(1065,981864992377716826),(1067,80273610948704),(1068,125903880405126),(1070,1108019114164330709),(1072,1108019114164265138),(1074,869289846577012881),(1076,119861331779735),(1153,125359158403281),(1154,14899822793),(1155,2629919),(1156,1445673074652561430),(1157,1117019159009239136),(1158,1117024659184681049),(1159,10551947470165694996502),(1160,5801383230797183359292692140400662),(1161,846779546229465235),(1162,14899847313),(1163,9076838516946373910663),(1164,1292568830941724704),(1165,102816283074587),(1166,3449209),(1167,36573843362462369216593952),(1168,36574286156377732283760672),(1169,837722313356206107),(1171,133606233923782),(1172,26599578134303431016497166),(1173,299615645461932298936269348881),(1174,36574286124865180886564896),(1176,8486484160886587252763),(1177,2892063),(1178,3088695),(1180,2892091),(1181,8855473062466563088465),(1182,8855148803293056737310),(1183,16309272759),(1184,2028448957264014187371642338213922),(1185,14765744338),(1186,1107986123713880115),(1187,614092617278932528298211213510),(1188,119861331779730),(1189,999920078253801619),(1190,125358554357905),(1191,1532070),(1192,1107986675685073031),(1193,1094478076094898346),(1194,8855419025868775497821),(1195,86441553801713007995387935),(1196,708131022280062442320593084447),(1197,8855139778499468304443),(1198,94018847850526),(1200,999887088878035079),(1201,12987016787981636935697),(1202,10551947470165694996494),(1203,86871082803233),(1204,106393515631670464040673360),(1205,11437526296992653131814),(1206,9076897096180008960212),(1207,10551974489564368805902),(1208,8855274911783164182555),(1209,16375980203),(1210,2629947),(1212,16175136976),(1213,1108013067185963191),(1214,1121531563454644402),(1215,16175087818),(1216,869297544836251801),(1217,103914385440826),(1218,102816283861146),(1219,80273610948694),(1220,55314591967526261657600136),(1221,2892097),(1222,1445708812874547232),(1223,2892123),(1224,2842939),(1225,2580767),(1226,29319845686888028388589600),(1227,819690869933482013),(1228,120959232483488),(1229,127005875372202),(1230,29319845722916825407553568),(1231,7822338331537795268742),(1232,3383607),(1233,36574286084320138514333728),(1234,57491443520133415535762473393254907910),(1235,2629943),(1236,19647073926779507122053142),(1237,74355800923858063028699251),(1238,2810167),(1239,1292563883072208918),(1240,1876188),(1241,3449175),(1242,2810143),(1243,26599578080260235488083990),(1244,3088727),(1245,1292563883072307222),(1246,819742004003135622),(1247,106115489964192),(1248,12953428128),(1249,1116998272918667321),(1250,1108012514208530582),(1251,125359158419656),(1252,136351656386614),(1253,2892119),(1254,846779546699489453),(1255,1876156),(1256,986376289995923603),(1257,136905506881720),(1258,869297544769192109),(1259,1108019114365698226),(1260,135256239546546),(1261,12550799526),(1262,999901932284985483),(1263,15839346875),(1264,10671571094),(1265,132504104698040),(1266,2580791),(1267,136905506963634),(1268,133606502359210),(1269,3416411),(1270,2842967),(1271,34760011924706101771681818),(1272,12765664863547799822362),(1273,136905507012824),(1274,132504104575136),(1275,26599578080260235488075790),(1276,15503646890),(1277,8486484121853924925523),(1278,8929260079443331440723),(1279,8486340029205837258813),(1280,8929061886975671803965),(1281,981870487116439579),(1282,135256239546578),(1283,74962293209726508034556072),(1284,12953510057),(1285,846779546565255338),(1286,869297544702107818),(1287,136905708314808),(1288,131955691233424),(1289,74660209112577916204744856),(1290,127008492880007),(1291,2332704912893443004169322554933270),(1292,3039543),(1293,103366643761203),(1294,14898831431),(1295,135797337276502),(1296,102816753819802),(1298,19647258443769736931311642),(1299,7121280982050149761170),(1300,2028404384168011861222355525255174),(1302,13872496542762679066649),(1304,135797739929686),(1306,135797740027990),(1307,122059750563975),(1308,986375739971518560),(1309,4464580488031405129753),(1310,126456052400279),(1311,1116976274834137143),(1312,1445688469694529562),(1313,132506453704913),(1314,16242229475),(1315,15167873163),(1316,9150310227517561577527),(1317,14899962054),(1318,16175087786),(1319,352295),(1320,122059348115591),(1321,1062969372518613148),(1322,1532080),(1324,14764908605),(1325,18136064262251954405949466),(1326,16376537308),(1327,7084261359569871495198),(1328,135797739880502),(1329,9113511280876987007001),(1330,13651108582383788974135),(1331,16712130787),(1332,8412715217139449544904),(1334,14765433011),(1335,15839494325),(1336,1941677),(1337,12684992682),(1338,1548461),(1339,1392809),(1340,8523422681736376803474),(1341,11141341323),(1342,11585073225236054728730),(1345,7121204408759574691976),(1346,132506050961543),(1347,1085497268072218825),(1348,16376365229),(1349,1693488158186602552),(1350,135800424751254),(1351,1359921),(1352,1112477079562297479),(1353,1693481561116835896),(1354,134155184119995),(1355,136903963353276),(1356,1396207697464320022),(1357,9150449786876590481433),(1358,91819892490375),(1359,8191340773057536188566),(1360,1026942225639637192),(1361,74962293209726508034818248),(1362,7084401006900703273116),(1363,1026942225236975816),(1364,13872496542762007986201),(1365,616568497505117774933978185928),(1366,9187586552975295127721),(1367,1360011),(1368,106115020226720),(1369,74960522106096258303393944),(1370,1094477526070542490),(1371,15839469781),(1373,12987016787981636993041),(1374,596758433233301074223644999712),(1375,8929264565456209174663),(1376,1121531563521802409),(1377,1292586425544015904),(1378,29319845722898681519357974),(1379,10551929440923711389721),(1380,1094498968359362743),(1381,133056142303399),(1382,9076626847213997441171),(1383,27808651491856696322809878),(1384,1292566082363932698),(1385,1108019665059864627),(1386,16926990841650492131688462),(1388,1121528813870252208),(1389,1544788004408262688),(1390,29319698144468883111936022),(1391,869297543963713689),(1392,2028466291749516060052333485178886),(1393,1121530463808970936),(1394,7626978365443625745080110658355225),(1395,2804242887868810346502),(1396,134702725243050),(1397,29319698112917294823981078),(1398,29319698112917294823981070),(1399,10551803340134145040406),(1400,981886983818403975),(1402,29319845736440270149648410),(1403,35063091961364546388115530),(1404,86441553675596823252877329),(1405,15168397517),(1406,1851597),(1407,999886538719543441),(1408,716157013416132753),(1409,1544765462205054998),(1410,16926990841650492131721238),(1411,106115221414045),(1412,26599578080272879938953242),(1413,1094477526070411403),(1414,1794256),(1415,1107986124989735047),(1416,16712098014),(1417,133606166700245),(1419,1562802403186180128),(1420,10551929453568162258970),(1421,289712427268365160154757873716),(1422,9076622340315030012054),(1423,29319845722928921511723030),(1424,9076748444953826705555),(1425,9187586561773535568039),(1427,135255434215559),(1428,1121530463808970968),(1429,136905507045596),(1430,9187577558970179969174),(1431,1121529911972389045),(1432,12765561280205473407007),(1433,599230082477696399194557923467),(1434,11437373169657520209951),(1435,1697892797673570336),(1436,36573843362462369485094944),(1437,16175087691),(1438,106114683740217),(1439,124809469542571),(1440,1585381974309797920),(1441,1121528814205984976),(1442,1107986675685277831),(1443,13960298655),(1444,13557612703),(1445,1950094376806318112),(1446,299616249518986732073845473305),(1447,1292583676697788442),(1448,999919528095219866),(1449,284744042757759830836367278102),(1450,134155184070813),(1451,12618009843415447429145),(1452,103673506144330821719752736),(1453,15503966391),(1455,10551929440373620023313),(1456,9187541523578440220872),(1457,132506721845421),(1458,1121531561642492021),(1459,16175038645),(1460,100065758928919),(1461,29319845722916825340444701),(1463,106114684551325),(1464,1085473625686147217),(1465,1085473623807074449),(1466,132506990485703),(1467,132506990485680),(1468,1099008064873668765),(1469,1108019114164019381),(1470,247616118703174372530829410332),(1471,27112816739),(1472,132506319544525),(1473,29319845722916825407619104),(1474,1589806406616678432),(1475,1819510327235371014),(1476,16309346526),(1477,74962477695182193261084838),(1478,106115422830746),(1479,1089975025887764626),(1480,8929066404872709161106),(1481,29319808829438021958082586),(1482,1108019114164052149),(1483,103366643654795),(1484,8929224051753676865738),(1485,1094477526137757862),(1486,16711999710),(1487,1117025214578606253),(1488,16175087821),(1489,136904701657289),(1490,1121521666105114777),(1491,1121502421899804825),(1492,14765605037),(1493,132506654736553),(1494,869296444452053046),(1495,136355683721389),(1496,134155184070837),(1497,136903963140277),(1498,3579060207452397232153),(1499,1121529912375042229),(1500,14765367453),(1501,1121531563320475817),(1502,65288783422205408773849233),(1503,960671696029296940649682370594),(1504,132507057660074),(1505,1417382),(1507,1062974870412394684),(1508,9187586568370605449369),(1509,1094478076094898330),(1510,9187586567820447015093),(1511,6494033124652764766344),(1512,9187586568371679142057),(1513,68916815309192502525001821),(1514,75264598474123358255087816),(1515,106115422945453),(1516,87421711761553),(1517,1080992019110232241),(1518,1085492869220442312),(1519,1099008066753077457),(1521,134155184021661),(1522,921139227927472577094020137042),(1523,16376103085),(1524,1121523315305160857),(1525,931027628072796158036596424736),(1526,995415378108162204),(1527,8296297843674519892463142905856032),(1528,106115422896298),(1529,93696068076206599713513494),(1530,10551929453568162258958),(1531,869298094524833937),(1532,1026942225639629000),(1533,1108012515215065193),(1534,14899871883),(1535,14899871949),(1536,132506453745868),(1537,16644776141),(1538,999910728445190283),(1539,108862389870731),(1540,869298093987979421),(1541,111061010317451),(1542,12987052816778589241376),(1543,127008492830855),(1544,9076843046385531363497),(1545,3039575),(1546,2015451),(1547,1067478470241165512),(1548,16174596241),(1549,63169953139549035506647062),(1550,12618090910408166268950),(1551,12618090910408166268998),(1552,8191178615430451536019),(1553,34760011924705551143452694),(1554,27808651491857247890653210),(1555,1121531561642492085),(1556,136903963148469),(1557,16926990841650492131713038),(1558,133605428265141),(1559,133606502006965),(1560,2332704912893443004169322554933273),(1561,133055135768755),(1562,9187586561223779950761),(1563,16711925943),(1564,12765561280206010277917),(1565,1121523865061097655),(1566,12654903332112488210463),(1567,116009685147786),(1568,57128644878783260614418486),(1569,15839346827),(1570,9150404751430072582169),(1571,12550815898),(1572,94018647244934),(1573,133606166577322),(1574,12953370769),(1575,1108013067185963177),(1577,1026942775395508422),(1578,819684821210210321),(1579,5866744739803985289270),(1580,4464548965583463874585),(1581,1324114368224616471),(1582,126456052400262),(1583,8191345281055680061597),(1584,102816485294234),(1585,126456052146310),(1586,819754099772031030),(1587,1108019114164297941),(1588,12617998490),(1589,13960323270),(1590,132505178554555),(1591,871575680829416720608583614518),(1592,133056343654570),(1593,16577593542),(1594,29319845736440270149992480),(1595,27506309415048039130251290),(1596,6899902026121131114550),(1597,819741997224173593),(1598,869291496448458905),(1599,106114214731921),(1600,869298094323531929),(1601,106115020071065),(1602,8117409653533988520083),(1603,869295895300268189),(1605,896316391606640786),(1606,1049465169229701254),(1607,869295894964723857),(1608,127005405561001),(1609,103366643761299),(1610,1085497266528559277),(1611,9150693078025170075814),(1612,10551947455322220896270),(1613,5829873742162616893457),(1614,9187586566722344992934),(1615,41377211416037469320923458104017076246),(1616,1089973926375932043),(1617,19647258443765338347929626),(1618,98416425255046),(1619,68916963058805820916039834),(1621,869294794446397585),(1622,127005942538390),(1623,9799024774),(1624,981899625248800784),(1625,8043465016613079097377),(1626,11806208973588706598929),(1628,999919524538212491),(1629,1098998170074448028),(1630,111829918476942290041921591),(1631,135255299653752),(1633,11437499272096421175334),(1634,129754990026931),(1635,74357866968201515739791495),(1637,1089992068586430610),(1638,129757137445035),(1639,8929305058264664907793),(1640,120410684514451),(1641,824246153117778006),(1642,100065759912075),(1644,133055739748498),(1645,9076897078034845024352),(1646,128108541304966),(1647,16175087789),(1648,26296202859679909463449614),(1649,1089968424253653008),(1650,8929251051358054056050),(1651,1026926829993599111),(1652,1026919682899542184),(1653,56826413369869945917194270),(1654,284755528844466903999347687453),(1655,15839232093),(1656,10738720918),(1657,846779545692659851),(1658,12550799533),(1659,810742502202261534),(1660,1108012517094113351),(1661,1117025764334076084),(1662,864790096045736000),(1663,999901932284985491),(1664,999901932285010067),(1665,7084391984856363483200),(1666,1040422783455133831),(1667,1108019114499686566),(1668,1108019114567065766),(1669,102816753819818),(1670,12416532649),(1671,8929066404873380405418),(1672,121510666330258),(1673,15369715868),(1674,136355616964781),(1675,15168135341),(1676,1851565),(1677,12550774938),(1678,716157561896435770),(1679,36574175471427282584936465),(1680,837755298839748666),(1681,6715317457704702402614),(1682,819740900330266678),(1683,16175136944),(1684,9187505475537685807239),(1685,136905507045564),(1686,869297544769216672),(1687,106115422920864),(1688,846779546430947477),(1689,12416581801),(1690,15168258235),(1691,12550594695),(1692,999901932352168071),(1693,12550873257),(1694,1121502421899878560),(1696,15503589511),(1697,11812544647),(1698,6899893028267926634526),(1699,11812397191),(1700,8228076619823022653578),(1701,1085466478122352670),(1702,133057082081453),(1703,72846267160976646538068115),(1704,1085497268139139241),(1705,15906218150),(1706,1515689),(1707,8892141388778314014750),(1708,65289410570967669760229521),(1709,106115422945456),(1710,1121528814205984944),(1711,136905036882101),(1712,136905372426421),(1713,133606166700233),(1714,1121531562649469097),(1715,136905507012792),(1716,8117274542246028476477),(1717,1121523865061089449),(1718,16376537276),(1719,1851531),(1720,1117024664621293736),(1721,891813342204723335),(1722,716156463526002742),(1723,16644243545),(1724,999886538719502471),(1725,106115154387104),(1726,9076901567341157327014),(1727,1089954680358510679),(1728,12953518253),(1729,7121253957702868254750),(1730,74357866968202067710476454),(1731,58337459954917691727519774),(1732,1441931),(1733,1067447679351627914),(1734,8892199937224012447774),(1735,9187347845151808798750),(1736,127004197142558),(1737,34760233285634986286137366),(1738,1908905),(1739,1121529913046352050),(1740,136905708314776),(1741,846779544618852486),(1742,7121262966551994310710),(1743,1103507266723184821),(1744,29319845686888028321480733),(1745,106115221594272),(1746,614088687900872197106937569428),(1747,14564303000),(1748,999890937235890311),(1749,15302615194),(1750,106115221594288),(1751,106115154485424),(1752,68915893008023661917339816),(1753,1121496924677357718),(1754,9076626847213997514899),(1755,1441831),(1756,9113529342560604414107),(1757,16175112368),(1759,74962293209725405503029415),(1760,981870484633411611),(1761,75264709163601597507764391),(1762,549708248927542820059138899994),(1763,7084252339176946802713),(1764,11812429963),(1765,609135414889351201539526746250),(1766,999887088878067851),(1768,9076897096180008984794),(1769,7121294487350735519774),(1770,11879686237),(1771,100615985488010),(1772,1112489724751380639),(1773,9187586561771723751605),(1774,8412526040113757634694),(1775,125357279051953),(1776,8486529200736387342438),(1777,828762948696793223),(1778,1116991675178483832),(1779,126458736500870),(1780,15436857483),(1781,125359023669387),(1782,12618554794364461842454),(1783,12618662937380367564822),(1784,1085491769037635761),(1785,8412584596256037666984),(1786,1085495068780265643),(1787,132505916637357),(1788,13651113095330339184727),(1789,9150675064173530349741),(1790,124806650757288),(1791,8412557571359201657000),(1792,68915413320611904489603206),(1793,106115490054313),(1795,65893947393870761792094364),(1796,103367400738063698075312153),(1797,120410617757850),(1798,12987016787981905428497),(1799,15167996043),(1800,1099011913835569335),(1801,16174629009),(1802,609135415000036175628993880199),(1803,103367622207080622914215958),(1805,547230857286301562250231775387),(1806,1121531561172869304),(1807,114362766925959),(1808,12282314887),(1809,1040454121818611890),(1810,127005942538418),(1811,69823878640316744065187990),(1812,126454441320478),(1813,11437499272096421175318),(1814,1121521114201645228),(1815,6752224486891466080280),(1816,810742502202212376),(1817,1004403333560213654),(1818,103366643785875),(1819,8412526040113959207050),(1821,9076626847213997572243),(1822,134156257861819),(1823,98967590600800),(1824,11811512359),(1825,16175112385),(1826,47153494062834282639663137),(1827,684626314707345437),(1828,711654509138894875),(1829,6862891406993494630427),(1830,837756402310529047),(1831,79167052046361),(1832,564555065922452710034360025104),(1833,1035926881885814886),(1834,132506721845393),(1835,837769590141607959),(1836,9113786049380443480087),(1837,11437373169657520111647),(1839,869298093987979409),(1840,1094478076094898349),(1841,11843201538727830872090),(1842,11806208974138932191257),(1843,11585897383967863488556),(1844,16174719069),(1846,136905708314840),(1847,106115489857681),(1848,6936818046562217623722),(1849,869298093786661009),(1850,98967523491926),(1851,6899789433930282745942),(1852,102816283811987),(1856,252569993078367505851036745734),(1859,1040423332942528598),(1860,122060556427411),(1861,12282364039),(1863,1121531563454816425),(1864,132503232192598),(1865,15839371434),(1866,16174915754),(1869,10671538203),(1871,720663362091032723),(1872,9076892583233995554962),(1873,106113409425494),(1874,1950155399701684250),(1879,9187586567820849717429),(1880,11437733493362508881970),(1881,869298094189314134),(1882,132504104640691),(1884,103915124400214),(1891,135797740019798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181e6df8d891a91 0xbdc32b864b1179 0x1aa444385bb0546 0x22f22ddcb67004a) (w 0x9444382a3182a 0x29141558a4c8547 0x1a741908e23068e 0x1c242dd82a30762)) (q (w 0x181c15b82c7059a 0x9446186a90bda 0x2a210bc82b042e 0x35dc55e8491151e) (w 0x232c1a883410b66 0xd12054c0250cd6 0x309407383b1198a 0x1c245b3853d159e))) (q (q (w 0x17b401282cd0556 0xa8e443815304ee 0xa8c1a0cdbf0565 0x114422d88bd0152) (w 0x34542f68a4d0bbe 0x230c10b866d0aee 0x1a72054c82b004a 0x36fc15642178646)) (q (w 0x85a151c2c704fe 0xa8c3848217864e 0xaca151c8c30bda 0x2a446345b38486) (w 0x946aa82a28153 0x16ee5228a4c8547 0x353c0c8852b02fd 0xaac5b383450392)))) (q (q (q (w 0x230c6ec82cd1d22 0xa24669866d0d4e 0x36545034607804a 0x29342ef86071a4e) (w 0x15dc33688c30bda 0x2a4151847d004a 0x2a22054c8c71136 0x1cac3bb856b0a7a)) (q (w 0x2de440783b707d2 0x186c5bb86870922 0x103c74884cb0c2e 0x94443835106e2) (w 0x13cc5b5880e8547 0x1724346853d0e9a 0x3a44239865b16ce 0x199c44388c3056e))) (q (q (w 0x2e045b044cb804a 0x150c4e988bd148a 0x39c575871109e6 0x203c6a781430692) (w 0x2f1c1268eb9130e 0x2ddc24885cb1a92 0x14e41ca8d271b12 0x230c35485ed0996)) (q (w 0xa8c0128667110e 0x172c6e54607918e 0x132c30b8d890a0a 0x199c45f88c30bda) (w 0xa8c303882b004a 0x226c45f88c70152 0xdbc73a82b48153 0x3054127801d0fe2))))) (q (q (q (q (w 0x221c13785ff118a 0x1aa415480250d52 0x132e33683e48547 0x1c22151c0250546) (w 0x1fc413f836f06f2 0x3054127801d055a 0x9444385ff118a 0xaa435488cb0546)) (q (w 0x7601284cb0d52 0x226a151c103130d 0x27e200ec0a9003a 0x1b9c38c83a304ee) (w 0x22f4172853502a6 0x158460a8e231056 0x9444385ff118a 0x9426586a90553))) (q (q (w 0x34aa00ec0a9003a 0x2912265c5f514ea 0x9fc2f084cb13f2 0x103e012840f0bea) (w 0xaa601286670551 0x274c6b3844b17b5 0x199c15486a88997 0x2a400e840f004a)) (q (w 0x2a629e8a5c803b 0xaa6336857516f5 0x2a5a207c4ab150d 0x1b1c15944ab8e9a) (w 0x133c4c3836f049a 0x3a7c0df86a702ba 0x1fc43e88107024a 0x7c40f9882b101e)))) (q (q (q (w 0x740e581df03d6 0x7644d88bf004a 0x49618e8323068d 0x4da267c2431b09) (w 0xb9c73945358892 0x741b683730e12 0xb6c1734607804a 0x7430383f907fa)) (q (w 0x18b61ad88068c0f 0x6aa2dbc5b705e1 0x12dc31341ab9b16 0x18c635389508c4f) (w 0x340088219069d 0x18ce3538dff0026 0x562325c5c31ca9 0xf2003c0070dba))) (q (q (w 0xf604380890872 0x21e1ff840309e1 0x16da044c2b71b6d 0xfb2058c2150162) (w 0x16de1ab8159857a 0xbee41b82fb1c51 0x1a9607e89bb1631 0x17921dec7210779)) (q (w 0x31c4a445f78bee 0x1b1e08488568d87 0x16b2367c1451589 0x112c28946dd8b8e) (w 0x1b8e346868b09c2 0x1fa237ac2c50561 0x1fb2386ca3f188a 0x1f8a390ca3f1536)))))) (q (q (q (q (q (w 0x16ca3a5cb6901e2 0x2c74159475b8596 0x1e6e3538b448f07 0x1a323d5c0111c6d) (w 0x1a9c426c65b0706 0x24be327896c924b 0x2b0a49bc5f31d25 0x107a4a8c8210a86)) (q (w 0x440be495f8b9e 0x381c2f249778026 0x15842ae82830bea 0xf341e48e3e9377) (w 0x28ae2418abc9447 0x307a517c5ed11fd 0x10845fd4a338842 0xde41b78632947f))) (q (q (w 0x26ee1e689ba94af 0x295e3538a570691 0x23c2367c5430d9d 0x23c46724a05940a) (w 0x37f43d585e094d7 0x2a061e68df694ff 0x2a5e3ef835b0f91 0xd1a54dc5cd0c39)) (q (w 0x340088ab98432 0x1eac4bb83ae9587 0x295e6ff8a5692ef 0x2af2562c3510d1d) (w 0xd6c5c14ad78922 0xf746fb4af389f6 0x15f42bd8674962b 0x2d162df868e964b)))) (q (q (q (w 0x2d7645e80fd10e5 0x2eca4d3c9a71cb5 0x269c1f64b6d8a7a 0x94c68249a783be) (w 0x39da5bdc03f0212 0x1c40d44bc582ce 0x2f6e02180968353 0xa024bbc7b312ed)) (q (w 0x4c72842818796 0xc843d94be1801a 0x24005818097f7 0x31460a9886a988b) (w 0x1a3a0d4c3dd0351 0x37409a4c898b96 0xf742ac85fc9953 0x274c1368d848bfb))) (q (q (w 0x2b0a61dc6a71876 0x69a561c6a70f66 0x2ae265bc0dd07b6 0x1bc04b4ab9843a) (w 0x33261e68e609983 0x34aa5dec3791779 0x4e2669c5f507ba 0xb7c3254cd781ba)) (q (w 0xb7c2e68e548c97 0x59c0b1885685bf 0x15742b0882c8b9b 0x7ac0f987c299cb) (w 0x1a7c2ec8dd09a0b 0x33ea69fc6a70d3a 0x40c3b64d49998a 0x1a9c1c58c889a9f))))) (q (q (q (q (w 0xe0c329868c9913 0xd6c27d867a9b17 0x17b42238bc69b6f 0x33da223cd27072a) (w 0x20726dec3cb078e 0xd6c6f2462d8c5a 0x13ec5c14dcb98ca 0x34009878e9707)) (q (w 0xf6c4214dcf8022 0x5745804dd187ba 0x143406f81389603 0x37de2f78b429bb3) (w 0x4400680130f15 0xba425b86289c0b 0x214445789409c33 0x22dc4a04e37919e))) (q (q (w 0x18f24a0c85f11d6 0x38e6353863b0606 0x5560aa81570d69 0xcea0abc9831015) (w 0x194c3454e5185ca 0x394672883a89cab 0x1a8272ec23919f1 0x74c4054e618a4a)) (q (w 0x39d62a1880a9cd7 0x211a367c1d30d9d 0xa643d54e7782ce 0x39f60e988089cf7) (w 0x356a73fc3d71bf5 0x4c75049819302 0xf4c6fe4d5b8f66 0x99c2d44e8387ae)))) (q (q (q (w 0x1a9c1c283fd04e6 0x74c0ee87c29d0b 0xf5c1e98de49d1b 0x3a5e3d98ea09d27) (w 0x356e2af86a71ab5 0x1a9c18e832b0c79 0x356e6fe8d5a9d33 0x2b0a640c3d31901)) (q (w 0x326c3e24ac38026 0x74c5774c9b9d1a 0x1df42ff878a9d3b 0x73e0e788129d4f) (w 0x39ca4a8c1d312a1 0x1b8c34f4ea98782 0x229a756c65b1d57 0x1fb275bc7fd03e2))) (q (q (w 0x1f8a75cc1df03b2 0x288275dc1df03e2 0x37f474b4ebd82be 0x344294e978026) (w 0x361275fc0130022 0x1a9c12585c71ace 0x7640e987e09d83 0x1f8c0f288029d87)) (q (w 0x23b47024ec39d86 0x1ecc3d583a89c0b 0x23640a988969d8b 0x3afe4688ebe9d93) (w 0x1a82765c509112d 0xdc46134ecd8322 0x3b4616a8e5e9d9f 0x1f42769c7ab17e1))))))) (q (q (q (q (q (q (w 0x2f8276ac7f103de 0x7bc3e14ed78fae 0x373a723ce470fc2 0x3b4276cce3103ca) (w 0x3b2c3f54ed187ae 0xb6c1028d3c9d97 0x7740f787e29db7 0x1f140ec87c09dbb)) (q (w 0x13f43fd4edd9dba 0x1ff40f288189dbf 0x38c40f288149dc3 0x4946c24ed99db2) (w 0x81416a83f49dc7 0xf541e88ebe9dcb 0x2fde1ec8bf69dcf 0x144a774c7b313cd))) (q (q (w 0x359c4e98c670b9e 0x39fe1188e7e8b9f 0x3bae60e89b5121d 0x317c1d58b511865) (w 0x3b920b5c16b0aaa 0x8144324b5187aa 0x440068e0090cb 0x2f9e1eb8be69867)) (q (w 0x25c44aa8af511a9 0x317e2fa8cee92e3 0x2f9a700c3210611 0x3b961eb85f50cc2) (w 0x2f82776cd211111 0x77474687d71906 0x2b360818acc97c3 0x2042746c2f71c61)))) (q (q (q (w 0x16a2777caef121e 0x19b41258ef184e6 0x3bd610d85e89de7 0x2ae26e7c8151b9d) (w 0x13f44634ef788be 0x13f44434ef98ffa 0x13f44074efb8fd6 0x11240254efd8fc2)) (q (w 0x30d2224c0970136 0x41c7174c358cca 0x1d2e198874a9c5f 0x3742140c1670501) (w 0x15745254dd1879e 0x37864748de09497 0x3a7a77fc5610919 0x19947474f0183ea))) (q (q (w 0x39fe0728e7e9d1f 0x3732772c2311dc9 0x157c65c4f0383ee 0x244e06089129973) (w 0x1fa06dc23101b5 0x36ec503407f845a 0x37ee1188dfa940f 0x3b0261dc37b1875)) (q (w 0x198c6e14ec186f6 0x5ae1e7816a9b87 0x1ea270dce1b0759 0x19a431d47a9964a) (w 0x19b44bd4f058aea 0x2f363318bcc92f7 0x30ea06dc1f901b5 0x8b47604c3b845a))))) (q (q (q (q (w 0xea42c187b29d83 0x86a506ca0d0bc2 0x22b2783c10d0216 0x3c261ff88b9183e) (w 0x1f0a785c21d075d 0x1eaa786c7d30a86 0x1ecc7694f0f853e 0x2e4e0a48b929da7)) (q (w 0x29ac6e78ced1085 0x2a8a676cebf0e12 0x13942ad841308ea 0x3c4611a86a10d3a) (w 0x3c4e3e581ef0fd5 0x188a6d1c36d1b45 0x24743cf86750b12 0x12dc28e89ef0ec2))) (q (q (w 0x3c5e0868cf09e2b 0x3c661e083bf1bc9 0x234a78dc0871159 0x276a78ec8170292) (w 0xa1c50649db8486 0x221c27d888a941b 0x3c7e060810e910f 0x3c8615885db0d59)) (q (w 0x20ba791c5ff1c09 0x73e64d87d5039e 0x26fa792c4fb11bd 0x73440949bf87aa) (w 0xe7c5698c389e4f 0x133a569c7170eba 0xb0c1fb44cf845a 0x3cae0a1839e9e53)))) (q (q (q (w 0x3b9450682c913b5 0x276e49f8a45078a 0x37f42c187b30c79 0x2e6231ecbe70d3a) (w 0x116c58680ab1422 0x224c2ff8890941b 0x255478a88d49e5b 0x17fc47f88c711fa)) (q (w 0x3cbe5c988d29e2b 0x3c5446289fd102e 0x33b41e9832f0c8a 0x17fc46f4ced9e5a) (w 0x33b4798c8e11e2b 0x5040bf80c50172 0x28346eb81c91412 0x7fc0fe8d771bd2))) (q (q (w 0x2c1c6c089db0396 0x37841648f22941b 0x36045068da307fa 0x24ac3eb4a0d927e) (w 0x37946748e531c7e 0xd447728e311c0a 0x72c1b9837506da 0x24fc50683f303fe)) (q (w 0x38142ff8e529257 0xdcc49589c119db 0x373a495ca0d06da 0x9dc67b8e310f26) (w 0xac41d883d305ce 0x82416783f70eb6 0x108452588d285cf 0x3bc5758bb502a6)))))) (q (q (q (q (q (w 0x1fec41a88df1276 0x23523c9c5ff118a 0x2b1c57c81411b56 0x250a506c0ef11da) (w 0x15a446a84af0a7a 0x26cc3b78e1709da 0x3bc50686e90dca 0x238441b87fd0fb6)) (q (w 0x1e4c47f88c711fa 0x276c79682e717ee 0x35dc77281cb1256 0xdb41b98cec85cf) (w 0x3cba173cee505ce 0x2414256479393fa 0x283657d845b161a 0x231446f88170f26))) (q (q (w 0x1e4e7968a450bfe 0x283446a84b712e1 0x1e4c46388fd11c2 0x81c1018a451256) (w 0xb9e4ed81cb05ce 0x23fc46384fb11c1 0x231479288fa8f27 0xb9e17387930bfe)) (q (w 0xb9a495c887112d 0xb241fe42e7927e 0x27046bd8cec92e3 0x2362173c2e71b46) (w 0x370441649db8a86 0x28246744a0d9c92 0xb4468a8dbb1b5e 0xf5c73942e785ce)))) (q (q (q (w 0xb9e5ad82e695f3 0x366a6bdc1dd1575 0xea26f0c10f017e 0x385e6ff83470556) (w 0x23fc739c5ff11f5 0x20162c588049e47 0xa742244f258dd2 0x3aec413429d8562)) (q (w 0x7bc3e644499d72 0x3cce0f887e69e5f 0x3cd644181f10fd5 0x3cde0e58107038d) (w 0x39da79cc5430ea5 0x209c0e9880b02c6 0xbf410d4d039a06 0x353a73bc3ad0756))) (q (q (w 0x57c3c74d4f820e 0x14f458f4f3b82da 0x2c7e29d8537095e 0x71279ecf2f0fd9) (w 0xf6c0094f3f8396 0x1143a681a9034e 0x1fb27a0c0d70086 0x71c405810703ca)) (q (w 0x209a7a1c1cb02ba 0x13ec00e4e6b9cd6 0x57408387e09e8b 0x5bc0ad89549e8f) (w 0x3d2e2ff88a49e93 0x2fba707ca451c1d 0x125c392873b06c2 0x2fbe0d88aeb0dca))))) (q (q (q (q (w 0x12b27a6c0430021 0x241403585f3011e 0x117c2f282b10916 0xbf41d74f4f8512) (w 0x14fc5f74f51850e 0x234c0a98acf0a82 0xda4356845108b6 0x40c08587fb106a)) (q (w 0x239c45a885b01ce 0x1dbc5a04bef8bfe 0x1484210875d091a 0x24fc4fe4f5398ee) (w 0x1ab42288f5293fb 0x234c0a989fd1ea7 0x20d46d58f558bfe 0x229400e8bef13c2))) (q (q (w 0x3d4479685ff11d2 0x1cb448e8bea97df 0x247a5f5c77b0ee6 0x2fac2b686090c0a) (w 0x3d447a28bee923f 0x2fae6f382e71d4e 0x2bd25f7ce751139 0x234c46284fb13fa)) (q (w 0x234c40b854313fb 0x5040bb81630bfe 0x39d65f58de71d4e 0x205c0ad8f551069) (w 0x50446989fd0a86 0x22445f58ea71e8a 0x379c73a85ff118a 0x116c356489185ce)))) (q (q (q (w 0xd4448f48919122 0x7ac0ef880293fb 0x20d2735ce6b17d7 0x39da73ac8a503be) (w 0x17fc73a4f55879e 0x7ac61088169eaf 0x72c2ff88a50efa 0x1df617388911bce)) (q (w 0x58c7acc1df0ed9 0x211a7adce6b1a06 0x1df47ab4f599eb2 0x3cca3bec89105ce) (w 0x2782448c8471e6e 0x3d3c3c58f338216 0x118c1714f5d8efa 0x2bfc1588f5f94ee))) (q (q (w 0xedc62c87fd020e 0x5cc449881912aa 0x19c032817102ba 0x3a943bd4f61914e) (w 0x15a41db8ea5856e 0x3d14449881916d6 0x1e2c0b6815b1e92 0x3d740a088a71ec2)) (q (w 0x1e2a5b5c77d05ce 0x23f27a4c77d1ea2 0x3d4c7aec4b7127e 0x20dc46a8153118e) (w 0x2dae3be889316d6 0x3d3c7a488ed1b56 0x3d263be87930efa 0x255457a8f5d118d)))))))) (q (q (q (q (q (q (q (w 0x5040b1817711aa 0x379c3c5879316d6 0x29a25b5c77d1e92 0x2dac7a7c45b120a) (w 0x23b46f3878b018e 0x20da5b5cf490efa 0x2dac75b81df1e6e 0x3c8c173877d114e)) (q (w 0x5b40b887908efb 0x29141458a4c96d7 0x3c2a585c77d1616 0x2c2c6f3cf51050e) (w 0x3c2e08183449617 0x178a0acc36702b1 0xa2422f848b1782 0x29141448a4c8bc7))) (q (q (w 0x212c20f4bc18efa 0x2f0649f8bc09097 0x210c2d9c2cd0b65 0x12dc63a853d16ce) (w 0x17b42ef8451112a 0x16cc0094f37948a 0x20e27a4cb671362 0x12dc799875d1662)) (q (w 0x14f42b48c750ede 0x114410d8f371e92 0x34542f68a4d0bbe 0x2c2c173801d09f6) (w 0x2f06522877d1782 0x212e20c849f1095 0x214a5e0c93f1781 0x178e3be8a450bc6)))) (q (q (q (w 0xbd41ce83b119f5 0xdbc785485385ca 0xaac1f683690fe6 0x16cc0098a07056e) (w 0x1dec39686c110a6 0x293429e82770ad2 0x178c66f8f490bda 0x22743be801d09f6)) (q (w 0x2f0444488d105ce 0x178e49f8a451616 0x214e20f8a431535 0x2c8254dc2010271) (w 0x291438f40c98192 0x178e49f85e30efa 0x2c2e5268a470435 0x29341d38f1119f5))) (q (q (w 0x2c2c0b18a450bda 0xe9e2f1877d148a 0x2c2a590c3510689 0x29142f183a702ee) (w 0xadc15843a78efa 0x2f0659083ec9617 0xaac75f82170689 0x16cc3ae8a070a3e)) (q (w 0x13ec29e85690ede 0x7406280bf1e92 0x177c5cf84510436 0xb9c2f68a4d148e) (w 0x1df452285e30282 0x19c3564cfb874e 0x1a840b283de9e17 0x2e7c295821b16ce))))) (q (q (q (q (w 0x17b45268a470bbe 0xb9c52283a719f6 0xe9e49f85e30efa 0x178e06280c70c85) (w 0x33ee0f981f10f81 0x3cea788c1df19f9 0x340e681817103d6 0x71c0f581f11e8d)) (q (w 0x3d6a79bc1cb1e86 0x2ff279dce6b02ce 0x136420f4f43894e 0x3c8466e861889b3) (w 0x179c16984a7091a 0xb9c1d38f3f0efa 0x202c0f487cc8c33 0x2fc0e34f219a0a))) (q (q (w 0x72c79b88911e7f 0x3cde022842a9123 0x72c253848d013a 0x22442f382d30892) (w 0x1df41d382e70c32 0x20cc0ef88a2874f 0xfa44a2839e8c33 0x32d2448c72b0e3a)) (q (w 0x5e459949459482 0x41c1cb4a41801e 0x86410e8ab9069e 0x1852083c229044a) (w 0x29f2599c5810b06 0x11745204f478762 0xee63a583b89483 0x1d2e0b681710f15)))) (q (q (q (w 0x107a7a4c28518b9 0x1c8443648ed91da 0x3d460a9851c8e43 0x20ba7a9c90f0ebe) (w 0x393e76e87f51c9e 0x3b7641681df1139 0x209a7adc3d1009d 0x73640587ed039a)) (q (w 0x22727aec1d70fc1 0x3b44844cb39966 0x7b43ea49099cca 0x23320f6ccfb0fea) (w 0x17c467b4cfb9dba 0x17c630e861b0b96 0x38fa3ddc4750f75 0x118c3dd4f619562))) (q (q (w 0x3d6c71f4f6388e2 0x3d9e2e58d6a9ecb 0x2aaa7b4c2c10fb1 0x2ab469e4aab9cda) (w 0x7447ae4aad870e 0x25c61c289709ebb 0x80c64189bf1bfa 0x5241db8c249ed7)) (q (w 0x204c0e8882e9edb 0x6c27b7ce6b113e 0x104c5f649af935e 0x3dc61b186b097db) (w 0x3cf60f68f3d113d 0x32044e08c7f1b9d 0x72c7378e4e9ee7 0x3dde5e38aa29eeb)))))) (q (q (q (q (q (w 0x229a7bcc2051cdd 0x1c341f6495b92b6 0x3df65b88e4e9ef7 0x200a7bfc2db1a79) (w 0x7347ae87e303c6 0xbe413d87b2839b 0x86a7aec3ad0756 0x254c5e5806502c6)) (q (w 0x17566ca85d49f03 0x1b722e6cf3b0b99 0xa0400846dd848e 0x3e0e142821a8503) (w 0x11ee23d847113bd 0x23824efcb0b07d9 0x20ea7c2c81903d6 0x208a7c3c8e503be))) (q (q (w 0x3dda7c4c87503be 0x1eca7bbc9cf0bda 0x2fc415882f90592 0x3e2e1e289cf050e) (w 0x3ba27c6c26f0995 0x1944a94ee99bfa 0x8e41574f8f9796 0x1c541f68339056e)) (q (w 0xb9451242af8e5a 0x93c656834f06a2 0x37fc6858348944b 0x34341a64f918c66) (w 0x2f527c9cf910486 0xee44114bd59362 0x52461243b996d2 0x3e5e4da84f09f2b)))) (q (q (q (w 0x33a2757c6631d5d 0x392a7ccc3870702 0x17a2725c1b1121e 0x6927cdc2871c0e) (w 0x19645944f9d80de 0xfac15b85389f3f 0x3e8e1b286b89f43 0x133a7d2c74d0359)) (q (w 0x35f45714fa784de 0x3c0874d7d86e2 0x2cc3984fa98012 0x29439840b3899a) (w 0x17ec64a44d589aa 0x2d0c1528ad88e63 0x3eae2ae88d6992b 0x3a409080a50361))) (q (q (w 0x70c0ad877e814b 0x1f745808d7901d3 0x1ffc0f5881b03e6 0x72c0ef883903e2) (w 0x414781877e9603 0x206c3ee8b010202 0x7ac0f988390ffe 0x3732580c1df03e2)) (q (w 0x4043bf4fad8396 0x23c50a4faf820a 0x17fc19288f9035a 0x3b4469483fb1566) (w 0x2dc447e88f1160e 0x6545418a6a9a53 0x25a0cac3d507a2 0x6546948197059e))))) (q (q (q (q (w 0x1dfc0e2810d0056 0x1f7458088a90396 0x3eb47d787ff03de 0x2a0c05f81c49507) (w 0x32045354a838396 0x19415882d505b6 0x1ffc3ee8faf038a 0x2a0c40d81e503d2)) (q (w 0x2a0e58088a90396 0x338c04b813107f9 0x29aa098c7dd1152 0x37404b8b5105b6) (w 0x4c2094c1290256 0x4ae3ee87ff00de 0x4fc098c37f14d5 0x6b448182d505b6))) (q (q (w 0x23c40948099012e 0x29ac1bf8bf6812f 0xb5640d807105b6 0xfd45a8c3850261) (w 0x65404b807105aa 0x2fc095877f0056 0x206c3ee87ff1152 0x2d445fb881a8057)) (q (w 0x2f6a04bc81b00e2 0xf541e88a6b05b6 0x206c04b81290346 0x74c3ff87dd0056) (w 0x2a0c41c81d903ba 0xae58088a90396 0x206c4328b5117ed 0x22a40ee81d30fba)))) (q (q (q (w 0x71c41c40979602 0xac0e580970253 0x1ffc0ec8128812f 0xae0e5802b012e) (w 0x6b204bc1970131 0xac4714129811e 0x4ae1b78a6a8057 0x656222843f0229)) (q (w 0x24020cbc98f0a3d 0x13cc6bf84fb124a 0x2dbc45442d591c6 0x72c0e981df1036) (w 0x118c1508e60931f 0x9344a74a838bea 0x2d463a784ec9603 0xad25edcc1d1139))) (q (q (w 0x22aa694c2850686 0x198c4be4e61874e 0x3eb633485ae92fb 0xa1468d8a770021) (w 0x1d444f5851a9f63 0x199c1bd83489f67 0x1a9c1b783489f6b 0xcec72e84f09f6f)) (q (w 0x397635386bb1366 0x1a9c25784b719b5 0x172c5e8861c99b7 0x26b42774bd18d4e) (w 0x3eee5d28c889f73 0x55e0a9814502ad 0x1a7a7dec4b70a41 0x196c3468fbf8646))))))) (q (q (q (q (q (q (w 0x304c2784fc18d4e 0x3f0e067883a9827 0x2ece00e8bb30e11 0x13127e2c75f0a41) (w 0x199c5e444c599a2 0x440068ddc9793 0x2d8a7e3c73d1bbb 0xe0c3d54fc9858e)) (q (w 0x342c1834fcb8716 0x1a443068bc69f9b 0x183c343869c9f9f 0xb941d14687872a) (w 0x22243778e4a9fa3 0x1fb4078886c9fa7 0x1c8638687209fab 0x296a497c663125d))) (q (q (w 0x34cc6744a5b85d2 0x3f662e4861c9faf 0x25925ddc6651775 0x1a427edc1531f8a) (w 0xb1c6ae446d88da 0x2e8c4cf4d5d8bf6 0x4c008800d0bf2 0x290c64a8b431bfa)) (q (w 0x3e7c5dd85850cb6 0x1eac5264b439652 0x2ccc7cfcdfd1777 0x186a7eec9790b96) (w 0x3f762f68fdd058e 0x196c34683230d0d 0x2222343c9791fba 0x3bba7eec8951846)))) (q (q (q (w 0x7347ee8dc115a2 0x2bc44f080cf0772 0x108466e8033005e 0x1eac6af801d091a) (w 0x107c52684e704ee 0x14f43a683b10e62 0x1a6c34e845108e2 0x19fc341860f0916)) (q (w 0x198c59985c90b96 0x1a9c1ca8a670cce 0x11c65a189790d0e 0x1f1c2f6814716c1) (w 0x3532238cb3308e2 0x15ac441876f15a6 0x202c44f83cd02ae 0x179c4138cfd113a))) (q (q (w 0x28c573467f8762 0x2cc400f807900da 0x392c64c818b0312 0x20bc3ea8a031116) (w 0x215451188cd1026 0x1d7436f87770ad6 0x1c94393872b0dca 0xec42f3867f07d2)) (q (w 0x39b45218b610cb2 0x129c24f84a30922 0x1c42051cb4308e2 0x2d8407e889d02ae) (w 0x209c44f886d1136 0x370453e41579146 0x237444588e316c2 0x15ac511882f14c2))))) (q (q (q (q (w 0x1c9439587170eee 0x198c333815707d2 0x128c24886710146 0x11c425385e7093e) (w 0x26341f440a38762 0x28c1ee8cfd1c7e 0x179c2f683b10922 0x2eea051c471094e)) (q (w 0x33f41f582b71b76 0x1cb452283b107ba 0x2d844bb41578ef6 0xf7c1f582b71b76) (w 0x179c24f84a319fa 0x55c53a83b1094e 0x12442b5877b0e5a 0x274c25385e70bda))) (q (q (w 0x38fc14d8a4c82af 0xd444e98a4502ae 0x28e5a184710146 0x227c44587b91025) (w 0x8cc2fd8bc682af 0x9dc526467f8946 0x210c1db81430742 0x273c76246839bfa)) (q (w 0x15ac3bd86c10d06 0x33c67e8e3f1b9e 0x129c2f384910cfe 0x128c2558a428cff) (w 0x28c33f89cf0957 0x355434840a388e2 0x8bc52186590b96 0x2332051c4710146)))) (q (q (q (w 0x222233fc88b159e 0x37047e946839c96 0x19fc2b587110ef6 0x3234018807f0772) (w 0x2d842ef84510566 0x291433386130c1a 0x274c34686910416 0x124419183db0792)) (q (w 0x129c2f3849f0946 0x8c4067865b046a 0x19fe77786828c1b 0x1bbc38881411442) (w 0x1a0e248856b0ef6 0x24241db8d611115 0x204c43a87f51406 0xdc41dc8683113e))) (q (q (w 0x12ac1968fcf0706 0x8d432d80cf0c1a 0x179c25180a30462 0x28e2388b43094e) (w 0x3f5a079c58501e5 0x3cc054432d8c22 0x2652051c4710146 0x14f41d881f3056e)) (q (w 0x23744e787d71b76 0x1a42255c8a31362 0x2a72306c5cb1aa2 0x184c1598c8d15e2) (w 0x129c25584a3138e 0xf6c1e486910922 0x30dc2558f9f0646 0x183424884a70ac2)))))) (q (q (q (q (q (w 0x183653a86990d2e 0x128c341c5ed178d 0x124425384ab0c1a 0x1a1e079869e8c1b) (w 0x1a0434d85fb0659 0x3cc23683230d52 0x12ac30686870ac2 0x11c40518491094e)) (q (w 0x199c76740a39686 0xcb61638cf481e7 0x17ec5268f631999 0x196c685868c88db) (w 0x12ae14389de88e3 0x13b2306c4b1004d 0xcba340c50101de 0x1d2413c468787b6))) (q (q (w 0x17c233845388a6 0xe7c7a885210522 0x1e8436087630746 0xa460a986290f46) (w 0xaca348c27f0de9 0x75c56346979bbe 0x1bbc1f4891b0deb 0x18fa398c1d70e5a)) (q (w 0xcae353832b063a 0xfda3a4c3731c05 0x2f5c35387491c2e 0x186a3e3c235077e) (w 0x15ac45f47d7894e 0x116c70549098922 0x165c5b187089237 0xa1c74882ad1922)))) (q (q (q (w 0x265601f809c931b 0x181a501cc7d1be5 0x79445f46078396 0x298640783850fe2) (w 0x20aa285c50b1135 0x7940ec880f1d7a 0xfe41bf87f1117e 0x299e30381cb077e)) (q (w 0xfec1fe83c314c1 0x3aa4533870905b6 0x142c1e1c1cb0c0e 0x366c1e38fb08a17) (w 0x6fc7808105130e 0x77c3f8882b02be 0x142c40788bf03e2 0x230c1e1801d1136))) (q (q (w 0x3a8c40743c38396 0x7cc0f48ed51136 0xf0e1e187d1117e 0x10602081091311) (w 0x12a603984a9013d 0xef614a82590779 0x2d02285c3231bb5 0x2ecc4f98bd109e6)) (q (w 0x181e1e18a810c9e 0x1f4613d82c30561 0x1b8a4c4c3811ca9 0x130a530c9d3174a) (w 0x190c43080c70a5e 0x14be17c8e990756 0x299e1238ef11921 0x14bc1438d170e12))))) (q (q (q (q (w 0x9433485751712 0x2e944e943e587ca 0x2a7630f8c709503 0x1c221f2c3e51191) (w 0x1a3c32c8d0f12be 0x24dc763868d08e2 0x9430f88c3050e 0xd444618937174a)) (q (w 0xd643f8835b1386 0x94143889b10e2 0x11562ae84548d1f 0x286a1f2c68f07c9) (w 0x1a3e4d08335050e 0x147a4afc7250955 0xf0c4af4a1b8a86 0x2b4e012889b07ca))) (q (q (w 0x2b9e1588267129d 0xa1c1e683c90e12 0x944388ad30d1e 0x94415a43e587ca) (w 0x21c63e88f8a8d1f 0xad2569c02507ca 0x12225a0c1711d0e 0x5e465d8b439422)) (q (w 0x253c12885a3130e 0x3acc0c882b1059e 0xa1c6348c930752 0x386c2f48e3d0bae) (w 0x64464986031682 0xa1c1d48eb318d2 0xd42568c729683 0xad40dc86a917da)))) (q (q (q (w 0x17a44c3852b1c36 0x11ec5a08a45148e 0xc841678a6d0322 0x324c15883071d66) (w 0x2b4c1e28c690752 0x9430183e5050e 0x8e44a7802487cb 0x2ba434e43e587ca)) (q (w 0xa1c526447b8792 0x15cc242861c930f 0x98e13187868ae7 0xf9446389870049) (w 0xa1c2f6847a8f0f 0x943c38a45131a 0x24823c3c3e5118e 0x186c30a82b70b62))) (q (q (w 0xe601c87289243 0xf1416e8d3307ed 0xf9446380250e12 0x231c1968024931b) (w 0x17b471e4ad387ca 0x231c569898d0cae 0x2636012878707ca 0x195446185f910a5)) (q (w 0x3a442b786571d22 0x230c6b686570e12 0x15be1f288c70f0e 0x214e560890317a1) (w 0xd4445f8b850c0d 0x172c3548d6710a6 0x226c46183c30cc6 0xf9452e88c68c0f))))))))) (q (q (q (q (q (q (q (q (w 0x1a64484861a90a7 0x1cac3bb88530a7a 0xf0c30389c307d2 0xec44c6889b0f0e) (w 0x231c01283c91d22 0xe41f4460787ca 0x1a5446589c30c2e 0x3a4430386450c9e)) (q (w 0x15bc1d883c90e12 0xf9446383c3004a 0xcb44c6889b0f0e 0x9601283e5118e) (w 0x136c29480c70985 0xf9614383a88073 0x32f22b7c37f13c5 0x3f42968e2b0ce6))) (q (q (w 0x1e7c4d987650e2a 0x2b92303c4b70ec2 0x3292339c7250f5e 0x1a564a78c470062) (w 0xfec1fc826f1cf5 0x1a54034848e8d33 0x2e341d580c11916 0xeae0fe86a7078a)) (q (w 0x114443981490a3d 0x13bc210848f1496 0x21ac353874f0eba 0x214e53185688f0f) (w 0x201c07387870049 0x1dbc1d58a6303f2 0x21d40fe87e910a6 0x19a451e43ab8396)))) (q (q (q (w 0x278434a82851942 0x13f42b6469598f2 0x1cac3bb8c6e8f0f 0x12440e588811ef6) (w 0x272c60e485390da 0x21d4484c4fd0ada 0x214c331887f131b 0xadc3f480250396)) (q (w 0xeaa429c8730922 0x21cc42981f91a4a 0xcc6a38a371496 0x27840e280e7020a) (w 0x36546b848538d4e 0x1a9c5ce85ab0c26 0x3f1c3a68b668c27 0x17fc43e82cd150a))) (q (q (w 0x17740bf861310f6 0x2c0048879050e 0xad46a38853146e 0x1a9c019848f0062) (w 0x21f42ff887a9387 0x123c22d89c29397 0x2d1a4e1c6a70066 0x176c2f68905095a)) (q (w 0x7dc0c786a10be6 0x2c004817f0322 0x1a9c4e181c710a6 0x2512531c94f056a) (w 0xcba4a2c86d076e 0x1314071862b0c6e 0xfcc0558a110a66 0xb441f881fd19ce))))) (q (q (q (q (w 0x201c04a87c9128a 0x298c22d8161161a 0x253c13b82b710d6 0x2c43c82b50566) (w 0x270c0e388530282 0x284465d40e38d4e 0x150c0cb856a87e7 0x72c0a08875098b)) (q (w 0x123c439849108a2 0x214c0af88071496 0x71c071803518e6 0x1a0a299c6a71386) (w 0x63c2ff887d150a 0x31cc525853302fe 0x38c128803510f6 0x214c005800910f2))) (q (q (w 0x38e35389c3038e 0x14ce62e85a50569 0x35d40e5898d0fd1 0x21fc4f081c501ce) (w 0x21cc24880251712 0x117c6398c5d1496 0x38c3538533091e 0x1d743b78c6e8c57)) (q (w 0x50405f8521038e 0x21cc41f84b70c56 0x94228845f0922 0x31cc525887f1102) (w 0x14cc5c48b9d091e 0x18ae07186a718ba 0x21cc2a181cb162d 0x21fc33486ac8c6f)))) (q (q (q (w 0x147428f84b708a2 0x21cc2a186a70c6e 0x201c0b78141004a 0x20fc05f81c70df6) (w 0x1a9c071862b0512 0x19ea31bc49110ea 0x21ec44087210b16 0x1dcc3348663123a)) (q (w 0x24242b68add10fe 0x348c1d548538fd2 0x39c439885303f2 0x315c6d583ab8396) (w 0x7146ba802510ea 0x21e4248863713c2 0x18ac144883f0d4e 0x52450d463781c6))) (q (q (w 0x25e42cc8cdc90a7 0x2f643e4849b10fa 0x1d444f58853100e 0x315c01284ef0756) (w 0x21ac07381b71aea 0x6de4398421107e 0x150c7ca83b114a5 0xeae43a8873100e)) (q (w 0x56c4f081b70389 0x1a5443588750756 0x38c144883f04ee 0x115c2288b0d091a) (w 0x1a9c31b848b0bb6 0xb346a140e38c56 0x1140468fa4836f 0xa5418b8a28811b)))))) (q (q (q (q (q (w 0x29409082610032 0xeae0da812307da 0xfa415c82bd1ee1 0x2b8427542b987d6) (w 0x125424c884e857b 0x123421f8bf8892b 0x19b44e2443f8916 0x16660e887b88933)) (q (w 0xbb401385890c51 0x534357870b0e7e 0x3ec296815302a2 0x10cc25b84ed01ea) (w 0x383c3c5414d983e 0x9341278c9312a6 0xf3470242ed850e 0x253c12182ed0792))) (q (q (w 0xdbc1bc8e0485db 0xeae1d583e88b13 0x3eca315c1df11c1 0x20b231bcc1f096e) (w 0x1a5660f84ef16ba 0x1abe44b835b1105 0x1c2e46a81531125 0x2d1239fceb9113d)) (q (w 0x199c17349458cca 0x263630f8dfa85cf 0x270e11585fb140d 0x36c24e2c5550411) (w 0xdb43e34a1b9be6 0x9ec1e08e708f8f 0x3422514cbd70586 0x26b47154a538cd2)))) (q (q (q (w 0x3c4569c4ef14c7 0x2c5e60080a295c3 0x6c25a0c0f11211 0xecc1114b459f2e) (w 0x2d8e07e88c896c3 0x2e162518bdd1485 0x29142ff8a4d11f9 0x8046ac4bb391f2)) (q (w 0xe5413989789777 0x2f5e22d890497a3 0xc1a573c28715cd 0xa8a5eec69f15d2) (w 0x1a3c3bf42a38212 0x4e42268aa098af 0xa2c6794aa1826a 0x25e0c8809698df))) (q (q (w 0x1222094c0950251 0x81c04f4c718bb6 0x323616387b298f3 0x1fea1a1c343129d) (w 0x333641a88df03b2 0x1fd441781d70e7d 0x12444844cdd8892 0x2f6e5ed889a99e7)) (q (w 0x3be44704d099152 0x349630c88dc9a47 0x199c507837d1b31 0x273c3a487b2941f) (w 0x34ce51482f3078a 0x2b0a6a6c2870bc1 0xd1c4ea87c70486 0x38f23e3cd330d4e))))) (q (q (q (q (w 0x1f1c4eac5850b06 0x1eac1f783a88f8f 0xdcc1b68a291436 0xdce69987c713aa) (w 0x388c1558a450bc1 0x85c6d78321068e 0x1f1e34e86a70cae 0x1ec24eacd811585)) (q (w 0x286e4ea83510c8a 0x72c7ba89c11ab5 0x27541ba8d771436 0x1a8429e87c70cc2) (w 0x19864e787490d3a 0x217431d852312d9 0xfbc561463b8d4e 0x157468947c799d2))) (q (q (w 0xf641e98a090f8e 0x1f1a330c66107ae 0x160c1eb83d31412 0x8645c58ea68f8f) (w 0x33a40088dfd05a2 0x2176353800d0026 0x216c462814d11a5 0x182c1d188f9106a)) (q (w 0x1af478d8f2d0bfe 0x1244360874f0f7e 0x387c3bd876f0eea 0x17643a685691716) (w 0x27146bb82770bb6 0x160c0848e210412 0x72c18687490bd6 0x39c6d782cf056e)))) (q (q (q (w 0xb946d1834d0376 0x19843e389e305ee 0xd1c536853d06e6 0x2ae20a6c36d0d4e) (w 0x1a9c71d814d155e 0x1d4c46a414d86da 0x1e4c46389c50bd7 0x23f45578ab90212)) (q (w 0x36bc16781cb029a 0xd340dd80e71c76 0x1f1c4f182f71b46 0xd1c536853d0cc2) (w 0x6aa0a6c36d0d4e 0x2fc05b832f0d26 0x36d456683490412 0x6ae3538ab905ea))) (q (q (w 0x1a7c32b8a451add 0x66c09382088c17 0x6ec3058693065e 0x383a093c6a70692) (w 0x6ac127812705ee 0xb3c0a6824d0556 0x21746d1836d1b5e 0x19843e385830e92)) (q (w 0x243a093c6610bea 0x157441d88d901de 0x15a43bd86ef0ac2 0x27040e58373112e) (w 0x49c465853d1002 0xf5c2fa86a11aee 0x20ea0a6cd8106ea 0x39c0dd819b8362))))))) (q (q (q (q (q (q (w 0x32b473942098396 0x38343bd86ef0412 0x278c16788ff0fbe 0x368c1b68daf0396) (w 0x53409387491bca 0xdd65048e928413 0x14f45368e231ce5 0xdb44f188ff0412)) (q (w 0x5341ba87491bca 0x2c1c40e4209824e 0x8240a981491076 0x1d246f2836d112e) (w 0x49c0a6837306ea 0x5342ae88d8829b 0xbdc7db4127824e 0x8261bb8d80829b))) (q (q (w 0xa7c6df4375824e 0xab214fc6970562 0x238478a824f04fe 0xa7a1bac3750586) (w 0xdd416182330462 0x282471f42098412 0xf4c71f429f87a6 0xa7e104829e86eb)) (q (w 0x182e487855d1199 0x278c7988cc51c45 0x282471f836d053e 0x93c557429f8412) (w 0x2b3442b8f150cc3 0x38fc1b686a70c62 0x1a4e47082091412 0x6ae0dd8fa90355)))) (q (q (q (w 0xad43cd82771fa1 0x1a4c0d54697849a 0x1a5c14f8daf07e2 0x1b9c38c88cd02a6) (w 0x6ec41780e70c16 0x282471f836d0396 0x6ae1b9888b0412 0x38fc0d582d11b5d)) (q (w 0x6ae2ae82091412 0x38fc0d582cf1b5d 0x38fa0d5c2091412 0x6ee1048a091b46) (w 0x3cc214fc5ff11c1 0x6ac1a48cad1d6a 0x282471f836d0376 0x49a0d5c2090d4e))) (q (q (w 0xd2475a8321165a 0x6ee1b681ab0d4e 0x3aaa1b9c1270355 0x1a9c079865b025e) (w 0x6ec1b683f106e6 0x2b0a097cda31b5e 0x19c41bb8cbf1412 0x6ac10481270d4e)) (q (w 0x28843d54127825e 0x194c571412f84d2 0xb3c1fe41ab86e2 0x82607884ee8377) (w 0x3cfc0e2436d89fa 0x38c35443738ac2 0x375c3308de886ef 0x37240e2460b8ac2))))) (q (q (q (q (w 0x19862b081ff059e 0x1a4e03289f91e15 0x386a173c6a705cd 0x2fc45c68a6d0322) (w 0xb9c3544697878a 0x123c237848c85cf 0x1af60ff81c688df 0xd32093c12705cd)) (q (w 0x12bc27542e78686 0x7bc7178cf08687 0x72c00487cd0bce 0x4bc6fe89d68e93) (w 0xbfc3358ab50536 0x86a097c32304d2 0x2f2a3bac9531226 0x19ac1a4834f025e))) (q (q (w 0x1094639412f85fe 0x8c4687479b8946 0x217632f86a28f8f 0x15a24e2c3cd14d5) (w 0xb9c1a349d589f6 0x19946b242e78cce 0x28262e5861c93af 0x42412483790689)) (q (w 0x1dd67c787749437 0x1c92514c5831e1d 0x12f431f4ae396a2 0xe141fa4b2d8caa) (w 0x4246a74b5185b6 0x1b7633286dc971b 0x2d42051c0e50145 0xdbc5664b51840e)))) (q (q (q (w 0x29062ae8a40959b 0x35f25e5c22f1f75 0x1a9c2974bf18cce 0x2a8e5998aa28a5f) (w 0x3e42599c9cf178d 0x1a9c7c94bc78d4e 0x84e109855298e7 0x2c5a131c57b04c5)) (q (w 0x100c059455381ca 0x173e33185ce8167 0x2ff214ec22b0539 0x198c4c44b178ac2) (w 0xe9e33883a69313 0xa72349c0090d25 0x19b4512429d858a 0xe141bf800c944b))) (q (q (w 0x32fe21084f097fb 0x13b2662c1050391 0x13ec3d84b5996b2 0xf341e48dfc9a1f) (w 0x297e52f88229a27 0x2e0e4138b83105d 0xef2699cd130d3d 0x305c24543bd861e)) (q (w 0x5244094c17920a 0x30b61e98c2c9a9f 0x35461e289cf1da5 0x1fd26accf351115) (w 0x1eca6adcec31e4e 0x69c0e64d5f94da 0x80c4df41a78396 0x2c761338b1c9ac3)))))) (q (q (q (q (q (w 0x20ea6b2cf871155 0x1abc4354d7194be 0x229c1ad88fe8d5f 0x72c4df4d7d90fa) (w 0x2ec1538b2a9b03 0x350e1658d42854f 0x366630d85d90561 0x3efa5f1c65717c5)) (q (w 0xb346464d9b864e 0x14dc66c853a991b 0x393c64181ce8a77 0x93c5578ca499b3) (w 0x17a26d1ccad1c4a 0x211a6d7c5df1452 0x36c62b08c211b9a 0x36d60b9816f108d))) (q (q (w 0x15842458a37153d 0x15844518f4e953f 0x36fe0198a4a9b77 0x36ec668884713c2) (w 0xf7c31786a299a3 0x115423b822d0bbe 0x291222ac4ad05c6 0x184452185df097a)) (q (w 0xacc5e1809508aa 0x24142478429006a 0x36ec2988529153e 0x228c0ba81611b6a) (w 0x37ac66841618ac2 0x36d20b0c8a302c2 0x5840e281c71b7e 0x26441d141618ac2)))) (q (q (q (w 0x115625b82e90a42 0x1aa419b86630e41 0x21b41d1871b0d76 0x162c2c98a3a8c5f) (w 0x227c0f78add0d47 0x17fc45384a70f9a 0x3a8433188ab0a02 0x3eb4452862f05ca)) (q (w 0x177444184551152 0xad44a7889b04ee 0x211c08280310fda 0x123460384510922) (w 0xdcc0b0889d1692 0x21b407381c50282 0x18be2b081c70c16 0x2abc62e85a30bd1))) (q (q (w 0xcc423806700ca 0x7141b9860b0c5e 0x36c2317c561038e 0x202c2f381cb0e92) (w 0x1d2644f87cd03d2 0x2ae2482cf4b114d 0x1a9c1b78acd0c62 0x253c0b687988c63)) (q (w 0x2c746dc83448f33 0xaac171822d04de 0x278404a8f5f04fe 0x28ee0938561038e) (w 0x2a7e15885db0c2d 0x2c762ee82ab0c25 0x2c7415a85a10bc1 0x12845a48a9f0c22))))) (q (q (q (q (w 0x12046f844a19dfe 0xb3c1c08dac8903 0x77c671898e953f 0x49c012498f83ba) (w 0xaa40c3401d803a 0x227c0f387d48553 0x34aa0f3cf211026 0x179a3cbc5f50f2e)) (q (w 0x2822668c1cb12e2 0x3144be4a09859a 0x136431f4dad818e 0x267a26cc65714da) (w 0x346fe801310c2 0x136626c80110f66 0x267e27689b50cfd 0xe7402d828f0425))) (q (q (w 0xda441d4db1873e 0x3a343ff4db58fc6 0x134e21a84d29b73 0x1ae406982970319) (w 0x34e208873b0da6 0x33da0c6ccd11c9d 0x73214bc2c50596 0x33720e6c3c5079e)) (q (w 0x7360e581cd1cde 0x321409b89030139 0xf3c41980d71226 0x10c14b8f6f1a8a) (w 0x7344c081cb039a 0x2d42489c22b052e 0x8b44894981878a 0x2d46761882e9227)))) (q (q (q (w 0xfec1df83c119ed 0x7347b782cf1302 0x34dc09a43bf8396 0x25746498d0b0eda) (w 0x2e5c419808d0732 0x23652a80dd1b7a 0x38d43b6803f179d 0x2e5c046829719ee)) (q (w 0x73448983bf1b7a 0x264453e408d8396 0xefe25b87bc839b 0x3da21e0c6631555) (w 0x17fc47447bd8bfe 0x244e1bf83f491d3 0x4da490c35b1241 0x20224c0c13d064a))) (q (q (w 0x370444481451c92 0x26d64da86809323 0x11e16d80470139 0x2b02555cb4f0361) (w 0x14043394b4f8c9e 0x38ac59e8a7c8ce7 0x1ba435d86e70e32 0x29f452c8cbc967b)) (q (w 0x2aca52cc79d0e32 0x2272559c12707b2 0x21ca642c7f306b2 0x92c1734c5198a2) (w 0x35161668baa99a3 0x1f8a6ddc0fd1101 0x202a6dec83b0a02 0xd7c1b48807024e)))))))) (q (q (q (q (q (q (q (w 0x245e33689169b83 0x134c2b44dd786fa 0x1dbc1f583e90ad6 0x1b9c37286df0e4a) (w 0x7c3654ddb876e 0x15ac0298081015e 0x1ddc0c5851d1662 0x39c44886e10ec6)) (q (w 0x1a9c6ed867f1932 0x150c1db81490a2a 0x219c45d88d911ca 0x225c09388ab11e6) (w 0x7200fc55d103a 0x7c44080539632 0x7e40e88970286 0x12dc60e89ed1871))) (q (q (w 0x2be7198a568103 0x13b228acdc10fc1 0x1b863a789a117e6 0x2cc620f8a431fb1) (w 0x2d3c73683231dd1 0x178a6e0c0bb13a6 0x155c19945e38aea 0x1fd40f587ec8667)) (q (w 0x78c4094df18fc2 0x21d4352882e9be7 0x1d140ca841e9bf7 0x15b4302867a8e8b) (w 0x382e2488b0c9c07 0x3122707c43909a9 0x71470989610202 0x19a46834c4995fe)))) (q (q (q (w 0x385e1d288aa9a0f 0x211a6e0c2a71b81 0x29820e1c1c302b6 0x1daa530c64f0cc6) (w 0x181c7a8476b86fa 0x117c2474e1b896e 0x38be6d5889c9c47 0x2c4e5898d63083d)) (q (w 0x12226b1c1050381 0x341c2ee88a919e6 0x3bc48284290b5e 0x39ec31887ed19ba) (w 0xad4159875b05a6 0x209c44f889d049a 0x228c35385610aba 0x5046d54cf3824e))) (q (q (w 0x13f44848aeb113a 0x39c08487ed19ba 0x49c44f81af1146 0x94c4a787009c77) (w 0x129c71d89050cda 0x211c679848d0922 0x2412129c1271152 0x38ee21480351832)) (q (w 0x49c44d884704a6 0x12340488d7284a7 0x94c4138f171c76 0x49c44d884719e6) (w 0xd1c3718cca8123 0x3c5c66e425385ce 0x250a665c1270396 0x33cc49f4d738a9e))))) (q (q (q (q (w 0x226c0488127108e 0x35cc0bd4091824e 0x12f620a8dab097a 0x12dc679c1530a41) (w 0x209c08689e09ae7 0x38ee093814102a6 0x27840bf818f1d99 0xad42ed810d1e2e)) (q (w 0x49c423845b049a 0x392e1b78e7a9c93 0xb940848a1b068a 0x1b045af83a30fda) (w 0x9dc09388a30dde 0x323477989049437 0x19ac32182f71bba 0x148425784b71152))) (q (q (w 0x39244138a1b0eca 0x116c2ee889d1c76 0x220c3e688a308a2 0x93415a827f0566) (w 0x2412724c127108e 0x9cc166830914a6 0x29142404e55845a 0xbdc247848b195a)) (q (w 0x39ec171863106de 0x2d7c3f681091caa 0xb941d1871d0d7e 0xacc44187cd1146) (w 0x93415a827704fe 0x22a25afc127108e 0x12dc45584f3176e 0x39a47a889d50ad2)))) (q (q (q (w 0x39ec171889f0e92 0x24123a4c1271146 0x1d2413782cd1c4a 0x1f3450d877b16be) (w 0xad413f82b31106 0x39240938847049a 0x39a44f788a88e93 0x227c73d893f09fa)) (q (w 0x28ec0fa82cd0fda 0x2d1c4f0842102fe 0x15840868f171692 0x93415982b51146) (w 0x27be093889d108e 0x209c50d87650e91 0x220c3e6889d13de 0x211c12682b3056a))) (q (q (w 0x12023a4ce49024e 0x2d7c482834f0aee 0x292c41384290066 0xacc3a48161161a) (w 0x39240938847049a 0x50471d8e2e8903 0x211c24081271146 0x211a240c1271106)) (q (w 0x226c04884811602 0x1bd43ff4091824e 0x357a240c8391192 0x3c5c2f345779362) (w 0x23023a4c1270396 0x15e446788ef1bf2 0x13ec27548c18afa 0x23ec60688de93df)))))) (q (q (q (q (q (w 0x2bac4714a1b918a 0x382441d4a3b9072 0x232c48088d91002 0x20040eb883a96bf) (w 0x18ae31588369abf 0x9345e18a0f0019 0x9bc6b38fa6941f 0x2c043338a0f04e6)) (q (w 0x68a507c24d0566 0x94a047c095011e 0xdc41a382f70642 0x934333800b141e) (w 0x94e333824d0ed6 0x32a23b5c00b198d 0x13840944a0f86de 0x2644a680df026e))) (q (q (w 0x4de5e780710542 0x1442184c66b0611 0x2ef401b80df084e 0x4dc00682490082) (w 0x3c5c7b78d25141e 0x49c0e58749007e 0x229a020c10904a6 0x4de44f87cd1576)) (q (w 0x9261a683090689 0x4ba020c0411995 0x2b2475080c70186 0x310a184c2ff0cd6) (w 0x2fc48d442788be 0x247a447498186 0x9ac1d38254941f 0x19146874ac9805a)))) (q (q (q (w 0x1dae084876a977b 0x3272621c15d0381 0x2ffa64ecc331bfa 0x3b7c46f4cc7893e) (w 0x37e614289f89997 0xfea704c7630a35 0x5b43bf4a039406 0x38ee50f86a89c5f)) (q (w 0x15b2027c04f0d31 0x21409146999afe 0x287c27d89009c93 0x3a67d780e89cab) (w 0x25c41fc89c10261 0x315c5d9413183fa 0x280463782871a02 0xec409888a903ea))) (q (q (w 0x2abc5658c0698af 0x25841b9877f1ade 0x31bc5004c5798ae 0x251a637c3b11e06) (w 0x2e742528b1d0bba 0x17fc47c8eff1692 0x351c0198031056a 0x71c05f8c6f0efe)) (q (w 0x23c473781c51152 0x3a024a3c8fd0762 0x26a417182570bfe 0x434018887f1786) (w 0x23bc43180171a8e 0x1f7447e82c107c2 0xdcc3bf401781ce 0xed41d981c7002e))))) (q (q (q (q (w 0x1dfa00bc02b112a 0x436634816d1a72 0x17642ed8613168d 0x322c018866f056a) (w 0x71c1b981270efe 0x284c535869d0702 0xfe41fd89c104de 0x5c45481270d52)) (q (w 0x1ffc4a383b1021a 0x1684354401798ae 0x2abc0e28a47148a 0x142448f4017802e) (w 0x2e744808369021b 0xac47185ff11f2 0x95e62b87ff11fa 0x191452583f31dfd))) (q (q (w 0x2b741af892d0842 0x2e740788d7f1202 0x126c2ff88f9143e 0x7e443f87dd11c6) (w 0x22a409386a903fe 0x315c3ff801704ae 0x5e01588fd0762 0x23f42ff8b5b11f1)) (q (w 0xfce27d88c884af 0x1aa424785dd0c25 0x10a4128868f142a 0x243c46b46139a82) (w 0x504634891b112a 0x3f42968b19095e 0x1bbc3a78e3b128f 0xfcc2b6877b0ede)))) (q (q (q (w 0xac1d8825710fe 0x17fc47c8b9d1202 0x95c43f4c5791fa 0x1ebc377874f128e) (w 0x132427d87a90f6e 0x1234212841f1192 0x124c30287dd122a 0x315c248849b092e)) (q (w 0xac1d888f11172 0x17fc47c8b9d1202 0x5c41c88e311fa 0xc1c34b8d2e802f) (w 0x95e09382871a6a 0x7d44b08dcd01d1 0xacc60c820e81d3 0x311c6948b90841f))) (q (q (w 0x123a142c285001e 0x291c033894f1596 0xfac4544285850a 0x1dfc6528e788993) (w 0xa1614286979a6e 0x23e248ac35f0671 0x4442b085ff0c26 0x2e462ff88f8928f)) (q (w 0x251e4a38aaf0efd 0x251e4a380310225 0x193635383830c99 0xa1c6858ae90d15) (w 0xb442644c578d4e 0x36ac46b44c9856e 0x31be47881410292 0xa4c028806d08a5))))))) (q (q (q (q (q (w 0x27ac0c583a10a3e 0x822036c6df0e32 0xe0c19742098a02 0x114e1438ae88527) (w 0x23f24e2c3c91389 0x71a680c8f90bfe 0x2d8c0d84947928e 0x29ac734856a96c7)) (q (w 0x349c1ca826d0922 0x1ddc15982b104fe 0x1c5c39284c911c6 0x111a1cac3a10e3a) (w 0x2172694c3b111e2 0x18442518a430e9a 0xb341638a6b11e2 0xd1c490887e90bb))) (q (q (w 0x85c32283210d4e 0x24041558d6d091a 0x2a1c5ba81471766 0x22a44788b670e9a) (w 0xb341638a6b05a2 0x280442e85ed0643 0xec469482d11152 0x21fa1cac399072a)) (q (w 0x37414949219c4a 0xd6448087ff0cb6 0x2ccc30d429386b6 0x368a5bbcb77150f) (w 0x1ffc43f8b7b06de 0x2482694c0ef01fa 0xfb417283510526 0x1b9438c87250746)))) (q (q (q (w 0x23e469481b10dce 0x158441c88c90bfe 0x328c1d88a01002e 0x22a41ca88fd0732) (w 0xe541718a6b0527 0x65c7064921856e 0x2ee446b88e30a7a 0x328c50080171506)) (q (w 0xadc1ca88fd0732 0x114416287dd1152 0x248415282990bca 0xad42ec86a0832f) (w 0x313c2d684250e9a 0x5c35385ff11f2 0x23c465183b11402 0xadc1ca88fd0732))) (q (q (w 0x65c13382731152 0x2d8c0988838832f 0x1dec1af86ef0ffe 0x24041f98abb125a) (w 0x21fc34f86450cb6 0xb0c53583d3024e 0xe5447e849b0592 0x4c60cb83e119c6)) (q (w 0x20e42b080170741 0x1bbc093887f16c6 0x14f4706877b0d82 0xe5447e88e30262) (w 0x4c60cb83e119c6 0x65e1be86670691 0x2322490c3951a01 0x93c4904a8385aa))))) (q (q (q (q (w 0x4c458c887f0566 0x4ae1bc812a9a03 0x22a467182d1199d 0x22540a98faa999f) (w 0x50414c82a1075a 0x54c67a88949a53 0x34a6694855d11ae 0x1ffc43f812b1959)) (q (w 0x4ae07380ef01fa 0x206c44a83c718d1 0x34e60a0814502a6 0x225471dcae714d5) (w 0x157446b81531a72 0xd6c4d34d299a52 0x315c43f82391202 0x1a5c3078bc7129e))) (q (q (w 0x35bc47882871a9a 0x22a415b88c911c6 0x337c1668a6b05a2 0x291447c85ff11fa) (w 0xe5413b8bb28c1f 0x23f4694860f112a 0x23e4471898f0bfe 0xa1c1ca88948c1f)) (q (w 0x183c34bc2b104ee 0x17fc47e88e3131e 0xa4a307cd2911f2 0xd4430487dd07ee) (w 0xb544d78aeb1576 0x91c1278a6b10fe 0x183c13f812b0472 0x1b943b7839511fa)))) (q (w 0x1b9c38c83a10762 0x238c4c788c91a02 0x9dc6948287112a 0x2512149c2b10566) (w 0x35fc27d89010706 0x9a789e6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1825580289944514897476308764278790),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,1090003066118094909),(14,1523798),(15,708176664100139236426242064415),(18,1491030),(19,103375185313602399407587400),(21,133055806062625),(23,69521204522110359302250644),(28,14832787611),(29,117570471193471488694116358),(30,45199106531676837930013731261190864902),(32,12282028065),(35,64080743203950447631270033),(39,9187505475537887125664),(41,10552375309931271938074),(46,19109721485375914416294164928141738016),(48,544755279439118145865691332752),(49,111611974123661),(54,8457992613195251348008216243159057),(62,11843327642267988451354),(63,57128423450335020332531856),(64,284754017687192385712879280150),(67,188022327369750),(68,401447),(69,26106183779),(70,842260001467932702),(71,63173310847859545213141137),(72,100615112966208),(75,8154397715624180719752),(81,16712081624),(82,708186330525489717430808944659),(84,16376537181),(85,1080985971192316048),(87,68916999808164484594475158),(88,282270278373146871828672757766),(89,2028471242300489109506482273075206),(93,136905506914492),(100,1108001519159402643),(103,1121528809910419486),(104,19647258443769736931442730),(105,14262188209865131906935425040910566144882255701114243992715282),(109,7121258451406152687760),(113,135801901146166),(114,16712081601),(116,8929224018214410985586),(117,11806461196059701379097),(121,136903694672053),(124,61479228978961837655872615892151238690),(131,614092615507828886501460099206),(134,36574175444388092634726425),(136,100066162573463),(138,14698545350),(142,58654213782778251633642296189116481565),(146,1107989424464371878),(147,1581239),(148,66498631664601462463430801),(149,73148535257128932791803927),(151,1094477526070411414),(152,73146542747529954183086106),(153,14564114486),(155,106394327428013047157358624),(163,136905372827849),(166,8966122023157207605398),(170,122407096840672632358789126),(171,96721149956649937485103136),(172,11806461178465904492561),(176,120409409445952),(181,1089993170312716445),(189,837756402579759239),(195,136905507004598),(198,92919336927265),(202,14698619081),(203,1121496924475826326),(205,86447346399141259898994710),(211,544751652661596248284513599521),(212,8117346603139205382289),(213,9187573055923462529205),(219,16174620807),(221,106115221422225),(225,4503170349348655976490071806230592),(230,12802558334100885135386),(231,86871888756769),(243,105563586428961),(246,83572547919905),(260,12618117929805699014681),(263,1085458780467200152),(265,3689583026114675408906),(267,15839207605),(268,91819019944070),(269,94018043199622),(270,98416089710726),(271,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(283,23757373539),(287,1751929944545746950),(288,1324114368224616454),(290,10738720922),(292,56221839838157080735432850),(297,16711606407),(298,1035927981128999046),(299,8929242051306698793118),(305,277330306866150144393750085666),(316,163830185680906),(320,8412557569709195894923),(322,1089993168164937842),(328,34760233285631685872205855),(329,1089993717182251039),(331,810745250310135838),(334,779210706667053190),(335,16106971232),(337,824242854582894678),(339,136905506914477),(340,136905507004597),(343,130872492159033435205402646),(348,7870367244415686452791706793541649),(349,123616834470152191827386402),(350,465522895143708307142464802077541291606022),(351,120958897037493),(362,8929228533905780056151),(367,132504641413265),(371,1121499123901980838),(374,131953946189936),(375,11289920813158069854226),(376,11289920815357093109778),(381,133606770196510),(385,950361788171845811),(386,1089973376620331187),(387,8929070911221921120426),(388,1094498968896233655),(389,87971601784967),(394,113652751966364216383438932),(400,4908939882516937845459567931965472),(405,1094497319091937461),(406,16174768301),(409,133604958503069),(416,9150670557827808288944),(417,1540347076943732806),(430,122060488810650),(432,11806208973589042167833),(438,12618009843414642122777),(441,10738720915),(442,869298643475431520),(443,122058005798966),(456,999901932352168093),(458,73148903930771389005692954),(466,136905506963638),(467,8486502173637977514081),(469,239478555724302879372056982676053456799775627191435274),(476,100066162573335),(478,247606446115877201146695401500),(479,36574286205931623916429337),(480,75264635376625302669820104),(481,704545),(498,12617998514),(499,9003105606939358675099),(505,1089937637928345689),(518,16174882992),(519,1085497268072161425),(520,14794739153262386675778),(529,124807925784691),(531,1933451),(542,125359024062618),(543,1026942775663993040),(545,1121529913046130869),(547,132506453508272),(548,864778000075071521),(553,16443203765),(554,284753715308100463677694885914),(561,13557440685),(566,132506319429805),(567,14899847366),(568,9187586552975496487082),(569,136904768413877),(572,53199082463666751790989448),(573,129754922918058),(574,2015391),(575,1085492868750647441),(576,86447125038229973073666074),(586,117269494288329120636485649),(588,127005875388566),(590,1414224301640867890),(592,1112521614615429279),(596,72845344589573134576918664),(597,1441254689458290720),(602,16175038581),(605,7674750854956036858001),(606,73450656243291762784977031),(610,29319808793404826892607514),(612,96722994878766834025725984),(613,9187573055373639614641),(615,9076888057641853968553),(617,25942769225122153660669548427196984680334556897306),(618,16617236399593237087901235419493253126),(620,4990074470274292881924202700308648),(642,1441965),(645,1121531562716274869),(650,702645112874147868),(662,12617969311018801094687),(663,1094498969231777973),(665,1112498521582682246),(666,65289705903524282327285908),(668,15503646896),(669,8929224051202779725970),(674,15906463920),(675,869291496448450713),(679,1026942225773822109),(681,136905372762316),(695,1085473625686319257),(697,9150670550679036493991),(699,120958292951208),(708,8855270421928506237040),(716,11806208973589243486237),(717,14698463371),(718,128106460790951),(723,4990044759108075033841701747089430),(729,16174735529),(730,2454431560583041301546289728946210),(731,11806208971389213605905),(733,133057082081450),(734,13282160193960348811304),(742,58035339135440830948491297),(743,9187573047673971089560),(744,1080992019110232232),(745,1117020816129196200),(746,136355549880520),(753,1108019114499334291),(755,105563720646689),(757,39881261723601134788936035002602487830),(760,75264524538501884481355806),(763,112713499254954),(766,13758734493),(768,26106265702),(771,859166961513258265664530341919),(773,12282224791),(774,846849518089044367295929557064),(775,1089997568627064863),(777,15503966343),(780,1031429878388105249),(787,13651113095329869389874),(789,1080950779504238625),(790,9150404801458388541468),(791,105563854987328),(792,1004403334365520010),(793,564568062428483462197262221462),(795,34760011924706101771714630),(797,1099011914909606109),(798,74357941011888489446670504),(803,13872496542212319518776),(805,132506654679185),(806,75264192587204191636070553),(816,106113543577739),(825,1020135437826175645975857856537),(830,1860004240370647062),(831,86446239720617418101612566),(832,12618117929806504124441),(833,1085492868549247164),(835,9002839869819446337684),(839,15503540359),(840,1417361),(841,122058072875147),(842,846816880043695580120248672326),(843,8929309595950293188634),(844,871582933277318060691430178848),(849,4464575984432851640345),(850,26296202859679909463449626),(853,14351864145614343323654),(854,126458737016966),(855,9150449853955188408377),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,3449143),(862,999905230819868817),(863,3514655),(864,3547451),(865,119861331779739),(867,6752197464743610499168),(868,12765583798204147130397),(869,19948530483311984024567814),(870,3481873),(871,3579078226246335963158),(875,3449113),(876,3514649),(877,3547417),(878,136904701427881),(879,3416349),(880,1022573837773095336522956595222),(881,9187586568370941001880),(882,3383583),(886,1116998272918749241),(887,3547423),(888,14499591230488700059682),(889,134156593627341),(890,10551929459065653248025),(891,14499591248083033849922),(892,26576027750),(893,6715331001493094449206),(894,1751956332824813574),(896,74357866968201516813566098),(898,3350827),(899,3186995),(900,98967590600790),(901,8855419042361449373723),(902,1116992773347090489),(904,29319845686869884500394006),(906,3547447),(907,3383611),(908,3416379),(911,16175087835),(912,1116998272919207993),(913,80273610948675),(918,3547457),(919,3187043),(920,1072112597870639041122626953241),(921,26307592294),(922,14647165200672710262850),(923,27112898662),(924,14942313105852063088706),(925,15052993570294320398402),(926,1974445),(927,864774695634083871),(928,3318087),(929,3689727158897085054986),(930,125359024185548),(931,13356056711),(932,14698078355),(933,8855279415932480438384),(934,125359158263965),(935,3383639),(937,284755528881373903497283764246),(939,3514711),(941,12282306705),(942,3383643),(943,2842911),(945,3514715),(949,9076888057641786613895),(950,711649014735487006),(954,8965964399369407094918),(955,3514721),(956,3252579),(958,74962256289212361784475745),(959,1089951383434608754),(961,1107986124989841558),(962,3481959),(963,12986944724889504055321),(965,1080944184179867760),(966,27381334118),(967,702641815480746012),(968,1116972981198831736),(969,136355548889177),(970,3579060201952221806617),(971,136905506767021),(972,896319140855505034),(973,135805861159113),(974,3416435),(975,3449203),(980,7626485626920758319577906935300162),(981,1026919682631098536),(982,1292566082363998234),(984,36574286124867380446691360),(985,1026919683100868776),(988,11806208973589243494429),(989,132505983885488),(990,1035907086716248113),(991,3383667),(995,1089973926376087722),(1000,12953542829),(1003,132506990280849),(1011,684627416971264024),(1026,15532703502249109282872),(1040,86441553801710807428620317),(1055,819735405792378934),(1057,837768498281513018),(1059,864771402066083904),(1061,9150670554529273585864),(1062,1121531561642467481),(1063,14315123807345938333762),(1065,12765583798203610259485),(1067,80273610948704),(1068,125903880405126),(1070,73148904358684281166602354),(1072,1108019114164265138),(1074,106114483200145),(1076,119861331779735),(1080,16309035195),(1091,102262702284858),(1096,8681480432176133911903036615426074),(1120,203425893269605),(1140,15436914801),(1142,1080980472493310064),(1153,125359158403281),(1154,131956831944768),(1155,2629919),(1156,284755528844462396549617623062),(1157,1117019159009239136),(1158,1117024659184681049),(1159,10551947470165694996502),(1160,5801383230797183359292692140400662),(1161,7121289988699447361689),(1162,11437526291493953937430),(1163,1040432681274515591),(1164,1292568830941724704),(1165,14698561690),(1166,3449209),(1167,36574175444400737622622240),(1168,73148498102401767395557402),(1169,837722313356206107),(1170,1121518917258748057),(1171,133606233923782),(1172,26599578134303431016497166),(1173,136351924822074),(1174,36574286124865180886564896),(1175,1121529913046417620),(1176,8486484160886587252763),(1177,2892063),(1178,3088695),(1179,1679530),(1180,2892091),(1181,8855473062466563088465),(1182,8855148803293056737310),(1183,16309272759),(1184,594245071879327059109264850984),(1185,14765744338),(1186,1121528813870317752),(1187,4908892824473175418162417962467441),(1188,119861331779730),(1189,999920078253801619),(1190,125358554357905),(1191,1532070),(1192,29319808829440772280672285),(1193,1094478076094898346),(1194,8855419025868775497821),(1195,86441553801713007995387935),(1196,708131022280062442320593084447),(1197,8855301932278463569979),(1198,94018847850526),(1199,1855585855176376352),(1200,999887088878035079),(1201,12987016787981636935697),(1202,10551947470165694996494),(1203,86871082803233),(1204,106393515631670464040673360),(1205,11437526296992653131814),(1206,9076897096180008960212),(1207,10551974489564368805902),(1208,106114214789273),(1209,16375980203),(1210,2629947),(1211,564566551271195428713596698780),(1212,16175136976),(1213,127558852821175),(1214,136905506832562),(1215,16175087818),(1216,7969808679346279465096),(1217,103914385440826),(1218,102816283861146),(1219,16175087803),(1220,1121529913448865973),(1221,2892097),(1222,1117025211356913779),(1223,1089933788496273439),(1224,8043618172539943247899),(1225,2580767),(1226,7674638256168789745799),(1227,819690869933482013),(1228,120959232483488),(1229,127005875372202),(1230,29319845722916825407553568),(1231,4422025854442032297668523654897686),(1232,3383607),(1233,36574286084320138514333728),(1234,57491443520133415535762473393254907910),(1235,599235825317966810723992150103),(1236,19647073926779507122053142),(1237,74355800923858063028699251),(1238,2810167),(1239,16926990787607296603275286),(1240,1876188),(1241,3449175),(1242,10588976081698453446681),(1243,26599578080260235488083990),(1244,3088727),(1245,122608097271964),(1246,819742004003135622),(1247,106114483224733),(1248,12953428128),(1249,1117025214175510701),(1250,1089975026223218802),(1251,125359158419656),(1252,136351656386614),(1253,131956831862838),(1254,846779546699489453),(1255,1876156),(1256,986376289995923603),(1257,136905506881720),(1258,12987052816778924843040),(1259,136904701657257),(1260,135256239546546),(1261,9150566911255912357917),(1262,999901932284985483),(1263,1441245343609454624),(1264,10671571094),(1265,132504104698040),(1266,2580791),(1267,136905506963634),(1268,133606502359210),(1269,3416411),(1270,2842967),(1271,12618117935304398225478),(1272,12765664863547799822362),(1273,136905507012824),(1274,132504104575136),(1275,26599578080260235488075790),(1276,15503646890),(1277,8486484121853924925523),(1278,55917283778202527154577440),(1279,8486340029205837258813),(1280,8929061886975671803965),(1281,8412584595155787710617),(1282,135255299866738),(1283,9150670557827942449320),(1284,136905372598441),(1285,846779546565255338),(1286,981871590654828571),(1287,126456388042891),(1288,131955691233424),(1289,74660209112577916204744856),(1290,127008492880007),(1291,2332704912893443004169322554933270),(1292,3039543),(1293,12987624847049795174432),(1294,14898831431),(1295,135797337276502),(1296,102816753819802),(1297,103916399558752),(1298,571983612040409045366091284506),(1299,7121280982050149761170),(1300,130304208887976),(1301,4888645089583699638254480300376096),(1302,13872496542762679066649),(1303,136355347628144),(1304,135797739929686),(1305,12618469225971206258775),(1306,135797740027990),(1307,122059750563975),(1308,986375739971518560),(1309,599210735790252840459176198166),(1310,126456052400279),(1311,1108012513067081799),(1312,133055605334155),(1313,132506453704913),(1314,16242229475),(1315,15167873163),(1316,9150310227517561577527),(1317,1794246),(1318,16175087786),(1319,352295),(1320,122059348115591),(1321,133606233923750),(1322,1532080),(1323,564568062428483457798947152022),(1324,1032508487927246966222481711130),(1325,34758831188952601950732314),(1326,16376537308),(1327,7084369466306188484638),(1328,9187573048775966032056),(1329,12654984380961251581974),(1330,13651108582383788974135),(1331,1108012517094146217),(1332,8412715217139449544904),(1333,1089970077414260850),(1334,14765433011),(1335,15839494325),(1336,1941677),(1337,12684992682),(1338,1548461),(1339,1392809),(1340,8523422681736376803474),(1341,11141341323),(1342,11585073225236054728730),(1343,1062974868466008232),(1344,9187573048774825017497),(1345,1089993717517795417),(1346,132506050961543),(1347,1085497265991680176),(1348,16376365229),(1349,1693488158186602552),(1350,135800424751254),(1351,1359921),(1352,1112477079562297479),(1353,1693481561116835896),(1354,134155184119995),(1355,9150404794861318774800),(1356,1396207697464320022),(1357,65288783368158364753363089),(1358,126457394577523),(1359,136902151151761),(1360,564567458592767445992035500180),(1361,9150670557827942711496),(1362,7084401006900703273116),(1363,1026942225236975816),(1364,13872496542762007986201),(1365,27808651527870649867649046),(1366,9187586552975899041952),(1367,1360011),(1368,106115020226720),(1369,9150454354254805311640),(1370,1094477526070542490),(1371,15839469781),(1372,9076626847211648532614),(1373,12987016787981636993041),(1374,596758433233301074223644999712),(1375,8929264565456209174663),(1376,1121531563521802409),(1377,68916999794653686249390248),(1378,1121531562716495929),(1379,10551929440923711389721),(1380,8486502164842085818465),(1381,133056142303399),(1382,1107986125795041427),(1383,27808651491856696322809878),(1384,1292566082363932698),(1385,284752808613717738307371589654),(1386,16926990841650492131688462),(1387,596758430023418982762189094944),(1388,1121528813870252208),(1389,1544788004408262688),(1390,29319698144468883111936022),(1391,869297543963713689),(1392,284752808613717738307371589657),(1393,1445703864736694294),(1394,7626978365443625745080110658355225),(1395,1532073),(1396,134702725243050),(1397,29319698112917294823981078),(1398,29319698112917294823981070),(1399,10551803340134145040406),(1400,981886983818403975),(1401,299610809352780439751368302624),(1402,29319845736440270149648410),(1403,35063091961364546388115530),(1404,106114483224721),(1405,15168397517),(1406,1851597),(1407,999886538719543441),(1408,12550856839),(1409,1544765462205054998),(1410,16926990841650492131721238),(1411,106115221414045),(1412,26599578080272879938953242),(1413,1392689),(1414,1794256),(1415,1107986124989735047),(1416,16712098014),(1417,1094501718346637516),(1418,132505916514461),(1419,13959946379),(1420,10551929453568162258970),(1421,289712427268365160154757873716),(1422,74659692698329341190611115),(1423,4503237210804313755287719671758870),(1424,824256599484973113),(1425,9187586561773535568039),(1426,206716307021912),(1427,135255434215559),(1428,1121530463808970968),(1429,136905507045596),(1430,1108019113694503090),(1431,1121529911972389045),(1432,9187564041576107311280),(1433,129756399468732),(1434,11437373169657520209951),(1435,1697892797673570336),(1436,36573843362462369485094944),(1437,16175087691),(1438,710635919714376543991970873366),(1439,124809469542571),(1440,284755528844462396551161184281),(1441,1080981022114889872),(1442,26297162157915841098891286),(1443,13960298655),(1444,13557612703),(1445,1950094376806318112),(1446,299616249518986732073845473305),(1447,1121531563454693545),(1448,711654513232322590),(1449,284744042757759830836367278102),(1450,134155184070813),(1451,12618009843415447429145),(1452,4462429720892452689616495507144726),(1453,15503966391),(1454,981884780364947479),(1455,846825949201222218305642627160),(1456,1000285777286429109445917474850),(1457,86447124840018257652211738),(1458,1121531561642492021),(1459,16175038645),(1460,100065758928919),(1461,9150427321111833264248),(1462,136901748498525),(1463,106114684551325),(1464,1085473625686147217),(1465,1085473623807074449),(1466,132506990485703),(1467,132506990379184),(1468,1099008064873668765),(1469,1040432129505370247),(1470,247616118703174372530829410332),(1471,27112816739),(1472,132506319544525),(1473,3894613869526935537662992150954014),(1474,132506453762257),(1475,1819510327235371014),(1476,16309346526),(1477,74962477695182193261084838),(1478,824242854582894622),(1479,1089975025887764626),(1480,133056342933617),(1481,29319808829438023770046493),(1482,1108019114164052149),(1483,103366643654795),(1484,8929224051753676865738),(1485,1094477526137757862),(1486,16711999710),(1487,1117025214578606253),(1488,16175087821),(1489,136904701657289),(1490,1121521666105114777),(1491,1121502421899804825),(1492,14765605037),(1493,132506654736553),(1494,869296444452053046),(1495,136355683721389),(1496,134155184070837),(1497,133056343392370),(1498,3579060207452397232153),(1499,1121529912375042229),(1500,14765367453),(1501,65289410557456870878118033),(1502,74051171000361621890990112),(1503,960671696029296940649682370594),(1504,792336940066679315466660741152),(1505,1417382),(1506,842259452384034902),(1507,564568062428483457799081492630),(1508,1121530462130856089),(1509,9187564038826791084185),(1510,1121529911972421813),(1511,6494033124652764766344),(1512,16174940329),(1513,68916815309192502525001821),(1514,9187573055922724569288),(1515,14899962057),(1516,87421711761553),(1517,103371201222221288081719318),(1518,8929215026960088350890),(1519,1099008066753077457),(1520,477896845173195353846318374943),(1521,133605428207773),(1522,921139227927472577094020137042),(1523,16376144045),(1524,1121523315305160857),(1525,711654509541597217),(1526,121510666248348),(1527,8043645193034236928064),(1528,9187564043223428407462),(1529,93696068076206599713513494),(1530,10551929453568162258958),(1531,106115221397649),(1532,1026942225639629000),(1533,1103507265045233832),(1534,8412584594056007590023),(1535,14899871949),(1536,132506453745868),(1537,16644776141),(1538,999910728445190283),(1539,108862389870731),(1540,869298093987979421),(1541,111061010317451),(1542,12987052816778589241376),(1543,127008492830855),(1544,9076843046385531363497),(1545,1670883296013762582),(1546,2015451),(1547,1067478470912278730),(1548,16174596241),(1549,63169953139549035506647062),(1550,12618090910408166268950),(1551,12618090910408166268998),(1552,8191178615430451536019),(1553,34760011924705551143452694),(1554,27808651491857247890653210),(1555,1121531561642492085),(1556,136903963148469),(1557,16926990841650492131713038),(1558,133605428306101),(1559,133606502006965),(1560,2332704912893443004169322554933273),(1561,1026919682631073959),(1562,1121523315305357481),(1563,16711925943),(1564,12765561280206010277917),(1565,9187482970183999873193),(1566,12654903332112488210463),(1567,116009685147786),(1568,57128644878783260614418486),(1569,8191075032089131925643),(1570,981886983952621703),(1571,12550815898),(1572,8892330530616881914001),(1573,133606166577322),(1574,12953370769),(1575,1108013067185963177),(1576,8043618185727237677083),(1577,1026942775395508422),(1578,819684821210210321),(1580,4464548965583463874585),(1581,1324114368224616471),(1582,126456052400262),(1583,12617883741),(1584,102816485294234),(1585,126456052146310),(1586,819754099772031030),(1587,1108019114164297941),(1588,12617998490),(1589,13960323270),(1590,132505178554555),(1591,1089933785946103835),(1592,130306088157355),(1593,68916999808164484594614422),(1594,29319845736440270149992480),(1595,27506309415048039130251290),(1596,62871263855890825760309384),(1597,819741997224173593),(1598,869291496448458905),(1599,106114214731921),(1600,106115020095641),(1601,106115020071065),(1602,8043645190834743615543),(1603,869295895300268189),(1604,9187564038827596390553),(1605,896316391606640786),(1606,1085492866602918065),(1607,869295894964723857),(1608,127005405561001),(1609,103366643761299),(1610,1121528813870252205),(1611,9150693078025170075814),(1612,10551947455322220896270),(1613,711654512695975969),(1614,616568497394396776992341328040),(1615,41377211416037469320923458104017076246),(1616,1089973926375932043),(1617,19647258443765338347929626),(1618,98416425255046),(1619,68916963058805820916039834),(1620,55617266144289887205113992),(1621,869294794446397585),(1622,127005942538390),(1623,9799024774),(1624,981899625248800784),(1625,8043645190835213647905),(1626,11806208973588706598929),(1627,8117382631936224346265),(1628,120407261962379),(1629,1098998170074448028),(1630,111829918476942290041921591),(1631,1540340479806816278),(1632,6493974576207536152712),(1633,11437499272096421175334),(1634,999886538786676871),(1635,16175055053),(1636,133603213631661),(1637,1035911484024758359),(1638,1035914785915191329),(1639,8929021331488140566592),(1640,9187518983037966016681),(1641,136905506529437),(1642,100065759912075),(1643,65288783476248604570755222),(1644,869294244489199649),(1645,73752703046042770454798419),(1646,105563720712225),(1647,16175087789),(1648,26296202859679909463449614),(1649,1089968424253653008),(1650,14966013982),(1651,1026926829993599111),(1652,1026919682899542184),(1653,56826413369869945917194270),(1654,1080990366487117992),(1655,15839232093),(1656,10738720918),(1657,12765556771658043711519),(1658,12550799533),(1659,810742502202261534),(1660,1108012517094113351),(1661,981890282486972449),(1662,864790096045736000),(1663,999901932284985491),(1665,58035339139943329654644769),(1666,702640713217089569),(1667,133606166544550),(1668,103372086783072747649499158),(1669,102816753819818),(1670,12416532649),(1671,36574286124867380379582496),(1672,121510666330258),(1673,124807254859944),(1674,136355616964781),(1675,15168135341),(1676,1851565),(1677,12550774938),(1678,716157561896435770),(1679,36574175471427282584936465),(1680,837755298839748666),(1681,131951596798041),(1682,125906967576609),(1683,16175136944),(1684,1089993713020821531),(1685,136905507045564),(1686,869297544769216672),(1687,106115422920864),(1688,846779546430947477),(1689,1099003118413635752),(1690,15168258235),(1691,12550594695),(1693,12550873257),(1694,1121502421899878560),(1695,9003105605289889988779),(1696,15503589511),(1697,11342585991),(1698,16175128745),(1699,11812397191),(1700,1117025764334076083),(1701,1085466478122352670),(1702,15839543483),(1703,702614324535320603),(1704,869297544500707496),(1705,15906218150),(1706,1515689),(1707,8892141388778314014750),(1708,864793393237540897),(1709,711654513232322591),(1710,136905372786861),(1711,9150296712871999447073),(1712,106114483200153),(1713,8191075032088930623623),(1714,1116998271308333089),(1715,136905507012792),(1716,8117274542246028476477),(1717,1121523865061089449),(1718,16376537276),(1719,1851531),(1720,9150449851754554531870),(1721,104576326557677776622018591),(1722,716156463526002742),(1723,16644243545),(1724,999886538719502471),(1725,12987016787981636984849),(1726,9150666030035837517881),(1727,1089954680358510679),(1728,106114483200033),(1729,7121253957702868254750),(1730,74357866968202067710476454),(1731,58337459954917691727519774),(1732,1441931),(1733,9187586567820849619097),(1734,8892199937224012447774),(1735,9187347845151808798750),(1736,127004197142558),(1737,34760233285634986286137366),(1738,1908905),(1739,1121529913046352050),(1740,132506386563248),(1741,14765465781),(1742,7121262966551994310710),(1743,1103507266723184821),(1744,29319845686888028321480733),(1745,127005942538374),(1746,614088687900872197106937569428),(1747,14564303000),(1748,999890937235890311),(1749,15302615194),(1750,136905506381971),(1751,124258371403944),(1752,777456570030584208179836887080),(1753,1121496924677357718),(1754,9150296712868308394014),(1755,113643491624268673533354039),(1756,55314960956459177848225816),(1757,9150404781668655423511),(1758,9150296712869919252510),(1759,14698078343),(1760,1121531563454726360),(1761,9187573055373639614631),(1762,549708248927542820059138899994),(1763,7084252339176946802713),(1764,11812429963),(1765,74960116241692341310070841),(1766,999887088878067851),(1767,810742502202245148),(1768,103915124400186),(1769,7121294487350735519774),(1770,11879686237),(1771,1121523313090437255),(1772,75263491412736369298186390),(1773,390660774542806199975480254115423709274138),(1774,125356406571176),(1775,125357279051953),(1776,6936818031716730069126),(1777,828762948696793223),(1778,1116991675178483832),(1779,842273745968119942),(1780,15436857483),(1781,125359023669387),(1782,12618554794364461842454),(1783,12618662937380367564822),(1784,864776900562919448),(1785,702614322790277145),(1786,1085495068780265643),(1787,1121528813870252237),(1788,127006143864971),(1789,450657930411919904025178538010),(1790,124806650757288),(1791,8412557571359201657000),(1792,1103514962096447634),(1793,931037299479353080019339903008),(1794,1080962878159519856),(1795,65893947393870761792094364),(1796,1932094823784398922),(1797,1794129),(1798,12987016787981905428497),(1799,136128400686889749762659555718424179056646),(1800,1099011913835569335),(1801,16174629009),(1802,609135415000036175628993880199),(1803,8966135538903958880320),(1804,111829881506892948957519927),(1805,299616249518986732075724759071),(1806,1121531561172869304),(1807,114362766925959),(1808,12282314887),(1809,14899789963),(1810,127005942538418),(1811,69823878640316744065187990),(1812,126454441320478),(1813,11437499272096421175318),(1814,1121521114201645228),(1815,73146911885126194607210610),(1816,810742502202212376),(1817,1004403333560213654),(1818,103366643785875),(1819,539769061058762446553242501160),(1820,73753441132048326315131060),(1821,1089973926241861746),(1822,134156257861819),(1823,98967590600800),(1824,11811512359),(1825,16175112385),(1826,47153494062834282639663137),(1827,702645114417979425),(1828,5679292590952196048860084468629521),(1829,68915597837597185557201049),(1830,837756402310529047),(1831,86871620321313),(1832,93698687838172068329078806),(1833,1035926881885814886),(1834,74962514597613210182623321),(1835,837769590141607959),(1836,9113786049380443480087),(1837,11437373169657520111647),(1838,8539466439748039542110470267093014),(1839,869298093987979409),(1840,614087780911395617997314596928),(1841,11843201538727830872090),(1842,11806208974138932191257),(1843,11585897383967863488556),(1844,16174719069),(1845,864778000343506977),(1847,106115489857681),(1849,136354877866097),(1850,8486367051903113371681),(1851,6936818045460759527558),(1853,1026919682966642856),(1854,6862891410292029530143),(1855,133057081778349),(1857,124807523311784),(1858,69823805015474982675021977),(1860,122060556427411),(1861,12282364039),(1863,136905507004585),(1866,16174915754),(1867,74357904050860090975420584),(1869,10671538203),(1870,10551974491763392094230),(1871,720663362091032723),(1872,9076892583233995554962),(1874,1589803657770442778),(1875,1080990364205138054),(1877,9187586568368726409368),(1878,9187586537582132371608),(1879,1121529912375124149),(1880,11437733493362508881970),(1883,8855301930079440609313),(1885,711652310518341665),(1887,981883686357368922),(1888,9187519002829309534377),(1889,711654513232846881),(1892,9150566947541339070491),(1893,9150422813660022513722),(1896,106114483216529),(1899,810742502202146832),(1900,54408008319310178454085665),(1901,1121502421430018193),(1902,8043645194133748531233),(1904,8855139800492855271457),(1905,74357866981713966171349158),(1906,136355683770541),(1907,8043649714780571410522),(1908,9187573048773214306472),(1909,284753715345052498618726211606),(1910,981886983817895994),(1914,1017924576259162246),(1915,9076712416156807479430),(1916,1080947480969617497),(1917,837753100084912186),(1918,702645111263797276),(1919,13960265887),(1921,999886538987937931),(1922,134156727935186),(1923,824252750724522122),(1924,1540364119575298115),(1926,8043483056850581823504),(1928,58035080944080237218766879),(1929,6862873421734660751393),(1931,100616052662407),(1932,9150454359204419666040),(1933,22951780374),(1934,8486484144393913065499),(1935,806231204919697542),(1937,136355549855864),(1938,10588976090494949449784),(1940,106115490054317),(1941,11584825526706189361181),(1942,131956831895610),(1943,7084198295981418356761),(1944,16108011616),(1945,100615985512595),(1947,8486398574354611904646),(1948,284755528844466903997535723542),(1949,58035339135439730027274273),(1950,105563317993505),(1952,564549020739889268130908872841),(1953,132506050502795),(1954,864793391157485657),(1955,11585406521845049909274),(1958,68915413320603656676008073),(1960,12765561280206010277919),(1961,27808651527885493341773846),(1962,6899906528621179781254),(1963,8486367051903851569185),(1964,58034269170230913495998497),(1965,1121502422235349149),(1966,8966144543904526303386),(1968,7121235940555579719776),(1970,75262753488934623635546208),(1971,1121528812863414441),(1973,124807523049625),(1974,27808651491859996669722653),(1975,105563720744993),(1977,7121163874164442013724),(1978,869298092779962401),(1979,1117025214175707324),(1980,106115489833105),(1981,96723215973969593341706272),(1982,72844901921758561143291937),(1983,1121502421430042769),(1984,8965964399369407144070),(1985,102815814008966),(1986,1080949679992610849),(1988,819741997962543137),(1990,9187573055373639557289),(1995,1292580927314640918),(1996,9187505475537685840044),(1997,8338910209402127761564),(1998,66496823744058005491163275),(2000,11806956639297712128032),(2001,1012665177679264893948108488729),(2003,9076888057641786810537),(2004,86871620378763),(2007,8928940288138948984946),(2009,1544785255830536266),(2010,1121496924475957398),(2012,1400667868462891030),(2014,12765664862997775466522),(2016,1121518917527470261),(2017,1085462078800461854),(2018,1292583126337929242),(2019,132506453442728),(2020,16175136941),(2021,9187505471138766872729),(2022,8929070911222122463402),(2026,7084369463005371957271),(2029,27506087995559712257204238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10bc24a89b30c19 0x6c44db8aeb0dd2 0x235c464812b134e 0x1cdc300855d0e82) (w 0x34a447788b911c6 0x29ac301860f0b0e 0x22a40ed82c7059a 0xa4c16987dd05a2)) (q (w 0x1dbc16a8aba892b 0x8c409581b10dca 0x238c4c788c90c1e 0xb56694849511fa) (w 0x1ea429e8c291201 0x10bc30284930962 0x26dc57584ed0ad2 0x338c1f583b11506))) (q (q (w 0x26cc392876f05aa 0x6c437486e5123a 0x34a445c82310256 0x235c14982b70c1e) (w 0x238c4c788c90aba 0x29aa16ac49511fa 0x27e2306c2c50596 0x4ac43f873784fe)) (q (w 0x269e0d78a3b01fa 0x165c07e8ac5135d 0x27e415a887f0472 0x29ac73d82a50bc2) (w 0xfcc6bf890117d2 0x1f7424d89a709e6 0x23244c782d50c1a 0xa4c24a88fd11c6)))) (q (q (q (w 0x1a9c4788d290c1e 0xb5618d84988527 0xa4e14985611071 0x35fc2848a350d51) (w 0x395224ac2930ffe 0x2e42306c5870cca 0xa4c159848d0b4a 0xa4c246460f8922)) (q (w 0x93c1d3498f8922 0x16742464a35849a 0x2b2c2f4459d8566 0x28041f54a3b9692) (w 0x1cb43b7856b199e 0x214c2a187650eba 0x28ec228845b11ae 0xadc149802b056a))) (q (q (w 0x1282541c1830732 0x128652686a90b3e 0x23f4480870d123d 0x12544fc84a1173a) (w 0x1286149802b1766 0x7e447e80db128d 0x49c16882cf1bbe 0x3a447884a11152)) (q (w 0x4c413b8a831036 0xc8206dc2930056 0xac2f683db10ba 0xb341638a6b0526) (w 0x27142298d6c8643 0x128616682c714d6 0x23e44f0868f1c5d 0xa1c25088fd0bfe))))) (q (q (q (q (w 0xa16149828513ba 0xc843bb8abb11f9 0x22a41ac83ed0e56 0x206c5ec81f90fba) (w 0xa4c015824518de 0x225406d8141056e 0x1ffc4648d7f050a 0x2784085810110fe)) (q (w 0xa1444a80db0282 0xa24541881a8217 0xa4c0e48faf01d2 0xa1444a80db0282) (w 0x124434c88c881d3 0x2abc3bb877f146e 0x26a41f682390e56 0x206c0fc88a906b2))) (q (q (w 0x1ffc3058c6f10fe 0x7240e280e701d2 0x225406d81410216 0xa4c01582b7050a) (w 0x48c042856c81b7 0x35fc38986d90eee 0x26a41ac88c90672 0xac073860b10fe)) (q (w 0xacc11c87ff0526 0x35043bf408581b6 0xac0a0815b1242 0x225414482770526) (w 0x22a2074c2b1050e 0x2f640fc87dd010a 0x36c07489e1048a 0x1ddc48e8e02810b)))) (q (q (q (w 0x240438e871b06be 0x5c5ce887f0742 0xe5412788fd092a 0x21440d8c6f1242) (w 0xa4c0158287112a 0xacc15882770ffe 0x167430e408581b6 0x42e06d8a5481d3)) (q (w 0x5c45482c11945 0x71c1ca81fd11fa 0x225401582b104ee 0x3ebc57f87dd0216) (w 0x21414980db1b92 0xa247d740178282 0x21406d82b113c2 0x1a421e4017802e))) (q (q (w 0x21614986a880d3 0x11ac26686f70e65 0x15b44ea842f0c1e 0x26cc3b784ef09da) (w 0x23bc45c86e90dca 0x36e50f82930056 0x22540a98a4b11ad 0x2c641598a550b4a)) (q (w 0x240443f80fd01b6 0x1994336860d143e 0x5c41c82930056 0x42e14986a90b0e) (w 0xa161f98b9d1201 0x9dc46b81531241 0xac47882b11b56 0x42c00b88390526)))))) (q (q (q (q (q (w 0x1a5a085ca55112a 0x42c0a082930056 0xe5647c85ff11fa 0x199430680db1201) (w 0xa4c0158b630b0e 0x126443f80fd0282 0x1dfc46480bf018a 0xe540858dc91a82)) (q (w 0x21604280171072 0x17b434e84531401 0x13241d880db8642 0xac0d986e50e4a) (w 0x22a400b88390526 0xb1c1668a6b05a2 0x36c454410b810a 0xb1c1668a6b05a2))) (q (q (w 0x132406dc3b1010a 0xe5604282930056 0x324c09d802d0efd 0xfce1e380dd172e) (w 0x3360c480cd0271 0xfce14383f3129d 0x206c105853d0199 0x1ffc1908b6701b6)) (q (w 0x1b7c0d880e70236 0xe5439287270dca 0x29ac16882930056 0x5c41c82c7059a) (w 0xd44279808505a6 0x1e342c38bb2819b 0x9dc13c87050237 0xa4c01580850262)))) (q (q (q (w 0x4e403f8d3084f3 0xa1c4a783f30416 0x1adc08d407f802e 0x9dc1da839f015a) (w 0x1fc44a813104f2 0x29ac30188b910c6 0x1e403d82c7059a 0x13cc16987dd0216)) (q (w 0x1b940d880e70e2e 0x22a406683ed0e4a 0xac04282b705a2 0x120400b88390526) (w 0x3341f687250dca 0x21415b82d11152 0x1fe00b82930056 0x1fc19183271ad9))) (q (q (w 0x21416382cd14d6 0x36c29e899c80ff 0x22a4535807f16ce 0xac16882cd058e) (w 0x1fe04282b70526 0xa4c01589a71191 0x17fc47c80171072 0x26da056c07f11fa)) (q (w 0x1f7446482c50256 0x2b44c7849b0842 0x5c41c82930056 0x23f42ff88f9010a) (w 0x23e4149828500fe 0xae03f88fd0bfe 0x235c03fc45b08c5 0xa84634889502a6))))) (q (q (q (q (w 0x50404280171072 0xc7471d40858056 0x5041438c69075e 0x235a042c0850056) (w 0x50c0a9881b06ba 0x20e41498085112a 0x5e0158141002e 0x1dbc2778a1d0ad9)) (q (w 0xae37486e51366 0x253a042c2731821 0x17e455140ad84a2 0x5c47140cd8826) (w 0x36e14389f8802f 0x1bbc29e81a7121d 0x34240a98759169a 0x1fb42808827113a))) (q (q (w 0x3c146d580171136 0xdc419381251156 0x2dc159826f0f56 0x3c1c06180bf0206) (w 0x27e413f8289108e 0x220c127866d1146 0x1264073812701b6 0x2c048410b9c4a)) (q (w 0xe5a085c10b0012 0xbd40608d850f06 0x36c127866d024e 0x24208dc1190216) (w 0x6bc08d87011f52 0x46406d824f0cda 0x3144f0411b8ce2 0x2afc5578ca5020e)))) (q (q (q (w 0x19b4338811b104e 0x49c06d810b049e 0xdec5e18cfc820f 0x93c33682f51b0a) (w 0x41c45580db0216 0x2abc0484107824e 0xa42083c24f020e 0x39ec4fc411b896e)) (q (w 0x3e9c08588a305ea 0x4ae093866d01b6 0x93c0958aaf0439 0x41c3f6876b0216) (w 0x14e4336812701b6 0x33f415289e8820f 0xbdc29c82731cf6 0x93c09388a314a6))) (q (q (w 0x3232083c1070216 0x42e712853905ee 0x2412095c1491015 0x69e3018131820e) (w 0x9e627284db0c7d 0x1aa2142c24f05cd 0x1fec77f848f163a 0xb4c15a87fd0bfe)) (q (w 0x1f9c6a380310066 0x37340e281c7017e 0x341c00b42938ac2 0x5740ad821a85eb) (w 0x1594274851c8643 0x14fc2a0884e86bb 0xf841498df0872b 0x72c0f687f51d76))))))) (q (q (q (q (q (q (w 0xe5e1d280168527 0x38c21d2c0e50ff9 0xebe76d88651eb6 0x12321f9cc1d0fe5) (w 0x6e465d8a110f32 0x291c69a82570a56 0x2a541e28c690322 0x12245f684ac8373)) (q (w 0xad410e85a31482 0x175c52282870d1e 0x6441d48c930372 0x2a542f98c69050e) (w 0xb3c43883c51c7a 0xb441648d511a5e 0x6e61648d5108a6 0xfdc09382871f99))) (q (q (w 0x6e61e288710372 0x21c40dc827b0f8d 0x19942d441b9824e 0x1ff4078887c843b) (w 0xf162b086bc84af 0x120655d8f0d0ad1 0x12563fa80f11bdd 0x238412b89550bd5)) (q (w 0x13264d086d48943 0x2fea280cb89002d 0x190c00b452b8b0a 0x167e59e81b08b3b) (w 0x5a2d1c657002d 0x14f47a945a99b2e 0x14f452c45eb94b2 0x183e4be80168c1b)))) (q (q (q (w 0x23fa265c1870995 0x24fc2dd46438bfe 0x161c005864318ba 0x20740e988e48b77) (w 0x23d453a8c728c87 0x4ec6bb46579926 0x2544686826b09e6 0xad432b888104aa)) (q (w 0x232c472800b0b0e 0xc4c12f80d28caf 0x147c1f583e908d2 0x1c94455818b0312) (w 0x1b940dc86df13d6 0x13f427c84f50dce 0x126444089511632 0x23cc45d865711f6))) (q (q (w 0x2fc050814110ce 0x20ec32180b9018a 0x324c1d888cb02da 0x58c40e88e50a86) (w 0x2392050c17711b2 0x140425b8aab0a86 0x1264465888101fa 0x190c05085bb11f6)) (q (w 0x5dc41d881d11b2 0x2fc062816d02c6 0xeec35940a18282 0xd5c1a984b7016a) (w 0x22ac19d84f107d6 0x6e435d89b30e4a 0x2c644d786e90dca 0x220411c842101fa))))) (q (q (q (q (w 0x236440e82b5091e 0x19c34988cb0c86 0x1e4441d817902ce 0x219c479868f16d6) (w 0xac415b83990282 0x24fc5228d34816b 0x394205cc067141e 0x5f437486bb1ba2)) (q (w 0x5040d780fd1632 0x22045258a770732 0xd446582391602 0x2d405c8791056a) (w 0x3c641f588aa8173 0xcec17283a90762 0x1ba437286bb0e4a 0x29d41e48de481a7))) (q (q (w 0x23fc5058fc68313 0x27e447d88f50bfe 0x6241d6418b8312 0xbe47e388fe8627) (w 0x23d47de80170bfe 0xb9419d87130ec6 0x292c22883a911b2 0x62c4408189091e)) (q (w 0x23ec01a82390282 0x62634783131196 0x34e2b080d30335 0x34c05a818918b9) (w 0x5040c588810472 0xc4c05082b1056e 0x29cc6f240b5856a 0x29dc0508c9318c2)))) (q (q (q (w 0x34e53b83128143 0x39c5e38dbb1195 0xf1c32180b50172 0x29dc47a82a11bca) (w 0x232a05cc0a10562 0x2d653b80b501fa 0x75445582cf0fbd 0xb409a88011abe)) (q (w 0x190c5cb87910062 0xc7c44080b50396 0x23d46f28dff0636 0xad40d782b114ee) (w 0x28406980b90752 0x22044a98d48805b 0x22ac3ef81db016a 0xb43e882c5054a))) (q (q (w 0x34c15880b90752 0x72c26288e4805b 0x236467884510922 0xd440e848f091a) (w 0x15840ba82b50062 0xb441d8b6b02be 0x362a016c0d30282 0x9d409f40358cc6)) (q (w 0x226c27d8e168143 0x157444e40b58aea 0x3f1a05cc80b12a2 0x2d448280d39912) (w 0x22ac3f684f3006a 0x21b405c84fb09fa 0x2d644f889b1146 0x22ac3f68bb701a5)))))) (q (q (q (q (q (w 0x228c27984fb09fa 0x38cc7e340b99136 0x39c07787ed029a 0x305444e80b90d9e) (w 0x1a9c05a81a7114e 0x227c44d88a31016 0xa9467a40b5904e 0x2e66fe8d130d3a)) (q (w 0x72c39f89bf1ab5 0xa4c7ea40d3835e 0xa4c3f6413581e2 0x7646c78d8682bf) (w 0x393c6c08edb075e 0x2e9a0c4c1cb1d86 0x3c4414b418b859e 0x37720cdc2c50596))) (q (q (w 0x1820eac2cb058a 0xd4c6d8406181be 0x5a12fc25f05d2 0xe04696429793d2) (w 0xc7e4f283a28627 0x5a1d7c66b002d 0xbdc00b44698cc6 0xbe617c801685ef)) (q (w 0x5a262c653002d 0x190400b45bb8c7e 0x15d62ba80168c7f 0x5a31cc639002d) (w 0x193c00b46358c6a 0x190e32a80168c83 0x131a25fc4bf002d 0x130400b44c78c3e)))) (q (q (q (w 0x193e33480168983 0x5a329c61f0cdd 0x187c18242ff85fe 0x19463288016860b) (w 0x2912180c301002d 0x24fc00b46558c3e 0x198e59580168caf 0x5a334cb2f002d)) (q (w 0x218400b466b924e 0x1a5e30f8b988cdf 0x5a34cc96d002d 0x319c00b46b7976e) (w 0x1bde30f87008d7b 0x5a380c61f1941 0x187c5d743e787ce 0x1cce4f380168e0b))) (q (q (w 0x5a39fc953002d 0x34ac00b477f9736 0x1e3670880168f07 0x5a3e8cd67002d) (w 0x396400b47dd979a 0x206e5ca80168fff 0x5a05dc0bb002d 0x110c00b483993a6)) (q (w 0x217675080168887 0x5a0c3c187002d 0x3a3c00b48619896 0xbee17d801690c7) (w 0x5a183c61f060d 0x34fc00b48719c72 0x225630f8ee490ff 0x39fa454c61f1dc5))))) (q (q (q (q (w 0x187c78448b98c3e 0x173e2e780169193 0x133a46bcdc3002d 0x187c0b544cf8c3e) (w 0x18f631e801682d7 0x5a471c61f1481 0x3d7400b48ef9f02 0x23e6669801691e3)) (q (w 0x2e3a47eccc9002d 0x3e3400b49018c3e 0x249e55a80169243 0x5a49fce97002d) (w 0x27cc00b492f925e 0x254e5ea8016928f 0x5a4b6ceaf002d 0x14bc00b497d9502))) (q (q (w 0x263e30f8bdc8a5f 0x5a4c4c989002d 0x6ac00b432b8656 0x18ee31d80168357) (w 0x5a4d3cb11002d 0x1dd400b412f825e 0x26a659680168eeb 0x1f1a4e2c9d9002d)) (q (w 0x187c29d47c78c3e 0xa9e15380168a77 0x5a4e9cdad002d 0x3ba400b47978f2e) (w 0x2776616801693b3 0x5a4f2cbe3002d 0x136400b49e7969e 0xf061e0801689b3)))) (q (q (q (w 0x5a199c333002d 0x178c00b49e994c2 0x27ce58980168bc7 0x2d7a460c61f1181) (w 0x187c3b54a018c3e 0x282e6e080168ed7 0x5a50ec61f1c01 0x12f400b43098612)) (q (w 0x287e30f8a3a897b 0x5a085c10b002d 0x187c24a427984f2 0x187e6178016892b) (w 0x5a265c4cb002d 0x53400b4035806a 0x2d605a8016829b 0x1f3200bc2a9002d))) (q (q (w 0x256c44942a9952e 0x23b4474841e9477 0x3cba474cdaf08ae 0x276c47248ed83e2) (w 0xb2c162801093b7 0x29160048c629483 0x15a20aec15d0391 0x38aa4cec99d1d4a)) (q (w 0x367a523c7251342 0x8d4350869f0bf2 0x233427d88d894a7 0x24e649c856a94b3) (w 0x150c5c9811d0ad5 0x219c47288ab103a 0xe8208ec89711e6 0x5241db85431272)))))))) (q (q (q (q (q (q (q (w 0x24e60f882928743 0x26d656384b71369 0x298663289c1071d 0x1a5a535c27b0f8d) (w 0x116620c84590aa2 0xaca34bc1b910d9 0x21d2539c2470596 0x3de2540c80703ca)) (q (w 0x1f244038a8387b2 0x7c40f781e510da 0x367254ac7e910ea 0x2eb464783f907a6) (w 0x31543e44a979da2 0x2ad654a81cb152e 0x208a55fc1d310e9 0x265c4368abf156a))) (q (q (w 0xe241c28a60956b 0x208c4368b071906 0x2a540e581dd03e6 0x298655a880710ea) (w 0x310c5dd80d7107d 0x20fc7818d74907f 0x2eea41fc8790e9a 0x20fc6b181050326)) (q (w 0x358a41fc8790e9a 0x1bc6ba4ac5812e 0x2b1437d81c10132 0x1d34022883f1206) (w 0x2eb20e0c56110f2 0x21b41ec83f910ca 0x29843e481c11f12 0x72c54a8ab5100e)))) (q (q (q (w 0x3e24541886c8383 0x7146bc86fa907f 0x6a465b8c649507 0x6a601f80430df6) (w 0x6fc0ea8cc11ae9 0x2f3c63241bf996e 0x32a254ac87903aa 0x6f46a18a951b36)) (q (w 0x6a454181bf0df6 0x21e40e081cb107e 0x21b454b88228353 0x6a44038997157e) (w 0x2a043f441a98396 0xafc6ce41bd8352 0x6fe1ec8b071cbe 0x6fc43681f110e9))) (q (q (w 0x6f40d487e90382 0x6a60d487e918f6 0x6a60d48a610f91 0x2a820dec45110a5) (w 0x18ea0dfc41909ce 0x1abc68741c18aea 0x159a15fc8971116 0x193c4e146fb8922)) (q (w 0x185c34280a2907f 0xa6c70981e68d0b 0x27d44c6899787ba 0x27d44cb49c38396) (w 0xb645bb49978396 0x15842f34a618bf6 0x72c4fa899714c2 0x17ec1638b76932f))))) (q (q (q (q (w 0xa8441f86a894c3 0x20fe4e1899714c2 0x17ec3508bed150d 0x20924cbc3d705ae) (w 0x2224445888712a2 0x221e19880251012 0x270e25b84fb1725 0x154a530c27d0561)) (q (w 0x28a236c23308da 0x2e7c342861b17be 0xb1e2fd8233058e 0x2272342c6ed02ad) (w 0x353c466412b8256 0x2a0e0a488d89503 0x263233bcb370ced 0xb1e1638d5d14ea))) (q (q (w 0x207233bc35b0ced 0xb44223498d9506 0xcdc62d83349507 0x2a561ed8c28950f) (w 0x4a54bccd90bcd 0x51c16c8da5042e 0x17b420787d70c2a 0x11fc3a681cb05be)) (q (w 0x35c2ab85e71a4a 0xe14009414799ba 0x273c16ccaa106fe 0x1d406b81a3017e) (w 0xf6441f8b731c9e 0x72c2ac814701ca 0x74c40a4147801e 0x31e216fc8dd1066)))) (q (q (q (w 0xb8423f841f008a 0x193c2f68a06881f 0x2ad670d85bb18fe 0x30c40781b91012) (w 0xb84007800b194a 0xb6255fc0e5103a 0x15344088abf01b2 0x14f403b840f09ca)) (q (w 0xb843dd4abf801e 0x6e455a88868f77 0x239416c8ca50786 0x136c272854d119a) (w 0x2afc20781d301b2 0xb84005853d1ab6 0x73c3dd807705be 0x39441f800f0396))) (q (q (w 0x51c7b781270352 0x31fc2e98d2689cb 0x221c27d80811b22 0x20b407383c30372) (w 0x105406c854d05b2 0x20bc4018ec3081e 0x1eec03b84e51f86 0xb840d4883f05be)) (q (w 0x3dbc0e7812701ca 0x14f40e5800f028e 0x2ff401f813e80ef 0xdfc1c2801081b3) (w 0x4fc1e98f4c828f 0x3643b6814707ea 0x107a16cc4e109ce 0x3b0c16c847f0976)))))) (q (q (q (q (q (w 0xb8416f8077105e 0x20fc0e581cf0f76 0xff216ccf6f01ca 0x74c3c7440f828e) (w 0xfc23c44bb90ae 0xb646ad840f0976 0xb7c07282e1107e 0x1dc0e58f6f039e)) (q (w 0x215c0ee801485b3 0x3416e83f4802b 0x68c06e801517fa 0x72c0c08b7100ea) (w 0xf642ac855500ee 0x39441f82d915be 0x6040a383f88303 0x20fc16c83d90396))) (q (q (w 0xf647be414781ca 0x51c0c0c1cb05b2 0x1140e5809c828f 0x179c16985e719ba) (w 0x156420f85e708fe 0x51c022c2d90aae 0x12ee6418d8c828f 0x103c1fa8bfd0ed9)) (q (w 0xf640c0883f0976 0x72c0a3804501ca 0x273a022c2d900ee 0x237430c807787b2) (w 0xb7a022c2d9008a 0x17144a3407780ee 0x6064b88cf6828f 0x3dd216cc1af1ab5)))) (q (q (q (w 0x6bc16c8cdd07b2 0xfd63098cae85bf 0x10942b08373180e 0xb443fe85ff0ff6) (w 0x57c20f83d907f6 0x103e0e587e30ff2 0xf6402282d11811 0x30741a88b028977)) (q (w 0x23546918b0705d2 0x13960dc88371126 0x37b460e89630fa5 0x222a273c7570eee) (w 0xe0471f46199e26 0x1c4c27384fd1aee 0x9bc1a886191c56 0x26fc73783fb07f2))) (q (q (w 0x6e41ec81cb09ca 0xf0c09381a901e2 0x156420784bb09cb 0x12ee16f85570aaa) (w 0x164445285c50439 0x228c6c9841f0ae2 0x3214390811f0472 0xcc4715833b06b2)) (q (w 0x7c46f6421d85d2 0x2e8c46f459197b6 0x386427885710b1e 0x2374466841f096e) (w 0x1e742c884fd1aee 0x874389870f0eae 0x4d61e18331026a 0x87628e814117b1))))) (q (q (q (q (w 0x6a46bb8561186d 0x156416f840f026a 0x12ec66e85570aaa 0x12dc10e81ec826b) (w 0x27ac66e88cd113e 0x12dc10e451d8ea2 0x27ac28e88ed1966 0x103c09a85910ea2)) (q (w 0x15542ac82df0786 0x12ec66e853d0aae 0x4d40738cf0826b 0x12ec66e81cb1ab2) (w 0x8762b08390826b 0x72c25d8cdd026a 0xe461ec8e6e826b 0x227a207c1f11be5))) (q (q (w 0x103e0af840f1b8e 0x47c04044bb826a 0x2060a480f11862 0x72c08fc3d31cdd) (w 0x3b644a680468a3b 0x79440a81cb0a3a 0x2d4476884150826 0x156625d82df026a)) (q (w 0x38ac16d8351191d 0x1d6428e87151db2 0x3bf40788809183a 0x271c40883c30372) (w 0x6a40f288150ab2 0x4d45a88ed1024e 0x11a28ec4bb05be 0x47c71f4559894a)))) (q (q (q (w 0x15344e385510ab2 0x6e44458081119a 0x6a429e81cb0786 0xb7c5a88ed1024e) (w 0x147440988dd0976 0x1b047a34081826a 0x30e40a487651cde 0x35dc37d411f896e)) (q (w 0xb6c69e80470eee 0xf4c53e8ed90e3a 0x49c0d481cb0762 0x11c0a081c4808f) (w 0x15342a8855f1cde 0x6e43f5811f0fe6 0x2043fa87e10786 0x6a429e81cb1da2))) (q (q (w 0xb7c09a8b51024e 0x78440940478976 0x11c72387d50fea 0x157c0e24047826a) (w 0x222c0a08a810103 0x258451c411f8372 0x38fa040c55f0102 0xfe45f3838506fe)) (q (w 0x29f431383b10c8a 0x1d943b086c10f3e 0x20446684b71872 0x6e444582e9023e) (w 0x11c29e81cb0786 0x20640981270352 0x47e76b81e91b9d 0xfe41eb83d312e2))))))) (q (q (q (q (q (q (w 0x73c04080470396 0x270408f413583ce 0x20409a838506fe 0x11c0e581e7039e) (w 0x27044b883748103 0x3dcc0e581d31cde 0x25c46e941358396 0x4d40a4ce6f1382)) (q (w 0x20402381cb1ede 0x78618e83048103 0xe0432d83d31d55 0xb7e0788e2a85b7) (w 0x3862182c8751116 0x17218eccc31432 0x5c4380437589f6 0x14761da80f88977))) (q (q (w 0x15b42db83eb09f6 0x26843bb879d0e4a 0x154617487130e1e 0x15664498b931031) (w 0x1b222c8cb651979 0x206443e8a3b039a 0x14f45ac45b79126 0x1c5418246198ea6)) (q (w 0x1ddc2b48494860b 0x2d5c44f46fb8eae 0x1c066428359096e 0x30ca3c7c56116b5) (w 0x8642c1816d18c2 0x9442d082871a9a 0x253c3c784bb048e 0x12ee1ad83e88433)))) (q (q (q (w 0x20ca10cc21908f9 0x35e442c45a1848a 0x1dc08f89d11972 0x8bc11a81cb1db2) (w 0x156c46e86a70466 0x160c2c2869d07b2 0x1de20d841d1362 0x105c2bf8e4311d1)) (q (w 0x106e11a822f083a 0xfc412247bb8c9e 0x50c13b88330562 0x1b0453e839d0282) (w 0x23d438489d50ef6 0x1eec174841b0cca 0xf6443c881500ee 0x8cc1178235024e))) (q (q (w 0x161434e83b111ba 0x223c4d8853d0b06 0x30940a985a080ef 0x36bc2f0845104ee) (w 0xec4117857f046a 0x14f42c185850d3a 0x1554468888f1362 0x1dc1ef8199033e)) (q (w 0x161434e8233046a 0x15fc6a689b10b06 0x15541ef40778b06 0x27141818a048333) (w 0x1aa2181c077046a 0x15fc11a8daf0906 0x160430a8077045e 0x121435443f18b06))))) (q (q (q (q (w 0x8d44bd88e88837 0x107411784170afe 0xc0c1f8c3f10b02 0x107603b86a8882f) (w 0x16061ad84fb123d 0x8d44e781991361 0xfc443c41998466 0x349467b8f5301fa)) (q (w 0x10744d8853d0ac2 0x66446888c3096e 0x223c119822f046a 0x15fc6a64199882e) (w 0x11f20ccc1990b06 0x50c3d6407780ee 0xec41ec88151d3a 0x3f418189cf05d2))) (q (q (w 0x49c43c807719ee 0x1c240cc8d51111e 0x237411782350466 0x6667ac885680ef) (w 0x1db45c682531b79 0x195c47184c6845f 0x8d66f48b8c8467 0x123c3228aa714b9)) (q (w 0x1ebc41b8aa9150a 0x20ec6da874f0bfe 0x8bc129803309da 0x8d47d4810f0fc6) (w 0x209c06184af01ce 0x1dc4158835024e 0x137452e82fa845f 0x157468884c3098e)))) (q (q (q (w 0x131c6c842358186 0xc0e11a822f0186 0x2e34181869300d1 0x1dc11a822f13f2) (w 0xcc59f8b2680d3 0x30c4fc8069021e 0x1a611a822f0cda 0x8be27689b90cf5)) (q (w 0x43641d8db50219 0x8d648781531f89 0x8346bb81a5133d 0x2b8a0d2c075003a) (w 0xd1c1a883ed1aee 0x6943ad800d05ee 0x741598bc3056e 0x43c1298b01188a))) (q (q (w 0x1a409384af01ce 0x10646888091187e 0x131c1d784c309be 0x69603b8a4b0186) (w 0x42410f8ca510b9 0x292c26383af034a 0x1b1c66e41a58186 0x30c04881a503be)) (q (w 0x4fa0d2c069024e 0x1dc520809306de 0x3f1a049cfa91b12 0x16cc024813f06de) (w 0x252400480931422 0x30c26184df082a 0x12603b81a51f52 0xcbc0ce818f1815)))))) (q (q (q (q (q (w 0x174c7e4801105ee 0x284410585b30216 0x24e03b8415024e 0x1a3404980951b11) (w 0x25242448049025a 0xebc26184dd09be 0x6947d480c3098e 0x6942cd81a508be)) (q (w 0x24e1be88388093 0x4b603b85291bd5 0x5040b48f6f1689 0x49c257812d0a6e) (w 0x7422e855d0842 0x1a4073855d0466 0x3e72096c0490186 0x3e0c493413f8402))) (q (q (w 0x6c40a0813f0cfe 0x6766fc801c82d3 0x3dbc09f806513f1 0x13c43ac86ef02d2) (w 0x77c453413f824e 0x12bc09f819c82d3 0x131c26f8d110842 0x4fe26184150856)) (q (w 0xb8c31c8d551c49 0x93c159827d192e 0x6761d7812713f2 0xacc2d98e4b0215) (w 0x1dc0ce89f9049e 0x1054215813f0126 0x4b44a484c3098e 0xcc087806901ce)))) (q (q (q (w 0x24fa034c0490186 0x89c11284c7075e 0x12401980690452 0xe9a049c0770186) (w 0x157410d879113f2 0xdf455c412d90ae 0x1a4049812d0cce 0x30c0248033021e)) (q (w 0x1a62348a0a8093 0x1240618dbf022d 0x4b62ff88d28127 0x176c34d413f91aa) (w 0xcc0188b43056a 0x13746888049022e 0x67606180930986 0x6720d2c9111155))) (q (q (w 0x130c26e8d1114ba 0x30620cec0c30126 0x30f4276420b8062 0x2412119c4fb041b) (w 0x8d4495427d989a 0x9f469b81df041a 0xc417a82fb01ce 0x1244019848f08a2)) (q (w 0x940ce820b146e 0x1a42578049022e 0x24c4a48d11098e 0x2f9c06c427d8186) (w 0x227206cc0771956 0x8ce46c88cd0466 0x364119827d1e61 0x137426f80e700d2))))) (q (q (q (q (w 0x130c01882f505f6 0x82c51b84910066 0x34442638111033a 0x45c01280931292) (w 0x36625780490186 0x4463538a6d0cdd 0x444105c5d90d35 0x351c15a807703aa)) (q (w 0x131c26e819d01b2 0xc40498d110986 0x12602480c3022e 0x1faa00ac0150ed9) (w 0x1fca049c82503b2 0x21aa06cc82d03b2 0x122088c873046a 0x158432b41178c16))) (q (q (w 0x8ce0618cae833b 0x2b6a13ec5271a21 0x35dc51b84ed0922 0x12bc07380250226) (w 0x45c02485610186 0xcbe03b8c528607 0x2394485835f045d 0x35dc43a87f511c2)) (q (w 0x12bc07383c10606 0x44c019832f004a 0x45c02485610186 0xbd420a84dd14ba) (w 0x9f422d84c70986 0x45c08980330062 0x117c65741138186 0x12408981050186)))) (q (q (q (w 0x9f62b085008227 0xc0e03b81130879 0xcbe02481131691 0x5cc1978033195d) (w 0xc0e02480c30606 0x122197c1f51b99 0x105421584c704fa 0xcc06183030986)) (q (w 0x44e02481131692 0x193c0e28531098d 0x16bc26385748607 0x72c06183031496) (w 0xcc2478c3f0226 0xc0e02485610466 0xf0632a863508f9 0x41408b83971aed))) (q (q (w 0x17fc65843978092 0x23343f988d303de 0x27ac0e281410a42 0x39c1cb84ed0ea2) (w 0x4140e58561095e 0x131c08b8113004a 0xe5e22880c30092 0xf041cb85310389)) (q (w 0xcc51b848f0606 0x72c02485610466 0x72c60341c58226 0x8cc280842a8467) (w 0x30c26384c3082a 0x1240e280090ac2 0x72c65c42338226 0x71411980490226))))))))) (q (q (q (q (q (q (q (q (w 0x44e1018b6e8093 0x71603b8d6119d1 0x107a089c2d10225 0x1dc4e3423380ee) (w 0xe5e03b8a788607 0x42009c0770025 0x1dc006401180ee 0xf0603b8c00801b)) (q (w 0x153a1f8c0771205 0x1dc5d2441580ee 0x107603b874c882f 0x10f220fc077194d) (w 0x1dc3d9442b80ee 0x11f603b8a68887b 0x290a244c07719cd 0x1dc5fc44c380ee))) (q (q (w 0x137603b8ce8898f 0x3852278c0771bbd 0x1dc5e9452980ee 0x153e03b8e268a63) (w 0x29fa2bfc0770c65 0x1dc52b458380ee 0x166e03b89768b0b 0x2b0a2d0c0770f55)) (q (w 0x1dc42545d380ee 0x18ce03b88f08bb7 0x3f1a140c0770501 0x1dc7e5463580ee) (w 0x11fe03b847e8c73 0x24fa349c0771bb9 0x1dc34146c780ee 0x1d3603b8f988d07)))) (q (q (q (w 0x10fa3c8c07712f9 0x1dc73d443f80ee 0x1eb603b8aa08f57 0x2e123d9c0771299) (w 0x1dc2a947bb80ee 0x1fe603b8c328aa7 0x2ba40ac077182d 0x1dc4ec40af80ee)) (q (w 0x20fe03b8b309067 0x1362425c0771b55 0x1dc4f444d980ee 0x217603b89f290b3) (w 0x327243cc0771405 0x1dc1a0488f80ee 0x193603b864c8683 0x1d1225ec0770979))) (q (q (w 0x1dc027474580ee 0x75603b81d4809f 0x42a223c077088d 0x1dc7a0410b80ee) (w 0x6fe03b81be9147 0x245203bc0771505 0x355426e48c381e2 0x2bba468cab107fa)) (q (w 0x74407e8599120e 0x1666257860e83a3 0x11ac0908e0f0245 0x19b43b58da291bb) (w 0x19c44138a5f1b6a 0xee448448e386a2 0x20da474c7e31056 0x320c0c048ed9c52))))) (q (q (q (q (w 0x23a20c0c2031ac2 0x6e441248f1927a 0x240e046896691eb 0x242e45680fd1e35) (w 0x2032488c4fb1161 0x5040fa8a7d076e 0x20a43f789e1038e 0x21c07380fd01e2)) (q (w 0x1e8c3d086c10eae 0x100c20282e90c52 0x1bd41cd8b34922b 0xfa2493c3591cca) (w 0x22c40ef8b190736 0x1fe21cdc899166a 0x253c5738d1b078e 0x2214406814118d2))) (q (q (w 0x22bc4ab88211632 0x21c3ac86ef0aba 0x712410c8ad01fa 0x1fbc64182e10c96) (w 0x76444c87cf101a 0x20840ef81dd03a6 0x32446fa8c4e838b 0x22c2170c6a70b86)) (q (w 0xec422341c5838a 0xd6c1f684bb056e 0x107425a86769043 0x111c20685b10762) (w 0x299233bc5ed0c2e 0x22ea49fc403080a 0xe6c1a8835b128a 0x1d6439686ef0e2a)))) (q (q (q (w 0x226445680fd010e 0x15d45d0885c8737 0x253448a88ac929b 0xe6e44c81c50736) (w 0x242a48aca551109 0xba431487a10eae 0x24542808403080a 0xabc3ac4915838a)) (q (w 0x22ec07e835b1e36 0x7141438b9d115a 0x226416987cf03b6 0x22120e2c91505a2) (w 0x245416881c50736 0x100c2008cf2838b 0x71413e8828855f 0xe0c163888e8737))) (q (q (w 0x22ec332894517d2 0x3c43f788b109f6 0xffc275808709e6 0x24fc3d087570806) (w 0x22c2043c8ad0736 0x5ac410880d03d6 0x18dc3ac88af0e5a 0x100c20083ff09d6)) (q (w 0x22644568b9d1176 0x20a41cd85610372 0x14f40438885038a 0x29743d78a8a82d7) (w 0x2444275816b0e9e 0xffc0dc889906b6 0x22b45ce88bb0806 0x22140e288290ac2)))))) (q (q (q (q (q (w 0xb4479e4087810e 0x2a4451b8d47094e 0x72c1b981c70e46 0xfb444c416b8ac2) (w 0x16c430e82b705a2 0x1ebc2b6867b0922 0x1d643a7872d0ede 0x100c1ff84fb09d6)) (q (w 0x22ec0b588b1038b 0x29142b086a908d2 0x130a0b5c0870662 0x116c58686ad097a) (w 0x221415788af0aba 0x396c11c8829129e 0x1d643a8871513d6 0x5ac41480fd1e36))) (q (q (w 0x20a20b5c8ad010e 0xabe15785211d36 0x38ac0738b0d115e 0x1e8c3d087150ec6) (w 0x5ac2018401127e 0xe6e4c38884858f 0x21c0b58655058e 0x18de32a8986858f)) (q (w 0x15844568b351051 0xba449f87a30e2a 0x22142418d349223 0x21c0b586551222) (w 0x12742f44911858e 0xaba20fc45b083e 0x22ba157c4030802 0x39c25182af083e)))) (q (q (q (w 0x1c5436087631c56 0xba449f87a30f42 0xb1c4888637110a 0x5ae043816b0caa) (w 0x22641ad85531175 0xa1c74a8a5505a2 0xf4c26e42c782d6 0x3654693449d85a2)) (q (w 0x278c24ec49d0c6f 0xd6c44c82d11223 0xd4404388bb1a2a 0x8d2043c55302d6) (w 0x76c45788ad01fa 0x20a42ae88990f9e 0x2d1c24582d105a6 0x127c2f784570c36))) (q (q (w 0x22142018401010e 0xffc4f74087858e 0x2f5c23e416b8806 0xb1e3b78d7a83b7) (w 0x21c45b85ff1169 0x299c3fc8b8a8bdf 0xa1c0c3881b1a2e 0x20a240dc5750c9e)) (q (w 0x27ac15749159216 0x253648588af0ea2 0x2532260c0490982 0x13042ce891b0182) (w 0x1c8c2f1827d1052 0x193c2ba8b271ade 0x13063d0893f0bde 0x22b448589ed1f79))))) (q (q (q (q (w 0x5b40bb8829115e 0xb9462381410802 0xcc42f7881b0c52 0x21c20184050f42) (w 0x344a0b6c4c1110a 0x5b43918d6f14ee 0x1a3c31482e50752 0x130444282871036)) (q (w 0xcc420184050f42 0x22ba043c5ef010e 0x504391852102f2 0xa1c623816d8d1e) (w 0x1d8c2f784030802 0x5b463444c1810e 0x10042608901050e 0x1d8c2f783310806))) (q (q (w 0x287c48a416d810e 0x1d5c144845f056a 0x39c78d44c1810e 0x10a452588af055e) (w 0x167426087228b3b 0x1d5c2f7816d110a 0x22ba0b6c0870ec6 0x27840a0816f0a42)) (q (w 0x242c78d882901ce 0x1d8c3ab84030802 0x5b60b68087810e 0x21c6b78b270e45) (w 0x17bc0b685750c9e 0x5b61b487ee810f 0x21c43783af1829 0x16762df89468983)))) (q (q (q (w 0x20344f28b150d8d 0x21bc1d7853d0a86 0x178e26088af010e 0x1dbc2b384fb1159) (w 0x10042f1851b0eba 0x159e26088af0806 0x17be0438b5b10dd 0x193e043865710dd)) (q (w 0x15840e281df1051 0x22c408586a906a2 0x21bc1d781271132 0x167445d88ad010e) (w 0x92c20d85ac8b3b 0x21bc1d785670b86 0x22ec4588491010e 0x1f4471686bc8497))) (q (q (w 0x92c2df8953054e 0x21bc1d783f1088a 0x1f42125c59d010e 0x2b6464a883304de) (w 0x1b1a0d5c5bf0356 0x1304043886f075e 0x16ec434849887e3 0x9bc1f882f70b46)) (q (w 0x21bc2ce84c1075e 0x18542fd861d010e 0x21c437810b0496 0x138454484d887e3) (w 0x170c2888c0309c6 0x92c0d583f10b82 0x21c43783af0b3a 0x1e941b3823e8357))))))) (q (q (q (q (q (q (w 0x1ebc2ca83150cf6 0x5ac3aa874f0f0a 0xc20283ff09f6 0x21bc09388990816) (w 0x10047d9423f810e 0x2f243f7424b8806 0x21c43784f309fa 0x178c12582bc862b)) (q (w 0x22ec32083150b96 0x10241ff85b1047e 0x1400188491166 0x22d426088af080e) (w 0x1af434c40038356 0x8fe1e08946800b 0xbdc1ed82790ab5 0x160c2d1869b0d3a))) (q (q (w 0x345469385ed059a 0x13041d78003047e 0x21bc45888ad0356 0x7ac5c94003810e) (w 0x3344068885062a 0x11d420e85b31a26 0x100c37986990d3a 0x22bc1d781271132)) (q (w 0x22c445681ab0982 0x1064209808710de 0x176a066c0030bf2 0xc20980cd0c82) (w 0x14f469940038356 0xc5408b8c751f6a 0x100c20086410c1e 0xc2445682ff115e)))) (q (q (q (w 0x158441481df0982 0x21c43781271132 0x2032066c64f1162 0x13ec3ba86cf079e) (w 0x22c441488ad1602 0x21c43786570ac2 0x33445d84c1115e 0x13ec63b41ab81ce)) (q (w 0x4bc0a088b1115a 0xffc06688bb0356 0x21c43784030802 0x22d2066c4c1115e) (w 0x54c41485ff04fa 0x10041ff84fb18ee 0x221400188b70806 0x22c426088af019a))) (q (q (w 0x4be5e186c6819b 0x218c12781ab8886 0xebc2ff88b50aea 0x22dc260808710de) (w 0x218c0d540038006 0x6ae12783af0aea 0x22b406680031175 0x1f3c78187228007)) (q (w 0x72c0f980411842 0x21bc45881271132 0x3732066c561010e 0x3c5c39141f38ac2) (w 0x21c4378c2103e6 0x2b9444c424b8ac2 0x9e6043886f024e 0x21c437815b1e65))))) (q (q (q (q (w 0xaf458b8722857b 0x22dc13c88bb04a6 0x1ebc2b68abb0922 0x1d643a7872d0ede) (w 0x1f3c3f784fd09d6 0x33412581f703ea 0x21c437840307fe 0x17ba066c8b1115a)) (q (w 0xdbc107424b8ac2 0x36cc45d420f868a 0x334458820f146a 0x182c0e385ff116e) (w 0x3362b0808710de 0x22dc06685b30c69 0x336043886f0bfe 0x336066824b1169))) (q (q (w 0x22ec3f7837d1959 0x13ac0b580e709fa 0x100c1ff88ad1e36 0x2212107c08710de) (w 0x5d45eb8b0d083e 0x27840a08521115e 0x92c32a860b0ac2 0x1e8c3d086c10ec6)) (q (w 0x100406682e50c52 0x21c4378403080a 0xedc79540cd8006 0x22b40b588ba82eb) (w 0x92e043886f0cce 0xc547b3852b032d 0x3bc27988bb0fde 0x22b478d88c902d6)))) (q (q (q (w 0x1aa42ae8cdf115e 0x33441488b10496 0x17fc45b80030caa 0x5ae043886f116a) (w 0xd4415784ab1109 0x1a9c2ae8349115e 0x2264066882903be 0x21c43788b1024e)) (q (w 0x28d459081c48497 0x1aa433388ad1176 0x1e7431482e50496 0x1d643a8872d13d6) (w 0x77c201840502d6 0x49c44c80cd1052 0x17fc45b80031162 0x5ae043886f116a))) (q (q (w 0xe9c0e2810902d9 0x77c33388ad1176 0x49c44c80cd1052 0x22dc458808710de) (w 0x1aa40b588b50bfe 0x22bc11a839a82db 0x5ac073816d0aba 0x100c20085ff116e)) (q (w 0x2264066882903be 0x22c4043886f024e 0x5ae0018655116a 0x45c0d881411235) (w 0x2e5c73b411781ce 0x1e843ab820e82db 0x100c20282e50c52 0xe0b588b10006)))))) (q (q (q (q (q (w 0x7163968a8f07d9 0xd440e28759041d 0x20a40ef80031c4a 0x22c40938899019a) (w 0x5ac043886f049e 0x21e0dc889e8007 0x2a43d486411155 0x10bc2c584b10a82)) (q (w 0x2f6c57584ed0ad2 0x1dbc44d84fd136e 0x1ba4372891d1366 0x22740a9890f120a) (w 0xfa2066c003114a 0x6ca0b5c1b1120e 0xbb4449420f9232 0x19e432482628497))) (q (q (w 0x197411942638cf6 0xa0c294821a84f3 0x3654503421b8516 0x2b9c12a42839a4e) (w 0x31843494255929e 0xa2e1438ae71a36 0x14143a683d907ed 0x1372157c59f141a)) (q (w 0x218c00b82b104fe 0xc2656881b0857b 0x17244a484bf0465 0xc8c285832b0d1a) (w 0x234a18ac6a7098a 0x1f42195c5ff10c6 0x11dc11f439b9b2a 0x172c1668a090c2e)))) (q (q (q (w 0x1f4211fc32b11aa 0x72c1c383fd04e6 0x387432885128657 0x9ac134809d0d16) (w 0x3cf41658d950566 0x9ae19581cb0d4e 0xb2c6ca8b230565 0x1a9c195826b1e7a)) (q (w 0x9ce13982b284d7 0xb2c02187b30139 0xe6a0c6c1cb031a 0x9ae13582cb8716) (w 0x1a9c073834d0771 0x1a6c2ec82ac8657 0x61c46b84cb0dc6 0x49c35386410b9e))) (q (q (w 0xc221c5c0e5070e 0xb2c1c5439b82a6 0x1a9c35e892e8717 0x2adc2ec8d0c87e3) (w 0xffe35389e707e2 0x17641ff88d70559 0x217449083f1156e 0x279c1658da70782)) (q (w 0xfa409b43ff8d4e 0xbea09bc7250ede 0x158479683b9121e 0x67c04f81370dca) (w 0x1a6c1d883df0342 0x343469d85d90d3a 0x11343e8835106f6 0xffc28984450896))))) (q (q (q (q (w 0xfc41e0885d1242 0x279c32084f31b4e 0x8fc115822d0d4e 0x27e1c582cb04d6) (w 0x2c6a002c6a70009 0x4de00185410a7e 0x23820cfc1e30f71 0xf7470241a192aa)) (q (w 0x32020f1c2170d3a 0x15845ce423f83fa 0x112c26385f684d7 0x1f4441c897310b2) (w 0x1e0a165c641054e 0xa9414b438b854a 0x231214bc2bd04fe 0x81c0c542bd9996))) (q (q (w 0x35ac13682e68317 0x504145426d86f6 0x18ac45343dd9632 0x20dc0e988e087bf) (w 0x199460a41d39032 0x1084248811487ff 0x1e4c07e89b715d6 0x74c1ff88e1118e)) (q (w 0x5bc0b28141106e 0x100658c88c687ff 0xac21ffc3ff10f9 0x9a43fc827f00fe) (w 0x16ec1a4834f064e 0x31c06280bf075e 0x153440a85de80ff 0xd3e2ae845b1286)))) (q (q (q (w 0x1fe063807f0caa 0xd3e32a80c7069d 0x1dbc2b489a70f25 0x14f420088e10dca) (w 0xd3c0e9855d1286 0x31c0a0807f10fa 0x1fe0b2816f106e 0x31405f849907fd)) (q (w 0x24343d8407f80fe 0x19e21a7c8ff11c2 0x157429b43ff926a 0x1fe03f884a8803) (w 0x5d674e899302e9 0xe161c2837f1c09 0x2782201ca470f71 0x1ddc44844058202))) (q (q (w 0x3d1433684078ad2 0x224c4aa81eb0efa 0x49c51d88a71032 0x4040cb88e111fe) (w 0x2c3a580c50282 0x316202815b00fe 0x10140ad807f0341 0x229c1e287da832f)) (q (w 0x238440c8f8503d2 0x274c25b85b68343 0x229c51d8af311fe 0x2c3a5814111aa) (w 0x684463887d00fe 0x65c470810102b6 0xdca062c405018a 0x3162b080c503fa)))))))) (q (q (q (q (q (q (w 0x65e4638ef915b9 0x1d7442984510d59 0x269c48685690ede 0x72c2b082551126) (w 0x23544aa881911c2 0x14f46b441a191c2 0x191447f834f1346 0x1774031863f0b52)) (q (w 0x3041ac8ef90d5a 0x278445380c3016e 0x6840ad81f903ee 0x67443e8c5d04fe) (w 0x15841b981cb11c2 0x1ff403f800b04fa 0x139475b4063818a 0xfb205bc7fd035e))) (q (q (w 0xd6439686db1c92 0x307448488a70eb2 0x914073887d03f2 0x1fc46a89e11e66) (w 0x1f6c0ad80c50ffa 0x18c05b88c71df2 0x56c5ec807f018a 0x39c67f40b791c2)) (q (w 0x3b842b087530ab2 0x3144708d2312aa 0x235403188c7096e 0x18fa031c0b700fe) (w 0x58c7aa40b79426 0x2d4a062c00f0016 0x257a0cec8930e16 0xc442da41a18dca)))) (q (q (q (w 0x19e433d85410a7e 0x231c3c9839f13aa 0x235442f88f70496 0x2474392871711fe) (w 0xfa439587770e52 0x77c1d7834906a2 0x238441b8127114e 0x162414684990006)) (q (w 0xebc180807f0692 0x1f420f5c10300c6 0xd2c46b87330b2e 0xebc180837d04fb) (w 0xc041a4434b8206 0x2ef21a7c103075e 0xd4435081e30a7a 0x229c0ef88c70bea))) (q (q (w 0x23840318837024e 0xd2c0f583b111fe 0x78e1a7858906f2 0x7ac0f182ed1475) (w 0x1b3a0f1c1270696 0x23844638d2301de 0x1fc46a88190ffa 0x7ae0f18063106e)) (q (w 0x1e5433d8433026d 0x23ac47f83691552 0x1dbc2b486e9123a 0x77c46386f50dca) (w 0x30c716827c85db 0xbb430782a70e66 0x14f4062889306c2 0x1b94392876f0ad2))))) (q (q (q (q (w 0x7ac4638d230dea 0x229c0ef81e30ffa 0x23540938301075e 0x2384031883700fe) (w 0x14b4172859880ff 0xec42798893073e 0x190405d806916aa 0x1b9c38c853d12aa)) (q (w 0x1aca061c6e91366 0xc3c12c84af1ea6 0xb941f483ed0c1e 0x396c35288a7051a) (w 0x21341a883891c0a 0x23ac42f89e71072 0x1ba435d846901fa 0x348c58c86e50e4a))) (q (q (w 0x1dbc061856909e6 0x238446a8b190dca 0xc4409b40c3918e 0x24743b786790ad2) (w 0x1a9437486e5085e 0x3f458c8b0915d6 0x229c6be81df018b 0x78e47f887d11d6)) (q (w 0x15a41888437026d 0x24743b786790cf6 0x2bac58286e90dca 0xc35a41eb8362) (w 0x9f60018b7c84b3 0x1042176c0030e69 0xc39c430f8006 0xd3e001884e8697)))) (q (q (q (w 0x1aaa202c0030e75 0xc02e44098006 0x102e00187a880bb 0x1a01dc0030075) (w 0xc05840078006 0x55600181548163 0xeaa208c00309a9 0xc36543ab8006)) (q (w 0x106600184d28827 0xe5220dc0031bb5 0xc1ba43958006 0xe00188dc86eb) (w 0x69a219c3990039 0x2f1400e41a7824e 0x11162ae8bd68887 0x2d42226c1af1321))) (q (q (w 0x49c51342d985b2 0x1266332888e88ef 0xa2a25fcd031e75 0x125445f44c18f32) (w 0x107e2ae841e892b 0x123c2d28a7b0855 0x157422e80090d5a 0x2c62004c55d0d52)) (q (w 0x20ea215c0fd1f2e 0x1f2222ecd711706 0x131e43e88751c1a 0x242ae8e891de9) (w 0x15744a58009043e 0x134e1af80028997 0x191c1758409069d 0x3244a442eb866e)))))) (q (q (q (q (q (w 0x32635b866906e2 0xa246b789f90ca9 0x13561278bf0869f 0x13661ad8bf30cf1) (w 0x1a4a271c24f1831 0x926159824904de 0x16e1ce805b073d 0x4f406b803f0f15)) (q (w 0xfaa09ec2010272 0x3b40ce407d80fa 0x1a9400e44e586b2 0x13ae385889305d2) (w 0x4f2285c0570425 0x9dc49b8417147a 0x14a09ec6551ade 0x29f4288c71d0d7e))) (q (q (w 0x1f6a294c70b1126 0x402b8051007a 0x1b143fe8213027a 0x161c42f88eb0de2) (w 0x1e7436683a301f2 0x14c37386eb0e32 0xd5c6be835b07c6 0xcc442f88eb06a2)) (q (w 0xecc272870b05d2 0x14a41f08a3b076a 0x6400340019126 0x1e02a8123014a) (w 0x10e400c85410821 0x48c09085690ada 0x15438986d90eee 0x7646158337160a)))) (q (q (q (w 0x544001403d81da 0x25bc2b4856d0032 0x1afc3bb81230362 0xe07681d90db2) (w 0x5442a0862115e9 0x1c1c204830f05e2 0x135c06a86d10da6 0x48421d801b014e)) (q (w 0x6618881d90246 0x150421b82eb0161 0x15a42b681510042 0x1b943bd81b112de) (w 0xc4400c86d50db6 0x1c4c516867b0672 0x3b401e80030f6a 0x92a00cc50903b2))) (q (q (w 0x76436a86e5121e 0x20dc0a9824a80a3 0x150429f894080a7 0xfb42b4829504c2) (w 0x1b9418b87250ede 0x2bac0d8816b0872 0x144091812100a6 0x229c284883703b2)) (q (w 0x7bc3fd4051824e 0x175c05540538fb2 0x1d40d183e70ac2 0x2ac426e405783e6) (w 0x187413a839280eb 0x29616883fd1562 0x7cc2b08da9195d 0x4640e58e4706e6))))) (w 0x14f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,39881261899389527615105452986928988191),(1,71281879755114352782148243267682295833),(2,9003029044096224927858),(3,214036185039945389884543622185169514101459907418177551),(4,1794187),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,5829828732011913723937),(11,136904701288562),(12,164713282907300581937537245383196120678425),(14,1523798),(15,708176664100139236426242064415),(18,1491030),(19,103375185313602399407587400),(21,86748618348615918531379222),(22,136351992594552),(23,69521204522110359302250644),(26,1121515066619011186),(28,14832787611),(29,14351832620417824284678),(30,16617317566374688207582504735411003417),(32,12282028065),(34,132505983500321),(35,121506236358689),(36,1728663),(39,1121502422705201312),(40,39880551945730570995532875262385659926),(41,8486186900221437157409),(43,182604401715974152846487372207239760386522989670301810),(45,1414163272303001611),(46,2332729673507802052770283804442656),(48,4462657536922256616090412386558096),(49,131952066846832),(52,136903963377778),(54,8457992613195251348008216243159057),(58,869291496649851040),(59,16174817468),(62,284745856294081232413839851546),(63,8855261394934149546010),(64,995382389537398817),(66,1108012515215155369),(67,12550144064),(68,401447),(69,26106183779),(70,842260001467932702),(71,63173310847859545213141137),(72,100615112966208),(73,6862900447730471485473),(75,8154397715624180719752),(79,1121518917392867442),(80,70427898747188300177637512),(81,16712081624),(82,74962293083605374415929496),(83,6161928672131089178649),(84,16376537181),(85,1080985971192316048),(86,15503679623),(87,8228090130621636223126),(89,2028471242300489109506482273075206),(90,8228112634874803667008),(91,41044498714421345692917518365778706546),(92,1099003116198985896),(93,136903963148402),(97,41377089686886698591635946963743227922),(98,1349350269887736214376939605601358411091664922),(100,9187586554074739679346),(102,38219726919508221308297525209694674966),(103,1121528809910419486),(104,19647258443769736931442730),(105,779206302714044447),(108,8043492068447883051041),(109,15503679671),(113,135801901146166),(114,16712081601),(116,1085489569947107504),(117,11806461196059701379097),(121,136903694672053),(131,15503646784),(133,1085494516138827890),(134,5030428816701378991707253570256921),(136,4422025862299828705672540457263126),(137,132504104444057),(138,14698545350),(139,10552523999095705305119),(141,34760233285634434651275295),(142,5030513006901506387877722153680928),(143,54408008319310177917214753),(146,1107989424464371878),(147,1581239),(148,66498631664601462463430801),(149,8043645193032022056987),(150,126458467852378),(151,9076779967951188312178),(152,131954281734208),(153,14564114486),(154,7121145858116127301663),(155,289712427268423716297037643828),(159,131956832157786),(163,1121523315305422962),(164,7121163875263953641502),(166,8228072115122340020338),(170,14942272559708702466054),(171,96721149956649937485103136),(172,11806461178465904492561),(174,999886538987978891),(175,105563317084184),(176,120409409445952),(180,8855301908088200896543),(181,19647258430245742634549270),(182,6936818045460960985222),(186,29318849468124207614500886),(189,837756402579759239),(192,869281600038445086),(195,136904701296754),(196,9187347830307059146785),(197,136902150922385),(198,954856040339546145),(202,14698619081),(203,594257162170635453520175955990),(204,7084261373319203307553),(205,58035080966592741019230241),(206,39881261899389527615064919489227513878),(207,11806208973589243469849),(208,1292635901755064352),(210,5801383230797404846343258486087702),(211,12281847872),(212,12214255649),(213,1121523315439493234),(219,16174620807),(220,1581243),(221,106115221422225),(222,12766061183063787266077),(223,8154420248466060157078),(224,1099005317638496370),(225,4503170349348655976490071806230592),(226,1950149902479065120),(230,12802558334100885135386),(231,86871888756769),(232,26296534919090934823247901),(233,1080950782457413665),(234,12081045649),(237,122060489244874),(240,851282596369686643),(241,2765619107595204950145381918234197714673066010),(243,105563586428961),(245,1349350269887736214376938461898709597021224982),(246,83572547919905),(249,87971601817739),(260,12618117929805699014681),(261,134155654103211),(262,240186967199498103152007438358),(263,19647110820264355939172366),(267,15839207605),(268,1040434329803808883),(269,74355837817346209843830930),(270,102815075917981),(271,124804368777350),(273,14905419600110310195234),(274,92918531571846),(275,95117554827398),(276,99515601338502),(279,36573843362474465589395478),(281,14228750536),(282,27506087995559712257204246),(283,23757373539),(287,106115020087449),(288,1324114368224616454),(290,10738720922),(292,56221802931153736387707026),(293,131953677172794),(297,16711606407),(298,126456388042886),(299,8855256894083166822423),(300,1823976541990764550),(303,6368961371981203987926392372650033),(305,511804786755282129721090455014657052999714),(309,16711999647),(310,1121515067021910185),(313,15637749926),(316,1121531011081502901),(318,30226576990133590396829724),(320,842272097640358027),(321,1117025214578606256),(322,1121523313359126711),(325,1532058),(328,34760233285631685872205855),(329,83567246057496),(331,136904701223026),(334,779210706667053190),(335,16106971232),(337,824242854582894678),(339,136903963025522),(340,9150449851753615007760),(343,338957462831080704722471475080440098054166),(348,7870367244415686452791706793541649),(349,123616834470152191827386402),(350,126454038577241),(351,5030513006902465600555706632060960),(355,15200626076826783178769),(357,136901547106418),(362,1040433231030558870),(364,86871888822305),(365,1121531560098963608),(367,93695994163116321169399833),(368,1085494518756016297),(371,1121499123901980838),(374,1787984033285242952),(375,11289920813158069854226),(378,127006881923186),(379,100617462112370),(380,102816485367922),(381,131951999467550),(383,102816619585650),(384,100617327632498),(385,14832853192),(386,1072112295786884207889086873625),(387,6936818044912748806259),(388,18136064199188913963876374),(389,87971601784967),(391,1805998431794724936),(393,1121502422638174368),(394,616566985572980912063637790834),(398,284755831075917288663650066470),(399,1400651923061030938),(400,770202957992124550),(405,8228076610475965743127),(406,16174768301),(407,999886538988003467),(409,117110606110834),(416,1117025214578221232),(417,1540347076943732806),(421,1824012830304206920),(423,12282060915),(430,856683826994317094600625569815),(432,11806208973589042167833),(438,12618009843414642122777),(441,10738720915),(442,2454456319082075241665387148099616),(443,122058005798966),(450,8855306451825036828784),(453,1121499673187950706),(456,106113610784913),(458,14315123814493904920648),(459,1040430481446068370),(461,27505276271257128777539606),(464,240187873635531824351873859613),(466,1121502420288798744),(467,8486502173637977514081),(469,29233222134314316329594321042099601097795785900042),(471,16577388658),(476,100066162573335),(478,247606446115877201146695401500),(479,36574286205931623916429337),(480,16175014092),(481,704545),(482,106113543618705),(494,10552379831124628865055),(495,1080969474289303585),(498,12617998514),(504,9187496484833320444018),(505,846816878936697266070224044054),(506,127008492372106),(511,1400686012351053880),(512,120960977551514),(513,284745856257174233466464870422),(514,1837523629186318408),(515,334868258183208656722465986525190942883866),(516,1751918947952836614),(517,930967483754975380807849967688),(518,16174882992),(519,105563586494497),(521,1254459670602641915910),(522,121510733349021),(523,136903761952921),(524,3166841946426044148029137236295895989476368410),(525,47688082829932397421023843468236267546),(526,14832697501),(527,94909015754472937713262642),(529,124807925784691),(531,1933451),(533,26297162157928485549760538),(537,704571),(542,98968060395688),(543,122060623519952),(545,86322065752150),(546,1794249),(547,16174776496),(548,864778000075071521),(550,981886983817388059),(553,16443203765),(554,284753715308100463677694885914),(556,122060489203827),(558,5030513005692654229136397750763550),(561,13557440685),(564,16712130674),(566,136905372745901),(567,14899847366),(568,9187586552975496487082),(569,136904768413877),(571,869296994677686418),(572,53199082463666751790989448),(573,129754922918058),(574,999919527894008008),(575,132505379938449),(576,871575679870109442291643645984),(580,106114953126023),(586,103371201042077303523967031),(588,9187564043223227007144),(590,1085473625753387180),(592,39881261889498400266438196853694193696),(596,72845344589573134576918664),(597,1441254689458290720),(602,16175038581),(605,11806461178467179749408),(606,8080633273270599213170),(607,7084391982655930638369),(608,109413957623946),(609,16174973137),(610,136905640812658),(611,106394327382977051152007200),(612,2547993),(613,120960977551494),(615,9076635854963142369395),(617,209531928449054416897175884165599798392596960473333766),(618,1121528813870047413),(620,7626953570371634206016490975977494),(622,98967859069096),(625,132506654793873),(627,8701693505349267803891972549320726),(629,4868318102952823195198354429837343),(632,12953485489),(640,15503966322),(642,1441965),(645,3689583026114675408911),(648,11622286466206425931802),(650,702645112874147868),(654,4125801216374008824441963596040293903661072418),(662,12617969311018801094687),(663,1017936123883069554),(664,8043591158639566749789),(665,1112498521582682246),(666,65289705903524282327285908),(668,15503646896),(669,8191340768106445422707),(674,15906463920),(675,869291496448450713),(679,8523238036351483216022),(680,1906510515371759890650055511975505668478970791969566228497),(681,16712081612),(684,4868238865723254535751849076211744),(695,1085473625686319257),(697,9150670550679036493991),(698,15504007282),(699,120958292951208),(703,67404514350056843261575318),(704,36574175444400187866800160),(705,129754453082280),(706,67404514350052444946505878),(712,61481845734175456499322707745220026423),(717,65893357062023359596052636),(719,3914940843157395123115444261830678),(720,98967590625448),(721,16443154546),(723,4990044759108075033841701747089430),(729,16174735529),(733,1108019662846050418),(734,13282160193960348811304),(742,58035339135440830948491297),(744,1080992019110232232),(745,8228076619823291138216),(746,136355549880520),(755,105563720646689),(757,567610097522479465506875767785882801881110),(760,75264524538501884481355806),(766,13758734493),(768,26106265702),(771,859166961513258265664530341919),(773,12282224791),(774,1032476752812825342963425402906),(775,136903291977842),(777,15503966343),(780,164715775209792687722886406877956995809302),(783,129754990026866),(787,13651113095329869389874),(790,9150404801458388541468),(791,105563854987328),(792,1004403334365520010),(793,846779545558401138),(794,16174710952),(795,16174678185),(796,1121498023584948377),(797,1099002568859426930),(798,74357940786705758762106994),(800,16712114290),(801,16443416690),(805,132506654679185),(806,9187523506430144848025),(809,1117028512710443123),(810,15436898419),(811,14899667058),(816,106113543577739),(817,136905037152370),(821,127558852591730),(823,1108009767442727026),(825,1020135437826175645975857856537),(827,72844274592827019851391008),(830,1860004240370647062),(831,86446239720617418101612566),(832,12618117929806504124441),(833,132505178538172),(834,792356585627846976845457915936),(835,9002839869819446337684),(839,15503540359),(840,1417361),(841,12081004712),(842,846816880043695580120248672326),(843,102816551534646),(849,4464575984432851640345),(850,26296202859679909463449626),(854,126458737016966),(855,9150449853955188408377),(856,14315123789751604543522),(859,1121515066753458290),(860,15089887040847405711394),(861,3449143),(863,3514655),(864,3547451),(865,119861331779739),(867,9076779967951456764018),(868,12765583798204147130397),(871,3579078226246335963158),(875,3449113),(876,3514649),(877,3547417),(878,136904701427881),(879,3416349),(880,1022573837773095336522956595222),(881,9187586568370941001880),(882,3383583),(886,1116998272918749241),(887,3547423),(889,134156593627341),(891,74355800919345115539062899),(892,26576027750),(893,8701693507767119348545638724198432),(894,1751956332824813574),(896,6937123884340047380452213776637977),(898,136351992619123),(899,3186995),(900,98967590600790),(901,8855419042361449373723),(902,1116992773347090489),(904,29319845686869884500394006),(906,3547447),(907,3383611),(908,3416379),(911,16175087835),(912,1116998272919207993),(918,3547457),(919,3187043),(920,1072112597870639041122626953241),(923,15503646893),(926,1974445),(927,846779546565165170),(928,3318087),(929,3689727158897085054986),(930,14698619084),(931,13356056711),(932,14698078355),(935,3383639),(937,284755528881373903497283764246),(939,3514711),(941,12282306705),(942,3383643),(943,2842911),(945,3514715),(949,9076635854411373011059),(950,711649014735487006),(955,3514721),(956,3252579),(958,74962256289212361784475745),(959,842274297670320242),(963,12986944724889504055321),(965,1080944184179867760),(966,1098993770350174322),(967,15503646879),(968,1121508469750571122),(969,136355548889177),(970,3579060201952221806617),(971,136902755065970),(973,135805861159113),(974,3416435),(975,3449203),(981,98967926169768),(982,66800678634040638034854036),(984,36574286124867380446691360),(985,14228791441),(989,16175030481),(990,1035907086716248113),(991,3383667),(995,842273197487636595),(1003,132506990280849),(1006,1121511768487010418),(1011,684627416971264024),(1020,98967590600871),(1023,9113529304619264761879),(1026,15532703502249109282872),(1034,130307027796170),(1037,1080990916712775794),(1040,11807001641209125330976),(1052,136903694680178),(1055,1121528812595151024),(1057,837768498281513018),(1059,864771402066083904),(1061,1794202),(1067,80273610948704),(1072,127007150391410),(1074,106114483200145),(1080,73752813929218680074698866),(1084,869297544232173721),(1087,9003015530546550104178),(1091,65893320069447221126840375),(1096,8681480432176133911903036615426074),(1098,136352395272307),(1105,48362825755862776908226697),(1108,74355911613330254497890419),(1116,132504104575091),(1120,203424281813093),(1121,11437526309087280939033),(1128,106114684649632),(1137,571986333452087619893030494238),(1140,3691789782860442530717326695989278),(1142,131956831666206),(1143,6936818045460960821362),(1144,39880531663330337699637153502826070046),(1146,106113475756062),(1148,136900808777842),(1150,102816619536498),(1153,842259996099223582),(1154,131956831944768),(1156,284755528844462396549617623062),(1158,1117024659184681049),(1159,10551947470165694996502),(1160,1085473625417842860),(1161,7121289988699447361689),(1163,1040432681274515591),(1165,14698561690),(1166,3449209),(1167,36574175444400737622622240),(1169,837722313356206107),(1170,1121518917258748057),(1171,6491138682434297600114784385359897),(1172,26599578134303431016497166),(1173,136351924822074),(1174,36574286124865180886564896),(1176,8486484160886587252763),(1177,2892063),(1179,1679530),(1180,83569393803297),(1181,8855473062466563088465),(1182,8855148803293056737310),(1185,14765744338),(1186,1121528813870317752),(1191,1532070),(1192,29319808829440772280672285),(1195,86441553801713007995387935),(1196,708131022280062442320593084447),(1197,8855301932278463569979),(1198,94018847850526),(1200,999887088878035079),(1202,10551947470165694996494),(1204,106393515631670464040673360),(1205,11437526296992653131814),(1206,1121515067424546930),(1208,106114214789273),(1209,16375980203),(1210,2629947),(1212,16175136976),(1215,16175087818),(1216,7969808679346279465096),(1217,103914385440826),(1218,102816283861146),(1219,16175087803),(1220,1121523863517569138),(1221,2892097),(1222,9150566931048664883227),(1223,8117414171978700767347),(1226,7674638256168789745799),(1227,1085487369917145244),(1228,120959232483488),(1229,127005875372202),(1230,240188176162134633739417026586),(1232,3383607),(1234,57491443520133415535762473393254907910),(1235,16711925874),(1236,1108005919152029810),(1237,74355800923858063028699251),(1238,2810167),(1239,16926990787607296603275286),(1241,3449175),(1242,299616249482075199291347124249),(1243,26599578080260235488083990),(1245,122608097271964),(1246,819742004003135622),(1247,106114483224733),(1248,12953428128),(1249,299616249703454172812820086813),(1252,136351656386614),(1253,131956831862838),(1254,846779546699489453),(1258,12987052816778924843040),(1259,136904701657257),(1261,1117012562409136157),(1262,120959232548978),(1263,1441245343609454624),(1264,10671571094),(1266,120958427046002),(1269,3416411),(1272,12765664863547799822362),(1274,132504104575136),(1275,26599578080260235488075790),(1276,15503646890),(1277,8486484121853924925523),(1278,55917283778202527154577440),(1279,8486340029205837258813),(1280,846825948315508283489259511896),(1283,9150670557827942449320),(1286,981871590654828571),(1287,126456388042891),(1289,74660209112577916204744856),(1290,127008492880007),(1291,2332704912893443004169322554933270),(1293,12987624847049795174432),(1294,1103484175300837491),(1295,909820594425684083),(1296,102816753819802),(1297,103916399558752),(1298,571983612040409045366091284506),(1300,130304208887976),(1301,4888645089583699638254480300376096),(1303,136355347628144),(1304,135797739929686),(1305,12618469225971206258775),(1306,999899733798363233),(1307,122059750563975),(1310,126456052400279),(1311,1108012513067081799),(1314,15436529803),(1316,9150310227517561577527),(1317,1794246),(1318,16175087786),(1319,352295),(1320,122059348115591),(1321,1085488469898657973),(1322,1532080),(1324,1117012560395837527),(1325,34758831188952601950732314),(1326,16376537308),(1327,7084369466306188484638),(1328,11812577419),(1329,12654984380961251581974),(1333,102816552427635),(1334,14765433011),(1335,15839494325),(1336,1941677),(1337,15503532177),(1338,1548461),(1339,1392809),(1342,11585073225236054728730),(1344,981870487116668955),(1346,132506050961543),(1347,93702598165047054264844328),(1348,16376365229),(1350,135800424751254),(1353,1693481561116835896),(1354,136903963091101),(1355,99516406693921),(1356,1396207697464320022),(1357,65288783368158364753363089),(1358,126457394577523),(1359,136902151151761),(1361,9150670557827942711496),(1362,7084401006900703273116),(1364,13872496542762007986201),(1365,27808651527870649867649046),(1366,9187586552975899041952),(1367,1360011),(1368,106115020226720),(1369,9150454354254805311640),(1373,12987016787981636993041),(1374,596758433233301074223644999712),(1376,1121531563521802409),(1379,10551929440923711389721),(1380,8486502164842085818465),(1382,1107986125795041427),(1383,27808651491856696322809878),(1385,284752808613717738307371589654),(1386,16926990841650492131688462),(1387,596758430023418982762189094944),(1390,29319698144468883111936022),(1392,284752808613717738307371589657),(1395,1532073),(1396,134702725243050),(1397,29319698112917294823981078),(1398,29319698112917294823981070),(1400,981886983818403975),(1401,299610809352780439751368302624),(1402,29319845736440270149648410),(1403,35063091961364546388115530),(1404,106114483224721),(1405,15168397517),(1406,1851597),(1408,12550856839),(1410,16926990841650492131721238),(1411,106115221414045),(1412,26599578080272879938953242),(1413,1392689),(1414,1794256),(1415,1107986124989735047),(1418,132505916514461),(1420,10551929453568162258970),(1422,74659692698329341190611115),(1423,4503237210804313755287719671758870),(1426,206716307021912),(1428,1121530463808970968),(1433,129756399468732),(1434,11437373169657520209951),(1436,36573843362462369485094944),(1437,16175087691),(1440,284755528844462396551161184281),(1441,1080981022114889872),(1443,13960298655),(1444,13557612703),(1445,1950094376806318112),(1450,134155184070813),(1451,12618009843415447429145),(1453,15503966391),(1454,981884780364947479),(1456,1000285777286429109445917474850),(1459,16175038645),(1460,100065758928919),(1462,136901748498525),(1466,132506990485703),(1468,1099008064873668765),(1469,1040432129505370247),(1471,27112816739),(1472,132506319544525),(1475,1819510327235371014),(1481,29319808829438023770046493),(1483,103366643654795),(1486,16711999710),(1488,16175087821),(1489,136904701657289),(1492,14765605037),(1493,132506654736553),(1494,869296444452053046),(1496,134155184070837),(1498,3579060207452397232153),(1500,14765367453),(1502,74051171000361621890990112),(1503,960671696029296940649682370594),(1504,792336940066679315466660741152),(1505,1417382),(1509,9187564038826791084185),(1512,16174940329),(1517,103371201222221288081719318),(1520,477896845173195353846318374943),(1522,921139227927472577094020137042),(1524,1121523315305160857),(1525,711654509541597217),(1526,121510666248348),(1527,8043645193034236928064),(1530,10551929453568162258958),(1531,106115221397649),(1535,14899871949),(1538,999910728445190283),(1542,12987052816778589241376),(1543,127008492830855),(1545,1670883296013762582),(1546,2015451),(1548,16174596241),(1549,63169953139549035506647062),(1550,12618090910408166268950),(1551,12618090910408166268998),(1553,34760011924705551143452694),(1555,1121531561642492085),(1556,136903963148469),(1562,1121523315305357481),(1563,16711925943),(1565,9187482970183999873193),(1568,57128644878783260614418486),(1571,12550815898),(1572,8892330530616881914001),(1574,12953370769),(1575,1108013067185963177),(1576,8043618185727237677083),(1580,4464548965583463874585),(1582,126456052400262),(1583,12617883741),(1584,102816485294234),(1586,819754099772031030),(1588,12617998490),(1589,13960323270),(1590,132505178554555),(1592,130306088157355),(1594,29319845736440270149992480),(1598,869291496448458905),(1599,106114214731921),(1600,106115020095641),(1601,106115020071065),(1602,8043645190834743615543),(1603,869295895300268189),(1605,896316391606640786),(1608,127005405561001),(1611,9150693078025170075814),(1612,10551947455322220896270),(1613,711654512695975969),(1615,41377211416037469320923458104017076246),(1617,19647258443765338347929626),(1622,127005942538390),(1623,9799024774),(1626,11806208973588706598929),(1627,8117382631936224346265),(1629,1098998170074448028),(1630,111829918476942290041921591),(1631,1540340479806816278),(1633,11437499272096421175334),(1634,999886538786676871),(1635,16175055053),(1637,1035911484024758359),(1638,1035914785915191329),(1640,9187518983037966016681),(1642,100065759912075),(1643,65288783476248604570755222),(1645,73752703046042770454798419),(1646,105563720712225),(1647,16175087789),(1648,26296202859679909463449614),(1650,14966013982),(1653,56826413369869945917194270),(1654,1080990366487117992),(1655,15839232093),(1656,10738720918),(1659,810742502202261534),(1660,1108012517094113351),(1661,981890282486972449),(1662,864790096045736000),(1666,702640713217089569),(1669,102816753819818),(1671,36574286124867380379582496),(1674,136355616964781),(1675,15168135341),(1676,1851565),(1677,12550774938),(1678,716157561896435770),(1679,36574175471427282584936465),(1680,837755298839748666),(1681,131951596798041),(1683,16175136944),(1690,15168258235),(1691,12550594695),(1696,15503589511),(1698,16175128745),(1699,11812397191),(1701,1085466478122352670),(1705,15906218150),(1706,1515689),(1707,8892141388778314014750),(1710,136905372786861),(1712,106114483200153),(1714,1116998271308333089),(1718,16376537276),(1719,1851531),(1720,9150449851754554531870),(1721,104576326557677776622018591),(1723,16644243545),(1724,999886538719502471),(1725,12987016787981636984849),(1726,9150666030035837517881),(1728,106114483200033),(1729,7121253957702868254750),(1736,127004197142558),(1737,34760233285634986286137366),(1740,132506386563248),(1741,14765465781),(1744,29319845686888028321480733),(1745,127005942538374),(1751,124258371403944),(1754,9150296712868308394014),(1755,113643491624268673533354039),(1756,55314960956459177848225816),(1762,549708248927542820059138899994),(1765,74960116241692341310070841),(1770,11879686237),(1771,1121523313090437255),(1772,75263491412736369298186390),(1776,6936818031716730069126),(1777,828762948696793223),(1778,1116991675178483832),(1779,842273745968119942),(1780,15436857483),(1782,12618554794364461842454),(1787,1121528813870252237),(1789,450657930411919904025178538010),(1795,65893947393870761792094364),(1796,1932094823784398922),(1797,1794129),(1801,16174629009),(1804,111829881506892948957519927),(1805,299616249518986732075724759071),(1807,114362766925959),(1808,12282314887),(1809,14899789963),(1810,127005942538418),(1813,11437499272096421175318),(1814,1121521114201645228),(1816,810742502202212376),(1817,1004403333560213654),(1818,103366643785875),(1819,539769061058762446553242501160),(1823,98967590600800),(1824,11811512359),(1826,47153494062834282639663137),(1827,702645114417979425),(1830,837756402310529047),(1831,86871620321313),(1833,1035926881885814886),(1835,837769590141607959),(1838,8539466439748039542110470267093014),(1840,614087780911395617997314596928),(1841,11843201538727830872090),(1843,11585897383967863488556),(1844,16174719069),(1845,864778000343506977),(1849,136354877866097),(1850,8486367051903113371681),(1854,6862891410292029530143),(1857,124807523311784),(1858,69823805015474982675021977),(1860,122060556427411),(1861,12282364039),(1871,720663362091032723),(1875,1080990364205138054),(1877,9187586568368726409368),(1878,9187586537582132371608),(1880,11437733493362508881970),(1887,981883686357368922),(1888,9187519002829309534377),(1892,9150566947541339070491),(1893,9150422813660022513722),(1899,810742502202146832),(1901,1121502421430018193),(1902,8043645194133748531233),(1907,8043649714780571410522),(1909,284753715345052498618726211606),(1910,981886983817895994),(1915,9076712416156807479430),(1916,1080947480969617497),(1917,837753100084912186),(1918,702645111263797276),(1919,13960265887),(1934,8486484144393913065499),(1935,806231204919697542),(1937,136355549855864),(1938,10588976090494949449784),(1940,106115490054317),(1942,131956831895610),(1944,16108011616),(1947,8486398574354611904646),(1948,284755528844466903997535723542),(1949,58035339135439730027274273),(1950,105563317993505),(1953,132506050502795),(1960,12765561280206010277919),(1961,27808651527885493341773846),(1963,8486367051903851569185),(1964,58034269170230913495998497),(1968,7121235940555579719776),(1970,75262753488934623635546208),(1973,124807523049625),(1974,27808651491859996669722653),(1975,105563720744993),(1978,869298092779962401),(1979,1117025214175707324),(1980,106115489833105),(1981,96723215973969593341706272),(1983,1121502421430042769),(1997,8338910209402127761564),(2000,11806956639297712128032),(2001,1012665177679264893948108488729),(2004,86871620378763),(2012,1400667868462891030),(2014,12765664862997775466522),(2016,1121518917527470261),(2017,1085462078800461854),(2026,7084369463005371957271),(2029,27506087995559712257204238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c61e28031195d 0x72c40583730cc2 0x2c2076c1f103ca 0x3b4317837303e6) (w 0x29e0f881cb014e 0x72c15982cf0c5d 0x17fc30980528163 0x15841688caf0fb6)) (q (w 0x72c159837303e6 0x2c47238f3d03de 0x14e08c81f1014e 0x944123829d00e9) (w 0x29203ac2cf0232 0x20dc2538ab10be2 0x313403a8ccd0bfe 0x33747278127059e))) (q (q (w 0x76408c81cb00a6 0x17fc30987fa80a7 0x4146a382d10ffa 0x7cc1b981c7195e) (w 0x1d602981cb0ac2 0x3b5a053c2dd18f9 0x77464189bf12e2 0x60403a8e4f0396)) (q (w 0x47a03ac0751c9e 0x391c053837f13ea 0x47a058c1cb00ea 0xff41fc82d707a6) (w 0x391c0e580a70162 0x287c43040a780ea 0x39140338065155e 0x2c61858373048a)))) (q (q (q (w 0x72c3ed85ff0fb2 0x29c03a8c9b1c8e 0x17fc058881681db 0x29c07681e91032) (w 0x72c03a8c9b1c8e 0xc2c1b98cae80eb 0x57c0e580a783e6 0x1d40f385e700a6)) (q (w 0x386425b8c128163 0x70a076c5710aea 0x301450f40f992c2 0x1a4c1148aaf0512) (w 0x1a4453989610a02 0x14c0af81cb06e6 0x3d6208cc5610162 0x47e7a184a7142a))) (q (q (w 0x175209ec169106d 0x5a62d785ab0cca 0x364c3d085651c11 0x12dc0b485711c32) (w 0x3b7422880e70786 0x292c247803705d2 0xfc12881a9094a 0x57c0208a150852)) (q (w 0x2344128d9100a6 0x307a01bc1190162 0x1e843ab876306ba 0x17a42b880ed1c32) (w 0x1ac1e181a90282 0x117c21089f91dba 0x388c144806f0012 0x23441280370eda))))) (q (q (q (q (w 0x46408f8e6b1b22 0x3b42f440378162 0x3b740358f3b1106 0x1bc004845f01fa) (w 0x10a47ac83c30512 0x46473580b10842 0x46c1e1406b83be 0x5a4441857105d2)) (q (w 0x3b7412880ad05ea 0x12345258f59094a 0x69c0d4806b1c46 0x47c09e803703be) (w 0x209201bc1190162 0x1a1a035c88303be 0x1fe42bb8d9b0cbe 0xdcc1fa408d848e))) (q (q (w 0xf6c09440ed8ac2 0x3d5a08dce6b0336 0x2ee422480df011a 0x129c09e82b31cd6) (w 0x26540378f58811b 0x39ac22481cb0136 0x284693406f8bce 0x12a406f80a18782)) (q (w 0x11242f380431cd6 0x1ba08fc2cd0396 0x282037c5e708fe 0x12a408f806f01ae) (w 0x179c2248e6b0086 0x22a2021c1cb059a 0xf3c67b826f04ce 0x200c29e8cef14de)))) (q (q (q (w 0x3754417882d0a86 0xa6415083ac80df 0x47e16a8cac8143 0x5a64b58a4f0745) (w 0x12ea0e1c3b11945 0x15ba0eeca7d12ea 0x39041d141e587a6 0x7a6389871d12d6)) (q (w 0x7be13b831f1985 0xab41a882390669 0xe8c1d8827707ee 0xba4389871d14fa) (w 0xf6c20e8a528427 0x266c1e68aa484a3 0x49c4b98b790d3a 0x104a130c24f1aa6))) (q (q (w 0xdec668405980b2 0x9b461d42679d82 0x22740a9888284eb 0xb1416185e6852b) (w 0x326c5f08180853b 0xfec14ec2cf053a 0x209216ac1cb12e2 0x283452d42d79cfa)) (q (w 0xa6c156823905ae 0xff426e835107aa 0x25c41d888791562 0xa7409381a90396) (w 0x2aca14ec1cb12e2 0x16ea156cb071b36 0x3d8216bc3270636 0x4400a42dd90ca)))))) (q (q (q (q (q (w 0x39d446f400d801a 0x56035888a8023 0xacc15a826f0f55 0x9be3d9848a80d7) (w 0x26404d82710095 0x442ff813c8097 0x9c62f986628133 0xbae2b08049038d)) (q (w 0x158c246842115a5 0x8c05942f18922 0x2b4c296856d085e 0x1a94670805501fa) (w 0x2cd438987770eae 0x163437e40b385d2 0x10e400d8265072a 0x48c46189d50cf6))) (q (q (w 0x1b6c38a876f0f5e 0x82456e87590e9e 0x9f2132c35f01e2 0xba419d427d88d6) (w 0x126c34887c08623 0x15c46d743178fea 0x12dc28d862308a2 0x1efc3ae87f10fe6)) (q (w 0xc7e3fa856b0ede 0x196c29e80470aba 0x35dc32083170456 0x26640af40478c8a) (w 0x2ee43f043358396 0x1fd43f9831f0a86 0x190418b822b0cb6 0x11c19a86451aee)))) (q (q (q (w 0x28c6bb40478aba 0x11e0238d2309e6 0x1bbc4ab85610fc5 0x8ae3f88cbd0f46) (w 0xee4555814118d1 0x8ac77d85610fc6 0x1fd43f887f3096e 0x3dfc05843178fd2)) (q (w 0x35dc11581cb02be 0x3bf2115c7f30fea 0xee41e78aab028a 0x57c2b083170fc6) (w 0x1fd41158efb0372 0x13cc6bb82750fd2 0x8ae3f887f3096e 0x1bbc4ab856111d1))) (q (q (w 0xc1a18bccbd0f46 0xc5c77d83cf050e 0x150c2b285630fc2 0x1fc43fa87f30456) (w 0x13cc6bb82750fd2 0x196c0238e310aba 0x11e6bb86450c82 0x348c1f686090ad5)) (q (w 0x1d74051872d0ede 0x1fd43f18f510eca 0x1a9c023868d06a2 0x57c3f984f31aee) (w 0xee4555422b8fda 0x8ac0a981270312 0x1f8c3f987f51aee 0xe341308e3084eb))))) (q (q (q (q (w 0xaf414385c51a16 0x3bec69181b90bfe 0x1fd42b082750146 0x11c560868d0d12) (w 0x12dc27986a71aee 0x38c2130c7f10fe6 0x1a9c5608fc11512 0x14f42ae8260862f)) (q (w 0x13cc6bb8047062e 0x25b4741863c84c3 0x18ec3538ac102be 0xe43ee431f862e) (w 0xe631d80b91442 0xec419e8d530d39 0x12bc274816b0c1e 0x1fc43f1822b02a6))) (q (q (w 0xe43f5853d06a2 0x38b43f9831f1582 0x1a3418b82610c76 0x13cc6bb86a7008e) (w 0x8ae2b081270fda 0x12bc58282e50c1d 0x1f8c1dc827502a6 0xe43f5853d06a2)) (q (w 0x1a9c3468ac1062e 0x35dc0238261063e 0x8ac3f487f309e6 0x1e5c21e422b8ac2) (w 0x148c292860f05ae 0x2b0418b82610456 0x13cc35380470d1a 0x3cc01240479aee)))) (q (q (q (w 0x346c22189ba8457 0xb3c16e4261803a 0x9d616c8e4f155a 0xe641c86410071) (w 0x9b435b8709054e 0x11c27e8025003a 0x1a216ec4f31aee 0x360471f40398072)) (q (w 0x94c1304317955a 0x8ac1368709004a 0x13cc27e8025003a 0x3ca115c0471aee) (w 0x152a079cd7709e6 0x1ae43b38365033e 0x1c9420282ed06c2 0x243c7a986e508ce))) (q (q (w 0xfaa0cfc0ef046a 0xed4392839b051e 0x3374487819f0dca 0x3bc46d8855113e) (w 0x1e742c8419f905e 0x243c6fd86e706a2 0x20bc0a988bf0d4e 0x9d2130c87505d2)) (q (w 0x67c09382610396 0x13fc6bb84f30d4e 0x3bc46684b709ee 0x22fc0238561105e) (w 0x378465642618456 0x23842ff82bd139a 0x35dc1368a230146 0x3cc1298e3f09e6))))))) (q (q (q (q (q (q (w 0x15846bb84f304da 0x3ce11582611116 0x22fc0d0c1a107b9 0x11c2b0882f06b2) (w 0x98444580f310ea 0x98444580870456 0xc4c18b40f38456 0x3cc0e58cdd05b2)) (q (w 0x8ac2b082611116 0x3ce6bb84f30d4e 0x67c346831b19b5 0x22fc353896d098a) (w 0x23e41a88156833f 0x243c37287251072 0x222c46688bf01de 0x8ae161850482af))) (q (q (w 0x67c363882f02ae 0x22fc27f84f71116 0x11c2b082dd119a 0x35dc04f86a709e6) (w 0xb620abc55d01e6 0x1b1c0ab8cdd1b02 0x13cc353888b033e 0x23346bb809f0ac2)) (q (w 0xb7445f84f709fe 0xe4023855d01e6 0x35dc2ae80f3013e 0xa1c238404789e6) (w 0xd2c3c040f38d4e 0x67e60e88d882af 0x7422183cf02d9 0xec43228d6c84c3)))) (q (q (q (w 0x203c2a18c590f62 0x7445e8b0104c2 0x226c1b4891f118e 0x232c2ae88bf024e) (w 0xb94322862684c3 0x14f440e898516aa 0x1d4c79c81a50282 0x3bc3778ac70f3a)) (q (w 0x280441d87590ea2 0x49c47288d90ac2 0x1862136c04704c2 0x1b6c1d54275896e) (w 0x53c147c72d0dde 0xaf63c38aeb0ef6 0xaf424885ed1579 0x233c416888911aa))) (q (q (w 0xda448f827510a2 0x220a176c10705bb 0xb74066c827019a 0x1584023812705da) (w 0x1bc5d58cf685bb 0x14f435385ed16ce 0x161c1ba853d162a 0x12dc5c98803103e)) (q (w 0x17b4515406f905a 0x209c037865512fe 0x4341b48837024e 0x3bc0938e4d104e) (w 0x11c130826d05ba 0x120c636406f8ac2 0x11c16ec5ed157a 0xda448f827511aa))))) (q (q (q (q (w 0x261c48242ed808e 0x49c17681070caa 0x1bc136804704c2 0x20dc1b482dc85db) (w 0xbb40778827021a 0x9b40238261024e 0x1d62037c56100de 0xda42768151051e)) (q (w 0x227c25b80ef136a 0x236c4668561105e 0x49c136806f10aa 0x1be2ae804704c2) (w 0x6e417287210079 0x243c0a08897130a 0x2544377881d1632 0x280441d80f10eb2))) (q (q (w 0x23cc43388810ac2 0x1bc012804711b2 0x26842488672807b 0x2222086ce2b057a) (w 0x21cc46a810d05ba 0x9d442888cf105a 0x11c386891f004a 0x6e4435410d8772)) (q (w 0x208c43989b502a6 0x986012835f0e42 0x15ec08888410031 0x26d4117851902a6) (w 0x44625b87531e72 0x1bec3c3846b0165 0x222471587130eee 0x44442888cf10e6)))) (q (q (q (w 0x4465318c1c8167 0x2cc411882d104a 0x228479c8018845f 0x209c44e884510da) (w 0x98411783990372 0x9402383b9021a 0xf62b0803d00de 0x1b5437783ab010d)) (q (w 0x1b843ac888b0e4a 0xd7c24a815302a2 0x21d44da83bf0772 0x23342b0882f11ca) (w 0x11c01e885511b6 0x319201ec06f004a 0x1be45c844707a6 0xc1201ec55d0079))) (q (q (w 0x4366f68759010e 0x49c0d4835f0aba 0x239466e81d701de 0xf0c0298561105e) (w 0x23ba01ec047007a 0x3e8c09041d7879e 0x1b4c1cf80d5076a 0x1c1c187840505de)) (q (w 0xe5425884b908d6 0x10bc27683610ad2 0x1b5c4d987250ede 0x1b943ca8aeb0e32) (w 0x6940a986e70dd2 0x219c4798331112e 0x3bc36781271156 0x75a06ac83b11b2)))))) (q (q (q (q (q (w 0x207406a81a59602 0x232c41d80ef0d9e 0x33206ac56111b2 0x49c083882701de) (w 0x3bc028422f803a 0x1cb40754051906e 0x1a0c3c383b10ef6 0x17b455e84910946)) (q (w 0x7402880eb86d2 0x2352028c369123e 0x74028826181d6 0x8bc1b48047123e) (w 0x14601e804701aa 0x8be32284af0f19 0x150c0a287b115ea 0x5140eb880e828b))) (q (q (w 0x226c45e882b06d2 0x8bc5544145824e 0x1cc43ac87b70d02 0xbea0ebc36905fe) (w 0x2c040a281d701d6 0x5140d280b4828b 0xf406a812700a2 0x1462ae8561008e)) (q (w 0x108448e8a930cd5 0x54c48789b70dd2 0x158441740d581de 0x22fc117c0d5028b) (w 0x49c44f88e506d2 0x3c944db426d919a 0x20bc0778153121e 0xa3e45f88df0ac2)))) (q (q (q (w 0xf4023888b04da 0x49c44f88e506d2 0x512136c051119a 0x22fc01e826d03ae) (w 0x49c028889f11ca 0x158466e40518aba 0x1460288127028b 0x23ea0ebc5750b4d)) (q (w 0x108411c859305ea 0x9b60a98b09135e 0x3dea15ec5611075 0x54c39589af0112) (w 0x3c42b0883b0006 0x23cc4338881112e 0x1c34012804711b2 0x60c00c42ed80a2))) (q (q (w 0x223444388250033 0x78a177c86b1082 0x9407588370e16 0x247c01e826107c2) (w 0x1c34023802505da 0x28ba130c56100a2 0xf643ef86a11af6 0x1dbc2b4853d17ee)) (q (w 0x9b4372881d06a2 0xaf446c890f0d9e 0x2204455889701e2 0x162c2de426d804a) (w 0xd2c20587890c0a 0x13b42b484b10a82 0x24744d9876f085e 0x1ba4372879515d6))))) (q (q (q (q (w 0x21ac411890f02a6 0xd7c1b5887710e6 0x1e54402887a857b 0x243c0a980d50dd2) (w 0xaf4439886b1046 0x7ac48e8b2481ab 0xbb648781530dd2 0x992141c5ed0505)) (q (w 0x20c46c888350d46 0x35415e82ef05da 0x6c2694265804a 0x1dbc09183390ad2) (w 0x1d3c0a786db0e2a 0xdb45848bb50eb2 0x75e35381d68037 0x10840eb86a311a5))) (q (q (w 0x233c41688890036 0xaf406a826510a2 0x35601280470772 0x2aa418c8439026d) (w 0x4840918569164a 0x1d3c36d876f0f5e 0x3c41b68add0eb2 0x9b42b080d48247)) (q (w 0x984028803d008e 0xc39584aa81ab 0x23cc43388811076 0x21f2130c70d11b2) (w 0x9b648f802501d6 0x1b9407583dd05f5 0x9b401284ab0e4a 0x35401e804704c2)))) (q (q (q (w 0x3ae2b080510e1a 0x2272130c1e305f5 0x6e4455426d8372 0x3540288696857b) (w 0x6441342ef81d6 0xd7c42288a1016a 0xbbc2b083990372 0x3ac06a803d057a)) (q (w 0x6606a80eb04da 0x2334445822f051d 0x35643a835f004a 0x21d401281a1105d) (w 0xd7c06a8561010e 0x11c00c88e510ea 0x15a200cc051007a 0x1dbc0908007030a))) (q (q (w 0x1d643a786ef0db6 0xdb458489f70036 0x157400c400786be 0x29200dc0530033) (w 0x14e2ff88e1094e 0x8cc19b82e50cdd 0x12c3ac80730e2a 0x10a421284850412)) (q (w 0x237c2ba81d70842 0x337416c8e4f00a6 0xd7c07881cb0d4e 0x640d4801b11ca) (w 0x11c01e8051004a 0x2c040b640198ac2 0x243c0a087eb079e 0x1c343ac86ef0362)))))))) (q (q (q (q (q (q (q (w 0x1fc44008275183a 0x6402386cf0fc2 0x18144bc87fc8037 0x12c42a0840b0b62) (w 0x10bc24884ed0ad2 0x2bac48e89b30ede 0x54c37486e5136e 0x19141ff403d921e)) (q (w 0xeb4172887f066e 0x1c840f58141130a 0x1fac1e781a50fd2 0x20043fb801b007a) (w 0x1b3c3f087ed0fe2 0x6e00c80470fe6 0x14f45dc84cf0aed 0x54c5c98af50fc2))) (q (q (w 0x12dc02386a70fd6 0x2a72025c0190fe2 0xbf42a78ef70436 0xd2402587051602) (w 0x39c35383510656 0x12e1dc80190fc6 0x1f8449685570969 0x2af45c984910986)) (q (w 0x1ff416e85ed0fd6 0x11c25b804b123e 0x643f687f11002 0x150c1db84068097) (w 0x90c6dc40518d4e 0x1f943fb86b1051a 0x13412687e680a7 0xd2418080530812)))) (q (q (q (w 0xd441b383630656 0x39c40087e50d4e 0x1f8c07d80f50772 0x2d2a026c0190fe2) (w 0x15b4341877b0762 0x17b455e84910946 0x12c026891f0ffa 0x643f68801008e)) (q (w 0x1fb43fa82930036 0x6e00c87f30fc6 0x1aec4d984d909d9 0x136374804b923a) (w 0x6e2b0855d0035 0xf470d860d0dcd 0x1f8c1dc895702a6 0x11c2ae85610fe6))) (q (q (w 0x49c3f488010fe2 0x6c0dc87eb0fea 0xe4472740198032 0x640e5856105b2) (w 0x1cb44ef40198036 0x15d446f401b92e6 0xd4400d877b0ad2 0xa9c29e86e30c76)) (q (w 0x6402386a70c82 0x43c14c8e208037 0x32b429c8e250182 0x14e35380c8807b) (w 0x3aaa039c53d054d 0x643538641079a 0x93c2e840a5871a 0x3aac2258b67024a))))) (q (q (q (q (w 0x309c32d84730dc6 0x30600c86a70ba6 0x1fe4009810f0ded 0x3c7c71240c98d4e) (w 0xdc406040d5823e 0x640d782530192 0x3261bd84ce8183 0x30600c80c10d4e)) (q (w 0x3462075c1af0079 0x3ae06080eb0caa 0x47e118824f00d5 0x48632a846d1e59) (w 0x337c092c5ff11a9 0x19540908eeb11a6 0x6402380eb023e 0x306060801d01de))) (q (q (w 0x1b1c2c3801b020d 0x6404f86a700a6 0x3ae39e8f2c8037 0x6402380730ad1) (w 0x237c39e829e80e7 0x243c49980728243 0x1cf4092407381de 0x3ac090807311a6)) (q (w 0x27c35380530d8e 0x30400e801b0032 0x2b1c0a883aa8037 0x1cb437786db06b2) (w 0x21ac4418841111a 0x3bc60e8eeb0eb2 0x1afc39283aa80e7 0x1c4c4d0814f0db2)))) (q (q (q (w 0xd641748e2b160a 0x233c44e88731112 0x1ce077807310a2 0x11c00e801b002e) (w 0x2a640e240c18032 0xc3bd8713024b 0x223473483590ad2 0x222c4418f2d1082)) (q (w 0xe00e80ef10d6 0xcda066c0cd113d 0x1a34172813306b2 0x13b425782d70b76) (w 0x11c35386bb1366 0xa0a8c019098a 0xe00e80ef121e 0x321449384c90755))) (q (q (w 0x214446788731112 0x3bc0da8ac700aa 0x54439486e90006 0x3bc0d780c1019a) (w 0x11c00e801b00e6 0x15614b86c68007 0xe3435382cb0d8d 0x6c039809f0006)) (q (w 0xe00c8047003a 0x6e129837101a9 0x43c2bf40738032 0x1cc13380c18026) (w 0xf2039c01904a6 0x6bc03981af023e 0x43c05f8de680e7 0xdc417983491f52)))))) (q (q (q (q (q (w 0x2fe00c82530d4e 0x33617382430ba5 0x2fc066837b0181 0x2fe0d7801904a6) (w 0x1cc05f86551a2d 0x1c0425540738006 0x1b944d9872517b6 0x3cc09983dd0dd2)) (q (w 0x940018019008e 0x166a05fc07316d2 0xa1c1838a77079e 0x1cc00180bf0183) (w 0x2b9c34940bf835e 0xc53580be819b 0x294363407380e6 0x14c47e86c6814b))) (q (q (w 0x2fe00c809f0d4e 0x1f7462386c301e5 0x1a9c05f80a505f2 0x64039809f0006) (w 0x1ce01184128007 0x2092001c55d0005 0x1d6438a8b6d1c56 0xee41ac8b570ea6)) (q (w 0x12dc417801b1046 0x1ac01e401b9056 0x641338cf7049e 0xef419c403d8ac2) (w 0xfa41f68e2b066e 0x3ce43ac872d0e2a 0x208c1dc835916ae 0x20bc25b801b007a)))) (q (q (q (w 0x20c440f882719ca 0x6402385611056 0x337c067401b8006 0x158441a85ff106e) (w 0xc00c801b0caa 0x131437983148037 0xc8c371403d9852 0x1314353803d1ada)) (q (w 0x33c00c403d8032 0x158417d873d05f6 0xe0a280030036 0x6e4118eeb10d5) (w 0x210c1ec83811d59 0x643538eeb0cfe 0x30743ac86ef0372 0x2960938025008e))) (q (q (w 0x33dc4748a9f1279 0x49c1dc80a5105e 0x2e8a052c01901ca 0x196431185130ae2) (w 0xe1c2e3868b0c8a 0x1d443ce80a5186a 0x11c35384b7183a 0x49c1dc80250032)) (q (w 0x6435382da814b 0x21946bd87ca817f 0x3bac33f888b1126 0x1d3c3b787590dde) (w 0x33e0938025183a 0x33c4178c5f0ea5 0x9402380a507ae 0x6407281270772))))) (q (q (q (q (w 0xb0c75f40a58372 0x21cc44482af0592 0x6e405f80a5105a 0xc09383b90032) (w 0x640938186814b 0x15840528003019f 0x35605f8002814b 0x62052c55d0149)) (q (w 0xabc43940ef81ca 0x33b416488ed1dd6 0x6402380cd1e5a 0x3bc09383b9004a) (w 0xc06a85610456 0x1b1a052c55d014a 0x1a9c04f80bf0456 0x157405280030032))) (q (q (w 0x360476d8f64814b 0x640c482d91c9e 0x158405281cb0006 0x150c54a87e08007) (w 0x1f9400c805d0a7a 0xc3f987f10b0e 0x3bac3f540a5808e 0x38c413383b90182)) (q (w 0x14f42a187e11772 0x11c3f980a500ba 0x57c3fa87e50032 0xc2b087e30fe2) (w 0x154a052c55d0b0e 0x29432a80191742 0x2fc2ff87fc817f 0x29600180a50ff6)))) (q (q (q (w 0x2fe05280170031 0x27c05f82971c61 0x2fe0018019014a 0x2942ff803d0ff9) (w 0xf600180bf0ff6 0xf42ff86350ff9 0x1fec00c80a5013e 0xf62ae8003017e)) (q (w 0x1fc477581b90fd5 0x2942ae87f2814b 0x15843f181890772 0xc3fa8019008e) (w 0xf2023c03d024e 0xe92023c047019e 0xc02387fb0bfe 0xf72001c019007a))) (q (q (w 0xc9c31a4019809a 0x1bfa01ecb29128a 0x136120804784b2 0x13cc052c9250005) (w 0x33e49188cc817f 0x35671583e304bd 0x18c2077c38319ad 0x1d6c15987ab069e)) (q (w 0x43e001824f13f2 0x29ba08fc7251041 0x1ca441041458be6 0x7415180ae82a3) (w 0xde442140af8006 0x253c00186a71356 0x27f44d5415f8e7a 0x36c353892b112e))))))) (q (q (q (q (q (q (w 0xd3c318815f0496 0x36e001824f020e 0x1abc43580fd04e9 0x222449588971106) (w 0x39a402e4107804a 0x57e27d8873107a 0x2f6a00cc0fd0031 0xf7400c86e91366)) (q (w 0x31044c7401981fa 0x21cc41e805d0a7a 0xa1c01684fb0032 0x942ae8587020e) (w 0x12c0cf401981b6 0x26cc5ed804b9366 0x368c318806a81b7 0x41e1278003069e))) (q (q (w 0xc353816d8ed6 0xe5455541858732 0x3f425b815311e6 0x272452c84fb09f2) (w 0x57c44041878866 0x23640a8889c82bf 0x10cc07e8eeb01b6 0x54616682e081b7)) (q (w 0x201c29e8b1518ca 0x57c25b8b9300ba 0x61c06d8873107a 0x10cc2ae85870c02) (w 0x36e3018019030a 0x12dc4ab8e5d0dd1 0x272452c80fd05d2 0x15c414841898866)))) (q (q (q (w 0x29640c482e9096e 0x10220c4c4331392 0x126c1ca8aed00f2 0x80411987c9085a) (w 0x51434f81390cbe 0x21dc00183db01ba 0x324209cc53d107a 0x1914042869b0bb2)) (q (w 0x1e7c34a86230842 0x15c42b086a71366 0x2aec02c8fbc810b 0x1ba43b987610366) (w 0x21467c869480b3 0x319412380591366 0x14f41a88bb90272 0x39c07a80fb100e))) (q (q (w 0x6c5c9805d123e 0x20f4628887d096e 0x21cc440886d0266 0xe642b085870d4e) (w 0x160446a40598866 0x3bac46c889d0273 0x15740c4805901fa 0x36c00c81850866)) (q (w 0x222c05681068033 0x1641cc816c80b3 0x3baa02cc0030d4e 0x23340d0888b0312) (w 0x1bb445f887501fa 0x157400c889f00b2 0xdf46eb8da28033 0x54401e40598006))))) (q (q (q (q (w 0x105c2618df6807b 0xf6001803d0a1a 0x1a9c11c8597193d 0x210c5e18d190ae2) (w 0x21ac25b80fd014a 0x2fa4012855d1112 0x30206dc00309e6 0x306079830714ea)) (q (w 0x158427980db050e 0x1e9c5f240db8aba 0x1e741ca830f0e5e 0x14fc1068751092e) (w 0x17407e852d0a82 0x21044358893096e 0x41e4418889111a 0x3cc02e8c41060d))) (q (q (w 0x944398133107a 0xeec2a4416d850e 0xc3c71b83eb0ed2 0xd4c1ab846b0c12) (w 0x15b4259842f11aa 0x30745ed84ab0ad2 0x1dbc460852d0d2a 0x1b943ce89b30e4a)) (q (w 0x3f41ee86e70dd2 0x161c06d810702da 0x94338855d0ac2 0xc1a06dc03d00b2) (w 0x13cc060410794ea 0xf7437489b30a5a 0x222c43a84b7050e 0x15742b080db119a)))) (q (q (q (w 0x30600c8059004a 0x191457b8a7519dd 0x165c2f2868908a2 0x1a9c68c85f50ae2) (w 0x319406dcbc304fe 0x157443984b7014a 0xc5f48059004a 0x1ba42b88e5c82db)) (q (w 0x3f425b89570522 0xecc2a8418585d2 0x1f4c15b849b07d6 0x268439286910562) (w 0x9fc5e182390676 0x233c46a80bf1d7e 0xba40c2889d10a2 0x13cc5f4816d01fa))) (q (q (w 0x942ae85870006 0x5b205fc03d00b2 0x2a520b6c0590266 0x53c039419f883a) (w 0x2fd434a8abb0296 0x1afc3ab87770362 0x14741f5407381fa 0x38ac06a835306ae)) (q (w 0x1cac389871d0f42 0x214446788d500e6 0x3f41748185113a 0x15842c380bf02da) (w 0x16401286710aba 0x61443a403d807a 0x1574060803d119a 0x6600c8059004a)))))) (q (q (q (q (q (w 0x2b41e78b9719d5 0xf62b0882512ba 0x544039cb6719ed 0xe64471891f106e) (w 0x150c4018bb9007a 0x207c2c3805d0a7a 0x20ac27d8ce5104e 0x20ec2b08019105e)) (q (w 0xa1201ec5610032 0x41c67b40bf86fa 0x2fc4ae8be901e6 0x2fe0018561104a) (w 0x257405f8937082d 0x33da05fc5610006 0x12dc5f480a501b6 0x1584001882b19ca))) (q (q (w 0xe72052c019007a 0x177c1d880850e36 0x17cc13b8cf719de 0x14f45d48937028a) (w 0x13cc20b805d08ae 0x16441182e9014a 0x15742c38003017e 0x339425b882f103e)) (q (w 0xf42b080191056 0x2b42e6828a8033 0xf62b080191ede 0x397413b871b0745) (w 0xa4422885710bd2 0x3f430382e91f7a 0x33ec0d484b702a6 0xf400a855d021e)))) (q (q (q (w 0x15846b285e70786 0x67c34940858032 0x2962b88ba313ae 0x6a425b82e90522) (w 0x157402c8cfb0d22 0x3dbc1e1803d002a 0x2142b080190bce 0x384c2b98c70807b)) (q (w 0xb4c2538c190fae 0x1a5451f8db6810b 0x1efc11c87570f5e 0x1a9c70c831d0f42) (w 0x36da056c4fb0ac2 0x1d5c3d780270b72 0x1d044b587131342 0x8dc64b87810472))) (q (q (w 0x21441b80ad0ae2 0x13ec52f81a905d2 0x161c3538d65021e 0x209c4818015105e) (w 0x12dc2b085e70aba 0x641e1803d19ca 0x2fa44928692804f 0x31aa056c00309e6)) (q (w 0x3bc6ec84170f66 0x108436e86930706 0x2b46c9869501ce 0x158470c87a10eae) (w 0x1a442ae83c30396 0xc02c81a905d2 0x33943488027014a 0x240c00a85e71ede))))) (q (q (q (q (w 0x158400c803d104e 0x9e05780248033 0x32bc31a81031c65 0xc4201ec0030c62) (w 0x172413c405981fa 0x137431c864d0d1a 0x1a9c5e584170562 0x2d9c2c140a58006)) (q (w 0x35bc01e40ad8bda 0x6432a86a70ed6 0x163c41a403d8006 0x12dc57b8c23159e) (w 0x21cc1ad8abc815f 0x2bc44e8a5911b2 0x4ec32280e7057e 0x85c1ed80dd1ada))) (q (q (w 0x1684227853d17da 0x2f444bc8aa3015a 0x114424183c10aa6 0x15842f68a4d12fe) (w 0x337c0138ba10aba 0xc00c86551ade 0x6432a8987007a 0x1a9c1bc84ce807b)) (q (w 0x18c406686930006 0x1e4a056cd6f0006 0x20da057c4fb1ce6 0x209c41d8d71123e) (w 0x3062f586e6817f 0x54c4e5895701fa 0x346401384b7015a 0x6432a8d6f007a)))) (q (q (q (w 0x6401e856111da 0x35607e8eea804f 0x6401e80271e59 0x6401e855d027e) (w 0x3e6c01f8096804f 0xf2417182551762 0x120c1168c6115d2 0xa1c69a80cd0562)) (q (w 0xf468c80ad004e 0x1954001855d0ac2 0x29404240278032 0xf63488ba105a6) (w 0x2c473a85ff027a 0x9c00c86550ac2 0x17fc01e88e0807f 0xfc46f85610bce))) (q (q (w 0x6600c8655004e 0x9e00c812700dd 0x167c01ecd211555 0x9425b802701fa) (w 0x9e2268019024e 0x21cc5ae859f1111 0x29542ae844d004e 0xc08982d102a2)) (q (w 0x131a013c019024e 0x6243ae818b0ede 0xc2a18b930d92 0x49c43a8025096e) (w 0x3a14632403f8032 0x320c6b082031ed6 0xc435803f100e 0xf201fc019024e))))))))) (q (q (q (q (q (q (q (q (w 0x3a14421403d889a 0x320c6b082031ed6 0xfc07e8185007a 0x49c01284b70006) (w 0x6e400c403d8032 0x13cc4928188807f 0xb3c3b78ebf0902 0x167c37282c90586)) (q (w 0x2334001844d0cfe 0x49c439888916ba 0x3a1475f40978032 0x320c6b082031ed6) (w 0xfc01e88d5012e 0x9e01380190006 0xf65588af909b9 0xfe1678c7f040e))) (q (q (w 0x32013c55d004d 0x73c6b0800d8026 0xc0e58971152e 0x4c167803c8027) (w 0x9c01ec1cb12e2 0x9e0d780190006 0xa0a04bc1e50005 0x19541158ba1014a)) (q (w 0x29600c82d1004e 0xa6c50383891e51 0xb4415884dd1452 0x293c02c40ad8006) (w 0x1ba438c86bb0746 0x272c58c82e90dce 0x49c012844d1e5a 0x33605280270032)))) (q (q (q (w 0x3584101897119d9 0x9c00c80cd1906 0x9e2ae80a50006 0x296158829b09b9) (w 0x9a01ec03d0005 0x6bc00c803d0372 0x13ec492883a804f 0x200c25b8b9309e6)) (q (w 0x94417882d104a 0x646418027024e 0xc00c823f0006 0x84c5f48d82807b) (w 0x13cc27d87631076 0x12dc5068b930d92 0x208c0c088251006 0x942b0882f105a))) (q (q (w 0xc0138019024e 0x270c41d40cd807a 0x20bc41688251006 0xb44056854701ca) (w 0x9c00c8127004a 0xf6066803d0006 0x9c01e856111d9 0x15840c0403d819a)) (q (w 0xc0138019007a 0xa7416a403d8aba 0xc0138019105e 0x4a056c03d0ac2) (w 0x72c056855f0292 0xc0138019007a 0xd1a009c0190372 0x1a9c127836f05ee))))) (q (q (q (q (w 0xd200cc0130006 0x202444b895109e6 0x222c444886b110e 0x9e00e80130006) (w 0x27241db85431339 0xbb201ec44d100e 0x3f4316881d09f6 0x8544798418815b)) (q (w 0x5d41ad83eb0e22 0x7441db854312a2 0x1b9436f8725015a 0xf407e8b190dce) (w 0xf6226801d0026 0x204446c835b03a1 0x74440940ad90e6 0x2b401e88750dda))) (q (q (w 0x9c00b803d803a 0x2b600980b50032 0x1b3c073806b1959 0x6ac445824f1256) (w 0x33600988891012 0x93c009806b0215 0x37648b8da281b7 0x207427d891f06a2)) (q (w 0x4c05a801d1032 0x23cc3a140ef8006 0x1e4c02f849301e7 0x1c4427d84f509f2) (w 0x39c3678309159e 0x3bc1db8543144a 0x33422680b5003a 0x41e00980ad01b6)))) (q (q (q (w 0x289439280e70cf9 0x42e40983b71f42 0x247c08483511b45 0x235446c8a59144a) (w 0x740778107076e 0x2b406680db0216 0xc00980b5089a 0x14e43d582b4819b)) (q (w 0x4c12780cd013e 0x221c44b40cd815a 0x3be01e80db90d6 0x3360668013016a) (w 0x2b4066809f00a9 0x16ea02ac0130d4e 0x53417b80490b46 0x2b600980030d4e))) (q (q (w 0x1b3c42180e71c65 0x2224404892b01d6 0x1b1a066c0031116 0x4c35385b31a2a) (w 0x205c2ff881881d7 0x13ec02f80f2820f 0xc2421a84650962 0x1c4455586cf159e)) (q (w 0x13ec00f40f38a86 0x39c44880510d7e 0xedc00e86a701e6 0x3cc42268107027e) (w 0xb2a00fc0cd01d6 0xdf404f86c70026 0x4c35380ad003e 0x130c635401f8006)))))) (q (q (q (q (q (w 0x1a2c58485d10842 0x4cc287850d082e 0xe0c01a84c509e6 0xc1168027007a) (w 0x7c353844d003a 0x9e00980b500aa 0x2d402a801f01dd 0x2a941c5401f8026)) (q (w 0x7c04f86c70a0a 0x7e00986a7004e 0x93c00c8013025d 0x2c3c6d140278d4e) (w 0xc353802706f2 0xad41448224804f 0x38cc58782430206 0x298201ec0030d4e))) (q (q (w 0x1467538ef708c6 0xc3538103067e 0x14202acbc3049a 0x4c35383490602) (w 0x14602a8bc3049a 0x1fc2ff893b1435 0x109c3958ea70eee 0xadc16282a507da)) (q (w 0x2f0c12681210026 0x9fc158805106a2 0x1c2c0a9812c80a3 0x1a9c01e86c700a2) (w 0x9c05680eb1e5a 0x2b407589050026 0xdf41654027804e 0x1a9c04f86c70006)))) (q (q (q (w 0x9e013801300a6 0x70201ec7150249 0x4c4f280518b46 0x91c1398c4e80a7) (w 0x1a9c2ba8d190d8e 0x7c02980558026 0x14b428b89d480ff 0x31401e87590ef6)) (q (w 0x225c357892b01fa 0x222c4358883111a 0x306a05ac01d0026 0x272c0578e1f01fa) (w 0x175c2ec85ed18ba 0x168c20e863b0c3e 0x54c00989e507b6 0x1b1c1668282818b))) (q (q (w 0x33635380131a2a 0x24142ff858111f5 0x33405781e31396 0x74009801f018a) (w 0x9c05a815300fe 0x1b9408f88e0818b 0x237c47289570bfe 0x2d4062889f10ea)) (q (w 0x1fe03f8027003a 0x275421784cd04f9 0x1dec277852d0ada 0x29641ad803d0eb2) (w 0x23344398b5d11b2 0x7403f889d119e 0x9e013801f0306 0x51a00bc013002d))))) (q (q (q (q (w 0xa9c2fe841d082e 0x5c36380130006 0x143c0cf40178d4e 0xf60098003006a) (w 0xf4363801311f1 0x1a9c00f8027013e 0x1a44363401f8026 0x1a9c3ad80ad004f)) (q (w 0x3dba01ec5e70026 0x1eca029c01f00a6 0x6b404d89bd037e 0xe3c0388a750346) (w 0xe5c12387f901ae 0x7546a082b10566 0x179c7b781cb00a6 0x14e00f803d0006))) (q (q (w 0x175c70f85d918b9 0x187c20e863b0f66 0x27941ed85a30666 0x82c43840718026) (w 0x1b1c0c686430aae 0x4c7b786a704fe 0xc2f381d50562 0x3dbc01e805300e2)) (q (w 0x3dba01ec01f0bce 0xf404f801f002e 0xb4c6cc40178026 0x1434587b30ba2) (w 0x13141c1850f0a1a 0x27c00186a7006a 0x27c00b80270026 0x1a9c00f85e7007a)))) (q (q (q (w 0x150c22e40058026 0x5e4178827076e 0x7e00280131b21 0x4c17d80ad01d5) (w 0x168c1ed8d6c804f 0x5c40180cd007b 0x4c00f82fb004e 0x1400e8825105a)) (q (w 0x179c04282fa802f 0x5e0028013002e 0x143c3458fc30ba1 0x8c401a84c50706) (w 0x27c33880030d4e 0x1cf417d40278026 0x1400f802719ee 0x160098017013e))) (q (q (w 0x14009805113b9 0x25c4363401780aa 0x2d0a00fcd610406 0x175c07084e1005e) (w 0x18ec103861f1976 0x32041e985a317da 0xdfc641801313ba 0x1400b80970006)) (q (w 0x9c00b80cc804f 0x41c4a889ca805f 0x5c00e813f015e 0x3cc40028127005e) (w 0x9c00f802f002e 0x1400180130d4e 0x25c4cb8cf6803f 0xa0c00181811a8a))))))) (q (q (q (q (q (q (w 0x4c00f82fb05a2 0x394002401f800a 0x143c2e84027803e 0x8ac36380351312) (w 0x27c3538017004e 0xc0028013003e 0x1ac3bf40058ac2 0x5e009824f0032)) (q (w 0x1400985750a5d 0x5e00b881a8033 0x351400c832d0d8d 0x6600280130d4e) (w 0x1400c8013002d 0x190405c83f0802f 0x66009809f0072 0x1240be8585141d))) (q (q (w 0x114c62385bb018e 0x1a9c116823105f2 0x1cfa00fc0130006 0x9e13d801314ea) (w 0x2841508e3502f9 0x9ec0138a0f0562 0x7c00986a70d8e 0x158400b800515ce)) (q (w 0xbe41e383e4802f 0x6443d6401f8026 0xc2fe86a10326 0x89c15a80310796) (w 0xf2c71a8633071e 0x9c15882a50502 0x7c35386c704f6 0x640098005002e)))) (q (q (q (w 0x2b9c0028017003e 0x157400281b9000a 0x1659288f28007 0x195a009c3b703b9) (w 0xc5ad40178006 0x7e07e801c8033 0x121a013c1af19f5 0x114424889b31466)) (q (w 0x25947ed8aed0dd2 0xbe00184b702a6 0x12a01ac0030d51 0x208407e87291256) (w 0x74441889710d6 0x14f45dc88068073 0x57c02e8b9318ca 0x85417488751392))) (q (q (w 0x1be43bc82370522 0x12dc30185871a8a 0x12600c801d0072 0x13ec174835b1bf5) (w 0x3714246404b9392 0xed45b040518006 0x102412c82b902b2 0x1dec03c872d00a7)) (q (w 0x12442538c0d0f92 0x3d407d802f00a2 0x3bac43a8877107a 0x54c0d7804b01aa) (w 0x13ec06a4055896e 0x1fe001850080e3 0x12600180490a01 0x36dc606843704c5))))) (q (q (q (q (w 0xd6c42888cd14b2 0x12ec1f683b511b2 0x26843bb87250f5e 0x161c00e8b350e26) (w 0x227446c835b0c06 0x222400c887305d2 0x12600185010092 0x1240d784e30bcd)) (q (w 0x279458a8e3e810b 0x33f204bc64b008a 0x192c02289e5162a 0x3ef4228848a8137) (w 0x3594067809f8c0e 0x179c2538027002a 0xf0c04281a9035e 0x286001804903be))) (q (q (w 0xa54441809f1155 0x179c25380270142 0xf0c04281a9035e 0x3dba013c0030092) (w 0x179c01381df012e 0x3dbc04d8049035e 0x6bc02485e7004e 0x12627d801c804f)) (q (w 0x35f42754085923e 0x25e00c802710fa 0x225c357891f1115 0x22c0c3409b9256) (w 0x7425b80d50522 0x22e44082e911ca 0x6404b809b0b0e 0x15043ae89a4813f)))) (q (q (q (w 0x1dbc03d807901ea 0x30340178eeb00ba 0x20f424d801d1392 0x161c1ad86ed0552) (w 0x72017c09b02a6 0x1f243ea807b8b02 0x3f46bd88748143 0x1ddc487801d0096)) (q (w 0xfb4392872b0dca 0x6bc01780a10582 0x2a6a017c09b02a6 0x39c3d9880701be) (w 0x12dc77580511726 0x1bb4099801d1392 0x54c1a8835b0e1a 0x35448f88748143))) (q (q (w 0xbc050801d0096 0x25c04d8153013e 0x21ca017c019035e 0x236446a88cd00f6) (w 0xbe00c8027005e 0x93c6d1836f00d5 0x12e2f38cdd16f6 0x32fc247406b835e)) (q (w 0x148438984510eae 0x1bb407e86071c56 0x33c25b806b0352 0x6bc00a8d6519f6) (w 0xc01781df0786 0x21b4038801c802b 0x220c44e889f034e 0x540138130805f)))))) (q (q (q (q (q (w 0x37c08d808c80d7 0x179c44f848b04de 0x1144001853d19ba 0x6a43038e1b1f7a) (w 0xbc1e18f6f00d6 0xa5444188ab114e 0x9c0d78015113a 0x26c449401580fe)) (q (w 0xbe3dd8b0c804f 0xc0a035c003181d 0x1ac265408d888a 0x25e22d808d811a) (w 0x351471f4015802a 0x121a04dcb67162a 0x27e0018425094a 0x31d2050cd9b0689))) (q (q (w 0x24ac34984b71cd2 0x337c1d381b7003a 0x25fc22d888908a2 0xc44588970caa) (w 0x1134776851e815b 0x2b401c40b59112 0x5432a897f08b6 0xadc1558bc08073)) (q (w 0x39c1d1834105ca 0x1d9411a872d0d82 0x9dc0a98d73096e 0x14f4226899c8173) (w 0x3ddc5b382510762 0xe9c0db8a850d26 0x2e446c88cd14b2 0x17b466f8a4d003a)))) (q (q (q (w 0x19544bf845b08a2 0x150c7b640b98006 0x21cc02a801c818b 0x19544bf845b1102) (w 0x31440e40558172 0x1c94410868511b2 0x31e22683a30e2e 0x9dc0a984550039)) (q (w 0x19544bf8451149a 0x8f401d8bbe819b 0xe8c1ce830d0476 0x268438b869312d6) (w 0x208433b8725059a 0x214446788d911a6 0x15417480c7019a 0x114422d80390172))) (q (q (w 0x293466f897f04ee 0x7a201cc0150caa 0x259410786bf056e 0xe8c11d850a8077) (w 0x1564d0871712d6 0x3cb202fc05f0745 0x28205cc039002a 0x39c29e824914da)) (q (w 0x13ec25b8eeb15ea 0xe9c51a800b003a 0xea050c00302a6 0xee174815306b6) (w 0xadc04481ef0561 0xec02a872507da 0xed41d988eb11ee 0x4fc0a9835b03ba))))) (q (q (q (q (w 0x1c5c0b4403b85d2 0x150420240559342 0xfb430482bb0ad6 0x141c02a87250ede) (w 0x247c473885b0a06 0x7741d9803b0bfe 0x2844e582e906b6 0x195409f81531a32)) (q (w 0x5405c8f231e62 0x1e4c1a1403b8072 0x292c23e8421003a 0x156001845b088a) (w 0x137c65183b10251 0x5ec181847d095a 0x111440a82b70282 0x2c5868e8b0a76))) (q (q (w 0x9dc2ef8afb074e 0xc32a845b0bd2 0x1d64360841e8017 0x1ec02a8445161a) (w 0x3cb400589cb05d2 0xec79886551e46 0x2e01c8015035e 0x227a01cc0030919)) (q (w 0x2274066886d0142 0x19544bf8d1508b6 0x2c4558883002a 0x2e0058015120a) (w 0xc1d78a350699 0x6c43ff86a88077 0x21ac41087250dca 0x1244551407b8006)))) (q (q (q (w 0xc1d38c0d150a 0x2862208aa28113 0x25e2029c07900a5 0x303203cc5ed0142) (w 0xb3442140a19c16 0x195c435803d0cee 0x1eec24540b98006 0x1ec05c844d08b6)) (q (w 0x225c0058d150cae 0x1ee00180151e5a 0x130c20e864314b9 0x2e61668bd1081a) (w 0x2562063c03d1bca 0x23944ed801d0836 0x54c440886711e6 0x31c40e802f11b2))) (q (q (w 0xc79186571a2a 0x32d4041856a819b 0x106c39387711932 0x20e1db854300da) (w 0xf433b82cd1d7d 0x37e0a9844d18a2 0x20f43e48083100d 0xb4c3eb408390ee)) (q (w 0xf405c8dca81c3 0xd6c37688730106 0x1f22041c5ed01c2 0x3ec396883d00a6) (w 0x1dec2be80fd01ea 0x30344968aeb15da 0x14e27d8abd0922 0x14c43a8e631041)))))))) (q (q (q (q (w 0x17b406f80e10106 0x3454005807b002e 0x27fa029c01d002a 0x982041c95b0bfe) (w 0x3cc400e80af0b02 0x272c00580cd035e 0x4fc03d8153002a 0x1ec066801700a6)) (q (w 0xbc029c0150016 0xd4408b803a8173 0x1542c0891f1396 0x1dec3b786ef0e9e) (w 0x7479880a109f6 0x5403d80cd0172 0x2c7a01dc00b00a6 0x14e00181b10282))) (q (q (w 0x162c4ea81370ce9 0x24743b78355085e 0x1b941768b0915d6 0x255c27d80fd0dd2) (w 0x2c32b886d003a 0x229445588831142 0xec14a889d002a 0x15601d889f0006)) (q (w 0xc22d84bd0d59 0x12bc215886c80f7 0x3a244a1801d0122 0x1ec26187b30156) (w 0x292c58681410842 0x6bc004845b1096 0x5401d800b0006 0x3cdc01c400b80aa)))) (q (q (q (w 0xb4c253809d132a 0x6bc66e85e71e62 0x2c0ef81cb002a 0x274564889e8073) (w 0x179c25382d31832 0x72c01c88ab120a 0xc0d780150016 0xe60018b9c8017)) (q (w 0x1a4a01dc003186d 0x32202ac6910eb6 0x844026407b8cce 0x38ac0a5833b04b6) (w 0x24cc029404d85d2 0x11ac1a58b8680a7 0x15a4259842f0052 0x24a400284ef0ada))) (w 0xb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,39881261899389527615105452986928988191),(1,223),(2,2305136722375746114517990351792256367200468864481682964494),(3,11053721301619393815416615307103829986468274839574),(4,1794187),(5,136352328269855),(6,6641602578040927420449),(8,1035933478015516705),(9,299616248522718419313334919194),(10,1117019714067316767),(11,1499250),(12,1892535),(13,30908242691770971038228546022875070486),(14,1523798),(15,102258272624663),(18,1491030),(19,614090802119112987995527397408),(21,86748618348615918531379222),(22,136351992594552),(23,1974491),(26,246),(27,8523395666734004052001),(28,2040039),(29,2039991),(30,132503299137650),(31,12953264273),(32,12282028065),(33,8892195427575795556385),(34,132505983500321),(35,1328580582980009990),(36,102262702350425),(37,1040437079321067553),(38,51509917566327511716459643920892116998),(39,1121502422705201312),(40,7674255410613614952474),(41,7160232868880579611467456608198678),(42,12282396817),(43,182604401715974152846487372207239760386522989670301810),(44,93695994163116321102151711),(45,1414163272303001611),(46,2332729673507802052770283804442656),(47,11584893080700599877643),(48,4462657536922256616090412386558096),(49,131952066846832),(52,136903963377778),(53,15503802503),(54,8457992613195251348008216243159057),(55,72844901894745760142876726),(56,2454456317570696583682623694700575),(57,8892321530015300960286),(58,106112536551457),(59,16174817468),(60,1117025214175772871),(61,1121498574078943347),(62,284745856294081232413839851546),(63,1892466),(64,995382389537398817),(65,594280739175997852730553507899),(66,56219515233106182904676384),(67,12550144064),(68,58491062448876438067269704358505930784),(69,337596333221434927438732615581980894167071),(70,15503941834),(71,63173310847859545213141137),(73,6862900447730471485473),(75,1892571),(76,8855473088858600251425),(77,1085494518554533984),(79,127007150645393),(80,12987494182736882229280),(81,16712081624),(82,103915929862312),(83,87971601817753),(84,16376537181),(85,1080985971192316048),(86,614091105752520441807858253856),(87,9150666050920854003799),(88,9664471073),(89,163143958738434756716927394128416786034158370822496278),(90,104580127014836858540998687),(91,41044498714421345692917518365778706546),(93,136903963148402),(95,5030631850959625915637973905571870),(96,390663266723591464505920971921363331923990),(97,41377089686886698591635946963743227922),(98,29319808766378283138105373),(99,9150670522638670954610),(103,981886979790856219),(104,19647258443769736931442730),(105,779206302714044447),(106,284753715345052498620269723679),(108,8043492068447883051041),(109,74961444434292743049805882),(110,127005942538393),(112,16175169681),(113,135801901146166),(116,1085489569947107504),(118,127004331729034),(124,4503170349348655976491721879011392),(134,36225154568442048642972920447957671958),(136,284753715345052498620337020950),(137,132504104444057),(138,14698545350),(140,1040437077709955105),(141,4462647629774758982777711400591393),(142,5030513006901506387877722153680928),(145,164715609056293214608402239853931062886425),(147,1581239),(149,8043645193032022056987),(153,14564114486),(154,7121145858116127301663),(156,4868318083307114444611828096360480),(159,131956832157786),(170,14942272559708702466054),(171,1598832848935682120),(174,999886538987978891),(176,120409409445952),(181,19647258430245742634549270),(186,29318849468124207614500886),(192,869281600038445086),(202,14698619081),(203,594257162170635453520175955990),(204,7084261373319203307553),(205,58035080966592741019230241),(206,39881261899389527615064919489227513878),(208,56520492093217505175404575),(212,12214255649),(220,1581243),(221,106115221422225),(222,12766061183063787266077),(225,57124143319259579859337242),(230,12802558334100885135386),(231,86871888756769),(232,26296534919090934823247901),(233,1080950782457413665),(237,122060489244874),(240,851282596369686643),(243,105563586428961),(246,83572547919905),(249,87971601817739),(260,12618117929805699014681),(265,129362183934674533876162586),(268,1040434329803808883),(270,102815075917981),(271,124804368777350),(273,14905419600110310195234),(276,99515601338502),(277,1581229),(282,27506087995559712257204246),(283,23757373539),(290,10738720922),(292,56221802931153736387707026),(296,132504574402717),(299,8855256894083166822423),(300,1823976541990764550),(306,2431034426963968925084370586914464630252445718),(309,16711999647),(312,136903963287666),(325,1532058),(328,34760233285631685872205855),(329,83567246057496),(342,74961518252782140718817432),(355,15200626076826783178769),(364,86871888822305),(367,93695994163116321169399833),(373,14161281183),(376,36888409600324313771947506150050029590),(381,131951999467550),(385,14832853192),(387,6936818044912748806259),(388,18136064199188913963876374),(389,87971601784967),(398,284755831075917288663650066470),(400,770202957992124550),(407,999886538988003467),(416,1117025214578221232),(417,1540347076943732806),(438,12618009843414642122777),(441,10738720915),(443,122058005798966),(450,8855306451825036828784),(464,240187873635531824351873859613),(467,8486502173637977514081),(476,100066162573335),(481,704545),(494,10552379831124628865055),(495,1080969474289303585),(505,846816878936697266070224044054),(512,120960977551514),(513,284745856257174233466464870422),(519,105563586494497),(521,1254459670602641915910),(522,121510733349021),(526,14832697501),(529,124807925784691),(531,1933451),(533,26297162157928485549760538),(543,122060623519952),(546,1794249),(547,16174776496),(550,981886983817388059),(556,122060489203827),(564,16712130674),(567,14899847366),(571,869296994677686418),(572,53199082463666751790989448),(573,129754922918058),(574,999919527894008008),(576,871575679870109442291643645984),(580,106114953126023),(588,9187564043223227007144),(590,1085473625753387180),(592,39881261889498400266438196853694193696),(597,1441254689458290720),(605,11806461178467179749408),(607,7084391982655930638369),(608,109413957623946),(609,16174973137),(613,120960977551494),(618,1121528813870047413),(622,98967859069096),(627,8701693505349267803891972549320726),(632,12953485489),(640,15503966322),(642,1441965),(648,11622286466206425931802),(650,702645112874147868),(662,12617969311018801094687),(664,8043591158639566749789),(665,1112498521582682246),(666,65289705903524282327285908),(669,8191340768106445422707),(674,15906463920),(681,16712081612),(684,4868238865723254535751849076211744),(704,36574175444400187866800160),(719,3914940843157395123115444261830678),(755,105563720646689),(773,12282224791),(775,136903291977842),(777,15503966343),(783,129754990026866),(787,13651113095329869389874),(791,105563854987328),(795,16174678185),(801,16443416690),(809,1117028512710443123),(810,15436898419),(817,136905037152370),(827,72844274592827019851391008),(831,86446239720617418101612566),(839,15503540359),(840,1417361),(841,12081004712),(849,4464575984432851640345),(850,26296202859679909463449626),(854,126458737016966),(855,9150449853955188408377),(861,3449143),(864,3547451),(868,12765583798204147130397),(880,1022573837773095336522956595222),(882,3383583),(901,8855419042361449373723),(906,3547447),(907,3383611),(908,3416379),(911,16175087835),(912,1116998272919207993),(918,3547457),(923,15503646893),(926,1974445),(929,3689727158897085054986),(930,14698619084),(931,13356056711),(932,14698078355),(935,3383639),(939,3514711),(942,3383643),(943,2842911),(955,3514721),(958,74962256289212361784475745),(965,1080944184179867760),(967,15503646879),(968,1121508469750571122),(969,136355548889177),(973,135805861159113),(990,1035907086716248113),(991,3383667),(995,842273197487636595),(1003,132506990280849),(1020,98967590600871),(1034,130307027796170),(1040,11807001641209125330976),(1055,1121528812595151024),(1059,864771402066083904),(1061,1794202),(1067,80273610948704),(1098,136352395272307),(1105,48362825755862776908226697),(1121,11437526309087280939033),(1128,106114684649632),(1140,3691789782860442530717326695989278),(1142,131956831666206),(1144,39880531663330337699637153502826070046),(1146,106113475756062),(1153,842259996099223582),(1154,131956831944768),(1156,284755528844462396549617623062),(1158,1117024659184681049),(1160,1085473625417842860),(1161,7121289988699447361689),(1165,14698561690),(1166,3449209),(1173,136351924822074),(1176,8486484160886587252763),(1180,83569393803297),(1181,8855473062466563088465),(1182,8855148803293056737310),(1200,999887088878035079),(1204,106393515631670464040673360),(1208,106114214789273),(1212,16175136976),(1215,16175087818),(1216,7969808679346279465096),(1217,103914385440826),(1219,16175087803),(1221,2892097),(1222,9150566931048664883227),(1232,3383607),(1235,16711925874),(1236,1108005919152029810),(1238,2810167),(1241,3449175),(1247,106114483224733),(1248,12953428128),(1252,136351656386614),(1253,131956831862838),(1261,1117012562409136157),(1263,1441245343609454624),(1264,10671571094),(1269,3416411),(1272,12765664863547799822362),(1274,132504104575136),(1277,8486484121853924925523),(1286,981871590654828571),(1289,74660209112577916204744856),(1291,2332704912893443004169322554933270),(1293,12987624847049795174432),(1294,1103484175300837491),(1295,909820594425684083),(1297,103916399558752),(1304,135797739929686),(1306,999899733798363233),(1307,122059750563975),(1310,126456052400279),(1314,15436529803),(1316,9150310227517561577527),(1317,1794246),(1318,16175087786),(1320,122059348115591),(1322,1532080),(1324,1117012560395837527),(1325,34758831188952601950732314),(1326,16376537308),(1327,7084369466306188484638),(1336,1941677),(1339,1392809),(1344,981870487116668955),(1346,132506050961543),(1347,93702598165047054264844328),(1350,135800424751254),(1355,99516406693921),(1367,1360011),(1368,106115020226720),(1380,8486502164842085818465),(1382,1107986125795041427),(1386,16926990841650492131688462),(1387,596758430023418982762189094944),(1390,29319698144468883111936022),(1392,284752808613717738307371589657),(1395,1532073),(1397,29319698112917294823981078),(1400,981886983818403975),(1401,299610809352780439751368302624),(1402,29319845736440270149648410),(1406,1851597),(1408,12550856839),(1411,106115221414045),(1413,1392689),(1414,1794256),(1420,10551929453568162258970),(1422,74659692698329341190611115),(1433,129756399468732),(1434,11437373169657520209951),(1436,36573843362462369485094944),(1437,16175087691),(1440,284755528844462396551161184281),(1443,13960298655),(1444,13557612703),(1451,12618009843415447429145),(1459,16175038645),(1466,132506990485703),(1471,27112816739),(1472,132506319544525),(1481,29319808829438023770046493),(1486,16711999710),(1494,869296444452053046),(1502,74051171000361621890990112),(1525,711654509541597217),(1527,8043645193034236928064),(1530,10551929453568162258958),(1535,14899871949),(1542,12987052816778589241376),(1546,2015451),(1548,16174596241),(1550,12618090910408166268950),(1572,8892330530616881914001),(1576,8043618185727237677083),(1582,126456052400262),(1600,106115020095641),(1601,106115020071065),(1603,869295895300268189),(1605,896316391606640786),(1623,9799024774),(1627,8117382631936224346265),(1633,11437499272096421175334),(1634,999886538786676871),(1635,16175055053),(1637,1035911484024758359),(1638,1035914785915191329),(1642,100065759912075),(1646,105563720712225),(1656,10738720918),(1662,864790096045736000),(1666,702640713217089569),(1671,36574286124867380379582496),(1674,136355616964781),(1676,1851565),(1678,716157561896435770),(1679,36574175471427282584936465),(1681,131951596798041),(1690,15168258235),(1691,12550594695),(1696,15503589511),(1698,16175128745),(1699,11812397191),(1701,1085466478122352670),(1706,1515689),(1707,8892141388778314014750),(1710,136905372786861),(1712,106114483200153),(1718,16376537276),(1719,1851531),(1720,9150449851754554531870),(1723,16644243545),(1724,999886538719502471),(1725,12987016787981636984849),(1737,34760233285634986286137366),(1741,14765465781),(1744,29319845686888028321480733),(1754,9150296712868308394014),(1755,113643491624268673533354039),(1777,828762948696793223),(1778,1116991675178483832),(1780,15436857483),(1795,65893947393870761792094364),(1801,16174629009),(1809,14899789963),(1813,11437499272096421175318),(1816,810742502202212376),(1831,86871620321313),(1833,1035926881885814886),(1835,837769590141607959),(1840,614087780911395617997314596928),(1843,11585897383967863488556),(1860,122060556427411),(1861,12282364039),(1871,720663362091032723),(1875,1080990364205138054),(1880,11437733493362508881970),(1892,9150566947541339070491),(1893,9150422813660022513722),(1907,8043649714780571410522),(1909,284753715345052498618726211606),(1910,981886983817895994),(1916,1080947480969617497),(1919,13960265887),(1934,8486484144393913065499),(1937,136355549855864),(1942,131956831895610),(1944,16108011616),(1950,105563317993505),(1961,27808651527885493341773846),(1975,105563720744993),(1978,869298092779962401),(1979,1117025214175707324),(1980,106115489833105),(1997,8338910209402127761564),(2012,1400667868462891030),(2014,12765664862997775466522),(2026,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x14a014c12710e9 0x14e22d80a109f6 0x1dbc02c825b0009 0x1b9448e86bb1366) (w 0x3f45fa8ad50dd2 0x1ddc6bd400585d2 0x53c02684130e26 0x3ee419d404d8296)) (q (w 0xfe2010c0210046 0x22541ec8203175a 0x3bac5c983b9100e 0x49c4e48873096e) (w 0x1c447f4023835e 0x13458c405991aa 0x35401088510056 0xc17480fd000a))) (q (q (w 0x296427d808a800b 0x740118059000a 0x1604b8587024e 0x3de43a782c70f95) (w 0x36c25b89830a5a 0x22240d783e1003a 0x24ac449812710d6 0xc2808097000a)) (q (w 0x27d41ec8060800b 0x80c261849f094e 0x2e4c29e880700a2 0x6c25b83b915ea) (w 0x21ac4e4887318a2 0x6e00e81af024e 0x44c3f9835f0165 0x3b24226815309f6)))) (q (q (q (w 0x3f409382d10b3e 0x7404b80050036 0x124416880e88043 0x30743a7876f0ada) (w 0x3f401088891256 0x25c093801d0036 0xc2808003000a 0x119c2688156800b)) (q (w 0x3d4c2188579046e 0x3542158291046a 0x3f44668153096e 0xa42c3801d05d2) (w 0x144458097000a 0xc5ce80030a02 0x30c25c8f52800b 0xb0c54b800c8037))) (q (q (w 0x72c1fe82c9059e 0x132c2aa80808043 0x14d2011c45b00d6 0x246c08a8e4f017a) (w 0x5942128195013e 0x1d2422d81cb082a 0x140d780228053 0x1fe477389128047)) (q (w 0xb3c34882b3048e 0x72c466807501b2 0x3416784dc809b 0x72c4df8c8312e2) (w 0x2cd44d68c1c801b 0x8400683511aee 0xf0c07e81af009a 0x3609381a905d2))))) (q (q (q (q (w 0x3416c8135039d 0xfc03a400d835e 0x34445803f8126 0x360118005035e) (w 0x3dd406983ef09b9 0x841c483870702 0x140d783e1001a 0x285c2b28c1c800b)) (q (w 0x8410983510eae 0x3609381a90786 0x1600180050a01 0xc247874718b9) (w 0x80c4b88e528047 0x38c2026cc831ac2 0xe241c3838101a6 0x1660d7802107c2))) (q (q (w 0x74c3fe89bf0709 0x24c2030c0210396 0x212c09f40719096 0x206002814102a6) (w 0x17a413b85110745 0x22e22d865505d2 0x3c8c00e80fd00a5 0x144e5808b134e)) (q (w 0x1d0a048c003024e 0x1c642bc846700be 0x13e414882351ea6 0x35425b86e709ea) (w 0xba400e80fd1632 0x24409f81271396 0x17e00280811e62 0x2bc07e802b1631)))) (q (q (q (w 0x272c02f89a7003a 0x1409380811e62 0x2944356402b8006 0x1403a82cf08b6) (w 0x1479880030056 0x36167800c80bf 0x182026c04d1999 0x2b2423c804d0bfe)) (q (w 0xacc00689a71e46 0xb3c6f481530a0a 0x6bc0ec8075027e 0xf0c07e80050396) (w 0x17c093802b0352 0x360028f310006 0x194c29b84db107d 0x2e04354845b1236))) (q (q (w 0x50400682d1024e 0xae00180050caa 0x1134026c3d900ed 0x1a015c00d0056) (w 0x296408987f30d46 0x24c442888cf11b2 0x269c00e884b089a 0x5040a9802b003e)) (q (w 0x1e0018005001a 0x7e30d85450915 0xec415882770611 0xae00e80fd00ee) (w 0x1e00682d1000e 0x49c0a1804d100d 0x1ba02fc007001a 0x3416881270c6e)))))) (q (q (q (q (q (w 0x2eb44884061800e 0xb440d781270772 0x124400f406f8456 0x269c4e4806f15d6) (w 0xb44003805f00c2 0x1e001800d024e 0x1c0a0884b019d 0x21d4168802a803f)) (q (w 0x3400f8007024e 0x2ac46aa80a4800f 0x6bc168802107f6 0x1c006801f8396) (w 0x1c0028f2c800f 0x1c0938e56801b 0x99408987ea8043 0x24ac029888901b6))) (q (q (w 0x844d38897003a 0x222c09381af001a 0x32015c003000e 0x2d200fc02b003e) (w 0x1954003804d1676 0x1c7c0068005003e 0x7c32a86e713d6 0x19fa002c005001a)) (q (w 0x6c40a0884b009a 0xfc0068021000a 0x16003888b035e 0x1ff446185930411) (w 0x9a434940078bfe 0xacc34881bb1562 0xbac0ed400d859e 0x32ba00fc00308b6)))) (q (q (q (w 0xdcc5a48c8b020a 0x49c22d8c15151a 0x5545bf40218012 0xc9423780568057) (w 0x13450982ad0c3e 0x12240198b0707b2 0x32bc0bf89611a8e 0x8ac52281c708ee)) (q (w 0x1404093824506e6 0xfe00186a908d2 0x1361b98a45195d 0x3430980ab0995) (w 0x1441b85ff106a 0x84017800308b6 0x6044b8853080a7 0x13ec474805d1902))) (q (q (w 0x270441d801d127a 0x17fc41a8b9d001a 0x207c09382fb106e 0xc002882d105e) (w 0x1cf416888d080af 0x194a02bc05300ae 0x5fc51e83d9009e 0x35bc1228373038e)) (q (w 0x13e00181270caa 0x184c03285331c45 0x17e001824501da 0xc3548127009e) (w 0x184006803e80c3 0x14ea01fc05700a6 0xc007817308c2 0xc0938376801f))))) (q (q (q (q (w 0x14e09380051046 0x142ff808d1069 0x15e002883708b6 0x200c101820511e1) (w 0x20ec25b84fb1726 0x20940938b9d003a 0x17fc41a8003000a 0x20bc41b8057105a)) (q (w 0x12b202bc03f000a 0x1164030cb47088a 0x182032c00308b6 0x7fc032406188b6) (w 0x1d601f805700df 0x3bb4765805d0039 0xb7a040c8411112 0x23646c87f306be))) (q (q (w 0x12dc5ab86c90fc1 0x1c543a7875d011a 0x35dc240877b0ede 0x7f42ff8081003a) (w 0x20601f81f903fe 0x20448684a10039 0xfc0fc81fd024e 0x1fec49d8b408103)) (q (w 0x17fc77c8558811b 0x4fc00e84b7011a 0x7fc0fe8081173a 0x1d4001803f03f2) (w 0x3c4086407580ae 0x9ac00e8d771492 0x1fd409383e11e62 0x15c03a806f03fa)))) (q (q (q (w 0x145468f4057807e 0x1f0c3f08817103a 0xdb42108a4a80df 0x123c0de813e80eb) (w 0x1d3c3ae842100ea 0x286c078876f15ba 0x17fc037893b0ff6 0x230a037c0031aee)) (q (w 0x65c3bd85930e2a 0x72203ac7fd0ada 0x124451b8b0d02fe 0x23dc12b878b00ea) (w 0x746bb806f00c6 0x269c6f48f231e5a 0x7f40ff81f900fe 0xfc002812705f6))) (q (q (w 0x3cc201fc00300ae 0xc02b803f0a02 0x1dc168849c807f 0x123a01fc03f0e7a) (w 0xc5ff40578006 0x1d60018a8480df 0x35e203bc00308f9 0xc35640818006)) (q (w 0x24600183a6811b 0x37a2049c0030ef9 0xc73040978006 0x27e001843e813b) (w 0x2052052c0031989 0xc30940ab8006 0x2ce0018c48815f 0xcba05ac0031469))))))) (q (q (q (q (q (q (w 0xc0ae40b98006 0x30e0018e88817b 0x331a064c003134d 0xc07c40cd8006) (w 0x34e00182f0819f 0x912001c003006d 0x2c201bc04d15e2 0x1441781cb001a)) (q (w 0x194c05b4005807e 0x49c01a8477190e 0xdc2ee83d10396 0xad42788a4b00ae) (w 0xc2c0188d470066 0xdcc175804d19e2 0x1401f81cb024e 0xd402780c8801b))) (q (q (w 0x1401f81cb0042 0x17c01a400d801a 0xfc0e5800d024e 0xd2002c053000a) (w 0x86411800d81c6 0xc6002800b11d9 0x8ec1da81550445 0xe741d1830d047a)) (q (w 0x268438b8d4b1986 0x208440187250cee 0x38441685e7018a 0x20bc418881f005e) (w 0x9dc17485ed104e 0x19544bf85e108a2 0x35c441a883b104a 0x17b419880050016)))) (q (q (q (w 0x355c3eb40338062 0x20bc5f585e7007a 0x19da01fc5ed104e 0x1b201ec03d1a96) (w 0x200c5068543076e 0x1c9c07087c5007a 0xbc416803f1042 0x14413882f104a)) (q (w 0x20ec01880330bda 0xd2019c0050016 0x14482403d8ca6 0x13e2c08024807f) (w 0x3cc4026830b1271 0xcc401e40538396 0x17e0fa80a6807b 0xd0a027c331009d))) (q (q (w 0x1dbc03b84210e9e 0x116c05084451496 0x17c003407789f6 0x1ebc04187150e9e) (w 0x146db8b390f6e 0x2bc4052400786b6 0x162c09187fd00be 0x1e4c03b88d5000e)) (q (w 0x18c47b8ea7004a 0x3cb401e8f31009e 0xcc4522803f06b6 0xcc19880530066) (w 0x3bfa003cf23007e 0x4ac036404f80f2 0x30343b880a91016 0x220c44f889d0f9a))))) (q (q (q (q (w 0x2a040364079800a 0x222c46687d51026 0x12ec29e872715e6 0xec452e855700f2) (w 0x130c2518b330c86 0xbc070804f0922 0xcc00380250bda 0x303203cc331007a)) (q (w 0x7b2050c4fb15ae 0x384317804d0616 0x3a7c65740a78396 0xa4c059830b1a0a) (w 0x1e2054c1cb03e2 0x1c2f68005014e 0x2c2a03cc3310066 0xe844ed8da104ee))) (q (q (w 0x13c46c881d0922 0x22ac44b802f018e 0x239405488e5000a 0x1452280791156) (w 0x1cf401e80330662 0x3a7c0f34007800e 0x72c18580b310ae 0x33c08088468067)) (q (w 0x7c01b403d8616 0x1a940a08070803f 0x15540a08400806f 0x6c2038c45b0116) (w 0x24c446989fb0182 0x9407e881700e2 0x40ce40798662 0x1e42ff881900e2)))) (q (q (q (w 0x3cb417480fd02ea 0x198a000c331004a 0x116c2aa89a90156 0xec405d407188d2) (w 0x24c47a9816b0a7a 0x183c2578071027e 0x74401b881705ca 0xde07e8f2d000e)) (q (w 0x1be037847504e1 0xd441ac87910ff5 0x5aa01bc007006e 0x1a41d887450e16) (w 0x1c2c00d40698176 0x1a429e8555027e 0x3f479681d11032 0x1c0378331004a))) (q (q (w 0xd643c887fc8037 0xdc2ff801b06a2 0x23b4000802500de 0xfc00383311e62) (w 0x442ff83de8003 0x1f2000c0050002 0x7ec3de80651e3a 0xcc402f801f0106)) (q (w 0x1c000803508d2 0x17fc00289051e5a 0x1d5c4fd8b568023 0x38ac21087131496) (w 0x332c1ac80f115c2 0x11a42ff80110ff6 0xcc40038035004a 0x144828f2d1e62)))))) (q (q (q (q (q (w 0x2040328af08023 0xd4234805f014a 0x292c6c9813e8037 0xd6457084210b1e) (w 0x6c3fe8d2304ae 0x4403188f71d4e 0x14796890505d2 0xd40128469148a)) (q (w 0x4619880070002 0x400880531209 0x154a000c331000a 0x60008007019a) (w 0x220a003c1fb0165 0x209a008c005004e 0x13ec05f401b82c2 0x212a00fc83b105e))) (q (q (w 0x9400f8caf02de 0x26004845b00d6 0x1fb47ea80d31211 0x1745f7805f0e42) (w 0x22ac44f889d09f6 0x2362013c331108a 0x335405e40378272 0x1d5c27383f2807f)) (q (w 0x27840738e2b0e26 0x32bc0fb806302b6 0x1c846bb803f01da 0x2bc198802500be) (w 0xde01b88cc807f 0x4741db860900f9 0x1243c9881d131a 0x9401b84b7000a)))) (q (q (q (w 0x160440e40498662 0x12dc02485591726 0xde1988025006e 0x23944098a810025) (w 0x7c013803f006e 0x440048587004a 0x141988001002a 0x2e40fa803c8013)) (q (w 0x4e01480c28023 0xacc13b82b701a1 0xac52d401f856a 0xba400f8239063a) (w 0x23c04f8980803f 0x9e06b8cb71146 0x144252841d0235 0x72c0cd80270282))) (q (q (w 0xe8a013c0d70786 0x8dc38c878102aa 0x9dc661831d0e1e 0x9c15982b10472) (w 0x39c07f801f0762 0x4441e184b705d2 0x13ec0018013105a 0x179c66e8f6f105e)) (q (w 0x297c00483c30b0e 0x209c41283311076 0x140008015103e 0xa2450f8aae8007) (w 0xc12280ed00ce 0xe00080090396 0x17b4410898b0141 0x20ec52f8009804a))))) (q (q (q (q (w 0x4e41788270662 0x10c39e804500e5 0x399a009c82f0026 0x1bfc3818a870442) (w 0x54009401f84b2 0x4e00180050002 0x1abc004c3310011 0xcc444588971106)) (q (w 0x35b200ac003000a 0x2d9c1ed853d177a 0x1cf46a28cfd004a 0x4439040278662) (w 0x464558331004e 0x97402d8047150d 0x3dc661867b0762 0x1b0448e8d6d01fe))) (q (q (w 0x1dcc32286e10e2a 0x15a4687877b0ede 0x945b384fb0a7a 0xcc439e8d4519fa) (w 0x9e42282e90b0e 0x211c29381010195 0x9dc052800f0bca 0xe7c1ce81410256)) (q (w 0x141d881e10652 0x25e45ba8b1c801f 0x16c4181897f149a 0x189433a889d0ae2) (w 0x35b422386450c4e 0x1b043df891d001e 0x15a43bd876f0ee6 0x945b384fb0a7a)))) (q (q (q (w 0x17b46a2803519fa 0x419880050e7a 0x44013872105d2 0x419888ab113e) (w 0x4c00a8003000a 0x26c3cd841c801f 0x461ad80350012 0x16c07f80f7003d)) (q (w 0x268438b83b70806 0x1c9401288551026 0x161c19888210012 0x4008835b05d2) (w 0x2600780150006 0xd46f2879b04a1 0x27c2008c73d1a8a 0xbc46c898d039a))) (q (q (w 0x37945188b670a7a 0x161c39e8d45006a 0x24008881d076e 0xc0008015001e) (w 0x3e08c889e8013 0x384c1228d410641 0x2a40198f3d05a6 0x3e0e581f3001e)) (q (w 0x3c0f38007081d 0xc00080050012 0x1fc00040038026 0x600080390006) (w 0x9346f18d9b0491 0x56c34f8caf143a 0x2784678818f0322 0x6c578809c8007)))))))) (q (q (q (q (q (q (w 0x1e002800b113e 0x2c3404680951d15 0x182c678845b00c2 0x2bc40498f308013) (w 0x2bf468c80030012 0x182c4f086551ade 0x260188001001a 0x401880170019)) (q (w 0x400640098012 0xd4406e8db4801f 0x20ec413882f010a 0x2c0008823106e) (w 0x3a008c009000a 0x2600480110f1e 0x2401d80011395 0x3c01c8008801f))) (q (q (w 0x20bc1b988568013 0x72c002800b0126 0x2400081a90082 0x6645668054801f) (w 0x4602085e719ba 0x44009c60b19e1 0x25c00786670023 0x240d481cb000a)) (q (w 0x4c025400f8002 0x6a400780158396 0x2600080050012 0x2c00081330145) (w 0x40108009000a 0x200c506806c801f 0x20b41d8853d0ee2 0x3ddc5b3808904a2)))) (q (q (q (w 0x352c03a85ed00ee 0x24460c87c51d16 0x2400e883b016a 0x140058825001e) (w 0xec002800b105e 0x70c003401b801e 0x9dc0a082b71eee 0xd0405684a30006)) (q (w 0x13c52689e1084e 0x1954007860b0bda 0xec0048d150036 0xe0078017001e) (w 0xe0018019001d 0x20ba003cd5d0931 0x4c41d80410122 0x400181a90396))) (q (q (w 0x1400a80050016 0x2e00080030352 0x199c0e580970021 0xc0d4800b000a) (w 0x135400340058002 0x24005807b000a 0x5c00080030352 0x600080030352)) (q (w 0x6e400040038732 0xa1c22d8022800b 0x34d432a80170002 0x162003c00108b6) (w 0xf24000400983b2 0x3e14380008017 0x2008c1790001 0x5c4000401382ee))))) (q (q (q (q (w 0x6e0b38000802b 0x200ec1630001 0xf3c000401f8752 0x8e0018d1c8043) (w 0x2013ce070001 0xc1c00040299446 0xbe7cd80008057 0x2018c47b0001)) (q (w 0x2b9c0004033930e 0xde2558000806b 0x201cca550001 0x1f1c000403d9a6a) (w 0x1062608000807f 0x2021cb010001 0xb400040459a6e 0x11e10e8000805b))) (q (q (w 0x2024c4bf0001 0xc47a404b8432 0x13e48180008007 0x2028c0870001) (w 0xf7400040538516 0x60d0800080ab 0x2c02cca770d25 0xd6c00080248017)) (q (w 0xb447689cb120a 0x262000c00f000a 0x67988001000a 0x4fc02a875f1f79) (w 0x50447680251396 0x3c2f4845100a6 0x1c00080c90caa 0x13c0018826804b)))) (q (q (q (w 0x240ef89048007 0x3cc400080250006 0x17b401880588003 0x4001c73d001e) (w 0xad44d08eb08003 0x277c00f872505ca 0x244016400986b6 0x3cc200fc00f0086)) (q (w 0x400f86550066 0x401d8001002e 0x5e1ad80368003 0x5c00280031209) (w 0x1c4b4877b0e5a 0x114678802d001a 0x3bfc248800f18ba 0xe0008a450082))) (q (q (w 0xc014800900a1 0x4006802d14ee 0x1240114003801e 0x11c20782450616) (w 0x132003c1cb000a 0xa004ccf1008a 0x14a001c001000e 0x4021801f0046)) (q (w 0x1417140038006 0x19542f08a710c22 0x32401c8035001e 0x10401c8eff012a) (w 0x14c00a80030012 0x6001803b0002 0x4c008821f0079 0x84015400388b6)))))) (q (q (w 0x1600e801b0452 0x1e007803f0015 0x9c15a842300ad 0xc0028007005e) (w 0x3c02980010d1e 0x400c800100fe 0x3c01f804a8007 0x403f80030002)) (w 0xc39b804a800b 0x403f8001000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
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
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3938,(R u1 Z8 1),(R u1 Z8 1)⟩,Z814,(R u34 (R u1 Z1666 1) 34),(R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55)⟩,⟨⟨Z357,Z4048,Z357,Z357⟩,Z1057,(R u103 Z1985 103),Z3101⟩,⟨⟨Z539,Z4165,Z539,Z539⟩,Z1277,Z2233,Z3521⟩,⟨Z670,Z1433,(R u98 (R u82 Z2583 82) 98),Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3962,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z890 18),Z1746,Z2922⟩,⟨⟨Z406,Z4071,Z406,Z406⟩,(R u82 Z1113 82),(R u103 Z2041 103),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z588,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨Z717,(R (R Z1471 u31 31) u61 61),Z2635,Z3840⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,(R Z940 u23 23),(R u98 Z1828 98),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z446 65),(R Z4116 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1202,Z2109,Z3339⟩,⟨Z618,Z1376,Z2331,Z3649⟩,⟨(R Z772 u71 71),Z1528,Z2679,Z3895⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4010,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z982 18),(R u117 Z1898 117),Z3015⟩,⟨⟨Z501,(R Z4137 u112 112),Z501,Z501⟩,Z1228,(R u98 Z2154 98),Z3456⟩,⟨Z648,Z1406,(R u127 (R u103 Z2428 103) 127),Z3737⟩,⟨Z788,Z1606,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z825 u112 112),(R u34 Z1715 34),(R u55 Z2869 55)⟩,⟨⟨Z377,Z4055,Z377,Z377⟩,(R u117 (R u87 Z1065 87) 117),(R (R u103 (R Z2007 u71 71) 103) u119 119),(R Z3118 u128 128)⟩,⟨Z546,Z1286,Z2242,Z3559⟩,⟨Z694,Z1439,Z2597,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3967,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z903 82),(R u103 Z1791 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z415 1),Z4076,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1121 82),Z2053,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z593,(R u82 Z1331 82),Z2309,Z3616⟩,⟨Z721,(R (R Z1495 u95 95) u125 125),(R Z2642 u119 119),Z3848⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3989,(R Z190 u66 66),(R Z190 u66 66)⟩,Z951,(R u98 Z1838 98),Z2969⟩,⟨⟨(R u65 Z452 65),(R Z4121 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u87 Z1213 87),Z2117,Z3384⟩,⟨Z628,(R Z1390 u95 95),(R Z2354 u62 62),Z3670⟩,⟨(R (R Z776 u71 71) u95 95),(R u126 Z1533 126),Z2690,Z3901⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z998 82),(R u34 Z1912 34),(R u127 Z3055 127)⟩,⟨⟨Z513,Z4142,Z513,Z513⟩,Z1248,Z2174,Z3463⟩,⟨Z653,Z1413,(R (R Z2458 u47 47) u64 64),Z3746⟩,⟨Z792,(R (R Z1629 u31 31) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3951,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z2901⟩,⟨⟨Z397,Z4059,Z397,Z397⟩,(R u18 Z1081 18),Z2011,(R Z3123 u128 128)⟩,⟨(R Z561 u107 107),(R u18 Z1297 18),(R (R Z2270 u107 107) u112 112),Z3575⟩,⟨Z701,Z1443,(R u55 Z2607 55),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3973,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z910 82),(R u34 Z1801 34),Z2947⟩,⟨⟨(R u1 Z423 1),(R Z4085 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),Z2065,Z3321⟩,⟨Z599,Z1341,Z2320,Z3632⟩,⟨(R (R Z747 u31 31) u47 47),Z1500,Z2647,Z3860⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3997,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u87 Z962 87),Z1852,Z2994⟩,⟨⟨Z472,Z4126,Z472,Z472⟩,(R u87 Z1217 87),(R u34 Z2128 34),Z3412⟩,⟨Z633,Z1394,(R u126 Z2363 126),Z3718⟩,⟨Z780,Z1538,Z2696,(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z287,(R Z4039 u107 107),Z287,Z287⟩,(R u82 Z1008 82),(R u98 Z1936 98),Z3071⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,Z1260,(R (R Z2196 u47 47) u59 59),Z3488⟩,⟨Z658,Z1424,Z2488,Z3759⟩,⟨Z796,Z1646,(R u117 Z2783 117),(R Z3929 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3957,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R Z2908 u119 119)⟩,⟨⟨(R Z401 u71 71),Z4065,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1103 82),Z2029,(R u126 Z3223 126)⟩,⟨Z565,(R u18 Z1308 18),Z2285,Z3591⟩,⟨Z707,Z1447,Z2628,Z3830⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,Z917,(R u34 Z1812 34),Z2958⟩,⟨⟨(R u65 Z437 65),Z4097,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1196,Z2077,Z3328⟩,⟨Z614,(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3639⟩,⟨Z754,Z1508,Z2664,Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4004,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z971 18),(R u117 Z1886 117),(R u126 Z3003 126)⟩,⟨⟨Z489,Z4131,Z489,Z489⟩,Z1224,(R u98 Z2145 98),Z3437⟩,⟨Z643,Z1400,(R u126 Z2375 126),Z3724⟩,⟨Z784,(R u126 Z1542 126),(R u117 Z2733 117),Z3912⟩⟩,⟨⟨⟨Z302,Z4043,Z302,Z302⟩,(R (R Z1046 u23 23) u53 53),(R u98 Z1944 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z529,Z4155,Z529,Z529⟩,Z1268,Z2228,Z3495⟩,⟨Z664,Z1428,(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨Z806,(R (R Z1655 u95 95) u128 128),(R u126 Z2793 126),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3940,(R u1 Z11 1),(R u1 Z11 1)⟩,Z815,(R u34 (R u1 Z1668 1) 34),Z2859⟩,⟨⟨Z363,Z4050,Z363,Z363⟩,(R u117 Z1058 117),(R u103 Z1986 103),Z3106⟩,⟨Z541,Z1282,Z2235,Z3524⟩,⟨Z671,Z1436,(R u98 (R u82 Z2586 82) 98),Z3774⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3964,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R Z900 u2 2) 18),(R Z1769 u39 39),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4072,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1114 82),(R u103 Z2043 103),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z590,(R u82 Z1325 82),Z2303,Z3613⟩,⟨Z718,(R (R Z1473 u31 31) u61 61),Z2636,Z3841⟩⟩,⟨⟨⟨Z184,Z3986,Z184,Z184⟩,(R u87 Z948 87),(R u98 Z1829 98),(R Z2964 u125 125)⟩,⟨⟨(R u65 Z447 65),(R Z4117 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u87 Z1210 87),(R (R Z2112 u97 97) u107 107),Z3341⟩,⟨Z621,Z1381,Z2333,Z3651⟩,⟨(R Z773 u95 95),Z1529,Z2680,Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4011,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z983 18),Z1905,(R u127 Z3045 127)⟩,⟨⟨(R Z507 u66 66),(R Z4138 u112 112),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1234,(R u98 Z2157 98),Z3458⟩,⟨Z650,Z1407,Z2446,Z3739⟩,⟨Z789,Z1617,(R (R u117 Z2749 117) u119 119),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z827 u112 112),(R u34 Z1716 34),(R Z2885 u64 64)⟩,⟨⟨Z379,(R Z4056 u112 112),Z379,Z379⟩,(R u117 Z1069 117),(R (R u103 (R Z2008 u71 71) 103) u119 119),(R Z3119 u128 128)⟩,⟨Z550,Z1287,Z2247,Z3560⟩,⟨Z695,Z1440,(R u55 Z2600 55),Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3970 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z906 82),(R (R Z1796 u97 97) u107 107),Z2941⟩,⟨⟨(R u1 Z417 1),Z4077,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u87 Z1156 87),Z2056,Z3317⟩,⟨Z594,(R u82 Z1332 82),Z2311,Z3618⟩,⟨Z722,(R (R Z1496 u95 95) u125 125),(R Z2643 u119 119),Z3849⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3991,(R Z191 u66 66),(R Z191 u66 66)⟩,Z952,(R u98 Z1839 98),(R Z2990 u62 62)⟩,⟨⟨Z455,(R Z4122 u107 107),Z455,Z455⟩,(R u87 Z1214 87),(R u34 Z2119 34),Z3385⟩,⟨Z630,Z1391,(R Z2355 u62 62),Z3690⟩,⟨Z777,Z1534,Z2691,Z3902⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4034,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z999 82),(R u34 Z1916 34),(R u127 Z3057 127)⟩,⟨⟨Z517,Z4145,Z517,Z517⟩,Z1251,(R (R Z2191 u47 47) u59 59),Z3464⟩,⟨Z654,Z1414,(R (R Z2459 u47 47) u64 64),Z3749⟩,⟨Z793,(R (R Z1630 u31 31) u64 64),Z2753,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3952 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2904⟩,⟨⟨Z398,Z4061,Z398,Z398⟩,(R u18 Z1082 18),Z2025,(R u126 Z3220 126)⟩,⟨(R Z562 u107 107),(R u18 Z1302 18),(R (R Z2271 u107 107) u112 112),Z3578⟩,⟨Z704,Z1444,(R u55 Z2613 55),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3974,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z912 82),(R u34 Z1802 34),Z2948⟩,⟨⟨(R u1 Z424 1),Z4087,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),Z2067,Z3324⟩,⟨Z611,(R Z1362 u31 31),(R Z2323 u125 125),Z3633⟩,⟨(R (R Z748 u31 31) u47 47),Z1501,Z2652,Z3861⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3998,(R u1 Z201 1),(R u1 Z201 1)⟩,Z963,(R (R Z1875 u39 39) u53 53),Z2995⟩,⟨⟨(R Z483 u2 2),Z4127,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u87 Z1218 87),(R u34 Z2132 34),Z3417⟩,⟨Z634,Z1395,Z2364,Z3719⟩,⟨Z781,(R u126 Z1539 126),Z2697,Z3908⟩⟩,⟨⟨⟨Z288,Z4040,Z288,Z288⟩,(R u82 Z1009 82),(R u98 Z1938 98),Z3087⟩,⟨⟨Z524,Z4149,Z524,Z524⟩,Z1262,Z2223,Z3489⟩,⟨Z659,Z1425,(R Z2511 u53 53),Z3760⟩,⟨Z797,Z1649,(R u126 (R u117 Z2787 117) 126),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z403 u71 71),(R Z4068 u107 107),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1107 82),Z2031,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z575,(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),Z3593⟩,⟨Z710,Z1453,Z2629,Z3833⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3979,(R Z164 u2 2),(R Z164 u2 2)⟩,Z926,(R u34 Z1815 34),(R Z2959 u125 125)⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1197,Z2088,Z3333⟩,⟨Z615,(R (R Z1367 u31 31) u59 59),(R Z2328 u125 125),Z3641⟩,⟨Z757,Z1514,Z2665,Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4005,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z972 18),(R u117 (R u103 Z1892 103) 117),(R u126 Z3004 126)⟩,⟨⟨Z491,(R Z4133 u112 112),Z491,Z491⟩,Z1225,(R u98 Z2148 98),Z3439⟩,⟨Z645,Z1401,(R Z2377 u112 112),Z3730⟩,⟨Z785,(R u126 Z1545 126),(R u117 Z2736 117),Z3914⟩⟩,⟨⟨⟨Z305,Z4044,Z305,Z305⟩,(R u87 Z1051 87),(R u98 Z1948 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z530,Z4156,Z530,Z530⟩,Z1271,Z2229,Z3496⟩,⟨Z665,Z1429,(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨Z808,(R (R Z1656 u95 95) u128 128),(R u126 Z2794 126),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3942,(R u1 Z14 1),(R u1 Z14 1)⟩,Z817,(R u34 (R u1 Z1669 1) 34),(R u55 Z2865 55)⟩,⟨⟨Z372,Z4051,Z372,Z372⟩,(R u87 Z1063 87),(R u103 Z1989 103),Z3111⟩,⟨Z543,Z1283,Z2236,Z3525⟩,⟨Z678,Z1437,(R u98 (R u82 Z2587 82) 98),Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3965,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z901 82),(R u103 Z1778 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4073,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1115 82),(R u103 Z2044 103),(R (R u126 Z3229 126) u128 128)⟩,⟨Z591,(R u82 Z1328 82),Z2304,Z3614⟩,⟨Z719,Z1478,Z2640,Z3842⟩⟩,⟨⟨⟨Z185,Z3987,Z185,Z185⟩,(R u87 Z949 87),(R u98 Z1836 98),Z2965⟩,⟨⟨(R u65 Z449 65),(R Z4118 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u87 Z1211 87),(R (R Z2114 u97 97) u107 107),Z3352⟩,⟨Z622,(R Z1388 u95 95),Z2342,Z3661⟩,⟨(R (R Z774 u71 71) u95 95),(R u126 Z1530 126),Z2681,Z3897⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z986 18),(R u34 Z1906 34),(R u127 Z3049 127)⟩,⟨⟨(R Z510 u66 66),(R Z4139 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1235,(R u98 Z2160 98),Z3460⟩,⟨Z651,Z1411,Z2448,Z3741⟩,⟨Z790,(R Z1627 u31 31),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z828 u112 112),(R u34 Z1719 34),Z2897⟩,⟨⟨Z391,Z4057,Z391,Z391⟩,Z1076,(R (R u103 (R Z2009 u71 71) 103) u119 119),(R Z3120 u128 128)⟩,⟨Z555,Z1288,Z2265,Z3572⟩,⟨Z697,Z1441,(R u55 Z2601 55),Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3971,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z907 82),Z1799,Z2942⟩,⟨⟨(R u1 Z420 1),(R Z4081 u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z2063 u112 112),Z3318⟩,⟨Z597,(R u82 Z1334 82),Z2313,Z3619⟩,⟨Z723,(R (R Z1497 u95 95) u125 125),(R Z2645 u119 119),Z3854⟩⟩,⟨⟨⟨Z194,(R Z3995 u107 107),Z194,Z194⟩,(R u87 Z960 87),(R u98 Z1840 98),(R Z2991 u62 62)⟩,⟨⟨Z459,(R Z4124 u112 112),Z459,Z459⟩,(R u87 Z1215 87),(R u34 Z2122 34),Z3395⟩,⟨Z631,(R Z1392 u95 95),(R u126 Z2361 126),Z3697⟩,⟨Z778,(R u126 Z1535 126),Z2692,Z3903⟩⟩,⟨⟨⟨Z262,Z4035,Z262,Z262⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R u127 Z3062 127)⟩,⟨⟨Z518,Z4146,Z518,Z518⟩,Z1256,(R (R Z2193 u47 47) u59 59),Z3465⟩,⟨Z656,Z1421,(R (R Z2460 u47 47) u64 64),Z3756⟩,⟨Z794,(R (R Z1631 u31 31) u64 64),(R u126 (R u117 Z2781 117) 126),Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3954,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z399,Z4062,Z399,Z399⟩,(R u18 Z1087 18),Z2026,(R u126 Z3221 126)⟩,⟨(R Z563 u107 107),(R u18 Z1303 18),Z2276,Z3579⟩,⟨Z705,Z1445,(R Z2618 u59 59),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3975,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z914 82),(R u34 Z1810 34),Z2952⟩,⟨⟨(R u1 Z426 1),Z4091,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),Z2070,Z3325⟩,⟨Z612,(R (R Z1363 u31 31) u59 59),(R Z2325 u125 125),Z3635⟩,⟨(R (R Z749 u31 31) u47 47),Z1502,Z2655,Z3863⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3999 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,Z967,(R u103 Z1880 103),(R u126 Z2997 126)⟩,⟨⟨(R Z484 u2 2),Z4129,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1222,(R u34 Z2135 34),Z3432⟩,⟨Z637,Z1398,(R u126 Z2365 126),Z3721⟩,⟨Z782,Z1540,Z2699,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4041 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1011 82),(R u98 Z1942 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z525,Z4150,Z525,Z525⟩,Z1264,Z2224,Z3491⟩,⟨Z660,Z1426,(R u117 Z2525 117),Z3761⟩,⟨Z804,(R Z1653 u95 95),(R u126 (R u117 Z2788 117) 126),(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3959,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z404 u71 71),Z4069,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1108 82),(R Z2034 u39 39),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z581,(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨Z711,(R (R Z1469 u31 31) u61 61),Z2630,Z3835⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3983,(R Z165 u2 2),(R Z165 u2 2)⟩,Z937,(R u98 Z1826 98),(R Z2960 u125 125)⟩,⟨⟨(R u65 Z441 65),(R Z4114 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1199,Z2096,Z3335⟩,⟨Z616,Z1369,Z2329,Z3642⟩,⟨Z763,(R Z1525 u62 62),Z2670,Z3875⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4006,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z974 18),(R u103 Z1893 103),Z3007⟩,⟨⟨Z497,(R Z4134 u112 112),Z497,Z497⟩,Z1226,(R u98 Z2151 98),Z3445⟩,⟨Z646,Z1403,(R u127 (R u103 Z2422 103) 127),Z3733⟩,⟨Z786,(R u126 Z1546 126),(R u117 Z2745 117),Z3915⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4046,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R u87 Z1052 87),(R u98 Z1949 98),(R Z3097 u64 64)⟩,⟨⟨Z531,Z4162,Z531,Z531⟩,Z1273,Z2230,Z3498⟩,⟨Z666,Z1430,(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨Z809,(R (R Z1657 u95 95) u128 128),(R u126 Z2799 126),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3944,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z820,(R u34 Z1714 34),(R u55 Z2866 55)⟩,⟨⟨Z374,(R Z4054 u107 107),Z374,Z374⟩,(R u117 (R u87 Z1064 87) 117),(R (R u103 Z2005 103) u119 119),Z3112⟩,⟨Z544,Z1285,Z2240,Z3553⟩,⟨Z693,Z1438,Z2594,Z3794⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3966,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z902 82),(R u103 Z1779 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4075,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1120 82),(R u103 Z2047 103),(R u127 Z3258 127)⟩,⟨Z592,(R u82 Z1329 82),Z2307,Z3615⟩,⟨Z720,Z1481,(R Z2641 u119 119),Z3847⟩⟩,⟨⟨⟨Z186,Z3988,Z186,Z186⟩,(R u87 Z950 87),(R u98 Z1837 98),Z2968⟩,⟨⟨(R u65 Z450 65),(R Z4120 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u87 Z1212 87),(R (R Z2116 u97 97) u107 107),Z3355⟩,⟨Z625,(R Z1389 u95 95),Z2344,Z3666⟩,⟨(R (R Z775 u71 71) u95 95),Z1532,Z2682,Z3899⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4013,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z997 82),(R u34 Z1910 34),(R u127 Z3051 127)⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,Z1247,(R u98 Z2161 98),Z3462⟩,⟨Z652,Z1412,(R (R Z2456 u47 47) u64 64),Z3745⟩,⟨Z791,(R (R Z1628 u31 31) u64 64),(R (R u117 Z2751 117) u125 125),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3950 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z829 u112 112),(R u34 Z1723 34),Z2898⟩,⟨⟨Z395,Z4058,Z395,Z395⟩,(R u18 Z1077 18),(R (R u103 (R Z2010 u71 71) 103) u119 119),(R Z3122 u128 128)⟩,⟨(R Z560 u107 107),(R u18 Z1293 18),Z2269,Z3574⟩,⟨Z700,Z1442,(R u55 Z2606 55),Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3972 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z909 82),(R u34 Z1800 34),Z2946⟩,⟨⟨(R u1 Z421 1),Z4083,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R u87 (R Z1178 u71 71) 87) u119 119),Z2064,Z3319⟩,⟨Z598,Z1337,Z2315,Z3620⟩,⟨Z724,(R (R Z1499 u95 95) u125 125),(R Z2646 u119 119),Z3858⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3996 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u87 Z961 87),(R u98 Z1841 98),(R u126 Z2992 126)⟩,⟨⟨Z460,Z4125,Z460,Z460⟩,(R u87 Z1216 87),(R u34 Z2125 34),Z3399⟩,⟨Z632,(R Z1393 u95 95),Z2362,Z3716⟩,⟨Z779,(R u126 Z1536 126),Z2693,Z3904⟩⟩,⟨⟨⟨Z275,Z4036,Z275,Z275⟩,(R u82 Z1007 82),(R u98 Z1932 98),(R Z3068 u107 107)⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,Z1259,(R (R Z2195 u47 47) u59 59),Z3467⟩,⟨Z657,Z1423,(R Z2461 u64 64),Z3758⟩,⟨Z795,Z1643,(R u117 Z2782 117),Z3926⟩⟩⟩,⟨⟨⟨⟨Z88,Z3955,Z88,Z88⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z400 u71 71),Z4063,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1088 18),Z2028,(R u126 Z3222 126)⟩,⟨(R Z564 u107 107),(R u18 Z1305 18),Z2283,Z3589⟩,⟨Z706,Z1446,Z2624,Z3829⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3977,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z2954⟩,⟨⟨(R u65 Z434 65),Z4095,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,Z2076,Z3327⟩,⟨Z613,(R (R Z1364 u31 31) u59 59),(R Z2326 u125 125),Z3637⟩,⟨Z751,Z1503,Z2656,Z3864⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4000 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z970,(R u117 (R u103 Z1881 103) 117),(R u126 Z2998 126)⟩,⟨⟨Z486,Z4130,Z486,Z486⟩,Z1223,(R u34 Z2137 34),Z3434⟩,⟨Z638,Z1399,(R u126 Z2374 126),Z3722⟩,⟨Z783,(R u126 Z1541 126),(R u117 Z2732 117),Z3911⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4042,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1023,(R u98 Z1943 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z528,Z4154,Z528,Z528⟩,Z1265,Z2227,Z3493⟩,⟨Z663,Z1427,(R Z2538 u97 97),Z3762⟩,⟨Z805,(R (R Z1654 u95 95) u128 128),(R u117 Z2789 117),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3961,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912⟩,⟨⟨Z405,(R Z4070 u112 112),Z405,Z405⟩,(R u82 Z1109 82),(R u103 Z2040 103),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z584,(R u82 Z1322 82),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z713,(R (R Z1470 u31 31) u61 61),Z2634,Z3837⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,(R Z938 u23 23),(R u98 Z1827 98),(R Z2961 u125 125)⟩,⟨⟨(R u65 Z443 65),(R (R Z4115 u107 107) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1200,Z2100,Z3337⟩,⟨Z617,Z1375,Z2330,Z3644⟩,⟨(R (R Z771 u71 71) u95 95),Z1527,Z2678,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4009,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z981 18),(R u117 (R u103 Z1894 103) 117),(R u126 Z3010 126)⟩,⟨⟨Z498,(R Z4135 u112 112),Z498,Z498⟩,Z1227,(R u98 Z2152 98),Z3452⟩,⟨Z647,Z1404,(R u127 Z2424 127),Z3735⟩,⟨Z787,Z1547,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨Z353,Z4047,Z353,Z353⟩,(R u117 (R u87 Z1053 87) 117),(R u98 Z1950 98),Z3099⟩,⟨⟨Z532,Z4163,Z532,Z532⟩,Z1274,Z2232,Z3505⟩,⟨Z669,Z1432,(R u98 (R u82 Z2577 82) 98),Z3769⟩,⟨Z811,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2811 55) 63),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
