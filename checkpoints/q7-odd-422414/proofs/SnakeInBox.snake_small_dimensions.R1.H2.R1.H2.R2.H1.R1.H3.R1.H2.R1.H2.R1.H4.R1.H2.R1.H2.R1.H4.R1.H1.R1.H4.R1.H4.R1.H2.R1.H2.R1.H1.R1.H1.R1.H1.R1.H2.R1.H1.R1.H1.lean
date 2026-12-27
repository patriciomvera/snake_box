import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2208675 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981358) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417261) (lf 12617996333166656897094) (lf 8658067569)) (node (node (lf 1187857) (lf 128657893703776) (lf 1187857) (lf 1187857)) (lf 12416622741) (lf 106390194929471084095537232) (lf 3440955)) (node (lf 6789122479188201341064) (lf 696393) (lf 59930565173291) (lf 3178861)) (node (lf 15100813465) (lf 1504253957890457670) (lf 1666395090623021106) (lf 123155503644696))) (node (node (node (lf 10134610055) (lf 639034) (lf 10134610055) (lf 10134610055)) (lf 26941189349415) (lf 66526963769429) (lf 3514795)) (node (node (lf 3422773267) (lf 131957099724906) (lf 3422773267) (lf 3422773267)) (lf 66524279136309) (lf 128658297348258) (lf 3342663)) (node (lf 6107389979) (lf 127008023044231) (lf 62129722712141) (lf 3309941)) (node (lf 1482915) (lf 132505178579089) (lf 68727597867093) (lf 119857237147676))) (node (node (node (lf 900812294115631238) (lf 16241279043) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653521) (lf 14698561738) (lf 3473695)) (node (lf 29139004497941) (lf 1414163272303001642) (lf 127558852821190) (lf 3211609)) (node (lf 86322065875085) (lf 1663051) (lf 139104396091565) (lf 3441023)) (node (lf 126455045701766) (lf 63227757748243) (lf 1135041812513849524) (lf 639011))) (node (node (node (lf 7453250302387237781643) (lf 126458199326806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133052988022946) (lf 105181121517887267174711324) (lf 3457327)) (node (lf 3691175943) (lf 16980091053) (lf 108807751488355205353373736) (lf 3309923)) (node (lf 1318945) (lf 5436448843) (lf 13577380161131920359472) (lf 126453501706256)) (node (lf 15637749897) (lf 1089988771796639890) (lf 70926889558077) (lf 16643981347)))) (node (node (node (node (lf 1204363) (lf 639030) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 118211661586583) (lf 8657969249)) (node (node (lf 10035389090458612408328) (lf 138553498501216) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 16443154581) (lf 1843408) (lf 3244349)) (node (lf 828750302635278472) (lf 1745101) (lf 1630362445917274154) (lf 3285391)) (node (lf 352291) (lf 62128917192783) (lf 133605898215603) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 827450) (lf 13355901063) (lf 13355901063)) (lf 166029410254886) (lf 53332287234073) (lf 3391755)) (node (node (lf 10134659219) (lf 133057014022256) (lf 10134659219) (lf 10134659219)) (lf 12416622745) (lf 860261) (lf 3408207)) (node (lf 120407060603027) (lf 5436416071) (lf 68727060930637) (lf 3408249)) (node (lf 98967590600866) (lf 132506252353681) (lf 139104933028083) (lf 128653330300956))) (node (node (node (lf 5033517067) (lf 14630469710) (lf 5033517067) (lf 5033517067)) (lf 1080961228892078224) (lf 120410617757850) (lf 3195173)) (node (lf 117108525703317) (lf 1548349) (lf 127558852591782) (lf 3490139)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 1080994218401956012) (lf 83572547584016)) (node (lf 7046766631) (lf 102158438020455122562727954) (lf 66528306077753) (lf 14630469667))) (node (node (node (lf 42333143965709) (lf 136353804124246) (lf 42333143965709) (lf 42333143965709)) (lf 3825639475) (lf 794719) (lf 3244337)) (node (lf 118207768879251) (lf 1135011022027194524) (lf 136904835915977) (lf 3424615)) (node (lf 2214797329) (lf 7315529805) (lf 132506789224625) (lf 136349106503696)) (node (lf 58827026571307) (lf 6241820755) (lf 14020102025498824900700) (lf 442414)))) (node (node (node (node (lf 1105927) (lf 827446) (lf 1105927) (lf 1105927)) (lf 11611234445) (lf 118211594469526) (lf 3227907)) (node (node (lf 114910844559501) (lf 16241279077) (lf 114910844559501) (lf 114910844559501)) (lf 31339772698647) (lf 15101198496) (lf 3547567)) (node (lf 3959660571) (lf 56630151028807) (lf 129758144512202) (lf 3482023)) (node (lf 1400995) (lf 53331750395921) (lf 1099011914909499570) (lf 10469269532))) (node (node (node (lf 40133852274697) (lf 16241279034) (lf 40133852274697) (lf 40133852274697)) (lf 26941189333009) (lf 51133398278219) (lf 3424531)) (node (node (lf 10403111059) (lf 138554706460786) (lf 10403111059) (lf 10403111059)) (lf 16711622825) (lf 57731273482311) (lf 3162451)) (node (lf 119857237680266) (lf 7047094345) (lf 110016824881924623227781164) (lf 3219847)) (node (lf 56628540153895) (lf 1080987069898621072) (lf 139104664576181) (lf 138548935098396))) (node (node (node (lf 11476770955) (lf 15704342606) (lf 11476770955) (lf 11476770955)) (lf 63225878454323) (lf 53332555816989) (lf 3326245)) (node (lf 1237015) (lf 68723570860077) (lf 62129454243913) (lf 3318163)) (node (lf 846763051944411276) (lf 99740291233316286277107722) (lf 70926084186217) (lf 9664053264)) (node (lf 11879653543) (lf 133605361361107) (lf 13872528070710125068344) (lf 1335397))) (node (node (node (lf 112710479093899) (lf 126458467762266) (lf 112710479093899) (lf 112710479093899)) (lf 7852204085) (lf 6376054863) (lf 3424565)) (node (lf 1253401) (lf 1515697) (lf 136905372803241) (lf 3178857)) (node (lf 88521223381137) (lf 13758980237) (lf 132506722107568) (lf 10939990040)) (node (lf 58827026554891) (lf 7852499029) (lf 139104664527037) (lf 14362001454)))) (node (node (node (node (lf 9597689991) (lf 16241279030) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 53332287348809) (lf 3326211)) (node (node (lf 7674638256168252850312) (lf 131956831289446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396146674501730326) (lf 106993846205060452603936802) (lf 3260741)) (node (lf 3959644179) (lf 56630687883271) (lf 1062978719843958954) (lf 3424627)) (node (lf 434221) (lf 62127843385361) (lf 66528306159701) (lf 10469457948))) (node (node (node (lf 110511187370119) (lf 14362001475) (lf 110511187370119) (lf 110511187370119)) (lf 11216124826914660876304) (lf 12765570287955625000986) (lf 3391773)) (node (lf 14161240211) (lf 33539064487979) (lf 1612345848116297766) (lf 3359063)) (node (lf 51131384602653) (lf 13490512009) (lf 139104127639757) (lf 3441021)) (node (lf 56628540137479) (lf 63227757764691) (lf 136905641074869) (lf 1335350))) (node (node (node (lf 13624270987) (lf 16912449614) (lf 13624270987) (lf 13624270987)) (lf 92487031301390908245950482) (lf 53332555767837) (lf 3309867)) (node (lf 47832447000599) (lf 11658900734476825231388) (lf 66528037642313) (lf 3473761)) (node (lf 1288081172622163990) (lf 129207314768011) (lf 13577380161132188991568) (lf 117657408552976)) (node (lf 12416589993) (lf 120410953375891) (lf 136905574121656) (lf 16107044899))) (node (node (node (lf 918828891648401546) (lf 136354072559706) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685058227) (lf 53332555800657) (lf 3506487)) (node (lf 84122774184073) (lf 581699) (lf 1117020816129196200) (lf 3391851)) (node (lf 123705863938193) (lf 44535523139655) (lf 64329148424243) (lf 10201096216)) (node (lf 129204227498123) (lf 134154714497172) (lf 16980476092) (lf 15435874350))))) (node (node (node (node (node (lf 1138823) (lf 16912449582) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 12617996333166656897046) (lf 8658067553)) (node (node (lf 26939175837705) (lf 131956428636256) (lf 26939175837705) (lf 26939175837705)) (lf 16443187381) (lf 106390194929471084095537184) (lf 3473723)) (node (lf 720660063086346376) (lf 11953940565911115726914) (lf 59930564976683) (lf 3244397)) (node (lf 15100813457) (lf 1712209) (lf 134706483716307) (lf 10201374744))) (node (node (node (lf 11208351879) (lf 14362001466) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417126) (lf 53332287332377) (lf 3547567)) (node (node (lf 5570256915) (lf 133056611369066) (lf 5570256915) (lf 5570256915)) (lf 31339772715033) (lf 133056343859362) (lf 3162443)) (node (lf 50031738707987) (lf 117661167575174) (lf 68726792478797) (lf 3342709)) (node (lf 1417385) (lf 132506252353737) (lf 68727597867061) (lf 123155772080156))) (node (node (node (lf 1138699) (lf 16643981379) (lf 1138699) (lf 1138699)) (lf 16174686377) (lf 14698561690) (lf 3490079)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 127558852821158) (lf 3359067)) (node (lf 103914386186389) (lf 50033081294923) (lf 132507057627309) (lf 3473791)) (node (lf 1384489) (lf 63228026183699) (lf 1135043461982617780) (lf 1335374))) (node (node (node (lf 1155085) (lf 128657222615126) (lf 1155085) (lf 1155085)) (lf 1089970077883973778) (lf 6510338139) (lf 3506479)) (node (lf 5838659591) (lf 16980091037) (lf 136905372803303) (lf 3342691)) (node (lf 2214830105) (lf 6241755211) (lf 132507057856721) (lf 128652524994576)) (node (lf 8560118009301034123400) (lf 1089990970819895442) (lf 68727329366109) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 14362001462) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 14430126278) (lf 3162371)) (node (node (lf 97316511015053) (lf 15435874405) (lf 97316511015053) (lf 97316511015053)) (lf 9002857885867424759956) (lf 15101198496) (lf 3277117)) (node (lf 828750302635262088) (lf 14228750536) (lf 1630361895557480490) (lf 3375473)) (node (lf 417827) (lf 53331750412305) (lf 134156727894226) (lf 133051108442136))) (node (node (node (lf 13356032135) (lf 15435874362) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 66526963769369) (lf 3457291)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 16711622837) (lf 893029) (lf 3457359)) (node (lf 120407060603019) (lf 5973286983) (lf 68727060930605) (lf 3424633)) (node (lf 1368103) (lf 1008921229187940496) (lf 136905641320661) (lf 131951865233436))) (node (node (node (lf 9814001136677395988491) (lf 15033172046) (lf 9814001136677395988491) (lf 9814001136677395988491)) (lf 1466419) (lf 53332555817045) (lf 3227941)) (node (lf 117110136348821) (lf 33539064504349) (lf 127008761233574) (lf 3539291)) (node (lf 720662262378037388) (lf 50033081278475) (lf 1135037413930401964) (lf 85771570872336)) (node (lf 3825606697) (lf 120410953392339) (lf 66528305946681) (lf 14631067738))) (node (node (node (lf 86321394720907) (lf 138552827412566) (lf 86321394720907) (lf 86321394720907)) (lf 4094074931) (lf 6376087639) (lf 3162419)) (node (lf 118207768879239) (lf 1548473) (lf 136904835915945) (lf 3457383)) (node (lf 6509830169) (lf 7315628109) (lf 132506990739664) (lf 138548129792016)) (node (lf 58827831877675) (lf 7852433491) (lf 14020102025498824900668) (lf 475182)))) (node (node (node (node (lf 2617434119) (lf 15435874358) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 14430027926) (lf 3260675)) (node (node (lf 6493974569610265067656) (lf 16643981413) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 30239992635415) (lf 15101198496) (lf 3178821)) (node (lf 6107144219) (lf 56630687948871) (lf 129758144512170) (lf 3539313)) (node (lf 1466531) (lf 62127843418129) (lf 133605831098546) (lf 10940022812))) (node (node (node (lf 84122371432583) (lf 16643981370) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688745) (lf 51133398212635) (lf 3211543)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 16711622809) (lf 57731273482279) (lf 3277139)) (node (lf 119857170497674) (lf 7047159881) (lf 139104396091627) (lf 3375485)) (node (lf 30239724199943) (lf 8855446076609772716176) (lf 134706483601589) (lf 376867))) (node (node (node (lf 13624254603) (lf 16107044942) (lf 13624254603) (lf 13624254603)) (lf 32439284424723) (lf 68725718605901) (lf 3211559)) (node (lf 1677910035) (lf 68723570860061) (lf 62129454243881) (lf 3375457)) (node (lf 846764701413179532) (lf 129207314784459) (lf 62129722695761) (lf 9664118800)) (node (lf 12416524455) (lf 120410819158163) (lf 13872528070709319761976) (lf 15436374118))) (node (node (node (lf 95118293082253) (lf 128657491050586) (lf 95118293082253) (lf 95118293082253)) (lf 7852236853) (lf 778327) (lf 3408183)) (node (lf 31338296188951) (lf 1515681) (lf 132506789159081) (lf 3211625)) (node (lf 10805813401) (lf 15906513101) (lf 1085497268139327664) (lf 10200924184)) (node (lf 58827831861259) (lf 16443416787) (lf 16980541676) (lf 14630469678)))) (node (node (node (node (lf 10134560903) (lf 16643981366) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 66526963769431) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 133056342933606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146124410372118) (lf 106994141352965631956762658) (lf 3293509)) (node (lf 6107127827) (lf 98531217821732469624815622) (lf 129207784521898) (lf 3506547)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 66528306159669) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 11879686289) (lf 12765570287955624935450) (lf 3359007)) (node (lf 14161436819) (lf 33539064487963) (lf 1612345848116068390) (lf 3424599)) (node (lf 85835946946058649289785356) (lf 15638077641) (lf 139104127639725) (lf 3359103)) (node (lf 88858040197222780681601030) (lf 63228026200147) (lf 139104664330421) (lf 475171))) (node (node (node (lf 11476885643) (lf 119861129461846) (lf 11476885643) (lf 11476885643)) (lf 92487031319405306755432466) (lf 68725987057741) (lf 3326251)) (node (lf 3691175955) (lf 12685058205) (lf 66528037642281) (lf 3490145)) (node (lf 157236471267354) (lf 119860459298954) (lf 13577380161132188991536) (lf 119856431841296)) (node (lf 11879653513) (lf 133605092909203) (lf 16712106168) (lf 16107462768))) (node (node (node (lf 9664848010) (lf 138553095848026) (lf 9664848010) (lf 9664848010)) (lf 12148170901) (lf 53332555800609) (lf 3522871)) (node (lf 101715094462613) (lf 614467) (lf 1117024664621220008) (lf 3457387)) (node (lf 15100813469) (lf 12322848423588720623686) (lf 1666395641519816786) (lf 10201186328)) (node (lf 94569476931722) (lf 1761367) (lf 1056863) (lf 15704342574))))) (node (node (node (node (node (lf 1204359) (lf 475190) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 12617996333166656798742) (lf 8658034801)) (node (node (lf 44533509398537) (lf 133055940280416) (lf 44533509398537) (lf 44533509398537)) (lf 12685058197) (lf 106390194929471084095471648) (lf 3506491)) (node (lf 828750302635278484) (lf 1679561) (lf 1630362445917470794) (lf 3309933)) (node (lf 1335331) (lf 53331750412365) (lf 134706483716275) (lf 126454038577176))) (node (node (node (lf 13355835527) (lf 14630469690) (lf 13355835527) (lf 13355835527)) (lf 166029477404714) (lf 66526426865689) (lf 3383707)) (node (node (lf 5570453523) (lf 136355146301546) (lf 5570453523) (lf 5570453523)) (lf 66524279136297) (lf 133056612294818) (lf 3342667)) (node (lf 50031738707979) (lf 126457260597382) (lf 68726792478765) (lf 3252619)) (node (lf 1482921) (lf 123709085524113) (lf 112434676543674628493180980) (lf 10469810204))) (node (node (node (lf 2885902347) (lf 16912449603) (lf 2885902347) (lf 2885902347)) (lf 132503030800529) (lf 14698496154) (lf 3522847)) (node (lf 117108257235091) (lf 1414163272302936090) (lf 1044962122311188646) (lf 3391835)) (node (lf 103914386186381) (lf 58829174317131) (lf 139104127393965) (lf 3506559)) (node (lf 3288670247) (lf 102157552558725185994768402) (lf 2039929) (lf 14362001443))) (node (node (node (lf 15944059559947) (lf 131955757547606) (lf 15944059559947) (lf 15944059559947)) (lf 133052920774802) (lf 6510338135) (lf 3522863)) (node (lf 5838921751) (lf 139100905971869) (lf 132506789404873) (lf 3359079)) (node (lf 2214830097) (lf 7315497035) (lf 132507057856689) (lf 131951059927056)) (node (lf 1400875) (lf 1744981) (lf 68727329235005) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 14630469686) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 118211594469526) (lf 3187075)) (node (node (lf 114910844559503) (lf 15704342629) (lf 114910844559503) (lf 114910844559503)) (lf 31339772796967) (lf 1843360) (lf 3309885)) (node (lf 1269787) (lf 1630279) (lf 130307900334283) (lf 3408241)) (node (lf 811043) (lf 62127843434513) (lf 134156727894194) (lf 136349643374616))) (node (node (node (lf 13745036271623) (lf 15704342586) (lf 13745036271623) (lf 13745036271623)) (lf 26941189365777) (lf 103972048106303450790821912) (lf 3457297)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (lf 136901614280857) (lf 958565) (lf 3490127)) (node (lf 85772310036618) (lf 7047028807) (lf 110016382146554406048989228) (lf 3449251)) (node (lf 30239724216359) (lf 1080978823225868432) (lf 136905641320629) (lf 133051376877596))) (node (node (node (lf 9597722763) (lf 827470) (lf 9597722763) (lf 9597722763)) (lf 32439284441139) (lf 53332555817037) (lf 3260709)) (node (lf 954862087250813074) (lf 68723570860085) (lf 1908841) (lf 3244381)) (node (lf 846764701413228692) (lf 58829174300683) (lf 1135039063399170220) (lf 9663963152)) (node (lf 7046832169) (lf 133605092925651) (lf 13872528070710125199448) (lf 15033172003))) (node (node (node (lf 95117487743115) (lf 123159932829786) (lf 95117487743115) (lf 95117487743115)) (lf 7852171315) (lf 6376087631) (lf 3277107)) (node (lf 83573018345606) (lf 1548465) (lf 128108608430249) (lf 3506535)) (node (lf 6509830161) (lf 14027432139) (lf 132506990739632) (lf 85772107743256)) (node (lf 32438747488267) (lf 5704933397) (lf 14020102025498824769596) (lf 548910)))) (node (node (node (node (lf 4764917767) (lf 15704342582) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 118211594469526) (lf 3285391)) (node (node (lf 7674566190327676371080) (lf 16912449637) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396146674501828646) (lf 1859683) (lf 3195205)) (node (lf 32437539397651) (lf 47834057990151) (lf 1062978719843958954) (lf 3359091)) (node (lf 1859747) (lf 62128917192777) (lf 2007157) (lf 10469359644))) (node (node (node (lf 110510650499207) (lf 16912449594) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688721) (lf 50033349713947) (lf 3424537)) (node (lf 14161207443) (lf 136901614182553) (lf 57731273252903) (lf 3293523)) (node (lf 1286173) (lf 14027399367) (lf 132507057873101) (lf 3391869)) (node (lf 56628540203047) (lf 1728595) (lf 139104933028053) (lf 1335342))) (node (node (node (lf 10403045515) (lf 16241279054) (lf 10403045515) (lf 10403045515)) (lf 63225878470707) (lf 68725718605853) (lf 3162411)) (node (lf 3691192343) (lf 11658617006051033448476) (lf 66527500755017) (lf 3408225)) (node (lf 2214813719) (lf 120410282221707) (lf 62129722695729) (lf 9664151568)) (node (lf 11342766217) (lf 133604958691475) (lf 136905641238713) (lf 15704342563))) (node (node (node (lf 112710479126669) (lf 131956025983066) (lf 112710479126669) (lf 112710479126669)) (lf 93091568025198314593337364) (lf 778319) (lf 3424567)) (node (lf 84628054252200188107210772) (lf 1450145) (lf 136904835670185) (lf 3309929)) (node (lf 123705863938201) (lf 14027432077) (lf 1990771) (lf 10200989720)) (node (lf 90067113590792198824411146) (lf 14295916693) (lf 139104597409980) (lf 15033172014)))) (node (node (node (node (lf 11208302727) (lf 16912449590) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 53332287348761) (lf 3449251)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 106994141370980030466244642) (lf 3342661)) (node (lf 3959644171) (lf 127008023060679) (lf 1941613) (lf 3539315)) (node (lf 1384611) (lf 132506252353741) (lf 68727329415253) (lf 10469621788))) (node (node (node (lf 110511187435657) (lf 15704342595) (lf 110511187435657) (lf 110511187435657)) (lf 16174686381) (lf 12765570287405265141786) (lf 3408159)) (node (lf 1220629) (lf 33539064422427) (lf 1612345298024710182) (lf 3473751)) (node (lf 85837127663781805736280084) (lf 15638012041) (lf 130307900154029) (lf 3383707)) (node (lf 127004935774343) (lf 63228026216531) (lf 1135043461982863540) (lf 1335354))) (node (node (node (lf 13624369291) (lf 123159664394326) (lf 13624369291) (lf 13624369291)) (lf 133602810945683) (lf 53332555702301) (lf 3408175)) (node (lf 5838659603) (lf 16980091061) (lf 108807456308923179341512744) (lf 3514795)) (node (lf 157236471267350) (lf 128656552321162) (lf 13577312604388730732592) (lf 123154966773776)) (node (lf 15637815465) (lf 133605361344659) (lf 16712007864) (lf 16241279011))) (node (node (node (lf 9664848006) (lf 15033213024) (lf 9664848006) (lf 9664848006)) (lf 16443154611) (lf 53332555735073) (lf 3359035)) (node (lf 101715094462601) (lf 680003) (lf 1925227) (lf 3506539)) (node (lf 10805780625) (lf 1504253957957607498) (lf 1666395641519816754) (lf 117657945423896)) (node (lf 128654404575394) (lf 48934106587207) (lf 25636634718) (lf 16107044910))))) (node (node (node (node (node (lf 1335431) (lf 548918) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 12617996332616565440534) (lf 8658034785)) (node (node (lf 10035389090458612408332) (lf 136354475212896) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 16443220149) (lf 106390194929471083827036192) (lf 3522875)) (node (lf 828746454143238280) (lf 1745097) (lf 1630362445917470762) (lf 3342701)) (node (lf 319523) (lf 53331750412361) (lf 134706483585203) (lf 128653061865496))) (node (node (node (lf 11208417415) (lf 15033172026) (lf 11208417415) (lf 11208417415)) (lf 166029477404710) (lf 66526963769417) (lf 3424519)) (node (node (lf 82814444134824463330082835) (lf 138554169589866) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 66524279136281) (lf 827491) (lf 3359055)) (node (lf 85232590957988797898440714) (lf 1646665) (lf 59930564993069) (lf 3375481)) (node (lf 1482925) (lf 132505178546321) (lf 112434676557187076642734132) (lf 126454307012636))) (node (node (node (lf 5033385995) (lf 14362001486) (lf 5033385995) (lf 5033385995)) (lf 16174686353) (lf 120410617757850) (lf 3178789)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 1044962122311188646) (lf 3440987)) (node (lf 103914386137229) (lf 58829040082955) (lf 1135039063399416012) (lf 3539327)) (node (lf 3825541159) (lf 102158438002440724053245970) (lf 66528306077785) (lf 14362632278))) (node (node (node (lf 24740957921293) (lf 133055269191766) (lf 24740957921293) (lf 24740957921293)) (lf 1482805) (lf 6510338127) (lf 3178801)) (node (lf 84023517546404981246148614) (lf 139100905906333) (lf 132506789404841) (lf 3408231)) (node (lf 6509830173) (lf 6241787981) (lf 132507057660081) (lf 133050571571216)) (node (lf 32438747504683) (lf 5973385299) (lf 68726792364093) (lf 16912769148)))) (node (node (node (node (lf 89070240874630) (lf 15033172022) (lf 89070240874630) (lf 89070240874630)) (lf 12684992683) (lf 14430126230) (lf 3195139)) (node (node (lf 97316510998665) (lf 16107044965) (lf 97316510998665) (lf 97316510998665)) (lf 31339772796951) (lf 15101198496) (lf 3350935)) (node (lf 1946378259) (lf 47834058006599) (lf 130307900334251) (lf 3457393)) (node (lf 1368227) (lf 62128917192781) (lf 134156727763122) (lf 138548666662936))) (node (node (node (lf 22541666230281) (lf 16107044922) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688749) (lf 1794139) (lf 3490065)) (node (node (lf 14161191059) (lf 136355683172466) (lf 14161191059) (lf 14161191059)) (lf 12416524441) (lf 1892455) (lf 3539279)) (node (lf 119857237680274) (lf 5973352521) (lf 110016824868412175078228012) (lf 3187075)) (node (lf 56628003282983) (lf 1080987069898653840) (lf 139104664576213) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 15435874382) (lf 10403029131) (lf 10403029131)) (lf 63225610018867) (lf 68725987057755) (lf 3309861)) (node (lf 954862087519248530) (lf 33539064438813) (lf 66528037642343) (lf 3342685)) (node (lf 846764701413228684) (lf 99739700883462732043010058) (lf 1974385) (lf 10939924496)) (node (lf 7046897705) (lf 118211795902611) (lf 13872528070710125199416) (lf 15033720928))) (node (node (node (lf 95118293049483) (lf 14630559834) (lf 95118293049483) (lf 95118293049483)) (lf 4094107701) (lf 778331) (lf 3309875)) (node (lf 117657878806662) (lf 1548449) (lf 136905372803273) (lf 3539303)) (node (lf 18143888220177) (lf 15906480331) (lf 132506990543024) (lf 10200834072)) (node (lf 58827831894059) (lf 6241853525) (lf 14020102025498287898684) (lf 639022)))) (node (node (node (node (lf 9666409167489918369799) (lf 16107044918) (lf 9666409167489918369799) (lf 9666409167489918369799)) (lf 11879686285) (lf 53332287348821) (lf 3293443)) (node (node (lf 7674638256168252850316) (lf 128658296356966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396146674501828630) (lf 63229100089443) (lf 3227973)) (node (lf 50031738724379) (lf 56630151012359) (lf 129758144315562) (lf 3391859)) (node (lf 434217) (lf 53331750363153) (lf 68727597867123) (lf 10469425180))) (node (node (node (lf 92919001325703) (lf 639043) (lf 92919001325703) (lf 92919001325703)) (lf 62125695672337) (lf 12765570287955625001034) (lf 3244315)) (node (lf 12013756563) (lf 1116994424494424216) (lf 1612345848116297798) (lf 3342675)) (node (lf 33537319477275) (lf 15638012103) (lf 132507057873069) (lf 3416479)) (node (lf 56628003266567) (lf 50033618231379) (lf 139104933028021) (lf 442403))) (node (node (node (lf 11476787339) (lf 16643981390) (lf 11476787339) (lf 11476787339)) (lf 63225610002451) (lf 68725987057749) (lf 3244331)) (node (lf 5838675991) (lf 11658900734477227950124) (lf 66527500754985) (lf 3440993)) (node (lf 157232310468630) (lf 129206375243915) (lf 70926084153393) (lf 9664315408)) (node (lf 15637749927) (lf 133605361377491) (lf 16712106216) (lf 15704809578))) (node (node (node (lf 112711552966797) (lf 133055537627226) (lf 112711552966797) (lf 112711552966797)) (lf 12416622771) (lf 1843297) (lf 3473719)) (node (lf 84628054252200188107210760) (lf 103366442483872) (lf 1080992019110232232) (lf 3342697)) (node (lf 10805813393) (lf 1062963875027697804) (lf 64329148555347) (lf 10201022488)) (node (lf 90068884532266470469812234) (lf 16443416725) (lf 16980541628) (lf 827438)))) (node (node (node (node (lf 13355786375) (lf 548922) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488486540) (lf 66526426882073) (lf 3482023)) (node (node (lf 5570224147) (lf 138553901154406) (lf 5570224147) (lf 5570224147)) (lf 31339772813337) (lf 133606435250403) (lf 3211591)) (node (lf 6107127819) (lf 118210990497927) (lf 68727060930667) (lf 3277173)) (node (lf 1417379) (lf 123709085556881) (lf 68727329415221) (lf 117658213859356))) (node (node (node (lf 110512261243017) (lf 16107044931) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833297) (lf 120410684874907) (lf 3440927)) (node (lf 15944596496403) (lf 32439015923739) (lf 128108608643271) (lf 3490135)) (node (lf 88521223397525) (lf 1044949476249747592) (lf 139104396091597) (lf 3408255)) (node (lf 92370185240710) (lf 50033618214931) (lf 1117027414004367540) (lf 1335363))) (node (node (node (lf 13624500363) (lf 14362124374) (lf 13624500363) (lf 13624500363)) (lf 98968060313746) (lf 68725987057693) (lf 3440943)) (node (lf 47832446984211) (lf 12684992669) (lf 108807751456828358694338600) (lf 3162467)) (node (lf 157236471218198) (lf 1679437) (lf 13577380161132188794928) (lf 9664503824)) (node (lf 15637881001) (lf 981902380739747986) (lf 2072701) (lf 16241680498))) (node (node (node (lf 9597698182) (lf 126458870415456) (lf 9597698182) (lf 9597698182)) (lf 12685090997) (lf 53332287299617) (lf 3391803)) (node (lf 101715094446217) (lf 811075) (lf 59930565173323) (lf 3539307)) (node (lf 123705863905425) (lf 1504253957957607494) (lf 1666395641519685682) (lf 119856968712216)) (node (lf 128654337392778) (lf 48934106488855) (lf 8658067577) (lf 16241279022))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd245ac3d70815 0x14ba45bc75d046a 0x119c1bd48b98956 0x1cf437248bb8712) (w 0x18ee39e863a917b 0x1ba445fc72d0cbd 0x21fc26788869183 0x2316396872a9187)) (q (w 0x1302463c121104d 0x133c2e648c9893e 0x21c4090882a9197 0x233e31d86d2919b) (w 0x1cec2fe48d182ba 0x1cf439348d38c4a 0x235e39e873a91ab 0x236e2fe88d98da6))) (q (q (w 0x22f439348dd890e 0x19f639e867c917b 0x12f446fc61f0dd5 0x235e46b872691c3) (w 0x75c27d48e38bfa 0x239e39e870a91cb 0x56c474c6230c89 0x1a5c392870291d7)) (q (w 0x18ba297c3030a5e 0x6d4111462f8dba 0x23be3a285fc91db 0x19142fe86230e8d) (w 0x198438886408c8b 0x23ce186840091e3 0x56a47ac0eb0825 0x7bc11248f78242)))) (q (q (q (w 0x19ae397866a91f3 0x17aa47dc2830b85 0x23f62ff85a3059a 0x1b9247fc3350825) (w 0x56a372c55911ce 0x3540ae48e791e2 0x9dc12f490182d6 0x2416299856a9207)) (q (w 0x1232483c2e3029d 0xb8c41a49098302 0x24363e3800e9217 0x1b6a312c6250e65) (w 0x1c44355490f8dba 0x1ab2489c7431223 0x187433a46ad8dba 0x245646784848c3b))) (q (q (w 0x19fa361c73d0d85 0x246631e89178e6e 0x3a3e5c7cb001d 0x1f3c007491b8fce) (w 0x1ef63de800e8f9f 0x1944181861b0d39 0x247e3a085fc923b 0x4ba490c61f0cc1)) (q (w 0x211a097c1310012 0xb0a098c47508e6 0x188433c49238496 0x1aea492c6430532) (w 0x24a631f89278e5a 0x18fa495c73d0d71 0x1ee4007492d8c3a 0x24be38887428f73))))) (q (q (q (q (w 0x198611385fd0cc2 0x206a332c6230cc9 0x24c6407880b0836 0x1cd2499c92b0da5) (w 0x188432149358e6e 0x188436d84848c87 0x96c30a866c8c43 0x1f1c0d446158c9a)) (q (w 0x1f1e34983028cdb 0x19423f3c7e70351 0x110a30dc19b0c36 0x16a42ed4651816a) (w 0x24e605b800e926f 0x163249dc9170ce5 0x127c289493d8b52 0x250639e86a6927f))) (q (q (w 0x1cdc36249438da6 0x251e4968156928b 0x19024a4c5a90bad 0x25361bf894b9222) (w 0x253e43284e310c1 0x254630185ff110d 0x254e3028609110d 0x255640786071035)) (q (w 0x19d24abc8df0d79 0x18043c44675917e 0x25340ae48bf8f1e 0x11cc3f849598fde) (w 0x257623a87ee92b7 0x257e239846f10b5 0x3a4b0c47510ad 0x1f0c00749638f6a)))) (q (q (q (w 0x259613d80ce8f87 0x259e43f86071139 0x25a611388f102b9 0x15c21e7c3cf081d) (w 0x13e24b5c1d103ae 0x25b62b7856d0676 0x25be41581110f4d 0x5723a2c6dd0e89)) (q (w 0x181c45549718c8a 0x1c3a4a9c9531106 0x145c252461f8c3e 0x106c400497380ba) (w 0x115443649758fe2 0x145a4bbc7a31112 0x15324bcc20f0436 0x7bc162497b86e6))) (q (q (w 0x69c15b497d85a6 0x1cb438c497f8346 0x24a4c0c6810e33 0x15b24c1c05100ae) (w 0xf2c20649858a3a 0x20340da8870930f 0x262e1e5830a9313 0x263638b87370ce5)) (q (w 0x1ca2312c6250e29 0x1c562e785e9126a 0x182a33ac6750451 0x432387298e5e) (w 0x7a40f8898f8336 0x264626685ce83e3 0x1c5a4c9c5990ba1 0x263414b49958e6e)))))) (q (q (q (q (q (w 0x7bc11449978afa 0x183430580009333 0x183648b86e68c17 0x17aa373c9350e19) (w 0x165c2bf470d8b2a 0x267639b865c9337 0x7bc400467f8cfe 0x954163499f9066)) (q (w 0x188e31186869343 0x128a4d1c1b50979 0x19f439944a3832a 0x26962f682c30cfb) (w 0xeaa4c6c98d0afd 0x269e2b6856f0676 0x26a602b80590a35 0x15f24d5c5330a25))) (q (q (w 0x11d442549ad8b2a 0x16542f949af88d2 0x26ce29985f29363 0xa9c06a8947052d) (w 0x1036074840c928f 0x66c358872f0c8d 0x1c5e4ce8716936b 0x26de2bd851d1361)) (q (w 0x1bea4dcc5950bed 0x26ee34186fb8e22 0x26f62fc82870be5 0x14224dfc2550585) (w 0x26ec16249c183de 0x1cdc37c49bb8a12 0x24a4e2c6731387 0x159c2a449c78482)))) (q (q (q (w 0x272e28e85f89393 0x13124e6c6230581 0x267437c44c58356 0x267628e856a8df3) (w 0x1a4c358c72f0d61 0x1a8e39786a2939f 0x17da4e8c59710b1 0xcdc0f149d38b6a)) (q (w 0x147c2f749d58672 0x2766495870a93af 0x1ba24edc3d70891 0xac20a49dd8e5a) (w 0x235435349df804e 0x15bc0ee84f891ab 0x10fc20749e18ad6 0x177414185c093c7))) (q (q (w 0x26dc28249e58bae 0x279e2ca85d6936f 0x13342ee49e9899a 0x176c0ef84f693d7) (w 0x6fc26149ed8bae 0x1dc63b8800e93df 0xc0c00087290d25 0x934129898e8d27)) (q (w 0x1bc16f81488e53 0x6760ce800e93e3 0x66a4f9c3a30615 0x11ac3f9491d923a) (w 0x119c3fa49f58fe2 0xf5c20749f78fde 0x27ee1a9844493f3 0x1fba4fec3d10885))))) (q (q (q (q (w 0x27fe24f87f90626 0x28062eb81df0bb5 0x56230ac6150335 0x1742501c47301ae) (w 0x165c46bc5fd11ae 0x281e46d8482940b 0x10dc504c9450e7d 0x180c2278a0b8bfa)) (q (w 0xd2c3494a0d88c6 0xcd42644a0f8686 0x127c2c54a118676 0x285648c82c49427) (w 0x110c220805d06b9 0xa5c496815c942f 0x9fc10d81a89433 0x286e2ed8a010be6))) (q (q (w 0x287628582bf0b01 0x162c26685950b99 0x90c2b64a1f8982 0x288e28f85049443) (w 0x562512c4e30ae1 0xedc3494a278242 0x101420080dd1453 0x28a61df8a289457)) (q (w 0x121a4f9c39d13e5 0xe2c516c15b119e 0x28c60888158945f 0x28ce18583cb06b5) (w 0x28d63a481650ed9 0x144251bc44f0875 0xe542ac4a398a72 0x14dc27d4a3b89a2)))) (q (q (q (w 0x28f62d985ab0352 0x28fe243894306f5 0xa5a520c0c90f29 0x14cc401492d925a) (w 0x291629b81a89487 0x176c50089ed04ee 0x290e52187fc948f 0x572524c6050bfe)) (q (w 0x1562525c4031252 0x139c2614a4d8712 0x29461c38486949f 0x1dca529c1670f29) (w 0x1d1435f4a5582d6 0x289a3a2c4050bfa 0x1cfc2fe4a578c8a 0x296e2278a0694b3))) (q (q (w 0x17f439a87370e7d 0xc0a52fc5e914bb 0x4143b9469d8d3a 0x113c1c48a4294c3) (w 0x402521c483090e 0x1ccc2f54a638066 0x15340de8a4e94cb 0xac2614a4f8352)) (q (w 0x293c0d18a3d0982 0x127c2c585b30b5e 0x24bc3754a4f8612 0x1ff426784b70bfa) (w 0x280452289ec8dd7 0x291648185da925f 0x1222533c40f0166 0x9ec1fc4a698706))))))) (q (q (q (q (q (q (w 0x1d0c2fe427b84be 0x1fe2536c71114d7 0x1b9425b46eb8dd6 0x29be2b185d68dcb) (w 0x175a538c1210fd5 0x1ba4539c4b7099a 0x29d62fe87410e5a 0x16ac3fc831308da)) (q (w 0x29de2d5858b092a 0x1b9626783890dc9 0x1d1235fc6dd0d7d 0x29e63f4874581ca) (w 0x25d453dc31308da 0x29ec3f74a7d8fe2 0x102c53dc7f10ff2 0xfe253fc7f3064a))) (q (q (w 0x2a0622a8a419482 0x2a0e20f89090ee5 0x29f43fa880114fe 0xc9420587f114ee) (w 0x29de3fc87f30fde 0x29f612f800903f5 0x1d1a53fc38306f5 0x17f41638a858c46)) (q (w 0x29de2208a76950f 0x232a544c3250815 0x2a363fe8a8b91c6 0x24547c7b504bd) (w 0x16cc2c9830906b6 0x110a548c50d0b16 0x164c54883591272 0x24e653b850d0f6a)))) (q (q (q (w 0x1d1c33dc6910cf5 0xa9c53bc5fd052e 0xa42074a9181b2 0x236c24040298816) (w 0x29ea54ac3831527 0x29ee49c87f30052 0x163c2d587b51489 0xa400289750b56)) (q (w 0x2a0c4004a979272 0x2a6254dc5ab1533 0x1ed454d858f148a 0x24e401487f1000a) (w 0x173a522ca970fea 0x291453d4a97853a 0x17dc13c825e948b 0x16cc5474a7b8f6a))) (q (q (w 0x2a66286858b0b26 0x2a6e00280030259 0x291254ec2d30585 0x24e40028a990882) (w 0x27be51e89ee9273 0x1ed420780b304bd 0x127c2c585930b66 0x68c4f74a3d9272)) (q (w 0x19ec14d49ef893e 0x139c19184c0948b 0x28f44f7854d0352 0x16cc3da8a4f0612) (w 0x24e424f858b0b5e 0x163c24f8a469273 0x292440085ab0b16 0x2a2249cc7b51272))))) (q (q (q (q (w 0x165452f49ef8052 0x200c300858b147b 0x293e186840a948f 0x1fbc4f688010dca) (w 0x2a263fc87fd0c02 0xc4c37289ed1001 0x180454487f10fde 0x12542c287f90ffa)) (q (w 0x1b9451e858e8dcb 0x1ff4300851d148e 0x200c22784630a6a 0x1b9649c830b0a72) (w 0x1222523c31314f1 0x2a261858a7986e6 0x1b9637287f51272 0x1fca54cc05b03f5))) (q (q (w 0xc2c1b786e50882 0x9f453e46e59272 0x127c2c585930a36 0xc2c1b7853d0dca) (w 0x28f2372c7b51272 0x1ff428e89ed0c12 0x118c29c8803089e 0xc2c1f989ec9273)) (q (w 0x24e63728939147b 0x1564536ca6d0e1d 0x14743f7838914fb 0x2004267860908c6) (w 0x1ff43fa89390ff2 0x15644ec84009273 0x276630483890626 0x1fba530c0f314c1)))) (q (q (q (w 0xaac49749d993b2 0x100a497c7b50bb6 0x5343ca4a9f81ca 0x584164810d026e) (w 0x1b1c52185ef0872 0x1cf439686d30e66 0xc4c20086b90d76 0x1fc449789750fde)) (q (w 0x113c1e683f507e6 0x14d4401830b0c06 0xed428e89390a66 0x1fd423187f90dca) (w 0x25d426789d8826f 0x5b43a8492f9002 0x160c54c851a9273 0xdbc29e84450f6a))) (q (q (w 0x4dc3f983d10616 0x3940ac49d98dca 0x14d44ec89ec9487 0x4dc3f983d10616) (w 0x14d43fe892f0dca 0xf443f8830b08ca 0x1fd409b87f307ae 0x1fe437283b50a3a)) (q (w 0x24be1e68a88826f 0x1b9409b8a791479 0xfcc537848893b3 0x1b944ec85350616) (w 0x29e409b49d9826e 0x2a8624481369513 0x1ff4267838314f9 0xf344fa8aa10a3a)))))) (q (q (q (q (q (w 0x1b94544830b07a2 0x1fe44ec88011492 0x1c44355837e9513 0x2a8618985fd0e86) (w 0x1fc424487ef0706 0xc2c1e883cd13ea 0x20045248a890a6a 0x1fe4372813713b2)) (q (w 0x276626784b6826f 0x38c06e8a0f0701 0x1c4435d86ab080e 0x2a263a087430e5a) (w 0x13ac26181d30bb9 0xc2c29e81a89547 0x176c552c3f30b5a 0x146a553c49f1546))) (q (q (w 0x14f40048aa983f6 0x2aae18583df06de 0x286e2d48a1b0bed 0x14f428d8a990889) (w 0x127c1e8830b06de 0x1a5c181453d8fe6 0x163405d89028d2f 0x127c5518aa7154a)) (q (w 0x2a663da86e5026e 0x1fbc552c3891525 0x2a9e401844f08c6 0x102424281610209) (w 0x13ec39b84c10daa 0xa242f481a50e6a 0x1cd62ca88fb0b86 0x1b9e2ac86e70bd1)))) (q (q (q (w 0x13042618321037d 0x6945474aad89f6 0xe2439a858d155a 0x10ac1ed87730fde) (w 0x200c2278aa712ea 0x14743da830b0a72 0x1ff409b849f0dca 0x1cd62318a991002)) (q (w 0x2a3e261802b0645 0x68c27d8aa78982 0x1c4435e8400955b 0x1564265870f061a) (w 0x2a9c26684fb03ae 0x1fc44ba87ef0712 0xed428e8735079a 0x1ff409b849f0dca))) (q (q (w 0x132a387c4631532 0x156239ac4c111ca 0x1c3c29e48e5899a 0x1c3e09b86e50f6a) (w 0x2aaa497c92f0dc9 0x24bc21786e50f6a 0x4dc24f870f0fea 0x2abe177848c9557)) (q (w 0x2ab42c68a7b0a99 0x2aac18483d507e6 0x1c3c3fa892f0dca 0x14f454c8137093e) (w 0x14f609b86e50f6a 0x2aa2387c4e30bad 0x6fc265492f86b6 0x139c49780030646))))) (q (q (q (q (w 0xf441e6849f154e 0x14f429b85350616 0x14f609b86e50f6a 0x138c18583f30bad) (w 0x200c30087fd0a6a 0x14f452488011436 0x4de37287b5026e 0xb1a29ec1810ee5)) (q (w 0x16a42f946e58242 0x279e4f385e8925f 0x1ed400780e914a9 0x29ee1a085169437) (w 0xd4c2204a9983ca 0x200a555c7f31553 0x2ac63008aad925e 0x28a450780df080d))) (q (q (w 0x1b8424e84bd0372 0xd2c181869b0da2 0x120445d8419082e 0x1b4c35d86e90d56) (w 0x1d0c39e872d0e22 0xc4c232873b0e82 0x113c2fe87ef0712 0x13f43fb87b30fda)) (q (w 0x1fe43fe830b06be 0x2aac3f884650fd2 0x3942034ab38616 0x12f426881b91452) (w 0xd2c2888495096e 0x1aac534837b0682 0x1cb438886bb0dd2 0x1fb42fe87410e86)))) (q (q (q (w 0xc2c1af87f70f66 0x1fbc189895b0fd2 0x1fc42ba8ab30fea 0x4dc3fe8ab113de) (w 0x2ab41858aab0ff2 0x1a9c1bf44d1826e 0x119424086d30e7a 0x10ea534c3890626)) (q (w 0x38c5158a0f023e 0x100420283bf076e 0x1aec39f87370d8a 0x12da515c7410e5a) (w 0x48421d4aad892a 0x101449984809567 0x2ad634d83029267 0x162a55bc46f0bf9))) (q (q (w 0x232c25b8595092a 0x1cf439687270dd2 0x133c302873b0e82 0x164c13e85c29573) (w 0x2ae42fe4abb8b16 0x2af64008ab98c0a 0x1ff42318ab90ff1 0x1fe44ba87ef0626)) (q (w 0x2aa43f887f31002 0x20045418abc9573 0x1fd43f783130fe2 0x27bc3f889f51572) (w 0x134418587f91552 0x82429744d18ffa 0x12041c38a2a8a5f 0x11b43fb87b30fda)))))))) (q (q (q (q (q (q (q (w 0x1cf4369844f0c06 0x724270473b8e76 0x1bd424e84b7097a 0xc0c34d86d10dc2) (w 0x1ba439d8419082e 0xc4c2fe87410e5a 0x1fb430189ef0fe2 0x13f42ba87f70f66)) (q (w 0x1fe42e2854f06be 0xc2c26887ef08da 0x15bc17a84908393 0x4dc0e487f5073a) (w 0x1dca0e4c4d10616 0x1a6e215840f01d2 0x25d439dca9513c1 0x1fd4231844f13de))) (q (q (w 0x20042ff84d1026e 0xe744f04a2b8392 0x4dc0e48a2b1507 0xb120e4c4d10616) (w 0x1d1c34886870242 0x181c16487eb0bfa 0x1fd44fb85f903ca 0x27841b689f30a2e)) (q (w 0x724401892f1002 0x726268830b026e 0x13461be89430909 0x4c1df83b7141d) (w 0x12f41bd840109aa 0x1bb435386b9096e 0x1b6c36986dd0e7a 0xc4c30384811266)))) (q (q (q (w 0x1b6e4e783028d73 0x72618581c91555 0x5b4376c2470ea1 0x79437287ea9267) (w 0x1b7436449cf8496 0x28ae179848c93ef 0x180c3fa8a958bb6 0x1fbc189895b14ea)) (q (w 0x1fe43da8a670fe2 0x29d654285fc94cf 0x7940868a870fd5 0x2a1612585170892) (w 0x4dc4978a671005 0x16ac2c584950b1e 0x39414b4a678392 0x29a62278a689557))) (q (q (w 0x1fbc534873b0ff9 0x4dc4f787f112ea 0x200c22787f914ce 0x1fe239dc1c90b5e) (w 0x23544654a69951a 0x34453048d59176 0x1af42e88405053a 0x58439e87110e4e)) (q (w 0xdec51f86a70d56 0x23543fe89e10706 0x27bc3f889750626 0x1fcc22083410fde) (w 0x299c40081370e76 0x7241fb85950ff2 0x29a420f853c8d7b 0x1fc455087ee8a7b))))) (q (q (q (q (w 0x1fd4244838313de 0x1fca35ec7f90d7a 0x27bc4ad473b88de 0x1fa235ec6bd11ab) (w 0x45c3f54a619522 0x2a4606483f8951b 0x2a0421d8a8d1481 0x1b144e785170682)) (q (w 0x1cfc34887370d0e 0x29842fe87730e8e 0x20040e4858f0496 0x1fc409b8a670d7a) (w 0x1cfe53a82c28d8b 0x1b14530c5f31005 0x9ea362c6bd026e 0x1ed4362840f0166))) (q (q (w 0x9ee35e858f0392 0x2b41ac813f0259 0xfe4220848d0886 0x120422f8a40827f) (w 0x1a9c3b9873d0da6 0xe0c51f837b02d6 0x2a141a086eb13c2 0x1fc43fc88010626)) (q (w 0x298409f87f512ea 0x9ec3f987ef13de 0x163c53381c9026e 0x235435e858b092a) (w 0x144402f835a827f 0x27643fe427b8a26 0x16bc2f946a78ff2 0x1b162ff88030d7b)))) (q (q (q (w 0x1ae439ec44f14c1 0x1ae63fb87b30fda 0x144246ac0e50fd1 0x12124ecc4950682) (w 0x23662278ab711b2 0x299c40086c5027d 0x10e209fc1370392 0x15b20e4c5fd1412)) (q (w 0xc4c1bd46c5899a 0x28fe10781fa9413 0xd6c22180b704bd 0x9f4184805f0f6a) (w 0x1222520c58b0b26 0x29041858a6786da 0x4fc49f849f0a22 0xb1c3f54a75826e))) (q (q (w 0x92c0f289fd021a 0x25d426685cc9503 0x2a02542c801154e 0x2a14395872d0d02) (w 0x27f405b800f0052 0x16ac2c985950f6a 0xc2402f835b0b16 0x48451b472b8fea)) (q (w 0x1fac34286dd0d92 0x24fa364c463139e 0x4dc24f85110e56 0x200a36eca75027e) (w 0xd4c3f985f90d92 0x29d43fa86dd0616 0x144402f8a3f0682 0x4fc49f849f0b26)))))) (q (q (q (q (q (w 0x15aa364c7b5026e 0x18043fe86dd89c6 0xdb42fc88031576 0x17c51f8a410616) (w 0x24fc28886c90f6a 0x4fe09b813f093e 0x1d42364c9130bf9 0xc341bf472b8306)) (q (w 0x1c4420986ab0f6b 0x17f44b8874301a2 0x1d0e4a6815a8d57 0x244e55886051001) (w 0x1d1c3488687139d 0x4dc2c485130bfa 0x2a222c4c13f0fe6 0x1ba420084b70666))) (q (q (w 0x17f43a0872d0d76 0x1fdc3d987ed0626 0x1fc41da87ef0ff2 0x125418583e513ea) (w 0xfcc2c4858d0fe6 0x16264fa813f0616 0x1282343c0ad12c9 0x64c13144a1832a)) (q (w 0x6fe0c781be84c7 0x12920e0c18f0381 0x6440fd44a5832a 0x7f60c881fc83f7) (w 0x982132c19304c9 0x64c12f42618326 0x7fe0c881fe84bf 0x232a348c1931205)))) (q (q (q (w 0x12a426e46bb8c0a 0x169625685a489bb 0xd4218dc2f90635 0xbec1a7435185f6) (w 0x7de0c481f6869f 0x138226fc4a909bd 0x12b42d344e18952 0x96e0c5825a8b4f)) (q (w 0x6ea12cc18b04b1 0x12ac29841bb830e 0x14b6255852c8a63 0xf121e4c2fd0791) (w 0xbf41e343c585fa 0x7d60c481f4878f 0x126224dc18d0935 0x63424e4499831a))) (q (q (w 0x1ba62348900893b 0x289a1e7c0e9079d 0x118c51b474188de 0x24060ca89729197) (w 0x283a0f8c18903e1 0x11d4517490385f6 0x25962318a5a929b 0x1d0a4b9c2fd1451)) (q (w 0x11a446c474388ea 0x25664ae895891b3 0x230bc6170001 0x183c00046198c32) (w 0x184630880008c1f 0x5a000c6130001 0x18ac02540178c4e 0x12e314804a8c27))))) (q (q (q (q (w 0x66a053c631014d 0x19240cd46278c8e 0x18ae325819a8c53 0x66a318c64d0335) (w 0x19c413a419b8c9e 0x191e34a830284eb 0x17f2181c6990605 0x1cdc31c45fd8e8e)) (q (w 0x12e39b804a8c73 0x5a31ac72d0c69 0x1cb405340178e5a 0x9d63968274814f) (w 0x184a316c7110c59 0x1cbc36f46138e22 0x192e39786548c93 0x18a2307c7310c1d))) (q (q (w 0x1cc432346298e62 0x184639286108c8f 0x1a5a315c7250c55 0x1c24000464d8e4a) (w 0x18c638486308003 0x1ad2181c7090605 0x1b4430b464f8da2 0x19563688ab48c2f)) (q (w 0x186232dc68f0cb5 0x63c00746198d1e 0x6860d0800e831f 0x3a0cac195001d) (w 0x6440074185830a 0x64e0c9800e8323 0x3a0cfc19f001d 0x1f4400746718f7e)))) (q (q (q (w 0x1a563e9800e8d1f 0x3a34bc7df001d 0x1e4c00746998fb6 0x1b463f1800e8d6b) (w 0x3a36fc7d7001d 0x1c0d4400f8e9e 0x2e00581a8800f 0x126a006c00d0351)) (q (w 0xbfc24c41a985fe 0x126e17f849c8933 0x12620d4c4a70351 0x129c24d4499894e) (w 0x12761b989c88937 0x2402384c4731485 0x5b44a6471180b6 0x1cb630189648e4b))) (q (q (w 0x2362397c4730e89 0x255c25b47318c06 0xc4c24a80d9080e 0x1fbc13d87730fd2) (w 0x175c2ed84cd0566 0xed42c485ff1002 0xf343f883d113ea 0xfcc2f988030ff2)) (q (w 0x36609b813f0616 0x175c4008a830d4d 0x247c4ee84b7099a 0x36409b858d092a) (w 0x299c28845898ff2 0x36409b85890b06 0xe742444589827e 0x244c39bc7fd0d4f))))))) (q (q (q (q (q (q (w 0x1fbc18985890e8b 0x27d43f883df0176 0xc243fc813f026e 0x584355458981b2) (w 0x1d1e244848d0706 0x16243a2846f0fde 0x16263f980d9026e 0xddc488838306fd)) (q (w 0x16c0fd821114d6 0x1d161a98517088a 0xe742b7823d03f5 0x16c3a289130ffa) (w 0x145c4ff895b0fde 0xd4c3f884450a22 0x4fc09b858907ae 0x1a442ed40d981b2))) (q (q (w 0xc2c1e8835a8b13 0x4fc49f8a6700be 0x36409b849f0a22 0x1d161a48a0881b3) (w 0x156428e851f14c1 0x1d3e06c87fb099e 0x1e4e1c187450fdd 0x162a3dfc1171539)) (q (w 0x1e4a3e8c0d90942 0x27d43e9ca6b1222 0x17fc3fc87f30fe2 0x20044f784891006) (w 0xc2c3e885af0b56 0x1fea3e8c0d90ff6 0xf343f880d90fa6 0x17da3e9c7f90616)))) (q (q (q (w 0x17fc40187d785de 0x11540bd87948fb7 0x200c1a48945086e 0x1e4c2f987ef0d52) (w 0x1f6c4008a3d14de 0x1fe4244848d0fa6 0xed406c87fb0fe6 0xf344fa87f107e6)) (q (w 0x285a3c9c30b0fa2 0xc2c3c987d187a2 0x1c0c9479381b2 0x1d3c3fe47d38016) (w 0x187c2448383073a 0x1fcc3c9846f14d6 0x45c3ca474f8ff2 0x1d3e3a788008fbf))) (q (q (w 0x1e4c353c6a713d9 0x14fc2f9474f8e9e 0x181440187fd0fc7 0x1a9c40048d98bfe) (w 0x1a9e3c9874f11b2 0x1d123a7c53f13c1 0x27bc23687f10d92 0x1fe424483830fde)) (q (w 0x1d1606c87fb0fe6 0x11b429e86ab0fe1 0x12241c1839d0fde 0x1a9c2ca87f31002) (w 0x14f63c9848d02c2 0x142246cca6d0abd 0x270c2f5843d057a 0x234c52c8733128a))))) (q (q (q (q (w 0x147c23683490fd6 0x12241ce87fd0fde 0x1e4c29e85a91006 0x165406c87fb0fe6) (w 0x14f63538745076a 0x200c3fe853f1505 0x1e4c40085ff0c0a 0x200c30087368e8b)) (q (w 0x14f43c987450b52 0x299c220453d8d4e 0x43418987428d4f 0xe0c1b684450fde) (w 0x1fe4246848902c2 0x14f435383d70fe2 0x244c3fe453d8f26 0x1a9e2448373073a))) (q (q (w 0x164a39bc67b052d 0x20023a2c58d07e6 0x16bc2d588030bfe 0x24064a5815a8f27) (w 0xdf24a6c7090fd1 0xe0c4abca6b1222 0x285c3f983490912 0x152a4b2c0d90ff6)) (q (w 0x27262b585710432 0x288c4e7c6fb14d5 0x4b24fac7fb0ffa 0x9e412f49ff82f6) (w 0x25964b287ee9413 0x1522507c34912ad 0x17cc2fb85498436 0x1fec50787ee9447)))) (q (q (q (w 0x1fcc513c4890706 0x364185896507a2 0xf3450b87f292cb 0x25943f7895b08da) (w 0x18624b2c30b01b2 0x3760ae80e301ba 0x1c3a514c30d0e69 0xc3c3494a2f8b56)) (q (w 0xe0c1be4a37862a 0x28fe24a8504947b 0x23ca520c64502b5 0x19140ac48f3876a) (w 0x296e37685709487 0x258a530c6190d6d 0x29be005800d000e 0x289a53ac3b50b1d))) (q (q (w 0x24041be4a2781b2 0xbbc2fc4a81871a 0x1e540898a029507 0x5840c0817b0ee6) (w 0x2a060b48a809513 0x2362546c8d50805 0xc844b148d98a3e 0x1dca558c415153b)) (q (w 0x12340b081811406 0x111408685fd11d2 0x35c4b84a0386da 0x2ad60b081810ee6) (w 0x110a501ca03091e 0xdb42204ab7876a 0x2af624483d71573 0x1fcc55e8a030fe1)))))) (q (q (q (q (q (w 0x25964ae8965144e 0x1f6e3c987db0919 0x1ff451185471225 0x2594185879301b2) (w 0x28bc3ed880081b3 0x14f44b2830b01b2 0x14f62d487d681b3 0x151e4b286a701b1)) (q (w 0x240a353c1650e85 0x10e421d87938786 0xc341bd47d788da 0x244e28e85e88fb7) (w 0x259615582b114dd 0x17b43df85790871 0x29643998917128a 0x1efe08b82d311a6))) (q (q (w 0x17b2501c5370add 0x5ec24645798af2 0x2af622a8795144f 0x104a55fc51d0a21) (w 0x81c48e4ac181a2 0x17ac47e84d909b6 0x1c2c39985590abe 0xc5418789029587)) (q (w 0x2b1e2ca857a958b 0x195437a4ac9892a 0x35c0b48a4a9597 0x1bcc26e4a4b883e) (w 0x2c44b146298c52 0x174566c40f0052 0xf2c567c4410886 0x2b4e12a87e895a3)))) (q (q (q (w 0x292c3b94ad58fd6 0x240451e4ad78302 0x28f656887f09203 0x256a56cc383091d) (w 0x4440ad495b95a2 0x5840bd879515b7 0x14ac294891c95bb 0x2b8628f855895bf)) (q (w 0x138c571c2f30bb9 0x29ba573c7f915cb 0x17dc29d8ae984fe 0x16d450085db0be6) (w 0x288e2da8a2295d7 0x1112576cadd0fd5 0x23a45764aef821a 0x2bc62468aed8bfa))) (q (q (w 0x1102579c2f30bb5 0xed42074af58682 0x1e5422a87be95ef 0x256c18547bf82f6) (w 0x10e239dcaf10e76 0x17e24adc11308aa 0xa1c2df4af1850e 0x53c05580cc95f3)) (q (w 0x13342b54afb82a6 0x1b1c4628afd8b9a 0x2be42fc46c7886e 0x4dc2a44af98be6) (w 0xc2c2d7873d0bee 0x1ff41c487ff1526 0x2a4e1c48a0e8a93 0x2a4c3fd849f1509))))) (q (q (q (q (w 0x1fbc3ff891f118a 0x1a7e34f831a95ff 0xd243fe838912ad 0xd5c54e49578fe6) (w 0x127c1ed85110e6a 0x255c3fd8137027e 0x1ffc4008a6915fe 0x1fbc3f985490ffa)) (q (w 0x255e17187948a93 0x1204534c4510bee 0x1ff41c488ef121e 0x2bfe1da840a953b) (w 0x2a72580c437061a 0x1fcc3f785490b2a 0x2a764ab85f88a93 0x14fc3f98b0388a2))) (q (q (w 0x12041c1856a960b 0x23bc487853f160a 0x128425784dc960b 0xed4323858b0de6) (w 0x120421b8331070a 0xc2c1f285af14d2 0x173426681cf160a 0x235c4628945121e)) (q (w 0xd2448f8a5911de 0x1fbc3f687f70ff6 0x29a62a787ff0fe6 0x160c17381fb0a25) (w 0x114439e85f90f2a 0xd041b686c6960b 0x27841c186b88d8f 0x125424f85830ff2)))) (q (q (q (w 0x1ae609f81371002 0x14441ab8b050d8d 0x4fc1da86b904f6 0x1fbc4008a69026e) (w 0x1ae63f887ff0fe6 0xb0c2008123146d 0x1d142c5824b076a 0x141418581f3092a)) (q (w 0x14fc3f582c90a12 0xfc439e85f70a3a 0x1ecc3f687f7089a 0x14c2091c3490b2a) (w 0x28de2858505040a 0x162c32684950e06 0xed41db8387070a 0x243c09184370902))) (q (q (w 0x188c49389451386 0x17f448f8a5911de 0x200c3f687f70692 0x1fea091c5950a9e) (w 0x1ae42ca81231366 0x200c3f987ef0fe2 0xb8c2fc46b98ffe 0x1e54583c53f14d3)) (q (w 0x147451f4b0988a2 0x16bc1e6873d0b16 0x162a585cb090616 0x141418584950b5e) (w 0xe0c2b5851d0a7e 0x2c2c21b8481076a 0x270c48785cd099a 0x296447788c5128a))))))))) (q (q (q (q (q (q (q (q (w 0x17da585c349123e 0xc2c2d78b0d85c6 0x2c3e22887951612 0xdea588c2dd14dd) (w 0x1b4c4a086c31602 0x85453749418902 0xe0c2b5856f09ce 0xf1a4a0c5f51282)) (q (w 0xe1c1c28b138db6 0x10dc21d84810146 0x141437e89f7121e 0x2c2c3ff4b158a3a) (w 0x160c1ab85109617 0x26ca39ec73d160a 0x1b1c2884b058b06 0xf34185873d160a))) (q (q (w 0x1fec09b813f076a 0x1b1e3ff88011616 0x2c542fa82791281 0x1fec24a84a10692) (w 0xf3409f858b0b1e 0x2c3c3f1830b07ca 0x1ae41fd86c70b2a 0x1fbc3f687f70a92)) (q (w 0x15263ff88030fe6 0x10f4022809d0c31 0x282a35cc3490a12 0xde424046c78692) (w 0x25144878401086e 0x247c52c88ef124e 0x25061c4837c8e7b 0x1fac16482030589)))) (q (q (q (w 0x16542cd85f70336 0x15ea505c7b30fee 0x10cc24c8a0b0862 0x195437089410692) (w 0x157c26784db09b2 0x11343f687f70ab2 0x17f431183890896 0x23bc356891f0e32)) (q (w 0x29a2219c8d30e16 0x1e5440084330a3a 0xc341c04a0b88a2 0x173426684c1160b) (w 0x1fe4538843d0aee 0xd2428e8505092e 0x1fec2ba84fd094a 0x270c3568b030a66))) (q (q (w 0x296447788c5128a 0x282c3fe8801123e 0x1372505c7ef0fea 0x2c562e68b0b839e) (w 0x125c2bb8b1791ae 0x1c0c51b891f118a 0xeec323864d0de6 0x29644e183490d8e)) (q (w 0x2c66123856e946f 0x28dc3fd8b1b8a66 0xe1c1c2838b0ea2 0x23bc48784810706) (w 0x1ff440187ed0fee 0x15ba58ec801154a 0x1bb61c1838b0dda 0x29c421c4b1f8902))))) (q (q (q (q (w 0x1fd45058b1c9643 0x1412505c8030fde 0x14cc3fd8349092e 0xef439e4b1d8a3a) (w 0x1fd450585489647 0xd241be45498fe6 0x10cc3fe85330ff6 0x23bc3568b030a3a)) (q (w 0x57a505c4791002 0x10d4481837f002a 0x1b8424c857b0786 0x2a4c4a083430caa) (w 0x1fdc2ac85c7099e 0x108421387b30fda 0x247c38c85fd11d2 0x234c38588ef0d5a))) (q (q (w 0x59c54e44358712 0x121421a851d153b 0x2c0e477890f0712 0xd24538ca710875) (w 0x1212592c5330ff6 0x2c9454e8b278dda 0x25143f78b030ffa 0x282c477890f14b2)) (q (w 0x2c0e40087f30fde 0xe2409b8a0f0ff5 0x243c54e8484964b 0xd0421b4a9d91de) (w 0x127c1da8b298a22 0x2c9454e4b2b827e 0x29c2596c7f30712 0x125428286fd13ee)))) (q (q (q (w 0xd242d783cd0b16 0x4dc29f87fb0616 0x11fc5934a718a3a 0x29c44778a9d121e) (w 0x1fbc59687fd0fde 0x2c0c3ff89750fe6 0x2c945344a719006 0x11443ca87ff0ffa)) (q (w 0x16bc1e68a90965b 0x2cbe0f081089523 0x2cb45488b090615 0x1ffc53884510f2a) (w 0x25d421587731606 0x1fbc40087f50a92 0x1c1a2a4c8030fe6 0x243c58f4a718c36))) (q (q (w 0x2cac4f04b0391de 0x2c7e11f8a6e9613 0x287421e4245848a 0x2cb623c837c943b) (w 0x12041c38385146d 0x1ffc2cb8a5e946f 0x173a598c51d026e 0x2cce26d85610396)) (q (w 0x15f42e784cf0931 0x2ccc0cd826b04de 0x14ac29486550dc2 0x109c21085e90bda) (w 0x1c6446289350c3e 0x247c52c8a6b154a 0xa5a59ac3890b2e 0x66c04e80a10542)))))) (q (q (q (q (q (w 0xc5c0e281bb1206 0x158437584b90a56 0x1b84267849b0ab2 0x191c32a87f90ca6) (w 0x10841a18b2b0872 0x27744a2861f084e 0x29ac5528a0d0cf6 0xe242fe891f14b2)) (q (w 0x1ffc09f83b51662 0x1ecc22787fd166a 0x20043fd87f70fda 0x2cd428f85e89663) (w 0x296449a844f0b2e 0x10bc23b8548966f 0x1fb43d98801166e 0x2bfc2bd4b398fee))) (q (q (w 0x171c3fc8499063a 0x22e41048561099e 0x193432a87030dc2 0x2cee19387ed0fee) (w 0xd0c580cb011175 0x25d421083891676 0x27dc3568a0f1002 0x1ecc59b891f0e32)) (q (w 0x23bc59c87f70fda 0x187c55284350712 0x200a21ac80114d6 0x14742194a0b9416) (w 0x2ce4183857515f2 0x200459b8803086a 0x10ce3fb87ed0f66 0x104c20580b507c5)))) (q (q (q (w 0x128c59bc31d086b 0x14cc182830704f6 0x25d423b88030a92 0xbdc2668a969673) (w 0x147416489330ada 0x2ce42cb85e90bda 0x24d448f88c50aea 0x2c9a54bc80114b2)) (q (w 0x82c2964b398a66 0x165c296c5e90bda 0x19343818b391006 0x1fdc54b8485070a) (w 0x296449a87fd0fda 0x1fec4008421084e 0x1e54089815a8e07 0x12141c5875102e2))) (q (q (w 0x13942604a9782c2 0x102a59dc31d1673 0x23bc1a486ad160a 0x2a5c38186c7076a) (w 0x10bc4ba842b0ee6 0x23bc48786430866 0x14cc58147039002 0x13344ce4a979006)) (q (w 0x2a5c2cb85cd0bd2 0x296449a891f118a 0x23bc48784810706 0x73c292819a952f) (w 0x17342f485ed04de 0xeec2cb8a050caa 0x2a5c3fd86c7146e 0x1c0c2408387070a))))) (q (q (q (q (w 0x296448788c5126a 0x1fb43fb88ef123e 0x10cc3fe88010f66 0x28de1838b368e07) (w 0x282a54bc4990af9 0x1522505c703089e 0x2c7425287f91676 0x15d421784770a66)) (q (w 0xc1c57c4b039006 0x200c23b8b058a92 0x2c0e2ba842f1606 0x147429986b90ff5) (w 0x1a7458287b30fda 0x100c2008315061e 0x270c58187f1077a 0x23bc52c86bf13ee))) (q (q (w 0x10bc23b87ed0fee 0x200c225844d0aea 0x10cc3fe8703089e 0xc7426044339416) (w 0x1fe4381c49f0d73 0x1fec2ac84cd099e 0xe245358a0f0c3e 0x2c0e28e8b251417)) (q (w 0x102c582c3b51641 0x125424f86eb061a 0x283c3fd8a59128a 0xc1413d87fd0712) (w 0x11dc50787fb0a92 0x1ff45818389085e 0x200421987ff12ea 0x168c15085ce9607)))) (q (q (q (w 0x15840e281bb0336 0x1bac26783170972 0x27743d987f70ff2 0x29ac30f891f118a) (w 0x127c13d41bb8ffa 0x194c370849b0376 0x14ac29486470caa 0x2cc41828a0b0a3a)) (q (w 0x1fb43fb8a0f0ff6 0x25d42108427085e 0xe2440084330ffe 0x9ea0ddcb030ffa) (w 0xd243fd4653860a 0x46c35983c68dd7 0x25141c2843b0606 0xd243638a59141e))) (q (q (w 0x2cea505c7ed0fee 0xaa45374a0f893e 0x58449982f7055e 0x2c7605183c69607) (w 0x12dc1bc8a0d1196 0x195435986e10936 0x2c0c24283850606 0x17a42f785c70592)) (q (w 0x27744a28935121e 0x1fdc48f8a5911de 0x200c29b851d0fda 0x4dc50787f90a66) (w 0x10ac3b98a0b0ff6 0x1ffc213841b0842 0xcdc19a856a9607 0xc2c1d089389643))))))) (q (q (q (q (q (q (w 0x2cc609f8b09079a 0x2cde2b7833b0ad9 0x243c5938b311266 0x1ffc52c88ef128a) (w 0x106c2108a0b0ff6 0x25d40dd8b03084e 0x7ea0ddc8010866 0x283c09b4a0b841a)) (q (w 0x232c58e84369607 0x2c9e376837c963b 0x10bc24f86531655 0x2cae0dd8aa48ca7) (w 0x1334598c2470ae1 0x126c1bc84b7167b 0x1d4435986e1163a 0xe141c583030caa))) (q (q (w 0x17a424085a10706 0x27744a28935121e 0xc9c48f8a5911de 0x2c0c09b88030ff2) (w 0x1fb43fb84fd0a66 0x2c7628e83fb0ffe 0xc2c2f4853f1005 0x2cfe28e83e507d6)) (q (w 0x2cec3fc84b10701 0x2c4c1f58b3f0b9a 0x28c24a8387070a 0x243c21d85050902) (w 0x25144e189350d5a 0x247c52c88ef118a 0x2c743fd83490d8e 0xfec3f687f70a3a)))) (q (q (q (w 0x12041c18b08963b 0x29644778945121e 0x1ffc40081bb163a 0x2c2659587fd0866) (w 0xe2c3a88247166d 0x2c24477890f0902 0x6ec59587fd163a 0x2bf2584c8010866)) (q (w 0xe1c1c28b1307d6 0x10ec24080a30706 0x23bc4628945121e 0xd24363891f14b2) (w 0xfec58e8b090ff6 0x10cc40087ed0fee 0x2bf659587fd0376 0xe02584c49f1575))) (q (q (w 0x101425e80131206 0xe1432a86e10936 0x2774356890f0902 0xefc48f88ef124e) (w 0x4e189873d076e 0xc1c1938b090ff2 0x1fdc27e8533026e 0x10cc3ff87b30fda)) (q (w 0x1cf41da8b2b0ffa 0x2c760dd8afd0fe2 0x25cc595c3150701 0x12040228387070a) (w 0x1ab4487843b0a12 0x296447789451386 0x147458e87fb0692 0x1fc439e87b30fee))))) (q (q (q (q (w 0x1fe258ec1bb15fa 0xc9c13d8013093e 0x1fdc27e813f060a 0x1ffc21787b30fda) (w 0x6a2009c73d076a 0x1141c0850b0626 0x1f1c3708b2b0c16 0x12041c383850caa)) (q (w 0x270c356890f0876 0xd2452c88ef128a 0xedc58e80130ff6 0x2bf43f8873d077e) (w 0x10cc3d987ed0fee 0x23243fd40138376 0x2cb418e83490377 0x156426684cf0ff2))) (q (q (w 0x23bc53586ad0c3e 0xede28e8479164a 0xd2447786ad1659 0xedc3fe85330ff6) (w 0x14421dbc44f1006 0xedc53443bf893e 0x113c40184510f2a 0x200421987ff12ea)) (q (w 0x1c0c09b43b78026 0x13341be83490ff6 0x1c0e3fc851d0ab2 0xd041828a291175) (w 0x1bac24f851104f6 0x10bc3fc870306fa 0x1692375c7fd0712 0x1aec381c5d304e2)))) (q (q (q (w 0xc0c38f86eb099e 0x1ab430f8549064e 0x247c4778a6b118a 0x20043f687f70ffa) (w 0x112c226842f08ee 0x10cc3ff8013089e 0xf342c54549876e 0x125459d8b0e8dd7)) (q (w 0x2c0c3fd83490a0a 0x29a422788030a3a 0x11443ca8a591386 0x10cc3ff844f1006) (w 0x1baa39ec0130a92 0x1c0c2e646eb8b5e 0x28a62ca8b0c8e07 0xbda57ec80311ae))) (q (q (w 0x5dc1238b0385c6 0xe2c3a88afd053a 0x1c7c38184b106f6 0x1bac18583270606) (w 0x1fec25083490a0a 0x1fdc28e85330a7e 0x112c22687ff0fda 0x113c40184510f2a)) (q (w 0x29644e1891f118a 0x29a43fc88ef0d5a 0x1e5440085490e7a 0x4c227880308a2) (w 0x22ea2a4c3b70866 0x6ea39ec4010862 0xc4c3ff87f91526 0xc0c38f8703099a)))))) (q (q (q (q (q (w 0x1ab439e830d061e 0x247c4778927118a 0x113c22687ed0fee 0x48c54241bb8896) (w 0x6a43708655064e 0x1fec1a48505092a 0x1fb43fb851d0a66 0x113c401844b089a)) (q (w 0x6ec3fe87f90ffe 0x4c1db85490fe2 0x247c46288010866 0x1e545348a591386) (w 0x4c227880308a2 0x100421883808247 0x247c47789270d5a 0x15243f881230626))) (q (q (w 0x1632009c3b70026 0x14fc50b41238b62 0x10121dbc5330377 0xd8c1bd443191aa) (w 0x9141d5443386ce 0xc1c184856b0ada 0xa1c2e684cd15f2 0x20042fc85f30b2a)) (q (w 0x25d452387f0848b 0x73c2d288d68a93 0x1c8438184dd032e 0x231432386550de6) (w 0x28fc2604197923e 0x1696272830d06f2 0x1654381c2dd0bed 0x133427385cd14de)))) (q (q (q (w 0x1c7e3a882470ae2 0x100c147c28f0fd1 0x16641f489930afe 0x1fe42a0871e8e43) (w 0x1c7e1c1891f118a 0x272458488f31191 0x23ce182830709ca 0x1004202809f0791)) (q (w 0x1fec2828379147f 0x1ffc0d488f3026e 0x23ce1c1851d0ff2 0x23cc2cb8b151409) (w 0x1f1c37986e10d62 0x200c22b86470caa 0xe1c1c2838b0e3e 0x4c40087ed0fee))) (q (q (w 0x15242a789750fe2 0x270c48f88c5124e 0xf441db471f94b2 0x1fdc0cb83270616) (w 0x14fc2ef854f0fda 0x37c3f443b78ffe 0x14141a6861701bf 0x130426e84950dea)) (q (w 0x139400a830d039e 0x100c20088d70b9a 0xc041f483f10616 0x1ecc3f683b707ca) (w 0x231449387f90a9e 0x147452c89c3123e 0xc0629987fb0a7e 0x19341dbc30f06fd))))) (q (q (q (q (w 0x1c8426ec4610d9a 0x1fcc3f687f70602 0x247c4628719124e 0x121c0b385df0d5a) (w 0xdf2180c8ef121e 0x1ab4180872186c6 0x2bd4282430191de 0xed450f849f0ff6)) (q (w 0x29644e1891f118a 0x23ce18687ff0fe6 0x287e09b84e51191 0x287c3fd834d0a09) (w 0x23cc20180df0c32 0x195434e86e10352 0xdfc186830f062a 0x1ecc3f687f70ffe))) (q (q (w 0x270c48f89270ff2 0x147447786ad14b2 0xb2449982f6948f 0x165c50285eb053a) (w 0x200c22d8457148e 0x1c7c24381610602 0x25d43f880131002 0x243c52c89350a92)) (q (w 0x1fea180c51d11de 0xc341bc8a1f0a0a 0x1b8435881a9147e 0x1fdc1c386550f8e) (w 0x1ffc28e87f90fda 0xede1c383b68e3f 0x291e48f88c5162d 0x1fec1a680df0c31)))) (q (q (q (w 0x100c1be8341077e 0x1bb452385e311e6 0x1ac40d48a3f062a 0x1f1c0cb86f30dc2) (w 0x1fdc32386550d3a 0xedc3ff87f90a9e 0x247c49388ef0d5a 0x1c82376c7ed0f66)) (q (w 0x23bc35686ed06ce 0x191c3798a468ddb 0x116c2cb83b70de7 0x1bb42ba82451006) (w 0x11dc40087ed0fee 0x153c4ba87f10026 0x1ab448f88c50a92 0x29ba376c30111de))) (q (q (w 0xb9c17284c903a2 0x17e418684cd0ada 0x1e5440184010b9a 0x116422b83e907e2) (w 0x249c46283010dda 0x25d43f88801123e 0x2322180c5490ff2 0x29bc18584e71642)) (q (w 0x83c14385af06a6 0x17e42f9893f077e 0xd6422243f18a66 0x28fa376c12b0a93) (w 0xc9c18148f38db6 0x28fc1da86b3027e 0x1ffc3f687f70802 0xc2c1e8813e9527)))))))) (q (q (q (q (q (q (q (w 0x173458585d095fb 0xe0c49984869617 0x17aa586c56b0ada 0x66c295855f040e) (w 0x1b8424c857d04d2 0x2ccc2e684d90caa 0x231438c8597140a 0x187c52c8935123e)) (q (w 0x178c2e64b0f94d6 0xc344644b158ab2 0x13f458787ff1526 0x249c3d987ed0fee) (w 0xb5258bc7f9123e 0x17ac561826f040e 0x7d216ac597140a 0xd34101819b11fa))) (q (q (w 0xb540d489f50a0e 0x2c5c3fd851f0abe 0x234c3d987ed0fee 0x187c52c89351386) (w 0x133c37087fd14d6 0x193432a86570d12 0x2c5426684db09b2 0x1fdc22f845b08ae)) (q (w 0x187c48f88c50fda 0x2b0e3fe838914d6 0x2c0e2af822b1605 0x59c26e4b1586d6) (w 0x29ba26ec7ed0fee 0x1c8426e4b1785ca 0x23bc48784870d5a 0xc0456187fd0712)))) (q (q (q (w 0x4c40087f112ea 0x193436684608603 0x1b361da858a89bb 0x15fa390c31306fd) (w 0xfa4546428f851e 0x25d448f89270602 0x2941e243018fe2 0x4fa546c57d0af6)) (q (w 0x2b32507c3d7141e 0x2b0e220844306b2 0x2c7629a83530a21 0x258c19089df0991) (w 0x110422183590252 0x14cc5688af893bf 0x277c29a898a964b 0x4ac4b1498b961a))) (q (q (w 0x277e220844507b2 0x277a586c2db0015 0x262c25284c10642 0x1334196837b0682) (w 0x1bcc2e68327070e 0x1fb43fb85750b2e 0x243c356891f118a 0x262e257854f11de)) (q (w 0x110422183551599 0x1ffc1eb8a0f142e 0x1fcc18088011316 0x1e5422b845b0026) (w 0xe2c52d498b88be 0x12c41bf4a5b8706 0x1f1c3588a5b151a 0x165c2e684cd09aa))))) (q (q (q (q (w 0x231438c87ed0fee 0x116c47786ad123e 0xf5c56744d588ae 0x1bcc26a87fc94b7) (w 0x1fb43fb83870712 0x1bce2cb845708b6 0x20044c584d50ff1 0xc0452d87ff07f6)) (q (w 0x157a26ac0130fe6 0x193428f868905aa 0x1ff435d84d9161e 0x165c2e686f309aa) (w 0x116c22b8a5b0ffe 0x1ecc3f687f708be 0xfec00987f31002 0x247c46288d30602))) (q (q (w 0x29ac30f8a59126a 0x4340b3815a85ab 0xd041a2844509ba 0x125c2bd85050b32) (w 0xc2c1938b3b0ff2 0x129450b83b50796 0x1474299853f0ff6 0x20043f687f7048a)) (q (w 0x17f4474830108ee 0x270c48f88c50e32 0x1fcc16a880314b2 0x137226ac5750026) (w 0x13640b38795162a 0x1fdc46b85cd053a 0x187c48f88c50fda 0x121c0b0880314d6)))) (q (q (q (w 0x255a326c8ef121e 0x19342ca85f702ce 0x243c1c484871006 0x1474581464d91de) (w 0x264c57c8795053a 0x58432683e508b2 0x13543fe8389090e 0x247c46288010aea)) (q (w 0x29ac30f88ef121e 0xb5600982d51006 0x13563f98a5b0ffd 0x193650d80eb14a9) (w 0x4c18082d509a9 0x258c18e88f485ab 0x13561a983590616 0x2b0c47a83d912c5))) (q (q (w 0x2cec185468986b2 0x2c9457c84a50a7e 0x1bce06881588d77 0x43437987b50825) (w 0x11ec5968341088a 0x1ab42fe88e908f2 0x1fcc18082d511de 0xdac29742d58026)) (q (w 0x104a180c5590ac2 0x91c17b436b861a 0x17b414e82c90a5f 0x1ed650285970de7) (w 0x1a7430c81f30fd5 0x255e3d987ed0fee 0x255c2cc828f1325 0xc541bc850901be)))))) (q (q (q (q (q (w 0x285c1da84010806 0x1474299853f0ff6 0x1d443da8803048a 0x12041c383850716) (w 0x270c49a890f02c2 0x281c4938719118a 0x200448f8a5911de 0x1fc400987f308ee)) (q (w 0x15d416a8aa50ffa 0x73c193862881bf 0x1744542820b04de 0x1fdc2f485ed0b9a) (w 0xa3e3fc88010f66 0xefc2e8c35315f9 0x18a64648a1f09ca 0xa3c18685a11525))) (q (q (w 0x1fcc400849f0c52 0x1ff43fc87ff0fe2 0x1494137861a851f 0x17b42e681cf0dee) (w 0x231446b8a470bd2 0x18a652c8935123e 0x18a42d0871f1631 0x1ecc3fb828f0ff6)) (q (w 0x1ff43f880131002 0x231449380df154a 0x296449a89c3123e 0x1d441c283870706) (w 0x23bc48784810716 0x1bcc46b428f85aa 0x18a60b08a59126a 0xc4c31485a111e5)))) (q (q (q (w 0x20043f687f7051e 0x2a943fe87f10026 0x247c4938a0701be 0xe2c3a88385070e) (w 0xb54477890f0902 0x231459e85cc851f 0x14742d246f3923e 0x1f8c2f984010616)) (q (w 0x1fec379859507d6 0x1fe40cb83f107ca 0x249c3ff87ed0fee 0xe0c52c89c3123e) (w 0xe2c3a88385070e 0x200c477890f0902 0x10c20cbcaa50ffa 0x247c49381970626))) (q (q (w 0x20043f880df051e 0x37e16a80130fe6 0xd5405b864d1561 0x65e50b84410886) (w 0x1282147c3d7141e 0x162c2c7828f1586 0x16542cb87ff07ae 0x1aea147ca070c52)) (q (w 0x6ec12243f195a2 0xed456a85808377 0x125c2ba84770376 0xfc43fc8b1b0ff6) (w 0x247c46287190aea 0x163c0cb84a08377 0x1bcc2ca8b1b0b16 0x200c0dd87ff07ae))))) (q (q (q (q (w 0xe0c1c58751051e 0x23bc503890f0902 0xb544008aa50ffa 0x37e00987f301be) (w 0x1fac16982551349 0x1124086812b0f2a 0xa44b183590fd2 0x2a320cbc5970d36)) (q (w 0x1ac424c852d0c4a 0x19543e386e10e0a 0x12141d389388377 0x1c6c01f890f067e) (w 0x23d4264857b037e 0x2cec18e84e5092a 0x6ec1af83850616 0x13f40cb83b50796))) (q (q (w 0x106c21387ed0fee 0x10ac3b987f30842 0x6ee25785970a9e 0x1ac454684ff164d) (w 0x17a428e85230f8e 0x23bc38c89350d5a 0x6ec3fd891f14b2 0x106c21387ed0fee)) (q (w 0x6ee3ff85970842 0x28cc4b1831f0d11 0x10ac3b9819707b2 0x1474288835906a6) (w 0x2a320cbc5970bd2 0x1fec24b85230db6 0x1c6449a85e9032e 0x1fe4251891f14b2)))) (q (q (q (w 0x1fdc3ff85970376 0x106c21387f30fda 0x25d416a8a5b0842 0x200406f80130fe6) (w 0x2a340528a60832f 0x171c0dc857b0afa 0x1fa425b84bd0086 0x102c014830d12c6)) (q (w 0x106c3d987ed0d36 0x149c28241b98842 0x182c34e8627068a 0x95c0d880430c32) (w 0x104c07587e912c6 0x12dc25c830d062e 0x15ec2c085c70b36 0x1fdc0dc83b507b2))) (q (q (w 0x108421387b30fda 0x125c21587730fe6 0x270c1f881b98ff2 0x247c52c89dd0e32) (w 0x25d43ff8b250ff6 0x4c3f9880101be 0x25d452d81971006 0x65e06f80130fe6)) (q (w 0x156418584cd0d71 0x6ee288851d0a72 0x171c2ac851d15f1 0x13540dd84950af6) (w 0x2b0c1da83d90796 0x1ffc400842b0ee6 0x19341b5424592ea 0x14441a083591176))))))) (q (w 0x128c26785590a3a 0x2cd440182450ff2 0x1ecc3f687f709fa 0x37c00987f312ea) (w 0x1ab448f87191002 0x243c2428a6b0c3e 0x1ff41c482d511de 0x122c7ff032e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,74958123619490725485994030),(11,15532473782929555783687),(20,14430126215),(37,15384917846937680576523),(83,127242468005662085500534803),(108,1094498418201002030),(110,1012721393799923246164617723914),(111,74958123619490725284667438),(145,1139544311555596466),(151,14631010459),(152,1753183),(155,1094505017351143470),(159,1094503916161794094),(194,80273610948643),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,74962292723264621761912878),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(212,194621209362531),(220,33801262285480633122929206767651373704446244151342),(221,500937685709926369651102263404875366670416),(223,11275657350),(224,15436406918),(228,4722789871818260496410),(248,2170465435547780508135207559380998),(250,10994520702001000833034),(251,10994736881380184383498),(253,11544125578),(254,15704883371),(255,15704875146),(290,614091408168181530143450849326),(300,11289920813158069854226),(301,11289920815357093109778),(303,12081062034),(304,16241819827),(305,133052988022930),(306,16241811602),(314,127243722429311588778786836),(317,1062978719844090060),(362,74958123619490725620211758),(384,4103511361706824287961998168311513385435463746),(385,14794739153262386675778),(397,12027736550504451858438),(423,12175256455500821782538),(424,12175328519691929477130),(437,14429634631),(475,12322861942084721041481),(479,1094504467595583690),(482,12470404365078758055954),(483,12470512451469814947858),(484,12470512453668838203410),(487,118211795427475),(518,968389381894381715),(537,12322848430735546228806),(538,1089990971021230278),(588,194620672491619),(589,194621209395299),(590,1067481768574460076),(592,15705358563),(593,16242229475),(594,16242262243),(610,1044962122311188519),(616,316941969976585266140543533088),(622,2515266406971510306941989988876316),(623,13282196222757367775272),(624,13282196226605859799080),(663,1085470876638642321),(664,13429788193594314162220),(670,139104933011617),(675,133605763907630),(676,129207314366603),(700,940873120095320660024565923891),(708,136905573687442),(723,13724936103172250435636),(744,8966176086145422131246),(766,28992077918),(773,14351864145614343323654),(774,2941243),(775,14499438098204019736582),(776,14647012050793696149510),(777,15680065752117033402379),(778,2312442300355490579888528234397714),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(782,3449143),(783,3481969),(784,129662016957052695708565536),(785,3547451),(787,14315123789751604543522),(789,14647165183078376472610),(790,3481873),(791,3514641),(792,14794739135668052885538),(794,3449113),(796,3416349),(797,3383583),(801,3514655),(802,19261292638),(803,14499591248083033849922),(804,3187043),(805,3186987),(806,7932780071111652392993),(807,3318099),(808,120406859243667),(809,7018315433057865028860311860109358),(810,14942313105852063088706),(813,3350827),(816,576512432571539494),(818,3547439),(821,3186995),(822,963869287847886934),(824,80273610948675),(826,170977212579878),(829,3547447),(830,3121467),(831,2580783),(835,116560246309013),(836,71032472544649282401280046),(839,80273610948709),(840,12416606354),(841,2028448957264014187361744988487686),(842,1035908187906162790),(843,1089951383434608754),(844,1080944184179867760),(846,15052993570294320398402),(847,14462706768234112671750),(849,3187019),(851,2951834874648943869969),(853,7932676464129826480160),(854,3514703),(856,3187027),(858,702641815480746012),(860,1044962122311327945),(862,139104530301141),(863,3514711),(865,3383643),(866,132506990280809),(867,38689574254288856049926223),(868,22482518110),(870,134156727894099),(872,1116972981198831736),(878,1121528814205984976),(879,1053922586415644778),(882,1414180314733232170),(883,316950433269073898775002185808),(884,157236672782361),(885,1139544311555875029),(886,129207314391179),(892,2973999),(893,3481963),(897,16980541621),(900,1288077325875019802),(902,14020628948305098670140),(903,136905574195431),(904,1090000867430719627),(906,316950433453554850310979813432),(907,3039535),(908,3449203),(911,18180583259938991825845744911552994735391679976987941122179118),(912,12322888963682485272655),(914,4722803380417313587217),(916,16616688732438838669006218255830958086),(917,123705863028752),(918,563003285842886688),(919,576509136654090295),(920,563003285842821152),(922,9150666051479267770566),(923,1950089428668399638),(925,1013422079767216174),(926,465561775508820312249038583808241466728518),(927,4722789854223926706202),(928,1288079525166710806),(929,360331405596819482),(930,133605831123122),(931,1013428122249052239),(935,76473708761179823231574216),(952,684627416971264024),(969,19109680905699008494701080303833989126),(988,80273610948662),(990,80273610948666),(991,4563940816204514169488850337357870),(993,80273610948686),(995,14315123807345938333762),(997,981864992377716826),(999,1008886590141939808),(1000,1094503367010066636),(1001,810746350761476242),(1003,470969905499487010437540806338517494087686),(1005,12323321309246243070026),(1007,702611573608661019),(1011,1135006073687965820),(1114,133605361377478),(1115,1008885488952279089),(1116,13429788191944845393964),(1117,12322934001327489499206),(1118,3088743),(1119,1135039057694302232),(1120,2941231),(1121,9150621011627119288416),(1122,3449209),(1123,123151745507355),(1124,1094503917638443206),(1125,12765709902292852490266),(1126,126458467762203),(1127,2892063),(1128,194070110797846),(1129,27717009502),(1130,5838848023),(1131,4722911482202540408888),(1132,38690238422652149052342320),(1133,23690477662),(1134,4722803383716452892704),(1135,3481959),(1136,1914086473058533414),(1137,25301090398),(1138,13577853047339735679056),(1139,166582320103450),(1140,3547423),(1141,238050575908890),(1142,11142297321521979711530),(1143,28723642462),(1144,2482463),(1145,3813582614325309221811945441273082303073534018),(1146,118210788794503),(1147,1288081176581857312),(1148,1360145915297792047),(1149,1135043461982617785),(1150,14020088512500382261301),(1151,118211527385238),(1152,7711162404611241017370),(1153,2028466290842674116885172300431366),(1154,1139543212648366288),(1155,1139498677192310924),(1156,1843353),(1157,103914385932346),(1158,963850593868234838),(1159,3514721),(1160,3481935),(1161,14020592919508079771740),(1162,86745150360733360006496288),(1163,3416379),(1164,2580767),(1165,1134987379708313724),(1166,2028448957264014187371642338213922),(1167,28186771550),(1168,3481903),(1169,1414228693312036890),(1170,1292563883072208918),(1171,3449175),(1172,2810143),(1173,3383639),(1174,1292563883072307222),(1175,139104933011692),(1176,1117015867252219958),(1177,1085464823485284385),(1178,3416445),(1179,139104933011640),(1181,2580791),(1182,1139547611231699122),(1183,1094504467595583658),(1184,12322934001328496173130),(1185,2892111),(1186,3416411),(1187,4464359791307155259417),(1188,139104933011688),(1189,2744607),(1190,1288077325271040026),(1191,9187528005075795230806),(1192,136354475286653),(1193,136355549806721),(1194,136354475286582),(1196,360326456183881750),(1197,12765709900643585114141),(1198,778286),(1199,14631485535),(1200,16643981407),(1201,80273610948654),(1202,136901614207022),(1203,1117019166458519654),(1204,3468204084480583139350),(1205,132505111175335),(1206,9150670557827942449320),(1207,126454307012635),(1208,70375052673046),(1209,2028466291749516060052333485178886),(1210,1117010361842343982),(1211,9298167939323382202461),(1212,129206173802669),(1213,1135039063399211180),(1214,94905289007684416478355482),(1215,136351858401432),(1216,3039547),(1217,6494024117452704669832),(1218,132506721845357),(1219,986406530189934742),(1220,1035947767102824487),(1222,1400683263504826418),(1223,2028404384168011861222355525255174),(1224,13873000952519625441336),(1226,3416435),(1227,35063091961344752762634262),(1228,1360145915297783846),(1229,13651153631026661179442),(1230,132506722107501),(1231,136347495784491),(1232,11585073224686030372890),(1233,13208332681418425950255),(1235,8892393616199057277072),(1236,129207784038539),(1237,1139543212648317098),(1238,1666466560019808306),(1239,1835103),(1240,16980476021),(1241,139104597450987),(1242,12507342870528068485154),(1243,916185046192427001450292985930),(1244,16980082805),(1245,32644945066126123295129626),(1246,16980476085),(1247,11585073225236054728730),(1248,13355929156954310008879),(1249,3416427),(1250,2974007),(1251,6235720152578331345032),(1252,9298244509318241714380),(1253,16980082797),(1254,1950091627960090666),(1255,24361566302),(1256,1134973634403524686),(1257,139104932765884),(1258,7416487435123968778406),(1259,114852675792884724251983932),(1260,129758143471691),(1261,1094495120404332698),(1262,3449191),(1263,8080642289265879859246),(1264,9150670557827942711496),(1265,986406529518493846),(1266,1135044011537268948),(1267,114857140386843969637417052),(1268,16711065705),(1269,16711614569),(1270,1121530463741853896),(1271,126458267320520),(1272,6383294111765882896523),(1273,132506252378321),(1274,594281945740359474463745065006),(1275,3514715),(1276,133605361377430),(1277,129207314784410),(1278,133605361361050),(1279,1013398437247467658),(1280,16712106153),(1281,1085496716772638893),(1282,38690238458685344117882936),(1283,4722803383716721393696),(1284,12685041810),(1285,11879669898),(1286,563003285842837578),(1288,127007620407462),(1289,1099011915513651410),(1290,1292566082363932698),(1291,128657559011532),(1292,3468240117676453920790),(1294,503678057627796674783938580335646133010491),(1296,132506990739625),(1297,9335174029561348923596),(1298,1121528813870252208),(1299,1843357),(1300,16979828853),(1301,1843385),(1302,38689205319405182097031194),(1303,1121529914053157077),(1304,10551960980964577091606),(1305,7933050323380293140618),(1306,702645114417455128),(1307,1089998118048161993),(1308,1139539913509281994),(1309,111225898279994892151955529),(1310,120410818134062),(1311,6937420966373282454330931436748870),(1312,70375052673050),(1313,576512431497625622),(1314,1950088878576943126),(1316,1067482312961105966),(1317,4464535452036943257617),(1318,111225898279994892219064399),(1319,14430126151),(1320,871548476862227118711013711904),(1321,85768416903201),(1323,4722789871266356789270),(1324,27918336094),(1325,133605361377326),(1326,25569525854),(1327,4722929496601989464156),(1329,55616491349509745386070151),(1330,15200693646216236204092),(1331,15101173963),(1332,16980476061),(1333,28455207006),(1334,24764219486),(1335,98967590600750),(1336,13466573562360965169186),(1337,13208990287230585815110),(1338,134156727500883),(1339,4722789852024635015190),(1340,15906644173),(1341,129758144053323),(1342,4722875449008146071632),(1343,12323366345242449625158),(1344,34155622747824185818685457),(1345,16980476065),(1347,4722789853673566847002),(1348,10552551008594815541294),(1349,38690090862213657397018712),(1350,916177787583101432530488442964),(1351,8560329705974331408583),(1352,9335146994218279608473),(1353,465545326332647454669417052266203812773934),(1354,16712106209),(1355,111838699131638170830815282),(1356,129758143275051),(1357,10470252679),(1358,626468991224563065936985849902),(1359,12617996333166656897079),(1360,4722830405314150006863),(1361,136904701657257),(1362,38689795628729639025442895),(1363,1044962122311319752),(1364,129207314825421),(1365,1396163716999209010),(1366,1612413468148555846),(1367,1843389),(1369,12765570287955624935483),(1370,8301759983084358000686),(1371,14698102867),(1372,120410617815245),(1373,9298276039463033012434),(1374,1013378641876967470),(1375,129207784521837),(1376,14430027799),(1378,2028466291749552967052931537059858),(1379,1666466560019808338),(1380,1666466567536140370),(1381,13318999627365622546498),(1382,968389379008577582),(1384,120410953392174),(1385,63225878437934),(1386,7717937198),(1387,557121681407196064565831254033),(1388,15100805201),(1389,1288081174434152477),(1390,10552551008595016638510),(1391,20771479616325677961960456857401491490),(1392,111225898334040836727963728),(1393,16712007841),(1394,136905372786849),(1395,1121528809171763246),(1396,851282045942693934),(1397,1139547610694721582),(1398,1013398435435102254),(1399,14698496027),(1400,139104664518837),(1401,16712106145),(1402,14698561611),(1403,14429634643),(1404,1139547061408858324),(1405,64080005226082965445083276),(1406,8966176086145489240110),(1407,14430027859),(1408,57495885674853603787220624468131569738),(1410,12766097210211606159406),(1411,139104395829405),(1412,76171477315286115515269330),(1413,7627077366491404415415201427030088),(1414,851274898848587915),(1416,1139514621117661230),(1417,2312442308819152052944432278290450),(1419,9334903776195881705518),(1420,132506990542993),(1421,1139543212648169617),(1422,1085496717980950733),(1423,8892141388778985103406),(1424,132506990485703),(1425,2596433184796368979650289248952399),(1428,856725842479827993193997885522),(1431,8597011493599558443158),(1432,132506722107537),(1433,931042135440921994812029796393),(1435,132506990485680),(1436,1085494518957547718),(1437,1085494518957662409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2208675,get4 s2208675 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2208675 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102c1868af51175 0xd044ef8a52851f 0xfc618683211176 0x1fa453b85cb0afd) (w 0xfc420980d115aa 0x1fcc4ba828f076a 0x247c38c80df0026 0x23bc48784850d5a)) (q (w 0x65c3fe87ff0712 0x1fec0dc880105aa 0x4c4ba87ff048a 0x1c644ee880101be) (w 0x6e652c89c3123e 0xd043ca812b13b5 0x193418688bb02ce 0x6e41eb840f0816))) (q (q (w 0x23bc356890f090a 0xb540cb87fd0712 0x37c00987f312ea 0x37e1a0837c8027) (w 0x4dc10983050a99 0x65e24f83bf0a36 0x130a0dcc27d04bd 0x170a122c4cb066e)) (q (w 0xc8420942d5860e 0x10c648a815887e3 0x135622280b907c1 0x149e18483531552) (w 0x1232296c9f30911 0x1fd42fe88e915ba 0x29742f640138026 0x172e4f9848e8b4b)))) (q (q (q (w 0x248a009c0130fd5 0x1896221858f021a 0x1dca314c5550b9d 0x35c0ae469b81ae) (w 0x46c07189028d77 0x1b6e21c8407086e 0x1fe2379c6490351 0xc4c3fd871b9192)) (q (w 0xcd41be837f0692 0x15623dac3830676 0x34457b47e38a52 0x24e61da857e922b) (w 0xd0422249578886 0x262e29f8af892eb 0x2405c835d0889 0x24121aeca1707c2))) (q (q (w 0x1ed42a343e189ca 0x42c05480ce8f6b 0x2ad43f849938212 0x29bc2778a20934b) (w 0x16dc1a9820f0616 0x17e428885130b6a 0x23ba507c5331366 0x2b2c26f46218c42)) (q (w 0xccc22b845b1437 0x157c2428487039a 0x23bc30f890f0ab2 0xac0df4a1f94d6) (w 0xed41a089b68057 0x13024dbc443088a 0x1dca015c4c30056 0x294e2ee8a478566))))) (q (q (q (q (w 0x279252ac31d0825 0x2986271870f07e6 0xeaa542caa30055 0x15b42b581d9163e) (w 0x16e4220850d1563 0x177453083070612 0x138c542870f13ca 0x37c288450d8026)) (q (w 0x298626685590a3a 0x110255ac389150a 0x291a561c38901be 0x178c2ed848502d6) (w 0x2b0c1da857b0b2a 0x1c6400984cd0ab2 0x29ac30f8911123e 0x12541c488ef121e))) (q (q (w 0x175c1f98ac2959f 0x4c55a8acf13ca 0x187c48888030ffe 0x1fd428687fd14d6) (w 0x2ad618983808a1b 0xd041ac8acd0fe2 0x101a561c4410886 0x1fe43f8831311aa)) (q (w 0x13bc1854acd876a 0x2b4456ac9e5159f 0x2c743fc8ac3159a 0xe245504ac38946) (w 0x2b4453089e49543 0x1ff455087f10712 0x14343fc84a31586 0x29ac49389110c3e)))) (q (q (q (w 0x1fcc3fa8013123e 0x298602d81fa8a1b 0x102a35cc4e90d71 0xc2c4b1831d07b2) (w 0x1202561c35306b2 0x2792566c457082e 0x15aa56ec30709de 0x4441624af58a6a)) (q (w 0x2c3e0ec8a6e9607 0x15b42db85dd042a 0x14cc4d984e30bf2 0x2a1456485d6962b) (w 0xdec18583fd09d2 0x1102592c34106a6 0x5ac52944d589aa 0x2c94185848709d2))) (q (q (w 0x1ffc3f884d506a6 0x13a401384c8964b 0x2b0c18583f10642 0x25e45744ac386a6) (w 0x16542fb85db1402 0x2b0c0dd84950af6 0x1ffc592828f076a 0x2c543fe838915d6)) (q (w 0x14ec4bc85f88377 0x16dc15a8a6e9587 0xc0426685d70bba 0xfbc20e84190ee6) (w 0x1fb43fb8485090e 0x243c0dd4ae98bbe 0x23bc38c89110c3e 0x6ee009891f14d6)))))) (q (q (q (q (q (w 0x2bae2fc85390615 0x13342588ac70bad 0x121c24284230602 0x104c3b983b50c9a) (w 0xc3418886890816 0x1fdc1a0835906f6 0x12c61c484fd0fda 0x11145618a610a35)) (q (w 0x177c55087f10962 0x187c488891f0e32 0x1ff4477890f14d6 0x12c600987f3141e) (w 0x12c2344c2b30bb9 0x1ffc0dd87f90946 0x6ee28687f30fea 0x2cdc0ec823d14dd))) (q (q (w 0x14362718a848963 0x1dcc507c4cd0d11 0x287c385816b0ab2 0x17143f687f711a6) (w 0x73450d4a1f895e 0x2b0e09484429437 0x277c1aa896307b2 0xe2428f8a1e92c7)) (q (w 0x4c401850d0ffa 0x258e4b1879493bf 0x277e3fd84a513bd 0x175c18483f3142d) (w 0xc4b14b2593ca 0x3444b8864d02ce 0x1fc456884130616 0x133425b830d0626)))) (q (q (q (w 0x125c0098add164a 0x277c3fc891f13ba 0x19363fd87ff0fea 0x7d42cf82510af9) (w 0x1ecc3fb865b0c36 0x115c2ce85e883eb 0x80c26981f50d3a 0x28ec28385590abe)) (q (w 0xe2428f834d068a 0x1fb43fb87fd13ea 0x234c399870b092e 0x29644e1891f0e32) (w 0x277c3fc864d0ff6 0x1fd43f987ff1006 0x1ab455a41f58376 0x111c086894c84a3))) (q (q (w 0x15ec1da82510682 0x12dc26685d70b2a 0x12da128c6430626 0xed4186857b13d2) (w 0x290c068840f0826 0x9443f889b7021a 0x1c644ee88ef0026 0x125c52c89c3123e)) (q (w 0xb8c15982f684a3 0x5ac49987950ee6 0x1fe4128816102ce 0x28c21a2c0130a1a) (w 0xd0445d87eb07fe 0x17cc26e85b509aa 0x13342ac851d0a42 0x1fcc2ef87ed0fee))))) (q (q (q (q (w 0x1fc420c83ef0712 0x1dcc00987fb0d12 0x1c2c3fa87f1083a 0x121447786ad0c86) (w 0xd143fe8389090e 0x1ffc3f984a503ea 0x6ec3fd88d30da6 0x2c0c3f544dd8fea)) (q (w 0x29bc28082e70f2a 0x16542db82c90af6 0x156428e85f30bf2 0xed454284cd09d6) (w 0x234c38584dd051e 0x247c38c88ef0d5a 0x1ff41c48a59122e 0x1fec25281f5068a))) (q (q (w 0x1fd43ff87f30376 0x1474472428f8026 0xb8c15985f90bba 0x59c0b587950ee6) (w 0x1c2c009828f09bb 0xd143fe838911a6 0x6ec3fd84a503ea 0xa3e3fa87ff0fe6)) (q (w 0xa3c3fc84dd04a1 0x1c2c1a287fd0712 0x12943fa87ff11a6 0x7d400981bb0ff6) (w 0xd4c51c41bb8fe6 0x13bc2ac87fc83eb 0xcec4f24251899a 0xe34395428f860e)))) (q (q (q (w 0x13764d2848c868b 0x12340b086ab0376 0x6ee0dd84890706 0x10e418a811b1205) (w 0x283435f89f70db6 0xef43d987f711de 0x113c59184170832 0x1fd43ff81bb1006)) (q (w 0xc244898ab08a03 0x27942ee85950b72 0x143640184e30e1e 0x165446589d90af9) (w 0x1fac2ed812104aa 0x14743b987e90566 0xe242428a1f02d6 0x1b4c51b850d0ffa))) (q (q (w 0x23bc4fb88d30e66 0x14043f8891f0e32 0x1ffc3fa8803089e 0x143600981bb085e) (w 0x113c56e8b0513dd 0x23bc4fb80131006 0xd0455f45218376 0x48426688cb0ab2)) (q (w 0x1dcc15987eb0bba 0x1ff41c4848502d6 0x27dc28684a30a42 0x234c47786d30e16) (w 0x200c22785010fe2 0x140600981bb0fea 0xc54286c38906fd 0x28438789030ffa))))))) (q (q (q (q (q (q (w 0x12642bd85810b2a 0x1b841de87b3095e 0x1fb43fb83430caa 0x17a44f485588a43) (w 0x1b5449a86d90c3e 0x193614385c08b3b 0x29ea32dcaa314dd 0xb9c2fc46ab841a)) (q (w 0x126456346d58a76 0x195426686e10bae 0x11ec39e830f0602 0x11443ca86d515d2) (w 0x1fb43fb844d0896 0xef425785df09fa 0xc0658a87fd0712 0x10dc20c84170a41))) (q (q (w 0x1c641808b230872 0x1c2c35686bf13ee 0x234c477891f0da6 0x1ffc0dd8013077a) (w 0xc0628087f509fa 0x2a8a290cb150025 0x16dc2bd8a6f092a 0x280458b46d98b2a)) (q (w 0x25942ee46db8bee 0x16dc53784eb0e57 0x11443ca86d50db6 0x13342da85d68e7b) (w 0x147429c85590616 0x1c2c2178a37153a 0xc043f8873d11a6 0x1ff41c480130376)))) (q (q (q (w 0xc063fa85010a42 0x13c42b681d90bb9 0xac42ee45218a66 0x14742ac84cd0e7b) (w 0x422472c5210ffa 0x239453449038076 0x29bc29087fd0712 0x1e5436a86db0b6e)) (q (w 0x140400987f508a2 0x1b6e0dd88d30e16 0x26cc10685b714dd 0x9ec289836d0ade) (w 0x148629985210a22 0x14ec2ac84cd0e55 0xe2454e48e58a3a 0x14843fe838911ca))) (q (q (w 0x1c2c36d842f0946 0x140418081bb11a6 0x1cea180c0130fea 0x124a280c3070612) (w 0x1efc3f54345868a 0x6ec24688030ffe 0x125428945218602 0x165436c857b041e)) (q (w 0x1cec29c85f90be6 0x14ec24a827a8db7 0x175c2ca86d90af6 0x1c6436d830509d2) (w 0x4c180842f123e 0x6ec3ff83bd0a42 0x176c156869a8af7 0x13d453742ad8b6e))))) (q (q (q (q (w 0x1b6629c853b0e76 0x16542bf82930fd1 0xef415686d90be6 0x1a6a36cc4cd0976) (w 0xd0421e42b5856a 0x1e543f58519022e 0x14ec2fc86d5041e 0xab42ee82b514de)) (q (w 0x1c6420386d9077a 0x247c35f89f713ba 0x1fe4251831311de 0x1ffc0dd83bd0af6) (w 0xab629080130602 0xab43f887470601 0xad64f98904855b 0xe2428f85770dcd))) (q (q (w 0x1b1c1a487fd13ea 0x1fec3ff81bb089e 0x11429186928603 0x142c28283170622) (w 0x138c3fc8497096e 0x27744e188cb0602 0x29641dd83c313ee 0x1fdc36388ef123e)) (q (w 0x1ffc00987b30fda 0x6ec22787fb0692 0x2ac43fe4301899a 0x16e42f4851d0a3e) (w 0x177418383090b2a 0x234c39989e50bae 0x6ec22787fb0026 0xab43fa88030602)))) (q (q (q (w 0xb941738a6e8603 0x146622887950bf2 0x4c27189410ff9 0x23bc35687f50692) (w 0x14860dd82ad0ff6 0x28740f983c30c31 0x1134225869d0fd6 0x142c3d987ed0fee)) (q (w 0x15dc57f86c68aef 0xc4c18b83110fe2 0x1fe424b84b7061a 0x277438c89c30a42) (w 0x23bc48f8a5913ee 0xab43fd83490ffe 0x148626687f50376 0x286a2bbc5410cb5))) (q (q (w 0x22ec2af8559065a 0x14742bb87fd0712 0x12bc2e287ed0fee 0x15ee1c187da8aef) (w 0x131a32dc56b0982 0x22ec186851903a6 0x16dc2bb865b0ffa 0x112c22685d70bba)) (q (w 0x1654569857c898f 0x1fe424b87eb0bae 0x1c2c3568719098e 0x1ffc46988ef123e) (w 0xab43fd8349094a 0x4c18087f50376 0x196c3fe44c78a42 0xc2c1af85771602)))))) (q (q (q (q (q (w 0xef41dd87f1146e 0x1b1c38586ad13ee 0x1ffc21788d311de 0xab43fd8349094a) (w 0x16d426387f50376 0x4c29085d70b6e 0xafc3f543018602 0x142c2eb85950afa)) (q (w 0x27dc38c89c30876 0x125c477891f14b2 0x148426383010ff2 0x1fec1a487ff0026) (w 0x1232180c1bb055a 0xd7e18081bb1512 0x1fc4244857b0869 0x23bc32186ad06be))) (q (q (w 0xab43fd8349085e 0x6ee18085010376 0x2c62156c3bb0f25 0x27cc57a43018a6a) (w 0x4fc19b841086bf 0x15bc11f87508823 0x2a12263c3830716 0x17440cb4519893e)) (q (w 0x14742fa419789d2 0x9fc1708a6e8a43 0x15ee06a81588aef 0x10522e8c36f0881) (w 0xe24570465b81a2 0x116c1db8a1a8d37 0x2a845528acd0abe 0x1b4c1c4851f0d36)))) (q (q (q (w 0x23bc35688d30e16 0x17a41c1899c876f 0x113c36987330902 0x1c3c2ca88d30db3) (w 0x4c55287fd09c6 0x194a36dc7f5089e 0x1a6c2ac87fb0a3a 0x1ff438589f70712)) (q (w 0x133427188d311de 0x1fd422781bb0026 0xe1c195837a8dcf 0x232c1f380a31626) (w 0x1fec1a486c70a46 0x16542f4851d0ca6 0x1ccc35689f70bae 0x1fb43fb88d311de))) (q (q (w 0x113c00981bb0aea 0x194e37386db0fea 0x1fec25086cd0d8d 0x34453b87e88d9b) (w 0xa742c784110496 0x53c3ef44118376 0x145c4bc82110fd6 0xd04108c965021a)) (q (w 0xed436dc439086e 0x1fec28e81610822 0xe2434d8251090a 0x1fd422787fd09ee) (w 0x234c38586d30fe2 0x200c32988ef13ee 0x4c50085db099a 0x12140b0821084a3))))) (q (q (q (q (w 0x144424a84b706f2 0xed421c84370682 0x13bc366813f026e 0x4c0dd85db04a2) (w 0x234c36987f5089e 0x247c4ee88ef13ee 0x133440186530ff2 0x8ac0b082f6826f)) (q (w 0xb241c48561090a 0xed42c18b288423 0x27ba208c13f04a3 0x10443fd86c7076a) (w 0x147410887fd09de 0x16542ea85e90bda 0x113c00981bb026e 0x1c2c36987f10fea))) (q (q (w 0x23bc4fb88d30e66 0x4de40184cd0ca6 0x147447789f704a1 0x16542f4851f0ff6) (w 0x1fd422788d30e66 0x27c53b42518376 0x1b6c1f38b13014a 0x1fa4128813f064e)) (q (w 0x14a424287fb02c2 0x1fdc1c48aa50a3e 0x23bc4fb85750fda 0x17a428e85dd053a) (w 0x6ec09b85d70b2a 0x1fd422780130da6 0x29640188d30e66 0x16b422784b10821)))) (q (q (q (w 0x2c4a09fc1bb0026 0x12041bd83e70656 0x1d440ec8b1e84a3 0x7661c1838b0ae6) (w 0x148c46580a304a2 0x4fc3fd83490d8e 0x17a428e80a50ffa 0x175c2ee85950b5a)) (q (w 0x1ccc35689f7026e 0x1fdc46988ef0da6 0x4c0dd85750fda 0x2963fa8803089e) (w 0x106420b83430ca9 0x1b841da8401086e 0x15d427e849b0b16 0xd241c04137892a))) (q (q (w 0x94618988ef0d5a 0x1ff2193c4ef0821 0x17b428e83270422 0x4dc2ca85d50bd2) (w 0xc4c25b82510ff6 0x1ccc35f89f713ba 0x247c3fc86d30e16 0x133437388d311de)) (q (w 0x4c0dd87ed0fee 0x4a09bc7f5089e 0x107452342118bae 0x4fc3fe8aa504a3) (w 0x17a428e80130bba 0x1ccc09b82110b2a 0x27dc3fa844f11a6 0xff453f413f91de)))))))) (q (q (q (q (q (q (q (w 0x17a428e86d90ad6 0x147c3fe844f0e66 0x4fc3fd83490d8e 0x1ab410885950bd2) (w 0x113c46988ef0e66 0x200c05281370fea 0x29452d87f2814b 0x2ab458e41378376)) (q (w 0x13bc3fc8afd0626 0x1fe209fc4cd09c6 0xe241bf8313032e 0x1fd4009813f0ffa) (w 0x1ab40dd80a50fe6 0x1fc448f89dd11de 0x944200413f826e 0x4c2ed858b076a))) (q (q (w 0x84618981bb0fea 0x147427f84c706f5 0x16542d685e914de 0x128418984b70422) (w 0x1ff427184f10ff2 0x133409f87fb0d36 0x200c3fa81bb0026 0x1ab446987330e16)) (q (w 0x247c4ee88ef0d7e 0x1c6a09fc1370fe2 0x1fd2108c30d0626 0x84447786ad0a1a) (w 0x6ec09b87f1027e 0xdec3558964864f 0x14742b5856d0706 0x175c2ee85950bd2)))) (q (q (q (w 0x4c10883270ffa 0x234c39981bb1006 0x4dc3f888ef0d5a 0x147c4f34327827e) (w 0x234c39988030026 0xc9e19387fb027e 0x14740ec82510901 0x17742ca85ad0bd2)) (q (w 0x4fc19387fd0bae 0x1b4c39981370fe2 0x1fd400981bb11a6 0x2a843fc41379006) (w 0x153c34d87fb032e 0x234c38588030fea 0x1fcc0098a5b0fe2 0x4fe26681bb014a))) (q (q (w 0x1fc427187210ff1 0x1fcc47786ad14b6 0x4fc3fe81bb014a 0x11e447941978026) (w 0x1fe41898197070e 0x1fdc09f87fd09c6 0x23bc35f85750fda 0x1fd4401845b08ae)) (q (w 0x4c09b8a5b0fe2 0x4fe0dd80a50fe6 0x294a0cbc21106fd 0x65c3fd83b7083a) (w 0x17143f687f70712 0x1fd440188ef0d5a 0x1fcc0098a5b0fe2 0x76609f81bb014a))))) (q (q (q (q (w 0x8440cb84791525 0xdb42b542118aea 0x160c2208a170ba2 0x25943fc81a30056) (w 0x175c3f9837f0626 0x8440ec87fd0bba 0x116c52d87f1027e 0x1ab435f880308ae)) (q (w 0x4c3f9813711de 0x8460dd87f5014a 0x28fc189871f0ad5 0xe1c23c83030d66) (w 0x7643fe82110706 0x116c52d87f1027e 0x4dc35f89c308ae 0x1fb43fb88ef14b2))) (q (q (w 0x1fcc40187f50aea 0x24a052c1bb014a 0x14dc587413780e6 0x148209fc56b0ae2) (w 0x234c38585590aee 0x176c50087f50712 0x6ec2d485d7099a 0x17d20ecc013014a)) (q (w 0x25942bb82118a82 0x176c50081d90ffa 0x4c0dd80a50b52 0xcec5768490814b) (w 0x7660dd80a50a8e 0x1ae2128c1830921 0x160c13d4303893e 0x14742a383050816)))) (q (q (q (w 0x165446987330bd2 0x1222193c0a50376 0x147c3fd8327066a 0x165446987330bd2) (w 0x6ec2a381d90bae 0xc9e4018013014a 0x1fc454487b50921 0x23bc32186ad064e)) (q (w 0xc9e0dd80a50fe6 0x1fec52d81970fe1 0x1ccc35685e90a3e 0x200c19388d311de) (w 0x6ec0ec85d70b2a 0xe0c1a241978026 0x27220cbc0a5032e 0x175c2ee85ad027e))) (q (q (w 0x65c3fe89f309de 0x6ec2a383050a02 0x1fca09fc013014a 0x29409f8803157a) (w 0x4fc52d84dc827f 0x124209fc0a50376 0x16a42eb833b15e6 0x29400981bb0a8e)) (q (w 0x14d41854013827e 0x4fe2ca85d8814b 0x7ea009c0130fdd 0x16e42ed41978426) (w 0x8f44b28a6f0377 0xc1c2da89ec83b3 0xd0e1f9830a864f 0x17d21a2c5b50615)))))) (q (q (q (q (q (w 0x288c185437b8a76 0xc2c29c8af8876f 0x10762cb85ec8823 0x12e221bc2e11621) (w 0x5720d8c4d70362 0x16ac2c544b181ca 0x135e1b7856a898f 0x146226ec3db081d)) (q (w 0x135c4e444f789c6 0x13fe2738a2089af 0x2cda280c2790bed 0x138c015450d8a66) (w 0x7ce0f9850a8a33 0x1732290c3dd1585 0xc244c545238e4e 0x17461de84028aef))) (q (q (w 0x2b72329c2db0291 0x58435d469b8aea 0x1ae647185d28d57 0xd1235dc5b70bb5) (w 0x10dc2fc85f70a7e 0x10da1a2c4ef09e2 0x17d2366c5f91442 0x8f421b8a6f0b6e)) (q (w 0x1caa36cc56d1442 0xd161a286d90a82 0x18243fe86071002 0x1b663fa86031006) (w 0x1f5a36dc0130912 0x18f418b8311128a 0x1154089815b0e86 0x1fdc0b0817b0f2a)))) (q (q (q (w 0x1fe424683118f66 0xe0c3f787f309c6 0x17fc40089f307ca 0xe8c1ce80d90ffe) (w 0x18043fe86d90db6 0x2a12373c0131006 0xc4429b87f9094a 0x25940ec848d0ada)) (q (w 0x18043fe85dd0562 0x4c2ff880107ca 0xe8c06c86e70ffe 0x1b6c1c189f3073a) (w 0x1fcc40186010ffa 0x36600986d90fde 0x60c1d68a791505 0x35450c41d9891a))) (q (q (w 0xcec571848c8623 0x20040ecc6db03b2 0x4c36c87fd0c0a 0x16c42fb46e781b2) (w 0x1c7e2d885f48e37 0x27cc2da85630be5 0x1bf635686fc8be7 0x27cc2da85f30bad)) (q (w 0x10dc27384a28be7 0x29242fc827b0d9a 0x44c48083490ff6 0x17cc400817b0f2a) (w 0xe8c2a3848d02c2 0x36437386db073a 0x4c36c87ef0fe6 0xe8e31182c481b3))))) (q (q (q (q (w 0x256221bc54112c9 0x2b9c3f780d70626 0x6043b98ad10fe2 0x1ff44f9848d02c2) (w 0x200c30186010fea 0x1b6c1c180d90026 0x18243fe83450a8f 0x151a1a2c7f50026)) (q (w 0xd142f9834503b2 0x37a0ecc6db0a8e 0xed432084411222 0x1dcc1c18ad70d56) (w 0x1fbc06c848d0302 0x18143fe83a90ea2 0x200430387f50db6 0x27cc51e801303b2))) (q (q (w 0x181c30287f50ffa 0x4c36d81d91002 0x125425c401381b2 0x168c2d08ade81b3) (w 0x189c32581f681bf 0xd1628b881483b3 0x2b7a2a3c49f0a35 0x20322f9c4d909b6)) (q (w 0x47430c464b8692 0x47c30b46ab8232 0x2c3dc46cd8236 0x1d4a36cc007001a) (w 0x48439246db9662 0x1cae4a1837c8dcf 0x1cee16f82db0db1 0x174e2e988bd0975)))) (q (q (q (w 0x2ae0a780ab02a5 0x1d1e10a82190bf1 0x1b622e3c5c70bd1 0x1cda2f4c2a9055e) (w 0x19f44eb473781a2 0x15f23a8c2d312fa 0x16542ed479384aa 0x1ece1b683aa8f2b)) (q (w 0x162a3dac0b30325 0x164a3dfc5930372 0x9f42c947d787ae 0x164a3edc3d70b16) (w 0x1f6e1eb87db04be 0x130426581d7037d 0x1f7e33f82c483af 0x1fae41381ef1101))) (q (q (w 0x89433fc67f0581 0x146c0cb85108fdb 0x1fbe18e830a832f 0x1fce0db81af131d) (w 0x1d523fbc9810afd 0x26542bf47f9846a 0x200612a82948ff7 0xbfe17f84a7131d)) (q (w 0x8a2401c1b50931 0x94265467f8cfe 0x13342ad48bb8046 0x232e0da887e917b) (w 0x15c2471c4e30985 0xb02472c383099a 0x26ba479c24d059a 0x19c4c74901891a))))))) (q (q (q (q (q (q (w 0x2ec2c4406780ca 0x16a42c4c58d0b16 0x144c1b7851a9227 0x25364ae80129267) (w 0x203a4acc38d0ac1 0x1cac24348cb9196 0x1e72395c6090712 0x1eaa4aec8210222)) (q (w 0x144a4b1c82f0222 0x39450c49658a6e 0x262e3048a4c9303 0x1a5a4cec9cd0bf9) (w 0x1ef24d2c00b000e 0x26de006800b000e 0x27362c6874511f5 0x15b42b883730a95))) (q (q (w 0xc8e122832293b3 0x130a4efc49f0995 0x17e42de49e7893e 0xe2c1cd88528b7b) (w 0x113c22887b093d3 0x27b629b896c88a3 0x15b24fac9f30ae1 0x1b8c0d44a198a66)) (q (w 0xaac15880069437 0x1e8422f887a943b 0x274442a4a1f88a2 0x288e2d485f493a3) (w 0x29d251cc4971025 0x287c4bb4a3b8b2a 0x103c01480ec92ef 0xe7c1d2830a943f)))) (q (q (q (w 0xebc18283b0873f 0xebe18483aa874b 0x25aa1d8c3890909 0x13cc26184c1066a) (w 0xf601e810292d7 0x28f60e981d105ed 0x26ca523c7450615 0x15b2524c53315e2)) (q (w 0x1740964a4d89c6 0x296e38c858094a7 0x1cf253ac3830c41 0xaac2ed473d89e2) (w 0x29fe15885d894f7 0x10ea542c2430ae1 0xe9c1854a898692 0x180428f8a7c9527))) (q (q (w 0x2a760f7850694fb 0x2a860d184fb0055 0x97a556c05f03f5 0x7440154ab18012) (w 0x2af624f8912956b 0xc2a55fc489135d 0x75a561c53509ca 0x19ac3134ac78006)) (q (w 0x2b4600281d68cd7 0xbe018802f1239 0x254444486071165 0x125c4708a6a92a3) (w 0x2b4e19d84fa91c3 0x9f42c380bb04c5 0xc1c18483ac84c7 0x2b5e1a488a68b0f))))) (q (q (q (q (w 0x2b7e150824d14ed 0x2b8601b80eb0211 0x103c2c580b30371 0x27620dcc745079a) (w 0x58c2bd4ae789e2 0x2c00686de8af7 0x2ba615882ab143a 0x2bb620583370bb9)) (q (w 0x1b2225ac4b5044d 0x12411246c98c12 0x1a8c53583511242 0x2b3424087c7089e) (w 0x12a429488db05f6 0x29b430485610abe 0x1b241be837f061e 0x1a8e1c4860908ce))) (q (q (w 0x42a364c3390081 0x236435148db811e 0x272c2af46a38712 0x29b61c488d30e16) (w 0x2b36121823d0db1 0x2022578c5390bf1 0x2bd640b8af38712 0x205457ec1e50a2d)) (q (w 0x2c06088879695ff 0x8940f281ef0689 0x18242b087130cca 0x12341b68373101e) (w 0xeca1a2c7e90706 0x16e424686d90476 0x15a440b83450616 0x201417a822b0676)))) (q (q (q (w 0x17740ee84cd0bb6 0x53c3cb434585e2 0x56c1d9c10d0222 0x85c2b0871311d2) (w 0x1d4c124816d0736 0x85e40b86090456 0x234c3858af30ac1 0x85a389c8170c12)) (q (w 0x8ac38942178476 0x26bc17885dd099a 0xbd41a28491101e 0x13bc2dc830a8e27) (w 0x17742ed8713159a 0x4643f945b985e2 0x89c0ad81ed03ce 0x23bc4908643044a))) (q (q (w 0x5b440e860314d6 0x1d4c13385b71026 0x201c1238acd09c6 0x1fa411588110f6e) (w 0x4440a687968e27 0xbb4579c15b021a 0xd1424889af0512 0x201417885db05ea)) (q (w 0x2c1630486449607 0x524068810d02bd 0x1e5c3ba8075020a 0x2c14581816702d6) (w 0xbb40d382890492 0x1c4c40b81dd0b72 0xd1424889af101e 0xbc42ed85dd05ea)))))) (q (q (q (q (q (w 0x85c36c45b9900a 0x26bc40787130b72 0x13340ee83450922 0xbc417a85db0bba) (w 0xeca10bc80505da 0x190c043815b00c6 0xe6c47780638c5e 0x1b62043c6050ea6)) (q (w 0x21a1a2c23b0482 0xd1456688170456 0xe6e246880e810f 0x201417682f5010e) (w 0x145a043c2171036 0xe6a2dcc36d06e6 0xbd4043862f82da 0x102043c3450ea6))) (q (q (w 0x31c08547138036 0x92c2ca828a959b 0x4f416185ed017a 0xb4c31c8917126a) (w 0x2c16322815e9607 0x54c08288db0e25 0x1c4e0d280c7159a 0x1dd4086816b1481)) (q (w 0x85c2478955101e 0x21c38982f51202 0xbd417882ed1202 0x20343738808961f) (w 0xdc403a84450ea6 0x5340a780cb0616 0x1c4c3ba842b161e 0x206c40282ed05e2)))) (q (q (q (w 0x25544078901010e 0x32e10b82f5091e 0x117c581863d02b5 0xbc414485f7103a) (w 0x2554480808705da 0x59c4028111042e 0x117e17a848f101e 0x117c477864315e5)) (q (w 0xbb4065879702ce 0x25544078901100a 0x32e10b82f5091e 0x123c407816715b5) (w 0x191440282f51202 0xbd424789551202 0xe245164645842e 0x1dd4215816b1012))) (q (q (w 0x1e412388db102e 0x5340a9810d009e 0xbb417886450f2e 0x240404381a71036) (w 0xbd42478955101e 0x19160658305042e 0x1b4c40b8389090d 0x56c3a9863b048e)) (q (w 0x10ac4aa88090e4a 0x1dd40b582171036 0x21c22f8797018e 0x123c40786451202) (w 0x1cac40446e785ea 0x14c03c8247102e 0x53c40684450682 0x5ac373810d0242))))) (q (q (q (q (w 0x1e5c06387750856 0x32c182864508be 0x2014176848f101e 0x21c0d382171036) (w 0x2bfa029c2f51202 0xdf428e81ef0682 0x2484488855f044a 0x205c3028a6b0c3e)) (q (w 0x206c402822b048e 0xe0c17a8901042e 0x18ba065c7e900a6 0x152403c442b85ea) (w 0x4841d9880d06ea 0xece4808a41021a 0x7bc11280630cc5 0x17fc21583b3102a))) (q (q (w 0x9242b385f9103a 0xbb411580cb0ea6 0x85c40d88050fd2 0x240404381a7034a) (w 0x2024029838305ea 0x13e419e810a80a7 0x21e10c849c80c7 0x1f4a065c46f1565)) (q (w 0x17fc20e4217801a 0x107630089d68767 0x1742215c473153d 0x11bc4ad445f88d6) (w 0x123e23a815a88d7 0x12c224ec46f11ed 0x63417f44b188e6 0xec630483b085ff)))) (q (q (q (w 0x27b22a4c6010ea1 0x68c57345678346 0x19163028a8a8ba3 0x2a92373c5ff1409) (w 0x181459947138c12 0x1cae2398a4a8e4b 0x37a2f9c4a90be5 0x61c3f940df8956)) (q (w 0x37623980dc8ea3 0x1a8a2cec6010b39 0x119c53646a38c02 0x1ec001807c8fa7) (w 0x1f6233894080f7 0x1c4a1d8c4670761 0x11b4363471388ce 0x1fce23a8a808d8f))) (q (q (w 0x1f4a232c4650d45 0x59c3d846a38c12 0x170c2c647d39112 0x127c54748db8e8a) (w 0x125c25c49419192 0x152e182854a92b7 0x126a4ebc3130975 0x13344ec49ed8dc6)) (q (w 0x2164189889e940b 0x13e62a584f8945b 0x152e261824509f5 0x29062898aad0a21) (w 0x24fc1df805f1415 0x189c37985069417 0x1d741c6884a8de7 0x144c499854c9497))))))))) (q (q (q (q (q (q (q (q (w 0x226c26788ae8a9b 0x2c00686d094db 0xc8c2654a81800e 0x219c2cb886a8647) (w 0x2a3e1a4850a9517 0x84254fc3f3081d 0x26922dec5410b7a 0x34368891b0b2e)) (q (w 0x652368c0070016 0x2a96003800b001a 0x17020c7c00d031d 0x165c40d45c187e6) (w 0x2ace26785ce955b 0x2472573c3d70051 0x16d42ed4af38b46 0x2c0e19d85dc95ff))) (q (q (w 0x2c3e2a682190a25 0xeca27cc4f913b1 0x17b252ec5ff14ba 0x1ccc51dc4391476) (w 0x2c4647788d313ee 0x2c4e15884eb0bb9 0x2a9258ac255052d 0x29fe2ec8a7f0556)) (q (w 0x2c5e47786ad0701 0x1dea58cc51b0f0d 0x343b84b1f88ea 0xb1a591c0070016) (w 0x110408683b50fee 0x1c36f47f7888a 0x642592c00d0016 0x1f0a593c00d000e)))) (q (q (q (w 0x2ca6006800b000e 0x2cae42781b51011 0x2cb62ec85f10ad9 0x17e2598c4f10bb9) (w 0x2cd61858b338a7e 0x2bfc1854b3d8b6a 0x13bc59e85f50a7e 0x4443d04b3d8bba)) (q (w 0x2d060ad849d167f 0x1c5e2be87170445 0x4fe2be84cd027d 0x6d446f87190972) (w 0x1a543418681092e 0x9540f785190582 0xb244d58b2514de 0x24f44d28191136e))) (q (q (w 0x2c0038aa5042e 0x2cf416e82e1001a 0x2cf416e82e10db2 0x2d1638c863e9687) (w 0xb0c0f781110f51 0x2d0431e89170582 0x26ee0f789ba968f 0x2d26425834910d9)) (q (w 0x2cb259fc121167d 0x2cf45a1824309e2 0x2cf62ea85f4965b 0x6d454e89c50529) (w 0x2d0e1758b2c938b 0x2d0c59685d50bed 0x10de21b8b2c9687 0x271612a84971389))))) (q (q (q (q (w 0x10dc0158695136e 0x2c9449e86971686 0x2c10b800d000e 0x14cc2a086d9154a) (w 0xac4155829d0a3a 0xfac5654437965a 0xcb40e684e106ca 0x12f428585810afa)) (q (w 0x7bc4e282230972 0x1bec46f8921092e 0xa5433989950cee 0x2ba24e2c1b504aa) (w 0x26944db89c51356 0x1a3c3388695127a 0x17142a781930322 0xac455286d9053a))) (q (q (w 0xaac0038b2d0556 0xac40058b2d0562 0xaac0068b2d0556 0x2a9428c8b2d0562) (w 0x29bc59682ab0562 0x64e59682b10556 0x2cb42b685d50421 0x10dc0c982e1047a)) (q (w 0x39406a877c8327 0xa5c49d82c68423 0x20140f78814886f 0x19c6068840e8bab) (w 0x2c00680070f9d 0x53402780789277 0x44c3cc407982a6 0x1ddc06b882294df)))) (q (q (q (w 0x1dd406b880a9597 0x5ac3ae42118422 0x2c0074ae982d2 0x340038694965b) (w 0x344d246958016 0x3540da8968934b 0x14225a1c7771056 0x22d25a5c51d0682)) (q (w 0xf5c2214b4d866a 0x234646883b0969f 0xa625a8c60114d5 0xa7417b4b5381ca) (w 0x56c30e8161052a 0x2d5616482bd123e 0x103a5abc1110af5 0x94c14d4b598f6a))) (q (q (w 0x9c40cd4b5b813a 0x89a5aec4ad038e 0x12cc4004b5f835a 0x17f4393867b0b9e) (w 0x6d444b44b391a6 0x2d8611388f9102a 0x103a5b1c51f1539 0x115c32a4b658166)) (q (w 0x1f8e1c787e296cf 0x2da622d84570d39 0x2d9a528c42714a1 0x81445c4b6788b6) (w 0xe3e2b0855b071e 0x186a2e3c5c70901 0x243245cc2a50542 0x914185490d86b2)))))) (q (q (q (q (q (w 0x133c0da84b896d7 0x219c545879296db 0x2dc609083c496df 0xf125b9c6fb0a0d) (w 0xf9c1e349b5936a 0x2dd608e860a878f 0x2d425bbc4e30bb1 0x15ba5bcc51f16e6)) (q (w 0xe8c2fe4b7b8752 0x261626689848747 0x2df629a83530a2d 0x2dfe3a2839f0925) (w 0x216c4af81210e7d 0x164c3a283de9703 0x24d44a28a3a87bf 0x2e0e16f866c9477))) (q (q (w 0x4445c2ca270f3d 0x2e0e16d8b82970f 0x2e26162891902bd 0x182a53dc5ad14f5) (w 0x113c2184b8b81c2 0x10c630184690242 0x29da234c5951321 0x111442d49918576)) (q (w 0x169a5c6c10d0242 0x4344ab45a787d6 0x2e0452c873f132a 0x124e1d4849292af) (w 0x2a1a49cc5951271 0x16a42fb4125824a 0x2e46170866c971f 0x177256dc64315b5)))) (q (q (q (w 0x28bc4fa4b93929e 0x2e564308865129e 0x24fc2c4851d0e19 0x12f419684e08e1b) (w 0x2d6c39f44e18972 0x2d6e2fe867b04a6 0x189c370849b0361 0x1c325cbc60b0c2e)) (q (w 0x167c2be470d893e 0x185c371819b0932 0x6cc0d6809d0c32 0x167e12a8801162a) (w 0x4441628adb0d09 0x26bc0b081730f3e 0x15962b2802a95b7 0xbda5ccc2a5131d))) (q (q (w 0x16344e688db050e 0x8ac0da8861093e 0x8941148adb0496 0x3845cb4adb8582) (w 0x2e5e12682bf02be 0xa5407082a11731 0x6d45ad8b970536 0x17f433d88ef0c86)) (q (w 0x79c0f6891f13ba 0x56c00886aa972f 0xc3423e8b6903ae 0xdf41c085ef0652) (w 0x151c49f83410a3a 0x7945cb8861093e 0x211c374877d15b6 0x202c3e2885f1072))))) (q (q (q (q (w 0x1ab432188690fe2 0x17f4311866511de 0x180c4d788d30e66 0x13f42ba886b10ba) (w 0x236c002869095b7 0x2184154849f0646 0x8ac0d581b505ee 0x1fc440582250452)) (q (w 0x6b414a432382e6 0x182c3138b99854a 0xae40af80db01c2 0xc8c0f682bd1737) (w 0xb343cf86e90efa 0x2b6c16482d305a2 0x202c3e2885f1072 0x23bc32188690fe2))) (q (q (w 0x26bc2fe867b0cca 0x208c435885d0c06 0x2b6e0da82288647 0x82454e4b9d90c2) (w 0x182c37186270352 0x8a40d981ad0d56 0x4745ce84af11f2 0x217c41c82c50232)) (q (w 0x7bc47985750f8a 0x15ba5cfc86b10c6 0x14742f3816d14ea 0x2d8c54e88650472) (w 0x18ac37186690352 0x8a411581ad0c36 0x19943e2885f11f2 0x7bc4798a591386)))) (q (q (q (w 0xb4430185fd0c46 0x4641298a868bcf 0x2e7425785e68cd3 0xc8c43181ef173e) (w 0x19943f8880b0aea 0x29644e185fd0c46 0x26bc435885d0c06 0x6b417f43239046)) (q (w 0x47416882290366 0x23cc3348a870582 0x179e2fe86230cca 0xa9406d80e105fd) (w 0x19ec0da84b30536 0x2002259c2550bfa 0x1b8c45c861b035a 0x255c16684b30932))) (q (q (w 0x19ec3e2885f09fa 0x179c0f381ed0bfa 0x7bc43144b384aa 0x2dbc12a85e70966) (w 0x1c6419188671516 0x1fc44058869123e 0x217430189af1046 0x8bc5c9432390d6)) (q (w 0x6b4159860b0c4e 0x8a43be81b50366 0x20e408e86e9044a 0x57a259c7c510be) (w 0x2a1c2f3c2290526 0x190c33487f10966 0x188c479866511de 0x21ac40586030bfa))))))) (q (q (q (q (q (q (w 0x4645ba44b39046 0x1e7c0e18b828cd3 0x5840b3872905ee 0xafc0af815b01c2) (w 0x26bc3e2885f1072 0x15542704a7590ba 0x9c424d85eb0972 0x185c37886270dc2)) (q (w 0xa5407081cb0c16 0x8ac1598a750536 0x20e437482270efa 0x7bc2e287c510be) (w 0x23bc32181e703da 0x1ccc2fe867b0cca 0x2d6c48f89dd11a6 0x217430189af036a))) (q (q (w 0x15d4405870d10c2 0x1ccc0f7886303ca 0x217430189af11a6 0x189c1158b5e94eb) (w 0x584159860b05ee 0x56c3be80db01c2 0x217c41c86e902be 0xb2416682bd0f8a)) (q (w 0x190c3328a750dd3 0x180c40588ef0bfa 0x12cc0f381ed10d6 0x1fc441189af10ba) (w 0x6b433486268967 0x23cc11482d10366 0x188c3328a870582 0x9c44ab48f38bfa)))) (q (q (q (w 0x72c07086690c4e 0x1994400829b044e 0x95447981e70cf6 0x26fc41c885f0f8a) (w 0x2a5a4abc5fd0c46 0x1aac30b86e316ba 0x255c0da81b30b3e 0x188c33d89bf0232)) (q (w 0x7b448f87190bfa 0x95447981ef03ce 0x20e442f87c50c06 0x23cc0f681e70dd2) (w 0x23bc2fe86430cca 0xc8c259886704aa 0x20e44d7885d0c06 0x1fc440587c510be))) (q (q (w 0x2962191c82310d6 0x2e1c16289170262 0x21a42ff88230646 0xb4c5c244b390d6) (w 0x21ac41184b30b3f 0x8c43ac44b38646 0x127c5bf8729044e 0x2184070829302c2)) (q (w 0x20e45cb815f02b6 0x7b42ba87c510be 0x190c0f7886303ce 0x92c2fe866511de) (w 0x2e1c40585ff0e7e 0x255e06d8b8a8dd3 0xb345cd4a7582be 0x17f4321867b0dd2))))) (q (q (q (q (w 0x1f1442f883911de 0x7b42ff8b871016 0x21a4259813103ce 0x208c191886b0fe2) (w 0x8ac0da8b948967 0x1804374c2250452 0x1a0c48b892114b2 0x190c33285e69517)) (q (w 0x19b22f3c8ef0bfa 0xbdc2d681dd047a 0x84415985db0d12 0x1ba4331864302be) (w 0x202c2f3860110ca 0xb24169879f02f6 0x202c54582c7058a 0x12e22f3c131170e))) (q (q (w 0x2a2e37086e98936 0x21843448617099a 0x1c3410880e10526 0x190c39989dd02be) (w 0x20e447788d3123e 0x218c2ba880b0f8a 0x2a5e24d84e08e1b 0x2e5430d86e30dee)) (q (w 0x217c113822b0462 0x2d7e2e285750f8a 0x7b40d981ad0e51 0x23a453a4b6f83ce) (w 0x2d7c11886ef0c4e 0x89c3e2885f1072 0x9461d4825094eb 0x21945b78a750eb2)))) (q (q (q (w 0x934129870d0c02 0x202c3e2885f1072 0x79c0f681e5170e 0x8f45014a7583de) (w 0x16ac278866d13e6 0xacc2ed86890b5a 0x2194321815f0422 0x1cfc16186010d0a)) (q (w 0x2a2c4a744f1970e 0x3843448617099a 0x2774321815f0422 0x1c3432f86630c02) (w 0x13c41298b6f14ea 0x202c3e2885f1072 0x7b40f28b870aea 0x179c2cf81ef10c6))) (q (q (w 0x208c43583230966 0x1cfa259c1310fe2 0x58424644f1970e 0xb0a386c15b0bcf) (w 0x1c3431e89170b3e 0x219c12a886b170e 0xc8c25981311016 0x109c24043239046)) (q (w 0x167e0f7899c8967 0x1ca430c89ed0361 0x192424c41b184a6 0x1254489470d8c4e) (w 0x16a42ec84cd0972 0x202c48f89dd036a 0x253e50c886490d7 0x169e2be85a70b01)))))) (q (q (q (q (q (w 0x19244cec7230932 0x130a4f6c6270c36 0x11a624f858d08d2 0xf1430b81ed0249) (w 0x15f42c08599013e 0x4963278a59132a 0x280e02389cb0a11 0x253a53ac1110f3d)) (q (w 0x12ec11584cd099e 0x28624a7c015044e 0x133c43282270456 0x1b8c24d84b9099a) (w 0x6c44a782991172 0x218c56d81ed03ce 0x6d43e2885f1072 0xa844a7898e8363))) (q (q (w 0xa5414d81ed03ce 0x217c41c82c11732 0x6c24a7c1b50f8a 0x2664431894f04aa) (w 0x245c332867b13ba 0x29642fe891f16b6 0xb745c841b1836a 0x6f41ee890c929f)) (q (w 0x19b421e824510b6 0x24cc29d83410616 0x79415f893f0a8e 0x164c3a283b50452) (w 0x23bc4fb824b0246 0x19944cc8863093e 0x181c0d888610bfa 0x24364ab862687bb)))) (q (q (q (w 0x7b40f3898f8542 0xb045cc82950536 0x1f1442f883907ba 0x17f433d8a59122e) (w 0x272c54e43dd8c0e 0x280c30b86e10352 0xb144318a7505c6 0x94c1468b6f08d2)) (q (w 0x1f1442f88390496 0x6cc0d588610aea 0x13342ad88649397 0x24fc26189ab0a3a) (w 0x7941108a75893e 0x272c2cf82c110c6 0x6c443083dd0356 0x231452c89c3122e))) (q (q (w 0x181c469870b123e 0x20044c7829a87bb 0x2e643e2885f1072 0x166c2be498f84aa) (w 0x2a2e370819b0932 0x6cc54581190c2d 0x2e640f681e7131e 0x9544df859f0582)) (q (w 0x265433d83dd10ce 0x6c452c85fd122e 0x208c3e2885f1072 0x26bc19187f11016) (w 0xf7642e88690c0e 0x133c43282431431 0x14cc38f498f899a 0x263c432894f0cda))))) (q (q (q (q (w 0x8f450c498f899e 0x1334267898f10ca 0x24f429d84a0931f 0x253c336824b1446) (w 0xa7415582b1052a 0x19ec0da84af10d6 0x211a435c80b0bfa 0x146c50cc34100fa)) (q (w 0x167c160886303ca 0x21ac43384a304aa 0x23bc52c86ad122e 0x2194304880b095e) (w 0x13ac53f486b8326 0x2d7e170894f15b7 0x2d7c54e851d1445 0x97a5bac5a9092a))) (q (q (w 0x2dd42c580bb0e06 0x92c16086830df6 0x2af443181ef0b52 0x1c0e3f888230646) (w 0x1c0c49e89cf16e9 0x21943048abd10c6 0x217443588610326 0x208c3f88323135e)) (q (w 0xfac4da470387ba 0x12542be858104e2 0x2e042178a190a36 0x20045ad82270466) (w 0x23bc35687c510be 0x17f433d8665132a 0x79c0f2859f10c6 0x182452c89170582)))) (q (q (q (w 0x133453f49b584aa 0x17d4382853b071e 0x16540518b5f0c2e 0x20e424a857d0b02) (w 0x219430485df0f8a 0x22f2382c8630326 0x1c1428984c30a3a 0x26d40d581b30442)) (q (w 0x218c16081e503da 0x1cfc48b89950e16 0x95452c88d30b3e 0x21ac430870310ce) (w 0x1fc44d7880b1046 0xf740c988650c12 0x88a1eec85d0646 0x8a2111c20703ce))) (q (q (w 0x1c160da87038572 0x15d427e898f0dd1 0x1ba44cc88628dd3 0x1c1414a88b90dc6) (w 0x199433d89dd0446 0x21a430385fd123e 0x21744d787c510be 0xc8c4118b8f036a)) (q (w 0x1fc440583dd0592 0x1c1633282288dd3 0x7b44ab486b8bfa 0x2e64150862710d6) (w 0x88c40088bd8536 0x181c2fe86650cf6 0x1f1442f883910d2 0x6d4113498f84aa)))))))) (q (q (q (q (q (q (w 0x26d41158b54936b 0x17f4321866510d6 0x64c432860911de 0x1ba44338255131e) (w 0x1fc44058823036a 0xf7442e89af0646 0x17f433287028dd3 0x21741ee88690c0e)) (q (w 0x1c0e41187f1135e 0x88c38188bd0529 0x202c3e2885f1072 0x19ec33283dd0fe2) (w 0x217443486070bfa 0x23e2381c823135e 0x165431448bd840e 0xd942fa853111f2))) (q (q (w 0x6a454e850b0a3a 0x189c30d86490e0e 0xa342348863117a 0x217c125824d0572) (w 0x218416485df0f8a 0x18a62ba81ad0356 0xc2c4c7c5af0bed 0x914090885b03ea)) (q (w 0x155429849b5893e 0x18642ca87070b9e 0x14741b280470bea 0x286c2ef8a9d0a16) (w 0x27447c88bd0c32 0x280c3e28839052e 0x45416c45558592 0x18c430587078d16)))) (q (q (q (w 0xa8445e89cf8c4e 0x26d44318a030aaa 0x1f1442f8839150e 0x270c43082c90bbe) (w 0x17f433d866514b2 0x15562ba891f118a 0x7bc1108a7510c5 0x2184314855503ca)) (q (w 0x17f43328a591386 0x234c385891f118a 0x15560d681b30356 0x81c545811d0c2d) (w 0x217c41c809d044a 0x199452c89950f8a 0x181c12a8a870bfa 0x22f610382248c53))) (q (q (w 0x45c08a85990789 0x126416c857d0b02 0x18c432786e30d16 0x2b7c45e8a8b1172) (w 0x217c27e86291322 0x29644ca85df0f8a 0x95454385fd0cca 0x10845b841158c0e)) (q (w 0x189c13988d70afe 0x186430582070d6e 0x20e458a809d11f2 0x29644ca87c510be) (w 0x181c2fe867b0cca 0xd045c6409d84aa 0xa844e7820b0a12 0x4544318a03013a))))) (q (q (q (q (w 0x1f1442f8839150e 0x29644e182c90bbe 0x27643382550c0e 0x15fc371859b0c35) (w 0x2a2c092809f0932 0x185c0af8a59132a 0x7b40f382bd1516 0x219c12a809d03de)) (q (w 0x1c0c0d981ad0aaa 0x23bc52c8643132a 0x217c41c88690c0e 0x1fc440588230f8a) (w 0xf7442e89af0646 0x2dd4431409d8dd2 0x9544338abd127a 0x2e3a08ac80b0496))) (q (q (w 0x27419183dd0592 0x18a6371899c824b 0x73c1c789570e01 0x7b4314861b0396) (w 0xa6c137886b03de 0x217c41c8223052a 0x199452c89950f8a 0x234c38585fd0cf6)) (q (w 0x5f417b42238c12 0x8d43ac82110566 0x1aaa1c7c2250456 0x137a327c7c51072) (w 0x82c2af855b0662 0x1c1c17f4331840e 0x169c50183310c62 0x193c37b87230c52)))) (q (q (q (w 0x2a1c1c7899104de 0x177c40587c510be 0x64c43285c50592 0x1c2c2fe8665132a) (w 0x29644e1811511a6 0x27c58a433190c2 0x1264371861904de 0x27b4139857d0afe)) (q (w 0xcc40f781ed03ce 0x219c11181b3035a 0x265433d8115024a 0x20e452c85fd1386) (w 0x202c41187c510be 0x21841ee89af0bbe 0x18243f886e90b8a 0xc8c04e819310ca))) (q (q (w 0x14cc2b7409d90ba 0x127c2d78b6a822b 0x245c5c382c4824b 0x1af44f942238cba) (w 0x8a2198c533022a 0x7d44af42238446 0x1d14393830b11a6 0x218424f8469048a)) (q (w 0xe3e43381ab036a 0x19b451e81810421 0x48c2c6853b0be2 0xa6424f8469127e) (w 0x6c433d88c510c2 0xe3c43385fd123e 0x1c7c33641239016 0xcc411e8243129e)))))) (q (q (q (w 0x4c409141b18a66 0x218c1c7822303ca 0x48e40582550496 0x272a111c1ef0445) (w 0x247c48b89c3118a 0x6d412a886714b2 0x202c09182230262 0xa4c5c38b888247)) (q (w 0x6c443181ef0446 0x48c2fd860510ca 0x48e405825510ce 0xa64111c9090421) (w 0x17f2198c80b0cf6 0xcc6198838f8262 0xcc40da81310aa9 0x202c12a812310ce))) (w 0x663 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,770094),(11,15532473782929555783687),(20,14430126215),(21,127558852821160),(23,16617053857904990317674203731435069449),(30,7416311777694326096017),(37,15384917846937680576523),(41,1450038),(49,614088687900872197106937569428),(51,16616688715103144019930474951534026758),(60,61662153550824910076674192),(61,1179791),(62,1504264404458922058),(67,130307833077937),(78,15034138710),(82,1085497818096500936),(83,127242468005662085500534803),(85,846764701413171340),(101,1558296054712582203),(108,1612413468148555814),(110,123623216985055448724144138),(111,2535600817311215543840439949131810),(138,1139543212648169648),(145,42041399438733696099724615697301921839),(146,76473598089725330551570598),(151,14631010459),(152,1753183),(155,53199119357155448965939336),(159,111834825621627466419028018),(194,80273610948643),(199,6641602578041531351174),(200,94018043199622),(201,16980582641),(202,124804368777350),(203,129207784521866),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(212,194621209362531),(216,76473524293741836056051798),(220,133605831139541),(221,136903493353653),(223,11275657350),(224,15436406918),(228,4722789871818260496410),(235,127008761233542),(236,2150183023526277184971203076702218),(248,2170465435547780508135207559380998),(249,13355924648406880313355),(250,1139539913509396685),(251,10994736881380184383498),(253,11544125578),(254,15704883371),(255,15704875146),(264,14362542103),(267,98968060395688),(273,15101247511),(290,127008761258150),(296,16175079569),(300,11289920813158069854226),(301,11289920815357093109778),(303,12081062034),(304,16241819827),(305,16443400371),(306,16241811602),(314,127243722429311588778786836),(317,1062978719844090060),(327,1135044011537080521),(342,2332724719933924086383570313297926),(346,9335137998015416770772),(362,1135043461982527668),(383,29922832695026112912244742),(384,1085496716772876433),(385,9187573052624927908041),(392,3468240117676453920793),(397,12027736550504451858438),(401,16913186902),(403,1139547611030405333),(408,42041399438735813011298120048337903663),(417,134704336044232),(418,98967925956662),(423,12175256455500821782538),(424,12175328519691929477130),(430,8929278094399113953484),(431,8892389116998885998797),(437,14429634631),(445,1139544861915447469),(455,28992782464),(461,10738204726),(463,123709286916241),(465,4722789854223926640666),(466,131956429430928),(471,1008923428546740368),(472,12987016787981905813536),(473,14020088512500852293692),(475,9335174029561348849864),(479,1094504467595583690),(482,12470404365078758055954),(483,12470512453119216607250),(484,12470512453668838203410),(487,118211795427475),(495,8966135553199758000274),(496,9335137998015349522633),(504,127008022642823),(518,968389381894381715),(520,9335169527061300281544),(526,14020088508102268911676),(533,1540279456911474743),(536,37782510941179011878092822),(537,12322848430735546228806),(538,1089990971021230278),(539,17833722122377505911554070),(552,1134992874514653275),(559,12618090910408166268950),(562,309519165554813896899885924399),(565,1558314196654506013),(583,157235464634394),(585,132506251952273),(588,194620672491619),(589,194621209395299),(590,157236270161952),(592,15705358563),(593,16242229475),(594,16242262243),(600,157236001693728),(601,871548477747684348347361656905),(602,11142306355111057031215),(610,1044962122311188519),(611,1121529913046376658),(616,316941969976585266140543533088),(618,1089991520709935306),(619,9298244509318241714379),(622,133605092409491),(624,891425031574052344718489354278),(632,557137699932560374883097731122),(635,1121529914053189863),(636,5111781311226231937892171847663784),(639,132506990731433),(640,139104596959411),(646,1139543212648112304),(652,1121528813870399656),(656,133605360902291),(657,15200693644017212915800),(659,1090000317138518221),(662,16175079636),(663,1085470876638642321),(664,13429788193594314162220),(670,139104933011617),(675,1094503917571096746),(676,309519165923766777377276010522),(677,9150666051479267508390),(678,9298240006267967209642),(690,8892398123648451748008),(691,9150670557278186635437),(699,1139547061408899277),(700,940873120095320660024565923891),(701,10551960978765352484889),(707,131955691233424),(708,136905574211810),(718,106696890622551815101317200),(719,38689574254271261716135983),(722,4722929496601049923644),(732,129206643695786),(734,76473708765689468830515373),(736,1135041812513841332),(739,517287686348098951613963343134660257087568),(741,132506252378272),(744,9298280541963685331113),(745,316949223900487379383126261798),(746,128646484713515),(755,1843233),(756,101716369547318),(761,2535600816102142132265419658395682),(766,28992077918),(773,14351864145614343323654),(774,2941243),(775,14499438098204019736582),(776,14647012050793696149510),(777,15680065752117033402379),(778,2312442300355490579888528234397714),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(782,3449143),(783,3481969),(784,4722803383716721328160),(785,3547451),(786,94909679945351480543248443),(787,14315123789751604543522),(789,14647165183078376472610),(790,3481873),(791,87964554371089),(792,14794739135668052885538),(794,3449113),(796,3416349),(797,3383583),(801,3514655),(802,4464634545523806421080),(803,14499591248083033849922),(804,3187043),(805,981843547941068854),(806,1135041812513849533),(808,120406859243667),(809,6678442016945235722380),(810,14942313105852063088706),(813,118211594469399),(816,576512432571539494),(818,3547439),(820,14351864159359312551942),(821,11326751249810657181730),(822,963869287847886934),(824,14430126103),(826,170977212579878),(829,3547447),(830,3121467),(831,2213875028714106208294),(835,116560246309013),(836,16712007833),(839,80273610948709),(840,12416606354),(841,2028448957264014187361744988487686),(842,1035926881885814886),(843,1089951383434608754),(844,1080944184179867760),(845,1135044011469906035),(846,15052993570294320398402),(847,14462706768234112671750),(849,9334899240155895947312),(851,2951834874648943869969),(853,15089733922307694616582),(854,3514703),(856,3187027),(858,702641815480746012),(860,4722911475605470642232),(861,139104932528309),(862,139104530301141),(863,3514711),(865,3383643),(866,132506990280809),(867,4722848418613416312911),(868,896308694488260742),(870,14942272563556993163270),(872,76171477310752275358351477),(874,139103992914077),(876,98967590600758),(877,1085495067504197648),(878,1121528814205984976),(879,1053922586415644778),(882,1414180314733232170),(883,4612231017210527285304),(885,1139544311555875029),(886,129207314391179),(889,492747810991224017340240771176099479879714),(892,2973999),(893,3481963),(894,2974031),(898,238047421874214),(900,1288077325875019802),(902,262474119626695491017844785186),(903,136905574195431),(904,1090000867430719627),(905,508960090381549647),(906,316950433453554850310979813432),(907,287236849347309189185243791398),(908,3449203),(909,139104529907893),(912,12322888963682485272655),(914,113652604392412726822567977),(916,16616688732438838669006218255830958086),(917,544983389170769937),(918,563003285842886688),(919,576509136654090295),(920,563003285842821152),(922,9150666051479267770566),(923,1950141655537868850),(925,103915124400182),(926,16712081577),(927,4722789854223926706202),(928,1288079525166710806),(929,360331405596819482),(930,133605831123122),(931,16979992749),(935,76473708761179823231574216),(936,2089335797133173826439968242941962),(952,684627416971264024),(969,13651113095330338922551),(970,16711614581),(985,1008921229120831632),(986,98416425255046),(988,80273610948662),(990,80273610948666),(991,133605831098514),(993,80273610948686),(995,14315123807345938333762),(997,981864992377716826),(999,1008886590141939808),(1000,1094503367010066636),(1001,1135030261869674529),(1003,1094498968963571890),(1005,1094498968963571858),(1007,1364623676401860634),(1009,111225898334040836526579789),(1011,1135006073687965820),(1013,1053965464549842987),(1014,2213875028714173358122),(1015,1040449725651321031),(1017,4169319985712596197393),(1019,66196141630987508627423274),(1020,648580472641036335),(1021,1878064824006098994),(1024,11437499272096421175334),(1025,13060772240176380764199),(1077,576512432504389670),(1114,133605361377478),(1115,1008885488952279089),(1116,123617129618052973334986786),(1117,127008760782983),(1118,1360120625725022250),(1119,1135039057694302232),(1120,2941231),(1121,9150621011627119288416),(1122,3449209),(1123,123151745507355),(1124,1094503917638443206),(1125,1035951066040360999),(1126,126458467762203),(1127,2892063),(1128,34155733495852521648029718),(1129,27717009502),(1130,5838848023),(1131,4722911482202540408888),(1132,38690238422652149052342320),(1133,9298276039463032750258),(1134,4722803383716452892704),(1135,3481959),(1136,38689869460746878073749542),(1137,1121528813870399654),(1138,132502963167313),(1139,166582320103450),(1140,3547423),(1141,238050575908890),(1142,11142297321521979711530),(1143,28723642462),(1144,2482463),(1145,174245343079428345645767602044337928880162),(1146,118210788794503),(1147,1288081176581857312),(1148,1360145915297792047),(1149,1135043461982617785),(1150,14020088512500382261301),(1151,118211527385238),(1152,1310815),(1153,6789163015433339715729),(1154,1139543212648366288),(1155,1139498677192310924),(1156,1843353),(1157,103914385932346),(1158,2028404385075001391856204877324298),(1159,3514721),(1160,3481935),(1161,139104933011682),(1162,14429085719),(1163,3416379),(1164,2580767),(1165,1134987379708313724),(1166,2028448957264014187371642338213922),(1167,28186771550),(1168,3481903),(1169,1414228693312036890),(1170,1292563883072208918),(1171,3449175),(1172,2810143),(1173,3383639),(1174,1292563883072307222),(1175,139104933011692),(1176,1117015867252219958),(1177,129207784546474),(1178,3416445),(1179,139104933011640),(1180,1666466566462398514),(1181,1008905284121591904),(1182,1139547611231699122),(1183,1094504467595583658),(1184,8966176093294126874824),(1185,2892111),(1186,3416411),(1187,4464359791307155259417),(1188,139104933011688),(1189,2744607),(1190,46),(1191,1139528366153859158),(1192,138555109933185),(1193,136355549806721),(1194,136354475286582),(1195,14351864157160289263626),(1196,111225898279992691517685777),(1197,13208386729564038815782),(1198,10469621787),(1200,16643981407),(1201,131951865233435),(1202,1085496717980573866),(1203,1117019166458519654),(1204,3468204084480583139350),(1205,1085494518957547689),(1206,9150670557827942449320),(1207,126454307012635),(1208,70375052673046),(1209,2028466291749516060052333485178886),(1210,14698102859),(1211,1135030266030686301),(1212,129206173802669),(1213,1135039063399211180),(1214,94905289007684416478355482),(1215,136351858401432),(1216,3468379729814993911840),(1217,6494024117452704669832),(1218,132502963200105),(1219,986406530189934742),(1220,1035947767102824487),(1221,13577312604388730871887),(1222,1400683263504826418),(1223,139104530112700),(1225,64079857652130375701569672),(1226,3416435),(1227,35063091961344752762634262),(1228,1360145915297783846),(1229,13651153631026661179442),(1231,136347495784491),(1232,11585073224686030372890),(1233,13208332681418425950255),(1234,1089970077414260850),(1235,8892393616199057277072),(1236,129207784038539),(1237,1139543212648317098),(1238,1666466560019808306),(1239,1835103),(1240,16980476021),(1241,139104597450987),(1243,98967590600762),(1244,16980082805),(1245,32644945066126123295170586),(1246,16980476085),(1247,11585073225236054728730),(1248,13355929156954310008879),(1249,3416427),(1250,163354646046384696539016463816118745096239),(1251,6235720152578331345032),(1252,9298244509318241714380),(1254,9298276039463032791218),(1256,1135040155125456974),(1257,139104932765884),(1258,7416487435123968778406),(1259,13208337187767973437478),(1260,9298244509318241452204),(1261,1094495120404332698),(1262,3449191),(1263,1094503917571063974),(1264,9150670557827942711496),(1265,986406529518493846),(1266,1135044011537268948),(1267,1094503917638443174),(1268,131947905556497),(1269,16711614569),(1270,4125806661722910743014263376384913609589063714),(1271,126458267320520),(1272,6383294111765882896523),(1273,132506252378321),(1274,1085495068646342832),(1275,3514715),(1276,133605361377430),(1277,129207314784410),(1278,133605361361050),(1279,1013398437247467658),(1280,16712106153),(1282,9298244509314483322985),(1283,4722803383716721393696),(1284,12685041810),(1285,1094504467595583665),(1286,563003285842837578),(1287,16711360617),(1288,127007620407462),(1289,1099011915513651410),(1290,1292566082363932698),(1291,128657559011532),(1293,224308023312483),(1294,136901614207111),(1295,118211594092690),(1296,132506990739625),(1297,1139547611231781052),(1298,1121528813870252208),(1299,1843357),(1300,16979828853),(1301,1843385),(1302,1135033558256771143),(1303,1121529914053157077),(1304,10551960980964577091606),(1305,7933050323380293140618),(1306,702645114417455128),(1307,1089998118048161993),(1308,1035891143395270710),(1309,69290938346567771454956415572857290778),(1310,103365435777184),(1311,6937420966373282454330931436748870),(1312,129758144512172),(1313,576512431497625622),(1314,1950088878576943126),(1315,1094498967956816050),(1316,139104396075189),(1317,1008885488952279121),(1318,1121528814205984944),(1319,14430126151),(1320,871548477747684348346489184288),(1321,111610900471954),(1322,127008023060630),(1323,4722789871266356789270),(1324,27918336094),(1325,1896078671618916402),(1326,4612231017210527318076),(1327,4722929496601989464156),(1328,11544125595),(1329,55616491349509745386070151),(1330,15200693646216236204092),(1331,15101173963),(1332,16980476061),(1333,28455207006),(1334,9150675058121249792105),(1335,85768014348315),(1336,13466573562360965169186),(1337,13208990287230585815110),(1339,4722789852024635015190),(1340,15906644173),(1341,16712097973),(1342,4612194984016132948048),(1343,1121530463204958380),(1344,1116991675178483832),(1345,16980476065),(1346,132506722107561),(1347,4722789853673566847002),(1348,104576031423286146071388186),(1349,549957784193497929607120731413282958934050),(1350,916177787583101432530488442964),(1351,13355924648408021327914),(1352,9335146994218279608473),(1353,1085484072456257681),(1354,16712106209),(1355,59822521789457141373682874577469112358),(1356,129758143275051),(1357,10470252679),(1358,13355929156955920621615),(1359,134704604553366),(1360,9150666051479267770541),(1361,136904701657257),(1362,124806650757288),(1363,1044962122311319752),(1364,129207314825421),(1365,1396163716999209010),(1366,1116961434917298230),(1367,1843389),(1368,12081062027),(1369,113643749955257346237980728),(1370,1044962122311016615),(1371,14698102867),(1372,120410617815245),(1373,9298276039463033012434),(1374,1139547611231772903),(1375,1704031),(1376,14430027799),(1377,8892398125847945208020),(1378,2028466291749552967052931537059858),(1379,127008761233547),(1380,1666466567536140370),(1381,117657945194519),(1382,6789217058629136621704),(1383,1121528814004502732),(1384,127008761233555),(1385,1117024664621293736),(1386,9298280542513911201996),(1387,9298212923638247186507),(1388,15100805201),(1389,9187577554025263235241),(1390,1135044011537342665),(1392,7932928706946014584967),(1393,16712007841),(1394,136905372786849),(1395,133605361377415),(1396,123154966257689),(1397,1139539912569716924),(1398,1121514518809747640),(1399,14698496027),(1400,139103993176252),(1401,170161290407195015609613930756355599433762),(1402,131947905556534),(1403,14429634643),(1404,1139547061408858324),(1405,64080005226082965445083276),(1406,129758144315435),(1407,139104932765880),(1408,85765866831899),(1409,136903225057464),(1410,70375052623894),(1411,139104395829405),(1412,76171477315286115515269330),(1413,7627077366491404415415201427030088),(1414,851274898848587915),(1415,9298240006267967250602),(1416,4929066279031579845472555744329754),(1417,16711999657),(1418,11437499272096421175318),(1419,576512434652135494),(1420,8338838141910135947288),(1421,1139543212648169617),(1422,1085496717980950733),(1423,10201325592),(1424,132506990485703),(1425,810742502202212376),(1426,1053941280395296874),(1427,810742502403670154),(1428,98967590600782),(1429,126449072070695),(1430,54408008319304680359378960),(1431,8597011493599558443158),(1432,136905372401833),(1433,139104395829436),(1434,1139543211104600252),(1435,132506990485680),(1436,1085494518957547718),(1437,1085494518957662409),(1438,9335174027362258354361),(1439,119857236893723),(1440,10552519480648845975584),(1441,569498360720669407237810544672),(1442,3039519),(1443,4746623636263194528108324619411488),(1444,1008926170479853643),(1445,1630433370859986986),(1446,1094495120404390089),(1447,133605361377434),(1448,233104854622302),(1449,1396163716999208998),(1451,10551960980966120595481),(1452,968389380619190406),(1454,14905496164052754554914),(1456,11142887389281170882607),(1457,109412398870107956040917039),(1458,118211594313875),(1459,122408351372412926619615298),(1460,123315045737123898500644930),(1462,108203325476538538166509615),(1463,2028404386284037923464322595741730),(1465,1914089222441812010),(1467,1121530463808970936),(1468,4612194984015730294826),(1469,1085497267669303441),(1470,1085496717511073962),(1475,1013427569674379291),(1476,3468258134273449738262),(1479,139104933011644),(1484,11437526291494759424041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2208675 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6042fb85af0b95 0x84433a829887bb 0x11a616483dd1016 0xc2c33684e51509) (w 0x14fc2d785b113e6 0x21842fc85f70a82 0x18144328469036a 0x48c16482b90662)) (q (w 0x202c12a886710d2 0xa9c484877c8247 0xcc60988b048573 0x202c41182b90245) (w 0x21a404e83230fe2 0x11a611182968247 0xb0426fc6810c3a 0x4c427845559016))) (q (q (w 0x218c0d888650c0a 0x202c15c855503de 0xe3e33d838e89e3 0xe3e1c784691015) (w 0x202c5c38211086d 0x6c41ee886303de 0xb241c7860510ca 0x202c41182b909e2)) (q (w 0x21a404e83230fe2 0x6d454541b18246 0x79c5cc82950c2e 0x38406d81ef03da) (w 0x29dc54389950cf6 0x26fa1c7ca590bfa 0x202c4338b8709be 0x17d424a89ac87bb)))) (q (q (q (w 0x7bc43185331356 0x245c4ca82c703ca 0x10dc3398468886f 0x181443283dd0592) (w 0x20e45c38131071e 0x21a440587c510be 0x24321c7c7f110ce 0x2a1c19881ed03ce)) (q (w 0x4c43e2885f1072 0xe3c15c88688663 0x202c41181230362 0x2e3a091c09d0646) (w 0xc8c49b82b1129e 0x5840ab41b18246 0x29dc33c89010c86 0x9544848211162a))) (q (q (w 0x1cfa0abcb871016 0x2e1c40582550262 0x1df415183308573 0x55c15c826f1212) (w 0x55e5c3880b04aa 0x190c484821102bd 0x2e1c40589bf0d0a 0x57a15cc1570bf6)) (q (w 0x27b2198c6790c86 0xb3c4ca892111f2 0x1e7c31e8641046a 0x60c0bd81590eb2) (w 0x12343e2885f02c2 0xa6c13782a3036a 0x1df41088331162a 0x55c2fd82b91212))))) (q (q (q (q (w 0x21942e285df170e 0x219c40582550326 0x1fc441181230362 0x89204ec09d0646) (w 0x48451d412391e2 0x55e0908923089e 0x6c632386c10859 0x15bc2b88543159d)) (q (w 0xc8e1d08a928573 0x7bc16043318572 0x49629c8124871f 0x15c21eeca710a61) (w 0x2221d3c4e5074e 0x13cc18540318062 0x10b658184888113 0x123221bc3491381))) (q (q (w 0x1f7c47c417f82fe 0x1cc0a9446983de 0x13c62cb87b089bf 0x49a298c30d0991) (w 0x8a2093c6110c6e 0x101a2aac15d11e2 0x1c222d3c2f905fa 0x5422e5c0e5125a)) (q (w 0x113c2f6415180a2 0x18a618989a28c23 0x85610d82151499 0x10231bc7950afd) (w 0xe243b2433d867a 0x220a323c9e90eae 0x113c2d2464f8c02 0x19b61fd82108b4b)))) (q (q (q (w 0x1982360c00b164d 0x26e42bf4661836a 0xc2c27a8b288dd3 0x1dac227875a8e03) (w 0x1a1e1fb86868e07 0x116622e84590d39 0x177222ec24b0e7d 0x794114470789c6)) (q (w 0x1c7e039814e8e13 0x2cb2391c03b0125 0x85a3acc007001a 0x14099477d84fa) (w 0x48440247958006 0x1f7e03a814a8f8b 0x52a3f8c2e70e3d 0x31c080480b8192))) (q (q (w 0x31c172814c90bb 0x4ac09487c285cb 0x21864cf88a490bf 0x412073c63301cd) (w 0x19d414d4633818e 0x219612a873e8ceb 0x402434cb491101 0xe1c25949018076)) (q (w 0x10ec15684388967 0x10ee0da89d6855b 0x2436428851f10a5 0x2c003800d0d69) (w 0x1c00686988d6b 0x20fc48e49238016 0x276248ec7d9111e 0x21ca4a7c56d0436)))))) (q (q (q (q (q (w 0xc2a4afc8a7089e 0xe0c04b49919266 0x26762d685d8812f 0x1b921dcc3b90d25) (w 0xce408446e583de 0x83610686c0933f 0x59c3cc49a383ba 0x26d60da895a935b)) (q (w 0x22924dcc2e10b79 0x270645388a10326 0x2a9247bc8f71059 0xb7455249cb847a) (w 0x275e27589cf85c2 0x27a60b3816d0e95 0xf7a501c1bf0a95 0x4444be43df842e))) (q (q (w 0x20cc45987af12fb 0x29c60b687549433 0x29d630486031159 0x2a1641781ef1141) (w 0x2a4e0d281a70491 0x20ba33fc1ef0cfd 0x8d43ab47f98ff2 0x4442474acf90a6)) (q (w 0x2c06580880495bf 0x1d2a582c1650f45 0x258c11a87550222 0x2cb60d584c8964f) (w 0x10c247bc8f710e5 0x2a941ef4b4982da 0x1c3e543df801a 0x1db25aac00d0016)))) (q (q (q (w 0x13fa5adc16b02ce 0x4844194b5f8a66 0x84c1df4b6b90f2 0x91c4914b718a8e) (w 0x5ac3a44b758476 0x8d41134b7f82da 0x17ba5c0c8750eb6 0xbda486c859121a)) (q (w 0x26925c1c1770476 0xb6c5aa4b8585b6 0x85c49e4b8785be 0x26e60d389b89717) (w 0x23725c6c5331481 0xb7c5c14b918712 0x20d4090887a9707 0x2c3616f8b0c9727))) (q (q (w 0x1d9a50cca191149 0x229a5cac8550716 0x63a5cbc83503de 0xdea0c7c00b000e) (w 0x133c35c437b85c2 0x2a7e54f85be9733 0x27625cdc1770299 0x68c1218b9d89ce)) (q (w 0x5cc58682f6973f 0x1e6408988249743 0x2e9628e85169747 0x8925d3c51f14bd) (w 0x61c5ae48e791ce 0x2dd61208b7496bb 0x26e2238c4710e41 0x18043f147218326))))) (q (q (q (q (w 0x26e62338a508fc7 0x16f2259c6070965 0x11cc4c045bd834e 0x26060c58b6e88e7) (w 0xf72528c1710919 0x119c46843dd8956 0x1ca60c5872891a3 0x25c22d2c6030b49)) (q (w 0x11b458b4b6f88ea 0x171e30385c6962f 0x26e20abc46302ad 0x119c25949b98c0e) (w 0x12ce301861088cf 0x2362308c46d1511 0x8fc19848d98c02 0xcc623185a4847f))) (q (q (w 0x55a156c46d0559 0xc1c1d741578c06 0x84e10986c0875f 0x1222231c51f1101) (w 0x11b62fb85bf0b0e 0x11a22d2c0d71461 0x8d43b1446985a6 0x1d2a544c1ef150a)) (q (w 0x58c3d8474b82d2 0x2eae0b187aa9753 0x28c25d6c2db1275 0xb6c17b4baf82c6) (w 0x28d40b1874a9763 0x28d61c684708e97 0x15322d3c5a71071 0x106c41348398436)))) (q (q (q (w 0x13e44b648239046 0x27a4582875c89f3 0xe661cc865493d3 0x1e8a582cbab0f11) (w 0xc345604bab82c6 0xe4e1c983989583 0xb0a1ccc3d70881 0x228a5d9c2d30222)) (q (w 0x25f63d6883112fa 0xbda411c8231065 0x6442a64bb58482 0x2ee61c48470976f) (w 0x2eee06181710201 0x5225dec3cd0b1d 0x1d3c1854bbf82e2 0x26ac10785bc8e9f))) (q (q (w 0x83c5c645bd971a 0x9f42804bc19356 0x2dc05c85928a03 0xee61e083b89787) (w 0xf0623784751091 0x1f0a237c47510a5 0x11d442c47c388ea 0x2ef62d78bbc978b)) (q (w 0x11025e3c3cd081d 0x11d442a4bc986aa 0x2f3623a88509797 0xc925e7c28f0759) (w 0x11a44104337866e 0x11d44ae879d159e 0x2082234cbc5179a 0x2f2450b4bd188ea))))))) (q (q (q (q (q (q (w 0x2f4e23a87569793 0x2f5650b83590881 0x285a23ac4751011 0x11a44a64ab99572) (w 0xe7c4f985df02f6 0x26bc0988ab90796 0xb244ca86e888d3 0x8d447c87ed0cba)) (q (w 0x11d412a8bd303de 0x12342348bc5129a 0xe7c1da8bcd1796 0x2ae41e589f308de) (w 0x2f4455f89af0262 0x2f5405887c288d3 0xa420786e98886 0x26bc1ce89f30796))) (q (q (w 0x2aa437447c38262 0x1ba60988029081e 0xdb453c8afd0fed 0x60458f47ed935e) (w 0x2aa623a89af054e 0xc2c38e873711fd 0x165c12a87ed1336 0x2f2c4b08aa917a2)) (q (w 0xf2c1da848d08ea 0x2afc09884690dd2 0x16c4ff4737935e 0xdb453c89fb0a2e) (w 0xf2c1cf8737179e 0x12343e186e907b2 0x11a455f8131135e 0x63438647378bbe)))) (q (q (q (w 0x8dc25484cf0b36 0x15642bf8581039a 0x19cc30f89950abe 0x23fc0688b150cee) (w 0x2be42088aa90a3a 0x13f41c185fb12c2 0xe7c5e98131091a 0x2f2c23a8255135e)) (q (w 0x29e44d887ec846f 0x16544c64411935e 0x3442eb829d162a 0xc2c47f833b1606) (w 0x2f2c12a82370822 0xed43e1846f08ea 0x1cdc5e286e90796 0x2f440988469157e))) (q (q (w 0x2ae455f42378782 0xa5a19dc23707ae 0x1bfc04e867b0cda 0xcee19d81308823) (w 0xcec11b83d70dd1 0x1b02098c3c10262 0x8c2644237847a 0xf0618487d08677)) (q (w 0x11a60ca819f176d 0x3d407b80c1005d 0x130c0e885d0805f 0x102a060c51909c6) (w 0x2bc066446f866a 0xa3e1478a3288eb 0x146630285ff1159 0x166e01280210825))))) (q (q (q (q (w 0x17ee2ff86011155 0x19b609881210871 0x1ba65bf8ae90f01 0x1176098845d1621) (w 0x21aa386c5ad0e1d 0x117239bc131036a 0x1a4208bc2d3022e 0x245c0ab445d8166)) (q (w 0x146628c88b282af 0x10da231c4631105 0xe2443a47c38a3e 0x127443647d19092) (w 0x21ae18f88f48fdb 0x164a469c13111a5 0x23d620787bf0166 0x2586098892502b1))) (q (q (w 0x263606180e90205 0x214a4d7c919058d 0x22824d8c8570c0a 0x215a4ffc8a50c0a) (w 0x2a02554c84b0c0e 0x220255cc93b0c0e 0x4c0f788610c0e 0x181c43640138262)) (q (w 0x8f42b94abf90f2 0x227430288988ae7 0x18141c6876895f3 0x15ce2a0857295fb) (w 0x1462581cadb0941 0x11ac3ce45198bf6 0x1d840da8752963f 0x13461c584d096ff)))) (q (q (q (w 0x2e725b2cb65143d 0x4c42684b9d8346 0x212c301885889a3 0x118e2318888976f) (w 0x65a268c16d09a1 0x6d440b4bc5892a 0x193c4444bcb9132 0x5ac3bb464f94ea)) (q (w 0x2f3607d814894eb 0x2496098892502b9 0x8da0e4c1310391 0x2a945c542378486) (w 0x27464e888569717 0xece161867d0765 0x5720acc13102b1 0x4c4200415d8262))) (q (q (w 0x121e09884868803 0x56a241c1310905 0x4c40af415b8262 0x10e6098843882bf) (w 0x1202242c1310909 0x4c420244818262 0x101e0988406880b 0x10f2201c1310805)) (q (w 0x4c41be443d8262 0xdfe098837e86fb 0x25c21c0c1310701 0x4c44b4467d8262) (w 0x25c60988a0692d3 0x28c2373c1310dcd 0x4c453b4a078262 0x235e09888d69463)))))) (q (q (q (q (q (w 0x247a2fec1310bf9 0x4c452c491f8262 0x23be09888ee94b3 0x2a1a535c13114d5) (w 0x4c451f4a778262 0x290e0988a42947f 0x2372219c1310865 0x4c453e48dd8262)) (q (w 0x238609888e094fb 0x1912310c1310c41 0x4c42bd46458262 0x297e0988a5e8af7) (w 0x2d0a543c1311681 0x4c452e4b418262 0x1cfe098873e94bb 0x2d5a588c1311621))) (q (q (w 0x4c45a84b438262 0x2d1e0988b4696a3 0x167a5abc13116f1 0x4c446c459f8262) (w 0x28ee0988a3a91b3 0x2e22479c13111e5 0x4c42e34b798262 0x198609886608b8f)) (q (w 0x23aa1d1c1310745 0x4c418848eb8262 0x219609888648623 0x239a47bc13111ed) (w 0x4c45cc48e78262 0x2e660988ba69713 0x2eba2aac1310aa9 0x4c42d24ba78262)))) (q (q (q (w 0x1ae609886b88b4b 0x2e422d3c1310b4d 0x4c452b4b918262 0x22a40c988b08263) (w 0x25a252bc6090c06 0xaac0dd4baf836a 0xdf429b8a988377 0x245c488897d058a)) (q (w 0x4440ad863d0c82 0x20c44d282d302ca 0x1eb439e81bb0ffe 0xea43b3838310aa) (w 0x22c42448a2713e6 0x1afc202497d8326 0xddc02885169533 0x2d04402405186ae))) (q (q (w 0x2f460da86749683 0x2a5215cc23d0571 0x25f64be852d0b56 0x124254ac5370941) (w 0x2f5e17a8bd38ad2 0x1904595891106f9 0xd040f2815d0aaa 0x27bc22085130422)) (q (w 0xfcc1c18563142e 0x60429684890612 0x17745eb82f702c2 0x64c5578add0bb6) (w 0x25f42ba84a3129a 0x2c7a515ca2b0e0e 0x211c42c8849077a 0x245c4df880c908f))))) (q (q (q (q (w 0x1dfc2d282d30c7a 0x2cfc0c987a110f6 0x5840bd818112fa 0x1d0453745a59456) (w 0x2b24260415982b2 0x249c203830d0e1e 0x56431e863f132a 0x6041fd84e30422)) (q (w 0x25f41de816102f6 0xc4c23587a68e83 0xef41fd8847145a 0x18fc4a28927080e) (w 0xef43a081590c7a 0x5ec4be8a2b0326 0x1694412415982c2 0x8440ac45a59456))) (q (q (w 0x5660c083fb0b4a 0xbcc2ed83f30a59 0x2b7457283248b4b 0x15d40c980290816) (w 0x16940ac809d12fa 0xc96560837e82b3 0x1a722d2c8cf0909 0xc2a211c4230852)) (q (w 0x103c22283cb06de 0x127408680d110ee 0xd0a1b7c15b02ba 0xd0e2ee85db09de) (w 0x10a61c2844d0909 0x56a3a0c94b06fd 0x34c30c48478222 0x2da4023861881a7)))) (q (q (q (w 0x572467c48506fa 0x28c34941238246 0x1b410f4a2b87d2 0x1b7410c8a24945b) (w 0x1b7629b8a4c8433 0x106c24088d30da5 0x271c4d24a6f8c0e 0x51616f82db028a)) (q (w 0x24c5c182411349 0x271e07c80fb018e 0x9044d282db02a5 0x2b063c589c70476) (w 0x24c01d80fd1741 0x1e2c03580551582 0xaa44d24ac18ece 0x2b76120810b1593))) (q (q (w 0x2b964e380930476 0x1eb40a0807315b9 0x2b261578ac88283 0x2b94039814105ee) (w 0x1a5c010801b028a 0x1d9c3c580b11582 0xec085401b8f5a 0xbdc16d8147134a)) (q (w 0x26920a0c0731592 0x504120808f159a 0x5063d680731592 0xb6c4d282410e45) (w 0x5044e3814905be 0x1bec3e141418f5a 0x11145a888a310ee 0x25ec3ff88550a2e)))))))) (q (q (q (q (q (q (q (w 0xc8c02b80591152 0x42c05480c90d2e 0x15e45880210136 0x57c0a2c64311dd) (w 0x110c43b81210e47 0x15c0268697016a 0x2694458803b0c06 0xbdc41882db05c6)) (q (w 0x136564802101a2 0x9044d280c70ca5 0x2e0a026c04d0116 0x13403982df179a) (w 0x1d9c3d6801b0282 0x5ac0b681670f16 0xb7c0a7401b82c2 0x240c4d2404d80e6))) (q (q (w 0x15e0268ac9018e 0x4040a4803b1709 0x15e0268ac900ae 0x31c0a38bb51349) (w 0x2ec44d2408b9592 0x22c080803b011e 0x1360268ac900ae 0x5b40b387670f5a)) (q (w 0x174a02bc01b02c2 0x226c5368313036a 0x219c42a84c90836 0x166c01280230ffe) (w 0x26c02a8ad30d2e 0xa7407f80c30126 0x26a011c8af1152 0x3fc06480230646)))) (q (q (q (w 0xacc457860702a6 0x8ec03982df1706 0x2692011c8190346 0x2b2416d81431202) (w 0x90431989a4804b 0x8c564802505ee 0x5b40b387670f5a 0x6e02b801b02c2)) (q (w 0x6e00d816b0f15 0x2212011c10d02bd 0xa6200dc01b0bce 0x260411340259302) (w 0x22e26c8af280af 0x29da0a0c1a509f5 0x250c1bf44fb83de 0x8922e9c389090e))) (q (q (w 0x295c4574633846a 0x81c30d46538c0e 0x1d9e29985f88d2f 0x172e12a81110b95) (w 0xe741af84e70e9d 0xad21afc3050612 0x9fc2fb42b58112 0x1a9e1c686a68e9f)) (q (w 0x1c5a3a0c74102b9 0xb1238bc1b504aa 0xdf2102c20b040a 0x95414d420b9296) (w 0x1ffe06b87408f87 0x13124a1c4970e2d 0x252c24744c5861a 0xd04086894b86fa))))) (q (q (q (q (w 0x2a9a4d2c4410886 0xc4c3ff49c789c6 0x295e12a83108fff 0x2444244838306f9) (w 0x29b61a4815b0c82 0x2d8441586611009 0x14441b6827a9583 0x26ac10785f895bb)) (q (w 0xcd426049ab8a82 0x115408b4aa7954e 0x2b963008858822f 0x101a22ac4551475) (w 0x1fec52c4af38d7e 0x6240c6850a8ff7 0x13461a484d0963f 0x26a5b0c4e70ae1))) (q (q (w 0x26725c2c0750742 0x1bec535499d8556 0x18044698a649763 0x60c2464a658a3e) (w 0x2f362db85f6976b 0x23ba0bac1750919 0xdf25ebc37d0d5a 0xcd45234bd98682)) (q (w 0x10f2523c8c9093e 0x2b7c3cb4bdb8692 0x29aa5eec16102f6 0x2a243fc4bdf9242) (w 0x56a5f0c2270452 0x4445f1c8ef0c86 0x105c20c869c97cb 0xc4c54c88ee8833)))) (q (q (q (w 0x2f9e2cb8a5e9533 0xe461c883970f8d 0x24721cbcad91105 0x184c197842506c2) (w 0xb3c042872901ee 0x19c5bc81230c6a 0x6b44c0863f0c82 0x6cc503824d04a6)) (q (w 0xa9c06a894712c2 0x205c3fe882f12c6 0x1eac44787d9107e 0x1104529844280cf) (w 0x58403388aa810b 0x1e240c1876502f6 0x19e44183970302 0x142a1cbc36507b9))) (q (q (w 0x48441744259762 0x95453b461390ea 0x247648c8bb28ffb 0x57a529c2551686) (w 0x24665d981111232 0x144a53bc9090f15 0x16f256cc5f9041e 0xdbc2fc45bd8946)) (q (w 0xe3c47982c91162 0x8a40d58293048a 0x23a4311889b10ce 0x17f439b80e50cca) (w 0x1f74448884116de 0x13f425281ef0036 0x14741a6850886df 0x6b40d985f90e52)))))) (q (q (q (q (q (w 0xb1c11482c9059e 0x245c4e18921058a 0x4440ad863d0c82 0x22444208a270f5a) (w 0x194c44281ef0036 0x226e40c894d06de 0x17fc454897d115d 0x226c4584bb18c02)) (q (w 0xdbc32988851762 0x10b21b7c94d1032 0xeb2216c48d05e6 0x1224177818315e2) (w 0x1814457842d091a 0x2abc2fc489b9152 0x190c477889b0a66 0x289c3d6811102b6))) (q (q (w 0x226e1b788a30036 0x104c1858ac9133d 0x1eb41e586d502e6 0x43408889fb081e) (w 0x219c24e815b10ee 0x35407288e90f16 0x194c5b785fd01a2 0x206400d889b110a)) (q (w 0x233a1b7c36f1146 0x2e541bf84870656 0x4443d68173009a 0x1ab43c5815b021a) (w 0x36c07086d311d2 0x17f447780d101aa 0x21043018b6f11a6 0x206400d87dd1122)))) (q (q (q (w 0x29da026c36f1162 0x22145d88b6f01aa 0x6c1b788b1009a 0x6e41888551032) (w 0xf2026c0b10ca1 0x774482403d82e2 0x13b419f4115822a 0xd601a80948657)) (q (w 0x216204ac17d0135 0x1e121b7c88900fa 0x100a276c87f02d6 0x194648f8927156e) (w 0x264a329c3f307c5 0x194c2ed46d583c2 0x191c52588828ca7 0x20d442387b08c8f))) (q (q (w 0x35e06b815c8f17 0x13420a2c1450939 0x1ba44b444d1889e 0x181c41347ad916e) (w 0x2eda009c8610026 0xdfa3eecaa90326 0x2474503438d871a 0x1db406b879e9033)) (q (w 0x248c3028a8081af 0x20c657288528f3f 0x210654085ff0fcd 0x574565884701ad) (w 0x214e08888e681af 0x27d242ac5ff10ad 0x106c24140898112 0x21de1e5844290cf))))) (q (q (q (q (w 0x22162d783d10b1d 0x224612082af05ed 0x224244dc5a90b15 0x5a43ff489182fa) (w 0x20c6418890c8fff 0x28aa451c6011731 0xbf41dc48a985fa 0xa3e1b6828e85fb)) (q (w 0x2e22017c16f005d 0x18242e9416f8c0a 0x174e2ff8be68773 0x1a457c6091721) (w 0x102a458c2af0552 0x1be411448cf8b06 0x2bf403349058a12 0x1ebc088883280cf))) (q (q (w 0x1d92486c9630c0a 0x155248ec7690c0a 0x150c2b7496383ca 0x1dac2ff8768933f) (w 0x1c6e16e871a93eb 0x28ae41985ff1069 0x1d6c43a8a3510e1 0x18143d5485b90b6)) (q (w 0x18144194a358f5e 0x18043d54a4b905e 0x11742c74a778f62 0x2d6c5d587809553) (w 0x2b2e28082169593 0x2b742b789a30ad5 0x20324d1c9330a6a 0x28c2572c77f01aa)))) (q (q (q (w 0x1e0444382a701aa 0x4bc027815295fb 0x5f4020412f8266 0x2082083c107020a) (w 0x2f6a5c4c8490242 0x2bf44074b918242 0x2ac655881fa95fb 0x2a1e5438ba302b5)) (q (w 0x4ca5cac0d50aa9 0x2b5c43d4b9980aa 0x2b5c301886895af 0x290a434c64f0fba) (w 0x2eae407878101aa 0x21644568ad706dd 0x1d5c0b6873086df 0xe2c3104ad79092))) (q (q (w 0x4844364bb182da 0x2f5e1a48bd69767 0x14fc19183350755 0x24ba5edc56d0ae2) (w 0xdf25f3cb8f0436 0x2fa628286fd8dfa 0x24925ddc0e91775 0x113c42c492581aa)) (q (w 0x11ae1da846a97d7 0x2122097c12f0299 0xc4c2004beb97d6 0x1444109851a97db) (w 0x146e0da894c8427 0x20ba30ac8290c29 0x2a8c1094bef8712 0x16b42c44213893e))))))) (q (q (q (q (q (q (w 0x2c40ca859297e3 0xd6420784430f6a 0x1ed61cc83d70052 0x2da25f9c5ab0615) (w 0x120e2418487070e 0x1c525fac033026d 0x15c42b784cd0a3a 0x12d625a837e8e2b)) (q (w 0xdf25fbc2a905ed 0xa040814bf98692 0x4843cc4bfb8212 0x2cfc5d141138226) (w 0x2ff62d48a009747 0x2d825ffc1ef0745 0xc341bf4c018486 0x14cc35e82b49807))) (q (q (w 0x1f163e2880c856b 0x29da602c2351155 0xa0c3a74c0782b2 0xd841b485048e9f) (w 0x73c0e384b886c3 0x141629d8ad8838f 0x289652683731449 0x24dc5fe827f1715)) (q (w 0x127c5e14ad9971e 0xf345ac87449787 0x268e58e89a296b3 0x20aa4e5cb9f1395) (w 0x20525fec82d092e 0x106c46e4a399472 0x196632c81f69813 0x1a4a56ccbe715b1)))) (q (q (q (w 0xeec5478045062e 0xe041b083290786 0x2fe436384970c22 0x29ac37d89110692) (w 0x26d218bc8ef13ee 0x26041d14329899e 0x78419e43618e7e 0x181c30189c0867b)) (q (w 0x115c21087128777 0x18461da899a8787 0x1b4c24085530ba5 0xb443cc469391a6) (w 0x154c2f5826f0c36 0x154e0e787910f4a 0x17ac2af826f0d2d 0x17cc1348a8a8d2f))) (q (q (w 0x154c34b851f0a56 0x73c26c8b6916ce 0x1e443d286450b9a 0x1c2c22b85970f36) (w 0x1c6446987330e4e 0x1e5a0e7c605123e 0x1a5c29584d99172 0x109c23c8b690e4a)) (q (w 0x1c2c3938733039e 0x1e6c3c887a511a6 0x13620e7c5970c0a 0x1e443d2879905a2) (w 0x154e37387ae89b3 0x266c14b809f0789 0x81c30d826b0f2e 0x2a3424c8a6511b2))))) (q (q (q (q (w 0x17f448f867b0e32 0x1c9c2e78ab309b6 0x1f1c37086b111a6 0x109c23c8b6916ce) (w 0x116c0e785530836 0x1e443d2845108ae 0x165c2ef86050f36 0x2a2a0e7c7a30f5e)) (q (w 0x2acc26d85f304d6 0x14ac2cb86050b9e 0x14a434e865509b2 0x247c52e85d30e32) (w 0x18143cd87910f4a 0x234c39385971146 0x1ebc3028421084e 0x148a228c1cf0f46))) (q (q (w 0x73c22888d30d26 0x1ebc2cb86050f46 0x572228c909039f 0x190c0b084d981aa) (w 0x1db4246860511de 0x1e5c0e787af08a2 0x114641c8512839f 0x189c32487370351)) (q (w 0x2d8c47c822f0466 0x275c53f44db83de 0x79412289908a47 0x233c59d45298356) (w 0xc0c4e4830b066a 0x28bc38789490616 0x238a181c4e3144a 0x130a295c18f154a)))) (q (q (q (w 0x2aa42ed4553956a 0x174e1e685ab081e 0x11bc4f745f38616 0x16341ed8a0888df) (w 0x19165c785a91136 0x1a4e16d82df0019 0x1a5e20584bf11e9 0x24920bcc1790919)) (q (w 0xfb407a46c7854e 0xa9c496402f805e 0x56a07ac0d50af6 0x15c42943ed82ca) (w 0x15e42386411242 0x1f21e4c3eb0791 0x27c21e457b92ea 0x23bc4fb811b1486))) (q (q (w 0x8642718aa6887b 0x34e06984228433 0x17f2211c12102bd 0xf5c31246e78e0a) (w 0x6a387c5950c4b 0x1c3c00d46258c4a 0x1dec56f876c8e1f 0x23a42468a2702c2)) (q (w 0x1e343c785ff0bfa 0xf3423747258eee 0x123241cc4890a5a 0x1c9639288b982b2) (w 0xa45ea804d0ee1 0x97a026c3cb081e 0xf34280840f0166 0x132467c52d177a)))))) (q (q (q (q (q (w 0x136244852d073a 0x29b43c385331505 0x12340b08a270226 0x1c94026877f0ef6) (w 0x44e1f18a1e809b 0x572235c46b0efd 0x22d42354325864a 0x18f418689450816)) (q (w 0x1e3c088848f0e86 0x289c29e81610eda 0xe0c3bd8777091a 0x111454d80ec88d7) (w 0x104c2058435016a 0x1d0c4a5830d0682 0x60c3b685870222 0x1dec2468a2702c2))) (q (q (w 0x1ddc2358383009a 0x584192446b8912 0x23bc47486ad091a 0x11ac3c686050bfa) (w 0x1343c4877b0706 0x1e343028be2891f 0x1db4088816108d6 0x123c3bb849102f6)) (q (w 0x6a026c04d0f12 0x11343e3446b93be 0xe14240444b8896 0x7bc479444d889a) (w 0x1840f288f2891f 0x1e0c247878706b2 0x247a1acc76f0ef2 0xd644d4849514b6)))) (q (q (q (w 0x1e3c301848f0f0e 0x6c1da8255120e 0x4ac07689f9081e 0x1dbc001800900d6) (w 0x1dcc3ba87830ef2 0x166c03f43598eee 0xdf417680968a7b 0x112405483410292)) (q (w 0x28ca04bc3d9081e 0x65c4fd828f006a 0x266c2c0878d092a 0x25c3b88a1f076a) (w 0x1ddc12a853d0ef6 0xd63c7801b0eea 0x125450e83430a99 0xed44cd85810f1a))) (q (q (w 0x1ddc3ba82550f1e 0x110a04bc005143e 0x1d404b877107b2 0x1ab41ac803500e6) (w 0x79448f871911de 0x1e0c00d825511e6 0x1dbc3bc87770ee6 0xd63ba878f0c06)) (q (w 0x160204bc6710e45 0x25c1da843f178a 0x247c38c8035021a 0x1ddc3ba801b04aa) (w 0xd63c7860306b2 0xa6c39182bf0e6d 0x12f4186841501a2 0x125424f8785036a))))) (q (q (q (q (w 0x1ddc3ba80050fb6 0x237c2fe867b07ae 0x14843b8409794d6 0xd43c78603012e) (w 0xe6201ac3590ee6 0x1f5c24a850b0682 0x1bec12582550036 0x25e0f78a6b091e)) (q (w 0x1bec12a824d09b5 0x17f4535848f0cca 0xa3e3eb801a8153 0xd430180970f0d) (w 0x1e0c3bc876f0f1e 0xd63bb87730eea 0xe6408687fd0035 0x1bec2848341088a))) (q (q (w 0x64c3c4409794d6 0x105630386090f1a 0x1dea04bc1ef012d 0x12540cb834100fa) (w 0x247c35687190afa 0x1ed400d825511de 0x25c3c385330f12 0x17dc28e8595082a)) (q (w 0xd6401a82e30bf2 0x1dcc3bb8ac90dd2 0xd60b087750f02 0x25e30184150f1d) (w 0x1eb20abc1570035 0xd664a686091196 0xd6440b8bcb0ce9 0x18244074359929a)))) (q (q (q (w 0x25c3c04415902e 0x1da40b68886812f 0xa2e155828a887f 0x112643a860910d9) (w 0x205440281ef10a5 0x1faa26dc94d0f2e 0x4c0c98a850c12 0x9407a4013929a)) (q (w 0x6a012c111054e 0x2e5c4f6853d926e 0x18f44ca81b50b8a 0x6b4313866902be) (w 0x26040d9818903ce 0x17540f7883d111a 0x15f44be454d929a 0x18042f08881150a))) (q (q (w 0x2654161854d0c06 0x12640af863d122e 0x186c31386e30cd2 0x6cc0d681e70312) (w 0x20f44468981036a 0x15364a685d503de 0x22021ddc6090775 0x161e45083bb1172)) (q (w 0x35431f861d0049 0x20540bd87a91686 0xeec440883d111a 0x961dd8881091a) (w 0x218401289090f0d 0xeec440882d0b0e 0xa7414f854c804b 0x35402b89690622))))))))) (q (q (q (q (q (q (q (q (w 0x60c3c387a91512 0x20540b0818102f6 0x27fc416883d111a 0xeec44080250a9e) (w 0x961dd8881091a 0x4c4138603172d 0x1234009c02503de 0x161e42a88588a9b)) (q (w 0x1c963b586010ec9 0x6cc12b824f03e1 0x1d0e14c8297035a 0x1da640e8601102d) (w 0x1dc649d86030fcd 0x1dce44786011129 0x22b444f8235175d 0x205c302881a8f5b))) (q (q (w 0xe4c01886548f6b 0x4ec09e806907d2 0x2fc08780a705ae 0x66c31881f10d16) (w 0x7bc0c48311053e 0x6b431f860103d2 0x18f431c89690366 0x3540ae86410c5a)) (q (w 0x1a656c801a8063 0x1874018828d0e86 0x3540ae89690c7e 0x1e643aa87f9172e) (w 0x5ec0c186010eee 0x4c5428a4b0302 0x7bc2ea8829103e 0xc62a68161004a)))) (q (q (q (w 0x14fc2d78089136d 0x1c6c2fc85f70a82 0x1d0c00d82f505de 0xa9c0ae863f0c3a) (w 0x5643bb88611456 0x20a440f80130302 0x15340b0802503de 0x180c44f40318062)) (q (w 0x17fc3c640a790fe 0x25440c080bf8f1e 0x1dac301875c821f 0x4c0c087768277) (w 0x1534402803101aa 0x2202009c02503de 0x23044da40258776 0x180c40e403191da))) (q (q (w 0x13342ec413d901e 0x9f42ed428d8062 0x90c4a887710556 0x3944aa42d7847a) (w 0x90c56582d68727 0x21c24842d7847a 0xbd410b827d0bea 0x21e16b823d0486)) (q (w 0xeee40e85ff1035 0x564087812301aa 0x4c246854d82c2 0x21e11582d7010e) (w 0x58c58286010f1d 0xbd424642d794ee 0x35402645f58c9e 0x18745558297013a))))) (q (q (q (q (w 0x17d2316c2250cbe 0x214c51a45f5810e 0x214a318c16102f6 0x12344a9463982ca) (w 0x9f41308b8f0d17 0x21c2fa82f50bee 0x1e244a388aa810f 0x18c4486891d046a)) (q (w 0x5840c0817b0306 0xbd652587b5091a 0x150429f80890ef9 0x16bc17a89f30ade) (w 0x4c13085f70496 0x26bc54345f5810e 0x14042fa47439746 0x2f3456c82608beb))) (q (q (w 0x104428345f58bea 0x24dc24a829d0566 0x2ec28e840f0b16 0x97c2d48a230166) (w 0x254c20a8bcd04c2 0x259a208c0250496 0x1df4072896b17a2 0x2cdc2078541013a)) (q (w 0x17dc2c285af0616 0x64c4aa80870496 0x2cc2fa80130822 0x2ccc280825f0176) (w 0x10462fa80130822 0x1046208850104c1 0x18b411a83110f11 0x17d65ee88048a03)))) (q (q (q (w 0x58408783110775 0x1da428087248c5b 0x6040c1862d02b2 0xc4409e450182c2) (w 0x2ba45cd8ac88efb 0x2dc05680970efa 0x92c14e86910566 0x12923bec41112a2)) (q (w 0x16160608b770b0a 0x2742ed8263081d 0x29c5e880d101ca 0x92c009877d0b0a) (w 0x104409e89510c9e 0xf0405d826484c7 0x179c5138743142e 0x28ac244839d13e6))) (q (q (w 0x9dc13042658496 0x5644be82f70aea 0x2464456426584ca 0xe7609182350ff2) (w 0x161606a804d0421 0x60c6038725073a 0x14640b0818102f6 0x53416b47438ed2)) (q (w 0x2b4207809d08e6 0x117415980b70176 0x1d0c17b829d0d22 0x98c13285190ed2) (w 0x92c00980870822 0x1c940b2839c810f 0x98e5578086816f 0x99644f86011131)))))) (q (q (q (q (q (w 0x239a06bc74b01ad 0x181c41942d782ca 0x12c404e439d904e 0x1a143218b4713f2) (w 0x21c16480130582 0xabc48044118496 0x10440b08ac913d2 0x255405980ad073a)) (q (w 0x64c50482611572 0x21c13c82e305c2 0x85405340ad84c6 0xb2433f82e9036a) (w 0x20d210ac13d12a2 0x1dc2208c8270c06 0x6d416f80a7173e 0x4f4208867f042a))) (q (q (w 0x9e4164824b015a 0x2b61318025010e 0x226c2508adb1549 0x282413080bb0b52) (w 0x9e44a9864f05c2 0x21e0438263015a 0x138c060899d0949 0x2844517830a815b)) (q (w 0x261428340bb8356 0x1c1437786ff12b6 0x94009801b092e 0x21a210ac13d036a) (w 0x11c41be809d0fae 0x1dc415c8383176e 0x16343a285d10b5a 0x12bc2508951010e)))) (q (q (q (w 0x98438286ae84c3 0x85409e81b50026 0x1ec430187a2842b 0x1ba406a896884c7) (w 0x250c00d4473812e 0x31c14585950b5a 0x104431c826308e6 0x91c11e813b0ee2)) (q (w 0x6d410a822b0486 0x254401280870026 0x2ec5a9413b827a 0x1c1c37f829d0cf6) (w 0x14741818507013a 0x15c424a84a5144a 0x30405689cb0ada 0x13344ad40ad89c6))) (q (q (w 0xbb4130894f0036 0x198c356865f13ba 0x29c0da813b0452 0x4f40128951015a) (w 0x6d45ca40ad8026 0x5840ac810f0776 0x227c2ff889c8177 0x44406a8b788183)) (q (w 0xeec0bd810f0f62 0x59450a88468277 0x286c28342158222 0x225437988a684c3) (w 0x28ac50c82550bfe 0xa2e0c583bb0026 0x19414583970095 0x140439482bb04d6))))) (q (q (q (q (w 0x2254422813b0f62 0x270c50c85ff054e 0x61c0d9863d122e 0x8c406a855502ba) (w 0x2ec1dd8a2b045a 0x564087854d13ea 0x4c0b0817b0306 0x2b424680ad0a9e)) (q (w 0x2b62c9801a80cb 0x1ca404183470095 0x20844ae80f7005e 0x20dc04e841f0e56) (w 0xc443ce87c1109a 0x18fc31a863d054e 0xbe40480d502ba 0x208412a88cf0035))) (q (q (w 0x8b411881b3005e 0x35418881230aaa 0x60c3bd8757054e 0x12340b0818102f6) (w 0x4c42b880910a2 0x17da017c0650326 0x2ae418582dd0b76 0x12e0c985410a7e)) (q (w 0x64c27f89bd1571 0xbc3ee40838096 0x256c30682c0805f 0xb7455c40f784aa) (w 0x3dc1ce410f85c2 0x259c2fc81b50592 0x255451084ff099a 0x276c55f40f78326)))) (q (q (q (w 0x2fe4086809d0682 0x1ab4162847106fa 0x8a432e8663122e 0x6c4aa81b50706) (w 0xb241ce856f01ee 0x4c27f89670bf2 0x9401780650326 0x239423840f78486)) (q (w 0x2afc3eb809d0876 0x198c1a489dd0d5a 0x4c11489050cbe 0x90c012802f010e) (w 0x25540da80f70a3a 0x12bc25080650326 0xd242228abe8277 0x4345f481930682))) (q (q (w 0x141c37f8623058a 0x4c2f8858d092a 0x1474012802f010e 0x90c5b0838301ee) (w 0x64c09d8967073a 0x1bf4284426b80ca 0xe4c0b085548517 0x2d340d58a3d013a)) (q (w 0x2afc442830b1422 0x21c009828b0692 0x14fc28e8025005e 0x259c5b0838301ee) (w 0x90c03281930276 0x4ec164826a8277 0x19fc262837e8277 0x259c2738b610706))))))) (q (q (q (q (q (q (w 0x244437d8507092e 0xe7412a82c10d06 0x90c0c989550592 0x354011844684d7) (w 0x17dc474809707e6 0xdfc1d786af1122 0x64c4aa830d17b6 0x1be428340238486)) (q (w 0xb160da84970452 0xd041a48023157d 0x13041c181930516 0xb144b384e716c2) (w 0x4ec00d84a504d6 0x4c12180f70a3a 0x64c4aa8025005e 0x9543fb402380ca))) (q (q (w 0x1c6c2ca801b073a 0x150455c89550bee 0xd2455f8341021e 0xbc00983830516) (w 0x1940118193004a 0x8c0c9810f0bf2 0xe4c20340f780ca 0x2ae42d88591076a)) (q (w 0xc4c21d84cd0ae6 0x277455f87d7013a 0x6c32f8349124e 0x6d41628229120a) (w 0x21c00984a112ce 0x8c4aa8025005e 0x4ee07b80650326 0x270c28384950055)))) (q (q (q (w 0x15c411582250cba 0x8c012801309ca 0x20a135c13b01ee 0x8c03285750e42) (w 0x2cd2041c13b04d6 0x4ee0c9810f0e8a 0x894115804b0add 0x125428386ff0cca)) (q (w 0x9ac041801b0276 0x94043801301ee 0x17e2025c0650046 0x12c28e8193021e) (w 0x192011c0650046 0x1d14296404b8e36 0x17e42a0804b154a 0x12e0328023010e))) (q (q (w 0xac041c5630911 0x1b6459282c50d2a 0x129400d80230026 0x1942a0851d0096) (w 0x17dc2dd852c8097 0x12e02580650046 0x19207bc24716f5 0x2c8a025c04b0bf2)) (q (w 0x2de43ac80d502fe 0x26dc36c8111042a 0xb8c17082dd0d6a 0x194009804b0592) (w 0x3004415404b8046 0xa2c4828383036a 0x20b440288250692 0x4ee025802f0026))))) (q (q (q (q (w 0x35e26c804d01ad 0x192a135caaf0045 0x14241f983410882 0x17e42fb851d0a5a) (w 0x12342fa863d1386 0x8c0178013102a 0x4ea017c26b00ca 0x285c00d8ba31342)) (q (w 0x245c2fb83f30b5e 0x2ccc044863d0a3a 0x58412180d70bf2 0x12340c1817b0302) (w 0x194011804b04d6 0x6a011c02f0026 0xd1c1ee402f8782 0x6a430b8a9d0a16))) (q (q (w 0x12e12981b50366 0x1964178609104d 0x35e3d586090f45 0x1e2c4238601105d) (w 0x193c0b0817b14ee 0x8a433186430277 0xb02129c0230026 0x182449d426b8e52)) (q (w 0x8d45e5428b9246 0x4c114822516fe 0x85448e42c58046 0x8c4a980130306) (w 0xd1e16e8bcc85db 0x1c5c14e85950519 0x141c17d8551138a 0x197425489c30a16)))) (q (q (q (w 0x171447684970062 0x21fc30488988063 0xa2c2a285f8851b 0x130c12284eb0616) (w 0x5dc1ac85550356 0x8c1a3801313a6 0x4444d7435982c2 0x3541ac80d71686)) (q (w 0x954252801301e2 0xd6601180650036 0x35c08889af108d 0x5841ac809702e6) (w 0x19400d82550026 0x1d1c14543598046 0xc4146855309d6 0x12941a380130456))) (q (q (w 0xc601180650036 0x434483821d0bf1 0x245c5a182c701ae 0x2c5433c86730c86) (w 0xacc145809701aa 0xc417b829d0562 0x4c00d825506b2 0x2e3c0118065068e)) (q (w 0x10b453c83b68063 0x8c01883478bf2 0x9401183468063 0x59426d40318062) (w 0x205c3a98235026a 0x289c3cb43478046 0x8c20a8bb5068e 0x2ed41a340318062)))))) (q (q (q (q (q (w 0xb8c01184150f2e 0x2c0c5c543478062 0xc21acc93d0b52 0x4fc4da4393955e) (w 0x1c64551828d092e 0xb04341868111be 0xd6400d84a504aa 0x94032828b0562)) (q (w 0xb2401180870026 0xd1c01882dd05c2 0x18c424640258726 0x8c4a98a4b0026) (w 0x23c41f64031804a 0x8c3454087858a 0x21c51a413f804a 0x4fc0c1817b123a))) (q (q (w 0x4c25782f50576 0x9401189531496 0x142c1cb8506810f 0x189c4e186490352) (w 0xb2c3ec888f0c7a 0x2c9c51a823507da 0x4c0c1817b123a 0x70c52589ff0bbe)) (q (w 0x81c012802312a6 0x940438953091a 0xbb451a40878046 0xc4043813f02f6) (w 0x940118a4b12a6 0x8a4324804a8063 0x66c31382a70622 0x22ac3c489c31242)))) (q (q (q (w 0x19043ec888f107e 0xb2c11882350c7a 0xbb448682d707da 0x60c0bd891d146a) (w 0x80409f81610302 0x254c2ef80130f3e 0x9452589ff0f6a 0xc4011801b0e36)) (q (w 0x2740bf804c8063 0x254c3da815f01ca 0xfb448e8023004a 0xb1c34286431686) (w 0x292c12a8013121a 0x9451a87b50062 0x289c4a940318046 0xb8416e879e8097))) (q (q (w 0x940258030810f 0xb4c10a40258046 0x48c31987f9115a 0x1d0c32082931242) (w 0x5843b480130276 0x94c0bd8a770e4a 0x94011864f0306 0x94246864e8027)) (q (w 0x20d2009c0130046 0xa62011c82f0c02 0xeb2012c1ad0546 0x27b2018c5b91422) (w 0xa5c161801b04de 0x44402b81e7157a 0x1e1448b89950c3a 0x6d431e863f0eee))))) (q (q (q (q (w 0x25a42588601035a 0x27410882350246 0x1d243b68789117e 0x1de43c1804d0ede) (w 0x171400984fd0eea 0x5640bd818302c2 0x2d145a1404b891a 0x95425684a70afa)) (q (w 0x4ee216830a8247 0x2bfc57184e915d5 0x123409fc2f305de 0x1e4c00d42158026) (w 0x299c28883bf092a 0x2f3c244425394f2 0x13a42ca82530be6 0xbcc57180230bb6))) (q (q (w 0x27b2129c1590306 0x26fc3f2829f059e 0x44412a8a530b96 0x2dc294829a8527) (w 0x4439440b78026 0xc345bc81d703da 0xed4456840705a6 0x15c2c98235045a)) (q (w 0x16242d580b70496 0x444149801b093e 0x94c011809d0b4e 0x265430e8927004a) (w 0x57431e863f122e 0x1dcc3928a7701aa 0x4c27e84af042a 0x5ec0c181610b8a)))) (q (q (q (w 0x96025848d02b2 0x138424d82550045 0x9a430d86e30dee 0x18744ee829b0532) (w 0x18fc3ec8231045a 0x6d40ae860112d2 0x1c9413280d50f5a 0x8e00984fd0ee6)) (q (w 0x18da02bc7f91681 0x2741de88eb0e3a 0xcda05bc05704aa 0x10d40898ae3000a) (w 0x1abc42d8848800b 0x2cfc00288eb016e 0xbcc57f805702f6 0x940118ad90036))) (q (q (w 0x17140b081590096 0x4ea002c48d0306 0x2b64251800503ea 0x9401182f315fe) (w 0x60c0b085c50026 0x16025848d02b2 0x12d41a08ba50ab9 0x20243f986a706f2)) (q (w 0x18e40f281110026 0x8e4028753046a 0x2444011813f1025 0x211c320861f1242) (w 0x205c3b48797100a 0x60c0b08013000a 0x12c246815902f6 0x3540b48968800b)))))))) (q (q (q (q (q (q (q (w 0x8ac12389f50047 0x272012c3bb0a32 0x6c18a858f079a 0x9e414382550e52) (w 0x224c30e82f70536 0x18fc14e82f903da 0x24943a085550d8e 0x5a4118822d09b2)) (q (w 0x27cc2c389f50046 0x9424883830752 0x2fc1dd8a2b01aa 0x272025c0050a32) (w 0x6c18a85471072 0x1240fb82550e52 0x161c3a0837d0682 0xeec28c84fd0706))) (q (q (w 0x574320891103ca 0xc344ef405782c2 0x12e40df80170182 0x6c24d8011005a) (w 0x28ac0f682550e52 0x1b8c02b8571099a 0x224c315861b0cae 0xa6c14c82a71086)) (q (w 0x18fc0c4861d13ba 0x574118822d0aaa 0x27d401180d5004a 0x2fc02581610306) (w 0x4c27e85190776 0x301200bc267000a 0x3544b08023054e 0x1d9c3da890d123a)))) (q (q (q (w 0xbdc0b0818302f6 0xa0c2fb40258026 0x1e22016c2dd004a 0x1e343b3804b8c0a) (w 0xb740028013005a 0x18145248788805b 0x15e00980050f1a 0x5c05bca490025)) (q (w 0x44c5da8a928227 0x28aa00bc017005a 0x5a4016c3bb14ae 0x27d405f83bb054e) (w 0x6c089c00501ee 0x4fe24f8a408277 0xeec0da80c10276 0x4ee00981a7000a))) (q (q (w 0x158c523802d0035 0x122412580130a6a 0x30424681610c5a 0x2fc1dd82a7036a) (w 0x2dc00b813b000a 0x1ebc5298a2a8277 0xeec05f848d02f6 0x1409d80b71166)) (q (w 0x6c04189e682b3 0x3040d5801302b2 0x1400b83bb036a 0xa4440c4083816e) (w 0x5840bd862d0f5e 0xbda0acc8b30776 0x1ebc14e82db17a6 0x140b48a530622))))) (q (q (q (q (w 0x22cc05f83bb04aa 0x28ac12a8159000a 0x6d4060813f0036 0x3dc4fa81a70776) (w 0xb0a0fac0050026 0x17840cd86170146 0x16042be81e703da 0x19943118995044a)) (q (w 0xdfa051c6af0d52 0x95424a80a30a62 0xac1dd801b1456 0x6b40c381ab04ce) (w 0x224c42188b30366 0xeec0da80c1027e 0xe0c2b6822b034e 0x2dc0fa856b0b0e))) (q (q (w 0x140098083002e 0x3d44f640838276 0x265416381e70246 0x58c503863d122e) (w 0x9545138a35121a 0x152c24f80d50036 0x6b40da8af91496 0x14642fd87b500ae)) (q (w 0x5c0d581870106 0x4c00284fd04ce 0x1e7c29d85f8802f 0x140438013002e) (w 0x4c5528b8c80af 0x20c17087668107 0x15e00b801300ae 0x95408981590451)))) (q (q (q (w 0x2dc428b801b03ca 0x2484488837d0682 0xbdc0b084d90c82 0x28ac2b380bf0776) (w 0x15bc2c38383056e 0x5c4208537047a 0x1402b85190026 0xd0410584d88107)) (q (w 0x2fc1dd89790e96 0x14dc11e856f0706 0x20c16f85190026 0x210429b80f70b0e) (w 0x4c00b80570a32 0x2f6428b4017800a 0x155432081e51222 0xe0c0da816902ba))) (q (q (w 0x15bc2c380c113ea 0x90c00984ff01ee 0xeec06a80170a32 0x76202bc005017e) (w 0x1f84116804904aa 0x155414d829f1126 0x13f449286c70046 0x57431f861d0026)) (q (w 0x17fc449404981aa 0x127c4e64083912a 0x1ffc00d824b0182 0xa742c3802d0622) (w 0xeec24882f70706 0x146412889f502d2 0xc345968048805b 0x25043a0837d0036)))))) (q (q (q (q (q (w 0x2d8427383830b0e 0x14d404483070386 0x574320891100ae 0x27d40b483bb01aa) (w 0x5c28c824304a2 0x1260098005017e 0x192437b8a53152d 0x186c45987af1456)) (q (w 0x8b414f82a70c4e 0x2ec01182990312 0x5ec02480c1036a 0x70c27e809d005a) (w 0x277430e80830a9e 0xeec06a815d0c7e 0x27d405f8aaf02d2 0x146400b824304a2))) (q (q (w 0x2a5a016c0050026 0x28ac32486f704aa 0xa7c15386270c36 0xa6414d822d0312) (w 0x13f40da80230aaa 0x20c28c854f0026 0x57431f89dd0c3a 0x8e0b483bb01aa)) (q (w 0x132405a81bd01d9 0x1d0418684130816 0x2d8427383830b0e 0x5a401680230182) (w 0x90c12889f501aa 0x1428c83bb017e 0xc2011c0170386 0x3b400181bd03f6)))) (q (q (q (w 0x68c209840b016a 0x6ac0e98024805b 0x9600280170046 0xc344d880670e81) (w 0xb424440318102 0x8c5af84770062 0x2040098005002e 0x101c1da8a12805b)) (q (w 0x277c520830d024a 0xb404e846d093e 0x57431f8927004a 0x68c0d280d502d2) (w 0x5c011808116be 0x1e32012c013000a 0x2ed448e402d8096 0x2d7c3da802d004a))) (q (q (w 0x1400980170046 0x7744f3846c804b 0x9412081a503a2 0x5c0118b5f000a) (w 0xbbc34540258026 0x8c5af8005004a 0x12e2012c013002e 0x19244b4849b0aae)) (q (w 0x4c27e81e70c4e 0x1f841148255036a 0xa9c14d88ab1126 0x18744ee8921053e) (w 0x44431f864112c2 0x292c0da8b4302c6 0x28d2018c7b501aa 0x5c0e18031144e))))) (q (q (q (q (w 0xc6012800515f2 0x1261af82b50b79 0x9402480310059 0x4c00280170046) (w 0x128c52040059212 0x128a00bc1a714f6 0x25e44b2836d17e6 0x8f42b782f7041e)) (q (w 0x176c00280170ee2 0x1c1c39e80130326 0x1dc40dd830a8047 0x8c29b8535004b) (w 0x140c9873d09de 0x77417b40238026 0x4c29d85f10516 0xa2a016c0050c9e))) (q (q (w 0x17e417082e30daa 0x193c2db85b5005a 0x1434485db0046 0x13d414540238566) (w 0x144c499853b0616 0xb1c2be81e5092a 0x18f412a8917132a 0x16d408888470036)) (q (w 0x19406b86bb126e 0x4c00284150c9e 0x1a24011817302c2 0xb615985db0b2a) (w 0x79449989650049 0x248425c8229092a 0x6d431f864113ba 0x104413180a7108e)))) (q (q (q (w 0x1cf438384ef027a 0x1a24266802d0326 0xacc011816102e6 0x2b2011c013000a) (w 0x92c12a84950686 0x258414d84b9053a 0x15b405384cd036a 0x4c11e8537149a)) (q (w 0x277430e81111592 0x10441318ba70c7e 0x25c0c9813d01aa 0x2b52012c0050046) (w 0xb60c98a7b0376 0x79446f80d912c9 0x4c14d8bd10cee 0xbcc0974031836a))) (q (q (w 0x176c1ea83f507a2 0x95400d85ab0b1e 0x29c26680310496 0x29342b682df0616) (w 0x8f429b8025166e 0x1cf4009802d0ee2 0x64c09e80d50822 0x960028023012e)) (q (w 0xdb457489630a2d 0x5c3b882b9047e 0x35439e84af036a 0x8c04b8193027a) (w 0x9429a8309000a 0x138c4f2402d8026 0xc2401680a709ee 0x140098193004a))))))) (w 0xa7424a8996804b 0x175c2ee802b0b2a 0x2d9626 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(2,15100551215),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,15704530991),(11,1121526065359798453),(13,1982578),(17,136899466371119),(18,136905371951151),(20,14430126215),(21,127558852821160),(22,75264192600655606889988118),(23,128657559036018),(26,8265127751547974066200),(30,7416298266895443984529),(38,123709487775768),(40,1062978718636023947),(41,1450038),(49,614088687900872197106937569428),(50,131956428775482),(52,16980582514),(60,61662153550824910076674192),(61,1179791),(62,1504264404458922058),(66,120410617381010),(69,1393961291016005291199540440142141565838884898),(74,7674638252319962136712),(75,123155503915032),(78,1753174),(82,1085497818096500936),(84,21270183513565901759080624585122897954),(85,846764701413171340),(86,124258908258418),(101,1558296054712582203),(105,16617317561419301641822431885672923142),(110,123623216985055448724144138),(111,2535600817311215543840439949131810),(115,118477903405421912725274630),(131,60453080139239443955613830),(135,9335169517162608263297),(138,1139543212648169641),(139,8965694149300729634845),(147,1825580289944514897476308764278790),(151,8043627180838777684114),(152,576510784042172438),(155,53199119357155448965939336),(159,1094504467595583660),(160,1117024664621220021),(162,70374851567648),(168,6936745973573070520459),(171,126035128894307208792604731),(173,19193397274),(174,19193397270),(175,19193348118),(183,544997684231733304),(186,15100780697),(188,15100780689),(191,15100747921),(194,80273610948643),(199,98967590600871),(200,94018043199622),(201,16980582641),(202,124804368777350),(203,129207784521866),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(212,194621209362531),(216,2434136767347830231678982132613144),(220,133605831139541),(221,16711852213),(223,11275657350),(224,15436406918),(227,1612345298024603689),(228,576511335945879578),(231,9150287690829002579996),(235,127008761233542),(248,2170465435547780508135207559380998),(249,13355924648406880313355),(253,11544125578),(254,15704883371),(255,15704875146),(258,1414190210337841178),(262,98967926169768),(264,14362542103),(265,9187573052624927801524),(267,98968060395688),(268,9187564043226314358957),(273,15101247511),(283,132503232192683),(290,127008761258150),(300,11289920813158069854226),(301,11289920815357093109778),(303,12081062034),(304,123323789556871279865020458),(309,427411269541433626037819477481425268195334),(314,127243722429311588778786836),(317,1062978719844090060),(325,8855446060664706367617),(326,1080990369439555686),(327,1017933926738837618),(342,57491443542417847953778846112267059206),(348,1121528812595183789),(362,1135043461982527668),(370,9334867740801054752921),(382,2332724718724998253256490438705158),(383,29922832695026112912244742),(384,1085496716772876433),(385,9187573055923462791344),(395,21269980674613375845249318368754286626),(397,12027736550504451858438),(401,132505379938449),(402,12323713188934277783584),(403,1139547611030405333),(404,886401642377635721902182293551),(405,8523332621290513440904),(408,563013731606028348),(411,128108541304966),(413,1044962120431689863),(414,128102769434758),(418,98967925956662),(423,12175256455500821782538),(424,12175328519691929477130),(430,8929278094399113953484),(432,2596396037224760788993072257359898),(437,14429634631),(439,100954604177827254165520508),(445,139104597401773),(446,183623811194954),(447,183623811194950),(448,183623744045126),(454,1504264403250888721),(455,11585037196439035723823),(456,117269494288329120636485649),(460,133605361377482),(461,10738204726),(463,123709286916241),(465,576493741612023834),(466,131956429430928),(467,1085494517279621265),(472,12987016787981905813536),(473,309521584070553912365539541018),(476,4169401058206027399200),(479,1094504467595583690),(481,4612231016111216959567),(482,12470404365078758055954),(483,12470512453119216607250),(484,12470525977662262501394),(487,118211795427475),(495,8966099522201434030248),(496,9335137998015349522633),(504,127008022642823),(512,1540279456911474758),(513,1540279456911474710),(514,1540279456911376406),(518,968389381894381715),(522,131956428775478),(524,123314123386405015691821122),(526,14020088508102268911676),(529,157236270161942),(530,576519582752784426),(532,106390194929469433955590176),(533,1540279456911474743),(536,37782510941179011878092822),(537,1504253408134668358),(538,1089990971021230278),(539,109411771653779054783848495),(540,1558296054712647706),(541,108202698242195238399959087),(542,576510785048805395),(543,1117015862554853409),(548,1080987070502019162),(549,117269494288334069109948482),(550,106390194929469434559586381),(552,9298240006267967348906),(554,8458366497383761163933457907425306),(556,123314123386407213708361757),(558,12416606359),(559,12618090910408166268950),(561,9298240005718076661856),(562,309519165554813896899885924399),(563,12987052816778924777545),(564,9298240006262598221958),(565,1058472919313989746),(567,126458267320529),(570,954879131560116373),(576,12987084341976316444752),(577,67797767510161627584789409332214644768),(578,12987084341976316379168),(579,12987084341976047943712),(583,21270183498708504413061611276277768226),(585,132506251952273),(588,194620672491619),(589,194621209395299),(590,157236270161952),(592,15705358563),(593,16242229475),(594,16242262243),(600,157236001693728),(601,14020088509750865256508),(611,1121529913046376658),(616,38690238395625053528645649),(618,1089991520709935306),(619,9298244509318241714379),(622,133605092409491),(623,6936754982421794029713),(624,891425031574052344718489354278),(630,1035951069798907937),(632,9297861641219789971484),(636,623996742093032377854448730280),(637,4722848400468722704410),(639,132506990731433),(642,139103993348269),(646,1139543212648112304),(653,6912663591),(656,133605360902291),(657,76473745668179320563540140),(659,1090000317138518221),(661,9187564043223227007144),(663,1085470876638642321),(664,127558852329543),(670,139104932528242),(676,309519165923766777377276010522),(690,8892398123648451748008),(699,1139547061408899277),(700,940873120095320660024565923891),(701,12323411414226354053199),(706,123705259122711),(717,14429577351),(718,106696890622551815101317200),(719,4722848401019082522671),(722,10589007612394074669088),(736,1135041812513841332),(739,7708187196958688130282974519984208),(744,9298280541963685331113),(745,136905506873557),(746,128646484713515),(755,1843233),(756,101716369547318),(761,1121529912308105416),(766,3539072),(773,14351864145614343323654),(775,14499438098204019736582),(776,13651540942794041221170),(777,131956025983003),(778,282267860300142206238763270162),(779,14942159955973048975366),(780,15089733908562725388294),(782,3449143),(784,576514084792041504),(785,3547451),(786,94909679837262884020650043),(787,14315123789751604543522),(788,108202661326189092844003375),(791,87964554371089),(793,1360149213027319825),(797,3383583),(801,3514655),(802,1139547611231699159),(803,131956428898385),(806,1135041812513849533),(807,138554573062273),(808,8080367529002049134614),(809,9187568539678109270162),(810,14942313105852063088706),(812,14905446625006609326090),(813,118211594469399),(816,576517380843634735),(818,3547439),(820,14351864159359312551942),(821,11326751249810657181730),(822,1558296054712647739),(824,14430126103),(826,2029367053930761338902),(829,3547447),(830,8590196758),(835,134702188167317),(836,16712007833),(839,80273610948709),(840,12416606354),(841,103915124400275),(842,1035926881885814886),(843,1094502818059575506),(844,1080944184179867760),(845,1135044011469906035),(846,15052993570294320398402),(847,14462706768234112671750),(849,9334899240155895947312),(853,15089733922307694616582),(854,3514703),(856,3187027),(858,810742502202245148),(860,576527279736946744),(861,139104932528309),(862,139104530301141),(863,3514711),(864,98967590625448),(865,3383643),(866,132506990280809),(868,896308694488260742),(870,14942272563556993163270),(872,76171477310752275358351477),(876,98967590600758),(877,1085495067504197648),(878,9187564045425672847533),(879,1053922586415644778),(882,11585037213481465954351),(883,70371898638374),(884,123155504037921),(885,1139544311555875029),(886,129207314391179),(893,3481963),(896,75264229408624298046095438),(897,9298140877039728304144),(899,136905372786872),(900,166037731794982),(902,1121529914053157045),(903,94908757481990923963826235),(904,1090000867430719627),(905,508960090381549647),(906,4888575750733854282908680588066872),(908,3449203),(909,16980533429),(911,6936754982421794078865),(912,139104463233197),(913,8590147606),(916,2028404386284037923462673126735878),(918,563003285842886688),(919,576509136654090295),(920,563003285842821152),(922,9150666051479267770566),(923,576517380843626538),(925,103915124400182),(926,16712081577),(927,576493741612089370),(933,85772108693537),(935,16980058293),(936,2089335797133173826439968242941962),(940,810742502202146832),(947,139104396075196),(970,14631002247),(985,1008921229120831632),(988,80273610948662),(990,80273610948666),(991,133605831098514),(993,11437499272096353927190),(994,14630174747),(995,14315123807345938333762),(997,981864992377716826),(999,1008886590141939808),(1000,1080983763846643793),(1001,1135030261869674529),(1005,1094498968963571858),(1007,7563885732483294199953),(1009,13577366650333038387277),(1011,1135006073687965820),(1014,10552546536331604877344),(1015,1040449725651321031),(1016,9334831712004035788945),(1020,1080943079298834479),(1021,576524531696025650),(1022,4722884429266077171738),(1024,11437499272096421175334),(1025,13060772240176380764199),(1029,7859033637662647066764),(1041,1117015867252219962),(1048,114857251103395480815124540),(1059,157234122457117),(1070,55617266144289887205113992),(1071,986374640459890766),(1074,4722884429816101527578),(1075,106390195037559124419862560),(1077,118210990121095),(1083,120410953392282),(1096,103365435662481),(1105,563013732679901276),(1108,2028471242300489109506482273075206),(1111,508960090113040416),(1112,101716369547399),(1114,133605361377478),(1115,1008885488952279089),(1117,127008760782983),(1118,1360120625725022250),(1121,9150621011627119288416),(1122,3449209),(1123,123151745507355),(1124,1094503917638443206),(1125,1035951066040360999),(1126,126458467762203),(1128,4169401060405050343446),(1129,3383424),(1130,5838848023),(1131,576527280542253112),(1133,9298276039463032750258),(1134,576514084523606048),(1135,3481959),(1136,4722884455657577693222),(1137,1121528813870399654),(1140,3547423),(1143,3506304),(1145,21270183481367067735327128900281384994),(1146,133605831139538),(1147,1288158150919012384),(1148,1360145915297792047),(1149,1135043461982617785),(1150,14020088512500382261301),(1151,118211527385238),(1153,6789163015433339715729),(1156,1843353),(1157,103914385932346),(1159,3514721),(1160,3481935),(1161,139104933011682),(1162,14429085719),(1165,1134987379708313724),(1167,3440768),(1169,1080962878159519856),(1171,3449175),(1172,2810143),(1173,3383639),(1175,139104933011692),(1176,1117015867252219958),(1177,129207784546474),(1178,3416445),(1180,1666466566462398514),(1181,1008905284121591904),(1183,1094504467595583658),(1184,8966176093294126874824),(1190,46),(1191,9298244509318241558704),(1192,138555109933185),(1193,136355549806721),(1194,136354475286582),(1195,14351864157160289263626),(1196,111225898279992691517685777),(1197,13208386729564038815782),(1198,10469621787),(1199,9298212975316300472413),(1203,1117019166458519654),(1205,1085494518957547689),(1206,9150670557827942449320),(1207,126454307012635),(1208,576514084792107040),(1209,2028466291749516060052333485178886),(1210,14698102859),(1211,1135030266030686301),(1212,129206173802669),(1213,1135039063399211180),(1215,136351858401432),(1217,6494024117452704669832),(1219,986406530189934742),(1220,1035947767102824487),(1221,13577312604388730871887),(1222,7932820613957418115208),(1223,139104530112700),(1225,64079857652130375701569672),(1226,3416435),(1228,1360145915297783846),(1229,13651153631026661179442),(1231,1085481873164337325),(1233,1085496717980836020),(1234,986403772484411424),(1235,8892393616199057277072),(1237,1139543212648317101),(1238,85768417001505),(1241,139104597450987),(1242,108203104088588605979025455),(1243,98967590600762),(1244,12987052816778052313120),(1245,32644945066126123295170586),(1247,11585073225236054728730),(1249,3416427),(1251,9187564043226314358984),(1253,76171219020334487643259057),(1255,139103456174248),(1256,1135043461780512846),(1258,7416487435123968778406),(1260,9298244509318241452204),(1262,3449191),(1264,9150670557827942711496),(1265,986406529518493846),(1267,1094503917638443174),(1268,123155772473377),(1269,16711614569),(1271,126458267320520),(1272,6383294111765882896523),(1275,3514715),(1276,133605361377430),(1278,133605361361050),(1280,16712106153),(1281,9150666051479267508358),(1282,9298244509314483322985),(1283,1288061931168702486),(1284,12685041810),(1285,1094504467595583665),(1286,563003285842837578),(1287,16711360617),(1289,1099011915513651410),(1291,128657559011532),(1293,224308023312483),(1296,132506990739625),(1299,1843357),(1300,16979828853),(1302,71333560125763489681776779),(1304,576491542320398358),(1307,1089998118048161993),(1308,1053968764360220726),(1309,8458366497383761163934009743867930),(1311,846853145309220565352855535686),(1312,129758144512172),(1313,70370891874326),(1314,1950088878576943126),(1315,73450914556265487023046834),(1319,14430126151),(1320,123705595469969),(1322,127008023060630),(1324,3408000),(1326,563016481593065532),(1327,576529479565672540),(1328,11544125595),(1329,55616491349509745386070151),(1330,563013732679901244),(1332,16980476061),(1333,3473536),(1335,544988887400505424),(1336,79171347234849),(1337,13208990287230585815110),(1338,83569393745953),(1341,16712097973),(1342,563012083009781840),(1344,1116991675178483832),(1347,157244793782304),(1352,9335146994218279608473),(1354,1085497817761079469),(1356,4722830402015615115286),(1359,9150688575523980214422),(1360,9150666051479267770541),(1361,136904701657257),(1362,124806650757288),(1365,1396163716999209010),(1366,1116961434917298230),(1368,98968060395691),(1371,14698102867),(1373,9298276039463033012434),(1374,1139547611231772903),(1376,11142887389285801394223),(1377,8892398125847945208020),(1378,2028466291749552967052931537059858),(1379,127008761233547),(1380,123155772538913),(1382,6789217058629136621704),(1383,1080943080641011759),(1384,127008761233555),(1385,1117024664621293736),(1387,8043429003209692807246),(1390,1062978719844090065),(1392,7932928706946014584967),(1394,119856968712215),(1395,133605361377415),(1398,1121514518809747640),(1399,14698496027),(1400,139103993176252),(1401,1932092074401251350),(1402,131947905556534),(1403,14429634643),(1405,64080005226082965445083276),(1406,9150593950447943024690),(1408,10469425179),(1411,139104395829405),(1412,76171477315286115515269330),(1413,7627077366491404415415201427030088),(1414,103915124400267),(1415,9298240006267967250602),(1416,601692661014597148005957599258),(1417,16711999657),(1418,11437499272096421175318),(1419,576510785384693830),(1420,8338838141910135947288),(1421,1139543212648169617),(1422,1085496717980950733),(1423,199018785882147),(1424,132506990485703),(1425,810742502202212376),(1426,1053941280395296874),(1428,98967590600782),(1429,126449072070695),(1431,8597011493599558443158),(1432,136905372401833),(1435,132506990485680),(1436,1085494518957547718),(1438,9335174027362258354361),(1444,37782510941179011878010897),(1445,1630433370859986986),(1447,133605361377434),(1448,28455182449),(1449,1396163716999208998),(1450,981883686357368922),(1451,563012083009732650),(1452,8966135551550423122054),(1453,85772108308513),(1454,1819518574713471015),(1455,1139543212648358057),(1458,118211594313880),(1459,122408351372412926619615298),(1461,136354072559643),(1462,108203325476538538166509615),(1463,70374046040086),(1465,1914089222441812010),(1466,98967925956720),(1470,1085496717511073962),(1472,91282754799923772919242790),(1473,101166680875153),(1474,72845344589573134576918664),(1475,981888633891168346),(1476,14630371355),(1478,1139543212648317100),(1479,139104933011644),(1480,12765628834200420999227),(1481,138553095847963),(1484,119857170497679),(1485,846763051944411281),(1486,9298244509318174343337),(1487,1135039612953878697),(1488,6789194545029046280331),(1489,14631010331),(1492,1134992876326101017),(1493,8264825962540426330138),(1494,8264992619920727711840),(1496,576514084792033297),(1497,1008926169741352987),(1498,1843345),(1500,12322934004627232448591),(1501,64986551913254707258335368),(1502,1139544310817661106),(1503,56825306493165181198278796),(1504,1139543212648317117),(1505,1094503917570711699),(1507,133605092925590),(1508,128657559011467),(1509,1080990361922691111),(1514,120410617774219),(1515,576519582283071567),(1516,183632065593423),(1518,10552551008594010005558),(1519,2482304),(1520,11142914413083662606374),(1521,8590196762),(1522,70372703862813),(1523,139104933011629),(1525,1135026959375114318),(1526,12618036865563303231567),(1527,1080917242319331386),(1528,136905506963637),(1530,435807185773817442327222927495),(1531,846776247560437913),(1532,1504261105521393743),(1533,815239503753166984),(1534,1053968764360220730),(1535,4722848401019082498074),(1536,132506654998697),(1537,183631797157967),(1540,4722911471756710117408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2208675 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc2018c2eb1679 0xc435d828b05c2 0x9540168b130a72 0x4c55e801b00ca) (w 0x8c04b80d50c9e 0xc60028025082a 0x16d40dd837b0515 0xb401884e90616)) (q (w 0x2af4589801b04aa 0x354032864f0026 0x8c04b8025082a 0xaac145402d800a) (w 0x4c1bd85db1402 0x1c02018c0050c9e 0x10ec22485270a0a 0xed4205809d077a))) (q (q (w 0xc34489801b0afe 0x265425c84bb092a 0xa6c33b867311be 0x8c04b80d50026) (w 0xb414681b5064e 0xc42db8595082a 0x133400280250c9e 0xac4282828a8047)) (q (w 0x128c12a80230bba 0xc42db85a90036 0x10543278065005a 0x8e0028013004a) (w 0x960b0852f0dd1 0x4c5af810f0ecd 0x14011895312a2 0x25443b38952805b)))) (q (q (q (w 0x2f0400980050046 0x8c4a889530026 0x1c2428b4031800a 0x26cc2d783230f66) (w 0x133425c86ef0cca 0x90c08a8a210a1a 0x4c4a88533139e 0x25544b381b512a6)) (q (w 0x128c24a80050046 0x25443b3802d0062 0x4c002802312a6 0x2f5c43c4005929a) (w 0x6a009c005114a 0x1ccc2bc402389ba 0x14469873f0392 0xc60028be2805b))) (q (q (w 0x87c0a781f90265 0x145b740498156 0x54c1ba80788097 0x19d202bc28104fe) (w 0x1960c4818b030e 0x284a033cac506f9 0x572041cb090b66 0x21e002838b0b4a)) (q (w 0x2fc2044c93f0035 0xf5c00d4097893e 0x29e12e801a8147 0x6a05bc5ad0035) (w 0x163400d40bb8b62 0x3062c5801a817f 0x6a06bc58f0035 0x15d42df40d9893e))))) (q (q (q (q (w 0x3de2ba84a481eb 0xf8a087c5830035 0x1424341138aea 0x48e2d4801a822b) (w 0x173a092c0050b99 0xf3400d413b800a 0x5661e8801a827b 0x157a0bdc3db0035)) (q (w 0x142ac418b800a 0x6f600285ee8377 0x17aa0e8c0050ab5 0x1424241d9800a) (w 0x7de002848083eb 0x6a105c0050bd9 0x142b042158b56 0x946002867c847f))) (q (q (w 0x128a129c5750e21 0x144b8425d8aea 0x9964fe801a84c7 0x28c213fcabb0035) (w 0x1af400d428b800a 0xa46002872e851b 0x10d2149cb090035 0x1bac00d42978aea)) (q (w 0xad6464801a853f 0x235a15bc00511a5 0x1458542c5800a 0xb5e548801a858f) (w 0x247a176c0050bf9 0x1452c42ef800a 0xbd600288ee85e7 0x290a188c00514d5)))) (q (q (q (w 0xefc00d4327800a 0xd1e2ba8a368687 0xd721acc8b50035 0x15d426a435d8aea) (w 0xde62ba857686bf 0x6a1bdc5210035 0x1446e43938fb6 0xe762ba864c872f)) (q (w 0x25621d4c00511c1 0x236c00d43af800a 0xeee4a0801a876f 0x18821decae70035) (w 0x15d436843bf800a 0x6e60dc801a8783 0x6a1e6c00514bd 0x1439f43d18f7e))) (q (q (w 0x14588801a87ab 0xf6e5a7801a87af 0x2c5a1eec9f90035 0x142cf43e3800a) (w 0xfce5c7801a87db 0x6a203ca0b0035 0x23ca208c0051476 0x143304415800a)) (q (w 0xe8e00283a2883f 0x2a7a216c00510c9 0x284c00d44358aea 0x11062ba87208877) (w 0x6a223c0050d71 0x140984449977a 0x11b600287368263 0x6a238c8f50035)))))) (q (q (q (q (q (w 0x1c3400d43998732 0x72600281c888e7 0x45e00d8005022d 0x10a2240c57513a1) (w 0xf7c00d4429800a 0x12160028ac087bf 0x1702243ca7b0035 0x291c00d44918aea)) (q (w 0x128e0028bde893f 0x6a252c0050ff9 0x1454c44b593ce 0x109600284248977) (w 0x219a260c00517c9 0x1432844c5800a 0x1366002872289ab 0x115226dc5750ca5))) (q (q (w 0x1fea22ac01b000a 0x131c00d44dd800a 0x13a65f3801a898f 0x6a268c00509a1) (w 0x1c6c00d42138426 0x13de5f8801a89d7 0x13ea280c0050e29 0x1457e44fb800a)) (q (w 0x51600281448a13 0x2eaa241c0050905 0x191400d450b800a 0x14664c7801a8a1b) (w 0xd82290c00517fd 0x2f0c00d4361800a 0xc5e00283168a4f 0x6a294c0051761)))) (q (q (q (w 0x2d6400d452d8ba6 0x14ee5e3801a8a5f 0x6a181c3030035 0x1421e453f8d2e) (w 0x151e0028c08887b 0x11322a5c0050dcd 0x17cc00d444d800a 0x123e002848e8a9b)) (q (w 0x6a002c0050151 0x24bc00d40a9827e 0x20e041801a827f 0x54200dc0970035) (w 0x125c5b9409780b6 0xea441541518622 0x4cc0a743a9905a 0x6042c241338156))) (q (q (w 0x125e267895a8303 0x20b441589b51009 0x154612a828a899f 0x13ea2a9c1670f51) (w 0x137c2f4455584aa 0x119c15644df85c6 0xab617a89f7121e 0x1d4a233c8af102d)) (q (w 0x14c17b455782fe 0x117c49382ee8ab3 0x1dd4159855888bf 0xcc4406455b82d6) (w 0x254185836d088a 0x16540a181470192 0x1774500810b09ea 0xb8c39d881d0076))))) (q (q (q (q (w 0xbdc16481670f2e 0x23fa27ac1610566 0xdcc26f830b01f6 0xb5c1a285f905ee) (w 0x3d216bc2e309d6 0x17dc15484df07ee 0xb8c16b855b0ab2 0x5b43cb87750ea6)) (q (w 0x179c407816702d6 0x155c40742d782c2 0x155e0b3816506e7 0xb5c2ca89310589) (w 0x3fc03980950bee 0xaa426f85e9068a 0x156c2ac881b053a 0x5fc407816105c6))) (q (q (w 0x5fc2ab879682ff 0x1dd40b5839a82ff 0x18ba0bfc16102fe 0x5fc16bc75302c2) (w 0x5941b9877482ff 0x58e3cb816302ce 0x2621b9c0c70689 0xbda1cdc16100a6)) (q (w 0x137e0b18161028e 0x24604881610216 0xdcc2abc1610215 0x5841cd80910126) (w 0x84084409182c6 0x29741eb437382c2 0x1114406844f0242 0x206c1b987b900b2)))) (q (q (q (w 0xb240a188051412 0x207406182f709ea 0x203c048808d02fe 0x2360b0816314a2) (w 0x15405880210f71 0x584046810a8123 0xdce0ab82f2811b 0x2340b084df0135)) (q (w 0x155c06383450aae 0x1cc2f4408d82c6 0x5221cdc08d02c6 0xd1439d80930122) (w 0x58c0b082a9055e 0x2461cd808d01f6 0xb14119845b0115 0x11941e18a6f088e))) (q (q (w 0x207440387b71022 0x1fa404e893102fe 0xacc40d829d0b36 0xe0c04685e90402) (w 0x205c1cf880f0126 0xd1404d88090646 0x40c064839b17f6 0x22e0b181610122)) (q (w 0x22c3dc8055029d 0xabc1a2873b0126 0x2440818bfb0186 0x58c0b0808d0736) (w 0xec39d81628117 0xd1417b408d8116 0x58c0b080c701fe 0x23c2f482f68123))))))) (q (q (q (q (q (q (w 0x234048815300e6 0xb5c0b181610116 0x23612580d68117 0x1dd42f3816b101d) (w 0x514402408b8116 0x15042fc4091901a 0x2c8459c416385c2 0xd1636981f485af)) (q (w 0x42a1cdc07f0131 0x2a1cfc8b10066 0x3a1e1c2a9055e 0x5ba007c7cf02da) (w 0x59c436416f8836 0x8cc11343d78f42 0x11964ab8627035a 0xb3c16581ed09b2))) (q (q (w 0xbb421684a50cca 0x220c41381110fea 0x59c3e6887d1076 0x22f416c42cb82fe) (w 0x15f2167c2bd04de 0x79c16cc49916ba 0x1a3416782c107da 0x6d40d986170dc2)) (q (w 0xa2c14d811d0232 0x19ec332825509b2 0xbbc38c82ed0c46 0x2004401857c859f) (w 0x1194370826f04e6 0x12940f381ed0c2e 0x36c0aa84fb085a 0x19ec38c82cf01c2)))) (q (q (q (w 0x95417682ef0cca 0x1e643d5894d04df 0xb2c3c887a50f36 0x2b20bfc17f0bbe) (w 0xa2434380cf015e 0x2cc1ee40cf87ee 0xf72139c393051e 0x1741de87b90162)) (q (w 0x17605183990886 0xdfa046c5950119 0xe2417a80b18d5a 0xb3e48883108597) (w 0x86438381d30db1 0x56a10cc47311c6 0x1aac3588a3f1252 0xe4e071869d0f8e))) (q (q (w 0x115c18583e11039 0xd9c1c1839307ca 0x204426289b9022a 0x10bc04588070f6e) (w 0x36458e805d013a 0xa3416b830a822b 0xa3606c8b1d0a66 0x9fc26683070775)) (q (w 0x10ec2ca828d024a 0x24ac4628401076a 0x24c408a86d30dae 0x27406c82191036) (w 0xe4a08ac47700ba 0x24c42a389b9070a 0x201c3db88111036 0x17404e842f0116))))) (q (q (q (q (w 0x86617a890f08ee 0x131c10a849514e5 0x27741f281590432 0xe0c1bf427f85de) (w 0x125425b84cd0ad6 0x2fb2146cb1d0a6a 0x24c410c84c507d2 0x17404e808b1036)) (q (w 0xbd448786bf08ee 0x86427786888433 0x277413f828d0616 0x84417a82ef0d5a) (w 0xb2c40b81151026 0x88a08ac80500ba 0x45608a880f00ba 0x86651388470f2d))) (q (q (w 0x22bc176880f11d2 0xffc40b88050116 0x88e08a805d013a 0xc2c0ac8ad107a1) (w 0xad41118b1d09ca 0xc34189881301b2 0x45602e809d022a 0x2d9c55686f5058d)) (q (w 0x88e40d88071022 0x22c4048467101d 0xde01b810084ff 0xa3646284cd0275) (w 0x107415ac93505e5 0x8d611a841e8597 0x1d8a16bcaf305e9 0xd9e3a98761136a)))) (q (q (q (w 0x52a1c9c4230ff1 0x2e8c21c414b82e6 0x5ac3bf43bd92ee 0x21fc0b6825087c3) (w 0x19b43ad43e58ec2 0x16740fa43f78eaa 0x25e06680968803 0x76443d84231069)) (q (w 0xbd415b86430e66 0x1d845a4889e819b 0x107643f88711056 0xa6c12a8a71104d) (w 0xf940ae808b036a 0xbbc30e82f50c86 0x2014218881c87cb 0x10c6045880f101a))) (q (q (w 0x2e2221cc3e51299 0xc3426c82f50162 0x52a233c40b0163 0x122c21c414b80e2) (w 0x5cc06884090992 0xdba21cc0d108ce 0x1ab4231837f15ae 0x165418682f5019a)) (q (w 0x122c4f7840b01b2 0x10e409e847101ae 0x52c1d6830b02e6 0xc07680d101de) (w 0x10e41e58bd48873 0xb2417184890c8e 0xc2c1d682f704be 0xec0f081d503b6)))))) (q (q (q (q (q (w 0x52c0b981a5007e 0xc07680fd01de 0x1bc03582488297 0x52c5d08b0d0292) (w 0xc076817301fa 0x42c4f883c28297 0xc07681730296 0x5cc037814e8297)) (q (w 0xdfc595822683ab 0xbd417686ad0cca 0xcfc186831d0493 0x1c41d286470616) (w 0x7744a6814f091a 0x8ac0ea800b1122 0x3ec0b980ef05ee 0x52c06480c701f2))) (q (q (w 0x9220eac00301da 0x8ac0ee833f061a 0x2f2c110863283bb 0xd645f0848506ce) (w 0x199417789dd0dda 0xe4c5c0433f85da 0x10c420e841f036a 0xbb43218665067e)) (q (w 0x27540f184cd05ea 0xc06881c103ba 0xe944a68b0d05c6 0x7760b9848d0c8e) (w 0x2c340ee831d0655 0x7760b9848d074a 0x1bb41aa81fd00c1 0xdf456b884a863b)))) (q (q (q (w 0xd0417a86ad06de 0x191c03d81fd00c2 0x143c058873483fb 0x7f41ab806106ee) (w 0x191c1d2807b1626 0x19942118b8080c3 0xbd417687f90c86 0x18420e841f036a)) (q (w 0x774185831d0862 0x253403d848d0c8e 0xb7c171817301a2 0x3e407d80ef161a) (w 0x51c00180ed0192 0x1852030c14b03aa 0xa840508203057e 0xa6414d8229044e))) (q (q (w 0x9ac416407b80ca 0x29f4110822f0956 0x78c266823f0376 0xbec03d81ab0366) (w 0x2e24309801306fa 0x1994311836f09b2 0xbb4356861d0e16 0x70c17a82ef056e)) (q (w 0x4e17184310592 0xdfc4258beb1061 0xadc18686ad0e66 0xb24009829705ea) (w 0x21d2009c38305c6 0x82c198895f14ca 0x334399836f08c6 0xbd42ca82b70d5a))))) (q (q (q (q (w 0x253428b80130bb6 0x123402c897b088a 0x9044c18093012a 0xb7c586814700c2) (w 0x3240ea82c905c6 0x3440a580fb01f2 0x3b40b980ef0086 0x43426c40138006)) (q (w 0x186045825080b3 0x1ee08680d109b1 0xfc18540138026 0x70423781e3027a) (w 0xec1d54095893e 0x1bb41a3403f807e 0x78c06481c10616 0x14d404a803f0216))) (q (q (w 0xc510894f0ae2 0x90c17b82e302ea 0x42a01fc173055e 0x25618589ef07ea) (w 0x794030846d0839 0x1bb41bb85170706 0x186038853506ae 0x18425083e5076d)) (q (w 0x13cc0f08095170a 0xb8c598803f09ce 0xabc121825f05ee 0x5d44a68173034a) (w 0xc0208acc80e3 0x2541828078812b 0x91c11e800b018e 0x1e658681731742)))) (q (q (q (w 0xf0c037807b0291 0x1c4586807901f6 0x3bc07681730026 0x4ba009c0d10006) (w 0x1a443de8551051e 0xbac3dc8195053a 0x4c06880eb02e6 0x8744d3407181f6)) (q (w 0x1640a4407980ee 0xb7c09b817500f2 0x1c407780211162 0x3f407d817301a2) (w 0x19ec176405985e2 0x67a03cc29900e3 0x2a544b6407b81d6 0x5dc1238b84812b))) (q (q (w 0x25b429a84f88163 0x3b611e899e819b 0x3364b685430199 0x3e6184835306bd) (w 0x1dc17b82b315f5 0x5c11b86c105be 0x1a5200bc5350612 0x4ca0a4c6d9083e)) (q (w 0x8ac4a6814905b6 0xd5c1b6856f0572 0x5c5be851706e2 0x5e29a83090e7a) (w 0x69c16d8a61029d 0x27841b6851706ea 0x8420a4c535060a 0x18419b84130212)))))))) (q (q (q (q (q (q (q (w 0x7ec00180090026 0x7840ef8b07129a 0x8dc4b6856d0346 0xe841b685170292) (w 0x14d4182801713c2 0xf8c5944003944e 0x132c28a830d0682 0x2a940038b7d0f96)) (q (w 0x1b04005818f001a 0x3e200bc53509fe 0x67c02c834307e2 0x2bec1b6804903f2) (w 0x3b417b821f0156 0x5c11e82df00ee 0x5e29a80030612 0x15bc17b83a100ad))) (q (q (w 0x7ea024c2db034e 0x53c015851704a6 0x13fc1b683750ad2 0x15e16d81a70a6a) (w 0x2df428b83710265 0x14d4028853503f6 0x2a402b82db034e 0xc00b8049034e)) (q (w 0x16c0ff40038a6a 0x25a00bc2df029e 0x5c0b981ff0012 0xb7c03b8543043e) (w 0x2c1c5cf89cb154a 0x10b2024c4a10612 0x44428540518222 0x5840bb817d0f46)))) (q (q (q (w 0x16e033837e80af 0xe02030c1290299 0xbe441b8067859e 0x58c5c6409785f6) (w 0x3b606c83d08153 0x97c06c81a50055 0x52e08f815a8293 0x1daa0bac3230add)) (q (w 0x5ac0b4888902f2 0x295418541699752 0xc144d58aa08383 0x70429c813f1482) (w 0xa4a09fc0d9053e 0x364004817b0a5e 0x97c0a0814883ab 0xedc0d28a028283))) (q (q (w 0x4f40e083050282 0xfc40ea80d907a2 0x52629d81c08283 0xd0c0a485350281) (w 0xfc40ea819100be 0x17e06c81491266 0x5241ab84f70425 0x17e09f805f01b2)) (q (w 0x29c0df81a31561 0x5ec29f80ad096a 0x24cc1f8805f0322 0x255a02fc0d90292) (w 0x29e04b8031008a 0xe7418383cb13dd 0x50628f8400827f 0x20e04180bb0875))))) (q (q (q (q (w 0x2fa05dc06912bd 0x255c22541498b2a 0x98c32183870296 0x64604b82f5072e) (w 0xe0430783870d3d 0x94435680e106fa 0x11aa0e0c09705ea 0x7561f880270642)) (q (w 0xb020eec4a311f1 0xf4c18541e18592 0x16a0f1c44301f2 0x103a02dc2f50d5a) (w 0x25c0f841f981d2 0x604b800083e3 0x18620fec0970c2d 0x25c06e41ff812e))) (q (q (w 0x84e04b865481bb 0x1a7211bc0970f8d 0x25c305423f812e 0xa3e04b860e84a7) (w 0x37a149c0970d99 0x25c35540df812e 0xa7e04b8750852f 0x255a15cc0970829)) (q (w 0x25c39442cf812e 0xbe604b866885e3 0x49a17dc09708b1 0x25c0d84127812e) (w 0xc1604b84188363 0x120a183c0970721 0x25c1b04309812e 0xc5e04b8316863b)))) (q (q (q (w 0x9aa002c0970009 0x25c225426b812e 0x34e04b80d28643 0x1192195c097091d) (w 0x25c1374331812e 0xb14046828a812f 0x260048012811b 0x1302009c16d010d)) (q (w 0xaf4112408782ce 0x1d7411a887e84df 0xcfe31d8344866f 0x21721a2c0f71175) (w 0x90411d87e71162 0x1dac01980750126 0x58444487d302da 0x21ac185848d06af))) (q (q (w 0x1e3c29d81611236 0x246a1acc02302d2 0xd661ac80230b36 0x1f9444a80971069) (w 0xe84180435f82ce 0xc041af88ac8603 0x1234444816d0ed6 0x1a4c055430182c2)) (q (w 0xd5c049891b0076 0x1d40b5878f02c2 0x1f4c444816d0ed6 0xd64180894c86af) (w 0x227c19488ac8603 0x1fc00c83450162 0x1dac3e98357129a 0xbbc4ee88a702da)))))) (q (q (q (q (q (w 0x179c444881d0602 0x89200cc3591166 0xe241be818b0a06 0x8ac12388ad129a) (w 0x199438589110032 0x229c17682b70622 0x5b43b588590602 0x662f38889103a)) (q (w 0x176c08282890921 0x1e3c00c82b3081e 0x5842f3888902d6 0xc7c48d401986b2) (w 0xa2606480af0616 0xc2c00f83cf1235 0x103c144803d0206 0x640b087d30826))) (q (q (w 0x5a43c78161091a 0x1ec451388888033 0x643b5816502da 0xf61a681f28033) (w 0x59616080450585 0x5a616882050379 0x38415282530c4d 0x23f40b4834b013e)) (q (w 0x32c211866d088e 0x29d4266851d0242 0x1d2412385710ade 0x1ccc0fb83830716) (w 0x190c4fb890f0c46 0x1e2417a82ed056e 0x1e343b787830e26 0x1e3c3bf844f0116)))) (q (q (q (w 0x32e0b68764813f 0x5a606c8565080d 0x7ce03982e702a5 0x12720fbc3891349) (w 0x19a102c44f067e 0x4340e440678626 0xdf41b183be8513 0xb9e17a86ad070a)) (q (w 0x98a073c28f01cd 0x8da147c2370842 0x52c16781910842 0x12a180c2f50c86) (w 0x3cc14d431f81aa 0x3ce33d82551002 0xcc2194c52d15f5 0x129433282cd03da))) (q (q (w 0x25c26c82ed085a 0x2b742b743318116 0x1e2436e853704ba 0x4842aa87870662) (w 0x80411d894d0eee 0x1dfc3b787830116 0xb6c0124201826a 0xcfe39e8b230556)) (q (w 0x25c19882d10859 0xac417b43318116 0x48419843458482 0x1e244a687770697) (w 0x1dbc3c18201067e 0x80609a86e90efe 0x5ac01a8b5b090e 0xdcc3c7433f88ee))))) (q (q (q (q (w 0xd3616482e30eee 0x58419f8b23068a 0x2d6c10086e90efe 0xcfe23b816b006a) (w 0x69c16f80730651 0xd40b08201067e 0x5ac5ad84770dd2 0x8064bf8b82834f)) (q (w 0x1dfc120834d05ed 0x14741a18786867f 0x1f40c58bf90682 0x107c3c2877b0712) (w 0xadc17a870b0d5a 0xbdc4a6822b0efe 0x2c8c16d80250f12 0x58401a808b067e))) (q (q (w 0x2d6c37481a70402 0x2c6219fc16b08ee 0x10dc0fd835b021e 0x147403a806b081e) (w 0x17e42fb8afb01a2 0x1dfc3bd84230e9e 0xb8c4a685190402 0xed40e441fb8eee)) (q (w 0x190c37d81fa8687 0xd40b082f50622 0x69c5ad84770dd2 0x35a0fdc33f02d6) (w 0x2db213bc28304ee 0xed41444283892a 0xa261408277029a 0x11d40e4810d0299)))) (q (q (q (w 0x35a1a2c3b5027a 0xd145b289ef05aa 0x2c8c0ef81d3096a 0x1ab45fc87870512) (w 0x1dec04f82f508fe 0x2d6c0d3820102c2 0x1e3c227833f0dd2 0x5ac01a877f03f6)) (q (w 0x27e19f82eb08ee 0x48412a844f0765 0xb2417187770f1e 0xab4070855083f7) (w 0x4843c6876f0f06 0xab6198894c8513 0x1e244a6834b14e9 0x11dc3b78783004a))) (q (q (w 0x22c5ad81fb026a 0x1dbc3c182ac804b 0x48404f8b5b026a 0x5ac23b80350efe) (w 0x113c144877a855b 0x15543c387670f1e 0x4841568789129a 0xa740458b5b03f6)) (q (w 0x69c3c6809f004a 0x5ac23b80350efe 0x1343c0402594ea 0x94c2568626806b) (w 0x9540f381ed0afa 0x7b4178404d8312 0x188c16183a303ce 0x232c14c409f85da))))))) (q (q (q (q (q (q (w 0x5ec051812e834f 0xa04413855104ee 0x69e06c81a683f7 0x154417680bf0cf6) (w 0xb6c0fd82f684ef 0x221c10082a71276 0x2eb20fdc03501aa 0xca2100c2f71706)) (q (w 0xbac49d80730aa2 0x7ec100829d0556 0xd406a8161104e 0x9aa0fdc08b004a) (w 0xf411282090576 0x1254425850702be 0xa6446581b30986 0x199433d86230df6))) (q (q (w 0xbd417683110c86 0x21f441381ef0a12 0x2534440803501aa 0xa740ef81d30562) (w 0x2e74250403d8386 0x141258883076e 0x69443e87cd0a12 0x220a135c8891102)) (q (w 0x1f3404585d1000a 0xa06444888110fa 0xa04284825504d5 0xf417b882705c6) (w 0x2534012808b02c2 0x69c1db403d83f6 0xa9c12582550cf6 0x354443850905da)))) (q (q (q (w 0x14742ca81d8834f 0x12e2135ca41017e 0x36443f88cb13d6 0x1ccc4ee826b092a) (w 0x95444482b705de 0xbb20d1c1a30496 0x2c4c140c8cb148a 0x3544a681a70346)) (q (w 0x6940458025006a 0x58417b82e30592 0xf40fd8025104e 0x1e646580788347) (w 0x74c4138551096a 0xf40d1829d03be 0xd404580d503f6 0xf60bc894d004a))) (q (q (w 0x222203cc0791299 0x68e44084eb000a 0x21f43e6807903aa 0x253444188270aa2) (w 0x8ec120893b048e 0xbe40f38626834f 0x25c12a83310572 0x221c24381d38116)) (q (w 0x440d382a70546 0x220c43e87cd026a 0x209c49d826701aa 0x91c120823b02f2) (w 0x9401a894d007a 0x6cc07940118116 0x221c24381d305da 0xd404582a70546))))) (q (q (q (q (w 0x2534441887d0f9a 0x3ce012882704ce 0x220c43e87cd0345 0x102423541a3904e) (w 0x1e40d1808300be 0x6fc0798551090e 0x24ec06a88270022 0x91c120823b02f2)) (q (w 0xd40458135007a 0xaa008c94d004a 0x179c564402581b2 0x123437440118022) (w 0x1eaa008c1610022 0x672015c7b1039e 0x136201ec0eb0012 0xf40844079859e))) (q (q (w 0x4401d82af1776 0x2e6409b40f382c2 0x7cc3f880ab01fe 0xaa42fc89b7043a) (w 0x113c41a890b05ee 0x23fc1854179904a 0x3ec049809900ea 0xbdc09780c901fe)) (q (w 0x30c0f9800c8133 0x53c035807e833b 0x67404c859b1732 0x67617182f70552) (w 0x53c15480730fcd 0xb7c3f341a385ee 0x3a400c41a785b6 0x26200ccb9900aa)))) (q (q (q (w 0x1f9c00c80730156 0x69c17b81a30552 0x58400880f3033a 0x2ac02a80988033) (w 0x4ce039814f0266 0x2e1c17b82a916aa 0x24ec16f81328347 0x68c22782010552)) (q (w 0x58400885e70032 0x166c0cf401981e6 0x4cc458807e8267 0x1fe095812905ee) (w 0x1b7c02c89e3032d 0x253419885550d32 0x26dc139868f030a 0x4d40458aa51162))) (q (q (w 0x4a408680110552 0x2fd40cf41a38256 0x4a4095807f0346 0x58417b801901e6) (w 0xcd41cd407f8022 0x3ec458830b0826 0x1cc03580c901fe 0x1fc0a78b9b00ea)) (q (w 0x1ae0b0801105ee 0x176c12a83c109b9 0x10b203ac3b50922 0xbac03a8443021a) (w 0xb7c55289b704e6 0x1ac16482e305b6 0x66079808b0032 0x1b7c234852b027d)))))) (q (q (q (q (q (w 0xacc4a685db0656 0x1c0c2868f04aa 0x1ac52e8a8080d7 0x69c55289b704e6) (w 0xb6c16f8b0d0d26 0x22c00882c905c6 0x1372035c01901e6 0x9542cb828b122a)) (q (w 0x16421a4075936e 0x1f9c04b86990bee 0x1a3c0c2894d00ea 0x26dc0038a8104e6) (w 0x4d404583c3154a 0xaa4159829d01e6 0x440b0806b05ee 0xcc099813680eb))) (q (q (w 0x4ac0a7407f833e 0x4403a807300fe 0x18203ac16100d6 0x4403580750186) (w 0x2e4207406182c2 0x30c0068073177e 0x1c7c552406b81d2 0x67404c83b71732)) (q (w 0x4bc064840f0226 0xaa403586910566 0xd0c238407585ee 0x248c090894d0662) (w 0x1ef40ca868f030a 0x2402c87cb033e 0xaa4035807501d6 0x584008813505ee)))) (q (q (q (w 0x1ae030801901e6 0x57a016c1210059 0x34401684110c7a 0x12ca016c9b70242) (w 0x188c39989bf0292 0x2a9433686cb0d86 0x2bdc03ac9b70242 0x28240d3893b005a)) (q (w 0xb6c16f8693170e 0x18403582c905c6 0x3cc2f3808b0032 0xb60758a628033) (w 0x18606380e90209 0x1840d080090209 0xb615480c7005a 0x142ef8b0f0dbd))) (q (q (w 0x4d40458273012e 0x1a3c552820d136e 0x1c006800b030a 0x4841a180ac80c3) (w 0x85c55287e7089e 0x1ac3518b2880d7 0x1845aa81210662 0x3449d868f030a)) (q (w 0x26dc5ba800b000e 0x442f38135005a 0x91c11580f302c2 0x3600c894d0476) (w 0xcc403a83b50159 0x6145aa8121089e 0x1c49d80610d1e 0x69c4db8b75154a))))) (q (q (q (q (w 0xb6c58686931412 0x253400682c905c6 0x3cc00c82470476 0x3609a85e70116) (w 0x6635a81671275 0x92c12a817b01ad 0x177c16985c307aa 0x5fc011402d8222)) (q (w 0x3a4016888902c6 0xbdc159808b079e 0x209c00881610476 0x1514185402382ce) (w 0x260c04d821f066a 0x102c0cf80fd00da 0x2202016c029081e 0x43c09c85050a42))) (q (q (w 0x28c1eb85f70392 0x5fc224802d076a 0x4444a6801102c6 0xbdc3488167104e) (w 0x212030c1610476 0x95408b886d0146 0x1843e982d307aa 0x59c41381110046)) (q (w 0x3444880190116 0x28b2011c0110bce 0x3f403d851d1306 0x14ec23f847b0b8e) (w 0x165447d82c50276 0x177c14e816101ae 0xadc39987270da6 0x1ae3388b1480c3)))) (q (q (q (w 0x1ac0fc869100c1 0xbdc159829d0116 0x19ec00881610476 0x95426e406185da) (w 0xef41eb406b89e2 0xed4035806d8146 0x177c17a89f700c2 0xacc3d787a30116)) (q (w 0x5843cc823b05ee 0x179c00888910032 0xb12030c023001a 0x7242ca806b88f6) (w 0x28c1eb85f71746 0x11240164075876a 0x1d420780e908ba 0x1843d8816302fe))) (q (q (w 0xacc3d787a3053a 0x640b0823b05ee 0x342f380111122 0x31450440238046) (w 0xb64c9810b0892 0x972030c2e90076 0xba203acb8d16be 0x179c006802302fe)) (q (w 0x2662a9888080ff 0x2642aa89ad104d 0x3141fa80851746 0xba403a89930216) (w 0xec157807f129a 0x4404581610032 0x1d601185e7001a 0x1e9412a832b1299))))))))) (q (q (q (q (q (q (q (q (w 0x22c0b389ad0f22 0x1e8c028882680ff 0x22c04c807f00a3 0x1ab45ec897880ff) (w 0x1440b3879d05ea 0xb2403f856f0706 0x1f4c10d823b0116 0x1d4170800d0bce)) (q (w 0x2145d140c58046 0xe742488331079e 0x1eac15985db129a 0x26b43c887a50056) (w 0xb84006801102ce 0x144062802300ea 0xb2400685e70116 0x18400c40518046))) (q (q (w 0x584008800d00a2 0x18601185e705d6 0x26ec4bb83410731 0x1e8c04c84630a92) (w 0x153203ac7d31106 0x28c1a988c315da 0x45c46f886d0972 0x125443f88cb16a2)) (q (w 0x1d44bc84510112 0xb84107821b0fa6 0x4444a682eb00c2 0x343d18883104e) (w 0x14401182c90bce 0x125452784bc80c3 0x55c1eb82730146 0x2d4417981b511be)))) (q (q (q (w 0x22c04487a7129a 0x25da03ac1670f56 0xb2c53286230e1e 0x1f4c03a809905da) (w 0x179c170820f0436 0x59c3d589ad0592 0xec157802c80eb 0x1d400cc01905d2)) (q (w 0x34008816100c2 0xb602880230bce 0x6e420584bf13dd 0x2cdc2b78323027a) (w 0x144011821b0ada 0x14400c802d048e 0x3400881610046 0xad40de40198bce))) (q (q (w 0x25dc191856f0a3a 0x8e06b80a3027a 0x15c40318ac300fd 0x176c01183230ade) (w 0xa1c14282790fa6 0x179c00681a50592 0xaa412382f705ba 0xb600c81610022)) (q (w 0x1464bb83cb07f1 0x297444381670f5d 0x176c011802d00a2 0xa1c14282790fa6) (w 0x91c17b82c905ba 0xaa42f3800d02c2 0xf5a011c0110032 0x35c17980a302ae))))) (q (q (q (q (w 0x1f4c0b389ad0056 0x35c051886c805b 0x444179842d08aa 0x22c01687a3104e) (w 0xb62f387d30592 0xb2028c1670f55 0xb7414382790bb6 0xaa4006816105ee)) (q (w 0xb601180110032 0x1b2028c0511105 0xa0c3d34061876a 0x18404180c100c7) (w 0x144fb89dd0aa6 0xac3d782f505de 0x8c028808b0bb6 0x1e943c889ad129a))) (q (q (w 0x4400c82a902ce 0x1b600685e70fa6 0x18404180630159 0x144fb89dd0aa6) (w 0xac3d782f505de 0x1e444d680510116 0xae3e981670f4a 0x13740868ab71745)) (q (w 0xac05b82550662 0x22c036859504fa 0x25342f3802300a2 0x59c3d28791135a) (w 0x13aa015c019001a 0x64015805182fe 0xae2f3800d0046 0xbb418e8665044d)))) (q (q (q (w 0x44402887d305a6 0xac43e87a3104e 0x8c11580190116 0xb44a685e7001a) (w 0x189c17c8078801b 0x7b40f381ad0366 0xbb43328225044e 0x1f3443e88270033)) (q (w 0x253411582670116 0x58415482db05ee 0x442f3800d13d2 0x1d3400c87548047) (w 0x99c045816d0ebe 0xbdc115894d0046 0x179c00689e905b6 0x8e0b080110552))) (q (q (w 0x3ac4588037000d 0x3a4004800e8057 0x179c00689e90022 0x4040ed82f6805b) (w 0x1b242064037855e 0x3c05c8037131a 0x54c0278795005a 0x27a40088161029a)) (q (w 0x41201bc5e7001a 0xac0168693055e 0x344f4803705be 0x58400880230bce) (w 0x27c07084d8809f 0xf0c0824051904e 0xac016804f001e 0x344f4803705be)))))) (q (q (q (q (q (w 0x58400880230bce 0x4ac094800e806f 0xbac082404f93d2 0x58416f802b005a) (w 0x179c00689e90022 0x261c18540618046 0x1dc0818039003e 0x54c02780eb0056)) (q (w 0x58401b8061029a 0x179c00689e90022 0x334185402b8046 0xbdc15783f110d6) (w 0x2b84003403781d6 0x58401b82df05d6 0x4401580c90046 0x17142f3800d13d2))) (q (q (w 0xa3439c40398bbe 0xb24586820b007e 0x150c00b821e807f 0x1bc47f830b0006) (w 0x3c01f82f70786 0x3242808039005a 0xac061816104be 0x179c00689e90022)) (q (w 0x5b449d40178046 0xe6121823d0eb2 0x1e003800b001d 0x55409d82771409) (w 0x22c15b80510e4e 0xbdc164882710fa 0x253400381c3055e 0x30c0b0803904be)))) (q (q (q (w 0x4401580c90b86 0x17142f3800d13d2 0x114c11b400b8046 0x13644368333059e) (w 0xfbc086812b0276 0xadc162814f0e4e 0xdc007804300de 0x1f3443e800b05be)) (q (w 0x3240b0801700d6 0x8c01c802b0186 0x442f3800d13d2 0x2e2ef808b0b8a) (w 0x8c43128bb300a1 0x1f3417680190c46 0x5e4a6875d104e 0x35c051816d0e05))) (q (q (w 0x97c04585e5002e 0x27a4008802b0186 0x177c01185e7001a 0xc0244037895a) (w 0x1fba01fcb370616 0x2a9404a84130a86 0xb2417b82af00b2 0xedc01f851d037a)) (q (w 0x97c06482b70e66 0xac06181610072 0x179c00689e90022 0xdc2ef85c50046) (w 0x2c2cb85a3006f 0xac06485df0b86 0x179c00689e90022 0xda005c0230b8a))))) (q (q (q (q (w 0xac06485c30b2e 0x2c15085c50022 0x344f480230bbe 0x49201bc08b0bce) (w 0x76423d851d0d8a 0x1c9c39980370416 0xa7417b82c9056e 0x3401180390016)) (q (w 0xa6a01bc1610bce 0xae433d81550442 0x1f3417680510032 0x5c12a882710fa) (w 0xb2401b887d104e 0xa7415282a105ee 0x3242ef85c30016 0xe44a681610056))) (q (q (w 0x179c00689e90046 0x2e04585c50022 0x58c17b82af000d 0xe44f4816105c6) (w 0x22240b6876a802f 0xbdc16f8006806f 0x2c21f82b31662 0x58401c8017006e)) (q (w 0x4401580c30046 0x2e2f3800d13d2 0x1a24159803d165d 0x104c00f833c802f) (w 0x2403d40398212 0x1a2400b80070072 0x30c01181610566 0x344f480110056)))) (q (q (q (w 0x3ac01640178bce 0x1c0c1fb402d8022 0xfe1aa8444807b 0xbd44fb816d0079) (w 0x1444a640438bbe 0x209c436812110fa 0xb240a1803f0086 0x1040e181db05ee)) (q (w 0x104c1da83390616 0x42404580c9081e 0x30c0078161005a 0x344f480110056) (w 0x7c20940418bce 0x440b081090082 0xb3413a401f805a 0xbbc150824d0b46))) (q (q (w 0x1f3443e88270032 0x1061bf8ace8033 0x191c17a82490d5a 0x342f3800b07e2) (w 0x10e0168413061a 0xdfc0a7885f15ad 0x58417a86ad0c8e 0x3c037830d13d2)) (q (w 0xbac01684130086 0xabc003894d0016 0x4401580c3003e 0x179c00689e90046) (w 0x253445b8018800f 0x22c00b843f017a 0x3400580071106 0x209a003c02b0bce))))))) (q (q (q (q (q (q (w 0x4d4045805f012e 0x21f43e6802d13d2 0x1c4a6800b1106 0x209a007c5e7001a) (w 0x22dc008c88103ba 0x3c19b4017929a 0x220c006808b002e 0x3e4a685e70016)) (q (w 0x62a00bc2b70e15 0xc341fb847d0082 0xf742078413076a 0xbd438586ad13ee) (w 0xb42fc851d056e 0x32c3af8755012e 0x4d40b6874d0016 0xb8c007894d0116))) (q (q (w 0x34003803713d2 0x2e43ef40078bce 0x30c1e7840f0616 0x81c0de400b81d2) (w 0x6ec0e8819b08fa 0x16843f180df0426 0x29bc2f181ba801b 0xa84092800d072a)) (q (w 0x24d43858727054a 0x106c17982b7088e 0x3e061810a801b 0x3c084802101dd) (w 0x90401d80070126 0xb7c16d8b25055e 0x51c085400f82c2 0x2c94157803b001e)))) (q (q (q (w 0x3e0b082db05be 0xaa417b808f1599 0x22440b08073164a 0x3bc0824019801e) (w 0x2c940638b83073e 0x224400381611706 0x5840a9401f801e 0x1b7a010c00f0032)) (q (w 0xdfc02a830d0676 0xbd444b86ad029e 0x21444508ad302de 0x4dc04d83830646) (w 0x8ec01080c901fe 0xacc15488a5164a 0x2740b0801f053a 0x640078891000e))) (q (q (w 0x58400780190156 0x3c0b58786801f 0x3c0b68762801f 0xacc383400f8aa6) (w 0x21cc05189a48033 0xe24416800f040a 0x229c38388511142 0x20b200fc2b30a7a)) (q (w 0x27dc0d883e70cda 0xbd41e6832f06d2 0x3c446872d0e62 0x9cc43980bb01e2) (w 0x14f4453801f0942 0x176c2ca85c507f6 0x24540e4401f8566 0x243d44021864e))))) (q (q (q (q (w 0x3440748a070dbe 0xed420780238052 0x190c416825509ba 0x176c2ca801f05ea) (w 0x7e40a800f0566 0xa407480090dbd 0x28a44534009881e 0x241da899b09ba)) (q (w 0x20b412a82f3132a 0x20b442387a9102a 0x229417688e9001e 0xed426e4029803e) (w 0x98c139895e8057 0x9cc47b402d801e 0xbd43218029001e 0x10a418040378942))) (q (q (w 0xee15b86d30262 0x2f2400480e90259 0x21cc05183dd07b6 0x1f5421388510076) (w 0x229440a800f111a 0x264168029003e 0x3c00488af10a1 0x58c2758b248013)) (q (w 0xc9c25f865a8083 0xf6c1cc810d09ae 0x104016895f0146 0xe5c13183831802) (w 0xb601b8029001e 0x21cc051802307b9 0xb421388510076 0xbd432180091142)))) (q (q (q (w 0x2054007888d0faa 0x20b4014801f114a 0x3c02588508013 0x2054004886301ca) (w 0x7e08684d48013 0x1e1c40a800f063d 0xc9a004c8510012 0x11c21240238236)) (q (w 0xffc1bf4029808a 0xde0048880805b 0xbf40ad804700cd 0x2444219838717da) (w 0xe5c07188e9124e 0xbb4177831104c6 0x21b201dc3130976 0x3943e14041918e))) (q (q (w 0x213c45788988087 0x6240c382288093 0x146498827e809f 0x15607281151011) (w 0xb202cc27103b1 0x7fc37140618d5a 0x25ca033c49b00c7 0x14439406b823e)) (q (w 0x20144dc830080db 0x243c21488291066 0x1d6413806f85ea 0x344072805f0139) (w 0xcc05a80ee80bf 0x4ba03bc10b020a 0xd1c005811307ea 0x7d2005c171081e)))))) (q (q (q (q (q (w 0xc9203cc38508b6 0xbb417a88e90d5a 0x56429380ec80f7 0xe2c03d407f84ca) (w 0x12a4255898a80f7 0x8fc21083088107 0x57203cc0791372 0xf7404e408581c2)) (q (w 0x7e00f83268113 0x94407080db03fd 0x24e15f829a811f 0x48417c886f0c4d) (w 0x7ac2928506812b 0x7ac1048506812f 0xaec30884428133 0x26e086859703b2))) (q (q (w 0x22606880e50111 0x27e45581f7110d 0x63a010c44f0041 0x268c13d8aa30a6e) (w 0x138c00d80d9096a 0x1b3c17384608037 0x5e00b80828147 0xa7a041cbef1041)) (q (w 0x20d2055c11d0232 0x2094041873100d2 0x1cb41e38a0c816b 0x1a61fd8069106a) (w 0xc4c07283050809 0x7fc3598069013a 0x10a40a580850002 0x1b4c32186bf087a)))) (q (q (q (w 0x20b415b82f50692 0x1eec4158821100a 0x4ac01f40019052 0x21dc34d830a807f) (w 0xea034c25d163a 0xd041c0403b860a 0x28e1f780a2816f 0x9fc57a802d04a1)) (q (w 0xb617a86ad1012 0x123205cc1810919 0x39412840bb97ba 0x2e412840bd813a) (w 0xbd432180ba8183 0x2ee0608809100a 0x14341f984e90a45 0x50441740c18246))) (q (q (w 0x26dc11d83030106 0xdc062c4871626 0x113c41080130eaa 0x209c0608835104a) (w 0x234441740138176 0x113c41080130036 0x209c0608835104a 0x3143aa40138176)) (q (w 0x4c02f803709a2 0x20944108835089e 0x4e06080bb104e 0x176c5c184bf019d) (w 0xf41598689020e 0x21b45728b5500f6 0xfc420983b51722 0x27dc2438b13081e))))) (q (q (q (q (w 0x6e0688a5505ea 0x212c42c844f0cd9 0x103c00d83b51092 0x944068805f006e) (w 0x30400982f513ee 0x56a009c0bd0176 0x21bc43d8079052e 0x1b4c0a288790f92)) (q (w 0x6e17a8643056e 0xb8c0bb88910339 0x2a1c572875b0456 0x6c4a6849d11f2) (w 0x17c3f6800900f6 0x199417a864301c2 0x514424400985da 0x94400980bb0012))) (q (q (w 0x209403a88208013 0x2ec12880090f76 0x2604880bd0026 0x1e043c781210041) (w 0x16542ed82b315ca 0x1c6420783b50afe 0x104a009c0d105de 0x51443687d11806)) (q (w 0x64c06882f50d5a 0x4e12a80d50026 0xb240b9800b0071 0x10b415985dd0f3a) (w 0x212c5c4877b010e 0x39406a809d0026 0x2405d825101a2 0x41c05784da8017)))) (q (q (q (w 0xacc589840f07e2 0x35404e877714aa 0x208402580d101ca 0xb1a005c0090016) (w 0xc6c21085990772 0xa5c35086f7047e 0x21244dc803105ce 0x21e43e4886f10da)) (q (w 0x94407280e1028a 0x1c9c36980bb095e 0x260058009056e 0x8c1298321051d) (w 0x10a4042814b00ea 0x209c41288211372 0x2441487bb1066 0xbd436986430016))) (q (q (w 0x1b6a004c0bb056e 0xe0c57a838b09c6 0x24048400b9012 0xec41f784608013) (w 0x8e400b8005115e 0x266447c81ad040e 0x199c0e0835107da 0xbe408e86a50d9e)) (q (w 0xc41738847052e 0xe02002c94d009e 0x434209830d12ea 0x34417a86ad0062) (w 0x4e00480e5013a 0x103c20983cb0fdd 0x4e009804a802f 0x15f424c81ed00c5)))))))) (q (q (q (q (q (q (w 0x2164240832b0572 0x1c6412a87c1109a 0xb9407a401b85de 0x21dc17181730bee) (w 0x6c018810d12ba 0x35404e877b129a 0x12bc07280db01c2 0x94400988210012)) (q (w 0x6e00480890027 0x106c00f40218096 0x7c1ed809c803f 0x215c4258327021a) (w 0x2ec009801b0042 0x24e420740138012 0x95400dc2b30bb6 0x1200fc8270f02))) (q (q (w 0x1b4c21784af04aa 0x2141768665056e 0x27403d82f50c86 0x104c0418c02800b) (w 0x143bb82b30e0e 0x36c06a809d003e 0x2405d80d101ca 0xbbc38c82f50d5a)) (q (w 0x1dea002c04b0026 0x39406a809d0036 0x6e410825501a2 0xbbc38c800504a2) (w 0x22412840058026 0x1600480050027 0x1ee41aa8aef0061 0xfc400b840f07b2)))) (q (q (q (w 0xfd403b401f81a2 0x5f41ae8a170bd2 0x1d4c1bc84411636 0x88c1c1838b103a) (w 0x8442a384c50a9e 0x7c04e80511262 0x26e43938009095e 0x2ec40782b70da6)) (q (w 0x12c002881b1012 0x56a00fc0051012 0xdfc35788e915de 0xc341ec87b906aa) (w 0xfc400b8413081e 0xe5a00bc00b1012 0x5c04e82f500c2 0x2c404800901a2))) (q (q (w 0x1405d880f003e 0x5e00288090096 0x175428e829704c1 0x2354029856f0062) (w 0x151c17983831386 0x454071881500a2 0x202405d880f095e 0x206c04e87b7100a)) (q (w 0x24002801700ba 0x184025401f84a2 0x7c00582f5072e 0x202400b805d013a) (w 0x2ec0048005101e 0x2655b842a800b 0x286a005c2150bb5 0x7bc58f842503fe))))) (q (q (q (q (w 0x9200bc2f31386 0x4200fc4e512d6 0x12008c8f9001e 0x7408440218bce) (w 0x7626581d7004e 0x89447c84990099 0xbb433282ef0e32 0x8840f082f68047)) (q (w 0x9c42be40258456 0x9447c80230932 0x6cc0d682970dc6 0x188c14e80650086) (w 0x46430e87190cca 0x136417782ed0516 0x3940b084af04aa 0x14003809d0116))) (q (q (w 0x10ac1b188a88047 0xa44389830f062a 0x9e02382f50d7e 0x176c12b859509b9) (w 0xff418a82b3024e 0x11c013837f1046 0x136417a86ad00fa 0x209c1c4816714ea)) (q (w 0x20a43dd8821105e 0x27404580e50046 0x16a013c005000e 0x20c22f811b082e) (w 0x20a43dd8821104e 0x394011802709b2 0x14003809d0116 0x13342984027929a)))) (q (q (q (w 0x89c1d7838d0356 0x2ed441787f90eaa 0xbb438586ad0cca 0x8c41082b705ea) (w 0xb62011c94d004e 0xa5c0f381fd0dc6 0xe3c0b282c10232 0xbbc38c8255085a)) (q (w 0x6cc0c382ed0c46 0x9c13784d8804f 0x10c4a68025804a 0x18743328623053a) (w 0x58417782ed0516 0x954003809d01ca 0x2fdc1f040278116 0x4840208b55170e))) (q (q (w 0x9c002403982c2 0x208c0044027895e 0xe9c35f80f7138e 0x1d540af810d048e) (w 0xbd432180e502da 0x209c0458007013a 0x260028023004e 0xfd44058073073d)) (q (w 0x78c221830b0f7a 0x43400486ed01f2 0x29d4072816102be 0x5b43aa8247074e) (w 0x26b417a86430046 0x1c04e8027104e 0x208a004c0050116 0x117c41240198032)))))) (q (w 0x27404580e50012 0x9c4138a750032 0x2600280070046 0x188c33281610049) (w 0x394145829d05da 0xbbc30e804304aa 0x8e0458007013a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,616564870210582570302819483680),(1,1085496716571181213),(2,1892384),(3,1761313),(4,15503982707),(5,136903493353586),(6,20771641885507237005834917158242762785),(7,128649974784033),(8,91282533465969754106093601),(9,120404174102560),(11,2312459644815036283742985773989894),(12,72846304036467436132442170),(13,13651712074079436988439),(14,8523413684433599070361),(15,8892389116449197203570),(16,1892577),(17,517970036200431649),(20,58830448975883),(21,116006262300722),(22,8855446015029268627488),(23,128657559036018),(24,262170),(26,118207701319704),(27,15705309290),(28,4543799546274185100460133099773979),(29,67792960517181004277531823269826805792),(31,120410281844875),(32,123159932829723),(33,11437499287489785290790),(36,8855473039376483287072),(37,5301862422),(39,20267261987),(42,1058466316606431255),(43,1008894836948598843),(44,14020088505350335438901),(46,120410952581174),(50,30239724167190),(51,34458297014635613919461382),(52,5111783787106236703655983601369203),(53,2028466291749516060052333485318150),(54,38884340751521551012092130160604995618),(55,614047579294337508781272072215),(56,311),(60,1010265462141227400649450840096),(62,1504264404458922058),(63,1058472920723660914),(65,131947905556538),(68,120404174102551),(69,442401),(70,63473070155292609173970966),(71,1842002486446260234),(72,14630174752),(73,93693927983656080322551830),(74,539759690702924679678257225734),(75,13356005718149585920045),(76,13355924648405873598509),(77,7708231791210006797421539622346779),(78,1753174),(79,614090803299853242897495875616),(81,8275530156739506932704021003370524),(82,1085497818096500936),(83,14351814610967318495255),(84,139104396075234),(85,255045873415228716078413963291),(86,124258908258418),(88,1085480220675416200),(90,75264487690013444149821472),(91,183632065585222),(92,15099944983),(95,134155586650226),(105,2028481147634191950828891317288966),(108,129208120270962),(110,15090724729618878955530),(115,212942008510136900825406062598),(118,1058472920119132274),(147,222846737750257574251306500102),(168,517973337956999210),(173,19193397274),(174,19193397270),(175,19193348118),(180,8892389116445908598898),(186,1085497266796888209),(188,36225033005225416256262484250849943610),(200,2028481148239097785172451578347543),(203,129207784521866),(205,14905419600110310195234),(212,194621209362531),(222,1711436585126035516),(227,1612345298024603689),(232,1657386792527921200),(236,1711436585663037500),(248,264949393471234821048244518918),(254,1823976541990764550),(255,1841990940500246534),(256,554652754681563242751472050272),(261,1711436585662906428),(268,1288153192445952032),(282,508963386433069073),(290,127008761258150),(296,262166),(300,11289920813158069854226),(301,11289920815357093109778),(302,15436898419),(305,53332488683552),(309,940905462587521425004127207484),(313,124259512541298),(317,1062978719844090060),(320,69521499201562003577888790),(325,30790016974870),(328,48384350666807),(329,1824007879146037254),(331,1842004685469474822),(347,413),(348,309515235143798960622326333474),(355,931039717331005828323848421448),(359,1751930493898776586),(363,47834259308566),(371,53331616178208),(374,432),(375,420),(376,247605841542286926641138581510),(377,416),(378,428),(380,1751932692922064902),(381,15052993577442286829597),(383,29922832695026112912244742),(386,15052993577442018517068),(387,14315123814493300858897),(388,1010265462141132823407404638240),(395,284758551601791844287769075746),(405,309517352276634317415055220770),(423,12175256455500821782538),(424,12175328519691929477130),(437,14429634631),(445,120407060537458),(447,183623811194950),(448,183623744045126),(459,53332220182560),(467,1085494517279621265),(468,8634112117636982063142),(472,12987016787981905813536),(475,9298276030114096889970),(477,8671014676764995158130),(482,12470404365078758055954),(484,12470525977662262501394),(486,68727262249052),(495,8043744285425212391538),(502,481918149437308975),(513,1540279456911474710),(527,56628540211247),(530,58830449360938),(533,1540279456911474743),(550,12986944727089064566861),(552,9298240006267967348906),(566,56628540203050),(578,1360215745761771567),(585,132506251952273),(587,108203325485551235583762470),(588,194620672491619),(589,194621209395299),(592,15705358563),(600,157236001693728),(615,108207494967626950399967279),(620,213014),(622,63779392602162),(624,891425031574052344718489354278),(629,16980025458),(630,1035951069798907937),(653,6912663591),(660,53332488609809),(677,3154460710),(682,4243233054552609906714),(701,12323411414226354053199),(706,123705259122711),(744,9298280541963685331113),(746,128646484713515),(755,1843233),(777,131956025983003),(782,3449143),(785,3547451),(787,14315123789751604543522),(788,108202661326189092844003375),(793,1360149213027319825),(801,3514655),(812,14905446625006609326090),(818,3547439),(821,11326751249810657181730),(836,16712007833),(854,3514703),(863,3514711),(882,11585037213481465954351),(908,3449203),(926,16712081577),(933,85772108693537),(990,80273610948666),(994,14630174747),(1000,1080983763846643793),(1024,11437499272096421175334),(1041,1117015867252219962),(1059,157234122457117),(1096,103365435662481),(1105,563013732679901276),(1125,1035951066040360999),(1126,126458467762203),(1153,6789163015433339715729),(1156,1843353),(1157,103914385932346),(1190,46),(1207,126454307012635),(1210,14698102859),(1220,1035947767102824487),(1228,1360145915297783846),(1238,85768417001505),(1243,98967590600762),(1249,3416427),(1260,9298244509318241452204),(1262,3449191),(1287,16711360617),(1299,1843357),(1308,1053968764360220726),(1312,129758144512172),(1332,16980476061),(1335,544988887400505424),(1338,83569393745953),(1365,1396163716999209010),(1379,127008761233547),(1394,119856968712215),(1408,10469425179),(1422,1085496717980950733),(1429,126449072070695),(1445,1630433370859986986),(1449,1396163716999208998),(1451,563012083009732650),(1461,136354072559643),(1473,101166680875153),(1476,14630371355),(1481,138553095847963),(1489,14631010331),(1500,12322934004627232448591),(1509,1080990361922691111),(1532,1504261105521393743),(1534,1053968764360220730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2208675 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2600285e70011 0x5a007c00f1101 0x21bc036401792ea 0x4843098b9300ca) (w 0x96003809d01ca 0xbdc178829d1555 0x8ac119822f0366 0x444cc886f05c6)) (q (w 0x48408e8613004a 0x1994177861d02c2 0x22c003809d05da 0x6cc00b4025801e) (w 0x43408e81191332 0x136400bc2ed0cca 0x253400480e5095e 0x22c003809d001e))) (q (q (w 0x945d14027800a 0x39401384d9004b 0x14003809d0116 0xafc114403d929a) (w 0xc2c12281ab0536 0x394086844506a6 0xbb433282ef0c3a 0x39426c8007013a)) (q (w 0x1c04e80d9129a 0xf4002807f0116 0x2b1c0cb40478012 0x1f41bf8341061a) (w 0x184c5c480410fa2 0xbd435684d90242 0x1c04e808b01ca 0x2401e80d9000a)))) (q (q (q (w 0x6a404c403d808e 0xa5c33386e30472 0x5b40e281b305f2 0x10403280111332) (w 0xbb4332800f01ca 0x1c04e82f31386 0x394257802709b2 0x14003809d0116)) (q (w 0x253401e854f0012 0x4606c801e801f 0x36403f8b1d0615 0xc29b827a803f) (w 0x13640b08ba30072 0x7c1dd84e702d2 0x39400780d90022 0x14003809d0116))) (q (q (w 0x15ea001c03d0012 0xc41382f50d5a 0x39441084d9021a 0xc003809d0116) (w 0xed4046400f800a 0x208c006842b0b92 0x1eec41480e51066 0x27417a86bf104e)) (q (w 0x8ac0e8400d800e 0xacc2ec82f7099a 0x6f42ca82c9001a 0x58428f844f079a) (w 0xc4138a750012 0x22c15b87330e16 0x20c537400d800a 0x8ec15981791066))))) (q (q (q (q (w 0x13ac44883df1706 0x209400688351216 0x2740b0882f001e 0x5b43aa8009000e) (w 0x20b441389ad14ea 0x1ef2006c0050006 0xc2c01f80b10066 0x91c1d3802f06f6)) (q (w 0xc54035815e801f 0x10ac410844d061e 0xa4436986430d7e 0x3c41282b705ea) (w 0x22c072800d0032 0x20a40048007013a 0x1d5453a89ad0f76 0xc002882702da))) (q (q (w 0x41414e828a801b 0x2b406180b30496 0x72007c0d901da 0x10ac18688230566) (w 0x1afc00783b505ae 0x22c072816105ea 0x29d406c8007013a 0xc0028827135a)) (q (w 0xe0108009001a 0x205c2ea8b571039 0x227a002ca39102a 0x61c0da888b0656) (w 0x7bc00282550452 0x1e5a002c2ed0cca 0x544423851d14d2 0xec2004c1ef1026)))) (q (q (q (w 0x2cac04780490146 0x61c4658bcb036a 0x15541148111023a 0xadc36981ef0012) (w 0xbb433282f50c86 0xc01b80050bbe 0x6d40214005885e 0x1c04e808b0046)) (q (w 0xbbc30e80910013 0x1b944c48228801b 0x24002800d04aa 0xbb430e86650c46) (w 0xdc0f7800305de 0x9cc016809c800b 0x12844a6880f000a 0x2d2c222400d8006))) (q (q (w 0x12c4006400f94d2 0x25340028273013a 0xc25082f50c86 0x7bc2368016801b) (w 0x3404580e509b2 0xc2508273013a 0x164a68005006e 0x11b4466400d8122)) (q (w 0xbd4321815b03de 0x253401b8003001a 0x39426c400d800a 0x27404580250023) (w 0x2534002800d000e 0x15f41f583c4800b 0xdac1c0400d8b02 0xb9c14b86a506a2)))))) (q (q (q (q (q (w 0x344070801b009e 0xbbc38c82f50d5a 0x5e08e82ed0cca 0x660258b2b0535) (w 0x9c442b802b013d 0x79c0e582ff0542 0x6d4236841f1002 0x1b8c35b800d0932)) (q (w 0x4640278297002e 0x199438c84fd023a 0x274070842f05da 0x954002801901ca) (w 0xc4a682ef0c3a 0x5e17a864302b6 0x8ac17b82e308a1 0x79414e817d083e))) (q (q (w 0x8a4400875b15ca 0x2e8c4c482350536 0x253409088cd0c26 0xbb433282ef0c3a) (w 0x56c12a800304ba 0xbd43218005002e 0x12e45078b6a802f 0xa5404a849b0542)) (q (w 0xafc0f382330dc6 0x2b94236841f052e 0xbbc4ee861d01c2 0x1f240018989119a) (w 0x6e30982510242 0x56a00ec18d00cd 0x13f400b80130036 0xbd4321894d000a)))) (q (q (q (w 0x8ac4818200802f 0x15c08887a3083e 0x21fc44182350eba 0xd40688801053a) (w 0x27412a828101aa 0x18744a688cb0086 0x190c0ad800305de 0x6a00bc01705ea)) (q (w 0x5c01884fd0026 0x2022002c94d000a 0xc408687c50af6 0x203c40b82f50d5a) (w 0x1c40044005800a 0x15ec4274009929a 0xc17a86ad1132 0x24c2364017821a))) (q (q (w 0x39400b801b836a 0x18744a6808b013a 0x44002800705de 0x140458007013a) (w 0x274072801a802f 0x253426c801f800e 0x5c43f82ef0c3a 0x1c04e80e50006)) (q (w 0x253200bc0050116 0x27407288cd0036 0xbbc30e80170116 0x440018005000e) (w 0x140458007013a 0xcac007889e800b 0x26240da888b12de 0x4340908229030e))))) (q (q (q (q (w 0x19940f7855504aa 0xc17989c305da 0x2242368870802f 0x5c09082510037) (w 0x190c0ad800303de 0x2532010c94d05ea 0x34c07340239332 0x207402583090076)) (q (w 0x1e5c352800f069e 0x47408c87c5052e 0x204408681110242 0xd9415b86d30f6e) (w 0x270c0f7881302a2 0x6dc018800305e6 0xbb421286650046 0x204c4a681ef1472))) (q (q (w 0xe5a011c0030042 0x115c22d8307060a 0xb341f6826d0416 0x8b407180ab05f2) (w 0x1214128899901ba 0x2044409894d0ea6 0xadc399811d0f6e 0xbb433282f50c86)) (q (w 0xb4412c83ec804b 0x199c33782390332 0x266417c81fd035e 0x1edc40980e3090a) (w 0x17404e8119023a 0x3c40e82ed0cca 0x1e5c00182f31386 0x1f140f7810d0222)))) (q (q (q (w 0x2074012808102ba 0xbcc32189c3001e 0x1e5c02e809d05ea 0x153c08681110f8a) (w 0x844a681ef0006 0x1401b80310046 0xf9c1f482628043 0x66c13884dd078a)) (q (w 0x107c40081e70396 0x129c24c81b508da 0x7f437186b7001a 0x954070804f052e) (w 0x187408c811d0242 0xbb433282ef0e32 0x6600c894c801b 0x187400c80e50019))) (q (q (w 0x9544a684fd05de 0x3600180210062 0x71c0cd82a109c1 0xbbc30e89dd052a) (w 0x7415f81e70de2 0x21bc00d82cf03fa 0x2244c487c910e2 0x38406d8121023a)) (q (w 0x13f42a780030062 0x840068251129a 0x2dc288400d800a 0x26c14b851d002a) (w 0x37401d401580f2 0x5440d8069013a 0x1f14404804b05ce 0x1edc408810d023a))))))) (q (q (q (q (q (q (w 0x207415b87330da6 0x1ab4321825d0152 0x204c177871905ea 0x15412840158062) (w 0x543e2805d013a 0x840018005001a 0x5c4a6400d8062 0x16200ac80f006e)) (q (w 0x72c28986270a3a 0x79415e81e71002 0xae4399861d083e 0x222415b82ef059e) (w 0x253405482811196 0x21fc3e6887d023a 0x203c12a800304ba 0xc4002800d002a))) (q (q (w 0x540098040802b 0x36018800d101e 0x6a404b40098012 0x227c33386e30472) (w 0x6cc00782f9052e 0x26644b788cd035a 0x43400f8065044a 0x7bc045809d01ca)) (q (w 0xbb433282ef0c3a 0xc00382f31386 0x253417a864302be 0x394002854f006e) (w 0x5b40458007013a 0x292007c009001a 0x2c2ee817509de 0xb1a005c2470566)))) (q (q (q (w 0xa5c37886b70792 0x48418a830f05f2 0xa44201884f0232 0x1d84005889d0836) (w 0x1afc30e801f09da 0xbd417780650e4e 0x274072854f056e 0x25340b6808b000e)) (q (w 0x14004800f0006 0x4404e4005801a 0x14004c08b000e 0x1c400f4005801a) (w 0x1443f808b129a 0x340048003001a 0x208405a806e800b 0x1dda004c8250f76))) (q (q (w 0x20cc12880d50d12 0x20b42678497099a 0x20140da82ef13ba 0x22005c0031056) (w 0x209c072809d04e6 0x2c40280030942 0x944002882f129a 0x13ac44889b68013)) (q (w 0x228a005c8351216 0xed42ca842b08f6 0x2e0c00580ad017e 0x2d4c14d829d0496) (w 0xbd435f882d0942 0x20bc00182ef0c3a 0x2014003809d01ca 0x5b43aa8a75135a))))) (q (q (q (q (w 0x146c00288270012 0x1400188051056 0x152c18c81f08017 0xea42698257049e) (w 0x20a40da84cf0536 0x187441688051056 0x2c4a682ef13ba 0x24003809d01ca)) (q (w 0xc0028805105e 0x2084000806e8013 0x27413988250f76 0x209c250880501ca) (w 0x612880050006 0x64418b847917f1 0x209c3dd88291042 0x201417a86ad105a))) (q (q (w 0x1400180011056 0x8e417d85288017 0x73409381ff0cce 0x107c01481e9014e) (w 0x2c410803108da 0x6d426783a9065a 0x209c41587bb1052 0x153c17789dd105a)) (q (w 0xc0008bfd0012 0x1440280db01c2 0xeda000c251129a 0x27642e884cd099e) (w 0xbdc16d82e3136e 0xa64125829d1706 0x253412381b50536 0x5b44d680e50eaa)))) (q (q (q (w 0x40b08007013a 0xbbc30e89dd0012 0x2014001882b0942 0x1962000c005104e) (w 0x209402282030526 0xc4044846d083e 0x20ac3dd80e1129a 0x13f400288050006)) (q (w 0x19aa004c2510002 0x107c12d82030466 0x9a426c80a108da 0x20a40da829b0532) (w 0x274072882b0f76 0x20bc0048805000e 0xc00282ef0c3a 0x18a4410400b929a))) (q (q (w 0xb24485826b092a 0x92c14e8b8305ee 0x18744ee829b0532 0x6d415b82ef0e66) (w 0x1d540058247129a 0x2740b689ad01ca 0x20ac0048161000e 0x1441388050006)) (q (w 0x7f432c40098002 0x11b420f80450406 0x56c005c0db01c2 0x427e882b0f76) (w 0x201400182f50c86 0x36128894d000a 0x1c04e8bb91041 0x20bc17a86ad001a)))))) (q (q (q (w 0x1441380031056 0x25340058030801f 0x165c39e88328017 0xb6c28e81d9136e) (w 0x2e0c17b8a410592 0x1ccc30e8299053a 0x6d441a82b705de 0x1d544a680a9048e)) (q (w 0x2740b689ad01ca 0x3c0068161000e 0x20ac000800904ba 0x1441388050006) (w 0x2a002c0b90003 0xc41587bb09fa 0xe410804b100a 0xc00080050431))) (q (q (w 0x179c12882f50c86 0x289c00040038002 0x262468000800f 0x205c2ea86330ea5) (w 0x240c18251000a 0xc00082ed0cca 0xe00085e7129a 0x9442c28b0102b5)) (q (w 0x417a86431212 0x124c3a54005800e 0x2424003800502c2 0x10006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h55 h59 h61 h95 h96 h97 h103 h108 h110 h114
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2208675 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4032 u87 87),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1076,(R Z2191 u59 59),(R u63 Z3266 63)⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,(R u82 Z1328 82),Z2456,Z3593⟩,⟨Z612,(R u34 Z1720 34),Z2707,Z3810⟩,⟨(R u96 Z822 96),(R (R Z1984 u7 7) u55 55),(R (R Z2938 u59 59) u61 61),Z3931⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4053 u93 93) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1130,Z2235,Z3337⟩,⟨⟨(R u1 Z423 1),Z4158,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1398,(R (R Z2537 u97 97) u114 114),Z3651⟩,⟨(R u15 Z634 15),Z1792,Z2756,Z3848⟩,⟨(R u82 Z903 82),Z2053,Z2977,Z3951⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4097,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1225 96),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3464⟩,⟨Z471,(R (R Z1469 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3726⟩,⟨Z702,Z1852,Z2794,Z3883⟩,⟨(R (R Z969 u87 87) u91 91),Z2080,(R Z3016 u114 114),(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z244,Z4118,Z244,Z244⟩,(R (R Z1283 u91 91) u93 93),Z2354,Z3540⟩,⟨(R u15 Z529 15),(R u96 Z1541 96),Z2673,Z3773⟩,⟨Z777,(R u34 Z1906 34),(R Z2884 u55 55),Z3912⟩,⟨(R u82 Z1012 82),(R Z2114 u97 97),Z3190,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4038 u91 91) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),Z2211,(R u63 Z3272 63)⟩,⟨⟨(R Z378 u7 7),Z4140,(R Z378 u7 7),(R Z378 u7 7)⟩,(R u82 Z1334 82),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3601⟩,⟨(R Z616 u108 108),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),Z2019,Z2958,Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4057 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2241,Z3363⟩,⟨⟨(R u65 Z434 65),Z4162,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1432 96),(R u34 (R u18 Z2557 18) 34),Z3682⟩,⟨Z651,(R u34 Z1800 34),Z2767,Z3859⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2057,Z2992,Z3956⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4104 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1231 u87 87),(R (R Z2328 u111 111) u125 125),Z3489⟩,⟨Z498,Z1500,(R (R Z2645 u119 119) u123 123),Z3739⟩,⟨Z718,Z1866,(R Z2802 u114 114),Z3895⟩,⟨(R u18 Z974 18),Z2089,Z3086,Z3997⟩⟩,⟨⟨⟨Z262,Z4122,Z262,Z262⟩,(R u18 Z1290 18),(R u63 (R u15 Z2392 15) 63),Z3547⟩,⟨Z542,(R Z1551 u93 93),Z2681,Z3787⟩,⟨(R u15 Z782 15),(R u34 Z1917 34),Z2904,Z3916⟩,⟨Z1027,(R u34 Z2122 34),(R Z3198 u61 61),(R (R Z4017 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4042 u91 91),Z88,Z88⟩,(R u82 Z1108 82),(R (R Z2220 u108 108) u123 123),Z3321⟩,⟨⟨Z395,Z4147,Z395,Z395⟩,Z1349,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3620⟩,⟨(R u15 Z621 15),Z1752,(R (R Z2747 u119 119) u125 125),Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),Z2026,(R Z2963 u125 125),Z3941⟩⟩,⟨⟨⟨Z159,(R Z4062 u93 93),Z159,Z159⟩,Z1188,Z2281,Z3405⟩,⟨⟨(R u65 Z443 65),Z4166,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1438 96),Z2597,Z3697⟩,⟨(R (R Z668 u79 79) u93 93),(R u34 Z1811 34),Z2779,Z3868⟩,⟨Z926,(R Z2062 u103 103),Z2998,Z3960⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4109 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1242,Z2333,Z3496⟩,⟨Z512,Z1509,Z2653,Z3756⟩,⟨(R Z722 u110 110),Z1877,Z2870,(R Z3900 u87 87)⟩,⟨(R u82 Z997 82),Z2096,(R Z3094 u59 59),Z4003⟩⟩,⟨⟨⟨Z282,Z4127,Z282,Z282⟩,(R u18 Z1303 18),(R u63 Z2399 63),Z3566⟩,⟨Z565,(R u96 (R u95 Z1637 95) 96),Z2691,Z3793⟩,⟨Z814,(R u98 Z1938 98),(R (R Z2910 u119 119) u128 128),Z3921⟩,⟨Z1039,(R u34 Z2134 34),Z3221,(R Z4023 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4047 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),Z2228,Z3327⟩,⟨⟨Z404,Z4154,Z404,Z404⟩,(R (R Z1366 u31 31) u59 59),Z2511,Z3637⟩,⟨(R u15 Z630 15),Z1766,(R Z2751 u125 125),Z3837⟩,⟨(R u18 Z894 18),Z2030,Z2968,(R Z3945 u93 93)⟩⟩,⟨⟨⟨Z176,Z4081,Z176,Z176⟩,(R Z1208 u32 32),(R Z2299 u61 61),Z3452⟩,⟨(R u65 Z450 65),Z1452,(R (R Z2616 u55 55) u59 59),Z3716⟩,⟨Z687,(R u98 Z1829 98),Z2787,Z3876⟩,⟨Z937,Z2067,Z3007,(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4113 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1259,Z2342,Z3524⟩,⟨Z522,(R Z1526 u32 32),Z2664,Z3761⟩,⟨(R (R u15 Z747 15) u31 31),Z1898,(R Z2880 u55 55),Z3907⟩,⟨(R u82 Z1007 82),Z2103,(R (R Z3119 u123 123) u128 128),Z4009⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4131,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1319 82),Z2446,Z3578⟩,⟨Z593,(R u34 (R u1 Z1663 1) 34),(R Z2697 u114 114),Z3803⟩,⟨Z818,Z1959,Z2922,Z3926⟩,⟨Z1059,(R (R Z2166 u108 108) u110 110),(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z4028 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4033 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),(R Z2193 u59 59),(R u63 Z3267 63)⟩,⟨⟨Z365,Z4137,Z365,Z365⟩,(R u82 Z1329 82),Z2458,Z3594⟩,⟨(R Z613 u108 108),(R u34 (R Z1729 u2 2) 34),Z2710,Z3813⟩,⟨(R u96 Z823 96),Z2011,Z2946,Z3932⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4054 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1151 u31 31) u55 55),Z2236,Z3339⟩,⟨⟨(R u1 Z424 1),Z4159,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1402,(R (R Z2538 u97 97) u114 114),Z3661⟩,⟨Z637,(R (R Z1794 u97 97) u103 103),Z2761,Z3849⟩,⟨(R u82 Z906 82),Z2054,Z2978,Z3952⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,(R u96 Z1226 96),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3465⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3733⟩,⟨Z703,Z1854,Z2795,Z3884⟩,⟨Z970,Z2083,(R Z3017 u114 114),(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z247,Z4119,Z247,Z247⟩,(R Z1286 u93 93),(R u63 Z2385 63),Z3542⟩,⟨(R u15 Z530 15),(R u96 Z1542 96),Z2678,Z3774⟩,⟨(R u15 Z778 15),(R u34 Z1910 34),Z2897,Z3913⟩,⟨Z1021,(R Z2115 u97 97),Z3194,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4039 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3317⟩,⟨⟨Z382,Z4141,Z382,Z382⟩,Z1337,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3602⟩,⟨(R Z617 u108 108),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2726 u55 55) u61 61),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),Z2020,(R (R Z2959 u123 123) u125 125),Z3937⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4059 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2242,Z3366⟩,⟨⟨(R u65 Z437 65),Z4163,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1433 96),(R u34 (R u18 Z2560 18) 34),Z3684⟩,⟨Z653,(R u34 Z1801 34),Z2768,Z3860⟩,⟨Z917,(R Z2059 u103 103),Z2994,Z3957⟩⟩,⟨⟨⟨(R Z218 u7 7),(R Z4105 u103 103),(R Z218 u7 7),(R Z218 u7 7)⟩,Z1235,Z2330,Z3491⟩,⟨Z504,Z1506,(R (R Z2646 u119 119) u123 123),Z3741⟩,⟨(R Z719 u110 110),Z1867,(R Z2804 u114 114),Z3896⟩,⟨(R u18 Z981 18),Z2091,Z3087,Z3998⟩⟩,⟨⟨⟨Z275,Z4123,Z275,Z275⟩,(R u18 Z1293 18),(R u63 Z2394 63),Z3553⟩,⟨Z547,(R u96 (R u95 Z1633 95) 96),Z2682,Z3789⟩,⟨(R u15 Z784 15),(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128),Z3917⟩,⟨Z1032,(R u34 Z2125 34),(R Z3199 u61 61),(R (R Z4018 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4044 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3323⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,Z1355,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3632⟩,⟨(R u15 Z622 15),Z1763,(R (R Z2748 u119 119) u125 125),Z3832⟩,⟨(R u82 (R u65 Z864 65) 82),Z2027,(R (R Z2964 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨Z172,(R Z4063 u93 93),Z172,Z172⟩,Z1189,Z2285,Z3424⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1439 96),Z2598,Z3703⟩,⟨(R (R Z670 u79 79) u93 93),(R u34 Z1813 34),Z2781,Z3873⟩,⟨Z934,Z2063,Z3001,(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4110 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1247,Z2337,Z3500⟩,⟨(R u15 Z513 15),Z1510,Z2654,Z3758⟩,⟨(R Z723 u110 110),Z1886,Z2871,(R Z3901 u91 91)⟩,⟨(R u82 Z998 82),Z2097,(R Z3096 u59 59),Z4006⟩⟩,⟨⟨⟨Z287,Z4128,Z287,Z287⟩,(R u18 Z1306 18),(R u63 (R u15 Z2401 15) 63),Z3574⟩,⟨Z571,(R u96 (R u95 Z1638 95) 96),Z2692,Z3794⟩,⟨(R u96 Z815 96),(R u98 Z1943 98),(R Z2911 u128 128),(R Z3922 u87 87)⟩,⟨Z1043,(R u98 Z2151 98),(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4024 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4048 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),Z2229,Z3328⟩,⟨⟨Z405,Z4155,Z405,Z405⟩,(R (R Z1367 u31 31) u59 59),Z2512,Z3639⟩,⟨(R u15 Z631 15),Z1770,(R (R Z2752 u119 119) u125 125),Z3840⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,Z2969,Z3947⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,(R u96 Z1222 96),(R Z2300 u61 61),Z3460⟩,⟨(R u65 Z452 65),Z1453,(R (R Z2619 u55 55) u59 59),Z3719⟩,⟨Z692,(R u98 Z1837 98),Z2788,Z3880⟩,⟨Z938,Z2070,Z3010,(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4114,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1260,Z2343,Z3525⟩,⟨(R u15 Z524 15),(R u96 Z1538 96),Z2665,Z3762⟩,⟨(R (R u15 (R Z748 u7 7) 15) u31 31),(R (R Z1900 u97 97) u103 103),(R Z2881 u55 55),Z3908⟩,⟨(R u82 Z1008 82),Z2106,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4010⟩⟩,⟨⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4132,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,(R u82 Z1322 82),Z2448,Z3579⟩,⟨Z594,(R u34 (R u1 Z1666 1) 34),(R Z2699 u114 114),Z3806⟩,⟨(R u96 Z819 96),(R Z1979 u55 55),(R (R Z2933 u59 59) u61 61),(R Z3928 u103 103)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2170,(R u63 Z3235 63),(R Z4029 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4034 u91 91) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),(R Z2195 u59 59),(R u63 Z3269 63)⟩,⟨⟨Z372,Z4138,Z372,Z372⟩,(R u82 Z1331 82),Z2459,Z3595⟩,⟨(R Z614 u108 108),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3816⟩,⟨Z830,Z2013,Z2947,Z3934⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4055 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),Z2239,Z3341⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1403,(R (R Z2539 u97 97) u114 114),Z3670⟩,⟨Z638,(R (R Z1795 u97 97) u103 103),Z2762,Z3854⟩,⟨(R u82 Z907 82),Z2055,Z2990,Z3953⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4101,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1227,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3467⟩,⟨Z489,(R (R Z1471 u31 31) u61 61),(R Z2643 u119 119),Z3735⟩,⟨Z705,Z1855,Z2799,Z3885⟩,⟨(R u18 Z971 18),Z2086,Z3071,Z3995⟩⟩,⟨⟨⟨Z249,Z4120,Z249,Z249⟩,(R (R Z1287 u91 91) u93 93),(R u63 Z2388 63),Z3543⟩,⟨(R u15 Z531 15),Z1545,Z2679,Z3784⟩,⟨(R u15 Z779 15),(R u34 Z1911 34),Z2898,Z3914⟩,⟨Z1023,Z2117,Z3196,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4040 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),(R (R Z2218 u108 108) u111 111),Z3318⟩,⟨⟨Z389,Z4143,Z389,Z389⟩,Z1343,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3603⟩,⟨Z618,Z1746,Z2732,Z3827⟩,⟨(R u18 (R u1 Z840 1) 18),Z2021,(R (R Z2960 u123 123) u125 125),Z3938⟩⟩,⟨⟨⟨Z146,(R Z4060 u93 93),Z146,Z146⟩,Z1185,Z2247,Z3395⟩,⟨⟨(R u65 Z440 65),Z4164,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1436,(R u34 (R u18 Z2561 18) 34),Z3686⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z1802 34),Z2776,Z3861⟩,⟨Z922,(R Z2060 u103 103),Z2995,Z3958⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4106 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1236,Z2331,Z3493⟩,⟨(R Z509 u66 66),Z1507,Z2647,Z3745⟩,⟨(R Z720 u110 110),Z1868,(R Z2805 u114 114),Z3898⟩,⟨(R u18 Z983 18),Z2093,(R Z3092 u59 59),Z3999⟩⟩,⟨⟨⟨Z276,Z4124,Z276,Z276⟩,(R u18 Z1297 18),(R u63 Z2396 63),Z3559⟩,⟨(R (R Z559 u79 79) u91 91),(R u96 (R u95 Z1634 95) 96),Z2683,Z3791⟩,⟨(R u15 Z786 15),(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128),Z3918⟩,⟨Z1037,(R u34 Z2126 34),(R Z3200 u61 61),(R Z4020 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4045 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3324⟩,⟨⟨Z401,Z4151,Z401,Z401⟩,(R (R Z1363 u31 31) u59 59),Z2488,Z3633⟩,⟨Z624,Z1764,(R Z2749 u119 119),Z3833⟩,⟨(R u82 (R u65 Z866 65) 82),Z2028,Z2965,(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z174,(R Z4064 u93 93),Z174,Z174⟩,Z1192,Z2294,Z3434⟩,⟨(R u65 Z447 65),Z1440,Z2604,Z3704⟩,⟨Z671,(R u98 Z1826 98),Z2782,Z3874⟩,⟨Z935,Z2064,Z3003,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4111 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1248,Z2339,Z3517⟩,⟨(R u15 Z518 15),(R Z1521 u32 32),Z2655,Z3759⟩,⟨(R u15 Z725 15),Z1887,Z2872,(R Z3902 u93 93)⟩,⟨(R u82 Z999 82),Z2100,Z3112,Z4007⟩⟩,⟨⟨⟨Z288,Z4129,Z288,Z288⟩,Z1311,(R u63 (R u15 Z2402 15) 63),Z3575⟩,⟨Z588,(R u96 (R u95 Z1640 95) 96),Z2693,Z3799⟩,⟨Z816,(R u98 Z1944 98),Z2912,(R Z3923 u91 91)⟩,⟨Z1044,(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128),(R Z4025 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4049 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),Z2230,Z3333⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1394,Z2513,Z3641⟩,⟨(R u15 Z632 15),Z1780,Z2753,Z3841⟩,⟨(R u82 Z901 82),Z2051,Z2971,(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z185,Z4093,Z185,Z185⟩,(R u96 Z1223 96),(R Z2302 u61 61),Z3462⟩,⟨Z459,Z1455,(R (R Z2620 u55 55) u59 59),Z3721⟩,⟨Z694,(R u98 Z1841 98),Z2789,Z3881⟩,⟨Z953,Z2076,(R Z3013 u114 114),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4115,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1271,Z2344,Z3538⟩,⟨(R u15 Z525 15),(R u96 Z1539 96),Z2670,Z3763⟩,⟨(R (R u15 (R Z749 u7 7) 15) u31 31),(R (R Z1901 u97 97) u103 103),(R Z2882 u55 55),Z3909⟩,⟨(R u82 Z1009 82),Z2109,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4133,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,(R u82 Z1323 82),Z2450,Z3589⟩,⟨Z599,(R u34 (R u1 Z1668 1) 34),Z2700,Z3808⟩,⟨(R u96 Z820 96),(R (R Z1982 u7 7) u55 55),(R (R Z2934 u59 59) u61 61),Z3929⟩,⟨(R (R Z1071 u87 87) u93 93),Z2172,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4030 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4036 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1087 18),(R Z2196 u59 59),(R u63 Z3270 63)⟩,⟨⟨(R Z377 u7 7),Z4139,(R Z377 u7 7),(R Z377 u7 7)⟩,(R u82 Z1332 82),Z2460,Z3596⟩,⟨(R Z615 u108 108),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),Z2016,Z2948,Z3935⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4056 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),Z2240,Z3343⟩,⟨⟨Z429,Z4161,Z429,Z429⟩,Z1404,(R u34 (R u18 Z2551 18) 34),Z3680⟩,⟨Z643,Z1799,Z2763,Z3858⟩,⟨(R u82 Z910 82),Z2056,Z2991,Z3955⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4103 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1228 96),(R (R Z2327 u110 110) u125 125),Z3488⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),(R Z2644 u123 123),Z3737⟩,⟨Z714,Z1862,(R Z2800 u114 114),Z3886⟩,⟨(R u18 Z972 18),Z2088,Z3085,Z3996⟩⟩,⟨⟨⟨Z261,Z4121,Z261,Z261⟩,Z1288,(R u63 Z2390 63),Z3545⟩,⟨Z536,Z1546,Z2680,Z3786⟩,⟨(R u15 Z781 15),(R u34 Z1916 34),Z2901,Z3915⟩,⟨Z1025,(R u34 Z2119 34),Z3197,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4041 u91 91),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1107 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3319⟩,⟨⟨Z391,Z4145,Z391,Z391⟩,Z1344,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3613⟩,⟨(R u15 Z619 15),Z1751,Z2733,Z3829⟩,⟨(R u82 (R u65 Z859 65) 82),Z2025,(R (R Z2961 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨Z158,(R Z4061 u93 93),Z158,Z158⟩,Z1186,Z2276,Z3397⟩,⟨⟨(R u65 Z441 65),Z4165,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1437 96),Z2594,Z3688⟩,⟨(R (R Z667 u79 79) u93 93),(R u34 Z1810 34),Z2778,Z3866⟩,⟨Z924,(R Z2061 u103 103),Z2997,Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4108 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1239,Z2332,Z3495⟩,⟨(R Z510 u66 66),Z1508,Z2652,Z3749⟩,⟨(R Z721 u110 110),Z1874,Z2859,Z3899⟩,⟨(R u18 Z985 18),Z2094,(R Z3093 u59 59),Z4000⟩⟩,⟨⟨⟨Z281,Z4125,Z281,Z281⟩,(R u18 Z1299 18),(R u63 (R u15 Z2398 15) 63),Z3560⟩,⟨(R (R Z564 u79 79) u91 91),(R u96 (R u95 Z1635 95) 96),Z2690,Z3792⟩,⟨Z788,(R u98 Z1937 98),(R (R Z2909 u119 119) u128 128),Z3920⟩,⟨Z1038,(R u34 Z2128 34),(R Z3201 u61 61),(R (R Z4022 u87 87) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R Z113 u7 7),(R Z4046 u91 91),(R Z113 u7 7),(R Z113 u7 7)⟩,(R u82 Z1114 82),Z2224,Z3325⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,(R (R Z1364 u31 31) u59 59),Z2499,Z3635⟩,⟨Z628,Z1765,(R (R Z2750 u119 119) u125 125),Z3835⟩,⟨(R u18 Z891 18),Z2029,Z2966,(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z175,(R Z4079 u103 103),Z175,Z175⟩,Z1198,(R Z2297 u61 61),Z3445⟩,⟨(R u65 Z449 65),(R Z1444 u91 91),(R (R Z2615 u55 55) u59 59),Z3706⟩,⟨Z674,(R u98 Z1828 98),Z2783,Z3875⟩,⟨Z936,Z2065,Z3004,(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4112 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1251,Z2341,Z3521⟩,⟨(R u15 Z519 15),(R Z1522 u32 32),Z2656,Z3760⟩,⟨(R (R u15 (R Z745 u7 7) 15) u31 31),Z1888,Z2877,(R Z3906 u103 103)⟩,⟨(R u82 Z1000 82),Z2102,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4008⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,(R u82 Z1316 82),Z2435,Z3577⟩,⟨Z590,(R (R u96 Z1658 96) u128 128),(R Z2696 u114 114),Z3800⟩,⟨(R u96 Z817 96),(R Z1955 u110 110),Z2920,(R Z3924 u93 93)⟩,⟨Z1048,(R u98 Z2163 98),(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z4026 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4051 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1126,Z2233,Z3335⟩,⟨⟨(R u1 Z421 1),Z4157,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1397,Z2525,Z3644⟩,⟨(R u15 Z633 15),Z1781,Z2755,Z3847⟩,⟨(R u82 Z902 82),Z2052,Z2972,Z3950⟩⟩,⟨⟨⟨Z187,Z4095,Z187,Z187⟩,Z1224,Z2320,Z3463⟩,⟨Z460,Z1464,Z2623,Z3722⟩,⟨Z698,(R Z1850 u108 108),Z2793,Z3882⟩,⟨(R (R Z964 u87 87) u91 91),Z2077,(R Z3015 u114 114),Z3991⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4116,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1282 u91 91) u93 93),Z2345,Z3539⟩,⟨Z528,(R u96 Z1540 96),Z2671,Z3765⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),Z1905,(R Z2883 u55 55),Z3910⟩,⟨(R u82 Z1011 82),(R Z2112 u97 97),Z3177,Z4012⟩⟩,⟨⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4135,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,(R u82 Z1325 82),Z2453,Z3591⟩,⟨Z605,(R u34 (R u1 Z1669 1) 34),Z2706,Z3809⟩,⟨Z821,(R (R Z1983 u7 7) u55 55),(R (R Z2935 u59 59) u61 61),Z3930⟩,⟨(R (R Z1075 u87 87) u93 93),Z2179,(R u63 Z3265 63),(R Z4031 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
