import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 85772107743256) (lf 155655) (lf 155655)) (lf 1384611) (lf 99740291179273090748661770) (lf 13429734148748914294828)) (node (node (lf 2080514063) (lf 16643981347) (lf 2080514063) (lf 2080514063)) (lf 15906349229) (lf 1728595) (lf 136905641107641)) (node (node (lf 47830836387863) (lf 16242221170) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 8120901717) (lf 3473719)) (node (lf 50031738707979) (lf 614467) (lf 860261) (lf 3408231))) (node (node (node (lf 9597689991) (lf 10469269532) (lf 9597689991) (lf 9597689991)) (lf 6912532487) (lf 5436448843) (lf 1657386792527921200)) (node (node (lf 113810124955783) (lf 117660227125306) (lf 113810124955783) (lf 113810124955783)) (lf 7583703057) (lf 120410819158163) (lf 3187075)) (node (lf 100615985504407) (lf 136901614297257) (lf 1117012018962530456) (lf 3522881)) (node (lf 120409073868939) (lf 56630151028807) (lf 128108608643239) (lf 3342701))) (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 12322848423588720623686) (lf 1666395641519685682)) (node (node (lf 1204243) (lf 16643981379) (lf 1204243) (lf 1204243)) (lf 63225878470707) (lf 7852499029) (lf 3211543)) (node (lf 7896026205551489900678) (lf 1414162721943142426) (lf 120410617757850) (lf 3539279)) (node (lf 846763051944411276) (lf 118211393151111) (lf 108807456308923179341512744) (lf 3375481))) (node (node (node (lf 13624270987) (lf 13825064995) (lf 13624270987) (lf 13624270987)) (lf 90068884532266470469812234) (lf 5436465169) (lf 16712114419)) (node (node (lf 14161436819) (lf 133055269191766) (lf 14161436819) (lf 14161436819)) (lf 8929061901273685835922) (lf 12617996332616565440534) (lf 3309861)) (node (lf 7969822186296669536392) (lf 12685107381) (lf 6376054815) (lf 3490139)) (node (lf 88521357598865) (lf 13490512009) (lf 1925227) (lf 83572547584016)))) (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 1482921) (lf 113813212455051) (lf 15906726093)) (node (node (lf 43432789794827) (lf 113261912113206) (lf 43432789794827) (lf 43432789794827)) (lf 3288653839) (lf 63227623530515) (lf 136905573990584)) (node (node (lf 47830836371475) (lf 131956831289446) (lf 47830836371475) (lf 47830836371475)) (lf 1396146124410372118) (lf 5973286937) (lf 3391803)) (node (lf 120407194837147) (lf 827469) (lf 1908965) (lf 3178857))) (node (node (node (lf 10134610055) (lf 113260167282716) (lf 10134610055) (lf 10134610055)) (lf 127004935774343) (lf 7315529805) (lf 132507057660081)) (node (node (lf 10035389090457605750796) (lf 126456320278586) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030833297) (lf 133605092909203) (lf 3285391)) (node (lf 118209782161559) (lf 833265998702641304) (lf 51133398278219) (lf 3227973)) (node (lf 8043618172539877081226) (lf 56630151012359) (lf 127558852821158) (lf 3457393))) (node (node (node (lf 900812294652502150) (lf 119857371365406) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 114912858300615) (lf 134706483585203)) (node (node (lf 5570224147) (lf 15369617486) (lf 5570224147) (lf 5570224147)) (lf 92487031301390908245950482) (lf 14295916693) (lf 3490073)) (node (lf 1261056275853262856) (lf 103916399648923) (lf 6241869853) (lf 3162451)) (node (lf 1288081172555055126) (lf 1035941177416278150) (lf 132506789404873) (lf 3506553))) (node (node (node (lf 1155085) (lf 14630469667) (lf 1155085) (lf 1155085)) (lf 837764100167843978) (lf 7583965201) (lf 16443662517)) (node (node (lf 99516339626131) (lf 126458467762266) (lf 99516339626131) (lf 99516339626131)) (lf 4094074901) (lf 118761685926086) (lf 3359023)) (node (lf 17044376608787) (lf 12685058205) (lf 193520355475536) (lf 3342685)) (node (lf 88521290481808) (lf 15638143177) (lf 1630361895557480490) (lf 100065222246416)))) (node (node (node (node (lf 89070240874630) (lf 10201374744) (lf 89070240874630) (lf 89070240874630)) (lf 1876149) (lf 129207314800843) (lf 132507057627309)) (node (node (lf 5301723143) (lf 15369420854) (lf 5301723143) (lf 5301723143)) (lf 166029074677774) (lf 63228026183699) (lf 1999084)) (node (node (lf 47832447049751) (lf 133056611369066) (lf 47832447049751) (lf 47832447049751)) (lf 12416639127) (lf 119311441764505) (lf 3277117)) (node (lf 120407060603019) (lf 1745097) (lf 57731273482279) (lf 3359083))) (node (node (node (lf 13355901063) (lf 126454307012636) (lf 13355901063) (lf 13355901063)) (lf 1035920284480454790) (lf 13758980237) (lf 1085497268139327664)) (node (node (lf 97317584773263) (lf 136351925076026) (lf 97317584773263) (lf 97317584773263)) (lf 131953275011216) (lf 1089990970819895442) (lf 3449251)) (node (lf 100615985488007) (lf 1531963) (lf 12765570287955625000986) (lf 3342663)) (node (lf 10478164998020038557708) (lf 98531217821732469624815622) (lf 127008761233574) (lf 3359091))) (node (node (node (lf 2885902347) (lf 128653464518686) (lf 2885902347) (lf 2885902347)) (lf 1400875) (lf 936862535504150670) (lf 134156727763122)) (node (node (lf 10403094675) (lf 133054732320846) (lf 10403094675) (lf 10403094675)) (lf 133603213615283) (lf 1098997070630109332) (lf 3408159)) (node (lf 119307280507029) (lf 846779546229620890) (lf 778331) (lf 3359063)) (node (lf 10805829783) (lf 5973286983) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 95118293049483) (lf 15435874339) (lf 95118293049483) (lf 95118293049483)) (lf 7315234859) (lf 132505178595529) (lf 9150688575524852891828)) (node (node (lf 117110136316053) (lf 136354072559706) (lf 117110136316053) (lf 117110136316053)) (lf 12685058227) (lf 118761685827734) (lf 3506479)) (node (lf 32437539397651) (lf 1532063) (lf 106993846205060452603936802) (lf 3473761)) (node (lf 417827) (lf 1663051) (lf 129758144512202) (lf 117657408552976)))) (node (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (lf 6912548903) (lf 981897982156300426) (lf 62129722695729)) (node (node (lf 87420906365063) (lf 133053121708086) (lf 87420906365063) (lf 87420906365063)) (lf 401449) (lf 120410953392339) (lf 16376496316)) (node (node (lf 87421443301523) (lf 136355683172466) (lf 87421443301523) (lf 87421443301523)) (lf 828762948696850582) (lf 136903762026649) (lf 3408193)) (node (lf 102815008776331) (lf 1876181) (lf 1612345848116297766) (lf 3539307))) (node (node (node (lf 92918464454791) (lf 136349911810076) (lf 92918464454791) (lf 92918464454791)) (lf 3288670217) (lf 1062963875027697804) (lf 1990771)) (node (node (lf 7674638247921714299016) (lf 15435874371) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610018867) (lf 6241820755) (lf 3383707)) (node (lf 6715326495144419672198) (lf 32439015923739) (lf 14698561738) (lf 3342667)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 66527500755017) (lf 3277173))) (node (node (node (lf 11476770955) (lf 12214255651) (lf 11476770955) (lf 11476770955)) (lf 3959775243) (lf 1712209) (lf 66528306159701)) (node (node (lf 12013723795) (lf 15369683030) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 47834326425623) (lf 3522847)) (node (lf 119309428007061) (lf 4094124061) (lf 6376087639) (lf 3211609)) (node (lf 10671546511) (lf 7047159881) (lf 9150666052579048063144) (lf 3441023))) (node (node (node (lf 918828891648401546) (lf 16107044899) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 132505178546321) (lf 206716307144808)) (node (node (lf 17044108140563) (lf 15705350250) (lf 17044108140563) (lf 17044108140563)) (lf 16443187381) (lf 5973401673) (lf 3309875)) (node (lf 32437673615371) (lf 2621500) (lf 1053968771944571042) (lf 3162467)) (node (lf 1466531) (lf 58829979639883) (lf 1941613) (lf 128652524994576))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871619387416) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 99740291233316286277107722) (lf 16175177963)) (node (node (lf 43432789811215) (lf 16644333688) (lf 43432789811215) (lf 43432789811215)) (lf 15906218125) (lf 50033618231379) (lf 136904835801273)) (node (node (lf 30238247673863) (lf 16643981413) (lf 30238247673863) (lf 30238247673863)) (lf 170427993702438) (lf 5973385241) (lf 3506487)) (node (lf 85232590957988797898440714) (lf 680003) (lf 893029) (lf 3424615))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (lf 88859811120682653817520134) (lf 6241755211) (lf 1657386792527724592)) (node (node (lf 711647915559436422) (lf 119859250413626) (lf 711647915559436422) (lf 711647915559436422)) (lf 7583703085) (lf 133604958691475) (lf 3195139)) (node (lf 118208171548823) (lf 136901614297241) (lf 1117012018962432152) (lf 3547567)) (node (lf 6862900449933387776138) (lf 56630687899719) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 10603749406) (lf 110511187435657) (lf 110511187435657)) (lf 12416589993) (lf 12322848423588720623630) (lf 1666395090623021106)) (node (node (lf 1812111379) (lf 117661569302606) (lf 1812111379) (lf 1812111379)) (lf 63225610002451) (lf 6241820693) (lf 3293463)) (node (lf 7896026205551422750854) (lf 12685107379) (lf 120410617757850) (lf 3178833)) (node (lf 846764701413179532) (lf 127007486173319) (lf 108807751456828358694338600) (lf 3408249))) (node (node (node (lf 11476885643) (lf 13825761358) (lf 11476885643) (lf 11476885643)) (lf 129205167038635) (lf 7583965261) (lf 136905641320661)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 119311441748167) (lf 3326245)) (node (lf 7969822190145161576584) (lf 103916399599773) (lf 6375989279) (lf 3539291)) (node (lf 88521223381137) (lf 14564335817) (lf 1630362445917470794) (lf 86871082516496)))) (node (node (node (node (lf 1204363) (lf 113259898847256) (lf 1204363) (lf 1204363)) (lf 1876137) (lf 129207314784459) (lf 15906726061)) (node (node (lf 5301723147) (lf 117659958689846) (lf 5301723147) (lf 5301723147)) (lf 166029477363750) (lf 63228026216531) (lf 1121530463204868280)) (node (node (lf 47832446984211) (lf 133056342933606) (lf 47832446984211) (lf 47832446984211)) (lf 12416639155) (lf 8120901657) (lf 3473723)) (node (lf 102814874558611) (lf 827477) (lf 1941733) (lf 3211625))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 7315628109) (lf 132506789224625)) (node (node (lf 79724190736521) (lf 128655343566906) (lf 79724190736521) (lf 79724190736521)) (lf 132503030800529) (lf 133605361344659) (lf 3293443)) (node (lf 100615985488019) (lf 1116994424628740264) (lf 51133398278171) (lf 3293509)) (node (lf 1286173) (lf 56630687883271) (lf 1044962122311188646) (lf 3482023))) (node (node (node (lf 1138699) (lf 10604027934) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 114912858300559) (lf 133605898215603)) (node (node (lf 3422773267) (lf 126457662455886) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3244315)) (node (lf 88520954929301) (lf 12550824107) (lf 6241820701) (lf 3277139)) (node (lf 1288081172555055118) (lf 1035945575462789254) (lf 132506789404841) (lf 3539321))) (node (node (node (lf 9887797121270329483274) (lf 14631067738) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417261) (lf 101553901283135817486237712) (lf 16712114389)) (node (node (lf 117108525670547) (lf 128657491050586) (lf 117108525670547) (lf 117108525670547)) (lf 7852236853) (lf 972895731106496662) (lf 3408175)) (node (lf 17044376608779) (lf 12684992669) (lf 193520355442768) (lf 3318163)) (node (lf 1335331) (lf 14564270217) (lf 130307900334283) (lf 102264245534736)))) (node (node (node (node (lf 1105927) (lf 15369175064) (lf 1105927) (lf 1105927)) (lf 1026919682631073954) (lf 120410416439435) (lf 15906480301)) (node (node (lf 5301854223) (lf 126456051843126) (lf 5301854223) (lf 5301854223)) (lf 1450033) (lf 102157552558725185994768402) (lf 16376496316)) (node (node (lf 84022336846697872777953286) (lf 136355146301546) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107859607) (lf 136903762043081) (lf 3326269)) (node (lf 120409073885339) (lf 1876169) (lf 57731273252903) (lf 3391851))) (node (node (node (lf 13356032135) (lf 128653330300956) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 15906513101) (lf 132506990543024)) (node (node (lf 114910844559503) (lf 13825065027) (lf 114910844559503) (lf 114910844559503)) (lf 131953274978448) (lf 1089990970954113170) (lf 3482023)) (node (lf 118208171532423) (lf 33539064487979) (lf 12765570287955624935450) (lf 3162443)) (node (lf 86322065875085) (lf 118211393167559) (lf 1908841) (lf 3391859))) (node (node (node (lf 5033385995) (lf 131951999451166) (lf 5033385995) (lf 5033385995)) (lf 3959791659) (lf 114363102478478) (lf 1099011914909499570)) (node (node (lf 12013707411) (lf 136353267253326) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 1761367) (lf 3440927)) (node (lf 119307817394327) (lf 1548349) (lf 778327) (lf 3424599)) (node (lf 10805829775) (lf 7047028807) (lf 136905372803241) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 114912858284177) (lf 2039929)) (node (node (lf 954862087250813074) (lf 15435874405) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170901) (lf 118211594469526) (lf 3522863)) (node (lf 50031738724379) (lf 1499295) (lf 106994141352965631956762658) (lf 3490145)) (node (lf 811043) (lf 50033081294923) (lf 129758144512170) (lf 119856431841296)))) (node (node (node (node (lf 4764852231) (lf 133051108442136) (lf 4764852231) (lf 4764852231)) (lf 56628540153895) (lf 1053955576194228362) (lf 62129722499121)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 7583703081) (lf 133605092925651) (lf 16376496316)) (node (lf 100615582834835) (lf 101717107974297) (lf 136903761928345) (lf 3440961)) (node (lf 120407194820747) (lf 125358554317000) (lf 1612345848116068390) (lf 3178861))) (node (node (node (lf 110510650499207) (lf 10603487262) (lf 110510650499207) (lf 110510650499207)) (lf 7046832169) (lf 1695823) (lf 64329148424243)) (node (node (lf 7674638256168252850316) (lf 15704342595) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878454323) (lf 7852433491) (lf 3178765)) (node (lf 7895918115861830975622) (lf 1414163272303001642) (lf 120410617757850) (lf 3359055)) (node (lf 720662262378037388) (lf 118210990497927) (lf 66527500754985) (lf 3309941))) (node (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (lf 7181131819) (lf 5436465229) (lf 66528306159669)) (node (node (lf 14161207443) (lf 126458199326806) (lf 14161207443) (lf 14161207443)) (lf 8929061901273753084066) (lf 12617996333166656897094) (lf 3178789)) (node (lf 6789122479188201341064) (lf 4094074909) (lf 6376087631) (lf 3359067)) (node (lf 720663361889681550) (lf 14027399367) (lf 8855486620552901755048) (lf 3473791))) (node (node (node (lf 918828892453707914) (lf 16107462768) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218155) (lf 1080978823360118984) (lf 206716307144792)) (node (node (lf 30238247673875) (lf 16107044965) (lf 30238247673875) (lf 30238247673875)) (lf 16443220149) (lf 8120901719) (lf 3359031)) (node (lf 50029859659787) (lf 21475328048) (lf 1089997568963535010) (lf 3309923)) (node (lf 1859747) (lf 50033081278475) (lf 62129722712141) (lf 131951059927056))))) (node (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (lf 1482915) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 5301739535) (lf 102266795671606) (lf 5301739535) (lf 5301739535)) (lf 3288686631) (lf 63227757764691) (lf 136905574121688)) (node (node (lf 47832447000599) (lf 16644874360) (lf 47832447000599) (lf 47832447000599)) (lf 170427993702422) (lf 66526426865689) (lf 3522871)) (node (lf 87421711769747) (lf 811075) (lf 958565) (lf 3457383))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 7315497035) (lf 1657386792259289136)) (node (node (lf 927828394254614662) (lf 12483076154) (lf 927828394254614662) (lf 927828394254614662)) (lf 7583703081) (lf 133605361377491) (lf 3227907)) (node (lf 100615582834823) (lf 136901614280857) (lf 1117012018828214424) (lf 3178821)) (node (lf 8043618172539944263826) (lf 56630687948871) (lf 127008828350631) (lf 3375473))) (node (node (node (lf 110512261177481) (lf 113260301500446) (lf 110512261177481) (lf 110512261177481)) (lf 11879653513) (lf 12322848423588720590862) (lf 134706483716307)) (node (node (lf 1812127763) (lf 119860592590926) (lf 1812127763) (lf 1812127763)) (lf 63225878437907) (lf 14564368595) (lf 3375385)) (node (lf 1253401) (lf 12685107371) (lf 6241869909) (lf 3211601)) (node (lf 1302559) (lf 127008023044231) (lf 108807751488355205353373736) (lf 3424633))) (node (node (node (lf 13624369291) (lf 14362001443) (lf 13624369291) (lf 13624369291)) (lf 129204227498123) (lf 7583965257) (lf 136905641320629)) (node (node (lf 46732801187861) (lf 14630559834) (lf 46732801187861) (lf 46732801187861)) (lf 4094074931) (lf 119311441748119) (lf 3211559)) (node (lf 7969822190145161560200) (lf 12685107373) (lf 6241853521) (lf 3244381)) (node (lf 88521290514584) (lf 15638077641) (lf 1630362445917470762) (lf 9663963152)))) (node (node (node (node (lf 1335435) (lf 117657945423896) (lf 1335435) (lf 1335435)) (lf 1482925) (lf 120410282221707) (lf 16175177933)) (node (node (lf 2080497671) (lf 119858981978166) (lf 2080497671) (lf 2080497671)) (lf 166029477363726) (lf 50033618214931) (lf 136904768684216)) (node (node (lf 30238650327047) (lf 136354877866086) (lf 30238650327047) (lf 30238650327047)) (lf 101717107957911) (lf 103972048106303450790821912) (lf 3506491)) (node (lf 120407060603027) (lf 11953940565911115726914) (lf 2007269) (lf 3309929))) (node (node (node (lf 13355835527) (lf 119857237147676) (lf 13355835527) (lf 13355835527)) (lf 819747502366670982) (lf 14027432139) (lf 132506990739664)) (node (node (lf 97316511015053) (lf 131953878499386) (lf 97316511015053) (lf 97316511015053)) (lf 97318323159184) (lf 981902380739747986) (lf 3326211)) (node (lf 118208171532435) (lf 1116994424628740248) (lf 51133398212635) (lf 3342661)) (node (lf 51131384569883) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 3506545))) (node (node (node (lf 1812062219) (lf 15369224222) (lf 1812062219) (lf 1812062219)) (lf 15637749897) (lf 113813078204559) (lf 134156727894226)) (node (node (lf 5570256915) (lf 128656685744206) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 14564368533) (lf 3490077)) (node (lf 84122774184073) (lf 12550824091) (lf 6241755165) (lf 3293523)) (node (lf 1288081172555022350) (lf 1646665) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 86321394720907) (lf 1335397) (lf 86321394720907) (lf 86321394720907)) (lf 3288703019) (lf 132505178595533) (lf 16712114357)) (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 7852171285) (lf 118761685926038) (lf 3440943)) (node (lf 32437673631771) (lf 851282596235411612) (lf 1859683) (lf 3375457)) (node (lf 319523) (lf 15638012041) (lf 130307900334251) (lf 9664225296)))) (node (node (node (node (lf 1006706695) (lf 126454038577176) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 129206509461643) (lf 8855504637150434525356)) (node (node (lf 87420906365067) (lf 128655075131446) (lf 87420906365067) (lf 87420906365067)) (lf 401453) (lf 102158438002440724053245970) (lf 1999036)) (node (node (lf 84023517438318590189256710) (lf 133057014022256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388631) (lf 119311441666201) (lf 3350935)) (node (lf 102815008776339) (lf 1745101) (lf 56631493189671) (lf 3441003))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670247) (lf 14027432077) (lf 132506722107568)) (node (node (lf 6493974569610265067656) (lf 14362001475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 1744981) (lf 3514795)) (node (lf 118209782210711) (lf 33539064487963) (lf 12765570287405265141786) (lf 3244363)) (node (lf 103914386186389) (lf 127007486189767) (lf 66528037642343) (lf 3424627))) (node (node (node (lf 9597722763) (lf 133051511095326) (lf 9597722763) (lf 9597722763)) (lf 7181017131) (lf 114363102445710) (lf 133605831098546)) (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 48934106587159) (lf 3473695)) (node (lf 119307280507017) (lf 4094124085) (lf 778319) (lf 3490135)) (node (lf 10671579287) (lf 5973352521) (lf 132506789159081) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 15704342563) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 132505178595473) (lf 66528306077785)) (node (node (lf 954862087519248530) (lf 15436914790) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154611) (lf 1777753) (lf 3162419)) (node (lf 32437673615379) (lf 12483739806) (lf 106994141370980030466244642) (lf 3514795)) (node (lf 1368227) (lf 58829174317131) (lf 129758144315562) (lf 9664503824)))) (node (node (node (node (lf 2617434119) (lf 136349643374616) (lf 2617434119) (lf 2617434119)) (lf 3691307015) (lf 1053962173263995018) (lf 62129454063665)) (node (node (lf 113810124972175) (lf 12482797626) (lf 113810124972175) (lf 113810124972175)) (lf 401425) (lf 118211795902611) (lf 3129438)) (node (lf 118207768879251) (lf 136901614297269) (lf 1117012018962530504) (lf 3473729)) (node (lf 120409073901723) (lf 1630279) (lf 1612345298024710182) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 10940039198) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 44535523139599) (lf 1666395641519816786)) (node (node (lf 7674638256168252850312) (lf 16107044931) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225475784723) (lf 6241853525) (lf 3490065)) (node (lf 7896026205551489900690) (lf 1414163272303001626) (lf 14698561690) (lf 3457359)) (node (lf 846764701413228692) (lf 127007083520135) (lf 66528037642313) (lf 3342709))) (node (node (node (lf 10403045515) (lf 12482723875) (lf 10403045515) (lf 10403045515)) (lf 7181000715) (lf 5436465225) (lf 13724904574675183108148)) (node (node (lf 12013756563) (lf 128657222615126) (lf 12013756563) (lf 12013756563)) (lf 8929043885775664726162) (lf 12617996333166656897046) (lf 3195173)) (node (lf 7969714099905612644488) (lf 11658617006051033448476) (lf 6376087583) (lf 3391835)) (node (lf 88521357631641) (lf 14564270279) (lf 9150634525732254580904) (lf 3506559))) (node (node (node (lf 1171471) (lf 16241279011) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 941365585509941392) (lf 206716307046488)) (node (node (lf 17044108140551) (lf 16108003440) (lf 17044108140551) (lf 17044108140551)) (lf 16443154581) (lf 5973401625) (lf 3408183)) (node (lf 50031738740763) (lf 2621488) (lf 1089999767986790562) (lf 3342691)) (node (lf 434211) (lf 58829979607051) (lf 62129722712109) (lf 133050571571216))))) (node (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 1417385) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 2080497675) (lf 12214362166) (lf 2080497675) (lf 2080497675)) (lf 3288686607) (lf 63228026200147) (lf 136905574121656)) (node (node (lf 30238650327059) (lf 128658296356966) (lf 30238650327059) (lf 30238650327059)) (lf 170427993604118) (lf 8120901705) (lf 3359035)) (node (lf 87421711769739) (lf 630857) (lf 1876195) (lf 3539303))) (node (node (node (lf 13355786375) (lf 102265050841116) (lf 13355786375) (lf 13355786375)) (lf 127005875314855) (lf 6241787981) (lf 132507057856721)) (node (node (lf 1187857) (lf 15369453626) (lf 1187857) (lf 1187857)) (lf 7583703057) (lf 120410953375891) (lf 3260675)) (node (lf 118207768879239) (lf 136901614182553) (lf 1794139) (lf 3195205)) (node (lf 8043618172539944263818) (lf 47834057990151) (lf 127558852821190) (lf 3408241))) (node (node (node (lf 900812294115631238) (lf 117658348077086) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 12322848423038629232654) (lf 134706483716275)) (node (node (lf 3422740499) (lf 13825253454) (lf 3422740499) (lf 3422740499)) (lf 92484965266054652776169490) (lf 16443416787) (lf 3424537)) (node (lf 1261056275853262868) (lf 12685107355) (lf 6241869901) (lf 3244369)) (node (lf 17044242358287) (lf 963883583378350214) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 13624500363) (lf 14362632278) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 5436416017) (lf 16443662549)) (node (node (lf 86321931657363) (lf 15369715802) (lf 86321931657363) (lf 86321931657363)) (lf 7852171315) (lf 118211661586583) (lf 3309867)) (node (lf 1269787) (lf 12685107357) (lf 193520355475544) (lf 3293533)) (node (lf 88521290514576) (lf 14027399305) (lf 1630362445917274154) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 119856968712216) (lf 1335443) (lf 1335443)) (lf 1876141) (lf 129206375243915) (lf 16175177901)) (node (node (lf 43432789794823) (lf 12214640694) (lf 43432789794823) (lf 43432789794823)) (lf 166029477330958) (lf 63227757748243) (lf 16443613373)) (node (node (lf 47830836371463) (lf 131957099724906) (lf 47830836371463) (lf 47830836371463)) (lf 12416639143) (lf 136903762043093) (lf 3522875)) (node (lf 102814874558603) (lf 1679561) (lf 1892455) (lf 3342697))) (node (node (node (lf 11208417415) (lf 10469810204) (lf 11208417415) (lf 11208417415)) (lf 1035927981128999074) (lf 15906480331) (lf 132506990739632)) (node (node (lf 114908697059469) (lf 133053390143546) (lf 114908697059469) (lf 114908697059469)) (lf 131953275011240) (lf 1089988771796639890) (lf 3350935)) (node (lf 118209782145171) (lf 1116994424628641944) (lf 12765570287955625001034) (lf 3162439)) (node (lf 51131384569877) (lf 98531217785703672605851654) (lf 127558852591782) (lf 3539313))) (node (node (node (lf 5033287691) (lf 126454441230366) (lf 5033287691) (lf 5033287691)) (lf 8560118009301034123400) (lf 114363102478534) (lf 134156727894194)) (node (node (lf 5570453523) (lf 131955220676686) (lf 5570453523) (lf 5570453523)) (lf 102816485367955) (lf 16443416725) (lf 3359007)) (node (lf 101715094462613) (lf 12550758555) (lf 12839352759550854397980) (lf 3342675)) (node (lf 10805829787) (lf 5436416071) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 112709673787531) (lf 1876131) (lf 112709673787531) (lf 112709673787531)) (lf 4094009387) (lf 114912858316945) (lf 16443416757)) (node (node (lf 117108525703317) (lf 133055537627226) (lf 117108525703317) (lf 117108525703317)) (lf 12416622771) (lf 972895731106496662) (lf 3457327)) (node (lf 50029859676187) (lf 1532087) (lf 63229100089443) (lf 3440993)) (node (lf 352291) (lf 8560262142083443769480) (lf 130307900137643) (lf 113259361976336)))) (node (node (node (node (lf 1543626759) (lf 128653061865496) (lf 1543626759) (lf 1543626759)) (lf 3691323431) (lf 129207314768011) (lf 1974385)) (node (node (lf 113809185431691) (lf 131953610063926) (lf 113809185431691) (lf 113809185431691)) (lf 7583703085) (lf 102158438020455122562727954) (lf 1933500)) (node (node (lf 84023517546404981246148614) (lf 136355548954736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12282290327) (lf 136903762043033) (lf 3375425)) (node (lf 120407194820755) (lf 1876173) (lf 1612345848116297798) (lf 3457387))) (node (node (node (lf 84122371432583) (lf 133051376877596) (lf 84122371432583) (lf 84122371432583)) (lf 7046766631) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 7674566190327676371080) (lf 14630469699) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284441139) (lf 5973385299) (lf 3547567)) (node (lf 118209782145159) (lf 33539064422427) (lf 120410684874907) (lf 3293515)) (node (lf 103914386186381) (lf 113812943986823) (lf 62129454243913) (lf 3539315))) (node (node (node (lf 10403029131) (lf 136350046027806) (lf 10403029131) (lf 10403029131)) (lf 58827831877675) (lf 113813011087502) (lf 2007157)) (node (node (lf 10403111059) (lf 14362124374) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 48934106488855) (lf 3490079)) (node (lf 119307280490633) (lf 4094124077) (lf 778271) (lf 3539287)) (node (lf 10671579279) (lf 7047094345) (lf 136904835670185) (lf 3408255))) (node (node (node (lf 112711552868493) (lf 15704809578) (lf 112711552868493) (lf 112711552868493)) (lf 11879686315) (lf 132505178579089) (lf 1693419988130267224)) (node (node (lf 1237015) (lf 15704342629) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 5973401685) (lf 3277107)) (node (lf 50029859659795) (lf 21475328048) (lf 133606435250403) (lf 3539297)) (node (lf 1400995) (lf 58829979623499) (lf 129207784521898) (lf 126453501706256)))) (node (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (lf 6912663591) (lf 1679437) (lf 1657386792527921232)) (node (node (lf 113810124955787) (lf 113262180548666) (lf 113810124955787) (lf 113810124955787)) (lf 925745) (lf 133605361361107) (lf 3162371)) (node (lf 87421443301511) (lf 101717107875993) (lf 977398781112287384) (lf 3506497)) (node (lf 120409073868947) (lf 47834058006599) (lf 128108608643271) (lf 3309933))) (node (node (node (lf 110511187370119) (lf 100066161770526) (lf 110511187370119) (lf 110511187370119)) (lf 12416524455) (lf 44535523106831) (lf 1666395641519816754)) (node (node (lf 7674638256168252833928) (lf 16241279043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32439284424723) (lf 7852466261) (lf 3162391)) (node (lf 7896026202252887867526) (lf 1414163272302936090) (lf 14698496154) (lf 3490127)) (node (lf 846764701413228684) (lf 127008023109831) (lf 66528037642281) (lf 3252619))) (node (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (lf 58827831861259) (lf 7583965263) (lf 13724918087123332661300)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (lf 8929061900174174208146) (lf 12617996333166656798742) (lf 3260709)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 6376054863) (lf 3473755)) (node (lf 88521357631633) (lf 15638012103) (lf 9150666052578913616040) (lf 3539327))) (node (node (node (lf 17043571204107) (lf 16241680498) (lf 17043571204107) (lf 17043571204107)) (lf 15906250925) (lf 1080978823225868432) (lf 136905641238745)) (node (node (lf 30238650343447) (lf 16241279077) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3424567)) (node (lf 50031738707987) (lf 581699) (lf 827491) (lf 3359079)) (node (lf 10773348927599370633250) (lf 99739700883462732043010058) (lf 13429720636300764741676) (lf 136349106503696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x110248dc4a509d1 0xe6a48ec45f0aaa 0xf6c229491f87c6 0x1f543bf492188ae) (w 0x1b3e3ea86ce8eff 0x24960e489238e2e 0x1e0c376c7c70dd9 0x24a62858814924f)) (q (w 0x2062495c7d50e2d 0x722496c9170a16 0x24c62a8892f82fa 0x24ce47888571162) (w 0x114a49ac05f0145 0x1adc390493788de 0x243249cc37d0e43 0x1ad438f49299252))) (q (q (w 0x1f1249dc6d706fa 0x24fe38d893d8f8e 0x169a4a0c37d0cf2 0x14541cd49438aee) (w 0x251e3ea86e8928b 0x1dbe3e287c70edd 0x155c2b549498ad6 0x2536367876c9297)) (q (w 0x253e35c87d30d39 0x19ea4a8c7d50f81 0x1f4a3e2c6b10f8a 0x1a743b689538faa) (w 0x1f024abc56b12ab 0x1f5438349598efe 0x214c23487e28e0f 0x1cac3b586e092b7)))) (q (q (q (w 0x1e124aec38d03fe 0x25862ce895f8d66 0x1ba24a9c9530f81 0x258e1be86e99256) (w 0x14e24a8c9510df5 0x9042ef49658822 0x25a6014845492cf 0x11544b5c42d123d)) (q (w 0x25be3ea87a492db 0x25c623784730735 0x1b624b9c4090735 0x1efc3ce49758d6e) (w 0x17fe1c685ff0e52 0xa2a35ec7750d79 0x251c3d24977843e 0x25ee14f837c92f3))) (q (q (w 0x25f647685491069 0x1f7a4bfc7dd0d39 0x1b6636c869d0d6e 0x260637787ab0da9) (w 0x20d24b1c9630515 0xe7422a498386b2 0x261e09384f0930b 0x26262a8855311a9)) (q (w 0x115a4c5c17d0395 0x155c424496d92da 0x96c146498d8aa2 0xdf24c8c841131f) (w 0xb5c00849938e2e 0xefc474499583f2 0x1f3437a499791aa 0x1bd60ff82c90db6))))) (q (q (q (q (w 0x16fe14d85bf0c41 0x26661ed83e309e1 0xf6c1e4846d0735 0x26764c081ca9337) (w 0xb624cfc0ff0399 0x9ec34949a185de 0x1c1c38b49a384f2 0x269e1bc833b134b)) (q (w 0x17d24d4c6030c59 0x13144b549ab8c06 0x26be28b868c935b 0x7324d8c6610ca1) (w 0x424d9c37b1246 0xc7c0ad49b590ce 0x26e63ba8772936f 0x1eac39e49bb8e3e))) (q (q (w 0x1cfe3ba873e8e7b 0x1ac437f49bd8de2 0x26fe4a685688d63 0x1d6a4e0c5591091) (w 0x270e3b6875b8faa 0x1b44384c7d10e11 0x21ae4358010938b 0x113a42fc85f0021)) (q (w 0x1f6434e49c7877e 0x2726202853e8fb3 0xdea4a2c5111289 0x27c46249cb9376) (w 0x1acc37749cd90d6 0x274638e828f139f 0x219c461809f0021 0x6924e9c5550aa6)))) (q (q (q (w 0x230a0d2c1a70016 0x211a0d3c8450ac2 0x69e0d385630abe 0xe6c437c86f0021) (w 0x275e2a888e693ab 0x19ea4ecc7d50df5 0x276438b49db927e 0x1c0a4efc30713bb)) (q (w 0x278636b83070d6a 0x278e2c5858d0d21 0x1b4c3a9c7c70ea5 0x1d424f3c4df13cb) (w 0x27a63e087518faa 0x1eba4f5c6b10da5 0x424f6c6250d6e 0x1eac3ed485b90b6))) (q (q (w 0xa3c377c69d0dde 0x27c635b86f293df 0x27ce44584fb1135 0x1b5a4fac7510ed9) (w 0x1dcc2b449f78d6a 0x1aa437b46b58d6a 0x84a165c6df0596 0xe32354c8d910ce)) (q (w 0x163434948678e4a 0x1abc37149f98b16 0x198434446af83fe 0x161c2c6864e8dc7) (w 0x27f62a988a093f7 0x18b24ffc4a709d9 0x19843274a018c1a 0x28162bb85f29407)))))) (q (q (q (q (q (w 0x1db4503c7d50e75 0x282e3e8875c9413 0x1b52506c6610d09 0x18343194a0f8e7a) (w 0x1bb637686fe9423 0x115422780610145 0x27064e088468dff 0x27042b0855d11a9)) (q (w 0x284e20985389383 0x1a741bd892b0fa5 0x22a41ac88308fa7 0x20dc1ac88ae9257) (w 0x285e49d81cc942b 0x211a431c8630021 0x213a50cc5530aae 0x15bc4284a1b8aae))) (q (q (w 0x155c50fc855143b 0x288e17980f49443 0x20f2512c5571099 0x16343264a278aae) (w 0x26040e64a298b0e 0x266c31a4a2b851e 0x144424e84ec945b 0x8c60fa8230945f)) (q (w 0x28c611e82410c69 0x18cc31783e50bb9 0x1b5c3ba87dc9467 0x1f7636c81cc8daf) (w 0x28d62c4858d0d0d 0x28de1f183e90c69 0x15f251cc6b30f51 0x17d251dc0650bea)))) (q (q (q (w 0x11fa51ec2790502 0x1e4251fc391072a 0xf0c22a47918faa 0xcbc104832c9483) (w 0xcbe14e837c865b 0xa74521c9d106f9 0x291e4bc8620948b 0x1ec23dac7c70f69)) (q (w 0x90c15647b18faa 0x8be11f822e8fab 0x87c524ca450fe5 0x15444628a4b813a) (w 0x23a2526c07d0aaa 0x2912527c88d043e 0x1f4437e4a51843e 0x1f0433e4a538f66))) (q (q (w 0x295e22c845494ab 0x29661bc89a50679 0x1a7a52dc6ed0521 0xc36d8a5d8f9a) (w 0x95412e8a5f83fe 0x298e2d9867894c3 0x19ea532c6590cf5 0x1f443d94a678a16)) (q (w 0x29a612d82908f67 0x1ba614686e906f5 0x1a7e350869f0005 0xc12350c3db0795) (w 0x1f0415a86b90df6 0x1bee01884548d73 0x1a8622b86a108a5 0xde2535c7d10dd5))))) (q (q (q (q (w 0x26941bc4a6d86a6 0x26964d2833e94df 0x2342538c25b1161 0x15544444a738aaa) (w 0x15442aa88c494eb 0x29e6238839a94ef 0x167235bc6b70e1d 0x161c2bd470f843e)) (q (w 0x1acc380457b83f6 0x18c03285f694f7 0x29fe208845694fb 0x2a0602f80610bed) (w 0x1044541c5531185 0x1892542c5551312 0x17ca543c4690542 0x195c31f4a898c06))) (q (q (w 0x1cee4b7873a9517 0x2112359c6b30e39 0x10444b7c5550aae 0x195c3484a8d931a) (w 0x2a461ac8a58951f 0x1a52359c6b30f51 0x2a4e32b87a986a6 0x2a4254ac6030d21)) (q (w 0x155c4014a978582 0x2a6e2ab883e9533 0x18f254ec2c10c85 0x15545414a9f8cea) (w 0x291e523828c9507 0x19c2513ca270021 0x27741824aa18996 0xbd434a4aa386f2)))) (q (q (q (w 0x18f42fc8a8e954b 0x2aa632b8694954f 0x2142555c19f0a79 0x1eac3cb4aad8aae) (w 0x1a423d5c70b0f2f 0x1e12557c69705f6 0x1674181878594f6 0x2ac6160833c94f7)) (q (w 0x1e4a559c25b0bcd 0x17a437e8ab58fa2 0x2ade2aa88628dfb 0x1eae19f87ab0bc9) (w 0x115255cc4c7095d 0x18a430a4abb88e2 0x2afe2b785e8957b 0xd4c560c5f90d2d))) (q (q (w 0x2b1635b833a9587 0xa32563c5c90c59 0xa84543897992f2 0x1e4e53587929593) (w 0x10ec05085511399 0x87c18149cd94ee 0x2b2e2fc85e294d7 0x23a2566c5511145)) (q (w 0x15444754acf8aa2 0x2b4e2aa88ca95a3 0x1cca3a4c7cd0e91 0x19ac34a47338f9a) (w 0xa7c14e87fa95ab 0x2b661d984f095af 0x166a3c1c7c70f05 0x115a493c28b124e))))))) (q (q (q (q (q (q (w 0xcc2794adb877e 0xecc2274add805e 0x26b64d684f095bf 0x18b431982470bb9) (w 0x2b8e265839a95c3 0xa2a572c3c109e5 0xe6a376c3070dda 0x13fc33d4ae787ba)) (q (w 0xacc10382b095d3 0xace55385e28563 0x1e162cd8785060d 0x176a575c2ef0651) (w 0x2bb634286890496 0x188a577c7970bcd 0x27b4379497992f2 0x201640280108de7))) (q (q (w 0xe340018a5d0e49 0xadc15f8a5e8e4b 0x806100801093db 0x1a1a52ec56d0c9d) (w 0xa4c31b4af18b66 0x2bd6265869095e7 0x15e257bc4c50a71 0x1141cd45798b0e)) (q (w 0x155446640458416 0x2bee1ee83c695f3 0x15aa57ec9cb0acd 0x19422b4aff88d2) (w 0x1eb63ba87ac9603 0x14fa581c4a509d9 0x25144c34b058816 0x2c1e24f853c930f)))) (q (q (q (w 0x1a22584c411089d 0x13b2585c6850496 0xdf2586c4f307ba 0x1fa2587c30513ba) (w 0xb2c0ff4b118102 0x7244a685668597 0x158408081c89627 0x1f463e886d0962b)) (q (w 0x254e34e89530cf5 0x1f5a4aac9550acd 0x1a742978b179416 0xfcc1fd87249633) (w 0xf941ed85ae87f7 0x2c762bb864c9637 0x14f429c80650835 0xc144f581cc963f))) (q (q (w 0x276e4ed83789643 0x2c8e2f483390c85 0x2c962d986570ced 0x2c9e01383e10091) (w 0x171c31a42498492 0x137c4fa856a9653 0x1d763e8875c9657 0x120e24684830e49)) (q (w 0x19f414985b30c69 0x5bc299448d86fa 0x25342b547d187f2 0x20c23081cb165b) (w 0x2cc60b681c8965f 0x16d428589490cf9 0x40427e89e69293 0x126420c4b33962a))))) (q (q (q (q (w 0x840244b358736 0x13ca010c0bf0176 0xac37f4b37877e 0x1742294b3988aa) (w 0x270c2b34b3b80ca 0x1b5c0e54b3d8a62 0x1ce236bc0930d3a 0xc20086ad0e2a)) (q (w 0x2cfe30485f08803 0x1eb43b94b41880e 0xb4e169864e8ee7 0x11023d6c6670735) (w 0xc125a1c56b1412 0x2cb40e44b4593d6 0x2d1e22f861e965b 0x279e08889e70391))) (q (q (w 0x2d2611385cb0b51 0x15aa5a5c6670c99 0x8f41184b4d88ba 0x1b6636c892e969f) (w 0xe323ebc7d70d39 0xc54276472d8e5a 0x2d463138684925f 0x26523aac7750ea9)) (q (w 0x1adc3ef4b5384ce 0x2d5e34e834116ab 0x1f7c382c7230e09 0x13b2391c69d060a) (w 0x1a2a5acc4e90062 0xb4227468b8646 0xa422b4b5b88a6 0x13a25aecae50782)))) (q (q (q (w 0xf2a5afcb590792 0x188a5b0c44f16b6 0x18241cd4b6388be 0x2d9e08881c896cb) (w 0x1974395876b0f75 0x8fc3464b69871a 0x16a25b5c5cf0b52 0x2dbe2e78b6d844e)) (q (w 0x2dc633282cd0c9d 0xf1a394c7290719 0x2dce2d385a90066 0x16c25bac3c30b61) (w 0x1a124b3c5a712ce 0xac22a4b778b8e 0x2dee330864c96f3 0xd025bec6610d21))) (q (q (w 0xe742774b7f82fa 0x2e0e12085da9703 0x2e1633282cd0ca1 0x14925c3c17d0a65) (w 0x2e2627484f30252 0x1a72395c72b0719 0x9d42ff47db8fb6 0x1dbe3b786769717)) (q (w 0x165c2ce82370b89 0x1d863ba8760846f 0x1a725c6c1a10a85 0x4441824b5596aa) (w 0x2e4603c81c0971f 0xcf25c9c0ef09a1 0x19c20c4b5596aa 0x14c25cac5f30be2)))))) (q (q (q (q (q (w 0x247258bc69d162e 0xefc274491d874a 0x2e662e3862c972f 0x15e2511c0d31445) (w 0x7e416f457983f6 0x8b60fa822c85bf 0x15f2338c58d0ce1 0x7e416e457d83f6)) (q (w 0x9a60fb826885bb 0xb6a170c1f905c1 0x7e416c42db83f2 0x18562c5861485b3) (w 0x176a2ecc5890bb1 0x16242ef45db8b12 0x17762c485dc8bbf 0x26324d0c1f91341))) (q (q (w 0x7d411749cd939a 0x2a862c68aa0845f 0x19722e0c5810b81 0xdfc1d8465d8b0a) (w 0x100e1c084028763 0x9821ffc38107fd 0x16042e1426183de 0x17162c085c48b87)) (q (w 0xb2232fc5850cbd 0x7c416342c983e2 0x18062c18600858f 0x124a24bc383092d) (w 0xe0c24a44938706 0x88e0f68222892b 0xeb21d7c37f075d 0x7cc2b943ad86fe)))) (q (q (q (w 0x15c60f985708ae7 0x267a2bac1f30ae9 0x274c50c499f8aae 0x28be08e8a2e93a7) (w 0x262a55ec58b1579 0x7c437a498b8aae 0x10061c084008deb 0x263251dc1fb1475)) (q (w 0x7bc5304a4d949a 0x2cae2a98b2a94c3 0x2d0a1fdc38107f5 0x158c5974b438aaa) (w 0x2cce2ab8b32965f 0x2cb2241c3830905 0x154459e4b2d8aae 0x1aae3558002967b))) (q (q (w 0xa356c6ad0005 0x1a9400146a38d46 0xe35380028d4b 0x7fa353c6db03fd) (w 0x1b7c0ff46db8dba 0x7fe37081fe8dbb 0x1a721c6c7270719 0x1f1c363469d8fbe)) (q (w 0x1b263ba86c88d8f 0x1de2366c7750d99 0x1f3439746df8f9a 0x1afe3e686be8dc3) (w 0x1b6a351c7cf0d45 0x1f3c1c646db8f9e 0x1a963df86a4871b 0xa393c7bf0e51))))) (q (q (q (q (w 0x1e8c36e40038f46 0x1b0e3b586c28dbb 0x1d32394c76b0e6d 0x1dac3b3472f8ed6) (w 0x1aae3b586aa8e6f 0x1c4a395c76b0e55 0x1c5435647138e2a 0x7d60fa80108d5b)) (q (w 0x42102c2050021 0x7ac00841fb83f6 0x7de0fb801083d7 0x420fcc1f90021) (w 0x21b400842038406 0x1d3641e80108e2b 0x423b3c8730021 0x21ec008476b90fe))) (q (q (w 0x1de641180108eeb 0x423d1c8830021 0x1f9c00847bf90ee 0x2600482128023) (w 0x84a006c00d0425 0xe142b9400f801e 0x15c61c285708427 0x84a2b9c3850ae9)) (q (w 0x15fc2b842138afe 0x15ce2bf85728ae3 0x2af22bac5870af9 0x15845b3457d8866) (w 0x1f360318a3a8f8f 0x26823e7c39d089d 0x240fc430d861a 0xd641bc47df801a)))) (q (q (q (w 0x16e42dd895c8fcf 0x20f64a787169047 0x21b633d89e909b9 0xc12439c40516c1) (w 0x183457048778e0a 0x193c263865490f7 0x111c50781ca90ff 0x27a6030841c9107)) (q (w 0x1852507c455089e 0x1ab230ac6950502 0x28ee0e6810f0212 0x1c9255ec66316ed) (w 0x188a5b3c3a7073e 0x36c2564b9b9472 0x2e7e07084ac973b 0x1aba5d0c6ad0ef9))) (q (q (w 0x20f41be4ba38476 0xdf449f867c974b 0x18b414985b3174f 0x1ab43a74ba98c66) (w 0x297615a8a5c9757 0x1a5c2e5827d0559 0x2eb6306862d0c66 0x7225d7c3c509e5)) (q (w 0xfea5d8c97f13ee 0x1c841bc43fb8922 0x21b6082886c9767 0x111a5dac83d06f1) (w 0x131c34a4bb78e7a 0x2eee1b386949773 0x2e525dec6570c79 0x1e2c2e04bbf8c06)))))))) (q (q (q (q (q (q (q (w 0x2e842b84bc18db6 0x6760ce853e9787 0x2ed24c2c07d1309 0x1cc41d74bc586b2) (w 0x18543484bc78d5a 0x14fa5e4c66b0c2b 0x19ac3484bcb82ce 0x2f3e24084ec979b)) (q (w 0x2f461be86b30c49 0x19c25e9c2fb0d2d 0x34407942fb85f6 0x13ca5eac1c3037e) (w 0xbec34b4bd7805a 0x116431642fb8d22 0x178c138860097b3 0x2c661fc8b1884e3))) (q (q (w 0x190a5edc12309d9 0x126c5c94bdd8ada 0x1abc3d04b938cce 0x2f8657a82fa97bf) (w 0x13c427480db0961 0x169a5f2c3b917c7 0x2fa61dc8be78b92 0xbea5f2c39117c9)) (q (w 0xee42d34beb8722 0x2fbe1dc84f097db 0x2fc61ef83db0c59 0x2fce31983e50c5d) (w 0x2fd61e2822b0b61 0x111a5fbc60d0735 0xe9e1d384df002e 0x19325fcc5770be1)))) (q (q (q (w 0x89c2d74bfb8936 0x2fee3338bfa97fb 0xb345ffc6690c9d 0x180c3068b1e9803) (w 0x109c21184409807 0x1c9c3b2854e980b 0x301e2b685a68ecb 0x18fc31e80cf0925)) (q (w 0x181420585f0819f 0x302e21880b69813 0x2eba606c1e3016d 0x10ac5c54baf826e) (w 0x2e2e2da861f0c4a 0x16ba607cbb30eed 0xee42e48b0d062e 0x304e13c82689823))) (q (q (w 0x14fa60ac06d037d 0x30660d08c17882e 0x16a260dc041049d 0x1a5a60ec5b107be) (w 0xd6457e4c1f868e 0x30861e284f095fb 0x26a2611cbf109d1 0x308c612c3e307d2)) (q (w 0xb443274c238c06 0xd9c0df4c278cd2 0x14fc06f84ae9853 0x106400584ac9857) (w 0x30be1d284da985b 0x30c61c883db17c5 0x14fa619c0f7179d 0x106c29f4c3587e2))))) (q (q (q (q (w 0x12bc00580df186f 0x2a4c1bc4c39963e 0x4cc6104a9392a6 0x30f609984f09877) (w 0x8b235ac6b512fd 0x18343484c3f8066 0x12041f882b29883 0x169a159c53d0a7e)) (q (w 0x13c261fc5a9187e 0x30fa621c3b90a26 0x16a45b5868d061e 0x123c08484e0861f) (w 0x311e30285f0988b 0xe6a624c5d10735 0x169a625c5130a1e 0x17345f64c4d8b9a))) (q (q (w 0x313e09b8c2097db 0x31462d383dd16e5 0x146628d85190735 0x14e2629c1011659) (w 0x28f434b4c2b9856 0x63429e4a3d8c16 0x315e2e3830e98ab 0xbc11f83130459)) (q (w 0x1a1a62cc4f10b5a 0x1a3262dc66d063a 0x2cfa62cc3b918b2 0xd9434b4b3f8816) (w 0xd8434a4c5d8c16 0x182460f4c5f8cda 0x1ed431e4c61960a 0xdac34b4c638fb2)))) (q (q (q (w 0x1a32633c60b18cb 0x31ae2e78c698642 0x174c31782430d19 0x58a637c60318db) (w 0x121c1fd4c718082 0x31ce22c863487f7 0x30ba63ac7b30fad 0x2dac61f4c2f8916)) (q (w 0x31e6255865498ef 0x72263dc2810d29 0x10bc29c4c7d81fe 0x12946258b7d18ff) (w 0x320e03980b49903 0x2df2642c60f0d25 0x127c643c39b0c1a 0x19345cf864e9913))) (q (q (w 0x322e06286aa973f 0x176a3e7c3f10f9d 0x18141cd4c8d848e 0x32461df85a6991f) (w 0x324e22783dd16c1 0x30aa64ac4c512c9 0x101c1cd4c97880a 0x1cc41c383ae9933)) (q (w 0x14c06286ad0802 0x136c2978531003e 0x9ec1344c9b89ba 0xf044b484f0993b) (w 0xe443358aec92d3 0x328604b8456993f 0x18f432182e70cbd 0x329626389649947)))))) (q (q (q (q (q (w 0x31de346832318ed 0x325a5e4cbc90735 0x2f341cd4c97872a 0x72c0b58a3a979b) (w 0x136c00f83ae994f 0x122c64d4ca989ba 0xe6c2658a949937 0x2a52655c3e308da)) (q (w 0xecc5f14cad898e 0x17c2294caf8722 0x32ce20a85f71963 0x180c6128af50a39) (w 0xe6c6528a94996b 0x311a65bc46d08e2 0x112429c4c47880e 0xa8c15286ae9973))) (q (q (w 0x16ec10d85989977 0x18ee31d8304997b 0x26a265fc1110399 0xfc42294cc188b2) (w 0x3316015822c9987 0x114a663c0dd0a79 0x4bc2764cc9882a 0x198c3264ccb8952)) (q (w 0x12ac0cf8542999b 0x24de2038936999f 0x171c4e3842f0c59 0x101c2274cd188da) (w 0x29e62368a7899a7 0x2d8256fc47115bd 0xe6a66ac38f080e 0x335e3018c2515ea)))) (q (q (q (w 0x18d266cc9390eed 0x33763438cdb8486 0xefc4e389e908a9 0xe3c1ca851c93d3) (w 0x33861f4851c99bf 0x2fca671c3b3141d 0xd2429e4ce58c06 0x199c24f86950ca6)) (q (w 0x1d443ad8c9a99cf 0x1eea3adc5670eda 0x1dcc2b54c9b8e56 0x2dd61158b748ee7) (w 0x16ba62ac4ab18a9 0x12c2674c22b0786 0x36c5cb4ceb898a 0x1a5a676c3bf09e2))) (q (q (w 0x132c5cb4cef885e 0x35c59b4cf1898e 0xc4c3444cf381be 0x169c1f489668627) (w 0x1dbe3b7856a99eb 0x33de1ca860d05f5 0x33e62e783270d19 0x313267dc05d08ad)) (q (w 0xd6419f4c4d876a 0x33fe11e822c99fb 0x328a680c45912ad 0x10cc1cd4c9b9936) (w 0x173c19086869a07 0x19f430e837c9a0b 0x26e449e87170ad6 0x341e4bf87d9129e))))) (q (q (q (q (w 0x1372684c3b708a9 0x6140ed4d0b8916 0x343e24584da9a1b 0xe3c1ee8c25141d) (w 0x34463368688984b 0xcfa689c4cb0d0d 0x19fc3164d158d6e 0x1e268bc60d0d22)) (q (w 0x5cc2984d198862 0x34762bb89669a37 0x347e01780db03e9 0x2092690c3c109e1) (w 0x15aa691c54906ce 0xd646074d2599b2 0x34a60c2885a9a4f 0x129c279844d0a85))) (q (q (w 0x142c09188069a57 0x17da696c89b13e6 0x14dc22b4d2f8aee 0x25b2698cae50782) (w 0x34d62788d33898a 0x34a269bcae50782 0xfe44464d29830e 0x5d40bc86ac9a73)) (q (w 0xa5414c86a69a77 0x34fe21486009a7b 0xde26a0c54915f9 0x11dc5084d4386aa) (w 0xa5414c81fe9a8b 0x924126868c9a8f 0x3442d4249964e 0x33fa6a4c891001e)))) (q (q (q (w 0x152459e4cff8056 0x35260048d489a97 0x353626584c50c99 0x35326a7c3530d35) (w 0x1f44b64d518aee 0x355626284ac9aa7 0x10024fac9f51295 0x335c44b4d57809e)) (q (w 0x14fc06f85389ab3 0x35761b486949ab7 0x10725cec4c51739 0x10bc20c4d5f885a) (w 0xe442914d618be6 0x22446a445218a42 0x35260c581bc8a47 0x9145934d6386ce))) (q (q (w 0x3522593c0b70176 0x16d45d34d4981d2 0x25642cd4ba7853e 0x70a4acc5b50cfa) (w 0x82068c1bf01a2 0x359605f824d07da 0x359e13e827f0d2d 0x35a604d809710b5)) (q (w 0x31e26b5c3e90735 0x193a6b6c85b132a 0x18ca6b7c2d10cca 0x15740e54d7184fa) (w 0xed41cd4d7382de 0x29ea6bbc9c91aeb 0x35c279839d043e 0x104c50c81ab0346))))))) (q (q (q (q (q (q (w 0x15bc4c6853712de 0xb041988a8d155a 0x25b42fc8af49af3 0xc1438087970bc6) (w 0xf0457280f70052 0x35e440f818d144e 0x14dc20983f10582 0x289450c898d12de)) (q (w 0x2a34556856f0aae 0x35ee10f83069af3 0x178c3cc8d7d8e0a 0x2b9407b8be10bf2) (w 0x35e44208aab144e 0x104c1f886390ade 0x312c5468aad0a6e 0x28644c6896f080a))) (q (q (w 0x21da6bcc557144a 0x299c57287cb01ee 0xad406e8657144e 0x35e442a86550c9a) (w 0x104c546858f0af2 0x2a6462588570a6e 0x26344b78405128a 0x21de2ab8a251432)) (q (w 0x132c33e86b90ca1 0x16bc4b685750b66 0x289c56e80290b62 0x2cdc67983bf01ee) (w 0x312c42b8877109e 0x2a3420284130a6e 0x26344b78a19144a 0x2b2235cc4f50aae)))) (q (q (q (w 0x10cc2fa885304a2 0xe6c2ba85b308da 0x26642d885af0fc6 0xac04d84a50932) (w 0x1745138b5d0052 0x271c1df845700fa 0x25bc50c8a2519e6 0x340a43bc557131a)) (q (w 0x2a6658485f11332 0xa3c10f836f1535 0x11b442982a11322 0x1f404d839b0fc6) (w 0x286c5ad84571332 0x12942bd8a99155a 0xf04572849910ee 0x28644b7898d0aae))) (q (q (w 0x2a3c31e4ac9944a 0x2a645108add8f6e 0x2b2450d857b13e2 0xe6c29f843310ee) (w 0x126442a8b5b1332 0xf045728481094a 0x26344b78a19144a 0x1adc1a9833e9437)) (q (w 0x13ca564cadd0d2e 0x126429c4add9972 0x28644c6839b16bb 0x4dc54d4cb9944a) (w 0x14f406b86b9144e 0x32e4209844909d2 0xe6c24c896f15ba 0x11cc4c68a19144a))))) (q (q (q (q (w 0x289a56ec96f08de 0x14e44c64cb981ae 0x1a543da8bbc99e7 0x1eac2f283530f2a) (w 0x10e442085f904b6 0x1e5624081670342 0x2b744b7809708a5 0xf0404d8450977b)) (q (w 0x26342538cf29af3 0x2ef45134cf39432 0x25bc50c8d7919e6 0x26c22a4bbd95ba) (w 0x2c9a6bcc3c119e7 0x2b84140807b03ca 0x13b462584cb0d2a 0xefc25380d7031a))) (q (q (w 0x11541d9839b145e 0x35e45138a25080a 0x2ef42098a1915ba 0x129c29e896f131a) (w 0x104c56e8d79144e 0x28644c6896f177a 0x13cc06b853c9aff 0x289c2538d7f089a)) (q (w 0x104c56e8a191af2 0x35fe4b7898d177a 0x251c2d78215051d 0xdf45d38717109e) (w 0x2b7422a807d053e 0x215c27a8d7f10a6 0x101450c84e91896 0x28944c6896f177a)))) (q (q (q (w 0x4bc09b8a269b03 0xfa46c04d839432 0x28644b783b309d2 0x2ad43d982b29b03) (w 0x361e6c18a9a9b0b 0x36042538d79144d 0x26342098add1432 0x361a56ecbbd12de)) (q (w 0x286427484f30d72 0x36064b7898d0826 0x1e0455a825b0bd1 0x2fec51085b50b2e) (w 0x2864556858f0af2 0x1e041df884e8f03 0x13b4420850f10ae 0xf0451380d71556))) (q (q (w 0x126429e8d81073a 0x28645128add0736 0x104c2028a8d07e2 0x214c4b7898d177a) (w 0x17429d4add9afe 0x113a29dc41308ae 0xa450d4bbd88e2 0xe6c2198cb29437)) (q (w 0x28941e083b3144e 0x2a344b785f11432 0xa402f8a269aff 0x17dc6bf8a9908ae) (w 0x129c25284990af6 0x28645128a8d12ca 0x14fa54cc98d12de 0x286c5138d7f80ba)))))) (q (q (q (q (q (w 0x2634253896f08ae 0x17e43114d879432 0x18f452983069b13 0x2b22529c6850cae) (w 0x59c24087950866 0x684420825b00ae 0x288442a8aad0a7e 0x289c2c78a99094a)) (q (w 0xecc1cd84a70782 0x286424c896f1b0e 0xdea3caca25131a 0x17e4564c69706a6) (w 0x361e23482a10c46 0x13d4289848d10ad 0x361c429847112d2 0x361438c87c30f4e))) (q (q (w 0x104c29b839b144e 0x21545108795080a 0x289425384a50932 0x2b743f1896f1432) (w 0x163c54c8aad131a 0xf0465c84ec8e33 0x14e429e8d810d72 0x26344b78a191426)) (q (w 0x115401486fe8d73 0x1e561d98471161a 0x207c2fc83590f55 0x21040c68af504b6) (w 0xdbc5138a2109da 0x2a6c1e08bfb1b06 0x1ae40b38d810736 0x14e429e84050826)))) (q (q (q (w 0x25bc50c8a250f2a 0x15e4556898d15ba 0x1e5638c858f1532 0x67c42b87811081) (w 0xecc5138bc90736 0x10146c0839d0782 0x284c29c853d07e2 0x26344b78a19144a)) (q (w 0x214c38c858f1532 0x1ae454d47198f2a 0xefc59b853b1b06 0x28644b78719109e) (w 0x2fa467a453b931a 0x10142ba8c4b0736 0x213c1df8a25151a 0x1264252896f0e32))) (q (q (w 0x14fa35cc98d1432 0x1c6442786b910ee 0x362235cc53b131a 0x15d44a385f50f4a) (w 0x214c64882a1051e 0x2c6c56f83e5042a 0x2724513839b00be 0x21dc50d845900fa)) (q (w 0x1f8c51289c708ae 0x1c6442783bf15ba 0x126425284a712de 0x1e064c68a190a76) (w 0x15d41cd8d1f1839 0x1e0454684050826 0x129424c86b909e2 0xefc4c68a250a76))))) (q (q (q (q (w 0x28644b78719109e 0x13a468f84f08a77 0x14ee2ab853a8d73 0xa3a38cc9f10519) (w 0x10b423e46f38de6 0x1e564d2837a8f03 0xdf23d3c3591545 0x33ac27847ab93be)) (q (w 0x21de06c81f88f87 0x19344b7c2f505b1 0x357c22a498d8caa 0x28664d68454934b) (w 0x277e1ac89df06f1 0x13cc27683dd0791 0x288625286549437 0x129432682f50ca9))) (q (q (w 0x289416c8654944b 0x65c55b4a25894a 0x289e53b853b0336 0x2a36099812d10d5) (w 0x169c2d882410459 0x190c49c87b69533 0xa741608a990ada 0x28425487f311de)) (q (w 0x13144b689cd013a 0x14ec59b84f10902 0x262453b83bf13ae 0x87435549cd911a) (w 0xc141838d47057e 0x1c84382837d1a86 0x23ac12d85e90f32 0x115c2b683f1082a)))) (q (q (q (w 0x2a340ec8a990096 0x228c4e680f70266 0xefc1b98371111a 0x23944c48a770a76) (w 0x1fca4e6c8b710d2 0xa7c14e88ed08ea 0x3dc69a84f29537 0xdf438b89d9060e)) (q (w 0x292a556c4551536 0x223410f8aad00fa 0x2745244a4b86e6 0x10bc2294a4980fa) (w 0x23b2556c99b15c2 0x23c45248aad174e 0x87c4a285110a2e 0x292627a83b30782))) (q (q (w 0x31c15b85bb14bd 0x166c1298259002e 0xa2c14783070606 0x1c5c4a389d90efe) (w 0x2f2556c21f06fa 0x18d43f985dd049a 0xa4c14e8a9b0bbb 0x23c44ac88ed155a)) (q (w 0x87c45b886911ca 0x114c2188b2692b3 0x2ab614e8a9b0fe6 0xb042b6865511dd) (w 0x1dfc181859d056a 0x2ab41be871713b2 0x292452689591896 0xdc445184f509c6))))))))) (q (q (q (q (q (q (q (q (w 0xe741b9888d043e 0x15ca4acca4b0766 0x5c06382c11742 0xc0c2ce825b04b2) (w 0x1dfc145828f060e 0xdf438b894713b2 0x28bc4354a49843e 0x10bc02d82490736)) (q (w 0x114c31980bb017a 0xa7454d88ed0fe6 0x29345248293053e 0xf041ce88b710d2) (w 0x177447642498766 0xa4c14f829d1536 0x21a41248a4d1492 0x25641d9839d116e))) (q (q (w 0xdc444688a31496 0x29dc4eb853b06e6 0x9264e68acf1312 0x13c22eec35906f5) (w 0x25661e08ae5098a 0x9224e6c29d1491 0x15b42f442498aa2 0x2a6e1608aa2949b)) (q (w 0x14f2556c0a11481 0xee454c4ab7894e 0x351c12c86aa95bb 0x1c8435b8377067e) (w 0x29ec3c382bf056e 0x17c23c3c21f0b3a 0x14ea53dc5f7193a 0xfa42d741d783ae)))) (q (q (q (w 0x16bc5288ad29743 0x14fc2058b3507d2 0x190257cc25b15f2 0xd4c3d98c9d9552) (w 0x2be414686e90dd6 0x12042528a730582 0x1fbc27984f1053a 0x1404c802b005a)) (q (w 0x230c464807d0492 0x227c1b98a750aa6 0x155429d81d706e2 0x218c030853e95f3) (w 0x154c4618249094e 0x14f457c855503ae 0x2c3a0ebc1d70492 0x7640eb4af9853a))) (q (q (w 0x4b440241d78a76 0xefc2d84b0f901a 0x7d452887671973 0x1f44e981fb0022) (w 0x14ec050809d013e 0x34d60ec853a93a7 0x2f0a4e9c9d310b5 0xa34321825b04b2)) (q (w 0x23844a387b10582 0x1204255821d0e2e 0x14f45228a5106fa 0x1fc444589fd053a) (w 0x34ac1b88865116a 0x924060819706e6 0x75c04e807d0aa6 0x274a522cd350a76))))) (q (q (q (q (w 0x14ec050809f06e6 0x1daa0ebc1d7148a 0x1de40fd8a25152e 0x2b4a4e9c85b10be) (w 0x15b41ce83c50f0e 0x29cc2528a2509e6 0xd6453a8013152e 0x22cc430889f1052)) (q (w 0x15544e98d31118e 0x6240b3837106e6 0x75c12481db0336 0xe742ce47878a76) (w 0x115c2b688db042e 0x10442fb857703fe 0x94c12c88dd0d56 0x1dfc19f825104b6))) (q (q (w 0xadc15f87170e0e 0x2a5c548837911c2 0x27f4415801306b2 0x22d446b89b51116) (w 0x66c3c38a8310ca 0xdcc1b881670312 0x154c124853b03b6 0x1e44526478783ae)) (q (w 0xde446d87170b62 0x96c4ef8359043e 0xfc429d837113fa 0x92422b841111ba) (w 0x274e0eb85531506 0x236c56b821f0dd9 0x1bb62398b1b08e2 0x6f447083531535)))) (q (q (q (w 0xe6c29e84c9093e 0x104446e825b0dda 0x115422b89c913fa 0x274c415818906e2) (w 0x92429d802f0062 0x236454180f703ae 0x66c29f46ed8aa6 0x1bb444549d38826)) (q (w 0x2a0c4e989b50262 0x1e1c2a982490a76 0xc1c2b786fc8263 0x217c512825b0ed6) (w 0x216c10f81fb06e2 0xfc420887670f7e 0x7d40fd84570b62 0x75429e46ed93a6))) (q (q (w 0x4d407b86ed09ce 0x30543f741d58266 0x2a8c57c882906a6 0xee41cd46ed8f4e) (w 0x1e9e252853c8dfb 0x227c37682c114e6 0x218c5138a7506e2 0x4c409a813303aa)) (q (w 0x92429d878701ee 0x14f2098c1d70aaa 0x4c40cb81db01b6 0x4c6124853b03ae) (w 0x17da0eac3bf1531 0x120432141d78822 0x88410c8a5e8493 0x4c40e7853a8ddb)))))) (q (q (q (q (q (w 0xb7c17a86868f0f 0x277e15087ea93a7 0x2922513c5f90be9 0x104c29f4a45873a) (w 0x294614f87aa9493 0x14fc253841310b5 0xdcc448853d1a6e 0x4c42a8888d03a2)) (q (w 0x2a4629d878706e6 0xa2a54dc7b30c81 0x7440984aa393e2 0x217a5e1c53b15f3) (w 0x229c69b853d094e 0x161c5128900982b 0x14f4252876a9a57 0xb0455b8d2b1a6e))) (q (q (w 0xdf438b89d90606 0xb041814c15982a 0xdcc5248c149a57 0x29145254c1586e2) (w 0x275c1b888b71146 0x1c5c4a3828b03de 0x154410f853b06fa 0x2a4410f829f182a)) (q (w 0x291629d87871786 0xe6c3b381f51839 0x104420284130aea 0x14fc2528499094e) (w 0x23d2525cd370a7a 0x2a462c385891922 0x4c454881d11495 0x292e522853b0f0e)))) (q (q (q (w 0x2cda60ac5511119 0x2b6c22a8bc3135a 0x2a445258acf077e 0x286459b49ad948a) (w 0x25b250cc3bf15b6 0x23b2522c4c509c6 0xa4c4b14a4b8aa2 0x2b44319825b1a63)) (q (w 0x266c2298407085e 0x34dc4d68a4b0736 0x2b3c10f8371159a 0x13cc1b98c151432) (w 0x14ec4eb8a45161a 0x357e2a888ee9a6b 0xad4160856d0ca6 0x27643bf83030b3a))) (q (q (w 0x1ea41bc4653843e 0x132c32987170eff 0x2914279839d1a6a 0xdc45668373182a) (w 0x275c29d8a19159e 0xc0c1608d5e8ca7 0x1ea41bc871713b2 0xdc4566849b098e)) (q (w 0x249a69ac21f0a76 0x18b412d82930b66 0x101c2178ad10c66 0x34d41cd899b08a6) (w 0x13b4278839d0766 0x2864567821f0ca6 0x275c1b88d37159a 0x292c29d8373182a))))) (q (q (q (q (w 0x15fc52f4653935a 0xefc2d74927870a 0x14ec57c865293af 0x291456c89d48ca7) (w 0x292e437853d0932 0x23f423a82ad0c5d 0x82c10785890b16 0x82e1e08d3708aa)) (q (w 0x129c52489c91495 0x194c5e1820b0a7a 0x2322105c787135a 0xf7c27846538aaa) (w 0x2764181478787d2 0x73c29f49ad8e2e 0x82c53b853b0262 0xc0c142833a9497))) (q (q (w 0xde438b89d90e0e 0x1fbc0ef882906b2 0x10344314acd853a 0x16c45f483c50736) (w 0x29dc10a821f15a6 0x190c2b683030ca6 0x2b344c989d90f62 0x155444f88cf0582)) (q (w 0xdcc53a83711496 0x129453984990902 0x14ec09881cf0a7a 0x14fa525c20b14ee) (w 0xe6c4318acd881a 0x2b4c2d88c1d078a 0x15b41818215043e 0x1c5c4ec87b10c86)))) (q (q (q (w 0x155444f82c112f6 0x12041b98a7506e2 0x14f42528a730932 0x29dc09881cf0ca6) (w 0x194e105853b1496 0x2ada3d8c2f11549 0x14ec3298a4b832e 0x14ec0e9820b14ee)) (q (w 0xb42d8420b8262 0x12a42ba46538056 0x11362268a7a94e7 0x29d61c7899919c5) (w 0x3ca53bca370735 0x70426380d505fa 0x17e4034853d0d32 0x179c054818903ba))) (q (q (w 0xd6455a86bd1056 0x1ba437586f106a6 0x104446e825b051a 0x62429f406987e2) (w 0x237451386228153 0x1c74128825b1472 0x20ac1ac85dd0dd2 0x14ec4fe80690152)) (q (w 0x82c4c48a830262 0x1a623482a10aa6 0x1a435ec3710a75 0x17e422c862280d3) (w 0x2a142fa84530dd7 0x94412d8a3911ba 0xd641bd86e90e3a 0x289e14f820b1506))))))) (q (q (q (q (q (q (w 0x20ac51383711141 0x1a43f8809d03be 0x82c54181310a76 0x2c09f40698aa6) (w 0x1bac5ad4a27800a 0x96c46e8a850bea 0x1c1c51c833f04a2 0xd641bd87170e3a)) (q (w 0x66c0cb882b136a 0x262454181670312 0x154c14f86bd13fa 0x14fa375c20b0a76) (w 0x2a161058989150a 0x16442d985ad11b5 0x17a431282150ada 0x251c3c88a390516))) (q (q (w 0x11241be87170e3a 0x2a1446e825b08b2 0xa7c35e89fd0dd6 0x82c54183f10aa6) (w 0x35dc25089b48b5b 0x14f44e688db1482 0xd6441581df0fe2 0xe7445a886511b2)) (q (w 0x249a4e6c3731116 0x13406582b70bfa 0x179c2f48019042e 0x1e44145833f0676) (w 0xdec38b89470e0e 0x11541b9888b139a 0x14fc1f884130b5a 0x96c43289891506)))) (q (q (q (w 0x1f43758a8511ba 0xa7c35e89fd00d2 0x82c29d81310aa6 0x16b656085e680d3) (w 0x1a4105855311bd 0x17f638b837880d3 0x2e4235ec2c1134d 0x1a5c55c860f01aa)) (q (w 0x20ac0ef86950a7a 0x238435e835306b2 0x183c0798b908d7b 0x1a5c62a84c70cd2) (w 0x7740ef86950a7a 0x1bae1a983591056 0x26d44e6c3b71575 0x195458384ab0736))) (q (q (w 0xcec2f482b50ada 0xde438b87070f22 0x2a1446e825b0d7a 0x14fc1f884050826) (w 0xdcc44581d311b2 0x2a0c0e7837113fa 0x4c4105898900d2 0x96c35e86eb0a76)) (q (w 0x2a14202841311ba 0x2a0c034888b0a7e 0x73c1b889fd06e6 0x82c4c4853b0262) (w 0x4c6583839a80d3 0x1a20e7cbb90a79 0x171c2d440698aa6 0x82e1da8ba083a7))))) (q (q (q (q (w 0xf2a29dc3df0795 0x15bc31f46bd87ba 0xb4e33082d28dd7 0x1f7a3c8c5d10c59) (w 0x16241a585f30c16 0x2c2c34289a105de 0xd0c34a49898d12 0x1a1a4fec6610c9e)) (q (w 0xb644d082111ad6 0x1934070898913fa 0x1a424c4c6610c9e 0xd9434949fd8c12) (w 0xbbc2c487df0c16 0x1a2458586851342 0x2a0c6a689889507 0x193c32680e113fa))) (q (q (w 0x10bc2fb49898cc2 0xa7c5234a838be6 0x21404987e2948f 0x211404087ee950b) (w 0x24c3ee4aa5950a 0x2b0608884dc9577 0x227c422816d1051 0x214c0b68834959f)) (q (w 0x117c2214ad1915a 0x24241d2844695a7 0xa7c3104ad9919e 0x2b16562869c95f3) (w 0x240400680090ed5 0x34004885e960f 0x1d325c8c00f114e 0x3c4268009001a)))) (q (q (q (w 0x30741e34bb9909a 0x30562bb85b09787 0x1a42671c5770b51 0x182c2f94c7b98f6) (w 0x118423488ce9a6b 0x20e428588009abf 0x23c4285880e9003 0x252623489489ad7)) (q (w 0x18ba6c0c549104d 0xfe42204d838c06 0x36161fc84428883 0x1d7a6c3c4a91435) (w 0x1d7e297839d176e 0x1a4a5dbc49d0735 0x15bc4494d898cc2 0x2f421a807a9b17))) (q (q (w 0x16245b94d8d816a 0xfa45c14d8f8726 0x14fa5c1c6870d12 0x11f26c8c4170322) (w 0xe9411b4d93872a 0x25c04d874c9b2b 0x366622f85689b2f 0x16a42d383db1461)) (q (w 0xaac5dc4d9b8baa 0x8f45dc4d9d8552 0x367e31686350c1e 0x2a52678ccf114f1) (w 0x18ba5e9c60317a6 0x183c6b84da18b8e 0x368e30786969ae3 0x183c6d1827d17e5)))))) (q (q (q (q (q (w 0x96c51e88509b4b 0x21041a987810dd2 0x1f8c14e8aa506ca 0x369e3078da50d2e) (w 0x33c442384fb0edd 0x1a4442b8a330cae 0x21342368459179a 0x33c631785b300d2)) (q (w 0x349e2a48d270ad1 0x9f41038cf11b4d 0x33c63078da50d2e 0x14e429e80650345) (w 0x211c4018a2f1b4f 0x16cc3b784fb0a16 0x131c32b88570c5e 0x349c4248bcd0d22))) (q (q (w 0x33c423b80690736 0xdac13e8841103e 0x11646d2869706ca 0x190a3b7c60f109a) (w 0x1a44aa4cf18f6a 0x336e2e98cda9a4f 0x1c7c4dc8c730ad5 0x1a54121835306f2)) (q (w 0x1a427a85d30d0e 0xba4213895c9b4b 0x15ac2b382730986 0x1db41bc837d028e) (w 0x4144a787170d8a 0xe6c4238803079a 0x21343068c4b0a32 0x13d442588431076)))) (q (q (q (w 0x15aa261c83f00d2 0x1a438f89b917b2 0xdec149862e8d8b 0x130c34b83530d8a) (w 0x31d431f44c389ea 0x8cc1b784c28d8b 0x130e6d2866b0ba6 0x318c24084e9108d)) (q (w 0x255c50f83db09fa 0x183422c884f0736 0x1a431786350b52 0x90c42a85751006) (w 0x1984335823f064e 0x31bc585868d0cae 0x317c5dc85d30986 0x287c36244c3909a))) (q (q (w 0x16a441f884f0582 0x1a342ba823f0642 0x215432b85d318de 0x1a426188410cc2) (w 0xbdc34a46c59616 0x257633686890cda 0x2ed2362c6c51772 0x1a45ecc69506a6)) (q (w 0x3696362867f18eb 0x96c3eb8ab50bc9 0x17e44278069143e 0x15d43168d9f0b52) (w 0x26a44288cdd0cc2 0x272c2b54a1f9082 0x13d434b835300d2 0x287c149862908b2))))) (q (q (q (q (w 0xd4c607856a8c53 0xe6c034866b0d2a 0x2134314862f0c1a 0x287c1f1845909ea) (w 0x369436284c31772 0x18a633686908987 0x19b434a82f70d0d 0x2122261cda50986)) (q (w 0x11e41cd46c587f2 0x287e0c9853c9397 0x1a0c12583e90bbd 0x337612d85e48d07) (w 0x367e1f483dd1285 0x3696203860917f1 0xcec40f83530381 0x1f5c5ab870902e6))) (q (q (w 0x2d4c03180591082 0x1d3420a85f704a2 0x132425188491382 0x15dc43f82b5093e) (w 0x81c2ef8c3e9383 0xe6c4e08b4a96a7 0xefc1e183b51b4a 0x9a24e0c577109a)) (q (w 0x9e434b4da580ce 0x36ae2f78da51b53 0xe6c5a5c49f1695 0x36ae1a58daa9b5b) (w 0x36be1e380070959 0x36c61e284a90e99 0x36be1cd840b1b5d 0xef45ca84ab0e99)))) (q (q (q (w 0x21fc6d88daf071e 0x17bc0338dab0caa 0x36ae4e08577109a 0x30b425584170e99) (w 0x111c4de828e985b 0x16c05c8a85053e 0x1d324dec3f11502 0x8f44de8419198e)) (q (w 0x180c30588531772 0x30b4326865505ea 0xf8460e81a7042a 0xe441ed83b9077a) (w 0x17cc4e08845073a 0x26f62bb8dab1506 0x21346d58a831b5a 0x2fec1e34c2d8aee))) (q (q (w 0xe6c6168419000a 0x21346d58a83137a 0x2fea4dec9c10aee 0x2fe44268b650aee) (w 0x1d4452a4c2d937a 0x200c27f84db198f 0x92c24084c902c2 0x180c33385df0c9a)) (q (w 0x9c0188b651aa2 0x211c5b983c70b66 0x2134424855b185a 0x2704422839d0aee) (w 0x30b64de8bf910ae 0x2fe44268b4b16c9 0x2d2e6168577137a 0xa2c55282930171)))))))) (q (q (q (q (q (q (q (w 0x11842224c2d8522 0x2a1605c87e3150a 0x8f45dc8c01187d 0x30b4378873f150a) (w 0x21141ce8a8100b2 0x17dc1288bf904f6 0xf841ef83db137a 0x8541dc89c1034e)) (q (w 0x1662bb8b4b183a 0x12ac32a80dd0a81 0x200c27f886c8a83 0x120468f80d502c2) (w 0x20fc53d82d70caa 0x19a45dc823f044e 0x15dc2fb8bf904f6 0x1d342a08b9f0cae))) (q (q (w 0x307442381a700b2 0xf741dc83bd07c2 0x215c4de8b4b0722 0x281202cc9c10aee) (w 0x2dbc5dc860b1346 0x19844c4864f059a 0x16602c81a78aee 0x99454c8c011771)) (q (w 0x15dc2d88241000a 0x9a2132c0591286 0xb46334864f05a2 0x16c4120827b1772) (w 0x99402c89430aee 0x15dc10682d0877b 0xef434b426584ca 0x9041328bb904f2)))) (q (q (q (w 0x1644a185770b62 0xb463de865c84cb 0x19e414b86af0a0a 0x1f0431085bf0cfa) (w 0xc0c38089d91472 0x2a6401781611006 0x16c410a884b1076 0xb3417782f3107e)) (q (w 0xb8c334864f056a 0x177c67a8bb907da 0x180c305885710a6 0x16cc31c884d034e) (w 0x1644a185b10482 0x15dc13285f30bf2 0x69e18b84f080b3 0x1a6a132c41108a5))) (q (q (w 0x25843ed429786d6 0xf942ef42cd8ade 0x13ec27e881c85df 0xc5e285880c85e7) (w 0xb7a1dec50b1005 0x141617a864901c2 0x238a2a0c4810ca9 0x230a18bc2f3062e)) (q (w 0x2d7a2dfc80b09fa 0x206a310c4e907be 0x4a442346f189fa 0x21b621b80788e03) (w 0x193406c831512dd 0x21fc6a6849b09da 0x258602c8854862b 0x25be1c7841d1241))))) (q (q (q (q (w 0xe642c4851f0d09 0x21024d1c3930b1a 0x35724dec36f06e6 0x117c44449c18cd2) (w 0x132c34a4a85912e 0x2d7e04988889697 0x30b639680870d59 0x2b8a6d5c66f0735)) (q (w 0xf8c34b86950866 0x46408f885a95c7 0x1d41b686968233 0xe5428f4dad886e) (w 0x9fc2be4daf871e 0x2e762728b9c8afb 0x365a68cc05b1a31 0x48408c4d97813a))) (q (q (w 0x36c633386908233 0x35225c3c55d170d 0x3c3ef4d4986be 0x36ce23887908fbf) (w 0x342a560c5611581 0x161c3e64d0b8ab2 0x1f462ad87d08f9b 0x30c25c9c5111725)) (q (w 0x156c6174c3187c6 0x31162b08c44985f 0x32fa612c3e31849 0x155c4bf4cbf8ac2) (w 0x249e0f989269b6b 0x2e0a1ccc399193d 0x157c1d34b83946a 0x21ce1c78872874f)))) (q (q (q (w 0x208a376c1ed0dd9 0x158451d48238b02 0x1de03b8dac9477 0x5023adc5510eb5) (w 0x343a09ec13d000e 0x144c65741418ab2 0x2b4e2aa8ad28ab3 0x350264fc5551b31)) (q (w 0x156c58c4d0f8aa2 0x35061ac87d29633 0x2f5a5c8c8a71721 0x1c0d14bd78052) (w 0x15bc2cc4d99800a 0x36de208853e9b5b 0x36e62c4858b0c5d 0x1a1a6ddc3c909e1))) (q (q (w 0x19845c14dbd8cc2 0x16a460e85de9707 0x17cc6d285f09b7f 0x19c13b82689b4b) (w 0x27326e0ca0517f2 0xe8c2414dc38142 0x3400787a29b8b 0x16c26e3c9050012)) (q (w 0x10543504bc39786 0xfe42f44dc9800a 0x373626384ec9b97 0x200a6e7c3ed0091) (w 0x122c31e47018e02 0x3400781fa9ba3 0x7d26e9c5870012 0x1b743884dd5801e)))))) (q (q (q (q (q (w 0x375e2da86788e23 0x2d626ecc4a50c99 0x5a43564ddb894a 0x3f43564ddd82d6) (w 0x37860c9853e9bbf 0x6c25c6c4171719 0x32ec396406b80d6 0x32ee1e285ae8363)) (q (w 0x378e1f283e30d19 0x1f8a6f2c1291005 0x120429e4de78542 0x37ae1d288449bd3) (w 0x16642a805910a1 0x374a6f6c2c10609 0x111a6f7c31d0642 0x2c3a6f8c97f0e7e))) (q (q (w 0x2012587c4d30266 0x24409800d001e 0x243df48059026 0x204e47c800f001a) (w 0x37ce007800903ed 0x3c006800910c5 0x87c4444df59192 0x5b44164df79196)) (q (w 0x37ee0e5898b1bf3 0x23a26fec5c7187d 0x5f46fc4dff8ade 0x380604288d09bf3) (w 0x203608880ff1019 0x22523c2c21f0f09 0x2552701c88504b6 0x3816034881b0a16)))) (q (q (q (w 0x381e3bc854910d5 0x70c0de805700f1 0x5cc0be881e80f3 0x382e0b788269c13) (w 0x202442081011141 0x201c080888a9c1b 0x3fc40a480d901a 0x36144444e0f843e)) (q (w 0x26044c54d85912a 0x243b34e11851a 0x384e47a800d001e 0x28aa583c00f160d) (w 0x210407f8081043e 0x385640487eb1152 0x1a72708c0811c21 0x87c4864aa39546))) (q (q (w 0x11d431a4e179136 0xf6c1f1891a9c33 0x220e2b188829c37 0x38761d28093088d) (w 0x13b270fc111060d 0x195c52e4e2190ee 0x1e0c33c83030b32 0x34d252ec93d0d62)) (q (w 0xa7c1bd4d3584c6 0x18c623a86309c47 0x7da712c2bf0611 0x285a713c11d024e) (w 0x1a12714c29d0102 0x241a715c58d0b12 0xa3c4c78895043e 0x38be12182ae9c5b))))) (q (q (q (q (w 0x2ec05b8245055d 0xc941938df49c63 0x38d61d284449c67 0x349603483171a49) (w 0x38de0be80810395 0x211a708c25b1c21 0x1a44a74e398102 0x2d3271ec7171c77)) (q (w 0x62c4da4b4d8a0e 0xd941b086a89c7f 0x390e03e84549c83 0x2902722c4ab1555) (w 0x10ac2ff4e478136 0x39263cb85e48bff 0x2f0a725c4111ab5 0x104c68f4e4d8ca6))) (q (q (w 0x39462088b5a9c9f 0x394e04b841308a5 0x1a1a72ac1790d3d 0x345434e4e578b8e) (w 0x155e2ab8bb49a2b 0x181472cc4070be9 0x397603986a89cb7 0x397e302840b0be9)) (q (w 0x398632a887f0959 0x398e034831712ad 0x1aa2732c10d0d3d 0x360a733c36906d6) (w 0x195c5314e698b96 0xfb41f3863494c7 0x6c623181b09cd7 0x2ed2736c75d0fa1)))) (q (q (q (w 0x1a43e94e6f80d2 0x346a739c3591ce3 0x12ec32f4e758a92 0x39de03487d68977) (w 0x21b273cc16d0679 0x6f40e0869b03c6 0x374069820d05ea 0xb8617082db0016)) (q (w 0x7040f1828310d9 0x2c06e80d3037a 0x1a5c3238505131a 0x1a72141c2e10d2a) (w 0x6045ab42e180d2 0x21b6330869485eb 0xa442ce825b0ae5 0x1afc08a8017003e))) (q (q (w 0xadc15f8d3d0dbe 0x87c18183071a56 0x16741e985c4856f 0x85c18145738b32) (w 0x39560ba8e548b8b 0x41c7324e7b8d4e 0x2b1612d8ac49ccb 0x2a3a73ec0f7060d)) (q (w 0x19ac53c4e7f8c06 0x18fc25d86429d03 0x3a0e2bb89888977 0x299c4aa84c10cb9) (w 0x21c3de82b70a16 0x5c14c89ed0d5e 0x34ac19982910516 0x24f43c18303060e))))))) (q (q (q (q (q (q (w 0x1a743ec89f10e0a 0xade1aa8357043e 0x230c28584750919 0x1afc043808b022a) (w 0x34f44f688df0fe2 0x5c14f829d0532 0xafc19982910516 0x235c45a8303060e)) (q (w 0x3a161aa835710ca 0x15dc3278a630b51 0x180414f898e94c7 0x17a42f28425009e) (w 0xccc4f68a6311ba 0x1abc3d088b5056a 0xd54432835711ae 0x19f414183169d0f))) (q (q (w 0x15dc53185a90b66 0x39bc1ac882b06a6 0x322a141c8e31142 0x96c2f48b5700a6) (w 0x3a1c391828311ba 0x7fc35386df0426 0x3a1410a821d042e 0x1c844f88705127a)) (q (w 0x1f5c34e87d9156a 0x236c1aa83570c72 0x1a473788e3056e 0x235c43288a11116) (w 0x96417a4213916a 0x196406484930d56 0x1f5c3d9863f0c86 0x34fc2f342838e5e)))) (q (q (q (w 0x5140298e6312f6 0x395406281150d56 0xa0c2b8825b16ae 0x1abc36186df0f42) (w 0x171410e81ff0d4e 0x2ad439087051a56 0xb043eb869d0e46 0x22d415b821311c2)) (q (w 0x1a4445886511ae 0x2284737835506ae 0xa7c5d2421391c6 0x238215bc8df0507) (w 0x1a74382886d1a56 0xbd61a98069043e 0x3272249c0530b59 0x2d5c24986ab019a))) (q (q (w 0x1ef425d857104b6 0x7fc35386af0dbe 0x1c14695821d042e 0x1f5c34e8ab50f66) (w 0xbd443688e10582 0x1a443288d7116a 0x19cc1aa835706a6 0x222c4508e6f0426)) (q (w 0x15c432d863e8427 0x1aaa17ac77b03fe 0xb62249c08d010e 0x199c34a45c581c2) (w 0x1b7e30186328d87 0xb423bdc80d108d 0x2a2a168c6af097e 0x180c54486930ada))))) (q (q (q (q (w 0xd04128825b11ba 0x2f0a1a0c7090f66 0x18c29f4a638aee 0xc843544a8b8bee) (w 0x1d642864c8b863a 0x9fc2fa450d871a 0x1844624475984ee 0x272a624c6330c6a)) (q (w 0x312662489cb88ee 0x1aa264ec25b0675 0x1fc4731c2ab0552 0x3a1614986e9010a) (w 0x1a4a743c0730175 0x1232744c2f905ee 0x1c5c47183171a02 0x3406034894f0f82))) (q (q (w 0x32324dac11b1369 0x32363718dbd07d2 0x19b42ed83e90d11 0x9f46d14e8b98b6) (w 0x3a241218e8d8d52 0x39fc33c4e898c06 0xd4c1bc871b127a 0x3a246c185b30d2e)) (q (w 0x2db273fc8e30c06 0x39fc15b4b6d8496 0xd4c3e94e7f80d2 0x3a3e34b8e8980d2) (w 0x3a22748c2930c06 0xe6c23b87f1053a 0x2fcc34b8a950cce 0x180c46c8e910dbe)))) (q (q (q (w 0x3a4e13c8da29d23 0x2a242f8806704d2 0x180c748857b1d2b 0x3a5e2bb8c009d23) (w 0x1aa274cc479158d 0x37045028e691b52 0x3dc0b04a058c06 0xd4c04089b3099e)) (q (w 0x1a5c4238a9505f6 0x1fc422c83731a4a 0x172c15582451352 0x32d43018e7f00d2) (w 0x3a341498a050426 0x11d436b88c2940b 0x5b4744829d0fe2 0x399c4158373108e))) (q (q (w 0x281436f8e690d2e 0x22843018e9117a6 0x2e9236bc0690426 0x32d614f8a0580d2) (w 0x1b5e36b8d2591be 0x2046d4c373108d 0x93c31380bc9b83 0x1fc415581e30082)) (q (w 0x1f410a86971b82 0x263c145882b06a6 0x27c412d8d410fa6 0x84c18f88a10d3a) (w 0x19f425f865c9cff 0x14042a744bf8cf2 0x1ad44ab83f907ea 0x18d470c84591186)))))) (q (q (q (q (q (w 0x17e42f384bf0b66 0x1abc34b87370f7a 0xd4c1ac83551a8e 0xa7414a87f106f2) (w 0x1aa41198e7f0526 0x1c5c12d886511ae 0x1f5c55a894f0f82 0x1fc232ec6391142)) (q (w 0xa4c154898f1b82 0x2364103860f1466 0x228434e89f10426 0x84c600865c9b83) (w 0x2f7e5ef86008cbb 0x230c25a83a10e4d 0x11dc1cd879d0b2e 0x1fc430085b308ea))) (q (q (w 0xa54317863317e6 0x10945d28293053a 0x15bc66e85e90bf2 0x34046e0865d11c2) (w 0x236446b88b50c2e 0x2ad446d825b11c6 0x1a43ec87830fae 0xa7c4c943a19142)) (q (w 0x15e44a783a111be 0x18021d0c8dd00d2 0x33742f4865d884a 0x1bd26e0cab5174b) (w 0x5c619d833f02e2 0x5c438587971749 0x1abc2b6882b0f42 0x235c1718c0106d2)))) (q (q (q (w 0x96c109830110ca 0x1e620b8c6391142 0x17e42b68cdd1766 0x172c113862f0b52) (w 0x172423c86348e17 0x19a40b88694974b 0x84c450870b0d52 0x18343d641718c2e)) (q (w 0x23641a986970d2a 0x11dc6d8839a8f5b 0x1eb40b8860f0c66 0x36a20b8cba511b2) (w 0x84c450882b02da 0x36a607681bc8f5b 0x59c3d68e6703c6 0x84c385833f0d52))) (q (q (w 0xbfa73fc8a104b6 0xd041cd82b50cde 0x6f40e1816700ea 0x84c450831b01da) (w 0xcfa17fc1e311b2 0x22841a98e670f5a 0x1cc0f181be8683 0xcfc73f81670f5a)) (q (w 0x19c23d6c8a104b6 0x1cc14b81c3099e 0x78c17f86a90c1e 0xd043d683591056) (w 0x1f5c68086b71692 0x5c447085750d3a 0xa6414a87f1174a 0x84c5028293053a))))) (q (q (q (q (w 0x228446e825b00d2 0x1a436b82b70742 0xade3018b7c82e3 0x19c1a98da304d1) (w 0x15ec54485f10fa6 0x2f3215bc603056e 0x1b7c5f987f108ee 0x180c15b8293053a)) (q (w 0x8645ef42b791b2 0x33742f4828b084a 0x1f5c3ed8ab5139e 0xd5443688e10ade) (w 0x235c3e9835306ae 0x228412d861710ca 0x280c15a89a68433 0x1e8430042ff9142))) (q (q (w 0x33742f486af084a 0x1f5c5628ab50576 0x235c17f88e10ade 0x228412d861710ca) (w 0xbfe10c82950532 0x23842b78dc10fad 0xd54357886d0f42 0xa6414a82ff06a6)) (q (w 0x23742bc825b0432 0x219446b88db056e 0x17d210cc6171142 0x322c128868d12d6) (w 0x230c1a9827d1d0a 0x19ac34b88d914f2 0x180c4d48d830d22 0x84c10c85c718b6)))) (q (q (q (w 0x183c38586a8856f 0x22843e982931b42 0x237410985c718b6 0x2dcc740829685ff) (w 0x1aa43078b9917e2 0x21b42ba8b6f0b4e 0xbfc1a983591056 0x8642e38c5b056e)) (q (w 0x84c03488a111b2 0xade14f8e888433 0x5c60b882191a49 0x1a5210cc29f0fa5) (w 0x146c34642ff8cda 0x17a21a0c3230b9a 0xe862b787d7156a 0x72c3ee801d1ca9))) (q (q (w 0x25fc4fb80930522 0x15ca36bc7db139e 0x18ca385c6af0f1e 0x24c4c547ad991e) (w 0x2fce2498d46934f 0x2aca63cc2d518f1 0xe742d74ab387f2 0x323e2e58e189917)) (q (w 0x60e35286cb0305 0x225a365c6ab1a8d 0x1382680c5230ba6 0x1a726e0c37f0706) (w 0x2d143e347198e32 0x1c441ae4b458222 0x26ca733c2e50e23 0x9f46d049b38102)))))))))) (q (w 0x11745954e7f8502 0x26ca742c39f09f2 0x117c3fd49b3853a 0x2c4a6afcd5f0fde) (w 0x13ec48b4b1382de 0x3a262b4856708d2 0x11d42e982ab0c69 0x1d1b)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,515043509127709532471063355532),(34,954875282531164297),(44,1040418382992457758),(52,95),(53,47193029763942231168648880212066566154),(59,923340190273118349),(60,61662153550824910076674192),(84,120410080534685),(103,916177787583101432530488442964),(104,846764701413171340),(140,716156463526002742),(152,8966144560948097646746),(158,963870386419859607),(160,12618090910408166268998),(184,14362820694),(193,1825580289944514897476308764278790),(206,120410080764063),(210,981886983952629915),(211,972895730301067431),(216,2292159898610926742703633380810786),(231,120410818969754),(233,1121528813870399654),(234,8523413693780991590534),(235,1058470171944542378),(245,80273610948643),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(255,14905419600110310195234),(256,92918531571846),(257,95117554827398),(258,99515601338502),(261,1040450824827379878),(265,117660227911766),(268,7584071740),(273,10847144912192706764806),(278,100066833784966),(279,126456253825191),(280,126455112851590),(283,7302553858654636807934968194465862),(292,1666447868322136114),(304,10994736881380184383498),(306,1058466322915647630),(308,102266125508746),(312,901329760518984575619112189995),(321,925790),(331,134156257697949),(344,16107577488),(345,111838994743435552883564642),(347,1548401),(355,11289668611578937106450),(356,11289920813158069854226),(357,2312442300355490579888528234397714),(358,4243233078744483151910),(360,289712427268387664956875931682),(361,1121529913046163639),(364,837769598330101906),(365,1089973376620331187),(366,1089971177462849682),(367,1089973376486105234),(368,432),(375,1117024664621293736),(377,136349643120727),(378,549957784193497929607120731413282958934050),(381,136355684122836),(383,16711647413),(390,837771247530205330),(391,1121523866068074712),(393,9187577545775973195927),(394,1094498968695120058),(395,136353804386393),(406,136351858475160),(407,2621457),(416,1121523314298642585),(454,14499591248083033849922),(460,1121528264047395029),(464,4243233078744483184682),(467,103375480398456633684475911),(470,12027664488512367419398),(471,12027736546106405347334),(472,12027736550504451858438),(478,711652312129151006),(509,2332724719933924086383570313297926),(511,12175256455500821782538),(512,262466865186225991416331452422),(513,12175328519691929477130),(544,100949253964441708053258310),(550,71032730763035317487394954),(577,2028466291749516060052333485178886),(582,13873392827815452155992),(585,14942159955973921456143),(586,12470512451469814947858),(587,12470512453668838203410),(605,112443752355270242096021554),(607,13873626949019069382708),(609,1121528809910419486),(642,134704335896755),(646,2434136767347830231678982132613144),(652,1121521666105114777),(656,136354006220952),(657,819754099772031030),(669,1049465171377447046),(672,133605830836307),(683,491551),(684,9187568539678377894089),(696,194620672491619),(697,891425031574052344718489354278),(698,16242262243),(700,15705358563),(701,16242229475),(702,130307833077937),(726,1630406426382385194),(735,963883580156223566),(736,13282160193960348811304),(737,13282196222757367775272),(738,950361788171845811),(748,1117024664621465768),(749,1080992019110232232),(750,175925820260381),(751,1117024664621220008),(766,3375164),(767,269902968788200383292715319340),(768,1639371844329504812),(778,134156526633164),(784,8597218685024632193230),(788,16712040629),(792,8892393620597305114769),(797,11437508310083813433366),(809,127008760782983),(814,1639371844329496620),(815,1675405039931916340),(824,1117027414004367540),(833,131957033476281),(837,9187577554574280941721),(846,3539038),(847,14351864145614343323654),(848,8486466158039661658246),(849,14499438098204019736582),(850,14647012050793696149510),(851,14315123789751604543522),(852,963869287847886934),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,3449143),(857,3023169),(858,6308986960),(859,3547451),(860,972895730300936330),(862,1035947225669755014),(863,3186967),(865,16309199036),(866,8043492043707663343646),(867,3449113),(868,3514649),(869,247607957051781775101647732742),(870,3514653),(871,3383583),(875,963145763235669631317051719711),(876,423388396711567382),(877,14499591230488700059682),(878,14794739135668052885538),(879,132506923434160),(880,3187015),(881,136905506881720),(884,32988570402830),(885,13651113095330943262770),(886,255045873673483131460744527882),(887,2482270),(888,1089954680358510679),(889,4169432579003291844622),(890,282280554095039643588122443794),(893,936862532081139847),(894,8523422700980582056135),(895,7674777888648294695046),(896,6752219982737719935000),(898,3547447),(899,3383611),(900,3416379),(901,487304290122605574901487157182466651111458),(903,1612345298024710199),(904,247606446115881701997610811420),(905,3350845),(906,80273610948709),(908,51680268075022),(912,3547457),(913,51680737902614),(914,2028448957264014187361744988487686),(915,14647165200672710262850),(916,3318091),(917,14942313105852063088706),(918,15052993570294320398402),(919,3318099),(921,3187019),(923,3318109),(925,3023183),(926,3481935),(927,3514703),(932,3187027),(934,711649014735487006),(936,3383639),(937,3449175),(938,3514711),(940,129206173704365),(941,19109802627393729415829663466943692834),(942,2842911),(943,492728548786953075409384194062),(944,3514715),(946,247616118703174372530829410332),(947,1035908187906162790),(949,1089951383434608754),(951,1085482420772519966),(953,202866204278864),(954,1080944184179867760),(956,702641815480746012),(957,7896026205551489368087),(959,2621684),(960,941365585442832528),(961,3449191),(962,468430990793433110),(963,128107534688406),(968,1121528814205796553),(969,2973999),(970,270248416456818714),(971,3481963),(977,1116972981198831736),(979,133605361377434),(980,1998909),(981,30239791300630),(982,72846451628433328498606256),(984,1482931),(985,3416435),(986,3449203),(991,1053922586415644778),(993,73148055835491134084399250),(994,231455318769752),(995,1288077325875011610),(998,1090000867430719627),(999,114363101438023),(1000,104576031414278396255133725),(1001,6308724784),(1002,101716705247376),(1003,3407966),(1004,3440734),(1005,3473502),(1006,51679127060494),(1007,1026919683100868776),(1011,21475319837),(1024,1116978479696125980),(1026,810742502202212376),(1030,963870386016215063),(1033,1053941280395296874),(1041,2454431560583041301546289728946210),(1054,2629726),(1069,819735405792378934),(1071,837749804301860922),(1073,927821796849270862),(1075,14315123807345938333762),(1077,981864992377716826),(1078,16712097980),(1079,125903880405126),(1081,8486488679886492393677),(1083,98416425255046),(1085,74962293182703809416765640),(1087,133605831123122),(1089,2914918868503522131982),(1165,1094495120471548102),(1166,12322934004626561294410),(1167,1026940026280878284),(1168,113813011112078),(1169,2629919),(1170,1445707159513022486),(1171,29922832695026112912244742),(1172,1117019161626460249),(1173,1035930179346415677),(1174,1117024659184681049),(1175,972895731106373811),(1176,1288079525166702614),(1177,86447346669393529881427990),(1178,770202407363797126),(1179,1058459725644046478),(1180,3547184),(1181,2351152),(1182,3449209),(1183,3088705),(1184,66528238960688),(1185,1094503917638443206),(1186,1026940026482163865),(1187,3383599),(1188,4464621029226761625617),(1189,193519952723999),(1190,2892063),(1191,3383390),(1192,3088695),(1193,66528238878808),(1194,6308986968),(1195,6308954192),(1196,968391031765778567),(1197,1080950781651853342),(1198,16711876789),(1199,3481959),(1200,1058472916629209118),(1201,3221569574),(1202,129207314825423),(1203,74962256293719262832951494),(1204,972895730972352647),(1205,1026940026280878283),(1206,8412692695292820635790),(1207,8634058125027780444298),(1208,1026937277300465809),(1209,8412670174545636294795),(1210,3547423),(1211,1360143716006101034),(1212,4169450593401801359374),(1213,2621553),(1214,1080983767806247005),(1215,3506270),(1216,2482463),(1217,1080949679992578107),(1218,114363101405199),(1219,8412683683694915035271),(1220,1121529913650462902),(1221,1288079525166702606),(1222,8966135548799832473746),(1223,1360145915297792014),(1224,91280762281327490861613070),(1225,3375152),(1226,1094477525801844870),(1227,8043712770668483002454),(1228,118211527385238),(1229,72846267160992591470190726),(1230,1364642366220353550),(1231,1288059732078305294),(1232,837771247731761298),(1233,136904567341208),(1234,70730204160228680669446282),(1235,1288079526509109279),(1236,132506923630800),(1237,132506923385002),(1238,176475307655206),(1239,1121523864993988761),(1240,136905506832562),(1241,423371352402214929),(1242,64684283546847403920375894),(1243,55314591967526261657600136),(1244,3514721),(1245,2892097),(1246,12281397278),(1247,157786227572816),(1248,16308936861),(1249,2892123),(1250,2580767),(1251,1040449725382910154),(1252,120410416455834),(1253,1085492868750647441),(1254,1085481323139809415),(1255,3481903),(1256,176474837794830),(1257,75264561540079722029277330),(1258,7822338331537795268742),(1259,1044962121573064870),(1260,3383607),(1261,66528238829628),(1262,2629943),(1263,837748703111888945),(1264,157783609884694),(1265,229),(1266,2810143),(1267,28413003779752412666126362),(1268,70730683825120790760251596),(1269,2547999),(1270,16616688732438838669006218255830958086),(1271,51680268042254),(1272,3547439),(1273,1117010367546597430),(1274,188572150399007),(1275,3514655),(1276,1876156),(1277,16309330098),(1278,16376488141),(1279,986407080079573139),(1280,132506722107597),(1281,136905506963634),(1282,48),(1283,3383631),(1284,2892111),(1285,3416411),(1286,136905507012824),(1287,8634058125577939419334),(1288,132505111470256),(1289,120410617798795),(1290,1089973374874959933),(1291,423364755332448270),(1292,8523422700980246069390),(1293,8486470663288824971398),(1294,8633787858466026315806),(1295,120410617634973),(1296,1094498968963571890),(1297,116560246309013),(1298,73450582456316567458594962),(1299,963870386017198219),(1300,16309330130),(1301,3468204079532310970382),(1302,596757225119620152176533700742),(1303,118211795427475),(1304,132505111175335),(1305,74962293209726508034556072),(1306,16711983288),(1307,132505715417264),(1308,3481969),(1309,1012721393541574235948121702410),(1310,15772237997),(1311,131955691233424),(1312,1040445877024571527),(1313,3221536782),(1314,8412692696942356586638),(1315,508966138500431886),(1316,120410416038027),(1317,120410952949907),(1318,1630427866859126826),(1319,1035947773277192231),(1320,62126098268182),(1321,5050894460773731803735194545209366),(1322,226507516346456),(1323,113812742193233),(1324,32989308665882),(1325,170976877002766),(1326,127248408177052279909048358),(1327,2028404384168011861222355525255174),(1328,264949393987766173110248816646),(1329,73450914551752541345202310),(1330,1693419988063027285),(1331,206716307144729),(1332,1360145915297710094),(1333,170431214968882),(1334,2621629),(1335,2580540),(1336,1116994970223206443),(1337,1053967121804583059),(1338,8634058129426230091926),(1339,8892357583554284716208),(1340,1085492868750647503),(1341,1058470170803519626),(1342,129207784136843),(1343,1058466322848465038),(1344,129207784038539),(1345,129207784546474),(1346,1080977172481056822),(1347,202317723664401),(1348,132506923581610),(1349,1058470171944501387),(1350,8043748777478558138458),(1351,1933429),(1352,125908511481958),(1353,175929981386840),(1354,16376537323),(1355,517946396431851546),(1356,1040455772025569414),(1357,1878064824006098994),(1358,13651108582383788974135),(1359,111830102944390724457275474),(1360,1117027414004408500),(1361,51680268075046),(1362,113260302041103),(1363,1666395091361349714),(1364,1540213),(1365,120410617634963),(1366,1040445877024710791),(1367,1933493),(1368,11585073225236054728730),(1369,13355929156955451023419),(1370,3416427),(1371,120410952908947),(1372,1103514963975757970),(1373,51682348359702),(1374,9187573055923462799573),(1375,13355960682153647882282),(1376,12617969311018801094687),(1377,892989),(1378,481936841202163762),(1379,1085497268072218825),(1380,21476769840),(1381,1630433364417462346),(1382,120410281820299),(1383,7600896314770914394139),(1384,8855274911783164182555),(1385,1504264403250921486),(1386,16711852220),(1387,16107307057),(1388,6774919088359350094984720541106190),(1389,1040449725315760270),(1390,8523413693780588937350),(1391,1085485721589465289),(1392,74962293209726508034818248),(1393,125358889902268),(1394,968389382498336903),(1395,1026940026280837319),(1396,1693419988130127897),(1397,833265998635532440),(1398,75264635363109006095352008),(1399,1914089222441615402),(1400,136905573728361),(1401,1085497268139327537),(1402,15839469781),(1403,120411087610058),(1404,202317723697256),(1405,977398780709625990),(1406,3468402265405585227805),(1407,1585329197550338065),(1408,932353984919879819),(1409,1094495120471548054),(1410,129207314784410),(1411,8929251051358054056050),(1412,1058466322915647686),(1413,136905573990569),(1414,118211594494102),(1415,7932816107608877383704),(1416,819734300642762767),(1417,28413151371729294846042134),(1418,1288077324264357913),(1419,423388948615282714),(1420,481935743771099215),(1421,127007620407462),(1422,1099011915513651410),(1423,1053962723422486732),(1424,3468235611326772330510),(1425,7505387856700126030729720984199195),(1426,1693488165703065688),(1427,62871485144761566481203340),(1428,1121528813870252208),(1429,396364601333694486),(1430,396360749754302486),(1431,396360199998488593),(1432,10551960980964509982742),(1433,391851652568793113),(1434,564565645462391544464620978314),(1435,1040449725517127830),(1436,7674777888648898789520),(1437,114363102093451),(1438,414381199403401242),(1439,129207784661197),(1440,129207784562893),(1441,396360752975921222),(1442,391843407506694170),(1443,1657386792527921231),(1444,1085494518957400233),(1445,14564368572),(1446,1585333595596775497),(1447,126455716831366),(1448,9187577559523492823249),(1449,74962256293718161576345773),(1450,423371354281492506),(1451,423370803921633306),(1452,118761685926023),(1453,114363102478471),(1454,120410953392330),(1455,927841582420582415),(1456,8486466158589753508040),(1457,1657386792527716400),(1458,1067482319605629128),(1459,16617114724944771795730637837180223498),(1460,289712427268365160154757873716),(1461,1121523315976634537),(1462,1040455771153162409),(1463,1121523315976364201),(1464,1121529913046130869),(1465,8560329705974331457736),(1466,1040455772629557383),(1467,1121530463808970968),(1468,936862535235461255),(1469,136905506963666),(1470,16712098028),(1471,11584965138294637936671),(1472,972895731106103367),(1473,9187573055373639614631),(1474,1121529911972389045),(1475,12765561280205473407007),(1476,74961333870937287085834423),(1477,500915750973232424705161973518060919259202),(1478,1058466323049701515),(1479,1396163716932059167),(1480,837768498281513018),(1481,1094492921246490777),(1482,8707921672962785788108),(1483,1040450275608510671),(1484,1121528814205984976),(1485,1914091971287842864),(1486,119861331779735),(1487,9003105606939157643476),(1488,1040450824424702118),(1489,123616539322239865447612450),(1490,1085494517279621265),(1491,66528037625944),(1492,1085497266528002136),(1493,12507189738243388162054),(1494,1085494517749620880),(1495,1040449725516931207),(1496,51679127093270),(1497,3547196),(1498,770108),(1499,8412683687543608770707),(1500,810742502202261534),(1501,16376094877),(1502,1085481323207401670),(1503,8892389113699881304268),(1504,2271889873848535090615370251567138),(1505,8523413693231168536710),(1506,6308716573),(1507,2068998919981883390543564107759622),(1508,9187559541276088565960),(1509,14698496027),(1510,1121526064889823432),(1511,118761685434451),(1512,62129386946608),(1513,16175161525),(1514,64080005226082965445083276),(1515,118211594018951),(1516,1998942),(1517,972895731106177177),(1518,1666456664415027250),(1519,277331515718200797126260490274),(1520,136355684122841),(1521,8929206035155875692742),(1522,8929264583050610270409),(1523,1085494518957547718),(1524,1085494518957662409),(1525,136355684122825),(1526,1121523315976626377),(1527,1040450275608436886),(1528,132506990485703),(1529,247607957051781775102520213519),(1530,1040455773166428295),(1531,1085497817626738888),(1532,1094504467595583690),(1533,133605831139541),(1534,1044962120432017577),(1535,133605830860978),(1536,133605830877365),(1537,1085497817022742734),(1538,12322848430735546228806),(1539,127558852591715),(1540,1085496717980950733),(1541,62871706699349633019265160),(1542,62869935586730328995233928),(1543,2891836),(1544,8892371093253520957623),(1545,103916332474506),(1546,1094503917571063974),(1547,129207314366603),(1548,129207314636939),(1549,70124486732194071539032209),(1550,127008761258150),(1551,15839223963),(1552,1040450275608019079),(1553,1085496717242679497),(1554,1085487371528036553),(1555,133605830910133),(1556,842261101785858188),(1557,1089991520709935306),(1558,16617053857906804222867422093053648902),(1559,103367400792108542938767439),(1560,1089990971021205705),(1561,118761684885527),(1562,14698102859),(1563,8634062628077853425802),(1564,73148646149317541506957516),(1565,1040450275608092807),(1566,972895730300870791),(1567,1044962122311057576),(1568,16376537293),(1569,1121523315238314134),(1570,12618090908207934595091),(1571,1085496717980852429),(1572,75264524628591469214933137),(1573,1121521666105204940),(1574,1121523315976560841),(1575,1040450275608289415),(1576,8560329705974532849870),(1577,3247018814123008016409),(1578,133605360902291),(1579,1121528813870399704),(1580,75264192600716640591208649),(1581,136904768413877),(1582,15772115117),(1583,16711639221),(1584,129207314784443),(1585,522480785271013458),(1586,15839109277),(1587,15772000413),(1588,1121523865061089449),(1589,1121523315305275561),(1590,1121528814205862057),(1591,1121528814138753193),(1592,65288783422205408773849233),(1593,132506721845329),(1594,244),(1595,9187523510829668040857),(1596,1094498968963309715),(1597,1999021),(1598,10551960978765486702617),(1599,130306826453197),(1600,9187573048775831920855),(1601,53199119357155448965939336),(1602,134156593365165),(1603,9187573055923261440200),(1604,75264598474123358187970760),(1605,127558852329543),(1606,9187573055373639614641),(1607,8892371088853192482961),(1608,1044962122311327951),(1609,8486479672687237652682),(1610,1058466323519676623),(1611,1089991520709894349),(1612,8670996651920655474888),(1613,61479228978961233119319965065135325250),(1614,1414189110893436978),(1615,193521630543951),(1616,932356186828841099),(1617,112443752355270242096283730),(1618,1103511116020621519),(1619,8296213658008971232580548327350286),(1620,6937391252185562137352696987500616),(1621,8892389114799325847759),(1622,132506923475155),(1623,8929206035155875651785),(1624,936862535503929483),(1625,1058470171206344843),(1626,113),(1627,8892389114799460065487),(1628,1040455773166624934),(1629,1044962121572728967),(1630,13208413748962376736809),(1631,1288077325875011598),(1632,132506923630673),(1633,114363101986891),(1634,100066833784975),(1635,188574365188184),(1636,1058460275534053515),(1637,1094493471136735379),(1638,1121529913046376658),(1639,1094495119531794579),(1640,9187564043225576104141),(1641,1058460275534569670),(1642,8671005660219488985293),(1643,1085496718115152076),(1644,2891824),(1645,1121528812326559913),(1646,1630362445917470779),(1647,136354006221005),(1648,1117020815256895700),(1649,1094503917638443174),(1650,132506923376816),(1651,1094498968963555515),(1652,1044962121035997319),(1653,1089990971155439762),(1654,1040450275608486035),(1655,13758980284),(1656,1896078671618916402),(1657,936862535235281031),(1658,74962256293719262833090758),(1659,136355684163789),(1660,1121523315305160857),(1661,932356186828923019),(1662,1414162721406165018),(1663,100067437764751),(1664,75264229273503114548084790),(1665,1067478470241165512),(1666,1121530463137489065),(1667,66528037552216),(1668,936862535436583047),(1669,12618090910408166268950),(1670,5903674262249538740366),(1671,409875948562153501),(1672,136903694680245),(1673,1121523865128444088),(1674,423371354281426970),(1675,1121528812930728141),(1676,111611974123661),(1677,104575551798932480008347677),(1678,614091710584585833374241325254),(1679,116009685147786),(1680,972895730904776839),(1681,6973711533054328791094),(1682,16107880534),(1683,753752),(1684,6715331001493094449206),(1685,1396179110363324454),(1686,9150404803113427607606),(1687,1094503917571096746),(1688,11878613030),(1689,8412692694743064821902),(1690,129207784399021),(1691,8412683685340961161351),(1692,8043600130098720235574),(1693,123615100291544634567647238),(1694,1747451634491203618),(1695,1639371844329545772),(1696,51681006321693),(1697,21475319861),(1698,132504909906065),(1699,1819509228529131554),(1700,842272646859301011),(1701,409875950105501722),(1702,133605831155925),(1703,16376496189),(1704,1094503917571219669),(1705,8412692695292820635663),(1706,981904030141407378),(1707,262466865186225991416331493382),(1708,71032804595050357109686326),(1709,14698496147),(1710,16376045725),(1711,131955220938833),(1712,71032730812578762820239498),(1713,842261101785809043),(1714,70427603630808318149271692),(1715,1450157),(1716,7637771781922016583734),(1717,1117012564556595289),(1718,601707171482019217629267410998),(1719,1121529913046163637),(1720,132505111339181),(1721,1288079523287638030),(1722,8523422699330979070151),(1723,69823878784447326914666650),(1724,968388282986668167),(1725,170431214968854),(1726,238051180077078),(1727,120410080403595),(1728,837755298839748666),(1729,132506923630768),(1730,6774904225824438227951665614864398),(1731,73450730012249808406995078),(1732,136905507045564),(1733,8486321992267675230262),(1734,435806883542358030672054009992),(1735,1040457423172321486),(1736,129207314391179),(1737,959381633421082768),(1738,59822521210098784730603259450071048264),(1739,932325396946477086),(1740,837756402579759239),(1741,1085494518957547689),(1742,8892141388778314014750),(1743,1094503917571219657),(1744,1121528814205984944),(1745,16174776493),(1746,1062978719843827884),(1747,8080619762471717273746),(1748,6936791011218813042841),(1749,1103507266723184821),(1750,13208386729564038815782),(1751,119311374590104),(1752,16309387477),(1753,1121528814205788361),(1754,3506207),(1755,129207314800794),(1756,16175112368),(1757,69521204589668203077222534),(1758,136905507012792),(1759,9150666051479267508390),(1760,1540282755446235158),(1761,1085481323139948679),(1762,17115838912022541379696567684838801414),(1763,1116991675178483832),(1764,8671005660219421343883),(1765,13355924648408021327914),(1766,1103500670391722134),(1767,1049431082355728518),(1768,13651113095330339184727),(1769,124806650757288),(1770,68915413320611904489603206),(1771,1693419988130340967),(1772,1099011914909573335),(1773,1094495120471548039),(1774,123615100178952994481725446),(1775,1012654900665982928595003260938),(1776,120410080764061),(1777,136903225057464),(1778,7932924197298468274200),(1779,711647913545441310),(1780,14698102867),(1781,7600770183740147687454),(1782,1396179110363324438),(1783,1121521114201645228),(1784,423381800648753166),(1785,8412526040113959207050),(1786,927840490828922958),(1787,1035941176207327271),(1788,981870484633411611),(1789,86446239585475346231975950),(1790,9187564043226314096808),(1791,8486484121854260568154),(1792,1089984367171870735),(1793,1053944579600334891),(1794,1089954680828477532),(1795,8043483057952845250653),(1796,711654509138894875),(1797,6862891406993494630427),(1798,7896044219949998620695),(1799,8486186851288941322263),(1800,3948013091778749259793),(1801,1035926881885814886),(1802,4665414770292676692516417655201840),(1803,1117019163639873575),(1804,1085495067438088337),(1805,1094495120404390089),(1806,100949106390486919286439967),(1807,1396163716931960863),(1808,7969961829223145488518),(1809,21475762236),(1810,11437247068317056942099),(1811,968367938397724810),(1812,51679127060497),(1813,16711983320),(1814,91282533493058972573630478),(1815,131953811923116),(1816,72543223797119520225738892),(1817,9187406391946964574286),(1818,100949106390486919353589774),(1819,10551960998558575091729),(1820,963857187447382031),(1821,413),(1822,321),(1823,64684431138816591129526358),(1824,963874236656844886),(1825,114363102445583),(1826,133605361148051),(1827,1040445877024596103),(1828,1914089222441812010),(1829,129207314800787),(1830,8523413693231168536719),(1831,8080624277619236724887),(1832,1058466322915647623),(1833,986402681496150155),(1834,117570471193471488694116358),(1835,1121530463808970936),(1836,1062978718568915114),(1837,1085496716705767594),(1838,64684172933940255078326358),(1839,1085496717511073962),(1840,8966135553199758000274),(1841,8892294512816187121750),(1842,117570471175457090184601610),(1843,247606446115877198397983440924),(1844,1085496718316142761),(1845,132504641470601),(1846,86744375574962615928217629),(1847,60),(1848,491568),(1849,3959816221),(1850,12765570287405265018909),(1851,416),(1852,11584825526706189361181),(1853,16616688732437931716369072554770653190),(1854,170434436194342),(1855,1121528813870096557),(1856,9187582063122516156623),(1857,1121529913650503862),(1858,47834058006550),(1859,62870636653085369849487502),(1860,106394622792063521101897745),(1861,75264487744095128357609640),(1862,1121528812259319953),(1863,1933360),(1865,16174653611),(1866,1085497268340801722),(1867,1094503917570941109),(1868,1085497268072161425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fa748c0750735 0x4144014b5f96be 0x73274dc4d3101a 0x3a7e0808e9d8126) (w 0x1a226f9c00d1be5 0x2e7a750c66d064a 0x182472c4b9f8cc2 0x1d8426a85309cb3)) (q (w 0x2d9464c85f09d47 0x3266211840096cb 0x30fa4f7c21f13dd 0x2346164ea5847a) (w 0x35cc24884b70842 0xf544ba85310a66 0x1ad434e89551416 0x30b60b785490fae))) (q (q (w 0x3a9e15482ab0fbd 0x25544bf8ea31761 0x2c4e2a48b129d47 0x2ec43aa852b09b9) (w 0x2c1a754c97f12aa 0x2e6c36a4b079202 0x31ce2d98c729d57 0x25ea5b1c29f16c5)) (q (w 0x3abe64f8ead9376 0x35ca758c69f0f35 0x152c3964e6d9cda 0xd6c3574eb38a9a) (w 0x3ade4ba8d729d6b 0x36d275cc17d1d45 0xcdc38c4ebb93ee 0x19da38ccebb0396)))) (q (q (q (w 0xa3233bc5850b02 0xa1c19f4ebd866e 0x1c3638f870d06f6 0x223275fc5c70d19) (w 0x35ca46ac8d50222 0x277470f4ec193ee 0x3a1e1548e8693bb 0x14ca761c9dd06f9)) (q (w 0x1f5c35a8a0b0842 0x63c71f4ec58a8e 0x3b1e03981be9c7f 0x14726b1c0e71ac5) (w 0x2212764c0ef146e 0x1d40dd4ecb82fa 0x3b3e1b58ec69d9b 0x56a768c0ef0375))) (q (q (w 0xa747084ed381da 0x3b41b481bc9c23 0x6440c688629dab 0x29c653889129daf) (w 0xa7c47d88bd0d95 0x3b662e586348d97 0x31c276dc2e50605 0xbac3884c71863e)) (q (w 0x3b7e36081169dbb 0x3b86305836b1b11 0x34f40e583370dad 0x24c6da871913ee) (w 0xaac64746d786aa 0xaac2ea8e188e33 0x296e52d8308991f 0x2d52771c06d016d))))) (q (q (q (q (w 0x46c3a64b558582 0x15e411581fa9dcb 0x14cc1fd85309dcf 0xc94332868887f7) (w 0x3ba627d867c864b 0x1a5a775c3a50b39 0xd7c3544eed8c06 0xc9c2e786869ddf)) (q (w 0xdac1b48b909de3 0x2400787749de7 0x122c3214ef5801a 0x1bc05a4ef78582) (w 0x2d20aac1550a32 0x6043554ef984fe 0x1214392418182fe 0x1ab4762872c9df7))) (q (q (w 0x3bf6043808d038e 0x371626e8dc509bd 0x1cb477fc5b90cf9 0x4244aa86ad0a8a) (w 0x13ec04680871b8a 0x1f643a9894f0f82 0x37142a389549b8b 0x96c5bf4dc589f6)) (q (w 0x3c063068b9896ff 0x14d23e8c5490fa1 0x37ca781c17b07fa 0x209a782c24704ee) (w 0x36b2783c8ab0fa2 0x3adc3b14f09843e 0x13ec4a947638fa2 0x214471b87f88fa3)))) (q (q (q (w 0x38dc3f74eb79156 0x375c4584f0b908a 0x35ca786c8a9115a 0x214a4dfc549137e) (w 0x1f7c7304d739bce 0x22b412d890e9bcf 0x227c04988409e1f 0x277e4ef88ac9e23)) (q (w 0x25e612885f912f1 0x337275bceb711d5 0x3c564188f138ade 0x203c40489a71005) (w 0x4047544f179016 0x374c6f34ea989fa 0x244354de7801e 0x3bd278cc00f001a))) (q (q (w 0xe944844ef591fa 0x202c28588d29e37 0x22b44d388ec9e3b 0x3c664738f189e3f) (w 0x3442790c50b1161 0x9ec5fc4d11863a 0x3c844044d2f9a5e 0x3c8e2088a7a9e43)) (q (w 0x147a792c7df1405 0x36f43718d4d0bae 0x3c9e3018da48baf 0x255a794ca811b91) (w 0x174c1274f2b88be 0x271c21786329e5b 0x33d42784f2f93d2 0x1fcc0be87ea9e63)))))) (q (q (q (q (q (w 0x3cce0e681c90102 0x7ea79ac3950a49 0x231279bc12f026e 0x23b2785c89f1e16) (w 0x3cc279cc8ad1316 0x3282798c3bf1522 0x393c4e34f3b882a 0x259c1778b9717ca)) (q (w 0xefc5488c9119ea 0x3cc24b3cdbf0b1e 0xd4c0de4cf58b1e 0x393e1df84f09b7f) (w 0x3752133c2670bed 0x29526eac00d0012 0x2fac5704a55929e 0x3c440be88c497d7))) (q (q (w 0x3cc60e681c90126 0x13b427983dd0a49 0x25b61df896c8a4b 0xe6a6c0cd811145) (w 0x37343384f3d87de 0xe745c44dcd9542 0x209c0b788a29e7f 0x2a1e2da8a869e83)) (q (w 0x244a7a1c0330461 0x1be27a2c8b1158a 0x1bb45514f478926 0x2cc4498882c9547) (w 0xace2b782b29663 0xa327a4c1f70bed 0x13240b0499d933a 0x206427e88de9e97)))) (q (q (q (w 0x116422a8d5e9e9b 0x20cc55988289e9f 0xf9c0244f51905a 0x1ff2024c0b50176) (w 0x9346e74e019c02 0x2c3e0918b0e9b9f 0x3bca74dc3011d35 0x157c71a4ef386ce)) (q (w 0x11062ad84409c6b 0x3c0a73ac5511ce9 0x157c70e4f038aba 0x15562aa8b4c9c3b) (w 0x17fa519cdb91465 0x157c74f45ff8b06 0x279e2b089e68abf 0x28b25a6c58317bd))) (q (q (w 0x7c44f64a2d9b72 0x83e1078c4893db 0x2aea589c5511625 0x154c74445638ac6) (w 0x26fe2a889be8aa7 0x329a55dc55b1be1 0x154461645618ac2 0x15762ae8e368aa3)) (q (w 0x552107c2a9041d 0x156c1fd415582a6 0x156e230844287f7 0x30da5efc3911b25) (w 0x30b629e84af072a 0xdfc45f81411169 0x2f5c01687c2986f 0x9ee13d8df28f87))))) (q (q (q (q (w 0x20ca624c1731a95 0x36aa653c8371e2a 0x352e108869519ee 0x213a6c9c5f91e25) (w 0x370445a4db99bd6 0x3c0fa8bc29b83 0x22825e1c009001a 0x39ac02348a189f6)) (q (w 0x37c66ad876a9bd7 0xeb271bc73907fd 0x9044b343ad8e62 0x259e6488cb919ea) (w 0x2f3a735c4a50a71 0x41114bcf89ea 0x7c436d86f50dca 0x15fc2c18cdc8003))) (q (q (w 0x9cc17282350002 0x263c5bf833f0522 0x2ad44e7800184b6 0x5f436886d50e12) (w 0x1bd64c888508db7 0x264635484fb1b8d 0x3a2648b84fb11bd 0x269a74fc8a11161)) (q (w 0x1492789c0930db6 0xb5409786510996 0x27fa78ac4a91996 0xa7c14549ff825e) (w 0x3d562fc86989ea7 0x20c447485511215 0x21c445c88f3109e 0xecc4e4839a9eaf)))) (q (q (q (w 0x26d609489b49eb3 0x1892090c1211dc9 0x25c66447738ee6 0x38c67678e309993) (w 0x11cc2378ed10735 0x38c603680971c62 0x3b4607381e302b5 0x3b3c0de8369001d)) (q (w 0x5c2772c0e70082 0x3d6e27a84fb09da 0x31c1ab86cb1545 0x3c3c5bf833f05ca) (w 0x23ec45e8879121e 0x22b40be869d0d6e 0x25f40f18e308d97 0x11644a586b5125a))) (q (q (w 0x2343fd86cb1992 0x1b644c5855d119e 0x22b447e88ed1e3e 0x27dc4a7876d0096) (w 0x16542234aa392fe 0x233c2f480930522 0x105c209890f1e1e 0xa1c68a459587e2)) (q (w 0x20d40e583591a82 0x2a8c2ca853e9a2b 0x27c455a837310a6 0x25fc34e87d70e7e) (w 0x1656141890906de 0x252c1cd849b1eb5 0x17dc22c84730af6 0x1b2c6648dc9126e))))))) (q (q (q (q (q (q (w 0x3dc04688cf0ff6 0x2ec40e58f1f0aba 0x23f4476837310a6 0x1940b3804b115a) (w 0x253c3b6806300ba 0x2a8e484897f13ee 0x66c0c88d1510a5 0x22b44bf89f71546)) (q (w 0xdbc141859502ce 0x3bf47ad8efe8b2b 0x2e1c29a85450902 0x3b1436585e10802) (w 0x5f407b808d010e 0x214c78f86d91316 0x22f443c88ed06e6 0x1f0406088ad11f6))) (q (q (w 0x25fc3b089f7129e 0x243c78783a08803 0x38741ce88cf1612 0x12ac0b8891509b6) (w 0x14f41f88481094e 0x1cfc4ab84590a7e 0x3d6a365c97f0eaa 0x24b474489b5094e)) (q (w 0xdcc42986cb09f6 0x25f2200c7750802 0x2952365c197030a 0x1a7c3a1846b0b72) (w 0x204049808d010e 0x109c36588530396 0x25fc4ab895513ee 0x59c06088bd10f2)))) (q (q (q (w 0x100406b80df1eb6 0x24241b785950eea 0x24c46b544018506 0x3dc09488031e42) (w 0x3dc5d887008b2b 0x1c0624d86508d97 0x245a3a1c3590aad 0x14c2200c4010506)) (q (w 0x25fc3b08955179e 0x2f3e75188e29547 0xcba68ac3550591 0x13146dd483d907a) (w 0x1cb26a0c4b10722 0x7cc3214dbb8a8e 0x1cb43568e3183e2 0x50408781090746))) (q (q (w 0x179a751c48b1a16 0x19c6584f1f8bf2 0x32c66e2898a80cf 0x3a8c4224dc590aa) (w 0x269c4274ea3985e 0x283c75188a91196 0x37127aec141073a 0x3d7448588af10fa)) (q (w 0x151c22c837319ee 0x255c61b86770a8a 0x12c0b884fb12aa 0x24f44bf875513ee) (w 0x10041b787d90f6a 0x1f6449e848c9b8b 0x255c22c894f0e2e 0x16527afc4011ebb))))) (q (q (q (q (w 0x131c5ec4f61826a 0x142c7b08f5b0962 0x25fc4fb8dc51ebe 0x3c9a5ecc36f0016) (w 0x3d8e41b8dc598ce 0x3d8c7518dc51ead 0x30dc33b83731966 0x15142a4854708b2)) (q (w 0x255c3aa893d0f6a 0x12c4bf87d912aa 0x30de0b884fb0af6 0x12c26a0cd411435) (w 0x142c7b08f5b195a 0x10044bf89f71eba 0xdbc5ec8c370016 0x2d5c42e4bd98802))) (q (q (w 0x263a61bc1ef03e2 0x11ac4548907053a 0x120c1d383ab0036 0x14a41c68745186e) (w 0x137c26e83cf0a56 0x111a1d3c1711b82 0x2142241c3f91e22 0x30de43a88bb1962)) (q (w 0x42434f8eff10cd 0x227442e89bd021e 0x14b42d649bd8cee 0x96c5628b5706a6) (w 0x25fc4fb89bd186e 0x24f433b87d7156a 0x25542a385450fb2 0x213a2d6c37309f6)))) (q (q (q (w 0x16b4454890716fe 0xe9c1b98e61056a 0x255c33b85450a8e 0x24f44f886b712aa) (w 0x1a7427d873f0eaa 0x185c0b8897f0fb2 0xe9e2bc804b0016 0x227a2d6c87b0735)) (q (w 0x266c2d68a750906 0x25fc39f88a71156 0x29d42d64483873a 0x5f4426884510f7) (w 0x1ad45518b1908b2 0x183c155800c909b 0x29d45f886351e16 0x11044cd85ad0f0e))) (q (q (w 0x27dc426856513c6 0x13c41ce897f0e7e 0x1f405b484d89ea 0x1b402181e31316) (w 0x3adc428899b0b5a 0x213447c8833102e 0x12042418e751802 0x142c7b08f5b09e2)) (q (w 0xdcc18a8f5f09ea 0x15e44bf89f70ec2 0x10041b78bd9074e 0x2a5459289a8874f) (w 0x1f644ab893d08b2 0x161c4cd8066914f 0xf2420a85f10bea 0x3d6c278849b17e2)))))) (q (q (q (q (q (w 0x13ec28581711ec2 0x25fc45389f709ea 0x2f641d384010c06 0x120c27843a786de) (w 0x3a7c7908595145e 0xdcc7ae84f50a16 0x25fc4fb840110be 0x23e6149837c8b2b)) (q (w 0x1a424dec7870c6a 0x131c3df876b1b26 0x278c67b839b093a 0x1f52551c7d7156a) (w 0x329c0ae816103c6 0x17e4307863501aa 0x1e1c1f084b11e2e 0xe446188caf17e2))) (q (q (w 0x33dc5db4b2589e2 0x2c9455188f50ece 0x3d6c2408e7506e6 0x13ec28581711ec2) (w 0x2ad42ca8f5f09ea 0x25fc3eb89f70ec2 0x16561b783a70802 0x23d63a689a710c5)) (q (w 0x217c47a8a7910f5 0x3d84665831510de 0x13ec285837302e2 0x25fc4fb8f5f09ea) (w 0xdbc2bc83a70802 0x3a4c54443158b2a 0x15ec437cf270b2b 0x21ee200831506de)))) (q (q (q (w 0x2a2247ac4fb114d 0x5c2551c1fb03ee 0xc541b7840111ea 0x18142368ae091eb) (w 0x286c51489450a2a 0x12a4665812f1e2a 0xc5443d8aa311ea 0x2b8218ac3a70802)) (q (w 0x113c1c78397085e 0x11b42d64397941e 0xe9446243a7872a 0x16cc29d8597089e) (w 0xfc42fc88e90c5a 0x96c2b783a10bca 0x23ac3c18ab508b2 0x229c3ec87d712ae))) (q (q (w 0x13ec47788a311d2 0xdbc18a840102e2 0x255c22c8bea8a2b 0x96c2f285f911ce) (w 0x23ac2b787d7156a 0x10042bd88a310de 0xffa43dc8ef11d2 0x219c6a087330876)) (q (w 0x142c28085071ec2 0x27dc435804b10f6 0x17a42f2842512fe 0x96c2b787d7156a) (w 0x23a4477886f11d6 0x10042bd88b711ca 0x373434847339146 0x17e4399812f155e))))) (q (q (q (q (w 0x23ac12d856f0bca 0x10043eb8ab510de 0x23bc2bd88a311d2 0x14561b783150a2a) (w 0xd4c34a86570fa1 0x2a4a399c171176a 0x263a3e8c94f0e2e 0x231447582930126)) (q (w 0x1e1c1d989a90c6a 0x266c1b985ad1092 0x3d847ad84f10936 0x27c43e884f50a16) (w 0x239c4bf869d13ee 0x21ee20087331146 0xc561b783150a2a 0x28cc120824b0631))) (q (q (w 0x2d3c453c6031b06 0x9e479348e78632 0xacc40b48f59512 0x28b2159c8151036) (w 0x4a43c384f111f2 0x33dc4f182b30736 0x142c0b8853d0932 0x2ad43e884f509f6)) (q (w 0x1f643eb87170f6a 0x15ec200886f129e 0x1cca159c31506de 0xacc1b7853d094a) (w 0x1141f742b3862a 0x29e422740458baa 0x3d6c7b08170862b 0x1a8247cc4fb0a16)))) (q (q (q (w 0xdb2514c06500ba 0x26f41cd4a2d85ee 0x126467b89e31336 0x253c27684f10e2e) (w 0x142c0b883730d96 0x59c3e884f509f6 0x14541b784010566 0x37406f86548a2b)) (q (w 0x1cce1b787328d97 0x3c5c1f08c0d1d6d 0x2cec24185ad109a 0x17460089e31336) (w 0xdcc0d281a900ae 0x3d84240849b09e2 0x100434e897511f2 0x21ec39985790566))) (q (q (w 0x142c27a836f0a2a 0x145415986cb1ebe 0x19429c43e18af2 0x1ccc2528a2103f2) (w 0x14542bc83e10d96 0x18c4d543e18566 0x10041598aa300ca 0x359c6e9448387c2)) (q (w 0x19a447388a70486 0x35c06f86cb0ca2 0xacc200848301ba 0x3322159c51507c2) (w 0x13141cd43e188ea 0xa344378a708907 0x123c77d4515853a 0x29c41f88abe891f)))))))) (q (q (q (q (q (q (q (w 0x21bc23a84531226 0x269c03e87ff11a6 0xdbc458898b0aba 0x25fc3eb89f7156a) (w 0xdcc42b840111e2 0xacc48c857b121a 0x213623a8e528e67 0x1bb228ac0810a29)) (q (w 0x29c47a282910576 0x1a744f889031182 0x5d414a886f1162 0x24c36b81cb0fa6) (w 0x14543ff884d11a6 0x27dc4f8836f1162 0x2204200897f0d3a 0xdcc42b89031182))) (q (q (w 0x15ec48687a30096 0x1cce39982b31232 0x2dfc29a82b50a81 0x114c2bc891307e2) (w 0x1ffc469847507c2 0x262c2ae89a700fa 0x1adc1b788b102fa 0x25fc34e89f70ec2)) (q (w 0x1ccc1b988570802 0xf8615987a311e2 0x150646986d70aad 0x240c46088811492) (w 0x215c1f0836f1162 0xf8615987a306e6 0x11d422983a70839 0x1f4469886f12de)))) (q (q (q (w 0x14544c589a70ffe 0x27dc4f8836f1162 0x1004478897f0d3a 0x2c1b98857120a) (w 0x1b5e159857b07c2 0xa34318c2930c61 0x1a84227807d0a76 0xe8466e83f10bf2)) (q (w 0x24344898a710ade 0x2adc23a88b11232 0x27c42bd800b1e46 0x15043eb8ab50d3a) (w 0xdbc45885150ffe 0x2204200869d13e2 0xdcc42b89031182 0x1b5c159857b07c2))) (q (q (w 0x11d425185ac8a2b 0x3bf43ff80e3079a 0x20e44c5855d01ce 0x15144fb80f7103a) (w 0x25fc36c8ea90a92 0x230444088e3179e 0x5f406089051206 0x29e42d6454191e2)) (q (w 0x332c0718b0d099a 0x10042a084a9025e 0xdbc45882d5120a 0xdcc42b83e10a2a) (w 0x3aec4d345418566 0x22c42a088d30abb 0xdcc42b88f106de 0x12ac29e45418566))))) (q (q (q (q (w 0xf861f085150a82 0x29fc53d83c30af5 0x244228ac0050822 0x12c4572454184b6) (w 0x1f0a34ec00712b2 0x1a0c18c46d7800e 0x1cce65c864b0b5e 0x1152380c6670e01)) (q (w 0x12a432a47c380c2 0x103429c47d385aa 0xe542178c2a8faf 0x16242c5862c90f7) (w 0x104c59d853e914f 0x25ec14f89d09183 0x1ae40fd8cb891cf 0x2aaa47cc3bf19da))) (q (q (w 0x1f5c58f4905894e 0x1cac12a81fe8faf 0x16ba4a7c8b3119a 0x3a6c3bd41a7834e) (w 0x26ae07b8b368ef7 0xfbc51880250459 0xc0a4dec5c90b5e 0x127c58f49d18572)) (q (w 0x29ac4844a93872a 0x1420e4a6b912e 0x2c960cd8c16957f 0x30f237ec6fd1235) (w 0x2bac327491b8782 0x113a575c6891616 0x171c6284b4f8bd6 0x6540cc8774976b)))) (q (q (q (w 0x66647e839a832b 0x13c247ec3c314fd 0x14c25dbc02d0052 0x24c43ae806902fa) (w 0xde407f89248a63 0x1bbc148492580d2 0x31a2377c069043e 0x3641864bcf8ba6)) (q (w 0x2bb67158aec861b 0x23b25ecc2690be9 0xcfa5f5c8c508be 0x303612d8a6f94de) (w 0x27b260bc3bb130d 0x2440458299052a 0xa0c4674c318606 0x36432a428380d2))) (q (q (w 0x72261bc4ed131a 0x57261ec06913c2 0x2be2653c0e7023a 0x13d44aa4cb18d66) (w 0x1a42b3495580d2 0x226c0b78c7c8acf 0x1a440e883910ae 0x1fdc10f87e899db)) (q (w 0xaa41558b909b27 0x2e062408b809b8b 0x13b427884810ebd 0x62c0fd475f80d2) (w 0x3a4e22f890e9ca7 0x3a4a729c18f1ca5 0x1a4223844507f2 0x1fa407f87e09d27)))))) (q (q (q (q (q (w 0x87c707884e9d37 0x242410f88969d47 0x3aee1a98bb29d6f 0x3a72757ceaf1159) (w 0x1c6a4f0c06913c2 0x1a458b4efb8d8e 0x1b163628850962f 0x3c92646c2431919)) (q (w 0x174c3164efd9ba6 0x72603481c89dff 0x136a0e6c0690399 0x1a42b544db80d2) (w 0x72e03481ca8ad7 0x14ba299c0690a65 0x1a42b4452f80d2 0x137e03484de8ad3))) (q (q (w 0x1372270c06909c1 0x1a429a44dd80d2 0x110e03484428a6b 0x111a222c0690889) (w 0x1a43ee444780d2 0x28ae0348a2a8fbb 0x2c8250bc069142d 0x1a457f4b2180d2)) (q (w 0x1c8e034872295ff 0x1f624a9c06912a5 0x1a44bf47d980d2 0x1f6e03487da92ff) (w 0x2ec25abc06916ad 0x1a46024bb180d2 0x32a60348ca8980b 0x255a56cc06915b1)))) (q (q (q (w 0x1a468d495780d2 0xb3603482cc9a37 0x2522631c06918c5 0x1a457e494980d2) (w 0x1ad603486b495fb 0x361263ec06918f9 0x1a46fd4d8580d2 0x38560348e149bf7)) (q (w 0xe82562c0691589 0x1a475c43a180d2 0x27be03489ee9d73 0x26ca762c0691d89) (w 0x1a471449b380d2 0x3aa60348ea89c53 0x2d5210cc0690431 0x1a44ce4b5580d2))) (q (q (w 0x156e034855a933b 0x3cca598c0691661 0x1a452a4f0b80d2 0x3c560348f3094ab) (w 0x1dca6e0c0691b81 0x1a4159477380d2 0x20f6034883c8567 0x3caa200c0690801)) (q (w 0x1a46834f1780d2 0x1b6603486d89a0f 0x2f1274ec0691d39 0x1a43e84bc580d2) (w 0x1a603483e08fa3 0x2c1a1f0cec112fd 0x278c6434ec18486 0x3c963aa84de990f))))) (q (q (q (q (w 0x1dee406877b107d 0x2212406c30b1341 0x1d6431949a19c2a 0x279427046078c0e) (w 0x22ac73688268eb3 0x382a70ac8a3113e 0x1fc2705c1c91262 0x312c47c4e399c72)) (q (w 0x2b6c4e3846f012e 0x1b5e01486d69cdb 0x6ea5dbcbb711f1 0x30cc29a4f2780da) (w 0x3cc63358b769e57 0x3cce28185090e59 0x36827a2c2f90651 0x248c0e54f578c1a))) (q (q (w 0x3d7604b84549eb7 0x7927afc60f160d 0x188a7b0c0b900e6 0x1db43d285690856) (w 0x4dc6904f6388c6 0x3d9604984449a43 0x1a2418c836f0a09 0x116c2a385688a0b)) (q (w 0x3da63c385da9ecf 0x1ab27b5c16d0395 0x9dc7604f6d81f2 0x14005813a84ef) (w 0x54c21b81c29d83 0x15aa0a9c51f0736 0x3dc63678f6f8eda 0x3dce25c80cd0e49)))) (q (q (q (w 0x3bee4bd8efb028d 0x1ab27bac4a7166d 0xa34062801d00a2 0x251c74e81cb051e) (w 0x2f27bbc0930d9e 0x174431a4f619ec2 0x172c18f8c1a9ef3 0x9fc5944c1b844e)) (q (w 0x9047b44f7b9732 0x3da6276868d0a0a 0x3e40a380c30391 0x145c1918f688187) (w 0x7fc1aa83769ed3 0x87412982590d56 0x27c4147828d042e 0x2543b543778e42))) (q (q (w 0x25d41704f7d8132 0x3e0621985f49eff 0x2fa771c0971dc5 0x1d47c1c1bb02ae) (w 0x1b40c381ba9f0b 0x3e261b888549f0f 0xbf4338851b01e5 0x3e2e4ba81cc8ce3)) (q (w 0x3df67be8a6d01a1 0x2ea7c6c25b16ad 0x3df60ef80751efa 0x1ff42348a111229) (w 0xdf450a82931efa 0x1c5c22c833106f2 0x28464808c4b1c76 0x1304176846316d1))))))) (q (q (q (q (q (q (w 0x19ec2b585670b7a 0x1c7c49e89b90cfa 0xbb64bd8efb0e36 0x117c2b58a090889) (w 0x2d8c1a98f548b7b 0x1dc43908a3906f6 0x117c14f856b0eee 0x285627a87d08ee3)) (q (w 0x31d277dc3531cdd 0x13dc24b4f7d8996 0x1ff27c7c4df09c2 0x255c4688469013a) (w 0x115475488551e2e 0x344c1cd4f9191de 0x173c2d48c4d047e 0x24047be839a9a27))) (q (q (w 0x3e5615b86969f27 0x3e4c1f183dd089d 0x3e5c3048f949f2f 0x1b4c3588e1e9f2b) (w 0x180c6558b989f33 0x32ac7ca89149957 0x28f41344f959202 0x39645828c6100c6)) (q (w 0xf8c1ee8b089f37 0x3e4e7cd8f931f3b 0x13d41f183dd1f21 0x146440d8cab122a) (w 0x149c4808c4b11c2 0x159c4e185329957 0x22bc41b854902e6 0x344c5838c5f06d2)))) (q (q (q (w 0x2bd434a860b0bd6 0xfc4655839b0996 0x5ce48084f51f2e 0x3e524e1c4111f25) (w 0x270c4778173080e 0x270e3a884dc82e7 0x2c5a655c9a508ad 0x1d540a04d138916)) (q (w 0x3e4e24585349f23 0x14d27cac4c310ad 0x3ac4300475d8eba 0x1d044ba81ca9d63) (w 0xe6c5cc8cd49f2f 0x1a327cdcdb314f2 0xbc46f34f9f99b6 0x8fc43686511cfe))) (q (q (w 0x171c2d385af0aea 0x279426e4fa19cae 0x1af455f8c9293cb 0x180235eca0f1896) (w 0x95c7584abf8f36 0xb04184425784be 0x3ac611f822c8613 0x2ddc310c6210d09)) (q (w 0x180c2ba8c569f47 0x3e5e7cb84429f4b 0x2ae25a8cb510d21 0x59c4414fa78cc2) (w 0x220e29c853d07e2 0x3192619cc330c81 0x31bc2ba4c658c1e 0x3ea62e98a0d16d6))))) (q (q (q (q (w 0x37d43078e7f0d2d 0x3eae5bb866d1f52 0x243068c4d13a9 0x2e646e9800f001a) (w 0x19b47d58a791ef6 0x2ddc7988fa90b1a 0x3eb61498a049f57 0x1f3c2f14faf8c6a)) (q (w 0x39dc3c18ab50b2e 0x280c583856f0fb2 0x374c3ef88131c26 0x229c2fc860f0c06) (w 0x1f3e7d785d30b66 0x11545c8807d131d 0x87c1ce8d0106de 0x27c43c185990b2e))) (q (q (w 0x15bc2d982e10fb2 0x374c3ef8a03160e 0x37cc7098a890f7e 0x374c007800d0012) (w 0x3ebc2e988a70c2e 0x34063e786330526 0x22127d8c0810395 0x38b671688a913de)) (q (w 0x1f3c6808d710d2d 0x340603e87dc8f9f 0xcfa3e7c95d0f9d 0x3eac3e749c5938a) (w 0x3ece71d876c8f9f 0x228a7dac66b1615 0x3a02598cb311c16 0x1f3c5a8858d8b1a)))) (q (q (q (w 0x17c42168b948f9f 0x37d4307869096a3 0x1fba5cacbcf1a22 0x2e54335820f107a) (w 0x1f3c5e78d111bea 0x136427788c2972b 0x165c391839d01ee 0x1f643c186850b66)) (q (w 0x18fc32186570902 0x1f643da88cb0582 0x1f3c7d58b951112 0xd946368df489b3) (w 0x227c60184ef8d2e 0x318c240866d09b2 0x2f3e3e788d10cae 0xfdc11983cd129d))) (q (q (w 0x178c2f28df50736 0x13bc2fc860f0c1a 0x231c5e788c5090e 0x39dc55a88c910c2) (w 0x19b426c889f0bc2 0x18fc15c8c630cd6 0x23443ec87b50cae 0xfde3e78b951112)) (q (w 0x1a142d98df70b31 0x1f643c188cb07ee 0xfde3e78fab172a 0x384642836505b1) (w 0x19343278ea11c66 0x2e54371866115d6 0x15bc1fb44878f9e 0x17842bc848711a2)))))) (q (q (q (q (q (w 0xfde7d587cf1196 0x1f3c1fb8a951199 0x360c1498e70890f 0xd4c13c8df50ba6) (w 0x2a24243866d0d2e 0x1f3c1fb88cd0c06 0x15ec5368d88890f 0xfdc4668603090e)) (q (w 0x3eac3e78e3b0e2e 0x121e07f87aa87ef 0x169a26cc29f17a1 0x165a277cb7307b6) (w 0x1d5427047ab8746 0x253e54d8e769193 0x72a54dc4750c65 0x1f6a575c8471c72))) (q (q (w 0xdc40b84aef95de 0xf409289b696e7 0x2f3e1398e66936f 0x1c5c1bc837d060a) (w 0x72436986cf0d62 0x6ac43288d701ee 0x59c1988b73108e 0x31b611981711116)) (q (w 0x2d2e1ee8b4b0a39 0x2d45a581b302b9 0x72c03e803515d6 0x2dcc1b38167108e) (w 0x90c0b88e3f007a 0x237a5a5c327047e 0x1fc405f89cb12f6 0x57407781b3065e)))) (q (q (q (w 0x1c44175867b09ea 0x1c5c1bc837d04e6 0x2d2c36986cf127a 0x235c121832711c6) (w 0xcc40d588d910ca 0x31b471f803d0466 0x398c05f4b4b82e2 0x252c5b1845911be)) (q (w 0x2dcc423809b1186 0x183457f88de990b 0x382e27a88d90a32 0x382e705867b11c5) (w 0x28e43b68c850fe2 0x1b4c36a86cf127a 0x59c423807d0396 0x58c27a81b30412))) (q (q (w 0x1a5c2fc86950cae 0xf46368b4b02b6 0x5c45b983671c7e 0x1db43e08e0a990b) (w 0x1b3c5754e0b89ea 0x58c0b387f11c16 0x2d2c34a86570d2e 0xd9c71f803d18da)) (q (w 0x340a575c17116e6 0x321457580b707c6 0x58c07781b30d2e 0xf46368b4b02b6) (w 0x5c41b38e3f11b2 0x6cc77c86a8807b 0xbe41954aeb81da 0x247c05f432b8d02))))) (q (q (q (q (w 0x6cc354827f0c26 0x238a48fc8d901da 0x72428d86d30f8a 0x247c0ad80f702a6) (w 0x236432b84cb0656 0xdc34a84f502ce 0x2dcc1b388471c7e 0x5720a9c171007a)) (q (w 0x72403e80f715d6 0x5723e2c1670396 0x2fc05e81b30052 0xa7c46f491f806e) (w 0x2bae46c80ef1396 0x5940e182f91cb9 0xa4c48f869515d6 0x1b3c38b837d006e))) (q (q (w 0xd9c42381530f8a 0x38fc01b803d16e6 0xd9c34b403d82e2 0x3bba01ec03d02e2) (w 0x78c01e415386c6 0x1f1605781ba86c7 0x1b3c38b8bcf06f1 0x3dc0e68b21142e)) (q (w 0x222c43288d702ba 0x84c11981ab0662 0x349248fc07d108e 0x90c05f8aeb9396) (w 0x50c100816300da 0x247c07380ef11b2 0x3a42590c1e30082 0x2bac05f8b4b87de)))) (q (q (q (w 0xb40b182430496 0x247c0778b210052 0x247e02081e311b2 0x1c5c2608f770e59) (w 0x1464471837d0cf6 0x116c46f8e631f0a 0x159c22c845d08be 0x24e43bb87cb0ad6)) (q (w 0x236445a886511ae 0x13d41b1820903c6 0x56c077851c95d7 0x18d21f4c24b07d2) (w 0xfa412781590f8a 0x3cb20acc04103c6 0xa7c46f8159064e 0xac4618aeb0526))) (q (q (w 0xd8c020809b0052 0x1d423b80be82b3 0x1f1407789ca9643 0x3e2c3e54bcf83c6) (w 0x16cc1f4867d01ee 0x14644718bcf0c6a 0x1040f188d91642 0x247c27a807d06c6)) (q (w 0x358c10043e9908e 0x84c0f180550f97 0x2f3e423891f02b2 0x1ddc1a987211c45) (w 0x2fc22c894b037e 0x78c1f488df179e 0x247c27a83630082 0x39c0dd43e9908e))))))))) (q (q (q (q (q (q (q (q (w 0x230c7718201179f 0xa4c05680b315d6 0x78c48f815907d2 0x2ce42383630082) (w 0x2e9c46d8e470f95 0x1b403a851911c6 0x116422f80b71186 0x1040f188d90ad6)) (q (w 0xa4c66c80b30426 0x11645a580b682b3 0x25ec38f89b90ad6 0x3bc07381430062) (w 0x91c0ac816502c6 0x1040f188d90486 0x3ab44a541598166 0x36fc1bc43e988b2))) (q (q (w 0x5641f480bc8f97 0x2cc423804103c6 0x1ddc39087ca82b3 0x11644e5894b01de) (w 0x56446f8e63017a 0x10410481e311b2 0x566059884706c6 0x32c0c186ad1b75)) (q (w 0xc1c2b48019009a 0x26e40e681c9060a 0x1c5c38f86cf13b2 0x141c28084590f96) (w 0x90c07b88e3017a 0x235c0b2815d064e 0xcc444588b510ca 0x84c02081e30356)))) (q (q (q (w 0x13d4059884706c6 0xf6c01a40cb82b2 0x1b403a82010736 0x53c121823f016a) (w 0x39c077804103c6 0x1c5c3678e9c829f 0x3dc4b8897b1186 0x272c46f814f02c6)) (q (w 0x211c02081e311b2 0x3bc0ac84f50166 0xc41f7414f8196 0x1d40b182010736) (w 0x2dc121824700da 0x3bc073814f017a 0x2cc0ac84f50196 0x2dcc02081e311b2))) (q (q (w 0x2cc0a98ec68167 0x32e0f1803d0426 0x54c0658da90d51 0x78c01e82130166) (w 0x2ce6c08e14807b 0x32e3428f450d19 0xc1a0a7c7970fb5 0x146437141538512)) (q (w 0x11542028d7482b3 0x1a220c1c97108a6 0xe443358bc9192a 0x1dec50b4363872a) (w 0x38416e43e9908e 0x247e17282ca85bb 0x2f02575c45f0ad5 0x1cfc4bf4b4b8476))))) (q (q (q (q (w 0x5825e0c44316e7 0xfa426783c70062 0x38e41cd844919ae 0x398c58d85af085a) (w 0x91412189a90526 0x8242e58e69047a 0x32d446f8a9511b2 0xf1e62e8574848b)) (q (w 0xf1c35483610d2d 0x25021e3c5750c06 0xf1a1f4c2930b66 0x15ec2fa8371048a) (w 0x237c2ba86030426 0xfa43164245996a 0x3bb446f43c78c66 0x84c1a283e9996a))) (q (q (w 0x1aa41b083e88893 0x112412243e98426 0x19ac3bf42458aea 0x20ac75a8eb28893) (w 0xc5c2aa8379007a 0xa6414a844911c6 0x272c45a886511ae 0x281465a88df11b2)) (q (w 0x1ad471d876d0e2e 0x1fc201ec45912ae 0x230c01e8449907a 0xf423a8448807b) (w 0xfa201eccb511be 0x1b7c4d48263048e 0x91465a88df1512 0x33fc22a42458426)))) (q (q (q (w 0x237a224c5ab07d3 0x16ae01e8cb51f5e 0xf1c32b8e410d25 0x19be3378694878f) (w 0xf1c30786a906c2 0x238c2e5803d0426 0x32d446f85ab0b8e 0xe6c30683c68eff)) (q (w 0x17242e388e30efe 0x237c46c82130b96 0xf1e2d5803d196a 0x3c243bfc7830fb1) (w 0x1152415c8e111ba 0x9144154865813a 0x16ac2d983c711b6 0x2bba01ec88b007a))) (q (q (w 0x272c31a424587f2 0xcbc1be87f10526 0xd946d143c791b2 0x84c65a88df0b57) (w 0x19241a6853c8427 0x175471e83c68fe3 0x1aa434b860d0736 0x237c46c86690cce)) (q (w 0x1a54109803d196a 0x273c3ed403d9df6 0x12dc02787248427 0x3b1468d8b870192) (w 0x27dc0e580170ec2 0xf540b68bb112fe 0x1cb21e3c6b51a4e 0x12322eac4f709f2)))))) (q (q (q (q (q (w 0x25fa246c7170f82 0x1c961d286a99e4a 0x5413982e914bd 0xdf406181470472) (w 0x3bd200ac1cd0292 0x3bd2061c36106ca 0xde20a4c31b063e 0x4dc3ba4015802a)) (q (w 0x53c2f44239825e 0x137c46a884885d3 0x32fc42a482b8282 0x5f4456488b9132) (w 0x183c51948c391da 0xb045ab48d9840e 0x238e66b83f691b7 0xe041c285e31175))) (q (q (w 0x24c40be8f2a9283 0x373c0f083749467 0x34c470c80b90176 0x28ca05cc899043e) (w 0x282c4ba8a339efa 0xdcc42a8e7705c2 0x16c477839b0172 0xfc4480884d0812)) (q (w 0x22bc1d983c108a6 0x2e622a83bf1216 0x179c2fc8fad0c65 0x28cc1cd4a5f84b6) (w 0x24447918c4711de 0x282c55a897514be 0xdcc42a8e7705c2 0xecc22983f11202)))) (q (q (q (w 0x11541df88af0af6 0x166c2d98fae9467 0x226410f87d90f06 0xefc485839d1466) (w 0x150405c459b88aa 0xefc2bd859b1966 0x246205cc8af08aa 0x10bc6eb839b15aa)) (q (w 0xd4c34a86970cae 0x24043ec8219127a 0x114c1d980b9122a 0x2e622a83bf1216) (w 0x150627d87cf1231 0x3e6a2cdc9cb0f59 0x32d448a47ad8c0a 0x23845ed881a9467))) (q (q (w 0x131c4ed84fb0a16 0x1a5c17d865706a6 0x28cc3018673152a 0x9141fa854e85f7) (w 0x23442f38569096a 0x38642fc84591396 0x12fc2d9862f0c6a 0x351c36e87370f72)) (q (w 0x1db43f3837906aa 0x1c8455a893d0ffa 0xa4c14a82991c76 0xb8473b87d9107a) (w 0xbec4888a0504b6 0x22bc480887d11fe 0x255a17dca3306e2 0x16cc31a83f588b2))))) (q (q (q (q (w 0x12fe5028a550526 0xbee17d84f51466 0x15d45cc8c4d17ed 0x5ce480817314f2) (w 0x15d46288a1112ad 0x171c27a8371115e 0xbec48c8f7d02e6 0x5cc1fa89a882e7)) (q (w 0x13d417d89190b8e 0x1b761b8886e82e7 0x11641498d1714ed 0x244412d895712c6) (w 0x15ec485821f0dba 0x240427a8f7d02e6 0xdc445783731132 0x30c20b9c2fb1232))) (q (q (w 0xb844b186ef0e0a 0x23fc45f891104b6 0x242c437821f115e 0xdcc44c83710af6) (w 0xbec48c817307ee 0xfc4503855a8dbb 0x17d43fe8e010e2e 0xa4c13b89cb06fa)) (q (w 0x18bc31682f90aea 0x3afc62b8b771f4a 0x10ec36e8f310b8e 0x2464480817307ee) (w 0x1acc5b1417385f6 0x1a5c13c85f284ef 0x5ce0b98a3284f3 0x23ba17dce651131)))) (q (q (q (w 0x21540b3817d1b6e 0x3d1c4c546b382e6 0x25d408483550592 0xb8436c8a6f16ae) (w 0x2b8236ec17d04b6 0x2fc4471886f0b3e 0x244430189371352 0x2e422a88e10dba)) (q (w 0x10ec480887d117e 0x24541ba830108ea 0x5cc42a88af196a 0x1b767bf898a8173) (w 0x5cc42a80b900fa 0x167c4d440b9915e 0x11d47918b090af6 0x350c69e4737909a))) (q (q (w 0xa440e5801d1caa 0x1c5c12d898f0fba 0xb844ba89f11c76 0xaa45578b068f73) (w 0x179c2fc8a9b0556 0x1ee403e845307e2 0x244412d8e77156a 0x11d405c88ef0e6e)) (q (w 0x215443e88ff117e 0x32d448a88af02e6 0x1cde04087b88173 0x399419e83550d4d) (w 0x1adc4f68723038e 0x1cdc48849db85c2 0x215443e88ff117e 0x2e43fe88af02e6))))))) (q (q (q (q (q (q (w 0x5cc04088548e6f 0x297e7bf81ca9423 0x5cc42a86b31422 0x22bc05c87fd0e6e) (w 0x1ace1a98eec8173 0xe7c51d845b0e59 0x2cd4221844711c2 0x12d46c8853d07e2)) (q (w 0x33942cd853f072a 0x5b40bc87fd106e 0xa4c14e88ef02ce 0x24e439f89a70396) (w 0x24c170897f12ea 0x240443e88ff117e 0x234448a817310aa 0x244404987b8873f))) (q (q (w 0x32d405c88d1073e 0x215443e88ff117e 0x2ef205cc8af02e6 0x3d6c1bd439f876a) (w 0x11a475581ca8b37 0x104454547378102 0x28ee2168c0a9423 0x2342545c0ff0db1)) (q (w 0x9dc7114aef9612 0x2d8e0b9885484ef 0x26a25dec03f02c1 0x252a5edc6df048e) (w 0xe3c60b4bf79376 0x305e07f8a169817 0x29024dac1251369 0x2b9c3464c3188b2)))) (q (q (q (w 0x111a573c6870cd6 0x2045154c6d8126 0x33661f88bca990b 0x9fe13f87910561) (w 0x137267fc4fd0fc1 0x346e3ec87531bd2 0x3e02692c6ad0ba9 0x1bac4754d31885a)) (q (w 0x35d626384b08dd7 0x15d26d4c29f119d 0x36ee65c8adb082a 0x37a651a83231345) (w 0x199618e86651cad 0x3afc2658a370a3d 0x41426f4e019cae 0x28a60028a289c17))) (q (q (w 0x385622b842d08a9 0x8c61188f4316f1 0xefc254812f09e5 0x38ce0d0876a96f3) (w 0x114271cc1e5017d 0x67c7194e3f880a 0x26b64d6897a9c67 0x15aa720c4fb0acd)) (q (w 0x126429e4e5789f6 0x10ec62587ce9cbb 0x3a0604d89cc9cc7 0x194213dc58b04f5) (w 0x1bfa2c5c667093e 0x4940904e919eba 0x306e1558c1a8243 0x3e1a338c4cd0ce1))))) (q (q (q (q (w 0x284c3eb4eab83be 0x284e4538ae08faf 0x2d2a570c1c51e29 0x147484b4b8b02) (w 0x1161c880449d23 0x3dca75ac60d0d2d 0x78c7c24ec78706 0x20ae269882a9ddf)) (q (w 0x2cda247c383091d 0x7bc12b47338e66 0x1cde150873684af 0xdea176c50b05d9) (w 0x3be60e686cf0e2e 0x302a159c6730565 0xc7474543938726 0x11623c80449817))) (q (q (w 0x3da223cc3bf0e65 0x2a547d047338252 0x60be80009d17 0x166e040829d0b35) (w 0x374a78ac5cf0af1 0x1a54792c36506c2 0x3cb64b88d789e57 0x1ae21a3c3470a79)) (q (w 0x194c1df800512da 0x114a7a1c1d51972 0x1942490c9211a06 0x1ec43ef430d861a) (w 0x18cc782862c9e8b 0x2d46541860516a2 0x15c0e14bbf977e 0x227a0d2c1a9034a)))) (q (q (q (w 0x3c1642288c502fa 0x37ee6fd8f410395 0x3d0625482d70ca9 0x1f7a634cc4b18d1) (w 0x280c4368b7d0502 0x2f061fc8bc09e8f 0x3d6e4278dd710ad 0x1f8a1e3c549078d)) (q (w 0x215c40188531292 0xf6c23e4949909e 0x18bc31a860d1396 0x3da678b891688fb) (w 0x3dce5528ad71339 0x3dde436828116f9 0x329a7b8cf710395 0x3c745d34ca783c6))) (q (q (w 0x3e0646588cf11a6 0x3e164298093119d 0x2d2a0d2c1a50379 0xb5c32848239046) (w 0xe9426d4f878956 0x3e6e14e87f29f17 0x3e863ec87830b39 0x9ec2fb4fa58ada)) (q (w 0xc5c26e4fab8be2 0x3c6e78d88ce9f5f 0x3ede4498111109d 0x2052609cc130be9) (w 0x3e2c26e8893020a 0x3eee22f88ac9f73 0x195277fc6051dfd 0x14f443b80d703f6)))))) (q (q (q (q (q (w 0x12945ac841709da 0x7840ae4fbd9cd6 0x3744d84fbf806e 0x120c3284fc181be) (w 0x2752241c6690f62 0x246e9800f10fe 0x3e241800d0fbe 0x2b7a09ac1351bc9)) (q (w 0x120e1d98a790f86 0x5c23e1ceb50735 0x275627a84fb1bb6 0x13c427685a30a09) (w 0x1892094c1290646 0x14162da8e350e76 0x209a2d1c3f90885 0x37e4451816f1c12))) (q (q (w 0x1cee3078ac68c4b 0x20a2563c6611615 0x13fc2464de586b2 0x1ffc2da87f69bf3) (w 0x37406981ba9c13 0x3b2c44640d385be 0x3b2e5638efc9c6b 0x200a7e1cad71271)) (q (w 0x23e27e2c85709fe 0x25a44e3845500c2 0x3da67b488d29f8f 0x17f61ac86cf0bf9) (w 0x15a44a584f91d65 0x361e0038d869f93 0x3f2e41c81df0ffd 0x3f3612c808b0ddd)))) (q (q (q (w 0x178a085c10b1c49 0x9e2210c4210852 0xe543d642798c16 0xe6c53c8f788853) (w 0x38ac17b8efc8f5b 0x1b8e43686e3158e 0x389624d851109d9 0xee46cf86b91839)) (q (w 0x353471046b98aee 0x1a52710c49b10fe 0x16bc5188dd30cd2 0xee42e48be90e76) (w 0x27e45718eb50736 0x1cee6048b508cd3 0x3ddc43682d306d9 0x15bc45442d39802))) (q (q (w 0x362c44a49f99156 0x362e27d895696a3 0x335a715c25b12ed 0x3e741cd4f7999ee) (w 0x11b46694c95992a 0x3f3e39f84469f3b 0x2f5a7e8c6e704c1 0x1d544bf4fd3894a)) (q (w 0x3f5e7bf8f6a9fab 0x37f2371cf770dc5 0x36860e98da1047a 0x17c62f889790bed) (w 0x25e66a88d9f0735 0x386c25287810a71 0x3f6e26386149fb3 0x122c7eec17d0a69))))) (q (q (q (q (w 0x3f8614e89389fbf 0x235a7a2c9e31e89 0x15fc47288ff1ba2 0x20442948d78b0a) (w 0x2b5c5024dd18ff6 0x10cc2178b5a9fc7 0xb7c0ac86610d22 0xb7e51a80070f62)) (q (w 0xc627f2c40714f5 0xc8c092836f05be 0x1a24267839a85bf 0x37a428c81611bc6) (w 0xc8c09282311c2a 0xcc112822b0056 0x2c52012c2df004a 0xdcc69e88531caa))) (q (q (w 0x23ec43c88ad1a86 0x1c8414f8819117a 0x25fc1708a0513ee 0x2c5440c40338026) (w 0x2c52112c8531186 0x5c2118cd431cf6 0xce1b780250066 0x21e4456823110a5)) (q (w 0x8c640c88bd11f6 0x1a6a16fc5c719d1 0x243e7860f0d02 0xa6414a82311346) (w 0x39bc502897b06a6 0x5c4009831d0642 0x1c844bf89f7004a 0x8c61b7843b05c2)))) (q (q (q (w 0x133e4298c531031 0x198c328830b06c5 0x3854185c39b093e 0xf0c67485890b9a) (w 0x3d34267436385be 0x11640b3802517a2 0xc2c2028b5b0a7e 0x26c7e98ad702e2)) (q (w 0x16cc16f85cd06c6 0x33a41b783730b12 0x2c2464b847e8617 0xf0c53f809b05be) (w 0xc2c2ba8ce90b9a 0x834069436396ea 0x34c421a831904d2 0xe6c341851703d2))) (q (q (w 0x25941b184991842 0x26c05080291b32 0x29fc6db836f1612 0x8ac002830b0aea) (w 0xb7c2e68b750786 0x1a72069cce90b12 0x1479b8c2108f2 0x115a185cb750456)) (q (w 0x1074507847f0136 0x14012851f072a 0xc2c67485cd0786 0x8ac60a82df01a6) (w 0x3d344ab43638786 0xb7c069830b004a 0x133e2d98bd088f3 0xc622c4c29f19d2)))))))) (q (q (q (q (q (q (q (w 0x290434480290c8e 0xd8e1b18b750456 0xd8c5ba8f771bdd 0x214a1b1c58908b2) (w 0x11e47548459155a 0x941b1881911da 0x34c185836f02e2 0x4044f2436385be)) (q (w 0x214c40c82250916 0x32d47a6891511da 0x5c41b18373004a 0xb7c069830b06de) (w 0xc642eb89d281a7 0x2ce401482ad0faa 0x17444e68e8104fe 0x1c1cd87ad076e))) (q (q (w 0x21cc012836f114e 0x34c5ad84110af2 0xda42e98008844b 0x13141188da70d0e) (w 0x2b543e7866b1ae2 0x10ec1b788a7000e 0xa437d4225844a 0x8961b982248463)) (q (w 0x147c1ca88e30d79 0x229c21d87cf184a 0x960698025044a 0x10142178b7d19d5) (w 0x4dc5728b5b1896 0x1c45380251a42 0x10ec27a8b94804b 0x96012845912ae)))) (q (q (q (w 0x38fc0cc40d39fc6 0x28144ab829f08b2 0x256434e84f50a26 0x9469081370782) (w 0x9401980d30136 0x9fe0128032844b 0x1c69b880d13f5 0x89413f836f026e)) (q (w 0x34da112c0d30136 0x94019809b026e 0x960698225146a 0xe5a019c31b1da5) (w 0xa7c3b940d394f2 0x9fe09b8ae4844b 0xb7e34a8c7b06d9 0x19e20a80670be9))) (q (q (w 0x9361f6824d0bbd 0xc2e0c3809503b5 0xd8e6ea8dd303a5 0x324465c862b07d1) (w 0xbc69b436d877e 0xe5e65c81d5198a 0x1a221f4ce150735 0x126c33184ed061a)) (q (w 0x101c3038268861b 0x3e7a134c46d1cb6 0x4b459b43ed8ba6 0x28404f81fb0952) (w 0xc2a23cc58712da 0x2a447a1430b83be 0xefc54883e88b13 0x177e73a883287d3))))) (q (q (q (q (w 0x1a065cb849b07d1 0x19442cf80d909e5 0x372c43a46838c9a 0x39ea37dc1ef03e6) (w 0x3fc2b147739a86 0x20365088f228f5b 0x37c2439ccc30bcd 0x208a453c4111ca2)) (q (w 0xbac13984c107ae 0x39bc502895314aa 0x3ecc2b3856b084e 0x32d428588bf10fa) (w 0xf5c22d882292b3 0x255c17582730982 0x3814502895314aa 0x142c45f887d1cde))) (q (q (w 0x256440d48239036 0x27841ce8aee92b3 0x3fc485821f0f0a 0x32c42a85b30b8e) (w 0xdbc1f681731132 0x38cc55b43ed9036 0x11d44268d790ed6 0x106c03681c08f0b)) (q (w 0x24146f0838f01e6 0xd6c41b81930f86 0xd4c6a38ad505c6 0xfb43958e6f140a) (w 0x140c284845908b6 0x234469386b509ea 0x23fc45f887d0f0a 0x245448c881b1202)))) (q (q (q (w 0x349a1f6c959196a 0x206c1f688e109fa 0x24c7c443ed8172 0xfdc12d8443115e) (w 0x13d4211842b0bce 0x158c42a442b8aca 0xfc4278819d01ee 0x1cfc2228443073a)) (q (w 0x24c5b1419d92fe 0x6763c288d1033a 0x350c6a38e730ec9 0x10ac395819d115e) (w 0x1bc4284856511c2 0x22fc43e84f50a06 0x2464293881b11fe 0xb8439083ed12b2))) (q (q (w 0x1f6c3cb897f0e7e 0xcc405c419d9222 0x3a347af8a9a87db 0xdc43d688548857) (w 0x3e2c4708c691132 0x18dc601860d0902 0x23442d58b070ba6 0x2ca44858c5f0856)) (q (w 0x1d5448c89010526 0x11641f688af12fe 0x206c0ce8a0512ae 0x11d4453419d92b2) (w 0x215444c87ad11a2 0x2e40b9836f1832 0x2e20b9c81b033a 0x28ca05cc89906de)))))) (q (q (q (q (q (w 0xa14122417382e6 0xb94215830311a2 0x299c388891905c6 0x24f414982950532) (w 0x1c143ec8a051cde 0x17e4301891105c2 0xd9c5dd86970cae 0x20dc47f887d0662)) (q (w 0x67665a89150a92 0x1cac799845d12ad 0xa641aa8d470d5e 0xfb65028e6f052a) (w 0x21543cb809d10e5 0x244412d8a8b0fb6 0x11d454d86df0bf2 0x23447d68cb5122a))) (q (q (w 0x151c0ce88af07da 0x23fc45f887d0a8a 0x1abc10f8eda833b 0xa64594872d1216) (w 0x116422d8293052a 0x246428185090d62 0x1f6435a8a051cde 0x22fc43e88231a4e)) (q (w 0x206c65a891511fe 0x246427a83f687db 0x32d448a8e051a4e 0x206c477819d07da) (w 0x1cb205cc0b902e6 0x349c4ab854508ba 0x25fc4dc8f671e66 0x67614c8a0482e7)))) (q (q (q (w 0x2e41f6c83d0ff9 0x2ec406485348173 0x10ae4bf876102ee 0x1ee441b8a1f115d) (w 0x244400180870ac2 0x125c132874b0e9e 0x23fc45f887d11de 0x3c7c48845618902)) (q (w 0x72c36f8633050e 0x43c25c85610a56 0x27dc26f84db0212 0xfc43ed87970eaa) (w 0xa4c22a839d08a6 0x15864bf89b90ace 0x183405d806d0839 0x20dc36f863303c6))) (q (q (w 0x11d422985270a92 0x28bc1cd45ab8172 0x213420286378ed6 0xf041d985ab11de) (w 0x24042b3856111c2 0x1154229897f1372 0x32d448a84750172 0x18da2b0ca050526)) (q (w 0x2e448083c10766 0x18dc2a088e08c6f 0x114c21d884d080a 0x150627a847508aa) (w 0xb3c31985ef06a1 0x1dac583841d06be 0xdc020807500da 0x78c74380bd0176))))) (q (q (q (q (w 0x22bc0b3816f106e 0x23bc2d58b870a66 0x281414985610a82 0x1d8405c845307e2) (w 0x32d448a847512fe 0x57405581ba859f 0x34f2055c1e301ce 0x21f41ad836f05f6)) (q (w 0x22bc2ab88ff117e 0x2ac41b816b1ed6 0x25c04d876b0172 0x1f7407b82e11272) (w 0xb3c03e81cb02ce 0x29da055c97f13ee 0x152447789c91efa 0xbee27a85671202))) (q (q (w 0x6f41afc3530aad 0x20dc0f180e70a83 0xa4c0b380ab05f6 0x25c49c81cb0ed6) (w 0x2e4167807d0136 0x27dc1708cb5122a 0x3382055c97f1372 0x26dc18f824f01de)) (q (w 0x2fc0198073160e 0x2e40f180370056 0xb3e0f18f828057 0x55c3b5802b0179) (w 0x150405c81e301ce 0x238444582cf00da 0x240477789450a32 0xa4c2b180f7038a)))) (q (q (q (w 0x72c0b382e11272 0x2e40f189f70126 0x2ac468895708b2 0x3bec0de402b92fe) (w 0x1cc0228b06859f 0x2f405f839b005a 0x78c48080371642 0x2c1c3088438808b)) (q (w 0x18402180410736 0x1dac03680bb017e 0x3bc0768045808a 0x116401582cf01ce) (w 0x32d448a890112ae 0x59c17089390526 0x2ac46880930396 0x2e40f1897f13ee))) (q (q (w 0x3b44e580448057 0x78c48080e701de 0x78c01584f5059e 0xa4c65a89150172) (w 0x72c0b382e11272 0x27dc05588d10126 0xd6c035402b92fe 0x3acc6a386bb01ca)) (q (w 0x3774355869f0e5a 0x110c1e7801f08b6 0x31414a809318da 0x5bc4778c3502d6) (w 0x72c0b3802b106e 0x234404985631272 0x1b344fb873f0156 0x22fc43e897f05c2))))))) (q (q (q (q (q (w 0x14e2015c0a711fe 0x59c7cb804587e2 0xac1f6406b8a7a 0x142c683402b96c6) (w 0x2ae27f8e0a814f 0x3c5c22f84d70889 0x3dec2e384ee8173 0x3967b68f328177)) (q (w 0x1c8a167c3d71695 0xbee5d88e6f066a 0xc7e1c7860d1425 0x1c9c15e84890c85) (w 0x2d343cd879d0d3e 0x9d411d86190c02 0x258c1e9804f0036 0xb844f88dad0522))) (q (q (w 0x39dc3d987db12be 0xaf62b782e9084a 0x110a1f6c3910905 0xefc7e344838a5a) (w 0x11065b984408913 0x2aca27fc7bb1945 0x305401545418bf2 0x15142a388668ac3)) (q (w 0x17be07b8d7a8b57 0x1c8a300c86d0055 0xc341cd46118582 0x1d4593430d9896) (w 0x2192237c46f1c2a 0x18664b8839b0766 0xaa31bc9890055 0x3dc442246bb9442)))) (q (q (q (w 0x154e2a987fe8d9b 0x1bc640c8105112d 0x1dae6de8f1516f5 0x18d232ac6550055) (w 0x122c29744498892 0xcee4f6833a8f0b 0x26823cecea50b51 0x26c401547b993be)) (q (w 0x115431582ee8ffb 0x2f04478462b8b4e 0x361c015481b9226 0x20de6b98a049047) (w 0x215645689831ce1 0x6fa436c09314bd 0x7b452d487380e2 0x215a43ec1ef03e2))) (q (q (w 0x129401543bd877a 0x193e327802a894b 0xaa326c64d0055 0x15dc01546518ca2) (w 0x222e4ca802a8aef 0xaa2bac6390ae9 0x192c01546478c8e 0x1916322802a8c97)) (q (w 0xaa258c6390961 0x199c01546618cc2 0x126e24d802a8ccf 0xaa24fc49f0055) (w 0x18e425744a38946 0x12ce31c84b2895f 0xaa255c4ab0055 0x192401544a98952))))) (q (q (q (w 0xb6e31c82da8c93 0xaa331c6630055 0xb5401542d785ae 0x1f3631c87cc85ab) (w 0x15ea44cc6391571 0x18e4550457b8c72 0x22be5be802a914f 0x2f8a45fcb850055)) (q (w 0x2af401548d18c72 0x23be5fd802a91c3 0xaa47fc9430055 0x21fc01549019726) (w 0x24166d8802a90ff 0x2f92485cbf90055 0x18e461c49118c72 0x2466640802a922b))) (w 0xaa4a1c6391855 0x332c01549599912 0x2626667802a92db 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,492781045625923436017268661065435742199822),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,73450656234279616667549864),(8,657604719695413264),(10,435608955238972847604703758254281460989962),(16,515043509127709532471063355532),(18,136903090692231),(21,1982578),(25,55315034689386229911437448),(30,14362787926),(34,14698561611),(36,435805674616520401644369838214),(44,1040418382992457758),(51,1062978718636040331),(52,1117019163707261062),(53,8080619704192298377230),(59,923340190273118349),(60,61662153550824910076674192),(83,8121098265),(84,120410080534685),(85,12618117929805699014681),(89,579421832443623279607637336078),(92,12322933995829930942478),(93,75264524642109967228846253),(97,1080967826968477808),(101,9187523502580377649304),(103,916177787583101432530488442964),(104,846764701413171340),(105,5030634339535196795101708847538374),(114,16617155269953007911884985071055224838),(133,11437373171306787553299),(140,716156463526002742),(144,824242854582894622),(148,75264229494199290384801945),(152,8966144560948097646746),(154,968374535332282392),(158,963870386419859607),(160,12618090910408166268998),(164,8855270421928506237040),(167,363),(169,1396146124343132175),(170,5050884557557899726109563908374667),(172,9187573048774825017497),(184,14362820694),(185,15052993574142812373017),(192,122407096840672632358789126),(193,69823878784447326914224270),(202,8855279415932480438384),(204,1080980472493310064),(206,41),(210,539798683504857145659517730962),(211,8560329700476840362167),(216,2292159898610926742703633380810786),(228,157232243359766),(229,157232243359758),(230,157232243326990),(231,120410818969754),(233,1121528813870399654),(234,8523413693780991590534),(235,1058470171944542378),(245,80273610948643),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(255,14905419600110310195234),(256,92918531571846),(257,95117554827398),(258,99515601338502),(261,1040450824827379878),(263,1121528812594897041),(265,303),(268,925756),(273,10847144912192706764806),(274,62129387012176),(278,100066833784966),(279,126456253825191),(280,114363102060679),(283,7302553858654636807934968194465862),(284,8855405529915917942896),(290,486447589735653418),(292,1666447868322136114),(294,136355549880457),(299,2271899778879121177442568313651206),(304,10994736881380184383498),(306,1058466322915647630),(307,1058470170803527819),(308,8892389103253648261258),(312,901329760518984575619112189995),(315,62129655373884),(316,15772434605),(317,130304208887976),(319,968389382498607239),(321,16107814990),(331,134156257697949),(344,16107577488),(345,126456119214201),(347,1548401),(350,19109863487005265641663498873737625634),(355,11289668611578937106450),(356,11289920813158069854226),(357,2312442300355490579888528234397714),(358,517972787932479526),(359,277330306866190676790396420130),(360,289712427268387664956875931682),(361,1121529913046130844),(362,100617327632498),(363,102816350888050),(364,837769598330101906),(365,837769598330101875),(366,1089987120515678387),(367,134152902312092),(368,432),(372,58830449360938),(374,36574212409953076216274966),(375,1117024664621293736),(377,136349643120727),(378,549957784193497929607120731413282958934050),(381,32439284260886),(383,16711647413),(388,11437499272096353927190),(389,716158662482206859),(390,75264598415569415199850682),(391,1121523866068074712),(393,9187577545775973195927),(394,8892357580805170086086),(395,136353804386393),(399,1117025214175772877),(402,1121529912375025817),(405,1103501218134016168),(406,136351858475160),(407,2621457),(413,427411269541433626037819477481425268195334),(416,1121523314298642585),(419,120410617651387),(431,1548319),(433,75264524642111064458494120),(438,72846304045475188767637681),(443,8782530966338483356790588807725070),(454,14499591248083033849922),(457,118210990121095),(459,69823878815974173573562536),(460,1121528264047395029),(463,1085494517682487497),(464,517972787932512298),(467,74962293182703809349656776),(470,15052930516600733884422),(471,12027736546106405347334),(472,12027736550504451858438),(478,1116979579207753758),(483,30226503095057157787475997),(496,50029859676174),(500,69823399137573463825432678),(502,8892357582454437519499),(506,1712216),(507,136905372663886),(509,57491443542417847953778846112267059206),(511,12175256455500821782538),(512,1117024664419754118),(513,12175328519691929477130),(528,1630361895557537869),(532,75264524660125465249964237),(533,50032745373715),(544,481935193277063238),(545,1504246261309063182),(546,1504246261309030414),(547,1504245711217672206),(548,596757225156504630926211858614),(550,71032730763035317487394954),(567,62569475050789542951002254),(572,601708682934576767230818246815),(574,72846340947968886107070640),(577,100948737442090797922213902),(579,247724370334834713),(580,1040450275608494287),(582,1855615551587426392),(583,2332724718724998253256490438705158),(585,14942159955973921456143),(586,12470512451469814947858),(587,12470512453668838203410),(589,118211795902578),(591,120410819158130),(593,117112149532786),(594,120410953375858),(596,118211661160562),(597,120410684416114),(599,963886882650996851),(600,981901281160478835),(601,981902380672106611),(605,112443752355270242096021554),(607,16174227544),(609,1121528809910419486),(615,128100688592944),(620,7584153680),(621,1540279456911474758),(622,1540279456911474710),(623,1540279456911376406),(624,1540278906820018198),(631,8560329705974331482318),(639,122115158912187275493933138),(642,299615645461887276137289482254),(646,2434136767347830231678982132613144),(650,73148683042801838890008711),(652,1121521666105114777),(656,136354006220952),(657,819754099772031030),(658,9150553451042148909206),(663,1558296054712647754),(664,3394610782212584628246),(665,1558296054712582170),(666,1558295504352788506),(669,1049465171377447046),(672,13356510121307381817403),(680,34760307072599182939512861),(681,106394622792091010771681367),(682,193522167308361),(683,491551),(684,9187568539678377894089),(685,1504245711217238030),(686,50033081147423),(687,1288077327485624345),(688,1058472919313989746),(689,5301854230),(691,23623073880),(692,23623073872),(693,23623041104),(696,194620672491619),(697,891425031574052344718489354278),(698,15705333875),(699,129208120270962),(700,15705358563),(701,15436898419),(702,130307833077937),(708,69823804979456633566838886),(709,133605361361074),(710,1121531013564604623),(714,132506923581613),(717,32987429421073),(721,12322906976431257542670),(725,14315123812294747291714),(726,74962293182703809685225672),(734,508955141706661902),(735,963883580156223566),(736,13282160193960348811304),(737,13282196222757367775272),(738,950361788171845811),(746,15052993573043837698114),(747,75264598406561664846864536),(748,1117024664621465768),(749,1080992019110232232),(750,175925820260381),(751,104580717175511741775888443),(759,170434436587575),(760,71032730740470033236230158),(766,19260727325),(767,32947139713123221101887532),(768,16711647346),(771,1085496716772851885),(776,63225878470678),(778,134156526633164),(780,68916704772862492212977809),(784,75264635318065312367788238),(786,8043618172539943247899),(788,16712040629),(789,614088083290492036487918715022),(792,8892393620597304860721),(795,1121525514999611506),(797,11437508310083813433366),(802,134705409843314),(803,134705409581170),(804,134704335839346),(805,124808731189362),(806,134155586912370),(807,134155586650226),(808,134154512908402),(809,127008760782983),(810,124258908258418),(814,1639371844329496620),(815,1675405039931916340),(816,16712114290),(817,136905641074802),(818,9187573055923462529205),(819,16443416690),(820,73451135912683075731620028),(823,14295728309),(824,9039994586538005667986),(827,206716307021912),(832,601708682528739386011101020262),(833,73753441163577923699622035),(837,9187577554574280941721),(846,8929206034605582499975),(847,14351864145614343323654),(848,8486466158039661658246),(849,14499438098204019736582),(850,14647012050793696149510),(851,14315123789751604543522),(852,48384350666774),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,3449143),(857,16175161405),(858,753744),(859,3547451),(860,8966176092743297212554),(861,1017933926738837618),(862,5050899416769298818574337200218316),(863,3186967),(865,16309199036),(866,8634058098081557733406),(867,3449113),(868,3514649),(869,133605830647955),(870,62265509277641447624097806),(871,3383583),(875,1089990971020664967),(876,50031738740758),(877,5821333838919515698717910599196686),(878,50031738740750),(879,132506923434160),(880,3187015),(881,16712098008),(884,32988570402830),(885,916146359274931756155043266610),(886,255045873673483131460744527882),(887,56628540162062),(888,8855256894083166822423),(889,4169432579003291844622),(890,91282533294887394091450382),(893,1630431714076123171),(894,601708682971479263127449272524),(895,7674777888648294695046),(896,133605092925618),(898,3547447),(899,3383611),(900,3416379),(901,487304290122605574901487157182466651111458),(902,1927573629823041551),(903,1612345298024710199),(904,247606446115881701997610811420),(905,3350845),(906,80273610948709),(908,1085494517682217105),(912,3547457),(913,3691397142),(914,463919145969901590),(915,14647165200672710262850),(916,3318091),(917,14942313105852063088706),(918,15052993570294320398402),(919,3318099),(921,9187559539076192723097),(923,508966133601353745),(925,72846451628441024945823924),(926,3481935),(927,3514703),(929,3959676957),(932,3187027),(934,711649014735487006),(936,3383639),(937,3449175),(938,3514711),(940,1292580927314640918),(941,19109802627393729415829663466943692834),(942,1292583126337929242),(943,534855082268526168386226962446),(944,3514715),(945,3948013102772724670478),(946,247616118703174372530829410332),(947,1035908187906162790),(949,9187573052073762554025),(951,1085482420772519966),(952,134148002611279),(953,53171148235782918548197830368667328518),(954,1080944184179867760),(956,702641815480746012),(957,963870386419859479),(959,359),(960,941365585442832528),(961,3449191),(962,12765664863547799822410),(963,128107534688406),(968,1121528814205796553),(969,2973999),(970,270248416456818714),(971,3481963),(974,1044962122311057585),(977,1116972981198831736),(979,133605361377434),(980,1998909),(981,13208337187768711700553),(982,43434400538649),(984,1482931),(985,3416435),(986,3449203),(988,594280738954618910552880185402),(991,1053922586415644778),(993,1085492868750573756),(994,63172277740117775260721295),(995,1288077325875011610),(997,1441239852226134164),(998,1062974317032202355),(999,1121528812863610958),(1000,991320),(1001,1094498968694874259),(1002,101716705247376),(1003,128657559011467),(1004,420),(1005,424),(1006,2080555022),(1007,1026919683100868776),(1011,21475319837),(1016,1103515514066919603),(1022,136903291977842),(1024,1116978479696125980),(1026,810742502202212376),(1030,1058470171944542394),(1033,1053941280395296874),(1037,74962034874184199735730190),(1041,8486470661086043594866),(1045,846816880043695580120248672326),(1051,131951999713310),(1054,17),(1062,1085487920612253835),(1066,1080966175620202544),(1069,819735405792378934),(1071,837749804301860922),(1073,927821796849270862),(1074,936862535235395729),(1075,14315123807345938333762),(1077,981864992377716826),(1078,5301854234),(1079,132506923581626),(1081,6936754982421794078859),(1083,98416425255046),(1085,1090001416650145997),(1086,30238918754318),(1087,124259109585010),(1089,8080619703641938583566),(1093,842271545871089778),(1100,1103499570611110003),(1104,963872582959571002),(1107,1117027412326383731),(1111,16712040562),(1119,1121511768218574962),(1120,120410483581067),(1121,8855419042361449373723),(1124,1932092074401251350),(1128,8043753311868605218931),(1130,8043744286519219970071),(1131,1666464917665529957),(1132,1117025214175510701),(1133,517946396431958042),(1136,9187564043225643262066),(1137,9187564045425471750222),(1139,7583612942),(1143,124259244089458),(1146,1085496717980704954),(1148,8523368657784717525126),(1150,8671010166567827783815),(1151,1058473471284658290),(1152,968391028410359922),(1154,15839436914),(1157,1062978720179503218),(1160,8523377665534265466995),(1162,70730241085246973819846771),(1164,9187505489833484804210),(1165,972895730904850567),(1166,12322934004626561294410),(1167,2312442301262406305528384630046738),(1168,8744783628215493673102),(1169,2629919),(1170,270246216292581401),(1171,29922832695026112912244742),(1172,1117019161626460249),(1173,1035930179346415677),(1174,1117024659184681049),(1175,972895731106373811),(1176,1288079525166702614),(1177,86447346669393529881427990),(1178,770202407363797126),(1179,1058459725644046478),(1180,3547184),(1181,2351152),(1182,3449209),(1183,3088705),(1184,199027308986435),(1185,986405980367044723),(1186,1026940026482163865),(1187,3383599),(1188,74962256289177175332093982),(1189,193519952723999),(1190,2892063),(1191,63779392602162),(1192,3088695),(1193,8121122904),(1194,1777756),(1195,720976),(1196,75264524628595319854661746),(1197,1080950781651853342),(1198,16711876789),(1199,3481959),(1200,1058472916629209118),(1201,3221569574),(1202,129207314825423),(1203,74962330121229603585056975),(1204,972895730972352647),(1205,1026940026280878283),(1206,972895729294139506),(1207,8634058125027780444298),(1208,1026937277300465809),(1209,8412670174545636294795),(1210,3547423),(1211,1360143716006101034),(1212,8966176092744169758924),(1213,2621553),(1214,1080983767806247005),(1215,428),(1216,2482463),(1217,1080949679992578107),(1218,114363101405199),(1219,8412683683694915035271),(1220,986399381619105906),(1221,1288079525166702606),(1222,8966135548799832473746),(1223,1360145915297792014),(1224,9150548929847785488473),(1225,3375152),(1227,8043712770668483002454),(1228,118211527385238),(1229,72846267160992591470190726),(1230,216195873938554894),(1231,1288059732078305294),(1234,70730204160228680669446282),(1235,1288079526509109279),(1236,132506923630800),(1237,1040449725517127703),(1238,62126098366502),(1239,1121523864993988761),(1241,32987429388305),(1242,824242854582894678),(1243,6752269527285920596103),(1244,3514721),(1245,2892097),(1246,72846304000435343800713398),(1247,409871548636438542),(1248,16308936861),(1249,1860035030454779926),(1250,1292566082363932698),(1251,1040449725382910154),(1252,120410416455834),(1253,1085492868750647441),(1254,1085481323139809415),(1255,3481903),(1256,1396179110094872614),(1258,8966104010404878295129),(1259,1044962121573064870),(1260,3383607),(1261,136123914096138964260731154650329780404230),(1262,1445703312833036319),(1264,355814609682423830),(1265,229),(1267,3247018808627060531226),(1268,70730683825120790760251596),(1269,2547999),(1270,2028404386284037923462673126735878),(1271,56628540211214),(1272,3547439),(1273,1117010367546597430),(1274,188572150399007),(1275,3514655),(1276,8634112156672665083962),(1278,16376488141),(1279,986407080079843475),(1280,132506722107597),(1281,136905506963634),(1282,48),(1283,3383631),(1284,2892111),(1285,3416411),(1286,136905507012824),(1287,8634058125577939419334),(1288,1058470171944542347),(1289,9150670557827942711496),(1290,1777785),(1291,26390359621646),(1292,8523422700980246069390),(1293,8486470663288824971398),(1294,8633787858466026315806),(1295,120410617634973),(1297,116560246309013),(1298,73450582456316567458594962),(1299,963870386017198219),(1300,1035945575932190859),(1301,216193674915266574),(1302,851282596570955932),(1303,118211795427475),(1304,132505111175335),(1307,132505715417264),(1308,3481969),(1309,7564079388915934544008),(1310,15772237997),(1311,131955691233424),(1312,1040445877024571527),(1313,3221536782),(1314,8412692696942356586638),(1315,508966138500431886),(1316,120410416038027),(1317,120410952949907),(1318,1630427866859126826),(1319,1035947773277192231),(1320,62126098268182),(1321,5050894460773731803735194545209366),(1322,8121024600),(1323,113812742193233),(1324,32989308665882),(1326,127248408177052279909048358),(1328,264949393987766173110248816646),(1329,73450914551752541345202310),(1330,1693419988063027285),(1332,1360145915297710094),(1333,11438062316066542846002),(1334,2621629),(1335,32989308600346),(1336,1117021362931564587),(1337,1053967121804583059),(1338,8634058129426230091926),(1340,1085492868750647503),(1341,1058470170803519626),(1342,129207784136843),(1343,1058466322848465038),(1344,129207784038539),(1345,129207784546474),(1346,1080977172481056822),(1347,1657391190909968401),(1348,132506923581610),(1349,409860005374976025),(1350,8043748777478558138458),(1351,1933429),(1353,1094503367010066638),(1354,16376537323),(1355,517946396431851546),(1356,1040455772025569414),(1357,1085497266461343889),(1358,13651108582383788974135),(1359,111830102944390724457275474),(1361,1085496712611577990),(1362,113260302041103),(1363,1666395091361349714),(1364,1540213),(1365,120410617634963),(1366,1040445877024710791),(1367,1933493),(1368,11585073225236054728730),(1370,3416427),(1371,120410952908947),(1373,409871001766641678),(1375,1747458235386396716),(1376,12617969311018801094687),(1377,892989),(1378,58827899101234),(1379,136905506881705),(1380,21476769840),(1381,1630433364417462346),(1382,120410281820299),(1383,7600896314770914394139),(1384,8855274911783164182555),(1385,1504264403250921486),(1386,16711852220),(1387,16107307057),(1388,827016490278240978391219650574),(1389,1040449725315760270),(1390,8523413693780588937350),(1391,1085485721589465289),(1392,10552519508142810456086),(1393,125358889902268),(1394,968389382498336903),(1395,9187523509178924064952),(1396,1693419988130127897),(1397,193521630511183),(1398,9187577558973267247304),(1400,136905573728361),(1401,1085497268139327537),(1402,15839469781),(1403,120411087610058),(1404,202317723697256),(1405,977398780709625990),(1406,414379548189523997),(1407,193521630511121),(1408,932353984919879819),(1409,1094495120471548054),(1410,129207314784410),(1412,1058466322915647686),(1413,136905573990569),(1414,118211594494102),(1415,968361341193633816),(1416,819734300642762767),(1417,409875946682949654),(1418,1288077324264357913),(1419,50583642456090),(1420,481935743771099215),(1421,127007620407462),(1422,1099011915513651410),(1423,1053962723422486732),(1424,72845344589573134576918664),(1425,7505387856700126030729720984199195),(1426,129207314407563),(1428,1121528813870252208),(1429,396364601333694486),(1430,396360749754302486),(1431,396360199998488593),(1432,10552519497145680912406),(1433,391851652568793113),(1434,564565645462391544464620978314),(1435,1040449725517127830),(1437,114363102093451),(1438,414381199403401242),(1439,129207784661197),(1440,129207784562893),(1441,396360752975921222),(1442,391843407506694170),(1443,1657386792527921231),(1444,1085494518957400233),(1445,277330306866150144393750085666),(1446,33853944681719847509622818),(1447,8744815161659289624774),(1448,8634112154473641828406),(1449,74962256293718161576345773),(1450,517946946456313882),(1451,32438948806682),(1452,118761685926023),(1453,114363102478471),(1454,120410953392330),(1455,927841589400092687),(1456,8486466158589753508040),(1458,8670996659617572446408),(1459,16617114724944771795730637837180223498),(1460,289712427268365160154757873716),(1461,1121523315976634537),(1462,1040455771153162409),(1463,1121523315976364201),(1464,1121529913046130869),(1465,335),(1466,1040455772629557383),(1467,1121530463808970968),(1468,8966158069548157690003),(1469,136905506963666),(1471,11585037213481465954335),(1472,972895727079022663),(1473,9187573055373639614631),(1476,74961333870937287085834423),(1477,500915750973232424705161973518060919259202),(1478,1058466323049701515),(1479,1396163716932059167),(1480,837768498281513018),(1483,1040450275608510671),(1484,1121528814205984976),(1485,1914091971287842864),(1486,119861331779735),(1487,9187573047676253159636),(1488,1040450824424702118),(1489,123616539322239865447612450),(1490,1085494517279621265),(1491,66528037625944),(1492,1085497266528002136),(1493,12507189738243388162054),(1494,1085494517749620880),(1495,1040449725516931207),(1496,2080587798),(1497,3547196),(1498,75264524642109967430238414),(1499,8523368657784717566090),(1500,810742502202261534),(1501,16376094877),(1502,65289410679054060817121415),(1503,72846451628441025751138484),(1505,571997215260455925765106925736),(1506,483357),(1507,2068998919981883390543564107759622),(1508,9187559541276088565960),(1509,14698496027),(1510,1121526064889823432),(1511,5903665253401217884300),(1512,62129386946608),(1513,16175161525),(1514,64080005226082965445083276),(1515,118211594018951),(1516,8707921659766498492554),(1517,132506923434153),(1518,1666456664415027250),(1519,117112015798416),(1520,136355684122841),(1523,1085494518957547718),(1524,1085494518957662409),(1525,1080983771161509969),(1526,1121523315976626377),(1527,1040450275608436886),(1528,132506990485703),(1529,247607957051781775102520213519),(1530,1040455773166428295),(1531,176477522493471),(1534,1044962120432017577),(1535,133605830860978),(1536,133605830877365),(1537,1085497817022742734),(1538,1504253408134668358),(1539,127558852591715),(1540,1085496717980950733),(1541,9187559539074045223080),(1542,58827899101210),(1543,2891836),(1544,8892371093253520957623),(1545,8707921659766699933834),(1547,247724369865023502),(1548,129207314636939),(1549,8892371075658583056529),(1550,127008761258150),(1551,15839223963),(1552,1040450275608019079),(1553,1085496717242679497),(1554,1085487371528036553),(1555,133605830910133),(1556,842261101785858188),(1558,599233709255209296722970951818),(1559,103367400792108542938767439),(1560,1040445322906624081),(1561,111833608276130740463616023),(1562,14698102859),(1563,73450582442805770187129014),(1565,1040450275608092807),(1566,247718872306892822),(1567,1044962122311057576),(1568,16376537293),(1569,1121523315238314134),(1570,12618090908207934595091),(1571,1085496717980852429),(1572,409875950105747485),(1573,1121521666105204940),(1574,1121523315976560841),(1575,1040450275608289415),(1576,8560329705974532849870),(1578,133605360902291),(1579,1121528813870399704),(1580,75264192600716640591208649),(1581,136904768413877),(1582,15772115117),(1583,16711639221),(1584,129207314784443),(1585,63779392733266),(1586,16174653597),(1587,15772000413),(1589,1121523315305275561),(1590,1504245711217672223),(1591,1121528814138753193),(1592,65288746528717261354746001),(1593,132502963167313),(1594,244),(1595,9187523510829668040857),(1596,1094498968963309715),(1597,1999021),(1598,1288059732078313497),(1599,130306826453197),(1601,53199119357155448965939336),(1602,216193674915266577),(1603,1121529914053001416),(1605,127558852329543),(1606,9187573055373639557289),(1607,1085481323140030609),(1608,1044962122311327951),(1609,8486479672687237652682),(1610,8670996655769617293516),(1611,1089991520709894349),(1612,262471398731836522570574807046),(1613,61479228978961233119319965065135325250),(1614,1414189110893436978),(1615,193521630543951),(1616,932356186828841099),(1618,1103511116020621519),(1619,65289927066290934544212104),(1620,846849518089030855946956030024),(1621,8634058125027579117706),(1622,132506923475155),(1623,8929206035155875651785),(1624,176479200444520),(1625,1058470171206344843),(1626,113),(1627,8892389114799460065487),(1628,1040455773166624934),(1629,1044962121572728967),(1630,13208413748962376736809),(1631,1288077325875011598),(1632,132506923630673),(1635,188574365188184),(1636,1058460275534078091),(1638,1121529913046376658),(1640,9187564043225576104141),(1641,1058460275534569670),(1642,8671005660219488985293),(1643,1085496718115152076),(1644,14697455643),(1645,1121528812326559913),(1646,1630362445917470779),(1647,136354006221005),(1649,1094503917638443174),(1650,132506923376816),(1651,1094498968963555515),(1652,1044962121035997319),(1653,1089990971155439762),(1654,708176662587380121594640662619),(1655,13758980284),(1656,1896078671618916402),(1657,936862535235281031),(1658,74962256293718162583183510),(1659,136355684163789),(1660,1121523315305160857),(1661,932356186828923019),(1662,1414162721406165018),(1663,684626314170916880),(1664,9596821526),(1665,1067478470241165512),(1666,1121530463137489065),(1667,8121098328),(1668,936862535436583047),(1669,12618090910408166268950),(1670,5903674262249538740366),(1671,409875948562153501),(1672,136903694672053),(1673,517964540790104090),(1674,92487031332919954129707026),(1675,1121528812930728141),(1676,111611974123661),(1677,986372986695770134),(1678,614091710584585833374241325254),(1679,116009685147786),(1680,972895730905047175),(1681,6973711533054328791094),(1682,2028461339989100619057313886584838),(1683,753752),(1684,6715331001493094449206),(1685,1396179110363324454),(1686,9150404803113427607606),(1687,1094503917571096749),(1688,129206643695786),(1689,8412692694743064821902),(1690,129207784399021),(1691,8412683685340961161351),(1692,8043600130098720235574),(1693,123615100291544634567647238),(1694,1747451634491203618),(1695,1639371844329545772),(1696,599232500292500697545736077446),(1697,21475319861),(1698,132504909906065),(1699,1819509228529131554),(1700,842272646859301011),(1701,9150675064174335721653),(1702,133605831155925),(1703,16376496189),(1704,1094503917571219669),(1705,8412692695292820635663),(1706,981904030141407378),(1707,262466865186225991416331493382),(1708,71032804595050357109686326),(1709,14698496147),(1710,16376045725),(1711,131955220938833),(1712,71032730812578762820239498),(1713,842261101785850003),(1714,70427603630808318149271692),(1715,1450157),(1716,7637771781922016583734),(1717,1117012564556595289),(1718,601707171482019217629267410998),(1719,1121529913046163637),(1721,1080950781651591198),(1722,1103514964244193426),(1723,69823878784447326914666650),(1724,968388282986668167),(1726,238051180077078),(1727,120410080403595),(1728,981886983817895994),(1729,132506923630768),(1730,827014676003959742973000204302),(1732,136905507045564),(1733,8120885328),(1734,435806883542358030672054009992),(1735,1040457423172321486),(1736,129207314391179),(1737,1035927979517337616),(1738,59822521210098784730603259450071048264),(1739,932325396946477086),(1741,1085494518957547689),(1742,8892141388778314014750),(1743,1094503917571219657),(1744,9187564045975429071030),(1745,16174776493),(1746,1062978719843827884),(1747,8080619762471717273746),(1748,131955220398129),(1749,1103507266723184821),(1750,13208386729564038815782),(1751,119311374590104),(1753,1121528814205788361),(1754,3506207),(1755,129207314800794),(1756,8486430102296889712670),(1757,73148535450834849361936523),(1758,136905507012792),(1759,720662262378037309),(1760,188030850195478),(1761,1085481323139948679),(1762,8892168412026620747834),(1763,1116991675178483832),(1764,8671005660219421343883),(1765,13355924648408021327914),(1766,9150688575523980214422),(1767,128103306305670),(1768,1080950781652107279),(1769,124806650757288),(1770,1026919682631073959),(1771,1693419988130340967),(1772,1099011914909573335),(1773,1094495120471548039),(1775,1012654900665982928595003260938),(1776,120410080764061),(1778,927827290380279867),(1779,73450656238788712510881960),(1781,8892123369431062618246),(1782,1396179110363324438),(1783,1121521114201645228),(1785,1026919682631098536),(1786,927840490828922958),(1787,1035941176207327271),(1788,15201202598604196995097),(1789,10552519497145680912398),(1790,9187564043226314096808),(1791,8486484121854260568154),(1792,75264524642103368145567896),(1793,1053944579600334891),(1795,8043483057952845250653),(1796,9150620967646654177296),(1798,7896044219949998620695),(1799,8486186851288941322263),(1800,481935191867383825),(1801,1035926881885814886),(1802,113813212414094),(1803,1117019163639873575),(1804,1085495067438088337),(1805,1094495120404390089),(1806,12322888959833657655327),(1807,1396163716931960863),(1808,8966135551550423122054),(1809,21475762236),(1810,1094492921246458006),(1811,968367938397724810),(1812,2080555025),(1813,11142315362309506523184),(1814,91282533493061179851276302),(1815,131953811923116),(1816,203417369329699),(1818,8043618185727237677083),(1819,15052948530999511834634),(1820,515036254908655010448426500232),(1821,413),(1822,321),(1824,193522167414871),(1825,114363102445583),(1826,133605361148051),(1827,1040445877024596103),(1828,1914089222441812010),(1829,129207314800787),(1830,8523413693231168536719),(1831,1040450275608486038),(1832,1058466322915647623),(1833,1022419930287661190),(1834,117570471193471488694116358),(1835,193522167373904),(1836,129206509478058),(1837,1085496716705767594),(1838,120410953392282),(1839,1085496717511073962),(1840,8966135553199758000274),(1841,9187564041576308662476),(1842,117570471175457090184601610),(1843,247606446115877198397983440924),(1844,1085496718316142761),(1845,133605361377482),(1846,616563963442885807079053992070),(1847,60),(1848,491568),(1850,1558295504352665629),(1851,416),(1852,11584825526706189361181),(1854,170434436194342),(1855,1121528813870096557),(1856,1085481323139833991),(1857,1121529913650503862),(1858,47834058006550),(1859,72845455256526777952116878),(1860,1117024663345430617),(1861,5050924178894741255621054102651078),(1862,1121528812259319953),(1863,1933360),(1864,936862535235387531),(1865,100954161428869262558674958),(1866,1085497268340801722),(1867,1094503917570941109),(1868,1085497268072161425),(1869,6715299469140554866704),(1870,157235464626198),(1871,1117010367815032890),(1872,136903694655641),(1873,8486213926214093299735),(1875,8892357563211104788625),(1876,50033617788953),(1877,716158662347989131),(1878,2891889),(1879,1080966171324964922),(1880,101717040750726),(1881,15052993575241854238749),(1882,16174915772),(1883,1080990366620844071),(1884,414381199336103967),(1885,3547325),(1886,11142108172536653242382),(1887,1121528813870317752),(1888,963857191877664907),(1889,391843407372533791),(1890,6107537434),(1891,2028471242300489109506482273075206),(1892,614091105273031192835504939157),(1893,9187573048775630291116),(1894,7563885732483294199953),(1895,779210707002671249),(1896,55616380669045303061651592),(1898,815239504021635225),(1899,8080601732130087682126),(1900,1085494517749383337),(1902,289708194589033360018655952924),(1903,118477903405421912725274630),(1904,1121529913650028701),(1905,62871780292669494613074056),(1906,564549020739889268130908872841),(1907,8634098644228005576842),(1908,206716307046487),(1909,13208332681419566997542),(1910,16175161532),(1912,1121530463137374361),(1913,103915124400186),(1914,1080962878159519856),(1915,111829881506892948957519927),(1916,270242368001851406),(1917,189),(1918,9187573048773214306472),(1919,9187564045424129581225),(1920,1121528813870252237),(1921,12765628834200420605963),(1922,8043708259925788049435),(1923,856725236208822013031818412063),(1924,13208386729564038815799),(1925,10552519497144875606038),(1926,113648177709826069249294394),(1927,1080992565912535083),(1928,927843788423381007),(1929,282282671486287056044932120607),(1930,1121524965713928361),(1931,7584022607),(1932,981883686357368922),(1933,8855473096552094556231),(1934,1117005967486820430),(1936,1116994972370542650),(1937,8670987648569691291786),(1938,124807254859944),(1939,5903665253400882323595),(1940,8671005666816961405067),(1941,134155653832872),(1942,8412683688093565460615),(1943,596757829619378413292138127536),(1944,1121528813870317781),(1945,15052993573043099418649),(1946,1117012018358452376),(1947,1022435325195247754),(1948,86447051521488347440865294),(1949,1058459725174284427),(1950,574473094970082798742581854344),(1951,74961333870937287085711431),(1952,1094498968694907027),(1953,69823878815974173909311670),(1954,12013895848),(1955,9187573048776301379752),(1956,8670987639219748421766),(1957,65289853522526062416937096),(1958,1080981568514555993),(1959,1080972771884908625),(1960,896339318646771018263444283420),(1961,166033839439910),(1962,16376103021),(1963,1121528813870227632),(1964,68916852360328629752225946),(1965,113648177664750485859344414),(1966,936862535235281035),(1968,515036255462066339858967806088),(1969,226506979254320),(1970,1504246261309030431),(1971,193520154042445),(1972,1117024662808625240),(1973,1288061931101593614),(1975,27649572944),(1976,396360749754302478),(1977,72543149947084027598200858),(1978,8523382168583599734931),(1979,16712097965),(1980,9150675064176684859609),(1981,1121528813870252205),(1983,287),(1984,9150666050928169386062),(1986,1080977170870697999),(1987,1099011914439549075),(1989,12618036865563303231567),(1990,58827831918618),(1991,846853145309220564801958363154),(1992,15827824379233628250182),(1993,12765664862997775466522),(1994,1085462078800461854),(1996,1292580925502439455),(1997,119856431841329),(1998,1085496716705767622),(2000,56631426072614),(2001,75264635367604908268863694),(2002,124801482539046),(2003,1121531011752681618),(2004,1121528813870317737),(2005,1058470170803470504),(2006,177),(2007,103372308125965243355119638),(2008,157232243359761),(2009,353),(2010,136903694917801),(2011,8486322015906839584791),(2012,846820506821127387566534443087),(2013,1080966170586767418),(2014,1094503916765905111),(2015,65287861012938631364616327),(2016,136905506381971),(2017,29060104336),(2018,9150296712869919252510),(2019,8523368657784785199302),(2020,1010265461218737063579445616669),(2021,9150310227519171952656),(2022,463914196288331787),(2023,1932087675817869326),(2024,14905446625006609326090),(2025,1094495120403849351),(2026,343),(2027,32437673631758),(2028,8966104026352763650192),(2029,1080992567725285580),(2030,12765556771658043711519),(2031,104576326557677776622018591),(2032,3547153),(2033,1966224),(2034,8670987641972487307402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f824cac639195d 0x18e467b49a18c72 0x26c668e802a9347 0x15624e9cd4d0055) (w 0x354401545598c72 0x2796673802a93bf 0xaa4fdcc550055 0x35bc0154a21944a)) (q (w 0x4c6098802a944b 0xaa519cd6d0055 0x280c0154a359b3e 0x296e6ed802a9407) (w 0xaa52fcdd90055 0x2ffc0154a679b12 0x2a466de802a94ef 0xaa4c6c98d0055))) (q (q (w 0x1e9c0154aa19c36 0x2ace613802a8f4f 0xaa55cce970055 0x2dc40154abd9802) (w 0x2c1e730802a95df 0xaa593ce830055 0x34bc0154b399c8a 0x259e31c896696c7)) (q (w 0xaa5b8c6391b99 0x18e46a54b1d963a 0x175e2eb802a96fb 0xaa5c1cb830055) (w 0x31e401547d38fa6 0x1c06380802a970b 0x1b5a43dc63910f5 0x18e434e46d78c72)))) (q (q (q (w 0x2e1e31c8d408d3b 0xaa28ac6390a29 0x30dc01546cb8d96 0x2a4e549802a9727) (w 0xaa5cace6b0055 0x1bf40154bc19dc2 0x297652e802a8dfb 0x30b25f0cc8d0055)) (q (w 0x18e43384be38c72 0x2f966f3802a8ce3 0xaa5cfcb9f0055 0x28340154b7b96f6) (w 0x2fe6643802a941b 0xaa0acc1590055 0x1fc40154bfb99c6 0x2ffe31c8c968fe3))) (q (q (w 0x33aa332c6650055 0x162c0154c018c72 0x305631c8dba8b17 0xaa613c6391ae9) (w 0x33340154b7996f2 0x30b67bb802a9857 0xaa61bcfc10055 0x3b2c0154c399dfa)) (q (w 0x31567de802a98a7 0xaa4e0c9c10055 0x2b1c0154c699e8e 0x27564ea802a958f) (w 0xaa63ccf410055 0x3c0154c819f0e 0x19a6334802a801f 0xaa361c6c30055))))) (q (q (q (q (w 0x1a0c01546b98d72 0x25e64bc802a8d07 0x235a23cc4790055 0x1a0401548d78c72) (w 0x1b8e371802a8d03 0xaa643ce210055 0x38940154b039606 0x32367ec802a9913)) (q (w 0xaa16ec63905b9 0x18e47bc42d385a6 0x325e7e9802a8c73 0xaa531ca630055) (w 0x1dac015430d861a 0xae192802a8ed7 0x6ea192c9831159 0x4a44d7498383c6))) (q (q (w 0xc8c39985170253 0x32be2b78dca9947 0x1a5c34a860d1b55 0x15bc72442118422) (w 0x232c4668cc38fb6 0x9146ff85e4998b 0x23c2665c7db0f2e 0x9144514ccd89f6)) (q (w 0xb344544ccf913e 0x287466e4ce19156 0x253a671c84f10a2 0x1adc15d8c9d05d6) (w 0x6a40df4c9d85c2 0x39d441c41a981a2 0x302e1048c0a99cf 0x22ac4548f091109)))) (q (q (q (w 0x6c623281b099d7 0x349a14bc613052d 0x117c5a14cf79b02 0x22b478b889e9a3b) (w 0x350630888969a5f 0x22226a5c2c11f19 0x225c271844f1e2e 0x1834219842f18fe)) (q (w 0x224462584f50d2e 0x183410c88969a9b 0x2bcc44b4d5186a6 0x255c10c8e7108b2) (w 0xd4c6a886910cfe 0x224462584f51a9a 0x35362a48d2695e7 0x209427a8af3111a))) (q (q (w 0x285650a889a9aa3 0xe3c79a4d519aa2 0x2bde57b89429adb 0x35be58f84c51229) (w 0x31343c88b511595 0x22444a1839b07e2 0x1e462ba889517fe 0x1e44565cefb15a9)) (q (w 0x2ffc64a87db0f2e 0x36523c8cd511122 0x1e0c5cc889316a2 0x223c6b787d910f6) (w 0x19cc44b8d51007a 0x345c66b4d719112 0x1cac3c68d709aeb 0x223c3c8888908ba)))))) (q (q (q (q (q (w 0x35d42a5854d110e 0x15ac22c8897142a 0x20942a4888d09ea 0x186c747454d9122) (w 0x2d441f885e30bf2 0x2f241c88c4d1286 0x22545ff86171122 0x186e3ed87970aea)) (q (w 0x325430d8d071135 0x1534575888917fe 0x354427a88910ad6 0x3ecc4128549111a) (w 0xe5420589428a9b 0x15362a689548c37 0x3ca3c6cfd51a15 0x3541cd86711aba))) (q (q (w 0x22440df81bd0862 0xd9c262854d0326 0x1e462a68de1143e 0x251429f84311851) (w 0x1e442a681931122 0x13146b184ae8863 0x10c43c8854d143e 0x1e460278f928863)) (q (w 0x16ac34f817b0396 0x43c4ab8d27079e 0x1d844fb878d0212 0x1d54415895592fe) (w 0x2164447803d12fe 0x223441f84f5110e 0x35a40ab80b6942b 0x1fa403a80d10386)))) (q (q (q (w 0x225c5758aff1112 0x349c22c8d231346 0x145c4bf89b912ae 0x13d44488a15128a) (w 0x2f52068c88d0a9a 0xe546b6807518be 0x19c46ae415786ce 0x2ec407b85248ce3)) (q (w 0x300433881bd02ce 0x10c429083671a92 0x15340ab88910736 0xd9c34a84cb114e) (w 0x55c62546718a9a 0xf42a688910ce2 0x10c444688071d52 0x317c21b8bd482af))) (q (q (w 0xd9c625850f0d2e 0xbf41068078886f 0x10dc6b68695114e 0x1534448836702ae) (w 0x22344038ea9007a 0x20fc21880d10862 0x1f0433e889a80f3 0x2812068ce3b09ea)) (q (w 0x39bc39683571746 0x254c0abc6590cb6 0x349c21380d107ae 0x226c71d876d1296) (w 0x13d44438859111e 0x1e603c8885107e 0x116478b8633112d 0x11ea068c4f512ae))))) (q (q (q (q (w 0x10b458f8c5519ae 0xbf65ca8aa1094a 0x76c05b806d0231 0x34a45e7885a8863) (w 0x2be05780950132 0x1d544498c8b09bd 0xf44f9897f0e4a 0x544123823d0d1a)) (q (w 0xabc71780f70246 0x272c0578ecf03b6 0x224407789711112 0x359c717816282a3) (w 0x61c0da811915c6 0x224407789cb02a2 0x148c121815a82a3 0x3aac1b4836b0232))) (q (q (w 0x2bc05a81510386 0x6dc5718fbe816b 0x4640ed8d290366 0x224405780b500da) (w 0x1a54121832a815f 0x6dc08c8fbf02b6 0x10c40368d290366 0x2d605780bd016e)) (q (w 0x224c22f829f0a09 0x226c01e85af112e 0x1d44a28afb0c6a 0x90c193823f0496) (w 0x3b4429181bb02ba 0x216c7678ed501ce 0x26444481191a52 0x2d403e809d012a)))) (q (q (q (w 0x148a04ac891015e 0x1046948ecf1daa 0xb62020c095006e 0x2be3d886950686) (w 0x183c05aca6d0d2d 0x37f208cc2e10e42 0x2fc45f34151840e 0x22c4715890c8367)) (q (w 0x22c44508cf6836f 0x91e67388f0840f 0x92e4148bc5113d 0xde216cc2990e15) (w 0x20fa195c679127e 0x10c6442888d0dba 0x2fe1548073017d 0x2e8221bc4fb174d))) (q (q (w 0x1c14170447b87ba 0x1c2e6588e228ce3 0x1b2e51086cb0f4d 0x1b2c35d87f114bd) (w 0x290422c8b2c8f63 0x14f40b38577163e 0x2d0c22f8d588fe3 0xf1444485790816)) (q (w 0x22442798ae5073a 0x2e541f887b1094a 0x3562450ca5b09ea 0x1044205888915d6) (w 0x296c27a8b951122 0x20fc0e486cf0eda 0x59c45080f70266 0x225a453c4a50a7a))))))) (q (q (q (q (q (q (w 0x35b44448b9915d6 0x15e43f88a4118fe 0x1db45968459114e 0x4cc41f81c90d9e) (w 0x13d445080f7024e 0x59c3d88c9714b6 0x225a3f8c4a50a7a 0xf242cf862d1a3a)) (q (w 0xe6c63f84051112 0xf7427a84cb12d6 0x13cc5818651073a 0x1fc442d80d701ba) (w 0x2e5429e83f100ca 0x18b63d884a51122 0x180c48281b30735 0x22ba0d9c5771812))) (q (q (w 0x13d41fa47b18c06 0x30bc24287648fe3 0x221c44788931f72 0x225c66b8575176a) (w 0x13d421d845f08ba 0x1464213854d0356 0x22864488c4b007a 0x2ca42e385750f39)) (q (w 0x229e3f8889119ae 0x24fe2ba8c4d1791 0x50441f839d10c9 0x25ae64a888d1d52) (w 0x225c23487e9127e 0x312c01e87f1114e 0x22244488519100e 0x255c3ec87531142)))) (q (q (q (w 0x25aa453c4f51a4e 0x201c625803d0fe2 0x228444488910a32 0x349c4ab87d90ea6) (w 0x149c35e493f89ea 0x1304631496b9122 0x122c27f4485890a 0x2d4424287650e56)) (q (w 0x119423487e9127e 0x15340d58887111e 0x13d44ab8d27084e 0xf433987d90f6a) (w 0x13fe45388911896 0x1d943d5c3d70f55 0x335c4b58b51090a 0x229c44984ff112e))) (q (q (w 0x312c01e88a11112 0x6ac4488887111e 0x349c21387f10a9a 0x1e0c3a984f512ae) (w 0x122c65444858fb2 0x13fc7a1803c89ff 0xe542c788911112 0x18345cc89a28fe3)) (q (w 0x1b843f8845f112e 0x15d4443888f0b56 0x255c22c87d90ea6 0x268a3f8c4f51a4e) (w 0x255c22c88a19a2e 0x229e27a8f17112e 0x12d41cd8be91add 0x10ec2ba88a70eca))))) (q (q (q (q (w 0x22344488887111e 0x349c213854d0356 0x13d44ab8f17112e 0xf5c0ab8edc927f) (w 0x29544a9823b04e6 0x1c5c44d837d06f2 0x38ec4ab84850a8e 0x223c27a888d1a4e)) (q (w 0x15340d5888710b2 0x29541eb876482af 0x6ac443888f14ca 0x109c3ec893d0a9a) (w 0x226c27a8d2712ae 0x55e24281570a4e 0x1a5c43d83711429 0x12160ab854d06ce))) (q (q (w 0x190452c82eb0cbd 0x262a0bfc2c502fe 0x5fc089869f010e 0x1cac43387bb0d7e) (w 0x5042a2801f079e 0x255c693878d0916 0x27dc3ec87b50ea6 0x229c444411392fe)) (q (w 0x2214089888d17fe 0x147c3398145090a 0x223c27a803d19be 0xe541c7888710b2) (w 0x2222089c157083e 0x2d442b7893f0b12 0x149c0ab8395112a 0x18f42b68b3f0ada)))) (q (q (q (w 0x223c3b284c10972 0x153420f81ab110e 0x349c089852702ae 0x5163ec87b509ea) (w 0x51423288a1112d 0x55c27a895708b2 0x5fe0b38f70828b 0x15340f1804100f1)) (q (w 0x225a020c1571ada 0x1043f484691346 0x1e60ab84f512ae 0x15143da85291935) (w 0x349c3ec82e908ce 0x221c4478b5112ae 0x28246c24467912a 0x222423080850ad6))) (q (q (w 0x380c233858f0b12 0x3bfc44b44678aea 0x26e42b58aff08b2 0xd4c14e837b0e3e) (w 0x319c55786970a46 0x107c1ca84670c12 0xaac06844678ce6 0x183434b83690a46)) (q (w 0x153422f889718ca 0xda429140d182ae 0x319430686971d1a 0x1fc45a882e8890b) (w 0xfc420388951c06 0x380c661458982ae 0x224c2fc8609112a 0x11942c489c70872)))))) (q (q (q (q (q (w 0x3444448485112e 0x119c3f4807508b2 0x514446807909ea 0x255c0ab854d0226) (w 0x14a42f1407989ea 0x349c73b8ab518c6 0x17e432b8af3111a 0x22244e38b51112a)) (q (w 0x1f0c44b8bbb1e2e 0x13d4448838f072a 0x1824219842f0226 0x153403c83670d2e) (w 0x1043f440d182ae 0x225c068895708d2 0x13d403c83670f86 0xe541c7854d1122))) (q (q (w 0xbc416d404182ae 0x3463da87d880f3 0x56c0b180f10a39 0x44e2c38d8e81e3) (w 0x1bc20a2ca0b1ced 0x32a0abc723196a 0x37bc5e140cb9f52 0x44e0898321063a)) (q (w 0x1ad20adc29f12ed 0x4dc34e41b18362 0xc7619189ae85b7 0x119e23482a70c45) (w 0x3f12234c83d0fc5 0x12163a68121004a 0x3d7423a839912e1 0x137427084f5073a)))) (q (q (q (w 0x211c24087d90ea6 0xacc42b846913c6 0x1536090812501ee 0x12142c3cfd509b9) (w 0x120407b854d1d82 0x161a2a6c84701b6 0x1b8c423885709f6 0x3dc6aa84b30b0f)) (q (w 0x13722c4c0db0902 0x33a442b85b3198e 0x3b0409d8485004a 0x211c06d848101ee) (w 0x365c23444858a9a 0x1d4c270839d08ae 0x3dc2c484130fb2 0x48442380db0902))) (q (q (w 0xc4c60a4121890a 0x215a189c09715da 0xc4c23440a7814e 0x131c09a8853014e) (w 0x34843a683910936 0x29e09084e501b6 0x139c23484751eb9 0x4842728d210e9a)) (q (w 0x3d72053c0a701b6 0x25cc18a413592e2 0x214a189c9e307da 0x29c18983ed996a) (w 0x36c2728d210e9a 0x1142053c12109ce 0x3402090c09712e2 0x114622b80a701ee))))) (q (q (q (q (w 0x3c2c242c17d0eb9 0xdbc2a6c7f30fd6 0x38a41f880110826 0x2c6c34045898902) (w 0x1142311c58f182a 0x29c2728d210b12 0x24c22c4c0f701b6 0x32d44564485890a)) (q (w 0x25c423a8fda8cbf 0x162404b84550d3b 0x278c22884150812 0x1eee72187dc8ebb) (w 0x1214435849912e2 0x16243ae836f10be 0x1394690845107e2 0x29c06d848101ee))) (q (q (w 0x1d4c7d7445193c6 0xdbc242c1710fb2 0x120407b813b004a 0x1a2a09dc45101b6) (w 0x11cc4c884c70bb6 0x115426e897108ea 0x20f403e87530022 0x80424087dd0fb2)) (q (w 0x11ce4f182050406 0x11cc3ee84c51aa5 0x3dc09d8125136a 0x278c22880a701b6) (w 0x9424084848277 0x11ce2d881fb06de 0x15d458d849f0735 0x16c453f82311c2a)))) (q (q (q (w 0x11ca242c9e30052 0x4ec2d881fb024a 0x347c22880db01ee 0x16c03281ba8277) (w 0x20b412d8cfc88e7 0x282c29a88eb1146 0x2cc431286d10e12 0xd4c4d9854c8b13)) (q (w 0x162423981c103c6 0xfc420a805b00ca 0x29c760848101ee 0x4ec1b784ad0992) (w 0x3c2a228c0db08a2 0x1144650854d9efe 0x29c09d80f706de 0x4864f18120814f))) (q (q (w 0x29c2098cfb0a7d 0x23244bf40a78276 0x11460f18f268277 0x120409d836f02e1) (w 0x2b5c1bd4589873a 0x139c07b85888bb7 0xfdc23f40a7814e 0x4f428c82310876)) (q (w 0x50c01880291c2a 0x36c2578391014e 0x11d45e4447f93c6 0x29fc257839108fe) (w 0xc40148e150462 0x278c05380db0286 0x6b60d6876488ff 0x4f428c847f0dc5)))))))) (q (q (q (q (q (q (q (w 0x50c01480311c2a 0x4f64f180a701b6 0x13dc7b181ad1ce1 0x1ffc4818553054e) (w 0x13746e08e8909f6 0x20dc3aa89b91762 0xf3401e897f1c76 0x3dc24f839b14f2)) (q (w 0x8c470a85270902 0x36c0a180290062 0x4f64f1813d014e 0x4f42578efb039d) (w 0xa401884570a6e 0x1a7405380db0286 0xc41188e1514fe 0x29c06d81430052))) (q (q (w 0xa84642413d93c6 0xa8607b8586835b 0x11fe27d89f509b9 0x5dc44089031a49) (w 0x14d427d854702f6 0x1d8426e8dc10a5e 0x4c07b897f0eaa 0xc422b83f10542)) (q (w 0x29c0a1803d0052 0x355425986e30902 0x23c2297c0db027a 0x3dc371852f08fe) (w 0x12cc11884590542 0x50c01e813d1aaa 0x4f624080a701b6 0xfbc5448c390bb1)))) (q (q (q (w 0x80c102839b0086 0x4e40fb820103f6 0x3cb42448f5d19a6 0x139405380db12e2) (w 0x278c09e849b09ce 0x17642258f3c8287 0x7ec55185f71506 0xa864f181f70402)) (q (w 0x1fcc4768a4f0359 0x2e6c75b41ad9092 0x1f40e68a2b0daa 0x87c2da86f287df) (w 0x20fc427885310ae 0x17e456b807d07de 0x17c22785f508b2 0x126c15084150626))) (q (q (w 0xfbe2bb8a988543 0x10541f38d030be9 0x278c05186ff126a 0x126c06d80f70542) (w 0x139c09383ef0286 0xa86053813d09ca 0x10cc1cd83e51419 0x1bfc49a84150bea)) (q (w 0xa844f1849b0146 0x49c0a184e709ca 0x59c39b42a1827a 0x17e436c885f06a2) (w 0x1dd42f9864f0d1e 0x7ec43b886b0022 0x105453c874d03ee 0x49c150845708aa))))) (q (q (q (q (w 0x126c27380db01ee 0xa864f18143027a 0x25243dc86d90359 0x93c69a8008835b) (w 0x6b455982b1065a 0x1a4a1f7c9e30c6e 0xac4196824f1e4a 0xfbc0d686450bd6)) (q (w 0x8c0a180f7141a 0x29e422b802f0ac2 0xa470a839b07ca 0x4e44b4849b09ce) (w 0x139406d80a70542 0x28fa011c9e3027a 0x29c09c8969152a 0x8c46880db184e))) (q (q (w 0x50e09e84e509ce 0x49c54a8a3f0dfd 0x234406d8c270286 0x4f427284e70046) (w 0x1f452b861e8287 0x1f742fc85b50f4a 0x1dd42f987a31c76 0x384c0fd8a950732)) (q (w 0x804101820511f2 0x3dc0938e270e9a 0x8c46880db184e 0x6b609e84e509ce) (w 0x32e4127c5eb0d21 0x32d449642a18732 0x11d422b82a112ae 0x4e46bc802908b2)))) (q (q (q (w 0x36c61380a7035a 0x1394273802311a2 0x8e68f8143027a 0x8a0d6c7610a69) (w 0x4f427381431e76 0x29fc2088d7e8047 0x7dc0fd85f68287 0x29fc20880290286)) (q (w 0x4f427380db0046 0xa40e6874c8047 0x50e06d80f700fa 0x139c4bf89f708ae) (w 0x16cc52942a1827a 0x2f442b7821f10ae 0x256c6b9884f150e 0x20fc42887e310a6))) (q (q (w 0xcb66be82e08563 0x1f721f2ce290fed 0xf961f2832d1622 0x75471d87a50562) (w 0xc5415080050242 0x1394053848101ee 0x12942ba849909ce 0x4864f18023027a)) (q (w 0x347c65c80f707c9 0x8c2ba81210826 0xa8609e84a5014e 0x25fc4fb814308a9) (w 0x126427382a112e2 0x278c09e81210826 0x318c32b86148287 0x213c0148a1d139a)))))) (q (q (q (q (q (w 0x347c65c81430e9a 0x48420284130736 0x120425284990aea 0x278c011813d01b6) (w 0xb8438285ee8243 0x50e053883f109e 0x347c5db8b1b07d1 0x139c2728fc70b1e)) (q (w 0xb8438283068543 0xc5631182150563 0xd421f7c2151485 0x133c2d7443386a6) (w 0xc5403e8d7307de 0x29e44b888530542 0x29c41f80f70936 0x139c2728fc708b2))) (q (q (w 0xa864f1813d0286 0x15d44ca8bc912cd 0x1a4218ac9e3072a 0x15d42d383150c4e) (w 0x3f1c15088d1184e 0x139c27280db0286 0x50e0908023027a 0x2c0202ac05508ad)) (q (w 0xb0467842a180ba 0x1d9c42f856f0fb2 0x309c63a43158f7e 0xc1a1f7c12101b6) (w 0x112e58880811b26 0x2b6c02d83670381 0x1f74382807d0896 0x63c228818f05c2)))) (q (q (q (w 0x4e409e814301ee 0x112e06d80a7000a 0x59209ac9e30269 0x1a0431183e71d62) (w 0xf9e7e3858f000a 0x2b5c77c864b0865 0xf9c03e805f03aa 0x126c189800503ce)) (q (w 0x112c09a83e50542 0x126c0a184e501ee 0x4e409e84e707de 0x17e06d80a7000a) (w 0xac11682ef0b5d 0x4d410483e51f8e 0x126c189800501ea 0x1c468c805481eb))) (q (q (w 0x1560c78367037e 0x3d402a89711dc5 0x3dc02f814b029a 0x126c0a184e709ca) (w 0x1409c813d07de 0x1564f180db014e 0x1eea02fc66115d9 0x25c42a6407181ee)) (q (w 0x15403889e30936 0xfbc0a1812101ee 0x32aa02ac13d09ce 0x139c07b87dd00fa) (w 0x1540a180230242 0x2a6418a4023827a 0x1c63a88f6e80ab 0x33fc2b589c30ed9))))) (q (q (q (q (w 0x29e240845908ea 0x1c207ac3730045 0xc5c11884dd08b2 0x120407b803d027e) (w 0x2002038c0f501b6 0xd4c6b585490382 0x1db41bc856b0ad2 0x19402d8e3b0e2e)) (q (w 0x11b42648499083a 0x16e4f1845914f2 0x2194030883d0021 0x4cc06d805b08aa) (w 0x46011807109ce 0x4421d84e507ed 0x8c441e80a68023 0x3dc008803d027e))) (q (q (w 0x12b2008c0f501b6 0x4420880db195a 0x16c0998aa280b7 0x8c06d8011082a) (w 0x1d9c10f8a508023 0x3dc3ba88f910b6 0x8c09980f501b6 0x25ec75b405b89ca)) (q (w 0x32d444b40619cfa 0x1f643588061014f 0x18607a8e3b0e2e 0x15d424d86191fc5) (w 0x4cc07a806103aa 0x105420489e30046 0x269202dc01100b6 0x8c050802f090a)))) (q (q (q (w 0x3d409f8a270062 0x12ba030c05b01b6 0x34ca090c6e30732 0x1c4090813593c6) (w 0x4fc01880230142 0x16c008806101b6 0x1014256401181ea 0x1b8c0384061872a)) (q (w 0x4420881350966 0x16c09f80a10062 0x4607a802301b6 0x2f92018c2471161) (w 0x12cc1018201040a 0x47c06d8411082a 0x278c01180110246 0x137427d803080b7))) (q (q (w 0x1b8c4bf87550ec2 0x13241b881d108e6 0x2e7425984ad083a 0x3d401e848101ee) (w 0x8c008812300c2 0x193a018c05b01b6 0x7ec42d837100aa 0x4ec4c8839d1f4e)) (q (w 0x80443b82051a36 0xc420985370406 0x48c08f803d00b6 0x36c24080f70022) (w 0x4ea008c0f50046 0xf41ce848101ee 0x1bba018c0f509ce 0x76422b405584b6))))))) (q (q (q (q (q (q (w 0x4601180110062 0x1cea011c5d3135d 0xe6a018cc4713c6 0x278c4cd405b93c6) (w 0x1c64f1894480c3 0x2cd207ac9e3130d 0x278c006411f93c6 0x264f18008801b)) (q (w 0x312a090c9e31799 0x278c5e4413593c6 0x4fe4f18cd6827b 0x25620a1c9e31231) (w 0x278c28c414b93c6 0x63e4f189b0829b 0x28620e0c9e31a6d 0x278c3ef420193c6))) (q (q (w 0x4c64f181308407 0x35da116c9e31489 0x278c53c423193c6 0xa864f18ae2848f) (w 0x552177c9e31be5 0x278c2d6415593c6 0xc564f183a68627 0x3a9a1cdc9e31eb1)) (q (w 0x278c37e43a793c6 0xf9e4f189ca87cb 0x2f921f7c9e31cd9 0x278c745440593c6) (w 0x10ce4f186bc8813 0x25c20acc9e302b1 0x278c0c1444b93c6 0x11464f18cb68307)))) (q (q (q (w 0x2d92239c9e311c5 0x278c796447f93c6 0x12264f18dd4890b 0x3d0a256c9e315cd) (w 0x278c73144b393c6 0x13964f18920899f 0x314a273c9e31871 0x278c634451993c6)) (q (w 0x15364f187c28a5f 0x10a223ec9e308f9 0x278c007442993c6 0x154e4f18bbe801f) (w 0xe5a2c3c9e312f1 0x278c1b1439793c6 0x34e4f180d286c7 0x18e22c4c9e31929))) (q (q (w 0x278c18645ad93c6 0x174e4f18618861b 0xbf22ecc9e31dc9 0x278c0d942fd93c6) (w 0x41608283068367 0x12dc0668bab092d 0x23c1d287250276 0x3363ee8bb1009a)) (q (w 0x213a24bc4810ff9 0xe742c985b30b5e 0x4140558a55042a 0x1d5417087051006) (w 0x19cc4238fc512fe 0x12de5b98c6c8157 0xa743f68a9b1166 0x17e41c0837f0526))))) (q (q (q (q (w 0x250465a8a05117a 0xba20a7c5e1029e 0x22741c2838104b6 0x2e5c0088e4e8b27) (w 0x17de1b888428bdf 0x17ba0a7c14f1085 0x187e6688619826a 0x53e2c98371029d)) (q (w 0x161a2c9c6b306f1 0x2a72311c577188e 0x3f72313c383070a 0x189a31cc3830702) (w 0xdfc25b40d181a2 0x44409d43818702 0x4fa1c1c38306fe 0x22d41df85ef1f3a))) (q (q (w 0xe0e0a788bb0706 0xe0c1c0c3811165 0x15dc74a43838bee 0x180c0a788bb0706) (w 0x268225bc14f1176 0x17bc301813f19a2 0x34606884b68bef 0x34606883831139)) (q (w 0x16a1c1c21f1f41 0xe0c45c44b78cc6 0x3461c2837f01a2 0x2bc21bfc14d0651) (w 0x32d445e43838cc2 0x1582068c0d1070b 0x15dc40646278452 0x17bc4e984b28d03)))) (q (q (q (w 0x12944b244b38aee 0x5160a286388d17 0x30aa31cc42f00b5 0x15e45bd468f893e) (w 0x3441b988868d3b 0x1bce1b988428d7b 0x19843718c410269 0x221c0a286f28dfb)) (q (w 0x12a43fe414581a2 0xd6473c46f385aa 0x1fb423a83848dff 0x210c03e808104ca) (w 0x2f2c0e542658d7a 0x210c6da89f704ca 0x51445b84110d7a 0x9960b38bb0828b))) (q (q (w 0x210c1c081451139 0x344443836f0d7a 0x3440a788ba81a3 0x2240bd81ca81a3) (w 0x34407c8dde828b 0xe061f38632829f 0x86010827d055d 0x281213ec4cb0d31)) (q (w 0x2e043214385854e 0x24ec0e546998b2e 0x19ec32d8b4a8d7b 0x116c2b447378cfa) (w 0x2d641c9811e8e77 0x1ee624c805a8ebb 0x68e29f8d5b0345 0x35e23ddcb5d00b5)))))) (q (q (q (q (q (w 0x27140e447c388ea 0x1fb676384dc8fbf 0x2a423f8c7051c3d 0x5f43ef48018642) (w 0x175c78a8a908fbf 0x20de4e98b9e8baf 0x55e65a8157112d 0x1c442a480d10361)) (q (w 0x2da20d8c2a3054a 0x210e06885470a8a 0x2d3243bc12f1ee9 0x9d613a829f0532) (w 0x67414a82e50d5d 0x28140b987231cde 0x161c5f7488781a2 0xd1447a489180b6))) (q (q (w 0x18dc0c786030d2e 0x161c2b08a830456 0x1461083c50d72 0x16545a9418f8aee) (w 0x31e43e98da5071e 0x242c20788af03ee 0x23bc4488a830c12 0x1a7a207c18f0aee)) (q (w 0x22e06880910116 0x34443680511cc9 0x1ae61b888528b2b 0xa4419988ad0b2a) (w 0x31c1728d3d0116 0x3adc1838303140a 0x32d447d8879112e 0x273c3ec86b10506)))) (q (q (q (w 0x22b22cace6f0fb6 0x224619987d386e2 0x1f4244ec3710649 0x1dd40e088a19d12) (w 0x22740ef81db030a 0x1bbc00b869f0096 0x3f8c484809d1122 0x3adc18380f7018e)) (q (w 0x1ac453582e51a7a 0x281447d8e6f0fb2 0x34443c8917112e 0xa4402881ca9123) (w 0x22441f68e650926 0x31c1728d3d1a8e 0x273c4fb8a6b060e 0x25fc7378a050d62))) (q (q (w 0x23ec75b87d90fb6 0x2246068889710f2 0x112c3ba8cd314e5 0x131403880970136) (w 0x20647278201077e 0x3fc01e8b3719ea 0x225c3ee8cbf01ee 0x1a9a04bc97f13ee)) (q (w 0xc1c1818e6505ca 0xa6404b8289010e 0x2814358829515ae 0x21e447d87d91cde) (w 0x25e0688891112e 0x229e01e80f70401 0x1aba459c1df1a19 0x22d60688173033a))))) (q (q (q (q (w 0xb8450282890fe1 0x2f1a45bc1110fba 0x13e402681770036 0x1e343ee8bb10276) (w 0x16a45cc0d10916 0x3bac43848bb883e 0x1fea0f9c1ed03e6 0x234a45ecad1165e)) (q (w 0x39942d548c99b16 0x349c4fb845d028a 0x238e068897f12ae 0x15942d583d10881) (w 0x2f4c2a943d181a2 0x23e60688b668aa7 0x246618289eb0391 0x1582490c44b1991))) (q (q (w 0xbe0c7802f078a 0x158a0c7c9a515b5 0x233c099885301ee 0x141e28029031e) (w 0x19142d84029805e 0x120458c897d1776 0x23b41e2802909e6 0xd420c7c02f121e)) (q (w 0x59c34b864904f6 0x14d41b389c11776 0x25fc58c876112fa 0x13cc240818f0452) (w 0x23b41fc83c50052 0x305a0c7c02f121e 0x25c28b881915ae 0x121403e80a110a6)))) (q (q (q (w 0x126c0c788cf0402 0x225c0148c2109e6 0x1f72014c36f078a 0x21e44298f8511c6) (w 0x10ec44b84f511f6 0xa541758b4a831f 0x23b41b8818e84f7 0x4a61918128831f)) (q (w 0x16a324cb731ec9 0x6843ba493b8cd6 0x1c04292493f833e 0x251620585389283) (w 0x3daa4acc3251cdd 0x215453789f7050e 0x20d4456885312fe 0x65c0cf8167064a))) (q (q (w 0x25942bc4197831a 0x37406b86bb1046 0x4445d840d781be 0x1ba614986e881bb) (w 0x12ac42ac1970a79 0x12ae25587fc92b7 0x3d34354843f12ad 0x237c40c81010fba)) (q (w 0x386070885492cb 0x3e144b4c1110fb9 0x3d542f3496b90a6 0x253c29f865707e2) (w 0xd4c3cb88550902 0x243c7878ac50fb6 0x256c45682c1032e 0x261409d49719c96))))))))) (q (q (q (q (q (q (q (q (w 0x214c24081110fba 0x237c250844b06e2 0x3f8c1b78897094e 0x25c64b888968277) (w 0x25ce6e8813b06e6 0x84e4878213131d 0x22b40cb8ad71b6e 0x39524b9c9730276)) (q (w 0x214c0e681cb021e 0x25fc4fb88ad10f2 0x2fcc4b1497981a2 0x3443ed89cf14d2) (w 0xa244bc8d3c930b 0xdcc4298985140a 0x237c47d88790182 0x243c64e8f0f094e))) (q (q (w 0x256c09d88ad0902 0x15ea4b8c13b12e2 0x25c47918b090462 0x128409d89730896) (w 0x21544ad81970016 0xdbc44b896b0277 0x65c55b88df06e2 0x214c4b288ce92d7)) (q (w 0x4ec2b188ce92cb 0x25c642988df0222 0x3b441498c830291 0x3f0c49c81e30086) (w 0x46c0058007014a 0x3f0c03a898292e7 0x38c250897300b6 0x46c170895901ce)))) (q (q (q (w 0x65c4b28971112e 0x386070896b0276 0x38607084a710a9 0xd4c07381dd0379) (w 0x3844b58e6f12b2 0xdcc070413b832e 0x1bc455b88de81c3 0x65c09d80e11a82)) (q (w 0x3864ad896b115a 0x2a6209dc37112b1 0x27bc4848577089a 0x1c04e8ad70426) (w 0x1f445688970016 0x84e75b8306832f 0x113644b87d90d62 0x176a42ac83d0ff5))) (q (q (w 0x7860f081dd113a 0x78409d80e70f95 0x329a09dce3b0e2e 0x6144ac41e18bb2) (w 0x4ee003813b032a 0x2f720cac97d0acd 0x176659b81d50902 0x17642edceb71a55)) (q (w 0xb8438282c1000e 0xdcc44b8e770f66 0x1fec45988348bb3 0x1c5c0cb832f0fce) (w 0xcc42ec83731c76 0x84e18082128bb3 0x38ec38b87e71069 0x65c45987fa8f97))))) (q (q (q (q (w 0x1bc41988d41065e 0xdcc71d87170276 0x65e3e585d911be 0x245a0cacf4d0329) (w 0x2ba44b7846f096e 0x20d432b85770ff6 0x1f9c3288655065e 0x74410981d91a82)) (q (w 0xb8438b87c10e0a 0x4b444b88df1c76 0x3dc09580db01b2 0x4ec40c800b032e) (w 0x1bc444340d981c2 0x23b447d887911be 0x225c06c88cf01c2 0x4ae09d881906e6))) (q (q (w 0x4ac09688b31fc5 0x65e6a188b48257 0xb8438b8377052a 0x1f2c095807d1c76) (w 0x21e40608373112e 0x23b409d881911f6 0x34406c88cf01c2 0x87c08240d98fa6)) (q (w 0xde44918cbe820b 0x2b5c6e886bc8257 0x9c46e5413b90a6 0xa1c73841d187f2) (w 0x22b447686dd14de 0x36442980e106de 0x233c789890e83b3 0x3844768b79081e)))) (q (q (q (w 0x163c06c88530602 0x280c2d08a908427 0xdde18c8b8304e3 0x11be08d82d50646) (w 0xa841ee8a35141d 0x3d3a1eec51d19be 0x28c0238f71076a 0x57c0b081e31ba2)) (q (w 0x3a2443688cf07ba 0x1b0c20082270426 0x214c16a800b0632 0x22b4073811b01b2) (w 0x7641a9800706de 0x6a2023c0e108de 0x2c09d81e300e6 0xd4c1b780d901c2))) (q (q (w 0x11e023814903b2 0x764023836f0649 0x4bc3798940808f 0x28e02382d50952) (w 0x2ccc33e83d31085 0x24f447d891715d2 0x1b3c3b685670da6 0xdda08dc8df162a)) (q (w 0x30b450180db1bde 0x22b46a1811b0ffa 0x2c54367871706de 0x206405188df1e9a) (w 0x38447682d5008e 0x125a023c0d910a6 0x22b419e8ac1056a 0x1b8c5dd835309ea)))))) (q (q (q (q (q (w 0x1c244be86610c02 0x28e36987530da2 0x8d424085310595 0xde41be87fd05ca) (w 0x387c5a2826b056a 0x21e45638ea11dea 0x1b4c358811111f6 0x3d343e386cf0e2e)) (q (w 0x1db4051856709ea 0x237c47687c70d9e 0x225c07080c10147 0x36e06c8853008e) (w 0x19ec2b382e71085 0x1b3c1e7893d0eda 0x279c5968b450da6 0x225c47d81110f8e))) (q (q (w 0x237c06d8e89122e 0x36442980e111da 0xf5c42140db808e 0x19ec33e856705ce) (w 0x1b4c367893d0eda 0x46e0e48b2d1232 0x222c175833d1159 0xf5c3288843056a)) (q (w 0x19ec33e856b0cae 0x1b3c384893d0eda 0x2c00386d10da6 0x245c06d84a911f6) (w 0x11aa097c0e111da 0x39943a3814500fe 0x3442a285ab0e4e 0x5261eb8a548277)))) (q (q (q (w 0x23ec43c856b0276 0x72c7d9841f11da 0x3dc2768071025e 0x46c07f88190952) (w 0x23ec07088ed122e 0x11c44b80d910a6 0x13b208dcd2701b6 0x13d4496812f823a)) (q (w 0x46e06d84a90236 0x58630083531249 0x58440c8517025d 0x225c06d84a90236) (w 0x11e06c8853008e 0x1a9206dc0d114c1 0x344001411b81a2 0x4be06886aa8007))) (q (q (w 0x2e2a0ecc0d10d59 0x3443b2421381a2 0xb2e068872a84d7 0x1cb21bbc0d110cd) (w 0x3441c643d381a2 0xf76068869e871b 0x1d6a237c0d10d45 0x34469d449781a2)) (q (w 0x12de06886ec8953 0x3992249c0d10925 0x3444f6451d81a2 0x16860688e548a63) (w 0x3aca2ecc0d10bfd 0x3442a845ff81a2 0x60606881808aa3 0x95a34fc0d11e65))))) (q (q (q (q (w 0x344176425781a2 0x1a8e06889da85db 0x143200ac0d10029 0x3442ea450d81a2) (w 0xf1e06883c68bab 0x5ca352c0d11f91 0x3443b9417381a2 0xaf606882bc8d57)) (q (w 0x16aa19dc0d10675 0x34407245ab81a2 0x1ab6068895481cb 0x159a066c0d10199) (w 0xd4c1b3897d181e 0x1e9a068c5270c02 0x6bc2b346ed927e 0x1b3c363876d028e))) (q (q (w 0x3fc4928c7d0da6 0xe747c28882828f 0x49c57284f3119e 0x64c41a81471032) (w 0x13d40e287a702ce 0x12941b7889714b6 0x22420a3c6ed0d72 0x17bc1d9836f00be)) (q (w 0x3a4c1b88f8480bf 0xf24207897f0e7e 0x233c1ce814711da 0x16520c9c4f100be) (w 0x64c1dc86e30802 0x16520c9c4f100be 0x17c0c9802906de 0x63a014c14709e2)))) (q (q (q (w 0x233c014814706de 0x11e404b885280bf 0x224467a8b370936 0x13d4068805f06de) (w 0xa60a388ed0052 0xdbc01480f70899 0x254c33f891680bf 0x194410a865713ae)) (q (w 0x1c8c35882b5060e 0x3dc2f784f50fb2 0xdbc44b80290022 0x48c429405f80be) (w 0x23ec44385631032 0x3dc0a388ed10f2 0x17c46788970052 0x714312402986de))) (q (q (w 0x346002875c80bf 0x2cea091c1c51ee5 0xc942cd87fb0896 0x64465a816710a6) (w 0x51e1b78373093e 0x1740a3824708a5 0xdea0a3c49f0826 0x27c40e5818f9d7a)) (q (w 0x25fc17089f70e42 0x21442cd87f88327 0x29240a38538835f 0xa7437a41478826) (w 0x86442943258fc6 0x8643fd43c98336 0xd4c1e481670b36 0x1394123844b0d2e))))))) (q (q (q (q (q (q (w 0x104c29c84991676 0x255a1e4ca4900ba 0x37ac0f380f105e6 0x203430a857d109a) (w 0x344417b83190b4a 0x1a5416f820905e2 0x6441b980050d22 0xe4457b817117fe)) (q (w 0x28a422b8943098e 0xdbc1e485390022 0x292402e8413028e 0x3c65248b3b08b2) (w 0x51e08887590f8d 0x28446e4857b1729 0x826524805d0826 0x114c3508b5d048d))) (q (q (w 0x292402e8413000a 0x44458881ca85bf 0x1b2c51442f393ee 0x29240d082090af2) (w 0x17ec1ff42f781e2 0x76466e82e90e72 0x225444b8e03110a 0x444084885916a2)) (q (w 0xcfa1e4ce77156a 0x380c4428cdd1586 0x1adc0b38b51112a 0x68473b8ab505c2) (w 0x100610480f11492 0x7642db83ad0599 0x22a442e8ceb043e 0x20ca1d6cd4b115a)))) (q (q (q (w 0x41c1d688ab152e 0x72c00b83c90802 0x1f645d889f70f06 0x149c21d82f712fe) (w 0xb7c0c881670096 0x3c452481a10412 0xeac00b8f8e85ef 0xf435385310e92)) (q (w 0xafc13987550536 0x1bbc4b186cb05ca 0x352c5ab8c0d12fe 0x2104429825b043e) (w 0x212c41d8851109e 0xbdc2bc8527107e 0x3c4025820905be 0x29240cd81a102ce))) (q (q (w 0x15b412485388413 0x1f6442887b51422 0x14e2124cd4b0582 0x59c124429b8902) (w 0x210420980f1107e 0x92652481a10336 0xad42c584e50d2d 0x1646068f8d06a6)) (q (w 0x6840b388410492 0x292402e82090336 0xbcc5d8419b8826 0xf40b3818312fe) (w 0x174209820915b6 0x60e0cd80f11492 0x104c0c1849f0a71 0x22143d48a6e8307))))) (q (q (q (q (w 0x120444c81471c06 0xe740b3800b0a72 0x2b6c01e819b08ae 0x3c402e84130412) (w 0x60e52481a10306 0xe740b3829b028d 0x2b6c01e819b08ae 0x292402e841301e2)) (q (w 0x1a1444d41478412 0x162465281471b16 0x17d4698859f09ca 0xf422c81831422) (w 0x82456d845708a6 0x3c4524806300ba 0x392c7a440638826 0x356c03181fb00c6))) (q (q (w 0x13e427b826a81e3 0x1cf435a894b180a 0x51e71d876d0fb6 0x9ea0c1c43f09bd) (w 0x29542ab8a0508ba 0xdda0cdcd8b12a6 0x214146420987ba 0x1dfc6d64249853a)) (q (w 0x181403382688537 0x109c763406788da 0x18ec33d4269879e 0x4de09b81c0857f) (w 0x58c07380370ee9 0x5c20afc1e302be 0x22423541638402 0xe341ee874500fe)))) (q (q (q (w 0x1fe2a285470b56 0x3944078c41101e1 0xbce6e98faa85bf 0x330a17bc45f00d5) (w 0x5cc08b42bd857a 0xe947e7897e822f 0xeb65e985228757 0x12441e983fd03b1)) (q (w 0x2c5c7628533002e 0x1d840b783e11762 0xda4108416f92fe 0xa7c59488ce8793) (w 0x5dc0ec43e18526 0x53c3ee8bb1011e 0x51442c888f02e6 0x1ad20a7c97f13ee))) (q (q (w 0x1cfc22d84430846 0xaac76c440192fe 0x72c04783fa8827 0x10fe2878f3087f7) (w 0x39438981fd06b9 0x7f607e85470d3e 0xec41f986e106ed 0x1db450384450886)) (q (w 0xde415181fd0ad2 0x262c0e680fd06fa 0x140c3908975028a 0x7f622f89bf0a12) (w 0xa8c2e185d9168d 0x72c3678993054a 0x15a41c6852d0f16 0x1ebc22185a31ece)))))) (q (q (q (q (q (w 0x140c0fe87410eee 0xde20fec45f0a12 0x1112163c2c705ca 0x1ad21aece9317d6) (w 0x4ec1fd438d8906 0x16aa09dcbb10396 0x14c0ec43b187ba 0xfee2378ede87e7)) (q (w 0x1474471850106ed 0x110e4bf89f7028a 0x116c22e845f0275 0x4ee4bf876113ee) (w 0x29bc12982590a61 0xcf617086b7067a 0x30fa225c49303fd 0x145c750446b8aee))) (q (q (w 0x120e1dc805a88f3 0x12462788c0109e5 0x16a27bc3530cd1 0x145c3714503961a) (w 0x14c633186508a13 0x3b322abc11d1045 0x28bc276805b01be 0x1b2a08ec11d01ce)) (q (w 0x2c3c4438a8d0c22 0x1c5c0cb456981ee 0x96c12241979c76 0x2a243df835504ea) (w 0x7ec14f87751cde 0x15f643181eb03ee 0x6244358ec5140a 0x18e429f459b82ce)))) (q (q (q (w 0xf9c1c086350f0e 0x1dd4435853d0932 0x2814149829f0afa 0x166c0ed807d0802) (w 0x216c0ef88630ad2 0x7ac38a81fb10be 0x3ad42e9456986e6 0x34ac3ba8353190e)) (q (w 0xb843828cb51cde 0x15a40ea8767043e 0xdcc42d885f03f6 0x1334278456986e2) (w 0x70c013803701e6 0xde414983531906 0x4cc04c81df06fa 0x1ce0048e3d00e6))) (q (q (w 0xa4c05e83e70b29 0x1cc01c858f140a 0xc0c15a89c10e02 0x2640ef83731a56) (w 0x4cc0e08671043e 0x34201cc5690132 0x351440385f5027e 0x380c14981970c06)) (q (w 0x39c444b825104a6 0x223c42c821914de 0xdc04a40739112 0x1cc1ab8197100e) (w 0x22344448859111e 0x7041b883730072 0x4cc0ed818902ce 0xe62b4809903be))))) (q (q (q (q (w 0x30341a986690505 0x104c004407387f2 0x270422c890f1d0e 0x1cc46689571e2e) (w 0x25fc3b081670a6a 0x76c0e08c3b09ea 0x120424d809903be 0x1ce09983c509e6)) (q (w 0x255c60684f717d5 0x13cc24d807311d6 0x30ec1e284f50922 0x76c0c481670382) (w 0x1ce04c81df0266 0x91404acac31819 0x232c474890704b6 0x76c0b3818900e6))) (q (q (w 0x4cc04c81c103be 0x1a5c301859481a3 0x24119833d06a6 0x3ce00989c118ce) (w 0x15ec1288d6114f5 0x3ce47980f311b6 0x3cc1e28491081d 0x62401c837301a2)) (q (w 0x7040ef81db02ce 0xdc42b481330132 0x1cc020840e81a3 0xdcc06888931876) (w 0xe62b481330072 0x6b2039c609115d 0x1204455897f07f2 0xf1424884f3005e)))) (q (q (q (w 0xc4a068c8a30266 0x371437e83e7146e 0x131478b89c1115a 0x3ce27884f309ea) (w 0x1d405b84770b29 0x7040ef849b00b6 0x9c1b981330132 0x3e944c640b78776)) (q (w 0x87c079839d016e 0x70444f80d11152 0x4cc0ed81670312 0xdcc442809903be) (w 0x29ec51d8418816f 0x15ec1ce802719c2 0x22a410f80b70922 0xe4442889f01a2))) (q (q (w 0x7040ed81670312 0x77c2b480990266 0x106201cc37106e6 0x3b3402d40999d9a) (w 0x2de1f386350f0e 0xa4c05b829f01b1 0x27c404c8a7b1c5a 0x15ec24e80d505c2)) (q (w 0x1c1b988231436 0x1f40c281df1496 0x26609688b3013a 0x77c06c8dbf0431) (w 0x6ea068c0d5030a 0x35406880b7015a 0x22cc0c281df093a 0x6e2068c039025a)))))))) (q (q (q (q (q (q (w 0x2dc03a83a705e2 0xaac1b140b78a06 0x14941f38b29041e 0x35607380e901d6) (w 0x1e405686830c69 0x2dc26581bd0376 0x77c06a80e30f8a 0x614459837106e6)) (q (w 0x36203cc12d09da 0x2640688079196a 0x16a01cc03906e2 0x3bec0df40798c1a) (w 0xe40ef818700da 0x63c02684b68073 0x27c471d871712c6 0x8b4279406d85c2))) (q (q (w 0x141c109409989e2 0x1b647b38442815b 0x346a05bce3b0eda 0x31cc52a40d182ce) (w 0x16442b840d592ae 0x151c38880cf1a56 0x1cbc165877d0bfe 0xc12071c1ff0d5e)) (q (w 0x8ec07182b91866 0x23dc43a8aa90cf2 0x39dc3d98e3b0f82 0x141c27a82e10e0a) (w 0xd4c27d88dd0a02 0x18d448740e384e6 0xa4c33c85b30c3a 0x38c35a8aa908b2)))) (q (q (q (w 0x1c5c1be8e6f06a6 0x2ec2071ce3b0f82 0xe1c1ff40e782ee 0x14402982e881d3) (w 0x21a406688e881d7 0x3ce22c8ba8819b 0x60a096c5770aa5 0x255c4bf87dd0eaa)) (q (w 0x1d4c15f84dc8267 0x3e420c1c93d0d62 0x1fb20c2cdb50d5a 0xf3c00d804d084e) (w 0x2ec43ee8d270eaa 0x23944ab897f0d52 0x9a20c3c78d10d2 0x349c4ab88c710c2))) (q (q (w 0x1f74026801b0266 0x25fc3aa84dd1762 0x1c5c00a401b8d52 0x16aa00ac6c913ee) (w 0x5041e784ff0dc2 0x25fc69389570eaa 0x11641498b28809b 0x6c6dc86a88267)) (q (w 0x62678183dc8037 0x2240e580530755 0x301422e8f8b091e 0x43c4ba87530e7a) (w 0x1f643ed8d2712ae 0x65e1d2872505c2 0x3b147c98d570395 0x6b64bf876113ee))))) (q (q (q (q (w 0x16cc33e89511a55 0x6ee08883088373 0x7620dec0e10ee9 0x3b142ea8109021e) (w 0x3c0a0dfc04d1172 0x70e4bf81bf0ec2 0x83e4658f171211 0x16ac084810f0311)) (q (w 0x244c440848b1d72 0x3a7c666893310ae 0x6260b884f909f6 0x8b643c818511d9) (w 0xa42122c3dd0f11 0x1b72129c1ef03da 0x221471a81bf0f22 0x1ecc718897f0ec2))) (q (q (w 0x22e2134c48b1cee 0x235c71882690222 0xf42458e770f66 0xafe039814c84d3) (w 0x240a182cf99197d 0x10f429943098cee 0x17c436433d8d6a 0x42fe8832874f)) (q (w 0x1b4455a87090166 0x4b46fd86d5139e 0x23c10440018b1e 0x110c06a87dd0a02) (w 0x22c450285550526 0x38d47b388a510ba 0x5144dc817d02ee 0x374a059c97f13ee)))) (q (q (q (w 0x110a1ddcc65155e 0x229445888850aaa 0xf164bf89b91ece 0x244c471851d07a1) (w 0x27dc0a289031136 0x74447b43ff92fe 0x2aea20cc79b0afe 0xfe417180db003e)) (q (w 0x183c4558b91199e 0x18cc36f8ed90bf2 0xa6422c88a50876 0x5dc49c838d0526) (w 0x10ec4368ae11316 0x24c4bf873f13ee 0xd54195438d85c2 0xf4c69e85c10cb2))) (q (q (w 0x740ec83dd0f1e 0x7c636432b8532 0xbd4394812f0806 0x29a417ac2910672) (w 0x5d414c82950656 0x21b4570818f02f2 0x228c47885550802 0x24c129838d11ca)) (q (w 0x1cfc4dc872113e2 0x25fc17087b313ee 0x10ec30b858f1cee 0xfe421583dc8673) (w 0x514447889506ee 0x1062201c97f13ee 0x155420180b70a3a 0x3d9c19e83ff0a8a)))))) (q (q (q (q (w 0x2ec40a286fb1372 0x25fc4fb81cb011e 0xffe361854c867b 0x1a5c31783530dd1) (w 0x1e6475d86c28807 0x17e43068cdd00b6 0x15b41dc84030833 0x172c5a4809317fa)) (q (w 0x31944758f1904b6 0x100e21d812d1382 0x1b0c27883b90a99 0xd4c07b88d509ea) (w 0xde414982fb01aa 0xb84390888d140a 0x5c4666819a887b 0x185c2c7843d0806))) (q (q (w 0xe3447888a310d2 0x2a5219cc3a70672 0x5c441483c916e2 0x218446381bf0aa2) (w 0x3dc44f86dd010e 0x1b745528e991762 0x163c0e2889f1e0a 0x1c64779438d8c06)) (q (w 0x209c41e8eed0fd6 0xe9e452885d0aa2 0x4247c98e311931 0x8040b8848b1a26) (w 0x3dc03e8087011a 0x1b6436e87610f66 0xe9c0be897f1cee 0xe3619c838d0bc2)))) (q (q (q (w 0xaec2498d471409 0x1b7435b8b7f058a 0x218444f88cd05c2 0x6a215dc339118e) (w 0x18ac7ae80750162 0x11d41df89e91e5e 0x5c474f818480eb 0x209c3f58ef300ea)) (q (w 0x229442e8551107a 0x15d415d8b49038a 0x38c40df4075871a 0x8040b888d70916) (w 0x1ecc07b807d010e 0x163c73b86d90dba 0xaec19c807502fa 0x97c3514075871a))) (q (q (w 0x34ac0868357046a 0x1b745aa8a0511b6 0x3c1446688890db2 0x7144638861113e) (w 0x3cba058c2e10e0a 0x17bc1b684f507ea 0x2c42ba858f04d2 0x1d619c8075071a)) (q (w 0xdea0c2c9b90e19 0xa4c3db81a98e42 0x195c1a98e690c7a 0xf245b842698776) (w 0xb165f482bb8d2a 0xdb624d892f0e01 0x3dc32287a90fbd 0x1bdc4f109d2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,328070587592238349337579457778492297699342),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,8006805772276635861106),(8,14161666199),(10,8702173812785330035682021367529482),(13,8486430102296956952598),(16,4868293348386008226625727820341388),(17,9187564034427402395801),(18,136903090692231),(20,1080982120619196528),(21,1121515066619011186),(23,1058472920454586482),(24,1085496717980836020),(25,55315034689386229911437448),(28,118208171581585),(30,14362787926),(32,119309226369078),(34,14698561611),(35,1080944732324888602),(36,435805674616520401644369838214),(38,34760380900121621943738446),(42,481941788937347086),(44,1040418382992457758),(45,14228750536),(47,981886983817388059),(48,8892366588004559020166),(49,14698537099),(51,1085496716705767610),(52,1117019163707261062),(53,8080619704192298377230),(54,2089335795017553646617967015976978),(56,119311441690777),(57,136904969920626),(58,614091105789558046792620924959),(59,923340190273118349),(60,132507057684680),(63,152463117617017165790162741837097605390342),(69,1751943688038268943),(74,59930564845594),(75,9150666038282174726175),(76,968387732626915470),(81,41377089686916921811170006811092926482),(83,16107618358),(84,120410080534685),(85,7895918115859816964126),(86,61146942257474661218891842470801997904),(87,134152633868434),(88,4746623651378162023670695477231647),(89,5030634334697869995929294933843995),(90,2621676),(91,2454419177555686503440669519134751),(92,12322933995829930942478),(93,75264524642109967228846253),(95,72845455256526777952116872),(97,1080967826968477808),(101,75264524646616315769307288),(102,569518308734706944349917405206),(103,916177787583101432530488442964),(104,986336702744453142),(105,614091105900292572029103235270),(106,132502963298392),(107,8486488680432690946162),(108,131952066846832),(109,32342455257716895141478406),(110,47832447049754),(112,131956093378672),(113,8633621225280014852151),(114,2028461336663004930983957629059078),(115,50029859618835),(116,12175256455500754657290),(117,58830448975883),(120,129207314800774),(121,1085497260689260625),(122,968386083359498375),(130,1396172515172605977),(133,11437373171306787553299),(137,75264155630656302309892268),(139,67796266542516038775140099940667244550),(140,1974445),(141,1787947744971800582),(142,534855084113506856820693688465),(143,64987548258139110620332170),(144,136905037021384),(145,8855364976071479123994),(148,9187518998982964994201),(149,391846156621307918),(150,8892389116448660373618),(151,1823976541990764550),(152,986400482003206258),(153,1121528813869211697),(154,136903762043084),(155,968387731620216967),(157,2332724719933850299396277808652314),(158,1121528264315732168),(159,132506923507916),(160,12618090910408166268998),(161,1121516718302879858),(162,1288079526508879883),(163,247615211898111184367314526236),(164,66526359724105),(165,9187564036628237844594),(166,136903761952921),(167,6715024713830700933145),(168,9187564043226314096813),(169,1396146124343132175),(170,616559730283776518244101374091),(171,1080963976328306738),(172,1121508469750571122),(173,1360149216785522730),(175,4868313150589752855071399657685104),(176,9186991989303527292953),(177,8523328109441327415382),(183,19109822904851572910340543666798714909),(184,14362820694),(185,1837523629656104985),(191,698106326123012110),(192,14942272559708702466054),(193,127243907144467899847467030),(194,1589803657770254351),(195,8043298378478862458902),(196,470998320750045147714119804112780873465945),(199,11807276326700393390094),(201,32438814498830),(202,106394327545145124940087408),(203,284757342565237719271223869471),(204,1080980472493310064),(205,299615343193543391780494655519),(206,41),(209,8080583733674698309770),(210,539798683504857145659517730962),(211,8560329700476840362167),(212,29058629680),(214,19109802600157536914418208046552596486),(215,8633787874409145925658),(216,2292159900726657557949682746269730),(217,1085496718316494962),(219,747790745615525802462866235440),(220,70424393622580326757228582),(221,93695994163116321102151711),(222,1080984316354281584),(223,19109721492803252272932525194885677066),(224,968387729405624455),(225,156547669277128711529552366175335949262874),(228,157232243359766),(229,157232243359758),(230,157232243326990),(231,120410818969754),(232,901329760518984575620118863948),(233,1121528813870399654),(234,8523413693780991590534),(235,1058470171944542378),(236,1841990940500246534),(240,534855082637753818475780006033),(245,80273610948643),(249,1612415116274950179),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(254,163354313536544319485798341170509425877006),(255,14905419600110310195234),(256,1040449725315334286),(257,98968060395688),(258,99515601338502),(259,9150566962938932068410),(260,247613398103517339262421909510),(261,1040450824827379878),(263,1080990368231374936),(264,132504574460085),(265,61146942257474661218891842470466420808),(268,925756),(273,10847144912192706764806),(274,62129387012176),(278,594277109557407124334551162911),(279,126456253825191),(280,8523382166934332694682),(283,7302553858654636807934968194465862),(284,8855405529915917942896),(290,1625818158386462726),(291,132505379938511),(292,166031557738513),(293,113262181187662),(294,136355549880457),(295,134156191031499),(297,20267163662),(299,277331515976455218006417620998),(304,10994736881380184383498),(306,10402127894),(307,1058470170803527819),(308,333516767363123282888878447072525614334034),(309,30226576990133590396829724),(312,9187518981388295790706),(314,490934144315301922),(315,62129655373884),(316,15772434605),(317,289711822990003856170797113378),(318,129756936446140),(319,968389382498607239),(321,16107814990),(331,134154177323165),(333,517972787999858726),(336,14564335804),(344,3691298838),(345,126456119214201),(347,1548401),(349,614091105199181172742953287795),(350,284758551601791832739608313890),(351,1121525514395394162),(354,5030634338628354797874855768408179),(355,11807294340549549907986),(356,11289920813158069854226),(357,1824012830304206920),(358,517972787932479526),(359,277330306866190676790396420130),(360,289712427268387664956875931682),(361,1121520564311392370),(362,100617327632498),(363,102816350888050),(364,487304290122605574901487157185215698616354),(365,8043748803868984664179),(366,950359589014364275),(367,129207314809039),(368,432),(372,58830449360938),(374,4464625538324349788182),(375,98967590625448),(377,1058456975187476648),(378,5616146127817463282272828748788228031794142815631115018207052873777248490771376619530),(379,8080619722334240235534),(381,32439284260886),(382,986406529921564786),(383,16711647413),(386,391843406701387790),(388,206724829847640),(389,716158662482206859),(390,9187446934790850691186),(391,1121523866068074712),(393,9150670554528199868616),(394,9150670554527864299720),(395,136353804386393),(398,1121523864993980569),(399,1117025214175772877),(402,91282533294887400533901326),(405,90553455227922996393589499282792653166530428330459146),(406,6912663574),(407,2621457),(412,74962293187201910008569887),(413,52174227224088951577941800193437548550),(414,492786361442953585360726617333267752542234),(416,1121523314298642585),(419,120410617651387),(430,827016490425869025852934111246),(431,1548319),(433,9187564043223227007144),(438,972895731307700338),(443,1747451636638908488),(445,4604641835112968698914678845554719),(447,75263639076774697095299240),(448,1085497266796888209),(449,136901546623081),(450,925713),(457,118210990121095),(459,8523413693780991590568),(460,1121528264047395029),(461,8080642294766793973914),(463,1085494517682487497),(464,517972787932512298),(469,463918595677175822),(470,8892389089507538174006),(471,12027736546106405347334),(472,247616118740013794389351546886),(478,1116979579207753758),(482,5030498150409710882304482062098455),(483,3689758674745876013085),(484,132504574402717),(488,117269752556261899925921871),(489,1837523629186318408),(494,1751918947952836614),(496,9187518994584313643057),(498,69823546729544850863652978),(499,132505379938449),(500,69823399137573463825432678),(502,16107421726),(503,75264155635160452833616006),(505,15089774440959975768070),(507,136905372663886),(509,212942008510136900825406062598),(511,132504574460018),(512,5302231054),(514,8043744285425212391538),(516,616567892931486964182477848774),(519,1058472920454709362),(521,1085494517749325969),(524,72846525289254950921846843),(528,1630361895557537869),(532,9187564045424532250829),(533,50032745373715),(536,8043618185734217187342),(537,616564870211051010642616639692),(539,66528037625943),(543,1121528813870309589),(544,481935193277063238),(545,20106601902536183983818464085584109591),(546,1504246261309030414),(547,1504245711217672206),(548,596757225156504630926211858614),(549,247603725516224686324409581583),(550,1080990366620844054),(552,1085496717511106767),(563,202317723697169),(564,10604380190),(565,8671014676762847412338),(567,1769933346462318598),(569,1121528814138654798),(572,136903627546777),(573,127008157278374),(574,8892375595203612434608),(575,1058470171474780360),(577,1040449725651321031),(578,968390482009923719),(579,247724370334834713),(580,98967590600871),(582,1855615551587426392),(585,1823976542863245327),(586,12470512451469814947858),(587,2332739578539273610330769466179618),(591,120410819158130),(593,117112149532786),(594,120410953375858),(596,15089702383366206349318),(597,1121516715685077106),(598,1121523864255914168),(599,963886882650996851),(600,981901281160478835),(601,8671010164368804855922),(603,31133529438102815655477258),(605,112443752355270242096021554),(607,16174227544),(609,1121528809910419486),(615,1121528812796502220),(620,7584153680),(621,1540279456911474758),(623,1540279456911376406),(624,1540278906820018198),(626,1067469673812541582),(627,1121495274805854322),(631,8560329705974331482318),(641,968390482211733654),(642,299615645461887276137289482254),(644,136903627317362),(646,297135835857889432578000748568),(650,71032472508611135775236211),(652,1121515066552057970),(654,14351814606019314769930),(656,136354006220952),(657,819754099772031030),(663,1121520564110164082),(664,1121513419297931378),(665,1558296054712582170),(666,1558295504352788506),(669,1049465171377447046),(672,13356510121307381817403),(678,132505379864764),(681,1085496717980942542),(682,193522167308361),(683,8486470661086244921458),(684,9187460451637516640371),(685,1504245711217238030),(686,50033081147423),(687,1288077327485624345),(688,1058472919313989746),(689,5301854230),(691,23623073880),(693,23623041104),(696,194620672491619),(697,891425031574052344718489354278),(698,15705333875),(699,129208120270962),(700,15705358563),(701,15436898419),(707,1058472920589369458),(708,1058466323519627468),(709,120410818887794),(710,1121531013564604623),(713,21476810987),(714,131956832059574),(720,14351832620417824284678),(725,1747451637243011144),(726,1117025214511390835),(734,508955141706661902),(735,963883580156223566),(736,13282160193960348811304),(738,950361788171845811),(746,1837523629521952844),(747,75264266311108648865300594),(749,767595368392434640455949836343),(750,175925820260381),(751,104580717175511741775888443),(759,127008090284239),(760,71032730740470033236230158),(763,8892389116448459055219),(767,1837523629790265373),(768,16711647346),(771,1085496716772851885),(778,134156526633164),(780,1121523315238363340),(781,1058466323318284403),(783,1121528813870309583),(784,75264635318065312367788238),(785,8892389116448593272946),(787,8671010155020405497970),(788,16712040629),(790,986406528108871734),(792,8892393620597304860721),(795,1121525514999611506),(802,134705409843314),(803,134705409581170),(804,43985767284767),(805,124808731189362),(806,134155586912370),(807,134155586650226),(808,134154512908402),(809,127008760782983),(810,124258908258418),(814,1639371844329496620),(815,16107651130),(816,16712114290),(817,136905641074802),(818,9187564043223428407410),(819,16443416690),(820,72846304004942792456896626),(823,14295728309),(832,8671010166567828144242),(837,1058466323385409650),(839,1121520566727778418),(844,61484056442545548688442607980019204146),(846,1121524965512462450),(849,16616546745664767841152857628687286278),(850,123323420558927864206188573),(851,14315123789751604543522),(853,6490618679009670944675045876916230),(855,15089887040847405711394),(856,3449143),(857,16175161405),(858,753744),(859,3547451),(861,1017933926738837618),(862,26390359654414),(863,3186967),(865,14295728242),(866,8634058098081557733406),(869,8338914727845095194738),(870,62265509277641447624097806),(871,3383583),(875,981902925864427635),(876,50031738740758),(877,5821333838919515698717910599196686),(878,50031738740750),(879,132506923434160),(881,16711876722),(885,916146359274931756155043266610),(887,56628540162062),(888,8855256894083166822423),(894,136905372655730),(895,1414162721943052317),(896,118211795632242),(898,3547447),(899,3383611),(901,62129655578684),(902,1927573629823041551),(903,1612345298024710199),(904,247606446115881701997610811420),(906,80273610948709),(908,1085494517682217105),(912,3547457),(913,3691397142),(921,9187559539076192723097),(923,62476170258213150600719049683936575522),(925,193520221151309),(926,3481935),(927,3514703),(929,3959676957),(934,711649014735487006),(936,3383639),(938,3514711),(943,534855082268526168386226962446),(944,3514715),(945,3948013102772724670478),(947,1035908187906162790),(949,9187532506481231732850),(951,1085482420772519966),(952,134148002611279),(954,1080944184179867760),(956,702641815480746012),(957,963870386419859479),(960,941365585442832528),(961,3449191),(962,12765664863547799822410),(963,128107534688406),(969,2973999),(970,270248416456818714),(971,3481963),(974,1044962122311057585),(977,1116972981198831736),(979,120410952908914),(981,13208332681419567013961),(982,43434400538649),(984,136905372819570),(985,3416435),(986,3449203),(988,986406530055766216),(989,986406529585987784),(991,1053922586415644778),(993,1085485721588998279),(995,1288077325875011610),(998,1062974317032202355),(999,1121528812863610958),(1000,991320),(1002,101716705247376),(1003,128657559011467),(1004,420),(1005,424),(1006,2080555022),(1011,21475319837),(1016,1950106471098531871),(1022,136903291977842),(1024,1121523862846382194),(1026,810742502202212376),(1030,1058470171944542394),(1033,1053941280395296874),(1037,74962034874184199735730190),(1045,846816880043695580120248672326),(1051,9187496482084474241138),(1054,17),(1066,16107307120),(1069,819735405792378934),(1071,837749804301860922),(1073,927821796849270862),(1074,936862535235395729),(1078,5301854234),(1079,132506923581626),(1081,6936754982421794078859),(1083,8523382168583600005267),(1085,1067473522573025395),(1086,30238918754318),(1087,124259109585010),(1089,8080619703641938583566),(1093,842271545871089778),(1104,1117024663345504368),(1107,8523328107241766830103),(1111,16712040562),(1115,5838921759),(1116,284757040001736913736708644886),(1117,14228717645),(1118,4868238866329340970718377462587423),(1119,1121511768218574962),(1120,120410483581067),(1121,8855419042361449373723),(1124,1117005963124670542),(1128,8043753311868605218931),(1131,1666451723256750181),(1132,1117025214175510701),(1133,517946396431958042),(1136,9187564043225643262066),(1137,247615514166455059375844483095),(1139,7583612942),(1143,124259244089458),(1146,1085496717980704954),(1148,2028456387322359838346022978994186),(1150,8671010166567827783815),(1151,1058473471284658290),(1152,968391028410359922),(1154,15839436914),(1157,1062978720179503218),(1160,8523377665534265466995),(1162,70730241085246973819846771),(1164,247725469376659478),(1165,972895730904850567),(1166,12322934004626561294410),(1167,2312442301262406305528384630046738),(1168,1058462474557333643),(1170,270246216292581401),(1171,29922832695026112912244742),(1172,1117019161626460249),(1173,1035930179346415677),(1176,1288079525166702614),(1178,770202407363797126),(1179,1058459725644046478),(1180,3547184),(1181,136905641001160),(1182,3449209),(1185,986405980367044723),(1186,129207314825421),(1187,3383599),(1188,74962256289177175332093982),(1189,193519952723999),(1190,2892063),(1191,63779392602162),(1193,8121122904),(1195,720976),(1196,131953878859888),(1198,16711876789),(1199,3481959),(1200,1058472916629209118),(1201,3221569574),(1202,8855401038961144168560),(1203,74962256293718162583183475),(1204,47832447049742),(1206,972895729294139506),(1210,3547423),(1211,1360143716006101034),(1213,2621553),(1214,1080983767806247005),(1215,428),(1216,2482463),(1218,2170465433432160301288859185176594),(1220,986399381619105906),(1221,1288079525166702606),(1225,3375152),(1227,8043712770668483002454),(1228,118211527385238),(1230,216195873938554894),(1231,1288059732078305294),(1233,136355616759923),(1235,1288079526509109279),(1236,132506923630800),(1237,1040449725517127703),(1238,62126098366502),(1242,824242854582894678),(1243,6752269527285920596103),(1244,3514721),(1245,2892097),(1246,72846304000435343800713398),(1247,409871548636438542),(1248,12147990642),(1251,1040449725382910154),(1252,120410416455834),(1254,1085481323139809415),(1255,3481903),(1256,1396179110094872614),(1257,124259378307186),(1258,8080511648040630501465),(1260,3383607),(1262,1445703312833036319),(1263,1058472920589443186),(1264,355814609682423830),(1266,1017933926604693618),(1268,70730683825120790760251596),(1271,56628540211214),(1272,3547439),(1273,1117010367546597430),(1275,3514655),(1276,8634112156672665083962),(1277,120407060537458),(1278,16376488141),(1279,986407080079843475),(1280,132506722107597),(1281,136904365719666),(1282,48),(1285,3416411),(1286,136904768684146),(1287,8634058125577939419334),(1289,9150670557827942711496),(1291,26390359621646),(1293,8486470663288824971398),(1294,8633787858466026315806),(1297,116560246309013),(1298,1121520564580032626),(1301,216193674915266574),(1302,851282596570955932),(1304,132505111175335),(1305,559615093345517799776568885302),(1308,3481969),(1310,15772237997),(1312,1040445877024571527),(1315,508966138500431886),(1318,1630427866859126826),(1321,5050894460773731803735194545209366),(1322,8121024600),(1324,32989308665882),(1325,986407080079450226),(1326,127243907139973097386860582),(1329,71032915262005098922950770),(1331,136905036890226),(1332,1360145915297710094),(1334,2621629),(1335,32989308600346),(1336,1117021362931564587),(1338,8634058129426230091926),(1339,124256962101362),(1341,1058470170803519626),(1342,129207784136843),(1343,1058466322848465038),(1344,129207784038539),(1346,1080977172481056822),(1348,132506923581610),(1349,409860005374976025),(1351,1933429),(1352,136904768422002),(1353,1053962723623813234),(1354,16376537323),(1356,1040455772025569414),(1357,1085497266461343889),(1359,111830102944390724457275474),(1361,1085496712611577990),(1362,113260302041103),(1363,1666395091361349714),(1365,120410617634963),(1366,1040445877024710791),(1367,1933493),(1368,11585073225236054728730),(1369,124257364779122),(1370,3416427),(1372,1058472918307479666),(1374,124257096343666),(1375,1747458235386396716),(1378,58827899101234),(1379,136903694557298),(1380,21476769840),(1381,2040021),(1382,120410281820299),(1383,7600896314770914394139),(1384,8855274911783164182555),(1385,1504264403250921486),(1386,16711852220),(1387,16107307057),(1388,827016490278240978391219650574),(1389,1040449725315760270),(1390,8523413693780588937350),(1391,1085485721589465289),(1392,10552519508142810456086),(1397,193521630511183),(1399,1121520564311597170),(1402,15839469781),(1404,202317723697256),(1405,977398780709625990),(1406,414379548189523997),(1409,986407080079573106),(1410,129207314784410),(1411,8338910223695174844530),(1413,136905573990569),(1414,118211594494102),(1416,819734300642762767),(1417,409875946682949654),(1422,1099007517198532722),(1423,1053962723422486732),(1424,72845344589573134576918664),(1425,7505387856700126030729720984199195),(1426,129207314407563),(1427,1121525515335155826),(1428,1121528813870252208),(1429,396364601333694486),(1430,396360749754302486),(1433,391851652568793113),(1435,1040449725517127830),(1436,120409073803378),(1437,114363102093451),(1438,414381199403401242),(1439,129207784661197),(1440,129207784562893),(1443,1657386792527921231),(1444,1085494518957400233),(1445,277330306866150144393750085666),(1446,33853944681719847509622818),(1447,8744815161659289624774),(1448,8634112154473641828406),(1450,517946946456313882),(1451,32438948806682),(1453,114363102478471),(1455,927841589400092687),(1456,8486466158589753508040),(1457,1058472919582482546),(1461,1121523315976634537),(1462,1040455771153162409),(1463,1121523315976364201),(1464,9150688560678224183411),(1466,1040455772629557383),(1467,1121530463808970968),(1468,8523364149785433104498),(1469,136904365981810),(1470,9150670538033914617971),(1471,11585037213481465954335),(1474,1017933924591100018),(1475,569518312461471699435135221875),(1476,74961333870937287085834423),(1478,1058466323049701515),(1479,1396163716932059167),(1480,837768498281513018),(1481,68312278770055771986509938),(1482,120410953302130),(1490,1085494517279621265),(1491,66528037625944),(1492,1085497266528002136),(1494,1085494517749620880),(1495,1040449725516931207),(1496,2080587798),(1497,3547196),(1498,75264524642109967430238414),(1500,810742502202261534),(1501,16376094877),(1502,65289410679054060817121415),(1504,1121525511442636914),(1506,483357),(1509,14698496027),(1513,16175161525),(1514,64080005226082965445083276),(1515,118211594018951),(1516,8707921659766498492554),(1517,132506923434153),(1519,117112015798416),(1520,9187559539073642471538),(1521,579422134970316159343226077299),(1524,1085494518957662409),(1525,1080983771161509969),(1526,1121523315976626377),(1527,1040450275608436886),(1530,1040455773166428295),(1531,176477522493471),(1532,1121528812595118194),(1533,1058473471284396146),(1534,1044962120432017577),(1535,986405980031524979),(1536,981904029939548275),(1537,1085497817022742734),(1539,127558852591715),(1540,1085496717980950733),(1541,1121528264047124661),(1542,58827899101210),(1544,8892371093253520957623),(1545,8707921659766699933834),(1548,129207314636939),(1549,8892371075658583056529),(1550,127008761258150),(1551,15839223963),(1553,1085496717242679497),(1554,1085487371528036553),(1555,1103501769634365555),(1557,1121520566325100658),(1558,16711524466),(1560,1040445322906624081),(1562,14698102859),(1563,136899600736370),(1566,247718872306892822),(1567,1044962122311057576),(1568,16376537293),(1569,1121523315238314134),(1570,12618090908207934595091),(1572,409875950105747485),(1574,1121523315976560841),(1575,1040450275608289415),(1576,8560329705974532849870),(1578,1058466323452584050),(1579,1121528813870399704),(1580,75264192600716640591208649),(1581,136904768413877),(1582,15772115117),(1584,129207314784443),(1585,63779392733266),(1586,16174653597),(1587,15772000413),(1589,1121523315305275561),(1590,1504245711217672223),(1591,1121528814138753193),(1592,65288746528717261354746001),(1594,244),(1595,9187523510829668040857),(1596,1017931725836279922),(1597,1999021),(1600,1098998718152204402),(1602,216193674915266577),(1604,968391028141899890),(1606,8080642293117458972786),(1607,1085481323140030609),(1608,1044962122311327951),(1609,8486479672687237652682),(1611,986406525491798130),(1614,517972786523103285),(1615,193521630543951),(1617,1121528263040491673),(1623,109412029908202684592807978),(1625,1058470171206344843),(1626,113),(1628,1040455773166624934),(1629,1044962121572728967),(1630,13208413748962376736809),(1631,1288077325875011598),(1632,132506923630673),(1633,517973337956999210),(1634,70730646877534465519370282),(1637,69521277926230652866912298),(1638,1117012560395837527),(1642,8671005660219488985293),(1644,14697455643),(1645,1121528812326559913),(1646,1630362445917470779),(1648,70730646787462470421659686),(1649,896339319089276680710371368990),(1650,132506923376816),(1652,1044962121035997319),(1653,886435798775119776134854410298),(1654,708176662587380121594640662619),(1655,13758980284),(1657,936862535235281031),(1659,981886983817855034),(1660,1121523315305160857),(1666,1121530463137489065),(1667,8121098328),(1668,936862535436583047),(1671,409875948562153501),(1672,136903694672053),(1673,517964540790104090),(1674,92487031332919954129707026),(1675,1121528812930728141),(1677,986372986695770134),(1680,972895730905047175),(1681,6973711533054328791094),(1683,753752),(1684,6715331001493094449206),(1685,1396179110363324454),(1686,9150404803113427607606),(1687,1080977172749549626),(1692,8043600130098720235574),(1694,1747451634491203618),(1695,1639371844329545772),(1697,21475319861),(1698,132504909906065),(1699,1819509228529131554),(1701,517972784979566618),(1702,6107627549),(1703,16376496189),(1706,981904030141407378),(1707,262466865186225991416331493382),(1709,14698496147),(1710,16376045725),(1711,131955220938833),(1714,70427603630808318149271692),(1715,1450157),(1716,7637771781922016583734),(1717,1117012564556595289),(1718,136354006147224),(1726,238051180077078),(1728,981886983817895994),(1729,132506923630768),(1730,827014676003959742973000204302),(1733,8120885328),(1734,435806883542358030672054009992),(1736,129207314391179),(1737,1035927979517337616),(1741,1085494518957547689),(1742,8892141388778314014750),(1744,9187564045975429071030),(1745,16174776493),(1746,1062978719843827884),(1747,8080619762471717273746),(1748,131955220398129),(1751,119311374590104),(1753,1121528814205788361),(1755,129207314800794),(1761,1085481323139948679),(1762,8892168412026620747834),(1763,1116991675178483832),(1764,8671005660219421343883),(1767,128103306305670),(1769,124806650757288),(1771,1693419988130340967),(1778,927827290380279867),(1782,1396179110363324438),(1783,1121521114201645228),(1786,927840490828922958),(1787,1035941176207327271),(1788,15201202598604196995097),(1789,10552519497145680912398),(1790,9187564043226314096808),(1792,75264524642103368145567896),(1793,1053944579600334891),(1795,8043483057952845250653),(1796,9150620967646654177296),(1798,7896044219949998620695),(1799,8486186851288941322263),(1800,481935191867383825),(1801,1035926881885814886),(1803,1117019163639873575),(1804,1085495067438088337),(1806,12322888959833657655327),(1807,1396163716931960863),(1809,21475762236),(1812,2080555025),(1816,203417369329699),(1818,8043618185727237677083),(1819,15052948530999511834634),(1820,515036254908655010448426500232),(1821,413),(1822,321),(1824,193522167414871),(1827,1040445877024596103),(1830,8523413693231168536719),(1832,1058466322915647623),(1833,1022419930287661190),(1835,193522167373904),(1836,129206509478058),(1837,1085496716705767594),(1838,120410953392282),(1839,1085496717511073962),(1843,247606446115877198397983440924),(1844,1085496718316142761),(1847,60),(1848,491568),(1851,416),(1855,1121528813870096557),(1856,1085481323139833991),(1858,47834058006550),(1860,1117024663345430617),(1862,1121528812259319953),(1863,1933360),(1864,936862535235387531),(1868,1085497268072161425),(1869,6715299469140554866704),(1870,157235464626198),(1871,1117010367815032890),(1872,136903694655641),(1873,8486213926214093299735),(1876,50033617788953),(1878,2891889),(1879,1080966171324964922),(1882,16174915772),(1883,1080990366620844071),(1884,414381199336103967),(1887,1121528813870317752),(1889,391843407372533791),(1890,6107537434),(1892,614091105273031192835504939157),(1898,815239504021635225),(1899,8080601732130087682126),(1900,1085494517749383337),(1907,8634098644228005576842),(1908,206716307046487),(1910,16175161532),(1912,1121530463137374361),(1913,103915124400186),(1914,1080962878159519856),(1915,111829881506892948957519927),(1917,189),(1920,1121528813870252237),(1922,8043708259925788049435),(1923,856725236208822013031818412063),(1924,13208386729564038815799),(1926,113648177709826069249294394),(1927,1080992565912535083),(1928,927843788423381007),(1929,282282671486287056044932120607),(1931,7584022607),(1933,8855473096552094556231),(1934,1117005967486820430),(1936,1116994972370542650),(1938,124807254859944),(1940,8671005666816961405067),(1941,134155653832872),(1943,596757829619378413292138127536),(1944,1121528813870317781),(1947,1022435325195247754),(1948,86447051521488347440865294),(1951,74961333870937287085711431),(1954,12013895848),(1957,65289853522526062416937096),(1960,896339318646771018263444283420),(1961,166033839439910),(1962,16376103021),(1963,1121528813870227632),(1965,113648177664750485859344414),(1968,515036255462066339858967806088),(1970,1504246261309030431),(1971,193520154042445),(1972,1117024662808625240),(1976,396360749754302478),(1981,1121528813870252205),(1984,9150666050928169386062),(1986,1080977170870697999),(1990,58827831918618),(1991,846853145309220564801958363154),(1993,12765664862997775466522),(1994,1085462078800461854),(1997,119856431841329),(2001,75264635367604908268863694),(2004,1121528813870317737),(2005,1058470170803470504),(2006,177),(2008,157232243359761),(2010,136903694917801),(2011,8486322015906839584791),(2013,1080966170586767418),(2021,9150310227519171952656),(2022,463914196288331787),(2024,14905446625006609326090),(2027,32437673631758),(2031,104576326557677776622018591),(2032,3547153),(2033,1966224),(2034,8670987641972487307402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee42cf8a0100b5 0xaa46a2437b86f6 0x2d245f48df500b6 0xdb41f3837b157a) (w 0x31944e08dd286f7 0x1c344dc8566871b 0x44148de50a92 0x714782889f00ea)) (q (w 0xd4c0c240018672 0x116415086cd0ad6 0x6142098df4830b 0x3c140008c651382) (w 0x1fbc1bd8301038a 0x4b4466825b1c22 0x13d419c8075113e 0x38443f7825b06f6))) (q (q (w 0x1d409688cd113e 0x124c37c40018672 0x42417282c98592 0x1b6436e8f8d181a) (w 0x2184180800102e2 0x23340e28f05113e 0x619c8075025a 0x19a44cc83b91379)) (q (w 0x444361854d02e2 0x39bc17d835301ee 0x227c03a80011112 0x172c5fe40018672) (w 0x31944e08b9086f7 0x2c4c24089aa874f 0x17c6c08827167a 0x13d41df837b074e)))) (q (q (q (w 0x1d40e283750bde 0xe9c10343bb8002 0xeec41e87eb0e32 0x1de2103c00100ea) (w 0x26c1498e0715fa 0x3a4422a8f2f175a 0x17bc27a83bf13d2 0x3c1408af48777)) (q (w 0xa0623682470542 0x26c1c681f51971 0x3a4422a83bb175a 0x2de4311828113d2) (w 0xefc1bd85ef184a 0xe362bb886e8503 0x18cc55782a90809 0xdec507860d175a))) (q (q (w 0x15243e888388553 0x114c1f8853509aa 0x1b6475c807d1416 0x5c40be86dd1cee) (w 0x40e282070502 0x96c0d743bb80ea 0x16c36183530f2a 0x1c6476c8bad0526)) (q (w 0xeec1e48c65080a 0xa040be82a9076a 0x41c681c5040e 0x30340d742a980ea) (w 0x91c333869506a6 0x81c0be82a908ea 0x1d4000838d038a 0xb9406382c88003))))) (q (q (q (q (w 0x7141ba40758db2 0x262a000c001035f 0xa4c79742078db6 0x27c43f9828b08ea) (w 0x854170883d04b6 0x17dc2ba88eb1972 0x180c5d488f08517 0x1ddc14e81a88553)) (q (w 0x3bb472b87f306a6 0x3334154845908ea 0x1f453441a991e2 0xaa62d88455042a) (w 0x25d43b08189097d 0x5c40d482e112fe 0x228c47281c50516 0xce400088c511e2))) (q (q (w 0x5c466687d08517 0x228c0e2828b0502 0xce400088c511e2 0x13d410a81b88003) (w 0x6e62f78cb91922 0x3ba472b83d70e6d 0xa064788869199a 0xa0a000c001035d)) (q (w 0x32d4476428b8aba 0xa2e32f828b0673 0x141c471438d8002 0x13240d240b7816e) (w 0x13b4488811d0962 0x264a08ec35303c6 0x6fc0b841a5854e 0x3dc03e80870402)))) (q (q (q (w 0x13d42f78e9e837f 0xeee000865e854f 0x80456d84151e6d 0x1b740df86d887af) (w 0x6fe0be843b0b1e 0x6fa1ebc3d712cd 0x5c21fac87911f6 0x100e27a84fb0bde)) (q (w 0xe340008cb507e9 0x419c43f58776 0x341c45843f587ea 0x1b6221ec2a7080b) (w 0x21b446740b7816e 0x3d2c40c446d9186 0x2ccc58e824d01ee 0x277c3338bfb165a))) (q (q (w 0x2db40b88e89073a 0x2b6c22b84e5044e 0x2d8c48582f308b2 0x1dd420a8cb31502) (w 0x11c2bb8ab916ea 0x303403a8206844f 0x230c113890f1f1a 0xc042c788ad10f2)) (q (w 0xe341fa8001196a 0x22b203ac0010672 0x27cc6834207887a 0xe340008096844f) (w 0x4440b143f580ea 0x1b7436c807d01ee 0x13d468341639136 0x44436c443d8bde)))))) (q (q (q (q (q (w 0x58c21e8171044e 0xeec03a838d07ea 0x156a000c0010672 0x1fac436808319b2) (w 0x1d64bf873f113e 0x5e40ba832b05e9 0x94c3ee897f0e7e 0xa5414c82e113e2)) (q (w 0x1fd42aa840110da 0x64c14e87ef0ffe 0x1db43d98075154a 0x163c0e28e3b1cee) (w 0x185c00085e10a4e 0x2a54263853c8107 0xa4c4d18ce500b6 0x227c43681671272))) (q (q (w 0xa1c537416385c2 0x14f473881670396 0x2a5434b84c706a6 0x268c3018e9900b6) (w 0x20c0b182e112ea 0x21b446940838002 0xbd6041865e82c7 0x64a1c6ccb5122d)) (q (w 0x318a1ddc2f50126 0x1df42b88d470cb6 0x1dd400984a9025e 0x2b4429e8d910902) (w 0x163c0b3817902ea 0x23ec43c81c50bc2 0x41dd886d01c2 0xe3465a82f50106)))) (q (q (q (w 0x20e04182830106 0x20c0d9c1b30001 0xfc43a08ad285eb 0xeee14f85f11272) (w 0xb844f882530335 0xeea0cdc4fb0126 0xeee049891708be 0x66a1fac8ef07c9)) (q (w 0x5c40cdc4fb1e2e 0x163c59f858707ea 0x15dc1dd80010aee 0x1a8a17ac2f50106) (w 0xa8c1528089011e 0xa0a1ddca050fba 0x20e04182f50366 0x180c228860717b1))) (q (q (w 0x40d9c0630822 0x11640bf42f58106 0x13d46db817f80fa 0x10442f783d7138e) (w 0xfd617a838c87af 0x14fc728817f0a29 0x32d40318411037a 0xfd41eb817109f6)) (q (w 0x5fe000808305ea 0x60a1ebc45105bd 0x32d404b41838222 0x20c0bf82f507eb) (w 0x20e00080830d02 0x1ee20bfceaf113d 0xbd60c8853d159a 0x226c41c82c10dfd))))) (q (q (q (q (w 0x1ee458f443d9162 0x42ba8be91346 0x131c63a44518106 0x11444d18b1f122a) (w 0xcfa228c0830002 0x388c38b870714e2 0xcfe458816d06b2 0x11de4c989470519)) (q (w 0x245c5388093053e 0xcac534448f91a6 0x5d414f88fb121e 0x64c129840102f2) (w 0x24c43685630aaa 0x1db417089f10b1e 0x123c32f82831c76 0x2d1a195c4510106))) (q (q (w 0x252228c5810b06 0xfc429e85e702ce 0xed402d8d5b0942 0x3f843ff84750552) (w 0x244c4588bff14e2 0x1e8c43b82e113e2 0x2ad4031857516ea 0x25604180011cee)) (q (w 0x124664885cb072d 0x1ac42488b8f02e1 0x25444d87d90582 0x25604185751162) (w 0x18c65c887703e9 0x13ec3e841f596ea 0x7d40b880950923 0x404185750656)))) (q (q (q (w 0x9cc32d82ce8937 0x28141bc895314aa 0x163c42e82a712ae 0x17bc0dc8040854f) (w 0xb3e24881708373 0x126c15385750372 0x185c04a82e10e42 0x6f204ac32b0106)) (q (w 0x40318b75196a 0x20c2ba832b012a 0x13e41d784e0854f 0x14f468d87310902) (w 0x32fc00c81670952 0x226c08881bb0f8e 0x25fc3aa89f71102 0x225a00cc7d90d62))) (q (q (w 0x1f6427d8183044e 0x5c415382070032 0x42c7809512ce 0xcac21d80830aea) (w 0x8c42e484488033 0x14f4250824700b6 0x220a04ac9a3031a 0x30440498a931e7e)) (q (w 0x30d42f44183894a 0x39dc0b38ab514e2 0x234c489856d10da 0x20e20c6c0010106) (w 0x2af40b68dc718ca 0x640c68b4910da 0x20c24788d31162 0x7d479b8b36831b))))))) (q (q (q (q (q (q (w 0x29a20ddc063094a 0x8542f4807d0f26 0x11c42d783f108aa 0x7d61da85c9073e) (w 0x17e42cf86310325 0x114c66e844f00fa 0x1ffc1f88ab508ea 0x29c441e82e91cee)) (q (w 0x20c48988b10ada 0x2e145ba87a2840f 0x38dc2f4422780c6 0x26743cc81790952) (w 0xc5c11242319272 0x290401a8459024a 0xa9e67485b30786 0x1f452385fb0461))) (q (q (w 0x33a42d9824d054e 0x27ec3d18ee70026 0xcfc41c8a71053e 0x89c2b68207122e) (w 0x63421d80630376 0x220400c80010a4e 0x63604189131162 0x129460182fd0c65)) (q (w 0x158a103ca050526 0x410381710222 0x234c0c6889b0032 0x4445818170840f) (w 0x3da41dd84f501ee 0x44698207122e 0x22c444089030032 0x1e9a103c18d1136)))) (q (q (q (w 0x8c65d8822782ce 0x1e8c5968c971861 0x18c29e89fb02ce 0x2cdc07b85ef09ea) (w 0xebc7c7424d894a 0x346c398874f09f2 0x4c0b381750952 0x5c43d181110f8e)) (q (w 0x9344fb875513f6 0x18c3a1883912fe 0x63444d82070876 0x149c2c788811162) (w 0x8220c6c0010032 0x5ac087845d0a96 0x362c693840102d2 0x3a7c049886d0ac6))) (q (q (w 0x4413818302e2 0x2174452818d0032 0x1d20b4c083113e 0x172c1bd847d1b8a) (w 0x5a44e08a93074e 0x1d604180010032 0x7142528f1100d5 0x3ab472b4169913e)) (q (w 0x22b422f816902e2 0x400c889f00ea 0x60c0004075831a 0x30320b4c0190106) (w 0x233456782079bca 0x20c0e281690413 0x3b5c3d3416980ea 0x2ebc04181690306))))) (q (q (q (q (w 0x5a600c8001094a 0x8240c1c58f0335 0x5c2104c083038a 0x60e0c681690306) (w 0x20f422c84130fdd 0x31940c188c91bea 0x5a40b882091382 0x5a600c818d00ea)) (q (w 0x1ac22f8fd71069 0xa7c3ca41838126 0x2b3c6f288cf04b6 0x8260e28183119a) (w 0x1f5c0fc81fb0d75 0x2ebc10484a513f6 0x66c1414209894a 0x42c7820902e2))) (q (q (w 0x1d40c680190106 0x2d2c52a407582d2 0x1d603a81ae82d3 0xb3a0cdc56d0c9d) (w 0x3445d841bb8376 0x1d40dd800081a3 0x243a000c019031a 0x3d4c43c40199a0e)) (q (w 0x40d7407583da 0xed423889bc8003 0x6ee27d80d0831b 0x129427980f70461) (w 0x168469e4209877e 0x8c60e5818f04a6 0x9364518f07113d 0x81a153c5df11d5)))) (q (q (q (w 0xf743cd420790da 0xacc0e8842b0026 0x27e47b383f9028a 0x227c45888ab110a) (w 0x38ec3b688a310ba 0x233217ec97f13ee 0x25fc4fb88eb134e 0x1a406f8b868657)) (q (w 0xcfe1af869481bf 0x13b406f8007184e 0x37e06f8a1a873f 0x284c2fc8ccb1989) (w 0x1c6008b0d04b6 0x13d44ab845901be 0xcac57080f7073e 0x15ec2a9897f13ee))) (q (q (w 0x6c4988ccc81bf 0x6e4bf89f7038a 0x21c1e78e310761 0x1d5436e81410916) (w 0x349c3ec87b512fe 0x65c462432b92ae 0x624195886911d2 0x25fc3b089f7038a)) (q (w 0x43c3ec87b511ae 0x40b8801b0212 0x37c000857b0aa6 0x38d419e401b8002) (w 0xbf400d888d1112 0x25fc73b8761156a 0x185c000857b0aa6 0x37e2bd886e8037)))))) (q (q (q (q (q (w 0x2f2c43642fd8002 0x221415980050836 0x81a1cfc89f1162 0x81e0e288cd159e) (w 0x240c4898c9d1a79 0x1400f82b307ba 0x14fc1f8841b18da 0x59c0bc81750326)) (q (w 0x1cfc2b1886d0126 0x1f643da8e3112fe 0x15bc5538cc2874f 0xe9c46688cb04b6) (w 0x2c7c24087d90f6a 0x6c4d182fd073e 0x195c19f439f8002 0x2d4458f84810c7a))) (q (q (w 0xbf43ec87b5073e 0x6e000801b1346 0x2da19fce3d0b25 0x37940f7882d105e) (w 0x10f455888db0e86 0x1d84180805f049a 0x2de17086b712fe 0x32f4391826d1ccd)) (q (w 0xf145028379195e 0x22c445588a913f2 0x228c452885d113e 0x1e0c71d87170602) (w 0x473b8ab50fb2 0xcf205bc0b70356 0x9364bf876102fa 0x152058c0b11189)))) (q (q (q (w 0x93447488eb0126 0xc0405b80b10602 0x1560008e77156a 0x1abc16585ff0e75) (w 0x18fa058c35b03fe 0x2de388865b05ca 0x32f413985010162 0x28141bc85550fa2)) (q (w 0x227c45888a913f2 0x1db438b88a510ba 0x1f643da87831c76 0x190432b8c74849b) (w 0x1f643da8b1f0902 0x1544d1824d0582 0x185c000801b05fa 0x2d8418f841c8037))) (q (q (w 0x1fac23a87c31d02 0x22c41598005107a 0x36040b7882680ab 0x5be451885d114a) (w 0x141c0b781ab016d 0xa4c13980d50a02 0x22145028cbd06f2 0x2174452801b00aa)) (q (w 0x1c844fc88a91156 0x1ed43c188b105c2 0x2de00082fd0fb2 0xfc40b7cadf0f75) (w 0x3a7c34b85f90bc6 0x268c1bc87d106a6 0x39dc3908ab5016e 0x22c445589f905c2))))) (q (q (q (q (w 0x2de17e801b0002 0xba42f1842b04ad 0x93636c86dd002e 0x3941ec84d30a19) (w 0x255c25a85970312 0x115c22c8247073a 0x9341f883fd08a6 0x27dc3b08783156a)) (q (w 0x39dc762807d002e 0x1b644bf856f0fb2 0x2434489817d0dba 0x714481888111e2) (w 0x5c20c4c6170002 0x115c22c83c11b16 0x273418a841d08a6 0x3e6c0c94257800a))) (q (q (w 0x95c03e809b1316 0x624159897f13ee 0x2dc17e801b0002 0x165c2948a9e862b) (w 0x11641ce86b512ae 0x9341f8845308ae 0x3b143c187b5156a 0x10c403e87d91cee)) (q (w 0x223471a889516a2 0x7140c483151126 0xbf400d86170002 0xb045bf424d816e) (w 0x1a6218ac2e10d6e 0x23a4375856f0cea 0x5c427a80e3062a 0xa4c07b811101aa)))) (q (q (q (w 0x281417d87830f6a 0x40c482c10fb2 0x2dc12682fd0036 0x244c53882e88313) (w 0xe740748236849b 0x46c22b87890e6a 0x42403e804f07ba 0x2f2c5d881cb021e)) (q (w 0x185c1f8816f02e2 0x220448185270876 0x1f643c1897f13ee 0x2434489856f049a) (w 0x204a074c9a30002 0xf240f180ef136e 0x136c40b84811b4e 0xe7427d8df90c1e))) (q (q (w 0x115418981711426 0x11d43e1809b1d02 0xacc003883d0ff2 0x1d5471d81c5112a) (w 0x13d4246411b92fe 0x2c8a11bc2b31a42 0x1045a884eb0902 0x1f40e680f7046e)) (q (w 0x3974123839b08aa 0x25fc4fb8e3b02ce 0xaca11bc7d90f6a 0x2abc5b84137826e) (w 0x2d442f185f90d22 0x72c07b807d026e 0x25fc4fb82371762 0x216a08dc11b059e)))))))) (q (q (q (q (q (q (q (w 0x11645ad8d5b0566 0xfc40b781711b16 0x46e03189a30236 0x178c2f3825f124d) (w 0x5c42fc816f07e2 0x8d434b80e3020e 0x1f4417d8b8f003a 0xc0c1a9835506ae)) (q (w 0x46c1608a0506f2 0x39dc38b86b1156a 0x268c0008e3b0fb2 0xbf405b818901d2) (w 0x196c0d8401b8036 0x28141bc8f0d0a02 0x38ec38b87c1080a 0x217445888ad1146))) (q (q (w 0x2de00d8001114a 0xa2a074c86d0505 0x341c116411b8036 0xb6c0b888d709f6) (w 0x5be3ec87b50566 0x5f42d088e50d4d 0x62414481ca8313 0xd5c0f6801d046a)) (q (w 0xde418182fb06aa 0x5bc05382c1140a 0x27dc71d8717071a 0x43ec86b112fe) (w 0x4242118d5682df 0x8b600b8d131fbe 0x2dc00d816f0235 0x1e9428080ac816f)))) (q (q (q (w 0x229471d817f1e2e 0x1784456889f08be 0x4454801b071a 0x405b857b101a) (w 0x3e146a18230815b 0x1c5c0e282b30026 0x27c44bf89f71c76 0x42ca88fb05c2)) (q (w 0x155428082128237 0x114422f8f17193e 0xe3465a811a82df 0x15ec40680ad0036) (w 0x2812056c001016e 0x14e42408c9d04ea 0xba42f283f1084a 0x24244878f0f0ade))) (q (q (w 0x32d473b8ab510f2 0x242208dc0010cbe 0x2b408d417f996a 0x261200dc0b70036) (w 0x197417440ad896e 0x1ef425d83330bca 0xd541ab86af0f42 0xa6a05bc7d90f6a)) (q (w 0x281405b823b046a 0x4ba08dc56f1cde 0xb2c3cf4235809e 0x10841ea8d3f0a02) (w 0x217a11bc6b51a4e 0x78c490848503c2 0x3c843f5889f1202 0x6940b784f51d3e))))) (q (q (q (q (w 0x59c19f88c3174e 0x1db445488b100be 0x17e2f08e3b0f4a 0x2b8470e86c1022d) (w 0xacc009846f03b2 0x25fc39f89f70602 0x229444f83f90166 0x5ec45488b110ba)) (q (w 0x2ce00088a302ee 0x2e4c02d801114e9 0x13d474f8eb50d86 0x1541bc87d106a6) (w 0x1c5c458801b0166 0x22ac00085791c76 0x3c3417581b080ab 0x2e9c2808a0506f2))) (q (q (w 0x217445280551186 0x1c5c45188a91162 0x6c02f8e3b0f82 0xd545d940558002) (w 0xacc00980930462 0x10041bb405f93e2 0x1f440e3851d0a02 0x155402f8e3505f6)) (q (w 0xb84472886902f2 0x27dc71d876d0e2e 0x1fca02fc17d12fe 0xacc12b883d0136) (w 0x86c18140b391e2 0xd5419a810d0312 0x28141bc82fb04e6 0x38ec38b817d10d2)))) (q (q (q (w 0x3c1208bc7d90d62 0x71419f805f0166 0x23c447481171c6a 0xe4c45d405f82fa) (w 0x5c44da83771912 0x13ec28085071ad6 0x168402f88ed174e 0x21a415980050026)) (q (w 0x23a408b8e3511ca 0x402a817d11e2 0xe7467940138036 0x5c470e84db113e) (w 0x14fc3d3848107e2 0x20f422c87eb0a7a 0x22a415989d512ae 0x1564bf87550e7e))) (q (q (w 0x1f442bc86cb1d3d 0x22c400d80550b26 0x1560008e3b0e2e 0x22c45d387a71d3d) (w 0x44548055115a 0x323c18940558036 0x38743ff88d307ce 0x25fc39f890d107a)) (q (w 0x2ce123845480bf 0x2704632805f1b8d 0xd541ab806c80bf 0x240c5388219053e) (w 0x5d448e88d30822 0x245c4bf873f07e2 0x1e9c24f817100be 0x2f2c41c83f10a7a)))))) (q (q (q (q (q (w 0x17e0b68167121a 0x45e15989d50fa1 0x5be36585930af1 0xf3c13584c112a5) (w 0x109c29e848109b6 0x13ec6c58e410612 0x5b429387a702e2 0x1d5471d87c10eda)) (q (w 0x59c02a805f12fe 0x4e000801b0026 0x117c2de81c71655 0x191447a405f89f6) (w 0x5de3018a950d2e 0x135433e85b90b55 0xf7425c874b092a 0x10ac29985350006))) (q (q (w 0x1fac23a845307e2 0x7147d88f11010e 0x38ec3e0885d114a 0x72c00b807d0ec2) (w 0x22a45d8897f13ee 0x69621b81708313 0xa9415182eb05a1 0x28147378ba71e1a)) (q (w 0x38ec3e08189115a 0x217445280130036 0x228c00088a91162 0x2a8c1238b3a8313) (w 0x25b4690836d00d2 0xc4a034c067027e 0x91c06981b18766 0x1a4069c57911de)))) (q (q (q (w 0x26da0f0c16300d3 0xf2c02d8dc701de 0xf344e08c6503c6 0x3ae41e385ab1072) (w 0xf7423a831f08aa 0x21c46987ff103a 0x5c080810900fa 0x2ec436e886d107a)) (q (w 0x220448181e102e2 0x6c2077c38d11e2 0x1f40b180b3048e 0x1d0c41c89010dba) (w 0x5c44788a8b103a 0x3bc44d8bb10222 0xa9415186a282c7 0x1ffa0d8ca050112))) (q (q (w 0xecc02d8937070a 0x56a0f0c0f70132 0x6c446981e114e2 0x5c44808163122e) (w 0x43403e8839103a 0x1d0c54589f10222 0x226c1708bb10dba 0x220448688f101de)) (q (w 0x4c00d80011206 0x1403040ef8312 0x16c2168b891826 0x1a5c61186671426) (w 0x1863018177152a 0xd541ab80c70159 0x96c6068f8d010e 0x233446388610396))))) (q (q (q (q (w 0x2ec443689f71196 0x1eac03f40ad92fe 0x21840e58eb91cae 0x42446588c5118e) (w 0x1db44fb8783021e 0x25fc3ec8bb110da 0x1842b681711c76 0x18630b80ad0aa6)) (q (w 0x395c4e684591425 0xf7c509407f8566 0x1f4301807e815b 0x1fc12b82b280ff) (w 0x1db44fb81cb00fa 0x1a40b88e3b12fe 0x1e1c23e406180c2 0x13d475a84f100b6))) (q (q (w 0xde414987d106a6 0x1a671d8717140a 0x400d8061035d 0x180c05689a880c3) (w 0x3bc03080e880ff 0x2962056c0130312 0x193415a85eb1a9e 0x16c24086670ca2)) (q (w 0x11541ce83b709b6 0x395c22c8cd516b6 0x1db409b817109f6 0xacc4bf87551c76) (w 0x72c03e813682b7 0x620b1c97f13ee 0x2c1c27d82b51f1a 0x56c2bc816302e2)))) (q (q (q (w 0x72c03e82b3000e 0x184056897f13ee 0x400d818901de 0x1841fa40198026) (w 0x64056818901de 0x342418940198026 0x193442f80618cce 0x114c2bc8537170a)) (q (w 0x1fac03184750366 0x1f40e28fb11e22 0x71478840ad8396 0x35c13f885e81df) (w 0x3bc0d28063094a 0x27dc0e580ad115a 0x22c4454805512fe 0x6c00c80130002))) (q (q (w 0x180c6118a1280ab 0x21b408b88d2815b 0x9fc0fc86ba81df 0x56e5c28063094a) (w 0x3e3460686f91a29 0x220448981638926 0x25fc4fb81cb022e 0x56c0b88bb10212)) (q (w 0x45e18081b30af2 0x1954326806103f1 0x3be08b80ee80c3 0x3a413f81fb02b5) (w 0x1e9c06b853900ca 0x3bc0744065894a 0x136c65a8e8881af 0x29fc29c839d0902))))))) (q (q (q (q (q (q (w 0x1f44bf87550822 0x58c48740e982e2 0x35c0748cb510f2 0x72c03281710212) (w 0x3bc4bf8bb113ee 0x6c00080550602 0x2e9a02ac0190026 0x5bc58188ad09ea)) (q (w 0x22a4442811102e2 0x3dc00d80011162 0x140c205857880cb 0x240425286cb172a) (w 0x3fc41c8171103a 0x3dc44d87430222 0x1f1c4f987d081af 0x25fc4fb816f02e2))) (q (q (w 0x38ec38b806501ae 0x6402a80131762 0x140a074c0010036 0xd4c20585eb04fa) (w 0x2c0c1bc85790a72 0x225a077c4a50d96 0x5c43e38fb7086e 0x19406b80e901de)) (q (w 0x1c5c00d8019038a 0x25fc4fb80f71c76 0x4c00080551762 0x129464680ac8003) (w 0x395c22c82de8027 0x6e5e581c88033 0x84a02ac3f90755 0x360a032c387084e)))) (q (q (q (w 0x3a62e380d79f5a 0x19ac1f340ef8002 0x45e30189a90d22 0x56e09a8f3100b5) (w 0x2f5414789811bf5 0x39fc18e81e9154a 0x8f4314848902a2 0x3c0430684350526)) (q (w 0x2fb40ad83951eae 0x74c10a85c7038a 0x1f5475f41518002 0x13bc05d8bb51652) (w 0x28c415640bb8b8e 0x2ea0adcf7b1652 0x4077857502a2 0xd8c62d8dfc82a3))) (q (q (w 0x58e2e38f7b0826 0x58c1f3843f09dd 0x15d40a881638b8e 0x3a077c00101de) (w 0x3c040ad824308f6 0x2a445068f7b1652 0xf8c03c400f8b8e 0x28340078bdf0d22)) (q (w 0x407785c70cc2 0xd8c3328374801f 0x3bc0e28f7b0826 0x2bea03cc00f0002) (w 0x102408980af000e 0x171c3438c7b0ffa 0x198c470850f098a 0x3bc007807907ce))))) (q (q (q (q (w 0x1e67f1800f8002 0x233c43c88fb0275 0x202a057cbeb1186 0x2d5407b8829023a) (w 0x3c1436c87431516 0x714057845f113e 0xa7c35e40af97d6 0x1f46b38f6081df)) (q (w 0x117c7828df501de 0x42e78459038a 0x373c03c800f08da 0x2a146888129189e) (w 0x40078079015e 0x269c2b2804c81df 0x25fc4fb865f1d72 0x1ed446b858f17d6))) (q (q (w 0x3bc026c1710fb2 0x230c43640ef801e 0x35746fa411388be 0x4d46878829052e) (w 0x2fac089889f07c2 0x19fc27a85cf08b2 0x44e077800f0002 0x235c32f832b17d5)) (q (w 0x61c3da810f0212 0x13d408981710fb2 0x159a077c00f01de 0x3e407283dd0b56) (w 0x23436789b91262 0x1af438b871f010e 0x227c4308f051016 0x119414f897b118e)))) (q (q (q (w 0x11b4089c1c508be 0x3c000812917d6 0x19ac488805b083e 0x3be00080ef0d0a) (w 0x3c07780af1509 0x118c089407980f2 0x145c0078beb08da 0x3c026800100f2)) (q (w 0x20240fe8f16809b 0x1e604988a5115a 0x13c433583110d11 0x1cf4222839d11a2) (w 0x19cc03c89a70daa 0x24c09484d30b1e 0x1e426c88ec80f3 0x1e426c88ce80f3))) (q (q (w 0x25d44bd8f3880f3 0x24c7b287410e42 0x2b84072894a815f 0x21c04686cf1372) (w 0x25ec35e87170e3e 0x2184782880b053e 0xe7420f80af119e 0x1a1433588d100b6)) (q (w 0x71403c85810b66 0x3dc203cc1291222 0x25ec0e288c31f0a 0x13d44a587770e42) (w 0x70c0d6407980f2 0x3d9471888c51e0a 0x7144ab84d709aa 0x1f643da88d70e7e)))))) (q (q (q (q (q (w 0x27dc5708109021e 0x163c03c817112fe 0x4007804d035e 0x1e6152837c809b) (w 0x243a046cfbb113d 0x1b8c09a8f1300e6 0x2be46783010b1e 0x139c58e83210ed5)) (q (w 0x1b8c61689c11aaa 0x2bc0b88eb912fa 0x11e0be8661008e 0x118c37185170225) (w 0x20a44e084e6815f 0x5c475c8549185a 0x234023845f015e 0x2be3308d0517d6))) (q (q (w 0x26fc4138ef30c01 0x3960e288a31e22 0x39465a804711d9 0x11e3308d05015e) (w 0x1b8c28b81611031 0x28c08880e6815f 0x202a051c0af02e2 0x180428b8353124a)) (q (w 0x3740b840af8dc6 0x5f4051845f015e 0x28e5428beb011a 0x13d41a98bf706f1) (w 0x11c05186e30c02 0x3e000800f009a 0xf74023c3a918d9 0x3d9c0a281d10f36)))) (q (q (q (w 0x1db44fb873f156a 0x25fc1fc8e770856 0x227c4fc88ab1c76 0x46a026c85d1152) (w 0x21844668e77156a 0x433988cb118e 0x1340be886d0147 0x1362bd86170aa6)) (q (w 0x1b8c54a8579106d 0x3c02686610dfa 0x46c475404d8002 0x228c30b86730aa6) (w 0x23a42bd88e510d2 0x3c0008e77156a 0x31040ac40af809a 0x334080880f0646))) (q (q (w 0x231433086fd02e2 0x18142e8830c819b 0x12da06ec6330c6a 0x332072c17902ea) (w 0x4007804d015e 0x2be2ae865e809b 0x3e40ce83570895 0x328c4058e231a86)) (q (w 0x38ec36c86dd0e2e 0x2bc46388cf10c2 0x5141ee40cd8cbe 0x27dc1e883a90856) (w 0x255c22086b507f2 0x227c04688ab12fe 0x236452885d1152 0x33602680cd0001))))) (q (q (q (q (w 0x23e40ec85d50281 0x13c00b8109045a 0x1b6436e8ec50a8a 0x197c0be8eb91fbe) (w 0x25fc3b087550bc2 0x122c3ec87b51c62 0x83c1d1814081cf 0x4240ec83d30baa)) (q (w 0x3b142a2804f002e 0x3ae47ef86d90dba 0x38c4073808d02fa 0x1d543b087b511ae) (w 0x5c4245897f0fb2 0xce4026800f019a 0x4d4371404f809a 0x534405408d80e6))) (q (q (w 0x157403986e31d52 0x432f808d02e2 0x1c2a039c04f009a 0x17e41a983210706) (w 0x233c45786010a5e 0x2be2bc8aef015e 0x2ba066c8370dc5 0x134000800f00e6)) (q (w 0x6bc0268339009e 0x28f41bd82f2801f 0x156c7b283f1073a 0x1fac22c89390e82) (w 0x45c4d48c5b0526 0x4d2026c5c71b06 0x8ac65d404f8816 0x3c44026800080e7)))) (q (q (q (w 0x315a026c89f038a 0x169c1ce888309c6 0x39e2e380af8aea 0x39c05dc1630175) (w 0x227c0e285751e22 0xd8a026c04d0002 0x19943308c2d1a0a 0x197c000804d01cf)) (q (w 0x13d40d3404d801e 0x1ddc7b2894b073a 0x1c8456440ef8e82 0x26a4149845901de) (w 0x24c05786031b06 0x15d405d40af8b8e 0x2bc05dc5c701ae 0x612057c001001e))) (q (q (w 0x4d4780842d1796 0x2bc05d83f709ea 0x134000800f038a 0x2ee6b382ae815f) (w 0x3bd406bc4171479 0x3846278d110eea 0x4d433f89fc81f3 0x7ec06b8dd28213)) (q (w 0x42462789ff1a22 0x31ac07c40d78b9e 0x102c03b84388227 0x117c08981350c12) (w 0x44e62d84591abe 0x310c582829f0331 0x72c07b8167031e 0x1c844f889751d3a))))))))) (q (q (q (q (q (q (q (q (w 0x44c03580ef0932 0x40078093009a 0x3408f82f681df 0x2cfc13c80f91f56) (w 0x173c08480d71a22 0x3c04980ef0b9a 0x7946b240ef8002 0x2ec3ba82f500de)) (q (w 0x357c22f80e117ea 0x15d45b78ca308b2 0x40e285cd027a 0x15c024812280df) (w 0x14fc56881e500ba 0x3c3c3ba840d05ea 0x2fd405d84d9038a 0x129c000813d16de))) (q (q (w 0x1734037806b001e 0x3c0498ca30b66 0x405780ef0aea 0xdac0f280208093) (w 0x4f403b86130d2e 0x15e2898c588043 0x357c22f80211de9 0x138c187402188b2)) (q (w 0x15c010806b0b4e 0x15d45b7804918b6 0x714651809301de 0x860578001001e) (w 0xc8c0a68d9102bd 0x2e456b881912b2 0x158c0c7855f01ee 0x38ec38b861b0126)))) (q (q (q (w 0x27c44bf873f13ee 0x3c000817105c2 0x8443680af009a 0xd04206813c8093) (w 0x3844b2853f17c6 0x135c2b1405782ce 0x117c78b8451028e 0x21b429381c500ae)) (q (w 0x5b40b88e3b0f4a 0x4010804910da 0x86057804d001e 0x42413c8d111be9) (w 0x2ff2024c5cf01ae 0x37d46f78609095a 0x105c29f8a3d0f9a 0x13c6ad405798b6))) (q (q (w 0x2dbc7d5404f93fe 0x13c431841700ae 0x126024807318b6 0xbfc34b86131be9) (w 0x2dbc467813d056e 0x1242ba8bed0aea 0x17ac5b78df48093 0x19b443d891518ce)) (q (w 0x2b5434a86971286 0x1c5c71183531bca 0x8446780491c76 0x1340078001015e) (w 0x40a186e28043 0x102c2c386e28093 0x15dc5b78aef1f56 0xc6402e8154809b))))) (q (q (q (q (w 0x9c429f81a3117a 0x3d1421783231382 0x1dc428f84e7055e 0x22bc5498c2d027a) (w 0x1984682804d038a 0x13e00086e309ea 0x1984027838f0c29 0x40738001009a)) (q (w 0x12600780210092 0x17e462d85b30e15 0x18044578df506a6 0x233c3308d05185a) (w 0x4010804901ce 0x178c1738b4c8043 0x12041f8863d0c86 0x22ac4fc853d0a7e))) (q (q (w 0x185c72e83e70dbe 0x1263ec87b510ba 0x387408783f30ba9 0xa540248171032e) (w 0x3143f582930532 0x20f449c840102ce 0x714788886d0ac6 0x1cfc170885d114a)) (q (w 0x39dc55a88a912fe 0xd4c56a854c8093 0x349c1c5854e809b 0x76427a87690d56) (w 0x31b41ce801f09e2 0xa54129853f07e2 0x5e40ba80f70532 0x1cfc4f8816702da)))) (q (q (q (w 0x158c0c984010e2e 0x38ec4bf82e110da 0x13e04980490a4e 0xeac483822314d1) (w 0x11bc372853f07e2 0x5d4087829903e6 0x1e0c4f8816702f2 0xb8443685630326)) (q (w 0x21bc02781710fb2 0x1242bd83010126 0x13e2ea81968093 0x1260108049001d) (w 0x23ec40c80fd0d55 0x64c14f8299052a 0x24c436856304a6 0xb8438b89f10e66))) (q (q (w 0x12432f80011c76 0x2e43ee40578042 0x13a02ec97f0e7e 0x17408784a911f6) (w 0x27dc20087dd0396 0x116c0a3406f92fe 0x23ec4ac804f0356 0x1a940a3404f874a)) (q (w 0x1db4027845f08a2 0x7641d28e3b0f4a 0x3114037808f0112 0x5fc4bf8755074a) (w 0x5c43ec878303e6 0x149c024865f00ae 0x28a024c021001e 0x185c44f857b10de)))))) (q (q (q (q (q (w 0x12601080490506 0x1740e58cd915b1 0x13e4bf873f13ee 0x1fac6e280dd0d39) (w 0x1ac456845908c2 0x15e25288bf05ee 0x1761d58cd910d9 0x24c454805702e2)) (q (w 0x19840a18fa280af 0xfc4636406b894a 0x8e4279839d172a 0x1cf403581830322) (w 0x1e9c0b381cb0daa 0x15c04984a505ee 0x1744400852e80af 0x2a4c1698bf906d2))) (q (q (w 0x19843d886950af2 0x24c02b8171009e 0x3c02480210002 0x19840a18620809f) (w 0x175a02bc001094a 0x52c273851b0642 0x81c5778b7b18ca 0x227c3d883f70af2)) (q (w 0x3c02480570002 0x13c1418021009e 0x294a010c1af001f 0x13a407b82150902) (w 0x17341dc8c430b5e 0x1a240da8a2c8093 0x397424c84d10c16 0x16c090866b15aa)))) (q (q (q (w 0x4d459f8bed009f 0x30d46364057967e 0x1264241406b873a 0x1c4037c4ed09e2) (w 0x1de114848880e7 0xfa200dc94d0035 0x2262c785ef0a1e 0x66208801b0031)) (q (w 0x15dc2e48d9b08d5 0x118c03286b48037 0xb9416481ca80cb 0x30345d889f7018e) (w 0x3f42047c97f1f1a 0x27bc028826d025e 0x41c08681c70dde 0x38ec3d2806480a3))) (q (q (w 0x179c32b8f5480cb 0x2ad4295852d129e 0x11417440a39cee 0x96c36584a50ada) (w 0x13d42f78928808b 0x2e62ac8088815f 0x2ee50185c516f5 0x14ea06bcf1b0e1d)) (q (w 0x3722013c0bd004e 0x24ec34440dd813e 0x3bdc2bb40e18b9a 0x17bc01e40ef8ada) (w 0x7fa07cc4f509fa 0x19416582a305d6 0xdf403c867906f2 0x1c5c3e085010a0e))))) (q (q (q (q (w 0x212c41d8e3b174e 0x215c42788530b6a 0x2baa032c5e10002 0x16d433e87c91372) (w 0x19619f806480f3 0x3f8c4ac80391141 0xe3403280fd996a 0x13ec0798e5680cb)) (q (w 0x12941f380ac81e7 0x4e30189050026 0x3a3a032c33f00c9 0x16642d98d830526) (w 0x42630187d90f06 0x3a7a03fc07f08a9 0xc041ba410f8072 0x4d41cc805a8227))) (q (q (w 0x176c45641178ab2 0xb843828301196a 0xe741278456823b 0x24243ba870f0142) (w 0x23406e8cb501b2 0x47433086370ada 0x1f643c183010226 0x15fc31f40a180ca)) (q (w 0x35c48440dd8b0a 0x15b4046803d196a 0xc04050811d0c6e 0x28603287d90f06) (w 0x11ca06bc0c7060d 0x11ca08fc43b1682 0x282033c43b00ce 0x1ec405040df81be)))) (q (q (q (w 0x3ca032c0df00ca 0xda45dc40a19376 0x286050859281bf 0x3ce42a803912b1) (w 0x32d4032808307da 0x20e1c68cb51142 0x20a091c7e71071 0xd540b44083867e)) (q (w 0x39bc43c8e89052a 0x362a094ccb5140a 0x32d40948e890292 0x3a82094c301007a) (w 0x124027413b829a 0x1260328083026a 0x16a027c13512b9 0x1a320a0c1351f6a))) (q (q (w 0x304a070c14d01c2 0x18242058697164a 0x15c2b680488287 0x16a024c0650106) (w 0xc0461f85cd1596 0x173c6288b6a80af 0x194041880d00ae 0x34bc160815680af)) (q (w 0x4ec4ae84f50b12 0x15c180803d1ba6 0x20c08981430092 0x2c2c0a68156828b) (w 0x197c160863f0cae 0x20c18087d90f6a 0x1a141bf8686828f 0x48431f85cd0cae))))))) (q (q (q (q (q (q (w 0x197c106860b0582 0x1f640a387b5028a 0x12401e80570ada 0x19408983010286) (w 0x2be407940498106 0x182409a830f0b66 0x15e71d87a50bf2 0x15e02b82791b49)) (q (w 0x3bd409d86f10e45 0xc0461f85b315f2 0x12b2079ce3b0f4a 0x173c2d485a7047e) (w 0x3cc160865e8277 0x3694304813b0bf2 0xc0401e80650106 0x194089805704f2))) (q (q (w 0x27f402740578106 0x24440a0404f8cda 0x2a3c31f40f3826a 0x182409dc65f0582) (w 0x1ed40278dd301e6 0x15b403280830fb2 0x1ed4305813a809f 0x13e2b687d9009e)) (q (w 0xf432f80ef0671 0x12402b8065009e 0x3a43ec87b50602 0x30aa024c0650106) (w 0x3f9402d404f8946 0x20a027c00b009e 0x1241808065164e 0x15e65a890e8093)))) (q (q (q (w 0x1d2032cbff0279 0x272409e407583de 0x4a401c8ad68107 0x32d441a8917140a) (w 0x3a62c78e6f06b2 0x77476a88730019 0x2ab45b588190eea 0x349c22c84f501f2)) (q (w 0x20c47680a30d6a 0x3640b38575189a 0x3be257853c801b 0x28c3c240f395aa) (w 0xf407988ed07f2 0x233c12487fb0072 0x32d441a80d9001a 0x2b140b3835306b2))) (q (q (w 0x3a402b825b1a96 0x1d8417089f10602 0x12408e82c112fe 0xbfa006c65f0226) (w 0x28e50180bb05e2 0x22ba05dc00d0602 0x3a613b80d98bf2 0x3a607483530c01)) (q (w 0xfb465a80fd122d 0x36466e40f38002 0x39dc55a8cb5121e 0x2ec2b6800d0cbe) (w 0x2112006c04901e6 0x219205dc85301d2 0x9e70c8475004e 0x35435f84fb0229))))) (q (q (q (q (w 0x28141ab82930d4e 0xc0c00e80011cde 0xb0439182e10e0a 0x87c4e8401d801a) (w 0x217445288a90e22 0x3e6248803c81b3 0x3646958d930072 0x39bc41e81130602)) (q (w 0xa6414a82e10e0a 0x35206cc1ab140a 0x3ba07ec7eb021e 0xf41408095039e) (w 0x163c30b83010372 0x268c20d80a8812b 0x254162803d0502 0x3140c083dd0096))) (q (q (w 0x34f40ff88db02ce 0x3dc0f6821d050a 0xb046f68d2b01ba 0x3642c780fd06aa) (w 0x20f408986170602 0x38ec3e0897f1372 0x1f643da82e10e0a 0x281414c82950526)) (q (w 0x15d40068e6f06a6 0x8dc661404b8092 0x16e400f85ff01b6 0x338406382b90d5e) (w 0x22ac4fc882719d6 0xc1c181885d114a 0xc04495821f1a56 0x39bc00686170092)))) (q (q (q (w 0x1f643c182e10e0a 0xa6414a8e77156a 0x2c44134095940a 0x72058c85d114a) (w 0x352c4178821018a 0x2c41ac83551bda 0x140428384030496 0x25406a80e30a16)) (q (w 0x26e473780490096 0x34170870512fe 0x281414c82950526 0x1fac08787d0803b) (w 0xf436580d28097 0x3418087d109f6 0x9a04ac0490af2 0x7404a4027813a))) (q (q (w 0x1fcc2a0869681b3 0xe436587f90fde 0x3e408980490602 0x124180857901b2) (w 0x12c1a98e77156a 0x39bc089883d003a 0xf6c6038cdc81b3 0x17245d286350ff2)) (q (w 0x36434b854d0bf2 0x44c02486c30096 0xa4c73b8ab5107a 0x347378353140a) (w 0x22c534404b803a 0x31c0f882e51a7a 0xc0c2c080b1054e 0x29741258481060e)))))) (q (q (q (q (q (w 0x2540b78b93043e 0x1f6402485791256 0x25fc4dc87611cde 0xa54170870513e2) (w 0x140427a8a050532 0x124401e87d10a0e 0x3471d87170096 0x3d4204ac01d0602)) (q (w 0x2c41ac8833008a 0x100c34b824b0bf2 0x1404283803d012a 0x7402587d10922) (w 0x2ad414a829906a6 0x39dc5028e6f1372 0x76024830112fe 0x24469e83550675))) (q (q (w 0x42c469808b1f9a 0xe40ef803d004e 0xc0470b88811206 0xa6414a8293121a) (w 0x29a4091829d0ffe 0x44c18081b71c2e 0x1c5c53889131162 0x1adc38289f11c76)) (q (w 0x34024801d05c2 0xe441e87fe808b 0x76c04e8e4c8097 0x1ffc7e5821501ee) (w 0x1c1441e8d2b1bda 0x352c0b3804b05c2 0x244c45881130aea 0x6ac0228049003a)))) (q (q (q (w 0x22e5d283fe8097 0x28143ff83530526 0x74025883d1cde 0x1c5c0918045001a) (w 0x7600e88b11c76 0x2b1466e82b50335 0x1a5434883530bf2 0x351402d8667008b)) (q (w 0xae4388404b974a 0x281418182730532 0x24617087051cde 0x25612a829512ed) (w 0x2814048835b05b1 0x3430b89f91cde 0x87c452885d0ce6 0x27c404a87d90f06))) (q (q (w 0x22ac454801d05c2 0xc042bc80a30092 0x380204ac01d0092 0x3ea411f80e1026a) (w 0x36846fe879d0c1a 0x2812058c5c70b52 0x36627a89570266 0x171c0588575141a)) (q (w 0x124180809501c3 0x106a04ac01d001a 0x1340548027071e 0x23a401c81df0616) (w 0x236c11881810986 0xa4c14282891a8e 0x3dc3fb883106aa 0x28140f6821f043a))))) (q (q (q (q (w 0x37b441e87e71cde 0x38ec38b81191a56 0xb84382897513e2 0x1f643da82c101ba) (w 0x12400e8095001a 0x12418085790146 0x12418080e1003a 0x222006c01d001a)) (q (w 0x11ca00ec619071e 0x128c29840278852 0x13600680a68093 0x5c46c5845900fd) (w 0x3441f8857026e 0x11a2044c00101e6 0x215c15980890136 0x226000800d107e))) (q (q (w 0xfc42f385f91425 0x362c22c809596b6 0x2ad409b89cd02e2 0x215c07982b31cee) (w 0x214412d800d107e 0x2a600088410112 0x2a403e809b0649 0xb844f882b30112)) (q (w 0x4006883f10ae 0x77c41e87e88113 0x26e0068d2903b6 0x26c054c7e71049) (w 0x38ec38b800d110a 0x255c22c848c8137 0x26c71d889b1a5a 0x26e006808901e6)))) (q (q (q (w 0xa341478259096d 0xa741aa83570182 0x27c3f4837910b6 0x27c404d807d013a) (w 0x22471d82e10e2e 0x34449888f110a 0x27638b85928137 0x255c01e84f51235)) (q (w 0x25422c889b1b16 0x370c19f8e03112a 0x3473b809b156a 0x2241b9808901e6) (w 0x2562fb89608113 0x1a5c40f82691529 0x15b40d4848b1892 0x5c443786030366))) (q (q (w 0x32d44298403012a 0x22442b884112c2 0xfc452640958002 0x96c1df89c70552) (w 0x27c455a8459059e 0x21441708e7712ae 0x2242018841012a 0x13204ac00110ae)) (q (w 0x100c3e8404d86e6 0xdcc044800d1136 0x3f7c19c4089812a 0xd5c19b806c812b) (w 0x8647c980c106aa 0x213c424874d053e 0xfc446b809510a6 0x39dc53d8a0b0f66)))))))) (q (q (q (q (w 0x2d0408b81711e52 0x20340448375004a 0x324a036c65f0af6 0x23445780cd0bd6) (w 0x13d44ab845901e2 0x32d44ac8bc10a32 0xdd4605806d004a 0xfbc49a406d8112)) (q (w 0x186405c84071cb2 0x6fc476409581e2 0x21e447d88530137 0x94078865f196a) (w 0x27e036808906ea 0x105430c81f9160d 0x2bbc0278fab080e 0x15dc3408b6f189a))) (q (q (w 0xdd4012806d013e 0x46c487404f8112 0x1d465a88fb1212 0x39dc1708ab513e2) (w 0x197c02780890ce6 0xd541ab80e480db 0x86412d808f12c6 0x1d9c0f58715053e)) (q (w 0x2e140de87bf10be 0x224012800d00c6 0x230c5ab409f8af2 0x280c15a8cb51e1e) (w 0x22404f865f0af2 0xfb4036804f06ea 0x27e16a84aa80db 0x64c03e801d00c9)))) (w 0x9403181bd053e 0x1960448575189a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,1805962143481282566),(4,98967590600839),(6,1523767),(7,113262181408799),(8,14161666199),(9,614091105937186060726479470706),(10,8702173812785330035682021367529482),(12,71032472508575397955493910),(13,8892389116447519326322),(14,1121523315238363278),(16,13825949727),(17,9187564034427402395801),(18,136903090692231),(19,9187564045424532250702),(20,1080982120619196528),(21,1121515066619011186),(23,1058472920454586482),(24,1085496717980836020),(25,55315034689386229911437448),(28,118208171581585),(30,14362787926),(32,119309226369078),(34,1630437213177995323),(35,12322888955435275247623),(36,1121513417150193778),(37,896341434746435575745216340027),(38,16107651231),(39,1080993117078241438),(40,262474420308425724203454652439),(42,3948067152569081389070),(43,16108044394),(44,1040418382992457758),(45,14228750536),(46,8080137822880460431374),(47,36574175399359793881931803),(48,337600155644457797560260334780218801733746),(49,14698537099),(50,39881586529389225154252820075399045151),(51,1121528814138679482),(52,8892299034009946734713),(53,12323411438968116994079),(54,1080990368299171998),(55,8523382169133892862102),(56,119311441690777),(57,8523382168583398432918),(58,20268843043),(59,1040430481513177223),(60,544997684231733327),(63,74962293205222907065262222),(65,75264487762128769931346074),(68,16644694202),(69,8892371078407831822450),(70,136904970002546),(71,34458333727990772433936410),(72,34760306923974348190793756),(74,616565172479385886147533127795),(75,9150666038282174726175),(76,968387732626915470),(77,326709458124557071362291888093019723022367),(78,27650826475),(79,1121516716020621426),(80,1085497268339941463),(81,1121520564512931954),(83,16107618358),(84,1441251946786152502),(85,7895918115859816964126),(86,74962293205222907535048912),(87,9150553448289477115993),(88,1121528813870399670),(89,1085484072321990798),(90,2621676),(91,492748808054210104164257477494990757494818),(93,9187559525878227419166),(95,72845455256526777952116872),(97,1080967826968477808),(101,75264524646616315769307288),(103,916177787583101432530488442964),(104,986336702744485910),(105,614091105900292572029304561778),(106,132502963298392),(107,1396146124477480979),(108,136905372786905),(109,32342455257716895141478406),(111,6973643971367699456030),(113,8633621225280014852151),(115,1121528813870047346),(116,136896848994383),(117,58830448975883),(120,129207314800774),(122,968386083359498375),(124,14362787961),(130,1396172515172605977),(132,1085496709725569062),(139,616566683599780431486799937651),(140,1974445),(141,7342529416892083051269772156559394),(143,1121528814138835151),(144,136905037021384),(149,391846156621307918),(150,8892389116448660373618),(151,1823976541990764550),(152,986400482003206258),(154,136903762043084),(158,1121528264315732168),(159,132506923507916),(165,9187564036628237844594),(166,136903761952921),(167,6715024713830700933145),(169,1396146124343132175),(184,14362820694),(185,1837523629656104985),(198,8892371093803075444918),(202,106394327545145124940087408),(206,41),(221,986354844686344214),(222,1080984316354281584),(224,968387729405624455),(228,157232243359766),(229,157232243359758),(230,157232243326990),(232,901329760518984575620118863948),(233,1121528813870399654),(234,8523413693780991590534),(235,1058470171944542378),(236,1841990940500246534),(250,596756922039493366207522234410),(251,94018043199622),(252,98416089710726),(253,124804368777350),(256,1040449725315334286),(257,98968060395688),(258,99515601338502),(260,8523382168583599439903),(261,1040450824827379878),(264,132504574460085),(274,62129387012176),(275,120410952581147),(279,126456253825191),(282,14942200488369695350790),(290,1625818158386462726),(291,132505379938511),(297,20267163662),(304,10994736881380184383498),(306,10402127894),(307,1058470170803527819),(309,30226576990133590396829724),(314,490934144315301922),(316,15772434605),(317,289711822990003856170797113378),(321,16107814990),(333,517972787999858726),(336,14564335804),(344,3691298838),(345,126456119214201),(349,614091105199181172742953287795),(350,284758551601791832739608313890),(351,1121525514395394162),(355,11807294340549549907986),(358,517972787932479526),(359,14362820729),(363,102816350888050),(366,950359589014364275),(368,432),(372,58830449360938),(374,4464625538324349788182),(375,98967590625448),(383,16711647413),(386,391843406701387790),(393,9150670554528199868616),(395,136353804386393),(399,1117025214175772877),(406,6912663574),(407,2621457),(415,1974507),(419,120410617651387),(430,827016490425869025852934111246),(431,1548319),(433,9187564043223227007144),(448,1085497266796888209),(459,8523413693780991590568),(464,517972787932512298),(470,8892389089507538174006),(478,1116979579207753758),(484,132504574402717),(491,132506923524303),(494,1751918947952836614),(498,69823546729544850863652978),(499,132505379938449),(502,16107421726),(506,1117024662876241951),(507,136905372663886),(509,212942008510136900825406062598),(512,5302231054),(519,1058472920454709362),(524,72846525289254950921846843),(537,616564870211051010642616639692),(539,66528037625943),(545,20106601902536183983818464085584109591),(547,1504245711217672206),(550,1080990366620844054),(563,202317723697169),(564,10604380190),(571,3221569550),(572,136903627546777),(575,1058470171474780360),(578,968390482009923719),(579,247724370334834713),(580,98967590600871),(584,991319),(585,1823976542863245327),(587,2332739578539273610330769466179618),(594,120410953375858),(601,8671010164368804855922),(603,31133529438102815655477258),(609,1121528809910419486),(615,1121528812796502220),(621,1540279456911474758),(623,1540279456911376406),(641,968390482211733654),(642,299615645461887276137289482254),(644,136903627317362),(652,1121515066552057970),(654,14351814606019314769930),(656,136354006220952),(657,819754099772031030),(663,1121520564110164082),(665,1558296054712582170),(678,132505379864764),(681,1085496717980942542),(682,193522167308361),(683,8486470661086244921458),(688,1058472919313989746),(689,5301854230),(697,891425031574052344718489354278),(698,15705333875),(699,129208120270962),(700,15705358563),(701,15436898419),(709,120410818887794),(710,1121531013564604623),(713,21476810987),(714,131956832059574),(726,1117025214511390835),(735,963883580156223566),(736,13282160193960348811304),(747,75264266311108648865300594),(750,175925820260381),(759,127008090284239),(768,16711647346),(778,134156526633164),(780,1121523315238363340),(783,1121528813870309583),(787,8671010155020405497970),(790,986406528108871734),(795,1121525514999611506),(802,134705409843314),(803,134705409581170),(804,43985767284767),(805,124808731189362),(807,134155586650226),(808,134154512908402),(809,127008760782983),(810,124258908258418),(815,16107651130),(816,16712114290),(819,16443416690),(820,72846304004942792456896626),(823,14295728309),(837,1058466323385409650),(839,1121520566727778418),(856,3449143),(857,16175161405),(858,753744),(861,1017933926738837618),(865,14295728242),(866,8634058098081557733406),(871,3383583),(875,981902925864427635),(879,132506923434160),(881,16711876722),(887,56628540162062),(888,8855256894083166822423),(894,136905372655730),(896,118211795632242),(898,3547447),(904,247606446115881701997610811420),(908,1085494517682217105),(913,3691397142),(926,3481935),(927,3514703),(934,711649014735487006),(936,3383639),(938,3514711),(943,534855082268526168386226962446),(944,3514715),(945,3948013102772724670478),(947,1035908187906162790),(951,1085482420772519966),(957,963870386419859479),(960,941365585442832528),(963,128107534688406),(971,3481963),(979,120410952908914),(982,43434400538649),(984,136905372819570),(985,3416435),(986,3449203),(993,1085485721588998279),(995,1288077325875011610),(999,1121528812863610958),(1000,991320),(1004,420),(1005,424),(1006,2080555022),(1016,1950106471098531871),(1022,136903291977842),(1026,810742502202212376),(1033,1053941280395296874),(1037,74962034874184199735730190),(1045,846816880043695580120248672326),(1054,17),(1069,819735405792378934),(1078,5301854234),(1079,132506923581626),(1086,30238918754318),(1087,124259109585010),(1093,842271545871089778),(1107,8523328107241766830103),(1111,16712040562),(1115,5838921759),(1116,284757040001736913736708644886),(1120,120410483581067),(1121,8855419042361449373723),(1132,1117025214175510701),(1137,247615514166455059375844483095),(1139,7583612942),(1143,124259244089458),(1150,8671010166567827783815),(1151,1058473471284658290),(1152,968391028410359922),(1154,15839436914),(1164,247725469376659478),(1167,2312442301262406305528384630046738),(1171,29922832695026112912244742),(1180,3547184),(1182,3449209),(1186,129207314825421),(1188,74962256289177175332093982),(1195,720976),(1199,3481959),(1200,1058472916629209118),(1201,3221569574),(1203,74962256293718162583183475),(1204,47832447049742),(1210,3547423),(1211,1360143716006101034),(1213,2621553),(1215,428),(1220,986399381619105906),(1227,8043712770668483002454),(1228,118211527385238),(1231,1288059732078305294),(1233,136355616759923),(1236,132506923630800),(1238,62126098366502),(1243,6752269527285920596103),(1248,12147990642),(1252,120410416455834),(1255,3481903),(1256,1396179110094872614),(1257,124259378307186),(1260,3383607),(1262,1445703312833036319),(1264,355814609682423830),(1266,1017933926604693618),(1268,70730683825120790760251596),(1271,56628540211214),(1272,3547439),(1273,1117010367546597430),(1275,3514655),(1281,136904365719666),(1282,48),(1286,136904768684146),(1289,9150670557827942711496),(1291,26390359621646),(1294,8633787858466026315806),(1297,116560246309013),(1298,1121520564580032626),(1301,216193674915266574),(1305,559615093345517799776568885302),(1308,3481969),(1322,8121024600),(1325,986407080079450226),(1326,127243907139973097386860582),(1329,71032915262005098922950770),(1331,136905036890226),(1334,2621629),(1339,124256962101362),(1342,129207784136843),(1346,1080977172481056822),(1348,132506923581610),(1354,16376537323),(1356,1040455772025569414),(1357,1085497266461343889),(1361,1085496712611577990),(1362,113260302041103),(1365,120410617634963),(1369,124257364779122),(1370,3416427),(1375,1747458235386396716),(1379,136903694557298),(1387,16107307057),(1390,8523413693780588937350),(1402,15839469781),(1404,202317723697256),(1410,129207314784410),(1416,819734300642762767),(1424,72845344589573134576918664),(1427,1121525515335155826),(1436,120409073803378),(1437,114363102093451),(1439,129207784661197),(1440,129207784562893),(1447,8744815161659289624774),(1448,8634112154473641828406),(1453,114363102478471),(1455,927841589400092687),(1463,1121523315976364201),(1467,1121530463808970968),(1469,136904365981810),(1470,9150670538033914617971),(1478,1058466323049701515),(1480,837768498281513018),(1490,1085494517279621265),(1491,66528037625944),(1492,1085497266528002136),(1494,1085494517749620880),(1496,2080587798),(1500,810742502202261534),(1501,16376094877),(1502,65289410679054060817121415),(1506,483357),(1513,16175161525),(1515,118211594018951),(1517,132506923434153),(1520,9187559539073642471538),(1524,1085494518957662409),(1527,1040450275608436886),(1532,1121528812595118194),(1533,1058473471284396146),(1535,986405980031524979),(1540,1085496717980950733),(1548,129207314636939),(1549,8892371075658583056529),(1550,127008761258150),(1551,15839223963),(1553,1085496717242679497),(1554,1085487371528036553),(1558,16711524466),(1563,136899600736370),(1566,247718872306892822),(1576,8560329705974532849870),(1578,1058466323452584050),(1581,136904768413877),(1582,15772115117),(1584,129207314784443),(1586,16174653597),(1590,1504245711217672223),(1591,1121528814138753193),(1592,65288746528717261354746001),(1595,9187523510829668040857),(1596,1017931725836279922),(1600,1098998718152204402),(1602,216193674915266577),(1604,968391028141899890),(1607,1085481323140030609),(1608,1044962122311327951),(1609,8486479672687237652682),(1626,113),(1628,1040455773166624934),(1632,132506923630673),(1633,517973337956999210),(1645,1121528812326559913),(1646,1630362445917470779),(1649,896339319089276680710371368990),(1650,132506923376816),(1654,708176662587380121594640662619),(1655,13758980284),(1659,981886983817855034),(1660,1121523315305160857),(1675,1121528812930728141),(1681,6973711533054328791094),(1692,8043600130098720235574),(1694,1747451634491203618),(1697,21475319861),(1699,1819509228529131554),(1702,6107627549),(1706,981904030141407378),(1716,7637771781922016583734),(1718,136354006147224),(1726,238051180077078),(1730,827014676003959742973000204302),(1733,8120885328),(1734,435806883542358030672054009992),(1742,8892141388778314014750),(1745,16174776493),(1748,131955220398129),(1751,119311374590104),(1753,1121528814205788361),(1755,129207314800794),(1769,124806650757288),(1771,1693419988130340967),(1787,1035941176207327271),(1788,15201202598604196995097),(1793,1053944579600334891),(1796,9150620967646654177296),(1798,7896044219949998620695),(1799,8486186851288941322263),(1801,1035926881885814886),(1803,1117019163639873575),(1807,1396163716931960863),(1809,21475762236),(1812,2080555025),(1820,515036254908655010448426500232),(1821,413),(1827,1040445877024596103),(1833,1022419930287661190),(1835,193522167373904),(1836,129206509478058),(1837,1085496716705767594),(1839,1085496717511073962),(1844,1085496718316142761),(1847,60),(1848,491568),(1851,416),(1855,1121528813870096557),(1856,1085481323139833991),(1858,47834058006550),(1862,1121528812259319953),(1869,6715299469140554866704),(1870,157235464626198),(1873,8486213926214093299735),(1876,50033617788953),(1882,16174915772),(1883,1080990366620844071),(1887,1121528813870317752),(1889,391843407372533791),(1892,614091105273031192835504939157),(1908,206716307046487),(1910,16175161532),(1912,1121530463137374361),(1913,103915124400186),(1914,1080962878159519856),(1917,189),(1924,13208386729564038815799),(1931,7584022607),(1934,1117005967486820430),(1938,124807254859944),(1941,134155653832872),(1943,596757829619378413292138127536),(1961,166033839439910),(1965,113648177664750485859344414),(1972,1117024662808625240),(1976,396360749754302478),(1981,1121528813870252205),(1984,9150666050928169386062),(1986,1080977170870697999),(1994,1085462078800461854),(2006,177),(2008,157232243359761),(2032,3547153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19465a88fb0135 0xb844f880750cbe 0x230c03181bc80cb 0x197c65a890f011e) (w 0xb844f8807500ca 0x1b40448025001a 0x1b8a027c375009e 0x7e432740659aaa)) (q (w 0x18c04f806d83f6 0xfb203ac661004a 0x22408f804f809e 0x3834068408f8af6) (w 0x345c09a814d02e2 0x19b434d409b89ea 0x3194779860d1722 0x3a3404d8cf70866))) (q (q (w 0x255c41e84590fd6 0x13c3e784f5011e 0x34204dc43b0112 0x5340b888170202) (w 0x255c22c8d17026a 0xe8440a409f89ea 0x324c06883f10202 0x345c09a814d02e2)) (q (w 0x1f3c27a895708b2 0x96c21d8089009e 0x13c3e7808f013e 0x26e04d843b0112) (w 0x255c22c8d170865 0x22402787cf09ea 0x26c047809f8876 0x9e21d80268137)))) (q (q (q (w 0x3dec73f858d0d35 0x74c5b784890c1e 0x171c62d80270aea 0x22404d80b98c3e) (w 0x13a04dc04f06ea 0x2fe2060c08900ce 0x3094060857913a6 0xdd421d87cf00ea)) (q (w 0x26c03ac04f0112 0x13c1ba809b01ce 0x23c03a409b8112 0x4842538bfe811f) (w 0x94031874d0a72 0x17e41f8809f1b66 0xdd450e8cc305d2 0x96c4278089009e))) (q (q (w 0x26c420808f10a2 0x2e4073402580ea 0x13c1ba8089004a 0x222027c04d004b) (w 0x1064457406780ce 0x28c2b6857903ea 0x22421d83f70082 0x3444a8e03110a)) (q (w 0x941b9804f00ce 0x34010883e804b 0x12f4135404f804a 0x13c00783ec80cf) (w 0xe02007c04d004a 0x2ee42fc8c7115ea 0x15ec43788d919c6 0x4940198d9d1082))))) (q (q (q (q (w 0x3441f82b3006e 0x215c0078e77156a 0x32240b8404d8002 0x3c22c83e71b16) (w 0x26dc07a8ec8809f 0x2f45dc802d18e2 0x2c84026804f017e 0xdc09280331b3a)) (q (w 0x20fc42b800f0566 0x592016c00d0002 0x17245f4804318a2 0x2ee41e4831b01da) (w 0x947768da30aea 0x3c006883f1836 0xdac06f40338002 0x20fc0168c1b0066))) (q (q (w 0xce007800d0002 0x39dc55a8fad0095 0xcc4208059001e 0x352016c001005a) (w 0x215c5028293077a 0x4007802d0067 0xb40f18032805b 0x11a2016c001001e)) (q (w 0x2102016c02d0002 0xb440f8001178a 0x9401040018002 0x21bc08d88508043) (w 0x2104339800f0c2e 0x2ad4427884b1076 0x84000857b1cee 0x3c61684c2805b)))) (q (q (q (w 0xb6010802d0002 0x3c261876f1ef5 0x60108001005a 0x28347bd8e7f0541) (w 0x226a010c5c70986 0x2a2016c00d059e 0x38ec38b802d0072 0xdcc000800d110a)) (q (w 0x155403340338002 0x10042ee89570d6a 0xa7423087170eda 0x226c3f48e3b010a) (w 0x34442888f1112 0x149c0198373004a 0x3bb46c240338002 0xde4042846106a6))) (q (q (w 0x209401680390fd2 0x1f6c5e287170e7a 0x2214444888d1c76 0x3c0008025001a) (w 0x9600083730066 0x17a421282751ce1 0x22547018cdd016e 0x6746a1886f16a2)) (q (w 0x38ec3ed87170f2e 0x221433986170af6 0x3c012888f10b2 0x39fc776402d801a) (w 0x33e463b83630aea 0x3afc5bb82f90b8e 0x32c007800d0082 0x3c012802d0b8e)))))) (q (q (q (q (q (w 0x41b9800d0082 0xb43d88024805b 0x1984022400f801e 0x3c44a87db0f2e) (w 0x34442802d004a 0x2dea000c00106e6 0xcc4000400d80ca 0x961b08000801f)) (q (w 0x2016c2630001 0x68400040339116 0xe60cf8000806f 0x2021c3490001) (w 0xd4400040458316 0x1361b380008097 0x2027c00f04c1 0xdc4000405986de))) (q (q (w 0x1d61a5800080cf 0x2042c34d0001 0xd0c0004089869e 0x26e1a28000811f) (w 0x204fc2d70001 0x306400040a386ca 0x2de63080008153 0x205cc9890001)) (q (w 0x279400040bd983e 0x3066918000817f 0x2065caab0001 0x28cc00040cd944a) (w 0x37e62e800081bb 0x2070cb8d0001 0x2ce400040e59566 0x3b6007871081cf)))) (q (q (q (w 0x2077ce530001 0xd1c00040f384ce 0x3f6792800081eb 0x2080cf2b0001) (w 0x3204000410b98f2 0x44e5dd8000821f 0x2061c0c30001 0x3c16340018052)) (q (w 0x14600780508053 0x24208ac00f123d 0x2d44321400f801e 0x24608380c70192) (w 0x31e2818cef0a71 0x213c42b84fb00f1 0x180203cc853108a 0x53c44440c98086))) (q (q (w 0x27cc6a6411b81fe 0x234a08ec825111a 0x324501411f8922 0xe401b87668193) (w 0x4964ee83788247 0x4a601c80370409 0x1c8a099cced11e1 0x1f6435883031d46)) (q (w 0x32d404b8594826b 0x1440e5409787da 0xad402540518fba 0x45c70f803c826f) (w 0x1447c28b411b6e 0x25fc3ec89f70d62 0x214c43c80970af6 0x32d475b8909112e))))) (q (q (q (q (w 0xd6c06d40978bc2 0x39bc14c8091021a 0xaf40078a05089a 0x243c73b82cd0f66) (w 0x225c4848eb7012e 0x32d443c88fb10a6 0x180c04d8696801f 0x25e007857b1512)) (q (w 0x1e2432d85c10cf1 0x1f4428e89270a0e 0x2442f285e700a6 0x1a5c3ee81cb0bf2) (w 0xd4c14a8289050a 0x85c1bc8a05120e 0x7b470b821f043a 0x1f0438b897f13ee))) (q (q (w 0x1ed43ed87971c76 0xb0c249413b8fb2 0x23dc6a381418606 0x115c430414390ea) (w 0xe742c083f1057a 0x15bc166829b05d2 0x25dc03e80930286 0x27443ed89cf0dde)) (q (w 0x36a0a1c7d90d62 0x43414c829b0b02 0x1f744f780510122 0x27443da897f13ee) (w 0x1460f787d90d62 0x1440a2c2871409 0xa420a1c14300a3 0x351c08680db0926)))) (q (q (q (w 0x281411983070586 0x23cc4838e130606 0x4ec4e8814310e2 0x1f6c4e786170232) (w 0x2d209dc7d90d62 0x38ec38b8cc30bf2 0x51e1428938816b 0x196c37b80290c7d)) (q (w 0x24400f80db0006 0x38ec38b82870fba 0x97442c87d90f6a 0x16642dd859d112a) (w 0x2d44170888f028e 0x24e444987db12be 0x224c44d8895016a 0x4da014c2e10276))) (q (q (w 0x2d4181835304a2 0x20fc4288e6f043e 0x1f643588029109e 0x339205ac00f012e) (w 0x180c0908a050526 0x3a3446640318062 0x1f92090c7f91026 0xaf42fc88611536)) (q (w 0x3c241668cc30b02 0x24c04082930242 0x14410f86ef12ee 0x1f6c4af89cf043e) (w 0xf4193802280a3 0x158c3d68111102a 0x3f843fb8e8d1196 0xb8408c80511c26))))))) (q (q (q (q (q (q (w 0x10941ee8abe8047 0xa4466182e90442 0x912028c7db139e 0xa1416685730752) (w 0x3ac14c829500a2 0x158c0498a05018a 0x2d4444a83f710da 0x8c42c88930082)) (q (w 0x1f6c4af86730c2e 0x8c08c8f948047 0x15ec05a86730062 0x29b40254023801e) (w 0xc1a018c2ef0406 0x27445028d3d0a3a 0x1f6435888c710c2 0x2422028c0870126))) (q (q (w 0x87c4b1408192f6 0x4861448140816b 0x14740b580ed06f1 0xa5409087dd0396) (w 0x28146a38d3d0532 0xb8c43888f3109e 0x1c5c4bf89f70046 0x3b63ec86b11c76)) (q (w 0x94402582b50605 0x87c3ec86b1016a 0x7c06d40b5804a 0xc0c18382bd0586) (w 0x20ec4258851059a 0x87c05a82990286 0x1ac401182e301da 0x12da05ac0970fb2)))) (q (q (q (w 0x1f7412e82550122 0x1f6c4e78477051e 0xb32076c7d90f6a 0xfc41ce85e9028e) (w 0x2c4423a845308aa 0xb8c076807d16be 0x223c3ed879705c2 0x22545a8883f1126)) (q (w 0x12dc00f859c81db 0x72c04880eb025e 0x257c4bf89f70fba 0x2463ec87b50fb6) (w 0xa2414382bd0b39 0x3b414a8d470122 0x224c41f8b51112a 0x257c05a8859111e))) (q (q (w 0xb8c00780970fb6 0x224544400f8046 0x7040fb40238af6 0x2d0408b803903ae) (w 0x3dc1fa857b14fa 0x1f45d88111007a 0x8c4bf89f70396 0x13a01cc00f02ce)) (q (w 0x1b9c7a98e2304de 0x37dc7c288610926 0x41c0e580870072 0x2ec44fb8717139e) (w 0x8c4bf8e3b0fb6 0x1784007816710da 0x25ec2c988528073 0xe601c8e3b0e2e))))) (q (q (q (q (w 0xe40078023014d 0x152402288308047 0xfc44cb87670a66 0x114c22a8b3b0246) (w 0x1fdc04084750f86 0xb3201cc1671196 0x87c0a14045857a 0x72c01e807d0072)) (q (w 0x59c3e38fb110da 0xb844ba8e3b0e2e 0x11201cc97f0ec2 0x4ba027c21f028a) (w 0xc0c18382c3003e 0x2744027828f1a8e 0x974170870513e2 0x214410f82cd008a))) (q (q (w 0xe4427883b1096 0x4a201cc023001e 0x9420e8b7d076e 0x2cec18f845508a6) (w 0x225c3e784750052 0x3ec43f48041196a 0x72c03e886d1112 0xb844ba800f02ce)) (q (w 0x3e01c883f0046 0x2812011c01d12cd 0xe618380298512 0x25d45d887c7114d) (w 0xa4028404585c2 0x71c0a9837c8053 0x1c5c3828029008a 0x1f40078e3b05c2)))) (q (q (q (w 0x13e32981d4808b 0x23ec6a340238046 0x974097829f13a2 0x41c3828291051e) (w 0x27c412987dd021a 0x1ac1ae405185c2 0x29547b44081873a 0x13c42d984f50a2e)) (q (w 0x36a440c80810b5e 0x14410a893912f6 0x25fc39f8e3b0e2e 0x72c0b380ff01ee) (w 0xf401182e112ea 0x15c2ba87dd0222 0x249c17180308047 0x17e42f285e700a6))) (q (q (w 0xde42e583530d2e 0x46410a82850b52 0xc614c829502ce 0x1e6c3a581d1019d) (w 0x16141c4838b118e 0x36c28e8003124e 0xc414889d104ba 0x185c50282950532)) (q (w 0x38ec38b85750046 0x2ad43ec87b50e0a 0x94c08681071cee 0xb844ba81cb13e2) (w 0x352001c7dd0222 0xdf4489829301c6 0x802018ce3b0e2e 0xf40188003009e)))))) (q (q (q (q (q (w 0x2c43ee80f70222 0x3c02280230aea 0x2ee2011c3ed0007 0x8542d485cb16fa) (w 0x1cc36240318aea 0x7c08184471006 0xa4418182c301b6 0xaec40f835b0062)) (q (w 0xb8438289f11096 0x464428897f0e7e 0x3dc1a98eb50532 0x7c2488846803f) (w 0x28141498ba51cde 0xcbc3f185750162 0x38ec38b81191f2a 0x7e011800f0006))) (q (q (w 0x1c1400f8031060d 0x2e94737835305c2 0x15d40588a050526 0x1c5c08c832f0fc6) (w 0x8c00780031c76 0x1c641088bb8803f 0x1f8c5d2801f108a 0x281419783530526)) (q (w 0x3c01181191cde 0x7e0018e3b0e2e 0x351c16182350bcd 0x274418185f9002e) (w 0xa241438697060e 0x20ec7378a0506a6 0x2ad417087051096 0x7c00188511cee)))) (q (q (q (w 0x1ac69c8c6c8007 0x10407c84f1073a 0x19ba00bc7dd01ee 0x1834291805b004a) (w 0x222438c8a9b0c1e 0x72c5d28167002e 0x27dc39f87e90526 0x25fc170883d1272)) (q (w 0x15d400780b11136 0x29c0018895107e 0x32c42d40178006 0x20ac26d88c10902) (w 0x391c22a89f3073a 0x1f42ba80b108ea 0x25fc3aa883f1622 0x5c5af85ef007a))) (q (q (w 0x29c0018041001e 0x5e19f80038006 0x23f4078401f87da 0x268c2d6806e8047) (w 0x23b458280728063 0x206420085550886 0xa7c0b388fb122e 0x28144368253007a)) (q (w 0x27c407b80ff0222 0xb843ee82830eda 0x7c00780031c76 0xa600f8029002e) (w 0x30c77a802d0095 0x11e467c84ed05ba 0xa7c0b388190a2e 0x3dc07f8a050396))))) (q (q (q (q (w 0xc17087dd12ea 0xa40078017003e 0xb64b4803c8053 0x3e12014c01f0052) (w 0x5e00b8029196a 0x186404a80b70dad 0x163c45c401d803a 0x23b443c81110876)) (q (w 0xb403e8023196a 0xc00e803d004e 0x7600b801f001e 0x7400b83f5003d) (w 0x1a5a00bc003067e 0x180c0588c6f01fa 0x1040018cb5112e 0x330200ec00f002e))) (q (q (w 0xe742a986490b3e 0x158c07b84f10062 0x8e73483ac803f 0x395c22c8bdb0759) (w 0x1ddc44d80df007a 0x7c01182931272 0x10444480a701be 0x740078003107e)) (q (w 0x30434b401f802e 0xf442c89f3092e 0x225c30183d7111a 0xc2f0858f196a) (w 0x7c2f7843b003a 0xe00b8041001e 0x1d7a007c5ed0095 0x9041cb401789ea)))) (q (q (q (w 0xfea00eccb91922 0x3140bd81d902e6 0x8e01282fe803f 0x3ca001c0590005) (w 0x37dc1834029882a 0xe0338002805b 0xc608780a903f5 0x2f8428f83eb1b19)) (q (w 0x9405180fd0a32 0x1a4a020c6610d2a 0x124020804d001e 0x2340368033014a) (w 0xc3308637164e 0x1ff40478694801f 0x234007800b00ca 0xc33086370062))) (q (q (w 0x198408981e48017 0x285a005c00b0006 0xc05d8aa515ae 0x1db44bd8194801f) (w 0x7ec36780370e2e 0x59c61b80ef0392 0x3c31b80bb0016 0x2e001808d0ef6)) (q (w 0x17b42a1864b0095 0xc633086930bd6 0x1ec5f083e31c71 0x28c02680fd0a32) (w 0x4c401d8031004a 0x160028003160a 0x1ff404780030c01 0x99400240258006)))))))) (q (q (q (q (q (q (q (w 0x2c003802500ca 0x18dc046877b001e 0x1600180bb164e 0x1b8c0028daf027d) (w 0x160018059011a 0x1654001857715b9 0x1a5c333860900b6 0x4e2003c0030d2a)) (q (w 0x2e2bb840f0216 0x1652003cefb000d 0x1e0018007005e 0x25d43f88b5f0399) (w 0x8541ce84df0eae 0x15dc4b08a631532 0xc12007c03d0006 0x214c7c288971d6e))) (q (q (w 0x234a012cf811e2e 0x25d43e08e9d0cfa 0xe7426f87570ea2 0x8a45fd85610b66) (w 0x3c07282790012 0xc5c012857712c2 0xc003803d0ef6 0xf9c3c04007800a)) (q (w 0x26c5ed8c230bea 0x1a5c6e986670c8a 0x154c5e98119152a 0x2600186030026) (w 0xc004802f0015 0x3a74367809c8017 0x4e3e88856801f 0x234c48283e71751)))) (q (q (q (w 0x4c714800f0fde 0x180c005877b062e 0x160028003000e 0x27645af80930059) (w 0x25ec14f8717142e 0x2e1de8f16800f 0xa0a002c0590009 0x3e00189610ac6)) (q (w 0x1e9c28180891cbd 0x32d40004025894a 0x16a01bc0030063 0x1a54333866917de) (w 0x158c1a980f71d6a 0xee00180371cde 0x1bf478e87d111a5 0xc01d8cb5119e))) (q (q (w 0x106080852e8077 0x2222022c6610bae 0xf43bd8563116e 0x1914274403b8076) (w 0x19a42a683b917d2 0x383c47340498226 0xb9406d4007800e 0x8cc73786ef026a)) (q (w 0x204440a8817100a 0x158c08380ff021a 0x39400380010232 0xc002803b0af2) (w 0x46c3ee40058126 0x14403862d111a 0xcb2002c0030126 0x202c44488cb01fe))))) (q (q (q (q (w 0x158a002c03b000a 0x21c00a40078ef6 0xb4182870313b2 0x202c4448df70b7e) (w 0x1dec00388c710c2 0x1601d8005007a 0x8442b83bd0fa1 0x2c00040078006)) (q (w 0x211400180070176 0xa5408a4007800a 0x6747378a05026a 0x213c10f82b101f6) (w 0x212c41d8003000e 0x1e0028803107e 0x214c08c84911f29 0x14003803d196a))) (q (q (w 0x1132002c06700b2 0x232003ccb50de2 0x375c057400b8006 0xecc5a740158cf6) (w 0x396402d86911332 0x194434a80110136 0x1a2c09980150cae 0xb6001870100b2)) (q (w 0x13402585ed0d2d 0x267c44d403b805a 0x3d6c00a807d103a 0xecc32b80110132) (w 0x12cc23f864f0caa 0x56001870100b2 0x25247d88e9b0391 0xec0b380ef090a)))) (q (q (q (w 0x43808015005a 0x2c00180590966 0xc3238694802b 0x119c7048af8805b) (w 0x17cc01985f9090a 0x1d401688ef0052 0x1c5c3678015011e 0x28e4259871b127a)) (q (w 0x164005837d0e3a 0x140018001053e 0x307403b8a988017 0x21fc13c847f076a) (w 0xc02c857714ee 0xb6003803c802b 0xcc10183c30c4d 0x54072802904f2))) (q (q (w 0xb200ac0030aee 0x2c002801500b2 0x299c04d8e5a8017 0xa60018603099e) (w 0x26a405680110f0d 0x1c02016c6031426 0x91c776803b811e 0x540018029005a)) (q (w 0x226c70b84868053 0x180c36f8ba90526 0x180c0508856805b 0x11d475487f28097) (w 0x11d45d4402d805a 0x38a4016881d0fc2 0xf430183170096 0xf5c01480270ef6)))))) (q (q (q (q (q (w 0x1402c80150016 0x4c00182088017 0x4e2f784f50c3e 0xc123803b0541) (w 0x35b400989e8804f 0x17bc013861f0016 0x1bf2009c005006e 0x2f5c019402d8006)) (q (w 0x18c25286bb00c2 0x42c123802d01a6 0xdc009857911de 0x4e00580050006) (w 0x2b1c1058daf0279 0x1640228329047e 0x4c0018023000a 0xbb444d402d8016))) (q (q (w 0xc4478807112e 0xec45b83ec8077 0x4c016877b007a 0x4c01e800700b2) (w 0x3643e7400780b2 0xb600280070876 0x16c09880850b15 0x2f44e4403b8006)) (q (w 0x2232027c03b0c1a 0x16445b88071d52 0x20fc055885680a3 0x634027805180a2) (w 0xb4003803d0a42 0xb600280590026 0x114194824719b5 0x1643e780cd13a6)))) (q (q (q (w 0x4c00180050876 0x2c0168579000e 0x37e44ec8104808b 0x200c41f884f10ae) (w 0xf405f824701a2 0x2c2bc80070ef6 0xc0028059005a 0x1440228013062e)) (q (w 0x1640228013007a 0x35f4465400580ce 0x385a003c2e10ac6 0x164593400b8032) (w 0x38401940138006 0x15dc25286bb005e 0x17c7b840198006 0x225c5af8889150a))) (q (q (w 0x3c088889b13e6 0x122412088ff073a 0x2cfc072803b183a 0x15dc4b0801504f2) (w 0x3e00c803d0006 0x2fc604801b00b5 0x4c00780030aee 0x182c533400f80b2)) (q (w 0xac563851901fa 0x18dc15f80050006 0x37da009c0050006 0x667618a170126) (w 0x233c75b811113c1 0x164009401b90a6 0xae0018c548027 0x1294015894500e1))))) (q (q (q (q (w 0x62015c0050006 0x1e401e8111053e 0x3c015803d0036 0x141401e401b8026) (w 0x224c5af829f150a 0x18b444d88971112 0x4c00780030036 0xae001868a8037)) (q (w 0x4446db81671879 0xac01e81110016 0x214c21b88568017 0x11645ad402d909e) (w 0x224c42d85b5044a 0x2c44d89f3112e 0x2e4015803d005a 0xc00d841100c6))) (q (q (w 0x92005c013001e 0x2a8c52d81270a22 0xc252855701c2 0x9ec33d401b800a) (w 0x13ec0958ee90032 0x24c43e8e85121a 0x44474e86d3127a 0x6410f89e08033)) (q (w 0x49200cc03d0222 0x185c00c8df70d66 0x4c005801b007a 0x6c01e804b001e) (w 0x3e00780130016 0xa4c14e83810fd1 0xc3018905140a 0x2c1eb800b001e)))) (q (q (q (w 0x22dc01e400b80b2 0x214c0008897001f 0x602c8cb50006 0x4e3018003115d) (w 0x5600180150259 0x15b44868e170211 0x6600a80130aa6 0x6400dc6030141)) (q (w 0x4c00a8009007a 0xa7454d87fe8033 0x11d403f40258526 0x321451587ff00fa) (w 0x226c70b8111004a 0xa401e801b0c06 0x4c00580150032 0xa400440198002))) (q (q (w 0x5400c804b007a 0x6000800b0026 0xc0c2c081f10229 0x2004c21f14ba) (w 0x3bc4020400180b2 0x1400180230cc2 0x146428d814a8017 0x334002811916f6)) (q (w 0x1e9c01e40138006 0x272430a40158222 0x5400380030cc2 0x2c2bc80030192) (w 0x400585790026 0xd46b481e68033 0xedc01f822f02ba 0x4406e851b177a))))))) (q (q (q (q (q (w 0x288c44480630106 0x2dec06480e9013e 0x15e434780051406 0x4644b80030002) (w 0xc008804d0c01 0x6400585790026 0x142400640118002 0x140018a03013e)) (q (w 0x4008800b0af2 0x2d7c02a88888017 0x8400583ec801b 0x26b2008c00b0006) (w 0x42bc8a03056a 0x214c427821f0006 0x4c08c84c28027 0x2e005883f0022))) (q (q (w 0x460538037001d 0xc25280850a79 0x19a475a83e48027 0x1294009858b01ea) (w 0xed405940138006 0x1f408f804f0722 0xf408885630fba 0x4e008800b0026)) (q (w 0x1f6435880390fb9 0x1d7c2b2881a8033 0x19a404983f911c6 0x244c478835f11a6) (w 0x322403489031102 0x64001800501ee 0x4400980010016 0x3f41558bac8033)))) (q (q (q (w 0x144433480271e5e 0x1400e85ef00e2 0x400c801b8006 0x4e00780130022) (w 0x226c001862d01f1 0x12200cc0130016 0x1d8c412804d1202 0x1400d8b5f1112)) (q (w 0x223400088950006 0x4c44d801901f2 0x31a002c0110016 0x4607b80150086) (w 0x1aec15a82271231 0x4400085790006 0xc35d88ef094a 0x4600280010af2))) (q (q (w 0x4440dd832d1219 0x2c0028011007a 0x2d7c02e88888023 0x18b401e80051126) (w 0x216a009c0110006 0x39c05f83131d02 0x2e9c3f48459112e 0x4c031883d1b16)) (q (w 0x18b4449803d13e6 0x15e400180111136 0x4600580050002 0xfe44718565002d) (w 0x23c446980931036 0x3dc48188811226 0x3dc00188ef00d2 0x1e2bc80070b2a))))) (q (q (q (w 0xc00380d30061 0x2c0028001001e 0x11c00f40078022 0x22240e587dd07f2) (w 0x1cf4447885916be 0x34c053400f8fb6 0x225400184d3001e 0x148a007c893111a)) (q (w 0x27043618313191e 0x13444b84590232 0x47421b8d8b001a 0x1fa44fb800f007a) (w 0x2234449883d12fe 0xc00388951136 0x4400580050002 0x1ac400180088003))) (q (w 0xe001808a800b 0x87c00280d70605 0x1ac43f18003109e 0xa4c14a829906a6) (w 0x281473787d9107a 0x441f885707da 0x3380590016 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h16 h23 h28 h32 h48 h55 h59 h61 h95 h96 h97 h110 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3918,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z901 82),Z1875,(R Z2779 u62 62)⟩,⟨⟨(R u23 Z308 23),Z4013,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1120 82),Z2064,Z3113⟩,⟨⟨Z519,Z4148,Z519,Z519⟩,Z1341,(R u48 Z2235 48),Z3577⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3786⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3941,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z936 23),(R u34 Z1906 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z344,Z4054,Z344,Z344⟩,(R u23 Z1192 23),Z2097,Z3318⟩,⟨Z544,Z1429,(R Z2272 u112 112),Z3619⟩,⟨Z664,Z1752,Z2624,Z3817⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,(R u82 Z1000 82),(R Z1979 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,Z1248,(R u34 Z2134 34),Z3424⟩,⟨Z563,(R (R Z1473 u31 31) u61 61),(R (R Z2327 u110 110) u125 125),Z3688⟩,⟨(R Z722 u110 110),Z1790,Z2670,Z3858⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3993,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1048,(R u48 Z2020 48),(R u126 Z2992 126)⟩,⟨⟨(R u65 Z452 65),Z4121,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1287,(R Z2196 u59 59),Z3495⟩,⟨Z615,(R u126 Z1533 126),(R u63 Z2401 63),Z3739⟩,⟨Z808,(R u98 Z1829 98),Z2700,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z907 82),Z1882,(R u126 Z2787 126)⟩,⟨⟨Z315,Z4038,Z315,Z315⟩,(R u23 Z1135 23),Z2074,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2241 48),Z3591⟩,⟨Z648,(R u34 Z1724 34),(R u98 (R u82 Z2583 82) 98),Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3949,(R u65 Z125 65),(R u65 Z125 65)⟩,Z953,(R u34 Z1917 34),Z2901⟩,⟨⟨(R Z377 u16 16),Z4059,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1224,Z2106,Z3324⟩,⟨Z548,(R Z1441 u96 96),Z2281,Z3635⟩,⟨Z670,Z1765,(R (R Z2642 u119 119) u123 123),Z3829⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3971,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),Z1985,Z2948⟩,⟨⟨(R u1 Z421 1),Z4107,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1259,(R u98 Z2152 98),Z3437⟩,⟨(R (R Z590 u16 16) u28 28),Z1479,(R u48 Z2333 48),Z3697⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1795 u97 97),Z2679,Z3863⟩⟩,⟨⟨⟨Z247,Z3997,Z247,Z247⟩,(R Z1070 u87 87),(R u48 Z2031 48),(R u126 Z2998 126)⟩,⟨⟨Z491,Z4127,Z491,Z491⟩,(R u18 Z1305 18),(R (R Z2217 u111 111) u123 123),Z3536⟩,⟨Z619,(R u126 Z1545 126),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3749⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3932,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z914 82),Z1892,Z2795⟩,⟨⟨(R u23 Z319 23),Z4043,(R u23 Z319 23),(R u23 Z319 23)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2083,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z531,Z4159,Z531,Z531⟩,(R u95 Z1373 95),Z2253,Z3602⟩,⟨Z653,(R u98 Z1736 98),Z2598,Z3801⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3955,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z966 u87 87),(R u98 Z1938 98),(R Z2908 u119 119)⟩,⟨⟨Z387,Z4063,Z387,Z387⟩,(R (R Z1232 u87 87) u96 96),(R Z2115 u97 97),Z3333⟩,⟨Z555,Z1447,(R Z2299 u61 61),Z3651⟩,⟨(R Z697 u16 16),Z1770,(R (R Z2646 u119 119) u123 123),Z3833⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3976,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1023,(R Z2006 u111 111),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4111,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1268,(R Z2166 u110 110),Z3462⟩,⟨Z595,(R Z1498 u125 125),(R u63 (R u48 Z2385 48) 63),Z3716⟩,⟨(R u95 Z756 95),(R u34 Z1801 34),Z2690,Z3875⟩⟩,⟨⟨⟨Z281,Z4005,Z281,Z281⟩,(R u18 Z1083 18),Z2043,Z3015⟩,⟨⟨Z501,Z4131,Z501,Z501⟩,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3542⟩,⟨Z624,(R u127 (R u95 Z1595 95) 127),Z2511,Z3761⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R Z2747 u119 119) u125 125),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3936,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z924 23),(R Z1900 u97 97),Z2872⟩,⟨⟨Z331,Z4047,Z331,Z331⟩,(R u32 (R u23 Z1187 23) 32),Z2091,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨Z539,Z4165,Z539,Z539⟩,(R Z1391 u123 123),Z2265,Z3615⟩,⟨Z658,(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨Z173,Z3959,Z173,Z173⟩,(R u18 Z982 18),(R Z1955 u110 110),Z2912⟩,⟨⟨Z402,Z4091,Z402,Z402⟩,Z1239,(R u34 Z2122 34),Z3341⟩,⟨Z559,Z1464,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3670⟩,⟨Z718,Z1780,Z2655,Z3847⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3983,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u23 Z1037 23),Z2011,Z2968⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2185,Z3467⟩,⟨Z607,(R u32 Z1503 32),(R u63 Z2394 63),Z3726⟩,⟨(R u95 Z767 95),(R u34 Z1813 34),Z2695,Z3883⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4009,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),Z2056,(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨Z513,Z4144,Z513,Z513⟩,(R u82 Z1329 82),(R u48 Z2228 48),Z3560⟩,⟨Z632,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R Z2537 u97 97),Z3765⟩,⟨(R u82 (R u65 Z864 65) 82),Z1866,Z2753,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3919,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),Z1877,(R u126 Z2781 126)⟩,⟨⟨Z309,Z4014,Z309,Z309⟩,(R u82 Z1121 82),Z2065,Z3117⟩,⟨⟨Z520,Z4149,Z520,Z520⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u48 Z2236 48),Z3578⟩,⟨Z643,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3942,(R u65 Z116 65),(R u65 Z116 65)⟩,Z941,(R u34 Z1910 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z347 u87 87),Z4055,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u32 Z1197 32),Z2100,Z3319⟩,⟨Z545,Z1430,(R Z2274 u112 112),Z3620⟩,⟨Z665,Z1754,Z2630,Z3823⟩⟩,⟨⟨⟨Z185,Z3967,Z185,Z185⟩,(R u82 Z1007 82),(R Z1982 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4103,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1251,(R u34 Z2135 34),Z3428⟩,⟨Z564,(R u95 Z1474 95),(R (R Z2328 u111 111) u125 125),Z3689⟩,⟨(R Z723 u110 110),Z1791,Z2671,Z3859⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3994,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1058,(R u48 Z2025 48),Z2994⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,Z1288,Z2198,Z3496⟩,⟨Z616,Z1534,(R u63 Z2402 63),Z3741⟩,⟨Z814,(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3928,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z909 82),Z1886,(R u126 Z2788 126)⟩,⟨⟨(R u23 Z316 23),Z4039,(R u23 Z316 23),(R u23 Z316 23)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2076,(R Z3121 u123 123)⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,(R u95 Z1368 95),(R u48 Z2242 48),Z3594⟩,⟨Z650,(R u34 Z1726 34),(R u98 (R u82 Z2586 82) 98),Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3950,(R u65 Z126 65),(R u65 Z126 65)⟩,Z963,(R u34 Z1922 34),Z2904⟩,⟨⟨Z380,Z4060,Z380,Z380⟩,Z1227,Z2109,Z3325⟩,⟨Z550,(R Z1442 u96 96),Z2283,Z3639⟩,⟨Z671,Z1766,(R Z2643 u119 119),Z3830⟩⟩,⟨⟨⟨Z194,Z3973,Z194,Z194⟩,(R u82 Z1011 82),Z1988,Z2958⟩,⟨⟨(R u1 Z423 1),Z4108,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,(R u98 Z2157 98),Z3445⟩,⟨Z592,(R u95 Z1484 95),(R u48 Z2342 48),Z3703⟩,⟨(R (R Z748 u16 16) u31 31),(R Z1796 u97 97),Z2680,Z3864⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3998,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1076,Z2034,(R u126 Z3003 126)⟩,⟨⟨Z492,Z4128,Z492,Z492⟩,(R u18 Z1306 18),(R Z2218 u111 111),Z3538⟩,⟨Z620,(R u126 Z1546 126),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3756⟩,⟨Z830,(R u98 Z1840 98),Z2732,Z3902⟩⟩⟩,⟨⟨⟨⟨Z88,Z3933,Z88,Z88⟩,(R u82 (R Z916 u66 66) 82),Z1893,(R u126 Z2799 126)⟩,⟨⟨(R u23 Z320 23),Z4044,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1182,Z2086,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z533,Z4160,Z533,Z533⟩,Z1375,Z2257,Z3604⟩,⟨Z654,(R u98 Z1737 98),Z2604,Z3803⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3956,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z389,Z4079,Z389,Z389⟩,(R (R Z1233 u87 87) u96 96),(R Z2116 u97 97),Z3335⟩,⟨Z556,Z1452,(R Z2300 u61 61),Z3661⟩,⟨Z702,Z1777,Z2647,Z3835⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3977,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1025 23),(R (R Z2008 u111 111) u119 119),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z440 65),Z4112,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,Z2170,Z3463⟩,⟨Z598,Z1500,(R u63 (R u48 Z2388 48) 63),Z3719⟩,⟨(R u95 Z758 95),(R u34 Z1802 34),Z2691,Z3880⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,(R u18 Z1087 18),Z2044,Z3071⟩,⟨⟨(R Z509 u66 66),Z4141,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1322 82),(R (R Z2222 u111 111) u123 123),Z3543⟩,⟨Z628,(R u127 (R u95 Z1598 95) 127),Z2512,Z3762⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,(R (R Z2748 u119 119) u125 125),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3937,(R u1 Z101 1),(R u1 Z101 1)⟩,Z926,(R Z1901 u97 97),Z2875⟩,⟨⟨Z333,Z4048,Z333,Z333⟩,(R u23 Z1189 23),Z2093,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨Z541,Z1423,Z2269,Z3616⟩,⟨Z659,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2619 u55 55) u59 59),Z3810⟩⟩,⟨⟨⟨Z174,Z3961,Z174,Z174⟩,(R u18 Z983 18),Z1958,Z2922⟩,⟨⟨Z403,Z4093,Z403,Z403⟩,Z1242,(R u34 Z2125 34),Z3372⟩,⟨Z560,(R (R Z1469 u31 31) u61 61),(R (R Z2324 u110 110) u111 111),Z3680⟩,⟨(R Z719 u110 110),Z1781,Z2656,Z3848⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3984,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u23 Z1038 23),(R u48 Z2013 48),Z2969⟩,⟨⟨(R u65 Z447 65),Z4118,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1283,(R Z2191 u59 59),Z3488⟩,⟨Z612,(R u32 Z1512 32),(R u63 Z2396 63),Z3733⟩,⟨(R Z772 u111 111),(R u98 Z1826 98),Z2696,Z3884⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4010,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1109 82),(R Z2058 u112 112),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨Z515,Z4145,Z515,Z515⟩,(R u82 Z1332 82),(R u48 Z2229 48),Z3572⟩,⟨Z633,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z2538 u97 97),Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),Z1867,Z2756,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3921,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z903 82),Z1880,Z2782⟩,⟨⟨(R u23 Z310 23),Z4034,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u23 Z1130 23),Z2067,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z522,Z4150,Z522,Z522⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2239,Z3579⟩,⟨Z645,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,Z951,(R u34 Z1911 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z352 u87 87),Z4057,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u32 Z1200 32),Z2102,Z3321⟩,⟨Z546,Z1436,(R Z2275 u112 112),Z3632⟩,⟨Z667,Z1763,Z2636,Z3826⟩⟩,⟨⟨⟨Z186,Z3969,Z186,Z186⟩,(R u82 Z1008 82),(R Z1983 u55 55),Z2946⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1254,(R u98 Z2145 98),Z3432⟩,⟨Z565,(R u95 Z1475 95),(R u48 Z2330 48),Z3690⟩,⟨Z724,Z1792,Z2673,Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3995,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1059,(R u48 Z2028 48),Z2995⟩,⟨⟨Z478,Z4125,Z478,Z478⟩,(R u18 Z1293 18),Z2200,Z3500⟩,⟨Z617,(R u126 Z1535 126),(R u48 Z2446 48),Z3745⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3929,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z910 82),Z1887,(R u126 Z2793 126)⟩,⟨⟨(R u23 Z317 23),Z4040,(R u23 Z317 23),(R u23 Z317 23)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2077,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,Z1370,Z2247,Z3595⟩,⟨Z651,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z964 u87 87),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z382,Z4061,Z382,Z382⟩,(R (R Z1229 u87 87) u96 96),(R Z2112 u97 97),Z3327⟩,⟨Z551,(R Z1443 u96 96),Z2285,Z3641⟩,⟨Z681,Z1768,(R Z2644 u123 123),Z3831⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3974,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1012 82),Z1997,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4109,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,(R u98 Z2158 98),Z3456⟩,⟨Z593,(R u95 Z1485 95),(R u48 Z2344 48),Z3704⟩,⟨(R (R Z749 u16 16) u31 31),Z1799,Z2681,Z3866⟩⟩,⟨⟨⟨Z275,Z4003,Z275,Z275⟩,(R u18 Z1077 18),Z2040,(R u126 Z3004 126)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R u18 Z1308 18),(R (R Z2219 u111 111) u123 123),Z3539⟩,⟨Z621,(R Z1547 u96 96),Z2488,Z3758⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),Z2733,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3934,(R u1 Z89 1),(R u1 Z89 1)⟩,Z917,Z1894,Z2802⟩,⟨⟨Z328,Z4045,Z328,Z328⟩,(R u32 (R u23 Z1184 23) 32),Z2088,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z534,Z4162,Z534,Z534⟩,(R u95 Z1379 95),Z2258,Z3613⟩,⟨Z656,(R u98 Z1739 98),Z2610,Z3805⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,(R u18 Z971 18),(R u98 Z1944 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z400,Z4081,Z400,Z400⟩,Z1235,Z2117,Z3337⟩,⟨Z557,Z1453,(R Z2302 u61 61),Z3665⟩,⟨Z703,Z1778,Z2652,Z3837⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3978,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z1027 23),(R (R Z2009 u111 111) u119 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,Z2174,Z3464⟩,⟨Z600,(R u32 Z1501 32),(R u63 (R u48 Z2390 48) 63),Z3722⟩,⟨(R u95 Z762 95),(R u34 Z1810 34),Z2692,Z3881⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,(R u18 Z1089 18),Z2047,Z3085⟩,⟨⟨(R Z510 u66 66),Z4142,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1323 82),Z2223,Z3553⟩,⟨Z630,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2513,Z3763⟩,⟨(R u82 (R u65 Z859 65) 82),Z1855,(R (R Z2750 u119 119) u125 125),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z934 23),(R Z1903 u97 97),Z2878⟩,⟨⟨Z335,Z4051,Z335,Z335⟩,(R u32 (R u23 Z1190 23) 32),Z2094,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z542,Z1424,(R Z2270 u112 112),Z3617⟩,⟨Z660,Z1746,(R (R Z2620 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨Z175,Z3962,Z175,Z175⟩,(R u82 Z997 82),Z1962,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z404,Z4095,Z404,Z404⟩,Z1245,(R u34 Z2128 34),Z3397⟩,⟨Z561,(R (R Z1470 u31 31) u61 61),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3684⟩,⟨(R Z720 u110 110),Z1782,Z2664,Z3849⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3985,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u23 Z1039 23),(R u48 Z2016 48),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z449 65),Z4119,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1285,(R Z2193 u59 59),Z3489⟩,⟨Z613,(R Z1525 u62 62),(R u63 Z2398 63),Z3735⟩,⟨Z804,(R u98 Z1827 98),Z2697,Z3885⟩⟩,⟨⟨⟨Z300,Z4011,Z300,Z300⟩,(R u82 Z1113 82),(R Z2059 u112 112),(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨Z517,Z4146,Z517,Z517⟩,(R u82 Z1334 82),(R u48 Z2230 48),Z3574⟩,⟨Z634,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R Z2539 u97 97),Z3774⟩,⟨(R u18 Z887 18),Z1872,Z2757,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z906 82),Z1881,Z2783⟩,⟨⟨(R u23 Z314 23),Z4036,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u23 Z1132 23),Z2070,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z524,Z4153,Z524,Z524⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u48 Z2240 48),Z3589⟩,⟨Z646,(R u34 Z1719 34),(R u98 (R u82 Z2577 82) 98),Z3792⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,Z952,(R u34 Z1916 34),Z2897⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,(R u32 Z1202 32),Z2103,Z3323⟩,⟨Z547,Z1440,Z2276,Z3633⟩,⟨Z668,Z1764,(R (R Z2641 u119 119) u123 123),Z3827⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3970,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R Z1984 u55 55),Z2947⟩,⟨⟨(R u1 Z420 1),Z4106,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1256,(R u98 Z2151 98),Z3434⟩,⟨(R (R Z588 u16 16) u28 28),(R u95 Z1476 95),(R u48 Z2331 48),Z3691⟩,⟨Z735,(R Z1794 u97 97),Z2678,Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3996,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,(R u48 Z2029 48),(R u126 Z2997 126)⟩,⟨⟨Z486,Z4126,Z486,Z486⟩,(R u18 Z1297 18),Z2211,Z3524⟩,⟨Z618,(R u126 Z1536 126),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3747⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1838 98),(R (R Z2724 u55 55) u61 61),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z912 82),Z1888,(R u126 Z2794 126)⟩,⟨⟨Z318,Z4042,Z318,Z318⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2080,(R u126 Z3221 126)⟩,⟨⟨Z530,Z4158,Z530,Z530⟩,(R u95 Z1372 95),Z2252,Z3596⟩,⟨Z652,(R u98 Z1735 98),Z2594,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z965 u87 87),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z383,Z4062,Z383,Z383⟩,(R (R Z1230 u87 87) u96 96),(R Z2114 u97 97),Z3328⟩,⟨Z554,(R Z1445 u96 96),(R Z2297 u61 61),Z3642⟩,⟨Z690,Z1769,(R (R Z2645 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3975,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1021,(R (R Z2005 u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4110,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1267,(R u98 Z2163 98),Z3460⟩,⟨Z594,(R u95 Z1487 95),(R Z2354 u62 62),Z3706⟩,⟨(R u95 Z753 95),(R u34 Z1800 34),Z2682,Z3868⟩⟩,⟨⟨⟨Z277,Z4004,Z277,Z277⟩,(R u18 Z1081 18),Z2041,(R u126 Z3010 126)⟩,⟨⟨Z498,Z4130,Z498,Z498⟩,(R u82 Z1316 82),(R Z2220 u123 123),Z3540⟩,⟨Z622,(R u127 (R u95 Z1592 95) 127),Z2499,Z3760⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,Z2736,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3935,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z922 23),Z1898,Z2859⟩,⟨⟨Z330,Z4046,Z330,Z330⟩,(R u23 Z1186 23),Z2089,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z536,Z4163,Z536,Z536⟩,(R u95 Z1384 95),Z2259,Z3614⟩,⟨Z657,(R u98 Z1740 98),(R (R Z2615 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨Z172,Z3958,Z172,Z172⟩,(R u18 Z974 18),(R u98 Z1950 98),(R Z2911 u128 128)⟩,⟨⟨Z401,Z4083,Z401,Z401⟩,Z1236,(R u34 Z2119 34),Z3339⟩,⟨Z558,Z1455,Z2320,Z3668⟩,⟨Z705,Z1779,Z2653,Z3841⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3979,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1032,(R (R Z2010 u111 111) u119 119),Z2965⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,Z2179,Z3465⟩,⟨Z606,(R u32 Z1502 32),(R u63 (R u48 Z2392 48) 63),Z3724⟩,⟨(R u95 Z764 95),(R u34 Z1811 34),Z2693,Z3882⟩⟩,⟨⟨⟨Z289,Z4008,Z289,Z289⟩,(R u82 Z1103 82),Z2053,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,(R u82 Z1325 82),(R u48 Z2224 48),Z3559⟩,⟨Z631,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2525,Z3764⟩,⟨(R u82 (R u65 Z862 65) 82),Z1860,(R (R Z2752 u119 119) u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3940,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z935 23),Z1905,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z341,Z4053,Z341,Z341⟩,(R u32 (R u23 Z1191 23) 32),Z2096,Z3317⟩,⟨Z543,Z1428,(R Z2271 u112 112),Z3618⟩,⟨Z663,Z1751,Z2623,Z3816⟩⟩,⟨⟨⟨Z176,Z3964,Z176,Z176⟩,(R u82 Z998 82),Z1965,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,Z1247,(R u34 Z2131 34),Z3422⟩,⟨Z562,(R (R Z1471 u31 31) u61 61),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3686⟩,⟨(R Z721 u110 110),Z1789,Z2665,Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3986,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1043,(R u48 Z2019 48),(R Z2991 u62 62)⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1286,(R Z2195 u59 59),Z3493⟩,⟨Z614,Z1532,(R u63 Z2399 63),Z3738⟩,⟨Z805,(R u98 Z1828 98),Z2699,Z3886⟩⟩,⟨⟨⟨Z302,Z4012,Z302,Z302⟩,(R u82 Z1115 82),(R Z2063 u112 112),Z3111⟩,⟨⟨Z518,Z4147,Z518,Z518⟩,Z1337,Z2233,Z3575⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),Z1874,(R Z2778 u62 62),Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
