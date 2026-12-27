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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12684992653) (lf 16443449557) (lf 3277107)) (node (lf 87420906365063) (lf 12282388631) (lf 14832738461) (lf 3252619)) (node (lf 84122774184073) (lf 118211393167559) (lf 1925227) (lf 16644276344)) (node (lf 1482915) (lf 44535523139599) (lf 13724918087123332661300) (lf 15704342595))) (node (node (lf 13355786375) (lf 132503030800529) (lf 118761685926086) (lf 3227973)) (node (lf 936845489248256140) (lf 32439015923739) (lf 106994141352965631956762658) (lf 1245328)) (node (lf 87421711769739) (lf 14564270279) (lf 62129722712109) (lf 12215148598)) (node (lf 100616656707719) (lf 7583965263) (lf 136905641107641) (lf 126458199326806))) (node (node (lf 1812062219) (lf 133602945179827) (lf 136903762043033) (lf 3490139)) (node (lf 14161240211) (lf 103916399599773) (lf 57731273482311) (lf 1278104)) (node (lf 86322065875085) (lf 58829979607051) (lf 62129722695729) (lf 16107462768)) (node (lf 12416524425) (lf 63228026200147) (lf 3187075) (lf 16108003440))) (node (node (lf 1155085) (lf 12148170901) (lf 120410684874907) (lf 3391851)) (node (lf 118207768879251) (lf 11953940565911115726914) (lf 66528037642281) (lf 16644243576)) (node (lf 10671579279) (lf 1679437) (lf 1666395641519816786) (lf 12482797626)) (node (lf 1053944578930204834) (lf 133605092909203) (lf 3293463) (lf 1053944578930204834)))) (node (node (node (lf 1204363) (lf 3288686631) (lf 16443416725) (lf 3506487)) (node (lf 113810124955783) (lf 136901614297269) (lf 778319) (lf 3473785)) (node (lf 828746454143238280) (lf 118210990497927) (lf 1630361895557480490) (lf 12483543098)) (node (lf 1482925) (lf 12322848423038629232654) (lf 16443662549) (lf 117661569302606))) (node (node (lf 11208417415) (lf 131953274978448) (lf 118211594469526) (lf 3211591)) (node (lf 1812127763) (lf 1414162721943142426) (lf 1089997568963535010) (lf 12214992950)) (node (lf 102814874558603) (lf 15638077641) (lf 132507057873101) (lf 13825761358)) (node (lf 819747502366670982) (lf 132505178595529) (lf 136904768684216) (lf 136353804124246))) (node (node (lf 5033385995) (lf 133602945163411) (lf 977398781112287384) (lf 3490145)) (node (lf 117108257235091) (lf 12684992669) (lf 1612345298024710182) (lf 12215058486)) (node (lf 121506572230797) (lf 129207314784459) (lf 1657386792259289136) (lf 16644333688)) (node (lf 1400875) (lf 63227757748243) (lf 3285391) (lf 16644874360))) (node (node (lf 112710479093899) (lf 16443187381) (lf 990912328639266970) (lf 3342701)) (node (lf 100615582834823) (lf 1745101) (lf 132506789404873) (lf 12215091254)) (node (lf 319523) (lf 14832738507) (lf 134706483716307) (lf 12483076154)) (node (lf 4094009387) (lf 1089988771796639890) (lf 3260709) (lf 4094009387)))) (node (node (node (lf 1105927) (lf 166029477330958) (lf 47834326425623) (lf 3522875)) (node (lf 79724190736521) (lf 136901614280857) (lf 778321) (lf 3416479)) (node (lf 972878684850667656) (lf 127007486173319) (lf 129758144512202) (lf 14631026778)) (node (lf 1368103) (lf 114363102478534) (lf 9150688575524852891828) (lf 126457662455886))) (node (node (lf 84122371432583) (lf 63225878454323) (lf 8120901719) (lf 3490127)) (node (lf 5570256915) (lf 12550824107) (lf 860261) (lf 14630912090)) (node (lf 120407194820747) (lf 15638012041) (lf 130307900154029) (lf 1876003)) (node (lf 7046832169) (lf 132505178546321) (lf 15906611389) (lf 128657491050586))) (node (node (lf 13624254603) (lf 8929061900174174208146) (lf 50033349713947) (lf 3342691)) (node (lf 954862087519248530) (lf 1499295) (lf 1044962122311188646) (lf 14362542166)) (node (lf 121508719730829) (lf 120410416439435) (lf 132506990739664) (lf 117659958689846)) (node (lf 7181131819) (lf 120410953392339) (lf 3449251) (lf 131957099724906))) (node (node (lf 112711552966797) (lf 1499191) (lf 6241869901) (lf 3457393)) (node (lf 118209782145171) (lf 1630279) (lf 136905372803273) (lf 14362574934)) (node (lf 1368227) (lf 15906513101) (lf 134156727894226) (lf 131953878499386)) (node (lf 90673421238059478307651596) (lf 7852433491) (lf 3309863) (lf 90673421238059478307651596)))) (node (node (node (lf 2617434119) (lf 401449) (lf 12617996332616565440534) (lf 3522881)) (node (lf 114910844559501) (lf 1531963) (lf 1585318752055656528) (lf 3441023)) (node (lf 50031738707979) (lf 1035945575462789254) (lf 1062978719843958954) (lf 15704768618)) (node (lf 3691307015) (lf 113813011087502) (lf 206716307144792) (lf 136353267253326))) (node (node (lf 110512261177481) (lf 63225610002451) (lf 136903762043093) (lf 3424599)) (node (lf 10403111059) (lf 4094124077) (lf 1908965) (lf 15704653930)) (node (lf 8043618172539944263826) (lf 58829174317131) (lf 15906480301) (lf 15436374118)) (node (lf 15637749927) (lf 1080978823225868432) (lf 15839494332) (lf 15436914790))) (node (node (lf 11476885643) (lf 7852171315) (lf 12765570287405265141786) (lf 3457383)) (node (lf 1252030384766599174) (lf 581699) (lf 66528037642343) (lf 15436284006)) (node (lf 990895282651873420) (lf 981897982156300426) (lf 1085497268139327664) (lf 128655075131446)) (node (lf 129205167038635) (lf 120410819158163) (lf 3162383) (lf 129205167038635))) (node (node (lf 5301723143) (lf 170427993604118) (lf 14832853197) (lf 3424627)) (node (lf 6715326495144419672198) (lf 56630151012359) (lf 9150666052579048063144) (lf 15436316774)) (node (lf 434217) (lf 15906480269) (lf 2007157) (lf 14362001475)) (node (lf 15906218155) (lf 14832804051) (lf 3457327) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 15906349229) (lf 14564368533) (lf 3309875)) (node (lf 113809185431687) (lf 12282290327) (lf 995415378645057692) (lf 3375481)) (node (lf 101715094462613) (lf 127007486189767) (lf 1630362445917470794) (lf 1294371)) (node (lf 1417385) (lf 12322848423588720623686) (lf 16712114419) (lf 16107044931))) (node (node (lf 10134610055) (lf 97318323159184) (lf 118761685926038) (lf 3293509)) (node (lf 936845489248256136) (lf 1414163272303001642) (lf 106994141370980030466244642) (lf 1278096)) (node (lf 120407194837147) (lf 15638012103) (lf 13429720636300764741676) (lf 12482723875)) (node (lf 127005875314855) (lf 7583965261) (lf 136905574121688) (lf 128657222615126))) (node (node (lf 2885804043) (lf 102816485367955) (lf 136903762026649) (lf 3244381)) (node (lf 14161436819) (lf 12685107373) (lf 1612345848116297798) (lf 1294488)) (node (lf 103914386186389) (lf 120410416455883) (lf 1657386792527921232) (lf 16241279011)) (node (lf 15637881001) (lf 63227623530515) (lf 3195139) (lf 16241279077))) (node (node (lf 86321394720907) (lf 16443154611) (lf 120960977617098) (lf 3457387)) (node (lf 87421443301511) (lf 1679561) (lf 108807456308923179341512744) (lf 1294492)) (node (lf 10671546511) (lf 7315497035) (lf 1666395641519816754) (lf 113262180548666)) (node (lf 1053936882281627786) (lf 133605361344659) (lf 3244315) (lf 1053936882281627786)))) (node (node (node (lf 1335435) (lf 2886000655) (lf 9003002018649834406036) (lf 3522871)) (node (lf 711647915559436422) (lf 101717107875993) (lf 6376087639) (lf 3539321)) (node (lf 972861642219094152) (lf 127007083520135) (lf 130307900334251) (lf 1294403)) (node (lf 1876141) (lf 114912858300615) (lf 16443662517) (lf 119860592590926))) (node (node (lf 13355901063) (lf 1466419) (lf 1777753) (lf 3359055)) (node (lf 3422740499) (lf 12685107379) (lf 1089999767986790562) (lf 12483428410)) (node (lf 120407060603019) (lf 14027399305) (lf 132507057873069) (lf 14362001443)) (node (lf 1035920284480454790) (lf 114912858284177) (lf 1121530463204868280) (lf 14630559834))) (node (node (lf 9597722763) (lf 133603213598867) (lf 1117012018828214424) (lf 3514795)) (node (lf 99516339658901) (lf 851282596235411612) (lf 128108608643271) (lf 12483493946)) (node (lf 121508719730843) (lf 120410282221707) (lf 132507057856721) (lf 102266795671606)) (node (lf 3959791659) (lf 63228026183699) (lf 3293443) (lf 128658296356966))) (node (node (lf 95118293082253) (lf 12685058197) (lf 120410617757850) (lf 3285391)) (node (lf 118207768879239) (lf 1876173) (lf 132506789404841) (lf 12483526714)) (node (lf 352291) (lf 15906480331) (lf 134706483716275) (lf 15369453626)) (node (lf 4094042157) (lf 1089990970819895442) (lf 3309861) (lf 4094042157)))) (node (node (node (lf 1543626759) (lf 166029074677774) (lf 12617996333166656897094) (lf 3277117)) (node (lf 97316511015053) (lf 136901614182553) (lf 761945) (lf 3359103)) (node (lf 972878684850651272) (lf 127008023044231) (lf 129758144512170) (lf 1294437)) (node (lf 3691323431) (lf 936862535504150670) (lf 2039929) (lf 128656685744206))) (node (node (lf 92919001325703) (lf 63225475784723) (lf 66526426882121) (lf 3162451)) (node (lf 10403094675) (lf 846779546229620890) (lf 893029) (lf 1179749)) (node (lf 120409073901723) (lf 8560262142083443769480) (lf 16175177933) (lf 1335397)) (node (lf 11879653543) (lf 1080978823360118984) (lf 16376496348) (lf 131956025983066))) (node (node (lf 10403045515) (lf 8929061901273685835922) (lf 12765570287955625001034) (lf 3359079)) (node (lf 1237015) (lf 12483739806) (lf 127558852591782) (lf 14630977626)) (node (lf 846763051944411276) (lf 129206509461643) (lf 132506990739632) (lf 119858981978166)) (node (lf 7181000715) (lf 133605092925651) (lf 3482023) (lf 136355146301546))) (node (node (lf 918828892453707914) (lf 30239992635415) (lf 1567303803656110156) (lf 3482023)) (node (lf 118208171532423) (lf 47834058006599) (lf 136905372803241) (lf 14631010394)) (node (lf 1400995) (lf 14027432077) (lf 134156727894194) (lf 133053390143546)) (node (lf 11879686315) (lf 7852466261) (lf 3309867) (lf 11879686315)))) (node (node (node (lf 4764917767) (lf 7583703081) (lf 119311441748167) (lf 3547567)) (node (lf 792713258540826760) (lf 33539064487979) (lf 1859683) (lf 3473791)) (node (lf 1270046982567772170) (lf 1646665) (lf 129207784521898) (lf 16107421808)) (node (lf 6912663591) (lf 1712209) (lf 206716307046488) (lf 119861129461846))) (node (node (lf 900812294115631238) (lf 92487031301390908245950482) (lf 119311441764505) (lf 3490135)) (node (lf 12013723795) (lf 1423171021246464044) (lf 1941733) (lf 16107307120)) (node (lf 8043618172539944263818) (lf 58829979623499) (lf 8855504637150434525356) (lf 15704342563)) (node (lf 12416589993) (lf 1728595) (lf 134156258083004) (lf 15704342629))) (node (node (lf 13624369291) (lf 7852236853) (lf 121510733439179) (lf 3211625)) (node (lf 1252047976952643590) (lf 614467) (lf 62129454243881) (lf 15704719466)) (node (lf 8117414155484147122316) (lf 1053955576194228362) (lf 1990771) (lf 131953610063926)) (node (lf 129204227498123) (lf 133604958691475) (lf 3211535) (lf 129204227498123))) (node (node (lf 1216014781350232070) (lf 1396146124410372118) (lf 121510733389981) (lf 3277173)) (node (lf 7895918115861830975622) (lf 56630687883271) (lf 8855486620552901755048) (lf 15704752234)) (node (lf 10773348927599370633250) (lf 8707854109071898132620) (lf 66528306159701) (lf 14630469699)) (node (lf 12685025453) (lf 16443416787) (lf 3506479) (lf 12685025453))))) (node (node (node (node (lf 1204359) (lf 15906218125) (lf 16443482325) (lf 3359031)) (node (lf 113810124972175) (lf 828762948696850582) (lf 778331) (lf 3424633)) (node (lf 119307280507029) (lf 113812943986823) (lf 1630362445917470762) (lf 1335454)) (node (lf 1482921) (lf 12322848423588720623630) (lf 136905641320661) (lf 16241279043))) (node (node (lf 11208351879) (lf 131953275011240) (lf 972895731106496662) (lf 3342661)) (node (lf 936845489248239752) (lf 1414163272303001626) (lf 133606435250403) (lf 1294480)) (node (lf 102814874558611) (lf 13490512009) (lf 13429734148748914294828) (lf 12483584058)) (node (lf 127004935774343) (lf 132505178595533) (lf 136905574121656) (lf 131955757547606))) (node (node (lf 5033287691) (lf 133603213615283) (lf 136903761928345) (lf 3318163)) (node (lf 7748434236364146507923) (lf 12685107357) (lf 1612345848116297766) (lf 1245219)) (node (lf 121506572230805) (lf 129206509478091) (lf 1657386792527921200) (lf 16241680498)) (node (lf 15637749897) (lf 63228026216531) (lf 3227907) (lf 16242221170))) (node (node (lf 95117487743115) (lf 12685090997) (lf 120960977617050) (lf 3178861)) (node (lf 100615985504407) (lf 1745097) (lf 108807751488355205353373736) (lf 1277987)) (node (lf 87421510402190) (lf 7315628109) (lf 1666395641519685682) (lf 117660227125306)) (node (lf 1053944578863022218) (lf 1089990970954121427) (lf 3178789) (lf 1053944578863022218)))) (node (node (node (lf 1335443) (lf 166029477363750) (lf 1761367) (lf 3359035)) (node (lf 927820697673220230) (lf 136901614297257) (lf 6376087631) (lf 3187075)) (node (lf 972878684850667668) (lf 127008023109831) (lf 130307900137643) (lf 13825720398)) (node (lf 1876149) (lf 114912858300559) (lf 16712114389) (lf 13825253454))) (node (node (lf 13356032135) (lf 32439284441139) (lf 5973401685) (lf 3408207)) (node (lf 5570224147) (lf 12685107371) (lf 1876069) (lf 13825605710)) (node (lf 120409073885339) (lf 15638143177) (lf 15906726093) (lf 14362632278)) (node (lf 1384489) (lf 132505178595473) (lf 16443613405) (lf 15369715802))) (node (node (lf 10403029131) (lf 6863008549520194945170) (lf 1794139) (lf 3162467)) (node (lf 117108525703317) (lf 1532087) (lf 127558852821190) (lf 1245251)) (node (lf 121506572181645) (lf 129206375243915) (lf 132507057856689) (lf 12214362166)) (node (lf 7181017131) (lf 102157552558725185994768402) (lf 3326211) (lf 131956831289446))) (node (node (lf 112710479126669) (lf 16443220149) (lf 1810525) (lf 3375473)) (node (lf 118209782161559) (lf 1876181) (lf 136904835915977) (lf 1278019)) (node (lf 417827) (lf 13758980237) (lf 134706483585203) (lf 126456320278586)) (node (lf 7315267629) (lf 1089990970954113170) (lf 3326245) (lf 7315267629)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 12617996333166656897046) (lf 3350935)) (node (lf 114908697059469) (lf 833265998702641304) (lf 761937) (lf 3383707)) (node (lf 1269787) (lf 963883583378350214) (lf 1062978719843958954) (lf 1876126)) (node (lf 6912548903) (lf 114363102478478) (lf 1693419988130267224) (lf 131955220676686))) (node (node (lf 92919001391241) (lf 32439284424723) (lf 8120901717) (lf 3293523)) (node (lf 12013707411) (lf 1548349) (lf 958565) (lf 1876112)) (node (lf 120409073868947) (lf 1663051) (lf 16175177901) (lf 1876131)) (node (lf 12416524455) (lf 1080978823360118928) (lf 16376496316) (lf 136354072559706))) (node (node (lf 11476787339) (lf 1482805) (lf 12765570287955625000986) (lf 3408231)) (node (lf 47832446984211) (lf 499761) (lf 127008761233574) (lf 1245285)) (node (lf 990878240020267148) (lf 129207314768011) (lf 132506990543024) (lf 15369420854)) (node (lf 90068884532266470469812234) (lf 118211795902611) (lf 3547567) (lf 133057014022256))) (node (node (lf 1171471) (lf 170427993702438) (lf 14832853205) (lf 3539313)) (node (lf 118209782210711) (lf 56630687948871) (lf 132506789159081) (lf 1278053)) (node (lf 1466531) (lf 15906611405) (lf 134156727763122) (lf 136351925076026)) (node (lf 12684992683) (lf 7852499029) (lf 3457325) (lf 12684992683)))) (node (node (node (lf 9597689991) (lf 925745) (lf 119311441748119) (lf 3178821)) (node (lf 936828446616682632) (lf 33539064487963) (lf 63229100089443) (lf 3506559)) (node (lf 1270064574753816586) (lf 7047028807) (lf 1941613) (lf 16241639538)) (node (lf 6912532487) (lf 5436465229) (lf 136905641238745) (lf 14362124374))) (node (node (lf 900812294652502150) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3359067)) (node (lf 14161207443) (lf 103916399665309) (lf 2007269) (lf 16241524850)) (node (lf 8043618171440365453450) (lf 58829979639883) (lf 1974385) (lf 15704809578)) (node (lf 11879653513) (lf 50033618231379) (lf 3129438) (lf 15705350250))) (node (node (lf 13624500363) (lf 12416622771) (lf 121510733439131) (lf 3342697)) (node (lf 87421443301523) (lf 680003) (lf 66527500754985) (lf 16107372656)) (node (lf 990895282651824268) (lf 1053962173263995018) (lf 64329148424243) (lf 133053121708086)) (node (lf 129205167022219) (lf 133605361377491) (lf 3162391) (lf 129205167022219))) (node (node (lf 87420906365067) (lf 12416639155) (lf 14832853149) (lf 3309941)) (node (lf 7896026202252887867526) (lf 98531217785703672605851654) (lf 9150634525732254580904) (lf 16107405424)) (node (lf 1384611) (lf 1695823) (lf 66528306159669) (lf 1876035)) (node (lf 11879686285) (lf 14295916693) (lf 3522863) (lf 11879686285))))) (node (node (node (node (lf 1335431) (lf 8707709976289488486540) (lf 14832803989) (lf 3424567)) (node (lf 113810124955787) (lf 101717107974297) (lf 778327) (lf 3449251)) (node (lf 119307280490633) (lf 127008023060679) (lf 1630362445917274154) (lf 12215107638)) (node (lf 1876137) (lf 12322848423588720590862) (lf 136905641320629) (lf 16643981379))) (node (node (lf 13355835527) (lf 131953275011216) (lf 118761685827734) (lf 3162439)) (node (lf 1204243) (lf 1414163272302936090) (lf 1053968771944571042) (lf 1335440)) (node (lf 120407060603027) (lf 14564335817) (lf 16175177963) (lf 13825064995)) (node (lf 127005875298439) (lf 114912858316945) (lf 136905573990584) (lf 133055269191766))) (node (node (lf 2885902347) (lf 133602810945683) (lf 1117012018962530504) (lf 3375457)) (node (lf 86321931657363) (lf 12685058205) (lf 1612345848116068390) (lf 1335448)) (node (lf 103914386186381) (lf 113813212455051) (lf 1657386792527724592) (lf 16643981347)) (node (lf 8560118009301034123400) (lf 50033618214931) (lf 3260675) (lf 16643981413))) (node (node (lf 112709673787531) (lf 12416622741) (lf 120960977551514) (lf 3244397)) (node (lf 118208171548823) (lf 1876169) (lf 136905372803303) (lf 1335452)) (node (lf 1335331) (lf 14027432139) (lf 1666395090623021106) (lf 119859250413626)) (node (lf 1417261) (lf 981902380739747986) (lf 3195173) (lf 1417261)))) (node (node (node (lf 89070240874630) (lf 166029477363726) (lf 48934106587159) (lf 3391803)) (node (lf 927828394254614662) (lf 136901614297241) (lf 6376054863) (lf 3219847)) (node (lf 7969822186296669536392) (lf 118211393151111) (lf 129207851638955) (lf 14362591318)) (node (lf 1026919682631073954) (lf 113813078204559) (lf 16712114357) (lf 15369617486))) (node (node (lf 7305658333200028598407) (lf 63225610018867) (lf 5973401673) (lf 3457359)) (node (lf 3422773267) (lf 103916399648939) (lf 827491) (lf 14362476630)) (node (lf 120407194820755) (lf 14564270217) (lf 15906726061) (lf 14631067738)) (node (lf 7046766631) (lf 132505178579089) (lf 16443482301) (lf 126458467762266))) (node (node (lf 11476770955) (lf 8929043885775664726162) (lf 51133398278219) (lf 3260771)) (node (lf 954862087250813074) (lf 1532063) (lf 127558852821158) (lf 13825671246)) (node (lf 121508719730837) (lf 129207314800843) (lf 132507057660081) (lf 113261912113206)) (node (lf 3959775243) (lf 102158438020455122562727954) (lf 3350935) (lf 136354877866086))) (node (node (lf 112711552868493) (lf 16443154581) (lf 6241869909) (lf 3441009)) (node (lf 118208171532435) (lf 125358554317000) (lf 136904835915945) (lf 13825704014)) (node (lf 811043) (lf 14832771277) (lf 133605898215603) (lf 128655343566906)) (node (lf 7315365933) (lf 1744981) (lf 3162407) (lf 7315365933)))) (node (node (node (lf 4764852231) (lf 401453) (lf 12617996333166656798742) (lf 3375425)) (node (lf 114908697059465) (lf 1116994424628740264) (lf 729169) (lf 3408255)) (node (lf 50031738707987) (lf 1035941177416278150) (lf 129758144315562) (lf 15436333158)) (node (lf 56628540153895) (lf 114363102445710) (lf 206716307144808) (lf 133054732320846))) (node (node (lf 110511187435657) (lf 63225878470707) (lf 8120901705) (lf 3408215)) (node (lf 14161191059) (lf 4094124085) (lf 1876195) (lf 15436218470)) (node (lf 120409073868939) (lf 50033081294923) (lf 132507057627309) (lf 15435874339)) (node (lf 11342766217) (lf 1080978823360086160) (lf 16376365244) (lf 15435874405))) (node (node (lf 13624270987) (lf 4094074931) (lf 12765570287955624935450) (lf 3424615)) (node (lf 47832446984199) (lf 21475328048) (lf 1908841) (lf 1876120)) (node (lf 990895282651873428) (lf 1053962173398221003) (lf 132506722107568) (lf 126456051843126)) (node (lf 102815948431499) (lf 133605361361107) (lf 3383707) (lf 136355548954736))) (node (node (lf 5301723147) (lf 170427993702422) (lf 121510733455517) (lf 3391859)) (node (lf 118209782145159) (lf 47834057990151) (lf 136904835670185) (lf 1876124)) (node (lf 1859747) (lf 14832738445) (lf 133605831098546) (lf 13825065027)) (node (lf 11611234445) (lf 14564368595) (lf 3359023) (lf 11611234445)))) (node (node (node (lf 11208302727) (lf 132503030833297) (lf 118211661586583) (lf 3195205)) (node (lf 7674638247921714299016) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3539327)) (node (lf 87421711769747) (lf 14027399367) (lf 62129722712141) (lf 16644292728)) (node (lf 88859811120682653817520134) (lf 5436465225) (lf 136905641238713) (lf 15369683030))) (node (node (lf 1138699) (lf 100617462112403) (lf 119311441666201) (lf 3391835)) (node (lf 12013756563) (lf 12685107381) (lf 1892455) (lf 16644178040)) (node (lf 8043618172539877081226) (lf 50033081278475) (lf 62129722695761) (lf 16107044899)) (node (lf 15637815465) (lf 63227757764691) (lf 3162371) (lf 16107044965))) (node (node (lf 7453250302387237781643) (lf 12685058227) (lf 121510733373595) (lf 3359083)) (node (lf 100615582834835) (lf 811075) (lf 66528037642313) (lf 16241590386)) (node (lf 10671579287) (lf 1053962173398212746) (lf 63228563054643) (lf 136351656640566)) (node (lf 837764100167843978) (lf 120410953375891) (lf 3277079) (lf 837764100167843978))) (node (node (lf 113809185431691) (lf 101717107957927) (lf 14832803997) (lf 3342709)) (node (lf 7896026205551422750854) (lf 98531217821732469624815622) (lf 9150666052578913616040) (lf 16241623154)) (node (lf 1417379) (lf 44535523139655) (lf 13724904574675183108148) (lf 15435874371)) (node (lf 15906250925) (lf 14832836821) (lf 3162419) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe0a3ecc3dd0841 0x1f761d087db8912 0xe523efc32705dd 0x15223f0c399063e) (w 0x1a5432947e3843a 0x1f9e02a808a8fcb 0x18623f4c3a70729 0x1a1c34246198baa)) (q (w 0x1fae25284cc8d0b 0x17da3f6c43f05dd 0x13642ca45f78d2a 0x175c34985bc8fdf) (w 0x1fc634a86828baf 0x1a4a3f9c6950c8d 0x1f9434147f58d2a 0x183634a860c8fcb))) (q (q (w 0x132432cc5d30cb1 0x1fd63fa86828fef 0x18123f7c7ef0b7a 0xd3c23146058fe2) (w 0x1fe60dc84fe8fe3 0x1f7a3fdc023072d 0x1ffe1cb87fd86ce 0x1a4c400c6950cd9)) (q (w 0xe9c1d582ee9007 0x201e1a382ee900b 0x199a404c1c90a25 0xb8429186210d02) (w 0x202e0cd820c8a47 0x109a406c69d0b79 0x121c3cd480f81d6 0x1ffc1cc4811890a)))) (q (q (q (w 0x204e24287108fff 0x1c2440ac1d1041d 0x5d4125800e902f 0x179434685fe9033) (w 0x154a2ffc17b0476 0x109a40dc55706e2 0x194a40ec31f064e 0xe9417746539002)) (q (w 0x93240fc31f062e 0x7e42da482184ba 0x149c2a8482383ea 0x209e2938516904b) (w 0x15d23fec3f70ff9 0x1cb400748298b06 0x39c21f810a8e5b 0x20b614581089057))) (q (q (w 0x18ba324c64b0c91 0x192c318462f8ce6 0x181a2fdc5fb0c63 0x122c38845d18ba2) (w 0x18f634a863c8c0f 0x3a307c6910c1d 0x1c94007472f8e5e 0x20be08f81210e4b)) (q (w 0x16f2418c30d0721 0x10ec3f646998d32 0x20ce2e985f88fdb 0x12ec25e82cb0b69) (w 0x4e241ac18b031a 0x3a09cc13b0012 0x1cd6177813b8e6a 0x18e241bc4850f59))))) (q (q (q (q (w 0x175433a46398d0e 0x2e407f46758a92 0x1c86390800e9073 0x16f42fc86730d35) (w 0x17f241dc2110bf3 0x11e4177483d8baa 0x1d44218875e907f 0x8f42e486009083)) (q (w 0x1874170423d8bd2 0x12ec25e85b48b93 0x5ec2e785ec8c03 0x17b62c185a68b9f) (w 0x210e25b84bd0ae5 0x15ca422c41f0731 0x129428948478b06 0x18fe348863e9093))) (q (q (w 0x1552425c5830b45 0x15c045484d8a66 0x1c3a427c3970722 0xd4423146078c0e) (w 0x101c0a280d090a3 0x1ca400748538166 0x2156243870e8e53 0x1c7442bc49d0e31)) (q (w 0x216e23d815490b3 0x217625b84bd0ae1 0x56a42fc81f0aad 0x108a430c4810592) (w 0x6aa431c43b07aa 0x6e42ab41ab82e2 0xca427e48658366 0x1a72433c5550aa6)))) (q (q (q (w 0x12f42d2469d8c96 0xcb42ab48698972 0x174c338486b864e 0xea427483328ba7) (w 0x7d410185168ce3 0xb9417483b890db 0x197e34a865e8773 0x19e234ac311072d)) (q (w 0x15404d46798d0e 0x62414b486f809e 0x6ec11148718306 0x21ce0e183328447) (w 0x16fa43ac6830b35 0x42f288778d1a 0x7340e9887982f6 0x21ee26b859683a7))) (q (q (w 0x1aaa43ec57b0b31 0x21fe3b18709010a 0x84a33bc6910ced 0x16fc000488183a2) (w 0xc7c18c45bf8b82 0x220e01583968b83 0x181613c86050b35 0x17061cc85c10729)) (q (w 0x1e2a442c1d10ee9 0xbba443c4850912 0x175430848898752 0x18460cd84c88bab) (w 0x12a60bb84b70951 0x222e02c805b0a35 0x146a446c34f0731 0x1e22447c05500ae)))))) (q (q (q (q (q (w 0x149c2894891890e 0x18ae400862a9127 0xd3c400c4890e19 0x15e42d948959026) (w 0x15e415a85b6912f 0x226e29385b29133 0x20fa44ec2370acd 0x227e231883f88ea)) (q (w 0x3a448c4891121 0x10042c847058e0a 0x228e13185b69143 0x22962b0851d112d) (w 0x198a09ac13508c9 0x9b42d946638ce6 0x8dc15248a78b72 0x22ae0e885069153))) (q (q (w 0xe5a330c6910cc1 0x153c29d46918752 0x22b628e85b88a9f 0x1542457c5d50545) (w 0x66c13a48b189d2 0x22d624287ae9167 0x18ca45bc4050b71 0x15e42cc46338d1a)) (q (w 0x22ee2c685b69173 0xe5a45ec21d0d75 0xf7423548bf8606 0x195e34386569183) (w 0xbba343c30d0731 0x207421188c387fe 0xc041c848c586de 0x1ff63fe8426918f)))) (q (q (q (w 0x15442aa81bf09f9 0x232e20082ee9193 0x1192466c30f0851 0xbba467c2ef07fe) (w 0xfe417748d18642 0x8a40c1822691a7 0x8a64528502844f 0x13ea452c25d0529)) (q (w 0x13ee2d185a70386 0x194e2a48653098d 0x141a46ac35508d5 0x19d42fe48d78cc6) (w 0x19d6363800e8bfb 0xb8400088770c39 0x8b411a88788c3b 0x5f60be800e8d8f))) (q (q (w 0x16ca43bc49b0ae5 0x12dc25348d98802 0x236e1908314894f 0x119a46ec3dd0845) (w 0x203a46fc4790692 0x10142b8480f8fda 0x238e1a7839091c3 0x13de27b843d0b45)) (q (w 0x23962d181c30b4d 0x239e21483210845 0x119211ec23d02f5 0x1662474c46b06d2) (w 0x1a5a3fac5bd0fea 0x16f422988eb8c7e 0xcdc19f861c91db 0xca418f84d291df))))) (q (q (q (q (w 0x118c02d835a91e3 0xc9401e435b88ca 0x139c2ab48f38042 0xf1c1de861c91eb) (w 0x28400e803c878f 0xc34214401d814a 0x16c029839491ef 0x7060e0803a91f3)) (q (w 0x150a47dc52d0a21 0x16242b848fd8742 0x24060d981aa91ff 0x1a762de869d0c75) (w 0xb8234bc6970b79 0xc408446258c4a 0x24162a585a29207 0x1a4e34987f30931))) (q (q (w 0x206231dc64b0c75 0x175434f41dd83ba 0xaa62de82a90fe7 0x1a7c305c61b0c15) (w 0x108a30dc5bd04ee 0xe42483c4210056 0x9ea484c395004e 0xc5c210490b8c16)) (q (w 0x242418c490d920e 0xe842a3490f8722 0x244e29682ee9223 0x16a2401c8030b79) (w 0x245627784cf036a 0x133a48bc27d0ae5 0x15ca48cc4ef0346 0xb8248dc5870482)))) (q (q (q (w 0xb418a46218c42 0x135248ec4cd099e 0x168a3fcc4cd0ff2 0x941cb491f89ce) (w 0x248e2c185709243 0xb82492c5830b65 0x1a6c2de46238c46 0x249e0f685228d37)) (q (w 0x169a349c6930b79 0x192c32049298886 0x192e3f985bc8c83 0x102a3f9c4d70985) (w 0x192c152440b819a 0x24ae23a85b28c97 0x144c288805d06b1 0x16f44758454925b))) (q (q (w 0x24be17a87dc91d7 0x1542498c30d0841 0x5dc253493389ce 0x9460ba8250894f) (w 0x16420d4c1710351 0x5dc2554591897a 0x93e0ba824e8957 0x7820efc17303bd)) (q (w 0x5cc0f141e182e6 0x94e0ba825283c7 0x792126c1750499 0x12ec29d41e582e6) (w 0x13e625c84f88a77 0x13f227fc4b909fd 0x5d441044fd8972 0x228625e88a09043))))))) (q (q (q (q (q (q (w 0x15fa271c4b109c5 0xb6417f457f896a 0x7560b581d485ff 0x1602272c4b109c9) (w 0x5b411d4581896a 0x149625985248477 0xf321e7c2dd079d 0x5a40cf43cd85ba)) (q (w 0xbf616c82fc833f 0x127a250c16f0941 0x5bc251449f82de 0x218e07088628947) (w 0x19c2038c07110c1 0x12ec2a746718606 0x17fe0b685fe8a9f 0x23ba0e9c16b03a5))) (q (q (w 0xb741e3486185b6 0x172e2e58000878f 0x22e6c5cd0001 0x171400045c38b86) (w 0x62e380008b8b 0x5ea2e3c5e502f5 0x17a40bd45e58bce 0x5ee2f5817a8bcf)) (q (w 0xb820f8c5f503e1 0x1a7c2de42e18c3e 0x7c633981f08b7b 0x189a2f4c68d0c99) (w 0x1a342ec45eb8d1a 0x177634685dc8bb3 0x170a2f7c68d0bdd 0x1a3c2f245c38d1e)))) (q (q (q (w 0xb8634782e08bcb 0x18822e2c6810b89 0x19ac32745f58d02 0x633580008c3f) (w 0x17822f3c66b0bcd 0x191431a45e18c8a 0x172e32285ca8c43 0x1732311c6450c45)) (q (w 0x5c400745cd8c2a 0x6060c0800e82e3 0x3a0bbc177001d 0x5cc007416782ce) (w 0x5d60ba800e82e7 0x3a0bfc17f001d 0x1ce400746158e66 0x18d63a2800e8c4f))) (q (q (w 0x3a322c741001d 0x1d24007464d8dce 0x19ae39e800e8c9f 0x63a007c6a7001d) (w 0x2c0c74007800e 0x36006818e8017 0x127a0c7c2df0941 0xb7c251449f85be)) (q (w 0x63e257818e8943 0x128224fc4af093d 0x12dc25544a1895e 0x12ae1b8854e8947) (w 0x9322a7c2f10721 0x7c0d54673834e 0x2c00381748d03 0x1a3e1ba85548d1b))))) (q (q (q (q (w 0x238234fc5331191 0xfec2bb46a787f2 0x15c1ae46e78ae6 0x1ce61cb83910e67) (w 0x1cf62db82030a75 0x1a5a3a0c3d31261 0x30c1f347458c7e 0x238624d85768e93)) (q (w 0x2382477c3bb0ae9 0x21da470c22b0776 0xf2c43048778456 0xc18c8396926b) (w 0x243c1ae893780ae 0x24ee16285b69273 0x24f617b82f310c1 0x138e2f2865b09c5))) (q (q (w 0x163432dc73d0b65 0x24fe2c685b28e7b 0x16424a0c26d0b71 0x9c214494384da) (w 0x16cc4a185b8928b 0x251e19e84529287 0x1a4a476c33d11d9 0x39c21146938742)) (q (w 0x11fc24082ee9293 0x253624d85669297 0x253e2c483d30815 0x23624a8c5cf0cd1) (w 0x254e4a188d987fe 0x109c21080bd07d5 0x255e172830712ab 0x109a4acc0ed084d)))) (q (q (q (w 0xc7c2a8495b860e 0xca42a9495d8646 0x39c213495f8aaa 0x258e252851092c3) (w 0x25962c483d30ae1 0x259e120858b0ae5 0x25a6293853306b5 0xe0c02280130b99)) (q (w 0x190c239496b870e 0xd2428844738bea 0xdb404e46438a52 0x19762e7865c92db) (w 0x10824b7c5ad0aa1 0x7d40ef4971860e 0x25d609588c092e7 0x71a4bbc35508cd))) (q (q (w 0xc8c26741c7806a 0xda4496497989aa 0x109a4bdc4a512c6 0xc24213497d8626) (w 0x26064ae842092ff 0x260e193832d1049 0x26024c2c22b04ed 0x16d24c0c5271306)) (q (w 0x31c06249878ad2 0x261e4c3892c9313 0x262e23380c107d1 0x26361ac800907cd) (w 0x25524c7c2f50825 0xbba4c8c2e5063e 0x25f24c9c47b08ee 0xb40d4499581e6)))))) (q (q (q (q (q (w 0x266629985b2932f 0x119c1dd83350451 0x265c266422988ca 0x13c41774997899e) (w 0x10f421c82ee9337 0x267e27684cc933b 0x268626683211239 0x268e222844305dd)) (q (w 0x1f7e1ff836f0fbd 0x11924c5c98b08c5 0xd2447d49a5824e 0x269e15f85b691f7) (w 0x19e42b049a98b1e 0xa242d349ab8d32 0x26be16485b8935b 0xa342d449b18a5e))) (q (q (w 0x154c0dd85a89367 0x26de29389b589e6 0xa4c4dcc0350221 0x24d61e089349377) (w 0x263a4dec6770d2d 0x26b24c7c69d078a 0x87c2ac49ad8b0e 0x270610185b6937f)) (q (w 0x104a4e1c36f05dd 0x1ac04d469d8d3a 0x16d41628482938b 0x16d24e3c583124a) (w 0x1d242b949c98a6a 0x2a42e547498ae2 0x153e19a854e9397 0x262a4e6c30d0999)))) (q (q (q (w 0x7e40ef49cf8686 0xc3c3fd842693a3 0xb942c684fa8ff7 0x274e03f839889f7) (w 0x273a39ec73d05dd 0x16b42d149cf85d2 0x20fc49f82ee93ab 0x275e4c98466927f)) (q (w 0x1054209801b05f9 0xb94180895485fb 0x276e02a839493b3 0x149c4c188d9088d) (w 0x32606480c493bb 0x13124efc2e50905 0x9da0cbc4dd032e 0xda4461455d8aba))) (q (q (w 0x278e05f846493c3 0x1fa24f2c3530729 0xd141c847e9868a 0x22261d2888893cf) (w 0x108a4f4c3a9118d 0xd1448749eb87c2 0x236417749ed85c6 0x155a4f7c5271306)) (q (w 0x1ccc1cb49f18376 0x111a399c30d1062 0x1ce24f9c2e305d2 0x97c12649f58602) (w 0x22e645c857493ef 0x234a4fcc52712bd 0x8ac2b348d386d2 0x27f61ec846493f7))))) (q (q (q (q (w 0xfaa4d2c3e31349 0x2f449849ff87ee 0x134a500c30d084e 0x2e447b4a038366) (w 0xcb43fc4a058182 0x15e42b24a07899a 0xba429989429413 0x13bc14985a89417)) (q (w 0x267e181899e941b 0x1692507c37105dd 0x1052508c4ef051a 0x1fb44b04a13878a) (w 0x2856305827492c3 0x104a50bc11f02c9 0x260c39c4a19878a 0x169a50dc2e30642))) (q (q (w 0xdd42da4a1d8b1e 0x28863ef85a2943f 0x162c2da4a238b66 0x289e2ea82a6944b) (w 0x28a617783750aa1 0x28ae19681bf09fd 0x5c2516c4a50ff1 0x109a517c029017a)) (q (w 0x47c3904a31861e 0x10a41c7846a9467 0x129428d4a3587be 0xe641d3835c946f) (w 0xc3c23083989473 0xfdc3ff4a3b919a 0x28f6466830f084e 0x171a519c1211465)))) (q (q (q (w 0x22ea51fc2170432 0xebc42648bb88fe 0x340058720909b 0x15c2520c0070eaa) (w 0x1294521c40107ee 0x291e1fb83e6948b 0x292623380c108c5 0x2902525c2c70b6d)) (q (w 0x6f44794a418eaa 0x131a479c09d0142 0x572263c59b0fca 0x72059c1590166) (w 0x7605281c50662 0x1f960fd81ff0b71 0x1552526c32d05dd 0x2143a74a4f83f6))) (q (q (w 0xbba528c3a10d52 0x66c13c4a538606 0xd0c3f686c294ab 0x1c5442a88131002) (w 0x2966045839494af 0x204c17783d1113d 0x108252dc71510aa 0x296c1c58a5794ae)) (q (w 0x1c5417783d11002 0xe9c1d5881310aa 0x1c5444f4a5b9002 0x200442a88c71026) (w 0x1fc1ca48c794b6 0xe4a52eca5b1002 0x231a52fc30f0106 0x231e42a881307be)))))))) (q (q (q (q (q (q (q (w 0x297c4638a5d0e09 0x231e52d880110aa 0x29761878083072d 0x2324101807311e5) (w 0x108c4ce84010b6e 0xf7c22f80b9024e 0xc041778863061a 0x1c1438a8343072e)) (q (w 0xd4442a8a5b14ba 0x117e4008813118e 0x117c530c83f08c9 0xf7c38a83970602) (w 0xd4452d8a5d0e0a 0x21544098801118e 0x78c2d882b288bf 0xcb410f855105a6))) (q (q (w 0x3c4530846510d6 0x108421480b90176 0x1c141ef845f071e 0x296c42a871514ba) (w 0x204c4638351112a 0x10fc36140f19002 0x2004180842108bf 0x29743824a6390aa)) (q (w 0x296c42a8a6307be 0x231c400881306a2 0x295e52b885494b7 0x195433081d10a11) (w 0x259442c84d90986 0x215438c84bf094e 0x195418687168cab 0x108c38484390e3e)))) (q (q (q (w 0xc3c38280b9026a 0xf442328a5705e2 0x1c5452d82ef107e 0xd0c44a833510aa) (w 0x200440988c706a2 0x3c635280f10e36 0x4d62108a2f084d 0x109a21cc5fd0421)) (q (w 0x2ec0ba45fd93fe 0x119c1fc89c28cab 0x98c126480188d6 0x21562bb85711027) (w 0xc5a3fec7fd072d 0x225621484230642 0x15da463c3dd0aed 0x295e1ee857104c6))) (q (q (w 0x15da52dc1e910f1 0x295e1ee8a57049a 0x1cba467c8e9119d 0x6a2531c0f301de) (w 0x299626684d50372 0x1ffc533c0850d61 0x3c447b842707ee 0x2044443830d106e)) (q (w 0x29a407386d294d3 0x1b4a534c81101e2 0xe5c1b38a6b92c2 0xe52536ca670732) (w 0x207e40f88c906d6 0x136410e84910ca5 0x1ed4533881f0f66 0x66c3f6843b0882))))) (q (q (q (q (w 0x1b4c180830f05e2 0x124653682d10ea6 0x59406081210e5d 0x1bcc04280e71292) (w 0xc3c24886b10da6 0x221c41b80f114da 0x124653488b51022 0xc3c46683f7084d)) (q (w 0x25241fe810c8ca7 0x121624284909023 0x233a248c0890d29 0x299240fc42311ce) (w 0x27442884837860e 0x58407848878a36 0x3c404086ac916b 0x1f435648cd8912))) (q (q (w 0x233440f83df0e52 0x1e243c7848501e2 0x58c45a84870912 0x3bc33a48b581e2) (w 0xc3426a48cd8da2 0x299e0b180f093a3 0x21c0448085001d 0x42a534c8b501e2)) (q (w 0x28d43574a6d864a 0x121c2428a69025e 0x299c07888b5010a 0x193451d86ee8d5f) (w 0x59409881230912 0x1bc407886af090a 0x121407881650246 0x1b4245ac6af090e)))) (q (q (q (w 0x28d624380f101c6 0xe641ca831f1001 0x28ee1a881311003 0x1e7c51d8a350e59) (w 0x121c24280f11122 0x2332396c8b50d5e 0x3cc51d848701ce 0x28d62e8827a9123)) (q (w 0xd44098884508d5 0x211409d8890908b 0xc1c177413b81e6 0x39c09d86ce908b) (w 0x121407888b50e5a 0x1b4209dc6af0912 0x4bc0b280ef01ba 0x121407886af0276))) (q (q (w 0xc3453240f1890e 0x12161dd85668277 0x121e0ce819510f1 0x16dc2da83750905) (w 0x159633b85648d5f 0x9d2396c83d0419 0x27343dc4891846e 0x23da45ac4b70972)) (q (w 0x1ff618686870ffa 0x28ee1968323084d 0x228a533c2090545 0x9c26a48a384be) (w 0xc1c4674a69804a 0x221a467c4290846 0x20744fa438f871e 0x11f423349f585c6)))))) (q (q (q (q (q (w 0x151a538c12314df 0x3f2539c51d0736 0xfa207ec0030012 0xc143484a7587f2) (w 0xbbc1eb8a608d23 0x29e627384ce94ef 0x168a53dc3690729 0xc8c18c4a7d8fe6)) (q (w 0x2a06278855094ff 0xac4289852f0d19 0x168c410825d0972 0x1d22541c5a711ca) (w 0x16dc25d845b133a 0xac415585130a36 0xaae2c185710ae6 0x20840c68a4d0b49))) (q (q (w 0x30c54182ab049a 0xaae2c185730ae2 0x97c28c82af0499 0x14b42d985b506d2) (w 0x14bc16185b4855f 0x208412e84b90d1a 0x14662d388e50b46 0xabc28c8a430555)) (q (w 0x160c2b985710186 0x144c1b5851a8557 0x14661d08384855f 0x16f2526c21d0a89) (w 0x1c31a48af915e 0x1c92541c7c50016 0x343b5800b000e 0x2a1e23685b8950b)))) (q (q (q (w 0x117622e83f907d5 0x1c54003800b0e09 0xa5a544c715001a 0x9fe0da825d04fe) (w 0x1352545c9790629 0x12942674a8d894a 0x2a461fc83e6951f 0x16ca45bc8b70b21)) (q (w 0x149c2a949c19382 0x2a5619e83829527 0x16d254bc3e11129 0xcdc1e34a998b06) (w 0xdd429d433f867e 0xeca29dc5b50b6e 0x2a6e1b883290a96 0x16d24e1c4051385))) (q (q (w 0xb8c1db4a9d8592 0x6ec2a943b5876a 0x1fc0418704876f 0x151626c8544953f) (w 0x133c266831f10c9 0x8845444aa189ea 0xdc0854aa3843e 0x2a9e2f585c6954b)) (q (w 0x250629389411135 0x270e2da89c30b71 0x293a554c4e70aa5 0xec43524aab8a6a) (w 0x270c16486e2955b 0x2ab629a8715155a 0x2abe2c782bf0b69 0x1b8a558c6790acd))))) (q (q (q (q (w 0x155c2788ab39296 0x288255ac9a90e2a 0x1b0a510c7150a96 0x1c542d18ab79346) (w 0x2ad42a68ab98b1e 0x26a455783751442 0x16b41db49a98b1e 0x288627988e50b52)) (q (w 0x1f7c4f8c4f313e1 0x25bc2d24aaf8e2a 0x1c5451087df155e 0xa4c361496f89e6) (w 0x2abe2998ab69443 0xb143714ab58e2a 0x158a55acab50b72 0x25bc55a49bd937a))) (q (q (w 0x2ad451085a8956b 0x26a64d48a8909e6 0x1c5c11b88591379 0x6d414684cf0e0e) (w 0x13cc4db85a90946 0x1c242c1871d0af2 0xa3647280f11352 0x16d24d4c2910d85)) (q (w 0x26a42d349bd8a4e 0xa361468a890b1e 0x167438a8aaf0b65 0xa3438a84f11566) (w 0x15442998ab88b3b 0x2a224d4c7150fbe 0x167414689a912de 0x26a655186a492df)))) (q (q (q (w 0x1c544d48aaf0aa5 0x1692146c59d051a 0xa342c785b704ca 0xbba146c59d12de) (w 0x4b4232459d8762 0x2554002831692df 0x245c15549a987d6 0x5e411d4917894a)) (q (w 0x172c2f88603033e 0xa8c1538015015e 0x17dc306820d041e 0x5e60e882d70c2e) (w 0x18341078041054d 0xb5c0bc86170bee 0x744282417983a2 0xcb419087ea8477))) (q (q (w 0x17de31787dc8be3 0x180e1a2852d12c5 0xa8c37182b502b5 0x13c38486970c1e) (w 0x146c0e481dd00b2 0xf6c303870506a6 0x8ac35383d707fa 0x265a0adc4a50dce)) (q (w 0x23fa0eec18309fe 0xc0c30182ef02b6 0x129438a830d0622 0xf6e02e81de82b7) (w 0xc54467897b0b71 0x60c0fa89970646 0x92405f80bb07b6 0x129438a80050186))))))) (q (q (q (q (q (q (w 0x2a22301c50d02b6 0x13ac2dc855503f6 0x13fc0c181de8d4f 0xd9c3a4858b0d4e) (w 0x14344bd835905d2 0x1c141858313123a 0x12940ad805d0c06 0xbbc1eb88fe8d4f)) (q (w 0xc2c3538349119f 0x129438a86030e0a 0xf9a158c2b100ba 0x1c12301c315000a) (w 0x180a353c31307c2 0x1c1247fc2ef0692 0xb8c185892d07c6 0x15dc37386a711fe))) (q (q (w 0x1c54286805d0562 0x1c12158c15b094a 0x14364c683e306aa 0x1a92353c5fb0421) (w 0x223c02888ff813e 0xd644f18704931b 0x16b454481b3131a 0x15c42bb82630a5e)) (q (w 0xc2c19289790a1a 0x56c172831f060e 0x129415882af0a26 0xac415788cf0a1b) (w 0xc52467c4a50e2a 0x233c1ac800312ca 0xac4157850d05de 0xac60ad84a50e2a)))) (q (q (q (w 0x1c5448984a512c9 0x1b0a286c2b112c6 0x70c1fe88cf821e 0x149c2c484ff0ae2) (w 0x840158913148a 0x1c54286891d062a 0xac44b1815b094a 0x2a244b3899682b7)) (q (w 0x223c02788ff0366 0xac428d896303f2 0x25e41928323063e 0x11a2027c4a502b6) (w 0x15c42bb80bf0b5a 0x2dc467446987c6 0x221c1258577145e 0x7e42c58a89036a))) (q (q (w 0x1d24252851b12c6 0x25e4027870508d2 0xc84183830b064a 0xac44b1815b05ca) (w 0x208c424404f894a 0x90448c8a890a5e 0x12942c182ab0ae6 0x2a22027c04f02b7)) (q (w 0xc0ed8a6512ce 0x1fac25284d50372 0x9140ef41db809e 0x2a24158c58b0ae6) (w 0x129426a81b903f2 0xc2e0ed804f0fd6 0x76c25281890561 0x11a633987048563))))) (q (q (q (q (w 0x11a4002824914c9 0x2a1c229446989aa 0x258c19a880d0c82 0x181c1dd81f50616) (w 0x15dc1f1871107c2 0x2a240ec81db08d2 0x129426a81b90562 0x1552286c04f0fd6)) (q (w 0x29a447f4607955a 0x143419483310e0a 0x15cc2c1860709fe 0x7cc0fb81d908d2) (w 0x76c18582b11512 0x1fac25284d50372 0xa446741db809e 0x97413084d514ca))) (q (q (w 0xcc42c585730482 0x14bc27f8a071512 0x6e438a815b0a4e 0x144c02787eb09aa) (w 0x4fa027c4a503b6 0xa0c213415b80b6 0x252c16485ba83b7 0x12743fb869a83ef)) (q (w 0xc2e19484fe8563 0x98c2b680c304a1 0x1084191890c88d3 0x2ec14088128a1b) (w 0x290c1e984230ae2 0x13c38e42818dce 0x12e422485a28adb 0x181e17384bd05da)))) (q (q (q (w 0x16e2339c58b1495 0x14403947f78a5a 0x233e1b885b89027 0x232a47fc0cb0225) (w 0x1f7c4e185b706e2 0xa4447f48cb864e 0x38c39049139346 0xcc4089491981ba)) (q (w 0x12aa4b3c4fd065a 0x30422e44ab83fe 0x26360428a9e88bb 0x24aa48cc0e51231) (w 0x34346492b8b12 0x278e1d48a808d1b 0x253a509c48b1425 0xc9c4c8494f8876))) (q (q (w 0x286e1938a1a9323 0x263a27dc2ed09f5 0x62c0fb498f891a 0x244e0c6891283ef) (w 0x253a243c169090d 0x122c50c494f88fe 0x286621e89d88917 0x1a4a28cc4890a31)) (q (w 0x123447646938912 0x28863b58a8491db 0x13124a2c0231289 0xd3c4004a81893a) (w 0x2a1e25d892c950b 0x2a7e25c84bb0aa5 0x1692556c317084d 0x25e427f4aaf8b06)))))) (q (q (q (q (q (w 0xf6c2884ab3899e 0x9b42d243db8a26 0x1f2c26c87d2956b 0x2c006864e956f) (w 0x13523e4c7c9000e 0xd4c2e04a8b9516 0xcf42844ab98006 0x2af61fd84229577)) (q (w 0x1ca55fc3310079 0xf142b0407386f2 0x14d445b89c89583 0x2c00681769587) (w 0x5c2562c4b7000e 0x179c3094ac7801a 0x2b2626c85968c27 0x119a565c3dd120d))) (q (q (w 0x22dc2da4acd825a 0x10a419088c2916f 0xc9c2d44acf8846 0x13c38c4ad18652) (w 0x8dc13b404f8e3a 0x103407988cc95a7 0x2c006867495ab 0x2b5e36b80070dae)) (q (w 0x3400580070cd5 0x1c0b94ad98f7a 0x1c3944adb801a 0x2b763c7800d0016) (w 0x2b7e3c8819b0e9d 0xbba570c4e7132d 0x1c3264ae3875e 0x189a572c00b001a)))) (q (q (q (w 0x1ee4005800d000e 0x2a0e0068a828f73 0x17ee10785fb0709 0x1f3a396c72d0b79) (w 0x155a573c75f0336 0xf7440f4ae9875a 0xc7c19387d895d7 0x8340218a5a95db)) (q (w 0x15e443b4a5b8422 0x195c2cb8275098a 0x9ea43bc6850ba2 0x2bc60548aef846a) (w 0x1e6c378847d0b6d 0x12f425c85a295e7 0x1d640cd87ca95eb 0x89257bc211102a))) (q (q (w 0x6f41124af98376 0x2b7257dc0a1013a 0xe1a57ec2910526 0x7fc0504aff85ea) (w 0x11b40ac4b01840a 0x2c1607885d69607 0x8341078015033d 0x2c1e4bc82ee833f)) (q (w 0x67e2e385ef033d 0x148a2f7c0830d29 0x198c282452386ca 0x2c261a78a488d2b) (w 0x1692585c351145d 0x289c2de4b0d89ce 0x2c3e1a28516944f 0x1b9c1f34b118a52))))) (q (q (q (q (w 0x257c4a54b138aee 0x21ea58ac5350b72 0xfc42c0487b8af2 0x2c5e07886968b03) (w 0x55a58cc2a50c1e 0x94c58dc0bf016a 0x11a458d8854963b 0x11a658e85b70ad6)) (q (w 0xaa22b5c0f10b79 0x160c2db4b1b8232 0x2c7e24d823a963b 0x84c26481d10941) (w 0x177406d80130036 0x8b411a8a3f0bd2 0x66c13a82791122 0x8d4578864a8bbb))) (q (q (w 0xbba578c5bd0c16 0x2c862aa886b06ea 0x1262591c19304e9 0x7444574437886e) (w 0x6640c98878915f 0x2c96069827890f3 0x2c9e2e385e9093d 0x182c32b85dd05ad)) (q (w 0x16f434c8619107a 0x257c46f8a769653 0x1e9437885270246 0x1e7c16b8215043a) (w 0x1cac3ce8b2891bf 0x29de3b2875101e2 0x7443d185271091 0x36c00982130392)))) (q (q (q (w 0x8b43d2817b0bc2 0x9e410e8219042e 0x20f430582d704ea 0x1e742de8af10c32) (w 0x3c43a887650e56 0x224430585bc9093 0x1d443b288490f4e 0x14243d1484981e2)) (q (w 0x17a43cd818f11be 0x1b1c51f81190092 0x82415182a7045a 0x186438782d7042e) (w 0x1a5c2de860f0cc2 0x1cac3ce87790ab6 0x64c0cc80f10eca 0x82416b42a78ea2))) (q (q (w 0x16f430786190546 0xa9c3d382370d2e 0x3c43a887651092 0x2222104ca770f42) (w 0x16042b342a78b1a 0x19fc24f85818ac6 0x21262e385cf0bd2 0x83246fc4a50555)) (q (w 0x195c13a829b0bba 0x16f434c883d0c16 0xb5410645dd8336 0x133a53bc2750536) (w 0x21ee252857310f6 0x114292821d1029 0x1e8c284850506c6 0x8ac14d86c710f6))))))))) (q (q (q (q (q (q (q (q (w 0x1e742e786690ef2 0xa6e15b872b0572 0x21ec4bc894b08d1 0x1bc415a879f094a) (w 0x272a234c7a90412 0x74428482a90092 0xa6c30d84690f46 0x5ec2e385e9031e)) (q (w 0x29dc0c881990326 0x198441e860b0d0a 0x156c34b85bd0d32 0x17743d082b70572) (w 0x1d4407882090f52 0x1de43ce872b0eca 0x172c0e78b1a8537 0x159c2bd80ad079a))) (q (q (w 0x188434b86770ac6 0xaa405480da879b 0x17a41e6849f03a2 0x6640bd85c70bc2) (w 0x186c30588911646 0xa6c3d382370b7a 0x1cac3ce87790bba 0xadc15c80f10ea2)) (q (w 0xa6e3d487650412 0xf362d189a30da1 0x1d2424d84c509ae 0x2c7423f848108fa) (w 0x11a60cd879f0b06 0x195c23488910f4d 0x66c2de86990c16 0x11a637882b501e2)))) (q (q (q (w 0x252c24084ed0799 0x1e843cf8583163a 0x141c23e88ac879b 0x15ee08c80490f36) (w 0x45c0588a0915e5 0x744154857b0b96 0x17a433f8581093e 0x64c0bd85c70b9e)) (q (w 0x19dc30588910332 0x8dc34b85bd0cc2 0x1de423483cd0f4e 0xad4078872b0f3a) (w 0x164c37882b70572 0x1d443b282090536 0xa6e47888b08413 0x16da1e6c24d0ae5))) (q (q (w 0x30c1264469907e 0x15ee2c485b6893f 0x2c1a2c0c5270aa9 0x2c822eec4a50b12) (w 0x129454545e187fe 0x223c02c88008c43 0x7fc28b46698a36 0x14dc4cd467f83e6)) (q (w 0x167229bc5550aae 0x14de29b859d875e 0x282378c1d10545 0x9942da472b80d6) (w 0x12742b3475184d2 0x2c74196894a8f37 0x43a3cfc5ed155e 0xec445847a1806e))))) (q (q (q (q (w 0x177629685dc8f47 0x15fa3d3c2d10e1d 0x1ea62cb859b07e6 0x155a43dc9510a49) (w 0x14ea456c4e90762 0x11142d448b18b1e 0x1422478c28f09da 0x254624e86970cc2)) (q (w 0x22aa104c7a70411 0xa1c47f47a7867a 0x266e17884d29157 0x1d6a4e5c4eb15d1) (w 0xaea504ca4109e6 0x14c428b42bb8c26 0x184e17a86108a63 0x29de10181fb1551))) (q (q (w 0x1aea01dc3310075 0x1122557c6ad0742 0x169c2d283ff065a 0x13cc110855695e3) (w 0x2c56d4af3875a 0x163c14885a695b7 0x1d262c18748960f 0x1522587c52d161d)) (q (w 0x66c41d48039006 0x2c6e0d989969077 0x2c860cd82f50561 0x155a541c7c51505) (w 0x8744884b2989ea 0x1dec47687809657 0x2c42df477b85ba 0x1dc1c0845708a6)))) (q (q (q (w 0x1a9c57f40b180f2 0x12c42ca43818336 0x139c2d446a7896a 0x1cae10f872a965b) (w 0x1caa597c06b02b1 0x1b40aa4b31875a 0x2cbe1648b2e9667 0x2cd61bd80b302b5)) (q (w 0x2cde23b80cd02a9 0x42259cc0750135 0xb1c0ab4b3b8196 0x22143e94b3d8196) (w 0x26e614589b8910b 0x2cfe29782c91531 0x272a5a0c0cb0219 0x13d457449cb8442))) (q (q (w 0x18c04e44f58442 0x2cd659a81589687 0x176a325c2370c95 0x46a5a2c07b0b86) (w 0x1c1208dc5c50bc6 0xe7c21b4b4781be 0x115c49a8454886f 0xa442c385a6926b)) (q (w 0x166e218859a9693 0x2d2e1ff84070215 0x160429383291385 0x1d41094b4d9526) (w 0x2d463ef8154969f 0x2d4e14984ef0b49 0x2d5616482c71441 0x110e22180cd0219)))))) (q (q (q (q (q (w 0x2c003800d0c89 0x8dc1e2856696af 0x2d6e10f86be96b3 0x2082340c1b70d01) (w 0x2d762b885730186 0x2d7e08b81190b95 0x2d861ce839f078d 0x2a0230ec3bf0c39)) (q (w 0x20543c94b638336 0x7443e84b658ec6 0x1f045ab4b678ee2 0x2da617a87cc96af) (w 0x1db250ec2891439 0xd3c4434b6b89a6 0x2dbe346884696db 0x17a5b8c52707b5))) (q (q (w 0x281c2134b7386d2 0x2dde174844a96eb 0x2dd618688b516e9 0x20c24e9c35313a5) (w 0xc2c49889571616 0x22d44e68a070ff2 0xc2e55984bf061a 0x13323fcc4bf16e9)) (q (w 0xc3421348b58972 0x2c0038ac69617 0x21d62eb8874958f 0xc343ff4b7589b2) (w 0x2de619982ee8fff 0x2af64508abd0b21 0x6aa5bdc3a10d9d 0x13644014b7d805a)))) (q (q (q (w 0x121e243872c9007 0x133a114c49d0451 0x146a5bfc1a3037e 0x21745754b8182e6) (w 0x2afa5c1c3dd0262 0x8140394abf838a 0x2b560738ad480e7 0x2bfa5aac2c516a9)) (q (w 0x123454a4aff891e 0x219e54f8866952b 0x148a561c1891585 0x12f42ee45238966) (w 0x21ee259887a8bbb 0x1b1a42fca9f10bd 0x62c29b46c782da 0x123e2478b208a6f))) (q (q (w 0x2c258ac18b1629 0x122421b40b1891a 0x122654f85e0886f 0x2c5229bc21f0a6d) (w 0x123449a45e18592 0x251401385fc891b 0x24d62a287b28bfb 0x16520fcc1f915b5)) (q (w 0x10c43b244c18982 0x1fe40dc830a8ecb 0x118a185c9cd13a2 0x25c417747f987ba) (w 0x1ebc49a87b492e3 0x205e40b8718926b 0x2a7e3eb84310f49 0x83258ac7650ee9))))) (q (q (q (q (w 0x105c104420d843a 0x2ae2590c0d301da 0x3945a34b8580fe 0x279603f89e481cb) (w 0x1c125a3c0c70211 0xb1c0064b8785a2 0xdc4a58b2f02ae 0x2dd25c4c0c7006a)) (q (w 0x2692401c803092e 0x200c38b49a588fa 0x822401c21d05a2 0x2e2e21584310846) (w 0x200c5c6c2d10e35 0x2e3e23e84649007 0x2e4637181250e09 0x1c7a5c9c0370139))) (q (q (w 0x2ab2401c80305a2 0x2ab61f582e507ee 0x2e560b6816f0acd 0x1e6a4edc05d13b5) (w 0x2ab444a479b878a 0x1a7e34f82ee955b 0x7d45614b9793ea 0x224a5cccb711126)) (q (w 0x23225cdc17702e6 0xe4417182eb06d6 0x7d45b842eb8e72 0xc9408747399126) (w 0x22241c84b9d8642 0x2e765ce8318973f 0x2e8605f80c10aed 0xbac04e83250631)))) (q (q (q (w 0x1c325d1c3ad00fe 0x1c4438b871d131e 0x1b8c0318ba3174b 0x10c440182d10d4a) (w 0x2e1e5c382cd0412 0xbac18c832114d9 0x31c2188ba5075a 0x1a94371870f01be)) (q (w 0x200c5c382d10d86 0xc641668b988633 0x232218cc4a91006 0xcf438689f5075a) (w 0x8ec0e8851d0a12 0x1c5442c87190e12 0x2e6434b86610e22 0x1c5c18c80ed059a))) (q (q (w 0x200c16886c30d4a 0x4a45c843198952 0x26341cb48598dc6 0xbc417a870d075a) (w 0x1b0c34c86391642 0x121a4fac4310d4a 0x45c16a82b9056e 0x74411582a9115e)) (q (w 0x1c4425387191626 0x162c47744878e16 0xbd455184130482 0x2e144dc870d10ce) (w 0x1c24243852713ba 0x82421889f50d4e 0x175c34186c30d4a 0xfc38b86990c72))))))) (q (q (q (q (q (q (w 0x121e1d68b968483 0x16cc1c185790981 0x14742368493092a 0xcf43d388ed0a12) (w 0x121c44a870d0776 0x175c341871903a2 0x1a6c31786970cc2 0x20921c1c7150e22)) (q (w 0x2b8a243c69f1476 0x253c1c18487103a 0x90407687150e12 0x1a9436188030e0a) (w 0x121e16887170dc6 0x419a811908b1 0x1c342ef83ad0722 0x1c44381870901b2))) (q (q (w 0xb6417882fb05ea 0x8242188413082a 0x31c06283bb07c2 0x121c053824901be) (w 0x1a6434b86390c7e 0x1a943718717059a 0x200c13882d10d86 0x209c1c144878632)) (q (w 0x9040768709129e 0x200c382815b00b2 0x1c5c37186a50d86 0x2e2c45c415b90b2) (w 0x56c05f80b90182 0xb4442c85d70d06 0xe420adc319090e 0xbd438683ad06a2)))) (q (q (q (w 0x8a438c424185e2 0x198438e847d1732 0xb3434c86970cf2 0x1c5c37188030952) (w 0x1a72114c15b05a2 0xf7410484310482 0x1b8c3528b8f0776 0x37c4c442418e2e)) (q (w 0x90438283e30492 0x1b0c4018229059a 0x8a60ad82d10dc6 0x8a409581270e09) (w 0x56e0ad82d10dc6 0x17f2114c3c90c39 0x15c1cb4241800a 0x9241f085768633))) (q (q (w 0x118e1a584628707 0x27f2243c3fd0215 0x12ec2a844c1825e 0x22d450345fd8972) (w 0x4d40bb89d08c3b 0xd6a34ec30d1402 0x7340bd446388c6 0x209e3bb87930c46)) (q (w 0xccc432801f0351 0x1cca432c4e909a6 0x9d2399c83106d2 0xf5c1ad4867845e) (w 0x21c0b2435b85d2 0x1d6c45987cc916b 0x23be07789ea9173 0x1246253849102ed))))) (q (q (q (q (w 0x1f624bbc13112ed 0x22942b947d9908a 0x2682422c5a711ca 0xc7c21048a589ce) (w 0x44413380d09313 0x74436d40d18216 0x9c01184269343 0x1c34476871893bb)) (q (w 0x12dc54349eb8e22 0x1424470845293eb 0x183419e81d10de2 0x1836078865f0c7a) (w 0x84a31ec3bb11d9 0x17e6078819b0bf2 0x232232fc36f0d1d 0x197a347c36f06ea))) (q (q (w 0x26ca470c3690cfe 0x21744b849b389e6 0x19aa4fec3bb12e3 0x135c43a4a0180fa) (w 0x3c43da842b0aa2 0x251e4a38718940f 0x2152536c8ed0df5 0x2a1e477842301ea)) (q (w 0xc1c26981db10c9 0xc2440741db89d2 0xeec53686f295c7 0x1bbc23686c11292) (w 0x61c25c89969643 0xec43504b87896e 0x252c18381db12c2 0x2c8424082d1170e)))) (q (q (q (w 0x1d410a8b6483b7 0x28ec0b2830910be 0x1e3c14c80e712c2 0x20f422a81150d9e) (w 0x252c34b85bd0c7e 0x1204236878f0f16 0x1b6a42fc0f108fe 0x2d9623686d311da)) (q (w 0x1ae40b283091401 0x11543de81151296 0x2806078846d11da 0x1dc10c82170d8d) (w 0x17e4396827500f2 0x1ebc3a981d10336 0x182c50087ab0f62 0x1dec34b85bd0c7e))) (q (q (w 0x2d94073842705a2 0x129c54383bb10be 0xa642368b2103b6 0x1bf20edc0f111de) (w 0xeec21082f10fba 0xcf44068a6d0c62 0x252436d475381e2 0x1bcc53687530776)) (q (w 0x76e0ed846d0dde 0x252c18389610d9d 0x1b6a3a9c4810f1e 0x1ef44a5830712c2) (w 0xeec240846d11da 0x1d4c240847f12e2 0x252c1838a6a8ea7 0x76c24087530f5a)))))) (q (q (q (q (q (w 0xc2403e87288ea7 0x1b3c073896102ca 0x18fc22a81150d5a 0x11b43c7894b0d2e) (w 0x28023bdc0f10902 0x109c07886970c7e 0x23bc3bd8b6501ce 0x129c54383bb03b6)) (q (w 0x2723a9c2990ea6 0x1cbc358814d00fa 0x207419283091056 0x1b4c4a5896101ce) (w 0x76c24087530f5a 0x1d4e37181db91de 0x1ebe42a80bb0aed 0xeec21180ed0846))) (q (q (w 0x1d1407889468fbb 0x120423689710776 0x1b0a3a2c0f108fe 0x129c14c89eb0fba) (w 0x76c236870d0e8a 0x76e0ed87110ea6 0x1d1606380e10215 0x259417782d1106d)) (q (w 0x12944ca84bb06ea 0x2594241475392f6 0x1f764bd84a506ea 0xf32415c2e313bd) (w 0x252c0c684b7097a 0x2be405243cd85a2 0x20de088814d10e2 0x217e38683a10e35)))) (q (q (q (w 0x120a4a3c0f712fd 0x20ac486868f07f2 0x25c6293883512f6 0x10d447e89270a91) (w 0x10dc1d0869309b2 0x1bd437686fd0df2 0x191c33686ef0e02 0x120c1b080f10bae)) (q (w 0x1f74415890d07f2 0x76c280846d12e2 0x44c35043618532 0x2b140dd81bd0442) (w 0x261c163814f0592 0x27d4177898113f2 0x11fc2408527125a 0x1c5447783cc829f))) (q (q (w 0xdc47f41bd9296 0x1fac0dc827f0d1a 0x16b42b986a50d86 0x1d4c18384d50a5e) (w 0x6e6173897b094a 0x1a8413fc06311e5 0x25244668163063e 0x10342118421120e)) (q (w 0x10d610e82d6879b 0x1540b280e70dba 0xb2419a851703be 0x261c22982b50296) (w 0x120423683cd0776 0x5920a5c0f10532 0x39c0cd82a1169e 0x1f3436e875b1172))))) (q (q (q (q (w 0x1dec22a8b2b022a 0xf340a583bb0a3a 0x19b430b88ef08da 0x20f440686410bae) (w 0x6e416885bd0c16 0x76c1b0814f037a 0x1f8a0a5c0f10532 0x217c2eb84d90cda)) (q (w 0x3c438b871f0e36 0x6f40dc814b079b 0x76c1b0814f0532 0x207441b810a8297) (w 0x1c44073803705a2 0x6f40a586d30d62 0x76c14c8361029e 0x6f62c189168297))) (q (q (w 0x234c132886d0595 0x160c14c882b0d5e 0xd861fc85ed15ea 0x4840a980630d41) (w 0xa540bb82c704ce 0x258407a80f30556 0x2cfc56240f587c2 0x1b0c148828f0556)) (q (w 0x252c1918a3b01ea 0x6f428683610902 0x239457a85ed03b6 0x3d60a585830b46) (w 0x25e4213802914c9 0xbba0a5c4a5060e 0x149c4fa89871302 0x16545ad868c837b)))) (q (q (q (w 0x15c42bb85790b16 0x154426b84eb0996 0xffc21584890d3e 0x29b41dd84290fbe) (w 0xdd42eb86830dde 0x112c073846d0906 0xa6441a83ff1056 0x76e37180f101ea)) (q (w 0xd8641587dd0d1d 0xdd41b081db140d 0xa6441a87df0906 0x2b3a0edc0f507fe) (w 0x14241dd849b0f5e 0x744367833d11da 0x11b414c87ed0db6 0xd8607886970cc2))) (q (q (w 0x1e3c42e863d0f79 0x10dc1688360886f 0x10dc3f686c308da 0x76c07a848108da) (w 0x10de4fa89ee86c3 0xd843d687ed0da5 0x3d40ed8481086e 0xd8610a82d683b7)) (q (w 0x11b437786930df9 0x10de07a81db0856 0x10ac36e86930d9d 0x1e3c34987c08897) (w 0x11b4215844b0fda 0x10dc24081db01ea 0xb2c0fd848883b7 0x24cc253884704be)))))))) (q (q (q (q (q (q (q (w 0xdbc2c186af0532 0x76c1ff848306ea 0x183437742cb81ea 0xe8436e44378c8e) (w 0x3c424c86ef0897 0x122421b86fa8913 0xad4220842b0596 0x76c2c183ff0d5e)) (q (w 0x1b4a165c46d01ea 0x3d40ed82cb0882 0xb2c36b894a8597 0x3d40ed843d0882) (w 0x76c22086c08597 0x27d44a5443781ea 0x10f416584370902 0x288207ac0f503b6))) (q (q (w 0x1f420edc21f0442 0xe241c3833d0742 0xffc48642cb81e2 0x66c3ad443787f2) (w 0x2524384443d8f9a 0xeec37584810fda 0x1dac23688ed0d96 0x3d43b387630ede)) (q (w 0x132e07a86ea8913 0x1dac4a585f10371 0x21dc33741b981ea 0x143626c821d0a92) (w 0x66c0a787710742 0x6e43b687750ec6 0x1fb4365414f81ea 0x12043b5874b029e)))) (q (q (q (w 0x53e07a84890996 0x54a0a5c5f10295 0xa4436541b98206 0x267427b8ac50bda) (w 0x1bac240894b167e 0x53c15585830ed6 0x26120a7c0f50912 0x2b3c2bb860b01a6)) (q (w 0x11b447683bb0b7a 0xb3c37145bd81e2 0x10fc4fe45d7829e 0x120423686c313d6) (w 0xb3c300894b08fe 0x18362eb814f058a 0x129c38885bd0e31 0x1c3430084810c1a))) (q (q (w 0x53c16282cf0e0e 0x66c28645bd8bae 0x52c38b885f0e36 0x1c7c38385bd037a) (w 0x1204300894b059e 0x175c0a782c508fe 0x6f607888ea8297 0x1542286cac516dd)) (q (w 0x4a40a945bd89e6 0x28ec571810302ea 0x81442388450496 0x13c43cf853b094e) (w 0x18044ce85a309da 0x1a92102c583058a 0xacc1678149003a 0x2b14122829115f2))))) (q (q (q (q (w 0x814155852f0a16 0x13c454d879f09ee 0x160c240899d0b46 0x271c16286011296) (w 0x52c2eb848108fe 0x10fc365401d829e 0xc1c4ac86ca8297 0x3c43ba894702b6)) (q (w 0x1dac265894b0296 0x720a5c01d01ea 0x28820a5c14b059a 0x252c4ce84f7135a) (w 0x1dac2c18481167e 0x7407a84890996 0x7600e82cd0296 0x7448684371351))) (q (q (w 0x52e078841281eb 0x11520a7c0f108ad 0x3c4229420581e2 0x104e0788498848b) (w 0x106220bc0f1082d 0x3c420a441981e2 0x10de0788458882b 0xe1a1c2c0f10709)) (q (w 0x3c41c4438781e2 0x114e078861a8713 0x1a6222ac0f10fe9 0x3c4406445781e2) (w 0x1226078869a88b3 0xaa224cc0f112d5 0x3c417e42a981e2 0xac607882b085fb)))) (q (q (q (w 0x1fba265c0f11355 0x3c42fd44f781e2 0x175e07888ae8a17 0x1cb22fdc0f112a1) (w 0x3c441d460d81e2 0xe0607883808c37 0x192a31ec0f1144d 0x3c45ba464b81e2)) (q (w 0x1a3e07888748cdf 0x200a0adc0f102b5 0x18ec20b40f181e2 0x9f613e88208d2f) (w 0x14ae295867f0aa9 0x552120c0230481 0x163448f467f80c6 0xcf40e8850a8d33))) (q (q (w 0x1a6e03f83968a17 0x3ea07bc0f71461 0x71a07dc0030012 0x68e0d184eb0516) (w 0x71e49981ff11e9 0x172c0bd82b705ad 0x64c0cc81cb039e 0x186441e8211041e)) (q (w 0x155c0e18a828d3f 0x24404a82c7168e 0x1cb6063815502ae 0xdc3a9c86b0215) (w 0x17844a5872c8ef7 0x1f54063877b0f8a 0x15ac34f8215043a 0x29c08f816500ea)))))) (q (q (q (q (q (w 0x1d743a187850f86 0x1af4167877305a2 0x178638e86df0dfe 0x1cb6040807d0c69) (w 0x51408587df0139 0x167404e477b8292 0x1f7606681410f5f 0x51c54182690b6d)) (q (w 0x28c395809d0442 0x51c255809a8e57 0xebc46588d913de 0x42c084872b0b3a) (w 0x12ae3e2877b0fba 0x232c0358af90145 0x42416b82b502ba 0x29cc2dc472b8216))) (q (q (w 0x1cac0a08143013a 0x2c1430c866d0ef6 0x12ac3ea821d0ad6 0x59409086350062) (w 0x1af43e285e10e5a 0x12ae38e86df0dfe 0xadc15c823510f1 0x182c16b827704f2)) (q (w 0x1e143e1856b0c32 0x18d401f80d30e86 0x1c7436f80dd01c6 0x1eba2f0c7d5043a) (w 0x2e4a395c101019a 0x1d0e23f894b0b3a 0x1dcc2f0872b02aa 0x18d40318121059e)))) (q (q (q (w 0x12ac06e80e30e5a 0x1bfc35e82d10eba 0x12ae3e2871d0dbe 0x10c422c86490825) (w 0x5543ef81128bc3 0x42c3ef80a48c6b 0x5260a4809c8d7b 0x53a04cc09902b9)) (q (w 0xdc428b46df867e 0x1c7603f8b428dff 0x1b40aa81070149 0x18c09081548e57) (w 0xf6197803c8e5b 0xf3a3aec1d10551 0xf3e20b8419085a 0x18de31b863f0489))) (q (q (w 0x10da3b9c3c50379 0xa3438f477b878a 0x1ebe1b483588f0b 0xe5404f805100e5) (w 0x14cc278893880e7 0x16042aa88f50aae 0x15342cf85b4813f 0x13c44ea459f813e)) (q (w 0x1f1657a883f13c6 0x224a3eac6f10df5 0x5923eec35d03be 0x26a41f247eb811a) (w 0x1fbe48285b287cb 0x26ba3fac58d1209 0x26dc25148038a6a 0x2036279884b122a))))) (q (q (q (q (w 0x1a6456e85370d59 0x20d648f858f101a 0x1c299899f0e69 0x24cc562800d0016) (w 0x163c41a8889038e 0x247c34c880d097a 0x1c1416781da8d33 0x88c58b86610476)) (q (w 0x2b6454187b9093a 0x163c006800b000e 0x168c28e853513e2 0x155c41285510b52) (w 0x140a39ac5fd1096 0x195c33084c30a9e 0x2a0c24e8457162e 0x1a3456c87b9108e))) (q (q (w 0x147429a8527158a 0x1cd427984d70bfa 0x288403a88148a9f 0xbc450482cd072e) (w 0x195c26284c30336 0x135c2b58457107a 0x1a344238a83093a 0x1ee4449866b158a)) (q (w 0x34005800715b6 0x13cc2fe853d158a 0x153c2aa82150e6a 0xa541fc8948906b) (w 0xbbc2c685a70b76 0xe5449b834705a2 0x87c3524295810e 0x20d455582950aaa)))) (q (q (q (w 0x1cd427884f30a9e 0xa5641a817f0bfa 0xb4441bc36914b1 0x16d42dc858d05de) (w 0x20ee00484f10bfa 0x2bdc3b6861b0e95 0x163453d82ee90bb 0x217403a85b50b72)) (q (w 0x13c42fe84891066 0x87c14a883b042a 0x2a6425488930e6a 0x155441a81f31556) (w 0x20dc177483b8a9e 0x16d42dc858d059e 0x17f414a80091076 0x155410f873509e2))) (q (q (w 0xa562a788351556 0xbbc41bc3691211 0x17f42da85b90b1a 0x2aac14a873509e2) (w 0x81214ac54f106a 0x1cc350454f878a 0x27c567828d02c6 0x16dc3e2894b07f2)) (q (w 0x163c2d382650312 0x13c429982ef0a9a 0xa545838abf0bfa 0x167c3fd87510e6a) (w 0x163c2d3826508d2 0x17f439a84f1052a 0x27e1e2841880e7 0x2222039c69900e5))))))) (q (q (q (q (q (q (w 0x169a14ac9c30fea 0x12f4153446984ca 0x16aa2cfc7ef054f 0x2b921dbc4f3076e) (w 0x1ad41d484691296 0x16c42d783b7075a 0xedc16486a2876f 0xea414a43b7875a)) (q (w 0x167c1db83ad0d6a 0xa3c367407380e6 0x65430642958b4e 0x14241b1887b0432) (w 0x2c5c33081d10476 0x224a118c5630462 0x7d42dc41d983b2 0xea629a889311c2))) (q (q (w 0x1d8c22b86790461 0xb343cb849d0e4e 0x13c417783a90f26 0x14f4367828f0b52) (w 0x2b740f387910f1e 0x16342bc89b3143a 0x1a6414a85830952 0x10943c4423180e6)) (q (w 0x114c17880d30822 0x195c2d184d70986 0x159c2bc83bb08ae 0x19e43c882370ac6) (w 0x1a64118874f08ae 0x1cc377429580e6 0xb0c4da8adc876f 0x1d8c4b484698b72)))) (q (q (q (w 0x132c1dd858f052a 0x130e03987970af2 0xcec0d6831b104d 0x140c2828add05de) (w 0x11a428e85350a66 0x1e34261878b0782 0x2c5c330878f0e4e 0x163c14a87630a02)) (q (w 0x158c11784cb0b1a 0x1e5c22b86790af2 0x6b603982310e9e 0xac41788b250849) (w 0x17443c8878915be 0x15e426583bb08ae 0x1e5c118874f0d32 0x11f4377429580e6))) (q (q (w 0xa541e2878b0677 0x1cc3cb85790996 0x2b7c26241ad835a 0x1e440d685a309ae) (w 0x1a6411884570cae 0xb0c12641ad80e6 0x2c1c57e80c31392 0x160c42285710ae6)) (q (w 0x30e03982310bda 0x30c3cb849d0359 0x1cc3c88501094e 0x11f41db40c38d32) (w 0x144402e889b0f5e 0x30c3c988930a4e 0xcec3d741ad80e6 0x16f42ce86ac8463))))) (q (q (q (q (w 0x8c42dc81f515ba 0x1740d6858f0b1a 0x149c3c788930a22 0x6b603980c30f26) (w 0x13c456281f70ddd 0x17b442585830ea2 0x149c0d684a9136e 0x1a6403980c30f26)) (q (w 0x247418f84cc80e7 0x6b62e984888187 0x2c5a118c63b0831 0xeb42aa42958aca) (w 0x824167870e8677 0xf0646b8488876f 0xce01980e91059 0x9a62d08269052d))) (q (q (w 0x2d42212c0230215 0x31c0aa4469812a 0x13ce1328ab48987 0x14160c281890449) (w 0x2bc22b2c6630911 0x17b22b8c5ed1346 0xd0c529459f9346 0x16864028395072e)) (q (w 0x22fa2d5c5890cb5 0x62445845bd8756 0x138e0d884e28d33 0x115a35ac63108b1) (w 0x2141cb47358cae 0xf0619e83c08f13 0x18923c5c8330911 0x1162312c42d085e)))) (q (q (q (w 0x278234bc2f50d2e 0xc861ca83970642 0x1e3e250819d0991 0x18de24583c50c6d) (w 0x1c422b2c5650a11 0x5f411247978916 0x242c2b547af82fe 0x1fbe2ad8ac28f8b)) (q (w 0x1ca3fac2370551 0x7d4289407393de 0x147448841f58b72 0x19a61a78668904f) (w 0xeca416c36712d9 0xb8c57143b39136 0x43419788c2906b 0x4940a9483b8212))) (q (q (w 0x163446885a8908b 0xbd404f45a58b4a 0x204e1b68812813f 0xfaa37fc3670dfd) (w 0xd3428b486d87f6 0x1a94094867e90eb 0x26c35248778dc6 0x21a4147860690f3)) (q (w 0xa242c38b0c8c0f 0x100443584488513 0xe5a224cb0d165a 0x24822c3c39906ce) (w 0x273a0d5c1ab16fa 0xf4453048af88f2 0x12ec0fc48b185ca 0x22fe5c786e283f3)))))) (q (q (q (q (q (w 0x68a072c0e901c9 0x214423141a38442 0xbb617688b088c7 0x270a2fec5fd1191) (w 0x12c427148518c02 0x22c629985b889c7 0x56a114c2dd0451 0xb9c41a415b8b26)) (q (w 0x29c402b816485cf 0x16dc1ba8a98906b 0x4bc189817686eb 0xf745c18aeb0852) (w 0x2654189861c9187 0x23264028a5c8c3b 0x23463f08a0f0729 0x10dc12281151605))) (q (q (w 0x235e19e876691a7 0x5721abc36706ad 0x4e609f8139009a 0x92e1f0824b0aed) (w 0x1a3246cc053027d 0x211c58e89250406 0x23ae0ac86e291c3 0x241658e82031249)) (q (w 0x1d12485c0e1168d 0x38406249118fda 0x4e609c8156818b 0x11aa48ac2f50295) (w 0x1322235c46714ea 0x146a48bc4570cae 0x1a920fcc51103f2 0xbc431b491f85a2)))) (q (q (q (w 0x18de1ca8397066a 0x145a490cb690f29 0x1f7c514492792e6 0x112c209492d87fe) (w 0x24ce1aa89748897 0x27a249bc0310215 0xc6618088890632 0x22c64a588b105dd)) (q (w 0x1522422c0c71089 0x18ae26c8aff0c56 0x42a49cc33d0709 0x2392133c11104ce) (w 0x74431e48e58b06 0x2546472850c928f 0x89a4b4c21d0a8d 0x1a720fec1fd013a))) (q (q (w 0x1fec418839700ae 0x1a760028a96844f 0x25ae0e780770bf1 0x7d24b6c0d515dd) (w 0x99428641f58a5e 0x2c742f688e515ea 0x25c62528ba091cb 0x25ce1e9843b0845)) (q (w 0xc1c2f8813512f1 0x11fc2bd4135894a 0x25d65ae85a68af7 0x25ee3b7849d0ed9) (w 0xe224bfc1d11015 0xf744a249818c62 0x261e31d8458930b 0x2b82472c90511c9))))) (q (q (q (q (w 0x26a653c8aa90366 0xea2b8c5830ae1 0x17c4177403b838a 0x38c0b249ab948a) (w 0x9ac0ac49ad8102 0x33e0048063019e 0x15224d7c3fb0cb5 0xfdc08541ad835a)) (q (w 0x1f0c560879c9367 0x1e7625a84af0f56 0x268a3d5c4310295 0x98c12f88a3143e) (w 0x160c1ba4263960e 0x1f0e3ef883686eb 0x16cc1b8836b1211 0x167c2f685830f86))) (q (q (w 0x21a4002826304a2 0xa3c07482cd050a 0x169c20482ee84c7 0x181c4d1810f15a2) (w 0xa3c07481ab0b0e 0xb40d081a7004a 0x1b0a00fc263003e 0x8c441402d85a2)) (q (w 0x7c22080f6821f 0x20b452f401f805a 0x20c187880f100a 0x194c16887150062) (w 0xa1c59d40f781d2 0x42c1ff80988357 0x7ec04e8805019a 0x111a04cc9c500d6)))) (q (q (q (w 0x26e401780cd060a 0x26400381a10066 0xb4437187150356 0x247c041803101ee) (w 0xbaa019c0e9003e 0xff44d940999112 0xb6019802c81ef 0xce1a989db0a2d)) (q (w 0xd1c03389db00bd 0x2aca033c07f11f2 0x13fa131c4cf0386 0x295a0e2c331038a) (w 0x2bac461812f0266 0x27dc2d785748267 0x48403e8164850f 0xc3e04287fc85d7))) (q (q (w 0xcc65638ac514f1 0x89c39985f113c1 0x111e00e830d0722 0x111c44487df0e81) (w 0x11044a44447803a 0xd1429581de89ff 0x2432295c3a51622 0x2aec39d45ed9312)) (q (w 0x2db22f8c16b02de 0x11f456646078cd2 0x1cce06387ae8ca7 0x155a3a0c44f0fb5) (w 0x139c06147c38186 0x6fc5014837838e 0x8cc1e1856690d3 0x199433385bf0bea)))))))))) (q (q (q (q (w 0x6c42a0852510f6 0xc74022801703da 0x20f454082130c1a 0x19dc24486590ad6) (w 0x12742b28363162e 0x84e1728318802f 0x2a52119c30d044d 0x147458f43198d6a)) (q (w 0x149654684aa8787 0x10bc24b833f0fb5 0xbd434b84190beb 0x199622c863b0c62) (w 0x139c36e8b7b0fc5 0x134c26b859b0dc2 0x1a0c35ac6d90ccf 0x1f8e58286650cda))) (q (q (w 0x816249840f0409 0x220e3ed8495029d 0x230e31e82d50c19 0x218403c82f7070d) (w 0x125c2168493048a 0x11c42e442f7885e 0x2a4102442d88de 0xbd448a82f70832)) (q (w 0x2bfc03c866488df 0x19042378497081e 0x11be22c86310c76 0xcfa332c7410825) (w 0x2c41c4833d0f1e 0xe7424a85c90bd2 0x192432c8665073e 0xf1422c84890c82)))) (q (q (q (w 0x18c4058c2f5077a 0x1b5436686c508b2 0x215424684aa8e83 0x199424d839f092a) (w 0x10a40cd82f10992 0xb3c0b286c9022a 0x14079808105a2 0x12361dd86d50d8a)) (q (w 0x1b243c7c0d314a9 0xdf41dd82d1112a 0x1b0c2b5860b097e 0x18c43a086d1091a) (w 0x196422c86490c82 0x123635086c30912 0x85436d85810895 0x84419e844f0736))) (q (q (w 0x67417c8389070e 0x192441e848d00f2 0xbe622c856b0c62 0x17b456a816304fd) (w 0x11bc36884230842 0x1b1425f82f90856 0x1a8436186c10daa 0x1b1a13fc37d0776)) (w 0x18f415481930572 0x1e402f81c91186 0x1f6c1c3833508a2 0xbe601f84590c62)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(11,19109863487005265641663498873737625634),(14,1094496220117393614),(15,136903090692231),(22,13893034119),(25,1062978718636040331),(29,128102769434758),(30,977373488317800582),(39,127004197142634),(51,936862535705043083),(56,923333041904107668),(57,9187564045425471750222),(76,5030634339535196795101708847538374),(79,103367400792108542871592982),(88,55497358159824927982278714902633267234),(89,990895282651816076),(97,8560329705974331482318),(98,64987511238522682488291475),(100,64383048328715367900954771),(103,544757696146978173362172469387),(104,65289816381322892860866696),(114,100615582834826),(120,136355549855927),(122,69521389070625237620080840),(123,959382729375531144),(125,963857191877664907),(126,963870386017198219),(135,114363102060679),(141,19949415999091163636252678),(153,601708682971479262575478431894),(154,8966176092743297212554),(156,544759510679549846363074363538),(157,8523413693780991590534),(164,66800826086393288456257672),(165,1540279456911474758),(167,1558296054712582170),(173,126456119214201),(179,80273610948643),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,2312459644814741140348005534531618),(189,14905419600110310195234),(190,92918531571846),(191,95117554827398),(192,99515601338502),(199,194621209362531),(203,13208413748962376736809),(207,50180425894264476946820392258879422498),(209,8892371075658583056529),(212,100066833784966),(213,6752323568832181616776),(214,62129386946608),(220,56826339524344657906688140),(222,50583642456090),(224,900821639964467334),(226,136355549880457),(227,1121528813870252205),(233,264949393987766173110248816646),(234,10994736881380184383498),(236,1085496717980688557),(237,8892168412026620747834),(238,74962256293718161576345773),(239,102266125508746),(240,128655344107691),(241,128654404575370),(242,128655344099466),(248,128452353101016640017219596),(250,129207784669357),(251,1099008064873668765),(252,1058470170803470504),(254,8855374001421467893896),(258,12765556775507206553623),(260,14362820694),(262,166033839439910),(265,8892357582454437519499),(273,101716705247376),(275,8523368657784785199302),(276,2332724718724998253256490438705158),(280,1932092074401251350),(281,1040450275608494287),(285,1630362445917470779),(286,2312442300355490579888528234397714),(288,1089990971020664967),(290,1558296054712647754),(293,1094498968694907027),(294,837769598330101906),(295,1089971177462849682),(296,1089973376486105234),(297,1089973376620322962),(305,9150666051479267647654),(307,972877035583225992),(308,1103501218134016168),(318,102266997989522),(319,684603774316732495),(320,1094498968695120058),(323,73450397948329140065583250),(324,9187573055923462529205),(326,136905372303518),(330,63779392602162),(333,1085497268072161446),(339,1121531013564604623),(340,32438948806682),(341,1121529913650462902),(343,129207784546474),(344,517972787932479526),(349,30225396254380090575880226),(357,100954161428869262558674958),(368,14499591248083033849922),(371,118210990121095),(373,716158662482206859),(374,120410953392282),(379,57495885390120745364395844905763880978),(380,14068536802800259102572108544152639390281416269879),(382,846849518089030855946956030024),(383,12027736550504451858438),(389,74962330121229603585056975),(391,69823878766430176404488337),(396,481935193277063238),(400,8412710712440176369806),(408,75264524642111064458494120),(413,1085497266461343889),(415,2028466291749516073564784185065478),(427,1053962173599563979),(429,8966171583096624423118),(432,21476286524),(442,136905506791612),(448,31133049948876931300982798),(449,1094498968694874259),(450,1504246261309063182),(451,1504246261309030414),(452,1504245711217672206),(455,71032730763035317487394954),(468,1085496717980836013),(473,73753145957113853959045320),(474,131955422773392),(475,1753174),(476,131955691233424),(480,486447589735653418),(481,1630433372470599739),(483,2028466291749516060052333485178886),(486,1117024664419942558),(487,846853145309220564801958363154),(493,1062978719843827884),(498,599232500292505204447992463560),(517,73752592536779443454320793),(521,193520221225040),(522,1540279456911474710),(523,1540279456911376406),(524,1540278906820018198),(530,7969682571958972121223),(534,14315123812294747291714),(538,21475762236),(539,1558295504352788506),(540,4169432579003291844622),(542,1080990366620844071),(545,9187437916593593720982),(547,73451135912689123448275159),(548,75264524642103368145567896),(553,3691397142),(554,8121122904),(555,420),(556,428),(558,133055739748507),(559,119311441666206),(561,1053963273782313099),(564,564566249851293671611146838159),(565,8929210537655118545042),(567,31133529613767943356276770),(569,30226576990133590396829762),(578,1666447868322136114),(579,7969952822571901829256),(580,424),(581,12618090910408166268998),(583,4243233078744013463607),(584,70730536206127803474788490),(588,8296332496021207130562548075782162),(591,950361788171845811),(592,194621209395299),(593,16242262243),(595,15705358563),(596,16242229475),(597,1982578),(608,990912328840241299),(609,8117274542246364078220),(611,4464580496829713006630),(613,63779392733266),(625,277330306866150144393750085666),(626,13282196226605859799080),(633,136904768463029),(634,1085481323140030609),(635,544999334170386520),(636,1117024664621465768),(637,1121528264047395029),(638,1117020816129196200),(639,1121514518809403545),(642,16107610289),(645,32342123342444150420537358),(646,9187573048773214306472),(652,1504264403250921486),(657,32947139713123221101887532),(658,1058472919313989746),(661,8892389103253648261258),(664,1058458625931321514),(667,1121528812594897041),(669,1099010266178748588),(674,13577348635934797389872),(679,12765664863547799822362),(686,11437508310083813433366),(690,58830449360938),(693,432),(694,129208119705714),(696,75264598415572714405855416),(701,133604958503069),(703,1675403390463148084),(707,113813212414094),(712,1117027414004367540),(717,206716307046487),(718,1085492868750647441),(719,9187573048774825017497),(720,69823878784447326914224270),(722,9187523509178924064952),(725,8966198612391037149388),(734,1040445326866129038),(735,14351864145614343323654),(736,8486466158039661658246),(737,14499438098204019736582),(738,14647012050793696149510),(739,14315123789751604543522),(740,14315123807345938333762),(741,14942159955973048975366),(742,15089733908562725388294),(743,15089887040847405711394),(744,3449143),(745,3481969),(746,3547451),(747,58827899101234),(748,3186959),(750,9039999101135031689382),(752,66526628208720),(754,14499591230488700059682),(755,14794739135668052885538),(756,3187043),(757,3187015),(758,8486475169637500330190),(759,1040445877024596103),(760,1630431714076123171),(762,55497297290312591820309286052551737350),(763,1914091969341636678),(764,56628540162062),(765,517972787932512298),(766,9150670557827942711496),(767,282280554095039643588122443794),(768,1876156),(769,65894353330339971014918343),(770,4464580488581160943638),(771,8670996659618042208442),(773,3547447),(774,3221569574),(775,3416379),(776,1612345298024710199),(777,13208332681419566997559),(778,80273610948709),(780,3547457),(781,56628540211214),(782,74962256293718162582790279),(783,3285347),(784,73450914551752541345202310),(785,14942313105852063088706),(786,15052993573043837698114),(787,1035908187906162790),(789,299615645461887276137289482254),(791,3481935),(792,3514703),(793,3187027),(794,4624906904185382819165433150668936),(795,515045623493276532892129493079),(796,3449175),(797,3514711),(798,32989308600346),(799,3416411),(800,3514715),(801,1085496717980950733),(802,1080944184179867760),(805,517946946456313882),(806,85771705991302),(807,1116972981198831736),(809,120410080764061),(810,98416425255046),(811,3449191),(812,3481959),(813,1099010266179010764),(814,13318999609771288756258),(815,132505983885488),(816,3416427),(817,3481963),(818,871610736320549318882520326214),(819,931042139241334125048058019927),(820,8670996659618042208395),(821,1053922586415644778),(823,66528037625944),(824,8892371093803075444872),(825,133605428207773),(826,83572682735750),(827,3416435),(828,3449203),(831,8117274542246028517515),(832,15436406921),(834,3449209),(835,1040449725315760270),(838,1026919683100868776),(839,8121024600),(840,1085481323139809415),(841,62128581705807),(842,1914089222441812010),(843,463919145969901590),(844,1121528264315601077),(845,936862535235281035),(846,8966153565948462940307),(847,8782530966338483356790588807725070),(851,206716307021912),(855,1098998170074448028),(858,931042138318960874972435497047),(862,4624936612328326437093035213947016),(867,2028404386284037923462673126735878),(879,470967413034733159802024464445375066095622),(883,133605831123122),(888,1414189110893436978),(895,129206643695786),(898,86871217619078),(910,7674777866107433869448),(912,819735405792378934),(914,837749804301860922),(916,927821796849270862),(917,4462667441652123926058495919726737),(918,8117283551094550700171),(919,981864992377716826),(921,72542080031429107800686726),(922,359),(924,1085496717980704954),(926,75264487762133718606119112),(929,596756015861439356207826583692),(930,7969961800084342595720),(932,9187573047676253159636),(936,15839207605),(937,72845197015616696140071048),(942,58827831918618),(946,963872582959571002),(953,517964540790104090),(957,12765664862997775466522),(962,132502695166072),(964,936862535235395729),(965,303),(967,170434436587575),(971,103371201069098900751310918),(973,111829881547431942942285874),(974,1666464917665529957),(975,9187573048773751275677),(976,65289410679054060817121425),(977,1085497268072161425),(979,13355929156955451023419),(980,13873626949019069382708),(981,1540297598853333062),(983,1080961227147001990),(988,1035926881885814886),(993,72846340961487382107504816),(994,30239925518358),(996,1116991675178483832),(1002,11585609206368337092658),(1004,601708682971479263127449272524),(1005,1504246261309063238),(1006,596755411288060781124010737802),(1007,125359158403281),(1008,113813011112078),(1009,280425572103005328766298281371077070471174),(1010,14765400237),(1011,770202407363797126),(1012,1058459725644046478),(1013,62265546468405657786728582),(1014,1026940026482163865),(1015,1117025211356913779),(1016,1058466873409683663),(1017,1612416766616289350),(1018,517946396431958042),(1019,129207381893308),(1020,1094495670428688586),(1021,972895730972352647),(1022,8523422700980246069390),(1023,69823878775441777262977166),(1024,8412701699742960402574),(1025,132505916514461),(1026,1026937277300465809),(1027,8412670174545636294795),(1028,129758144512043),(1029,1360143716006101034),(1030,1121528813870317737),(1031,8412683683694915035271),(1032,65289927318509556912562326),(1033,111611974221965),(1034,1360145915297792014),(1035,11142887365098558849038),(1036,1094477525801844870),(1037,132506722082992),(1038,118211527385238),(1039,8412701704141543784598),(1040,837771247731761298),(1041,16375980203),(1042,132506923630800),(1043,1657454962584182832),(1044,136905506832562),(1045,121510666248348),(1046,923349533773119624),(1047,6862904954082770862138),(1048,1040449725382910154),(1049,3481903),(1050,8080390062947534291083),(1051,75264524642109967228846253),(1052,7896026205551691227270),(1053,68916926097749931902288020),(1054,3547439),(1055,125359158419656),(1056,1117010367546597430),(1057,16309330098),(1058,6936818031167041331340),(1059,136905506963634),(1060,503637843795665278203456558679590902759458),(1061,136905507012824),(1062,132504909906065),(1063,7674777888648294695046),(1064,129756399468732),(1065,121508115734677),(1066,8966135548799832473746),(1067,1053929181941653603),(1068,102814941667462),(1069,8080597228530393317516),(1070,91282533493061179851276302),(1071,131955221053521),(1072,2028466290842674116885172300431366),(1073,118211795427475),(1074,72846304000435343800713398),(1075,1396179110094872614),(1076,127006882013353),(1077,132505715417264),(1078,1103514964244193426),(1079,792727552393306248),(1080,136351858475181),(1081,65289669010057027776749704),(1082,1062978718434410635),(1083,990894732963119243),(1084,792720405366407304),(1085,33853944681719847509622818),(1086,1693419988063027285),(1087,102264178589754),(1088,1360145915297710094),(1089,104584406231577663359205402),(1090,1117021362931564587),(1091,1058470170803519626),(1092,1085492868750647503),(1093,129207784136843),(1094,1058466322848465038),(1095,129207784038539),(1096,1396179110363324454),(1097,132506923581610),(1098,8486470663288824971398),(1099,15839494261),(1100,14764908605),(1101,134156593750236),(1102,13651108582383788974135),(1103,1026941125658230984),(1104,1117027414004408500),(1105,14765433011),(1106,75264524642109967430238414),(1107,15839494325),(1108,11585073225236054728730),(1109,7969817698090674757768),(1110,1085494517279621265),(1111,1089991520709894349),(1112,8892357580804700209309),(1113,170431214968882),(1114,932332544376094859),(1115,1117025764334076084),(1116,11438062316066542846002),(1117,136903493386397),(1118,16107307057),(1119,120410617397402),(1120,1094495120404332698),(1121,32438411903002),(1122,8412710711340798976150),(1123,1094498968963571890),(1124,8412683688093565460615),(1125,125358889902268),(1126,5866749245605387747414),(1127,120960306487484),(1128,8744783628215493673102),(1129,104579020079579251822182474),(1130,1058466323049431179),(1131,8043618144497229717562),(1132,8043618172539877081231),(1133,977398780709625990),(1134,1094495120471548054),(1135,1121529913650503862),(1136,75264598415575463587381416),(1137,1058466322915647686),(1138,136905506914520),(1139,118211594494102),(1140,120410617782426),(1141,990895282718982284),(1142,481935743771099215),(1143,1094493471136538771),(1144,1121523314298642585),(1145,7674741834561635860620),(1146,1121528813870252208),(1147,1040449725517127830),(1149,129207784661197),(1150,1657386792527921231),(1151,7969822201690302128264),(1152,126455716831366),(1153,6789090952341408063623),(1154,136905506914477),(1155,118761685926023),(1157,7932928700348475007112),(1159,8486466158589753508040),(1160,68916704736806203980669064),(1161,9187397382547679944840),(1162,12618036865563303231567),(1163,56631426072614),(1164,716156463526002742),(1165,1121529913046130869),(1166,8560329705974331457736),(1168,8855473096552094556231),(1169,136905506963666),(1170,136905507045596),(1171,8707921659766699933834),(1172,1121530461929537689),(1173,133606502260949),(1174,8892375604000712237256),(1175,12322934004626561294410),(1176,1040450275608510671),(1177,8966176086146227085451),(1178,911198831170329092483483123760),(1179,7969682573058819367047),(1180,12322906976431257542670),(1181,134155184070813),(1182,2028466291749552967052931537059858),(1183,9187541523578440220872),(1184,132506923532469),(1185,1117025764334338260),(1186,118211594018951),(1187,58827899101210),(1188,972895731106177177),(1189,125359158263965),(1190,1666456664415027250),(1191,1094492921246490777),(1192,9187573048775630291116),(1193,1117025764334338265),(1194,8929206035155875692742),(1195,8929264583050610270409),(1196,972895730301067417),(1197,1040450275608436886),(1198,132506990485703),(1199,132506990485680),(1200,8412683683694915084441),(1201,1094504467595583690),(1202,133605831139541),(1203,74961998034774438123348116),(1204,202317723697232),(1205,463914196288331787),(1206,11437373171306787553299),(1207,990912328639144093),(1208,1094503917570711699),(1209,1094492921246458006),(1210,75264635376617605148655798),(1211,1058466873409265803),(1212,127008761258150),(1213,8634112156672665083962),(1214,1040450275608019079),(1215,11142315362309506523184),(1216,1932087675817869326),(1217,132506923507913),(1218,1094495120403849351),(1219,343),(1221,8929215044004330766538),(1222,113809252556943),(1223,4243215057748501389391),(1224,1089990971021205705),(1225,1026942225773822109),(1226,1040450275608092807),(1227,1044962122311057576),(1228,134156593627341),(1229,127558852329543),(1230,1121521666105204940),(1231,1121523315976560841),(1232,128653061480491),(1233,1121521666105114777),(1234,133605360902291),(1235,134155184070837),(1236,9187564045975429071030),(1237,8966176092744169758924),(1238,716157013416091783),(1239,8855491118653964443852),(1240,129207381631133),(1244,7969817691493336531089),(1245,9187451419145870164113),(1246,134156593750204),(1247,8892393620597372199057),(1248,16376365229),(1253,1085494517682217105),(1254,1044962122311327951),(1256,1040455773166624934),(1257,1058459725174284427),(1259,8412701696994047139994),(1260,8929206035155875651785),(1262,118761685377159),(1264,1026942225639629000),(1265,1121528814205788361),(1266,1058460275534078091),(1267,1058460275534569670),(1269,8634058124475138539602),(1270,8671005660219488985293),(1271,1085496718115152076),(1273,136354006221005),(1275,851282596369686674),(1277,1666430276136091730),(1279,1089990971155439762),(1282,1040449725315375251),(1285,1117025764669882573),(1286,1121523315305160857),(1287,1067478470241165512),(1288,1121530463137489065),(1289,12618090910408166268950),(1290,238047958810662),(1291,716158662482223246),(1292,9187568539678377894089),(1293,1085487371528036553),(1296,837768498281513018),(1297,9187577556774378307793),(1298,133606502006965),(1301,1117024664621359281),(1302,614091710584585833374241325254),(1303,116009685147786),(1305,6715331001493094449206),(1306,1896045683048497174),(1307,1094503917571096746),(1308,579421832554398342737652990090),(1309,128107534688406),(1310,8412683685340961161351),(1311,1747451634491203618),(1312,819754099772031030),(1313,133605831155925),(1314,1094503917571219669),(1315,981904030141407378),(1316,120960977551507),(1317,134155184021661),(1318,202317723697256),(1319,1085497266528559277),(1320,6715330993793694048310),(1323,73450582456316567458594962),(1325,411077715929231053555777610326019267510278),(1326,968388282986668167),(1329,8043748777478558138458),(1330,1040455772025569414),(1331,11584825526706189508647),(1332,127008760782983),(1335,120410080518298),(1336,120410080534685),(1339,1121528813870096557),(1342,108208048433055081740124230),(1343,1049465171377447046),(1344,13208386729564038815782),(1346,8670996655768945770638),(1348,98967590600862),(1349,8523413693231168536710),(1351,1094503917638443174),(1352,995415378779332754),(1353,132506923630768),(1354,12322906976431257542726),(1356,136905507045564),(1358,134156257697949),(1359,1117024663345430617),(1360,1085494518957547689),(1361,1085466478122352785),(1362,7969898747490334834833),(1363,12064621012759039246370),(1364,1121528814205984944),(1365,132505111339181),(1366,599232500292500697545736077446),(1367,131955220938833),(1368,1896078671618916402),(1369,9150666051479267508390),(1371,9150639029324163661929),(1372,8671005660219421343883),(1373,13355924648408021327914),(1374,9150688575523980214422),(1378,124806650757288),(1379,1026919682631073959),(1380,1693419988130340967),(1381,1094495120471548039),(1383,8412710711340798935190),(1384,136903225057464),(1385,1396179110363324438),(1386,118208171532426),(1387,98967590600856),(1388,1053941280395296874),(1392,9187564043226314096808),(1395,1117019163639873575),(1396,1085495067438088337),(1397,8966144560948835467414),(1398,1094495120404390089),(1401,1121528812259319953),(1404,131953811923116),(1405,8855373998670809776268),(1408,1067467472507117710),(1410,413),(1411,136903694655641),(1412,1058466873409659027),(1413,1040450275608486038),(1414,1121530463808970936),(1415,129206509478058),(1417,8966135553199758000274),(1418,1117010367815032890),(1419,416),(1420,32989308665882),(1421,8560329705972183736487),(1422,136905506914492),(1425,170427993702441),(1427,262474119626695491017844785186),(1428,1085481872895901865),(1429,202317723697231),(1430,1121528813870317752),(1431,990887036314665105),(1432,8892262983769162653838),(1433,8117490716677812420753),(1434,39216688545572550453213186462703657100),(1435,8080633257327412322444),(1436,792713258406576143),(1437,6789217056979600720008),(1438,990891434361176217),(1439,1121529913650028701),(1440,7969822201690302128278),(1441,7674552679528794251400),(1442,23576488605835282509545478),(1443,6789108968389319221384),(1444,1121529912375025817),(1445,995412625906122888),(1446,1085496718114914480),(1449,1121530463137374361),(1450,103915124400186),(1451,1080962878159519856),(1452,111829881506892948957519927),(1455,122407096840672632358789126),(1456,2028466291749516082574179912728582),(1457,13208386729564038815799),(1459,1080992565912535083),(1461,8560181065193173598266),(1464,1085496717980680364),(1465,66800715464475091397607563),(1467,1117012018358452376),(1468,574473094970082798742581854344),(1471,1040455771018895529),(1472,8670987639219748421766),(1474,8671005660219421368459),(1476,68914564689311472878231689),(1478,16107626608),(1479,120410617389210),(1481,7674750842310646415500),(1482,203417369329699),(1484,9150675064176684843194),(1485,1085496712611577990),(1486,569517102945257196904988704902),(1487,8892357580805170086086),(1488,133605830647955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe2225c0cf0e59 0x1b3417888f30736 0x1b2416786cb0daa 0x1b0c03e812105a2) (w 0xbe636086a100c6 0x4843968403019d 0x284434803c819f 0x108406787df013a)) (q (w 0xc03e806305f2 0x9fc36c83bb0dae 0xf636186a10d82 0xe2416a84511631) (w 0x11642b586310d3e 0x129444342f9846e 0xe2419a833d0db6 0x12ac201c4590c62))) (q (q (w 0x47c0b2807505f2 0xbc41898675014e 0x1b2401e8ad50852 0x1b1416782d10d96) (w 0x1b0c36086d50d9a 0xf613f86d90776 0x199207ec0fd05d5 0x1e403b85f516c2)) (q (w 0x12ac36a86c50806 0x18c45828647078a 0x64413c42f988b2 0xbc420886670807) (w 0x1b641be82cf05f2 0x19b42b5860b04fe 0x1b443648b050d06 0x1b0c360803d01fa)))) (q (q (q (w 0xb5431e403d8d42 0x1dc0e781190d3e 0x11c41ce841284ff 0x9141bf841285f3) (w 0x6c17985bf085a 0x190417b84150296 0x9fc32386310c76 0x9fe2b58b0508b2)) (q (w 0x1b6c47684951271 0x85410e86dd169a 0x1b34362856b0d3e 0x12aa17bc6d70daa) (w 0x18c417b437586ea 0x23340b2807508b2 0x1b1433a80a704fe 0xbde36186d50d9a))) (q (q (w 0xac01487e30da1 0x2040b280d315aa 0x1b5436282f70022 0x1b0c1be82d10d92) (w 0xbde11b84528053 0x34c0ac801d0956 0xa4175806301fa 0x113436182d10d92)) (q (w 0x2cac36e402986fa 0x1b6c2dc851d0a4e 0x19042368437067a 0x2c1422c81bd0cda) (w 0xa52014c029022a 0x186421a4413846e 0xfec2f644378ad6 0x154c17784eb0802))))) (q (q (q (q (w 0x10064af85550b66 0x147429387a70db5 0x1b74110884d0802 0x198c1be86d7086e) (w 0xd8405244018912 0x252c0a889910072 0x113436b8401003a 0xb1c56b82b506fa)) (q (w 0xe62b586190592 0x9fc11a81171631 0x1b3436280390da2 0x1b0c16886c90daa) (w 0xb3c3658029056a 0x1b0c36082d1007a 0x45c0de40298d42 0x1b4479403984fe))) (q (q (w 0x1b6201ec3a70b0e 0x546178830d0c22 0x108456a87df019d 0x126c0a884290f12) (w 0x1b2436b83d30502 0x1e22067c2cf05a2 0xd8640282ef0602 0x18c56a8a170ce9)) (q (w 0x2143c48a5d11e6 0x127428886da8803 0x5441c586d90952 0x1b6a0a8c4ab061a) (w 0x1b644bf880b1012 0x2b543fe4421939a 0x108425184a906a6 0x135c28e81510732)))) (q (q (q (w 0x1b7410e81ad12d2 0x33c200839b075a 0x20f436486d706c2 0x1964582866d0ad6) (w 0x21401e82d10912 0xeb44a585aa819f 0x1294177835d072a 0x2d120a8c6d70b7a)) (q (w 0x874106861b039e 0xbec3c483ad0dba 0x66c4b684c905e2 0x2d6425581510db2) (w 0x113436686c50936 0x182c41e86cf010a 0x19e424486590ad6 0xaac255415188ae))) (q (q (w 0x125c37086370557 0x25a42a2839b092a 0x72436d85130a3a 0x21410e820d12fe) (w 0x1006364819b0d86 0xeb459887dd0729 0x105a210c03d089a 0x5944b480d3092e)) (q (w 0x1ac1ed811f0a3a 0xbc4479835d0cea 0xf43c483950bde 0x268221bc6c3010a) (w 0x6441c5820d0a22 0x135c28e84cf099a 0x10dc1cd81ad12d2 0x1b7410e84010db2)))))) (q (q (q (q (q (w 0x1b4407e81510842 0xb3c365803d019e 0x15ac41e80850d92 0x116431d8b050cda) (w 0x1b0416880290d9e 0xa622686a10d86 0x11f45c789af0b41 0x14f410e897f0db2)) (q (w 0x33e36b8a850db6 0x19d417789930981 0x15443c4810f0646 0x147406786dd075a) (w 0x122441e86630a0e 0x1b2c0e883350ad6 0xb3c36d8801007a 0x1b5c0428a8502ca))) (q (q (w 0x3f401486d30246 0x1b0c36082d10d92 0xbd435a403d8d42 0xeec517841905e2) (w 0x18ec5c780d30d9e 0x2c1422c866d0d06 0x2242067c6c30246 0x12aa0a8c23714ce)) (q (w 0x1a7c16a8151134a 0x1d40408675014e 0x33c30585d502ca 0x1b5436686c50ad6) (w 0x1b0c16886c90246 0xa436982cf0d96 0x1b0416886d101fa 0xf601e86a10d86)))) (q (q (q (w 0x5941ef80810ce9 0x33e36b8ad5103e 0x33c23e82ed0895 0xa43698123007a) (w 0xf635086c30d82 0x12aa067c8c70955 0x162c25540fd8aee 0xb94191809885db)) (q (w 0x257c428409989fa 0x1b1c151438b8aaa 0x126c2af80fc8803 0x2c6c26744218776) (w 0x112e41484aa886f 0x12aa227c01d1249 0x137c34744518d3a 0xe7c08c83c688e3))) (q (q (w 0xf1e55b87d08233 0x12aa1c2c93d0709 0x156c12843dd87ba 0x91e12384aa84a3) (w 0x12aa246c5730955 0x129425544c18aea 0x13ae2ad8590894b 0x128a27ec8190955)) (q (w 0x15bc25544a38ab6 0x15162b484aa8a23 0xfaa127c55b049d 0x160c25543eb8ab6) (w 0x15a62c484aa8abf 0x12aa1e9c3d30955 0x156c1f443d787ae 0xfb62ad83ec87d3))))) (q (q (q (q (w 0x12aa1f1c3e30955 0x156c12943e187c2 0x15be2c284aa84a7 0x12aa124c2490955) (w 0x156c25445739182 0x15d62ad88a08953 0x250a2bbc9250955 0x156c4aa45818ab6)) (q (w 0x16164b284aa8b07 0x12aa2c4c94f0955 0x24ac255458b8dce 0x16ae4b184aa8b23) (w 0x262a2f6c55b12ad 0x156c4ec45f58ab6 0x19262ad89528c6f 0x12aa333c55b1415))) (q (q (w 0x290c2554675945a 0x1ad62ad8a188d3b 0x12aa362ca450955 0x156c22e46cd94ae) (w 0x1b3e42384aa88bb 0x12aa368cacb0955 0xa0425546d59532 0x1b5e2ad88b68503)) (q (w 0x12aa370c8550955 0x2bac25546e795da 0x1f7658e84aa8e83 0x12aa3cfc79f0955) (w 0x2c4c25547e39236 0x202646f84aa8ffb 0x12aa40cca370955 0x156c18545dd8bba)))) (q (q (q (w 0x20a62ad8abc8617 0x2e621c1c3830955 0x156c12048478ab6 0x21562ad8aac8483) (w 0x12aa450cba10955 0xd6c255401d803a 0x1fe63fc84aa86b7 0x12aa45bcb3f0955)) (q (w 0x23bc25547d98fb2 0xf962ad83e49183 0x12aa3a4c7490955 0x212c25548c79246) (w 0x167e2cf84aa9097 0x12aa466ca8f0955 0x156c45742898512 0x237e2ad89fe915f))) (q (q (w 0x21b2421c8430955 0x156c235486d8ab6 0x23be48284aa88d7 0x12aa286c50d0955) (w 0x19cc25548f392a2 0x238647084aa8ce7 0x12aa47cc9330955 0x111c255424b8496)) (q (w 0x15ee2bd84aa888f 0x12aa09ac1350955 0x4cc25545718ae2 0x24164b884aa8267) (w 0x12aa484c9ab0955 0x156c3ce4287850e 0x1e7647284aa8ab7 0x12aa46ec8dd0955))))))) (q (q (q (q (q (q (w 0x25d425548e592e6 0x246e4c284aa921b 0x12aa310c6210955 0x113c255491f944a) (w 0x12ae5a484aa889f 0x2aea3d0c4450f41 0x127434a4923893a 0x129c3f146958912)) (q (w 0xac43b642898512 0x4fc0ac47e38ede 0x136454049258166 0x1db45b1874a9257) (w 0x14e40fb49338ede 0x24f617b875a8a73 0x11524a1c2370eb9 0x2dda4a7c4c10af2))) (q (q (w 0xd242fa495185c6 0x11e42fa495385d2 0x284a2fac2e90692 0x41c04e4955930e) (w 0xbac173872092af 0xdc073843f0e8a 0x2a94063872092c7 0x16bc0dc496585d6)) (q (w 0x17843af85a315a2 0x18c04e839b0652 0x28cc4b2891900fa 0x258c1db803708da) (w 0x2a920dcc7551296 0x6e44d680e3028a 0x5220a2c7551296 0x24620a4c9ad0102)))) (q (q (q (w 0x6e60b2809d00c6 0x1d6443582151029 0x1d4528875b13de 0x20f40a48a330372) (w 0x11143af85e10ad6 0xb3c3a581450fbe 0xedc01b848108da 0x1c1c3aa894b12c6)) (q (w 0x51636486e90d52 0x20451984c30e41 0x105a0a4c09500fa 0x1a5c31d87571336) (w 0x16a41db884108b2 0x39c08281bf0366 0x5941128af901a6 0x1d3c2ce8149165e))) (q (q (w 0x4163aa80cd100a 0x232c3f28af90221 0x41409081431232 0x4163aa80cd0b3a) (w 0x246452081bb0211 0x57439682c70592 0x4160a4809b020a 0x5040a388cb126d)) (q (w 0x18c48c81651466 0x4163aa8149020a 0x4242db81bb04d1 0x5040a38919126e) (w 0x2740dc80631466 0x18aa0a3c1050146 0x1d6c3ab83a1043a 0x155c3af83b709a6))))) (q (q (q (q (w 0x70c03687ed11b6 0x42c0dd8293036a 0x31c5a38a4102aa 0x28cc3908b2f167a) (w 0x1f4040874f1232 0x4140a38075010a 0x2cf452041058eaa 0xc401a8a33165e)) (q (w 0x1ba40a28707020a 0x20ea082c6a90d92 0x2be20a2c2e9080e 0x51e04d809d0b3a) (w 0x13020a4c265052d 0x87c35141b38456 0x20fc29a895f08fa 0xe6c2f041b98316))) (q (q (w 0x167440186a2837f 0x6e42dc818b1556 0x26fa0dcc5350b22 0x13c435182258762) (w 0x11f429a818b107e 0x200c29b86a284d3 0x9a613489c10b1a 0x182c30c815105ad)) (q (w 0x1fbc15a856b0baa 0xb0c37581b904d2 0x6e413487ef0592 0x1dd43b284548373) (w 0x34c134c453046e 0x9c40c48297021a 0x20aa1d8c03d0306 0x14d43f785810592)))) (q (q (q (w 0x101e0dc82e585ca 0x1a8c1d7821f0aa9 0x62427582ef03ee 0x104a2c0c5350316) (w 0x11541348765081e 0x160420481f70e02 0xedc29a83b1080e 0x270423685e084d3)) (q (w 0x1c0410f85550736 0xedc29a81f70d46 0x6e417282690af2 0x15640fd87ee83ef) (w 0xffc4f982ef065a 0x270429a818b0fbe 0x7de0c481f70aea 0x7dc0c482c30dad))) (q (q (w 0x10c42cc41f78a6a 0x186a134c4570d0a 0x9a41db42e580ea 0x1afc29a85b50af2) (w 0x87c29a838a84d3 0x514360426984d2 0xfe414384c10176 0x293c2ce85690b66)) (q (w 0xb0c16482970d46 0x62413881f704d2 0x7de29a818b0306 0x167407387ed1021) (w 0x1b8c52783af0d82 0xb2429a818b0d46 0x9c40c18189052e 0x25740b1839684d3)))))) (q (q (q (q (q (w 0x17f435285511476 0x111c2b4821f1112 0x16e42da838b003a 0x9a429a818b0fde) (w 0x21420fbc1b903ee 0x19404d80a1006e 0x19629a821f00fa 0x1be401c846f0161)) (q (w 0x1bcc37286f50dda 0x113c23683b70163 0x1bbc244862f11de 0x8dc39c87d484d3) (w 0x175437582690952 0x14d4351833b0ad6 0xb2453b82b50372 0x9a60fb82c303f6))) (q (q (w 0x2c41db87ed01e9 0x16e4377846d1056 0x1bac0f2820700de 0x18bc3718065059e) (w 0xcec55486c10912 0x62c351821f169a 0x14d40dc81f704d2 0x1be278822480cb)) (q (w 0x62c037894b1005 0x25241db406f8a6a 0x15e414a83bb078a 0x200c24089a30b6a) (w 0x62c01e86ab046e 0x1a9416785350daa 0x194134806f0d62 0x1f3a032c1f70372)))) (q (q (q (w 0x1312058c77512fe 0x34c4aa41b98e6a 0x23fc5a383b70856 0xdc3a8891f1216) (w 0x91c26041e5858e 0x16b44f583bb078a 0x1c4423681e50a4e 0xdc48883b708fa)) (q (w 0x1b0c35287151296 0x24c2ab41e58902 0x2e40a985c10132 0x244c50d82670ce2) (w 0x14d42d8835d001a 0x11f400480050a4e 0x2444063847f0b3a 0x252c27a8481006e))) (q (q (w 0x259c3a8800c8127 0xcec2a889e3043e 0x252c27a80930f46 0x11fc35287150b3a) (w 0x24e0f286c3018e 0x26610f806b0149 0x26400682211651 0x252c2ce80370126)) (q (w 0x11fc35287150d86 0x66c38b40938dc6 0x182c07f8279060e 0x1534199856b0056) (w 0x166205cc75101a6 0xef4311867d0afe 0x27ac341839d078a 0x286c58285e10e1a))))) (q (q (q (q (w 0x1c2c3898aa304aa 0x10ac352831b0e22 0x1b0c21f83b71306 0x1e1423e846d10d6) (w 0xbbc36180370132 0x1a9423f859d0902 0x109404741e58dc6 0x28c0a68063131a)) (q (w 0x2e4082414d814a 0x2a8c455826711fe 0x167401b81e5029a 0xbbc04986a50d86) (w 0x1c54371847f0902 0x66c4bc87168127 0x10c433740b98322 0x7961688104829b))) (q (q (w 0x9ea0a8c2d502a1 0x2ec3a041f78332 0x2ee36680cf1142 0x132a067c5790365) (w 0xbf20d9c3bf07ea 0x87e2f58207878a 0xb5a112c67908ad 0x16ea123c56b0c32)) (q (w 0xb443aa426988da 0xa1e2eb82370e2a 0x62c25b8b710f7a 0xad430042c38532) (w 0x1ef2161c2c3065b 0x8ac15a8b710bae 0xa6416188430c02 0x1bda161c18b096e)))) (q (q (q (w 0x1dac19dc601058a 0x64430642c38586 0x12e425b84cf06bb 0xe2e16187c1043a) (w 0x11f40bd8b5f0f59 0x1bdc0ca819d0b76 0x183415a82b70572 0xe2c3dc85d70eba)) (q (w 0x12dc1ed87bd03a2 0x1cc425d84ad097a 0x210c115876b0efa 0x62c0c68187043a) (w 0xa1a0c3c2c30f82 0x12dc1ed87bd065a 0x61c3b5818b0976 0x1fc38241878676))) (q (q (w 0x394361418b8d4a 0x6564c38414831b 0x65207dc0fb0319 0x636387871f0862) (w 0x291c54883ed0f3a 0x2f41dd819581a6 0xe644c686a4833b 0x115c31c841905e2)) (q (w 0xeec069819d06a2 0x3ec072870f017a 0x39407686c281cb 0x84c4038b9e81cb) (w 0x20141c940fb830e 0x16c0aa419d80fe 0x61c0ce421380a2 0xa1e0958a6e833b)))))))) (q (q (q (q (q (q (q (w 0x2012118c23108b1 0x223435283ad135e 0xe6422d810f0b0e 0x2f407f80230056) (w 0x196a07fc18701ca 0x3fc0ca410f875a 0x13e207fc3bb017a 0xdc19988930a1a)) (q (w 0x5dc0bf818105de 0x279c07c817302fa 0x201446482330d36 0x107c20e80e5017a) (w 0x6560c380ff07a6 0xabc27c838d16f1 0x5f40bb8b9b0a36 0x10e2119c18702e6))) (q (q (w 0x1c6c38f819b09b2 0x22f403a87070e2e 0xd4c07d83910736 0x299207dc3d30466) (w 0x283c28b4233894a 0x213c3f383530656 0x2f407d81870116 0x3ac119819507a6)) (q (w 0x39407f841d083e 0xbbc194884a81f7 0x1f9c1a9851706e2 0x61c1e9808b109e) (w 0x65420f841d01f6 0x1c12045c0ff01d6 0x3ac045839906a6 0x1b0c07f841f017a)))) (q (q (q (w 0x1fec44d83b88117 0x2f443680e501f2 0x107c045858307f2 0x213a07cc0ff083a) (w 0x3e4075889b0772 0x160c1fc80bd10da 0x3fc20e841f0116 0x1b0c07587048117)) (q (w 0x22c4e980bd01fe 0x1a92045c0ff083e 0xf4447180f9900a 0x61c07f841f0116) (w 0x2f401187048117 0x3ee07f841f0732 0x107c07d819d0d49 0x196a07dc0ff07a2))) (q (q (w 0x215c34884cb0af2 0x274438287170046 0xd0c1a882ef145e 0xf4425180fb08b6) (w 0x3fc05e83bb07ba 0x1e3a011c1870116 0x1c1c38b856b0c16 0xf4c07c40e581ca)) (q (w 0x39420f841d044e 0xc2a07cc18701fe 0xba425186370e7a 0x152c2d940fb830e) (w 0x128c1fc84cd01f6 0x89c07c858310da 0x107c20e80bd01ca 0x8e011808b01fe))))) (q (q (q (q (w 0x2ac2045c2130dc5 0x1c9424e8457046e 0xbba072c66b0c4e 0x6741a380511726) (w 0x1460c3880500fe 0x8a03fca6501c9 0x1fc24640f985a2 0x1fe0bb8721059e)) (q (w 0x8c0af81631001 0x10641db40fb830e 0xeec06982f1083e 0xeec069823081ff) (w 0x57e20f83b705e2 0x1c9422b82371469 0x4140cd80d3059e 0x65601180bd01f2))) (q (q (w 0x19542c58805001d 0x61c0ca80bd02ee 0x3fe31d80fe832b 0x8c0b1815f072d) (w 0xbc4118415f832a 0x4ec1db8a6502c7 0xeec069815f0c4e 0x3e605e817701f2)) (q (w 0x8c07c80e30079 0x84c08786a281f3 0x58c043839906a6 0x2a4417483fd07f6) (w 0x2f41dd80d307ce 0xf407383b701f2 0xd4407d40bd8046 0x2f40b1839681f7)))) (q (q (q (w 0xf407383b701f6 0xeec06980f9010e 0xfac00e40238046 0x1a45b98158817b) (w 0xba423d80bc80d3 0x3ee0c382ee81f3 0x2312087c1870fd9 0x61c41f415f830e)) (q (w 0x6560c3880e82c7 0x2a006c1870019 0x61c003400b830e 0x6760c3893e800f) (w 0x1cf2109c1871339 0x61c3ef4227830e 0xb0e0c389928467 0x268a177c1871445))) (q (q (w 0x61c33a430b830e 0xcae0c3881e8653 0x252a196c18712c1 0x61c51e4333830e) (w 0xd1e0c388008677 0x227a1a9c1870d19 0x61c444438b830e 0xe4e0c389e0871b)) (q (w 0x1e7a1ccc187159d 0x61c3ff439d830e 0xec60c389d6875f 0x16721dcc1870fb1) (w 0x61c35e43bf830e 0xfe60c3874287db 0x167a1ffc1870c69 0x61c1904407830e)))))) (q (q (q (q (q (w 0x10260c388048643 0x11a2209c1870b41 0x61c334441d830e 0x1ce0c38072883f) (w 0x1692212c187158d 0x61c4684439830e 0x116e0c3850c888f 0x2382234c18711e5)) (q (w 0x61c458446f830e 0x12de0c3892c895b 0x4ca25cc1870ae1 0x61c4844133830e) (w 0xcc60c383308977 0x181a187c187061d 0x61c5a644bd830e 0xd860c38360898b))) (q (q (w 0x51227ac1871711 0x61c0a34145830e 0x13e60c38910828f 0x12e205dc1870175) (w 0x35c20b418788f2 0x6f40a7833f06fe 0x190431d8495073e 0xe141c3414f88b2)) (q (w 0xb6c0e88564867f 0x2c2a1bfc76105be 0x1c2a1c2c9310046 0x105e1bf839f859e) (w 0x89416e82df1139 0x129403283da844b 0x149c20b8781073e 0x105e11284170f02)))) (q (q (q (w 0x105e20b839f0ec1 0x245a112c2250ec1 0xb6420b877f0336 0xb64308441785be) (w 0xad412342df85be 0x1436404877e8973 0xb6c16c85f70911 0x89216dc4170f06)) (q (w 0xb7c2864225873e 0x89413884570cae 0x14361cf837f0f02 0xb6616e82d90f55) (w 0xb76252861d0275 0xb743bf873505bd 0x14343c382d90ef2 0xdfc11289870f02))) (q (q (w 0x1ddc1cf841704e2 0x1d32112c70b05b6 0x84a112c22505a2 0xb662af879d1332) (w 0x180a112c2250e15 0xefc2aa42db8836 0xb7e1ef832a85bb 0x3221bfc3d10715)) (q (w 0x86443d40c987aa 0x12ea0f6c1ed043a 0xe7e25288dd11f6 0xf4607d84bb12b5) (w 0x149c2dc82ad0e71 0xf7405e82ab0652 0x149421482af034e 0x4d436284bb075e))))) (q (q (q (q (w 0x144be831314d2 0x77205ec4a50006 0xe0c1ed82e30752 0xd3422781730496) (w 0xabc29685ab068a 0x12942c2839f07a2 0x1dc2df40bd817a 0x1dc209ac22500f2)) (q (w 0xdbc03341dd859e 0x2792125c01d0906 0x163407d43298812 0xd36097871a868b) (w 0x1bf21c1c2d10eb5 0xe7e1f1834d171e 0x54a1d4c3e30895 0xb3c38d43af80da))) (q (q (w 0x1f443c5881487a3 0xe66070839887c7 0x11944a983d901f5 0x54434f44178586) (w 0x546112816500ea 0x15ac3df873f014e 0x174458b860f0ee2 0x3741cf83d108ae)) (q (w 0x1c6c1c1834d0e36 0x24f40ee434d8dba 0x12941c78a6483bb 0x22f41f1861b0f9a) (w 0x1d6c0048005010a 0x18821c1c0750ee2 0x9e21c7c75b0806 0x1d6c22b85d1087a)))) (q (q (q (w 0xbc424d8a64873f 0x1f445b382cb1576 0x198c2e8839f071e 0x116424484570c62) (w 0x59403a83830f2a 0xd343d98005059e 0x5920eec1dd01ba 0xe0e35d82cb810a)) (q (w 0x4640a7438f81ba 0xef4207833f05f2 0x116431880d704fe 0x5943b88075044a) (w 0x1e545828647059e 0x1efc39f80a7071e 0x1e9406e834d0f66 0x1caa08cc1dd0eb6))) (q (q (w 0x74063810f083a 0x8540a886fd1182 0x15ac30785d10d3e 0x1d40468b1708ae) (w 0x1416781650ee2 0x1efc39f80a70012 0x4643ad80dd069a 0xb4406e8383044a)) (q (w 0x23408f86fc811b 0x46607780bc811b 0x22420a7c3bb1299 0x23436e41dd887a) (w 0xbe615a839c811b 0x3121a6c0370665 0x8940e940c587c2 0xe0e11285c483a7))))))) (q (q (q (q (q (q (w 0x172a000c2250001 0x8942e6438f844a 0xf461128472877b 0x1722201c2250c45) (w 0x894170440f844a 0x107611285be85c3 0x1262227c2250b85 0x8940bc4473844a)) (q (w 0x120e1128a5a82f3 0x148a24cc2250d8d 0x89408d450d844a 0x148e112869e8237) (w 0xe2292c2250c49 0x89413f4039844a 0x5e112801684ff 0x10b2200c2250801))) (q (q (w 0x33c2294225844a 0x4ac37140cf88aa 0xd44537442d85a2 0xd1e1a883468a6b) (w 0x10b416885350dc5 0x3dc0e0810c885b 0x62a0e0c3f707fa 0xd1c04380090006)) (q (w 0x111c23a87f8868f 0x107c28b8ab90952 0xd1c029805906a2 0x17041bf838c88eb) (w 0xd4400187e1072a 0xf3a1bfc34700a6 0x126431982fb0026 0x18ec10d83b70b8e)))) (q (q (q (w 0x2ec12b823503d6 0x251c22c85f90c1a 0x7440cd89430552 0x1c6438b87090e36) (w 0x113438387130e06 0xfc23a837f094e 0x4c409b8115085a 0x208426041eb868e)) (q (w 0xf5c2318405028a 0x2435286c30826 0x14c3438839026e 0x20640018131085a) (w 0x7ac1a3805906a2 0x126c242838a828b 0x115c38c8679083e 0x5143848943046e))) (q (q (w 0x4c409b8115020a 0xd1c02983510fc2 0x2c245c04053885a 0x2924029817700a6) (w 0x5161ee8464826f 0x2a020f5c0311059 0xcc295421b8e6a 0x1662019c3a50a52)) (q (w 0x8cc4f342a98aba 0xa8c02382a4868f 0xd4620e85c6808f 0x1b821bfc30310c9) (w 0x37450b438b894a 0x1ac164815c874b 0x31c3a980fa879f 0x5c34a43d781ba))))) (q (q (q (q (w 0x10162498772802f 0x104e17a898108b1 0x99a20fc8990529 0x171a216c0eb0062) (w 0x73c2b1841d096a 0x10760b582370396 0x18f40e581cf0931 0xa962b585d5054a)) (q (w 0xf3e06383cf0019 0x108a226c0eb1205 0x1152068c0d1090e 0x2c9c2b144638926) (w 0xd2c1d844759646 0x6f41dd80fc890b 0x3dc1f541bd82ee 0x14ae22089dc890f))) (q (q (w 0x96c0f48aa705fd 0x1a3c22a8247063a 0x84410781690326 0x1a0c41e83870d4e) (w 0x1164582856b0c62 0xbfe03a80110c36 0x86416a82a50d55 0x1544294885c8a6b)) (q (w 0x135c1cd8aaf09a6 0x4429a868f05fe 0x20f4013802500ea 0x2c1434186a70ad6) (w 0xbfe35f81050d5a 0x1a3c14f84d716d5 0x1d430d820f048e 0x15ac41e8027004a)))) (q (q (q (w 0x1a3c26b881a853f 0xbfc14f8215117a 0x1afc4ee842b081a 0xb441678195020a) (w 0x20401380890a56 0x109c46f84288113 0x16dc45e84b8832b 0x11542bc83330cce)) (q (w 0x10ac220810f0d7e 0x6540108487120e 0x1a8c09182e7000a 0xa7e079808902ca) (w 0x9f613e8b3b0499 0x11042bc84550d7d 0xbfe48384c10856 0x2abc1e38a951269))) (q (q (w 0x12b43fb851d117a 0x1ab435f85970b72 0x15e41ba80fb0d46 0x19b422c863101f6) (w 0x50c2db8b050d06 0x9f417f82db0216 0x1417883130042 0xb9c472801d0d46)) (q (w 0x115444c824685b7 0x1a0c353801d0a6a 0x10ac22086bf160a 0x48c14f82db084e) (w 0xb4408280110d46 0xcec0b28115059e 0x26a14fc0f30112 0x214c0a081470fca)))))) (q (q (q (q (q (w 0x24dc08880d101ee 0x5940028949085a 0x3cc044829f0062 0xdc41b7889681a3) (w 0x1be4036809d0b32 0x50658286830f9e 0x51e00085df01b5 0x103445982790156)) (q (w 0x202c0b580430336 0x15ac305883d0c36 0xdcc04d42db820a 0xb6c0a042ff8146) (w 0xbfc10a842b0022 0xb440688441021e 0x346044829f0062 0x95c05584e10905))) (q (q (w 0x1a3c5b38279048e 0x22141df86a704ea 0x1a0c41e860b02d6 0x2c142b5860d013a) (w 0x4cc05e813d00da 0x59400880050006 0x414220843b0856 0xc4c017819105a2)) (q (w 0xa7c01882ff042a 0xb3c0688995021e 0x192a017c0f30112 0x48c3758237083e) (w 0xeec017819508ba 0x45406883130852 0xb440b28105059e 0xf407980050112)))) (q (q (q (w 0x1a940f5810e805f 0x1b4401787f90d86 0x117c16140899236 0xbc37186d10112) (w 0x1b8c17382c28113 0xdea068c02f0d86 0x3ce4a28461104e 0x88442e81ab000d)) (q (w 0x3cc254871b110e 0x94075800309a6 0x7fc582866d004e 0x20f44a2846106f6) (w 0x224041870d0ad6 0x27403a8215025a 0x43c03680a501a2 0x1a9436180310dc6))) (q (q (w 0x15345154089805e 0x2514230837b0112 0x274052844101a2 0xc4371810f00da) (w 0x22601786a50d86 0xec419a85190e35 0x1c11084590c62 0x216c0ac80cb03f6)) (q (w 0x1d4041870d0112 0x43c036809d014a 0xc437180d1087e 0x22601786c30d4a) (w 0x5640dd81fb000d 0xc2443940d1814a 0x1b403580fb000e 0x4ce4ee809c81e7))))) (q (q (q (q (w 0x42c08880cd01e6 0x3ac0188089085a 0xbc36186e30d4a 0x1a9401881328113) (w 0x4ce01786c3005e 0x3ca0a0c02f0d85 0x10b4088810b019a 0x50407586a50062)) (q (w 0xbc371802f0266 0x11340a4815c81e7 0x88400380cb0356 0x29422080eb0132) (w 0x1b8c087806d0062 0x26601780f30d4a 0xabc38c85d70e11 0xa140ef822b0a22))) (q (q (w 0x249406882b503f6 0x1400182cd027e 0x2740528505004a 0x34635286e300da) (w 0x20f440a893b0e11 0x134438c856b0a8a 0x4141728717017a 0x3e404c8a2b01a2)) (q (w 0x22400289450482 0x9403a844101d6 0x20c0528215004e 0x43c0368031013a) (w 0xbc07986a50dc6 0x1a92013c02f0d86 0xc43614089805e 0x233a044c02f0112)))) (q (q (q (w 0x4440dd800703f6 0xb9c07d82ff085a 0x3ac08580cd13ba 0x9c37186c30112) (w 0x3ec07c802f0d4a 0x102400282e7120e 0x224075810b019a 0xbc35286e30d86)) (q (w 0x8cc2d94089804e 0x1b0c044810f06e2 0x165204cc02f004e 0x134426b8b050d06) (w 0x110438f842b034a 0x151401786c30112 0x13dc38b83130852 0x9b427582c9000e))) (q (q (w 0x3ac37180990af2 0x1c6c220871f0856 0x1b0c044843b077e 0x233c01780270d4a) (w 0x224013810f0466 0x22fa003c02f0d86 0x9e37183df024e 0x1c01382870e09)) (q (w 0x2e43e2402f8dc6 0x34c0768105046e 0xdc04d81bb0222 0x128c08780fb0016) (w 0x51406580cd165e 0x4ac1aa80570696 0x1c1423e80630116 0x1b8c3618007004e))))))))) (q (q (q (q (q (q (q (q (w 0x9e01787090d4a 0xbe077812f05bd 0x1914196864300fd 0x5dc1c4851905e2) (w 0x25e4072407f85a2 0x1fc19a83b1110e 0x116414a86310af2 0x1ca403a83bb02e2)) (q (w 0x8dc16581650656 0x94c007803d15aa 0x1c9416880bb020a 0x9c017800702ee) (w 0x226073883480ff 0x1a8417580d305ed 0xee4197809c8117 0x11ec16184a70dce))) (q (q (w 0x51405d88f908ee 0x1f403181050116 0x22435086cb05a2 0x193203fc02700fe) (w 0x1a8c073816500fa 0xbc003807f007a 0x48c326407f804e 0x9c017807f0262)) (q (w 0xcf437d4027800e 0x1c02017c6f30712 0x177c06d8105019e 0xbc03c80770002) (w 0x30405389050be2 0x116431882f10de6 0x11d203fc4890cc6 0x1a9c2bc84eb04aa)))) (q (q (q (w 0x72c15a87010d5e 0x8dc4a1864b02d6 0x182c33c807f0fea 0x2c142b584570d06) (w 0x10343778895097e 0x4543758027000e 0x10a401e8863020a 0x1924450407f8182)) (q (w 0x1fa4253832106d6 0x1fc1878409072a 0x252407d842b0882 0x58416888e710c6) (w 0x30401e80e70d46 0xba03fc027027a 0x1144214811905e2 0x1bd40a8402f87c2))) (q (q (w 0xbc2ea860b0dca 0x29c22c856b0c62 0x41437780750c9a 0x1fc16882cb02ca) (w 0x1a8c3758027000e 0x159a017c03d01ce 0x66424d841d0796 0x1bec448888b0326)) (q (w 0x115c3058679056e 0x8dc32587f50ad6 0xe5203fc1151286 0x14cc57d40898812) (w 0x3ec1bd8b010117 0x1bea04cc09d006e 0x145c2dc82b5128e 0x26440e80fb06e2))))) (q (q (q (q (w 0x1bcc03f88e50496 0xb4408286eb004e 0x164026805b022a 0x1a8c017807d02ca) (w 0x1b4a017c03d01ce 0x108c21d804d8052 0x250c08b815080b3 0x18540b387250cd6)) (q (w 0x1641ea83d30e5e 0x1c2b5860b0baa 0x250c1404059804e 0x47c41781770cd6) (w 0x4140038059022a 0x298a02cc02f05a2 0x293202dc0e70052 0x2c1426b86450cda))) (q (q (w 0x147442a85a315c2 0x5cc0c08515052e 0xd41ea83fb02ee 0x334085810d1292) (w 0xb4400388e50876 0x13402d82e906b2 0xbc013805b00b2 0x1fe073804c80b3)) (q (w 0xbc013805905d6 0x1fe013807e80b3 0x2662b582371429 0x20bc0bb819b0502) (w 0xc3c0b28a170c4e 0x164042807f05d6 0xbc1688105000e 0x7443f4866a80b3)))) (q (q (q (w 0x20bc0cd88c306c2 0x59450b8627022a 0x41400382eb061e 0xd8203fc08505a2) (w 0x1fc02d840900ce 0x39c01e405b804e 0x136013804c80ff 0x6f205cc11f0985)) (q (w 0x1234327857908c6 0x45415a864b08b6 0xb44082815502ba 0x1c940bb80270e5e) (w 0x14741e040bb800e 0xd7c335837b03a2 0x5cc3928729055e 0x1c05c872f02ee))) (q (q (w 0x1b4175805b004e 0x182c2ea8150819f 0x1cec3dd80d18ad6 0x33a06dc2370bae) (w 0x16403f804d0902 0x2e4365404d805e 0x249c06d40cf8e4a 0x29c08f80b3056a)) (q (w 0x1ebc59c89388167 0x252422c81070c62 0xa428a80bb15b2 0x5d40bf817d07d6) (w 0x5dc0b987290302 0x9c00380b30e5e 0xbac02d82d1020a 0x5940a185b88167)))))) (q (q (q (q (q (w 0x2b6410e850b00ea 0x5f432285150176 0x1ca40c0817502fe 0x1c397817702e6) (w 0x112a05dc2eb004e 0xf840aa8951016a 0x2ec08f80b91182 0xefc1b880cf0166)) (q (w 0x1341cd836f06ce 0x1fc175800700da 0x136017805900b6 0x221c22b849b1561) (w 0x8dc0ab82b501b6 0x239c1dd83e1016e 0x414053811f01f6 0xbac013835905a2))) (q (q (w 0xfac47380fa8167 0x11bc14b40b7804e 0x5f408783250222 0x2dc19680fb0302) (w 0x2cc39781770052 0x16c1688027000e 0x24427c402985d6 0x1c9436580cf142e)) (q (w 0x1fc17580070052 0xa6026802f00b2 0x2dc08f84f509f1 0x134014801d007a) (w 0xbc013805b00fe 0x48445a402980b2 0x128c1a3810e809b 0x4ec1c2830d07c2)))) (q (q (q (w 0x9c430d86b711ee 0xf5a02cc6a1000e 0xe342ab865f0076 0x1d402c8215117a) (w 0x3c08f816510c6 0x1c02682d1020a 0x1faa01dc6a101ce 0x1c0078007023e)) (q (w 0xcca02cc6a101ce 0x2442a8195060e 0x1c01d801d00b2 0x91a01dc6a101ce) (w 0x56415a8533117a 0x1a8407381650096 0x16409080270076 0x115202dc02f0052))) (q (q (w 0xe1c17884270856 0x1afc2bc84590c62 0x1d435682d91332 0x16c1bd83b50736) (w 0x4840b2804b00ae 0xec02c86a101ce 0x1fe0148027005e 0x1fc43684ff1051)) (q (w 0x16c1bd83b51332 0x56413580570012 0x39c0b2804b02aa 0x484013803b0d42) (w 0x16e017802900b2 0x186c10a85571179 0x207451d83070d6e 0x33402d80fb065a))))) (q (q (q (q (w 0x41403a804b02aa 0x16409082d102ca 0xa401d86a101ce 0x3ea025c027005e) (w 0xcb421183010382 0x16608780e7000e 0x16e10a85551179 0x1adc02d82e50729)) (q (w 0xdb41bc83731062 0x41402c800f0172 0xec025804d05a2 0xbc01486a101ce) (w 0x522007c027000e 0xa6086810b006a 0xfac43682e90765 0x1d1406084f4805f))) (q (q (w 0xbe01780bc8077 0x12e16482c70015 0xcf4316863f11a6 0x18c0178719152a) (w 0x26e4199803b0e0a 0x1b8c1cd83bb0836 0x1c3401387110d4a 0xc7c003831705e2)) (q (w 0xbe00786c301da 0x9c388839b0631 0xee00782f10e1a 0xec38c86490179) (w 0x57c087844106e2 0x1b0c076802f0846 0xc7c0038317001e 0xbc00782d2805f)))) (q (q (q (w 0x10ac44b8454805f 0xdc411984410e3e 0xee00786c3021e 0xec361895905a5) (w 0xa2017c02f001e 0xccc2dd840b0046 0x150c564851d0af2 0x1364582866d0d06)) (q (w 0x334352871f01e2 0x1c5c38d86e30d86 0x1024087838509f6 0x1a941d383ad0756) (w 0xbc1cd800f0d86 0xbe19986e28053 0x3c003815b05a5 0x1361f084228077))) (q (q (w 0xee007803b0e3d 0x16604e80350095 0x16e0aa815d11b2 0x1b8c361834d0e39) (w 0x384026407f8d4a 0x1c00e807f0e0a 0xcca026c6c30882 0x1fe02686e30d6a)) (q (w 0x34c07682f70209 0xdc27c80b390aa 0x13403f80f505c6 0x110435286e3000e) (w 0x1c059404d8d86 0x225455283e480ff 0x1fc07080c710c6 0x110435286e3000e))))))) (q (q (q (q (q (q (w 0x304599407f8d86 0x31c431842301f6 0xbc453e40b381c2 0x2de211842710da) (w 0x40405dc04b0271 0x127422b8657016e 0x279438e8719006a 0x1fc35a80b30e0a)) (q (w 0x1c5c35286e3000e 0x1c2402686c30882 0x9c00780290076 0x1c24013804d0f3a) (w 0x3c01486c30882 0x10fc552403b8076 0x80c047808a809b 0x1904441407f800e))) (q (q (w 0xdec19a84590c62 0x10a438682f100fe 0x4540608a050e22 0xccc036815502ba) (w 0x3c013804d01f6 0x218c07080090052 0x3c35280c70076 0xcca026c00f0dc6)) (q (w 0x9c371801d0bda 0x1fe007803b070a 0x57421180cd07d5 0x192c17b82b501a6) (w 0x5a400c81468117 0x22c13a8ad3022e 0x1c242068105046e 0x1343828063007e)))) (q (q (q (w 0x1fc35286e3000e 0x9c388856b0c16 0x33405d4019801e 0x3b44dc842307d6) (w 0x1c1435286e3004e 0x1fc003800f009a 0xa402d40198032 0x1343828063004e)) (q (w 0x3c35286e3000e 0xe84285405b80fe 0x2064110871907c6 0x1d402b80550096) (w 0x404052809d042a 0x9c38887090052 0x18c01d83850e1a 0x1a94003804d0e0a))) (q (q (w 0x3c371805b0032 0x2940dd81108033 0xa400c804b006a 0x1c026870500c6) (w 0x6600786e30d4a 0x2c07d81ff1669 0x2740508035006e 0x33400c88eb11b2)) (q (w 0x18c03f805b0196 0x1c37186a50e0a 0x134014800f004e 0x57446c89568033) (w 0xccc35286e311d6 0x18c013843f0052 0x1b8c003804d0e0a 0xee00780190d4a))))) (q (q (q (q (w 0x147429687a70e31 0x2c5c330802f06f6 0x1a9437180630e12 0xa40c580570e1a) (w 0x10fc07d80270e22 0x1c02687050876 0xec02c800f0032 0x1b8c352870500c6)) (q (w 0xa40078007009a 0x2d0a007c00f0d86 0x1c1401b86e700ae 0x15cc47483990586) (w 0x1c09683dd028a 0x3c35286e30d86 0x18c00e81588033 0x9e00781290652))) (q (q (w 0x13f409280c70189 0x1b0c00780070e0a 0xb1401340298dc6 0x1b8c01486a50032) (w 0x1b8c3618589001e 0xbe16288ea804f 0x17c0c5803b803a 0x4a400c8009000e)) (q (w 0x3c352802900c6 0xaf40a9404b8dc6 0x102401d404d8196 0x2740dd83ff019a) (w 0x154005803510de 0x18c026801903ae 0x1b8c01481290d4a 0xffa01dc00f0d86)))) (q (q (q (w 0xd5c0dd8409019a 0x16601a809d0136 0x334028830101f5 0x5640a98069003a) (w 0x15c02c800b0582 0x9c026803b0096 0x64014812900c6 0x1a9437186c3001e)) (q (w 0xb3412782b28033 0x1c1409481d7003b 0x62403582c1108a 0x1b8c361800f000e) (w 0x72013c0190d4a 0x26e200ec00f009a 0xb1400e402981da 0x1b8c09480090032))) (q (q (w 0x17b200ec00f0d86 0x18340cd87170ca6 0x3c1938029020a 0x6435286e30d86) (w 0x3ec1b7802e8033 0x6ec1ff80cd0032 0x154437809d042a 0xd400e81c900ba)) (q (w 0x3c094804d0016 0x9c35286e30d86 0x242c0dd83ec8017 0x1340aa800d006a) (w 0x1c1409280e1018e 0x1b0c00780070016 0x2e01386a50dc6 0x3ec00682430191)))))) (q (q (q (q (q (w 0x3840638aa5006a 0x1c1408784f9024a 0x9c005806300da 0x1c36186e30d4a) (w 0x1e00782cf001e 0x54a005c52d0aed 0x2fc038400f84be 0x5d405a823f06a6)) (q (w 0x1c07b83e68033 0x112c4a787d2803b 0x124c36f8038804f 0x11643208027085e) (w 0x1d643dd873b0f26 0xedc167876f05a2 0x9e3d88719000e 0x1244014c3111471))) (q (q (w 0xc3fe84a7004e 0xb3c13e80810022 0x48c00e811505a2 0xc437d8007135a) (w 0x1b6c38c80e30d72 0xc01485ee805f 0x1f2c0cd80988007 0xbdc06a827e8053)) (q (w 0xf1401480030f26 0x26b409187b1005e 0x1d643dd873b0102 0x1bec167876f05a2) (w 0x1c1db86db0d72 0x85c24c40298e32 0xa740c9819905ae 0x2c1430b845304f2)))) (q (q (q (w 0x9a017c56b0c16 0x114c13c822b0332 0x15ac305827f0776 0x1dbc3d8879305ee) (w 0x1c641688759059e 0x1cec3dd8007076e 0x9c11a8276804f 0x1eec2b5860b005e)) (q (w 0xb3c3b782d10eb2 0x1bec17580d3007e 0x54a013c7190d72 0xbe4fb824d04c2) (w 0x33408084090139 0x16bc17b84c08073 0x8c01c867f02a6 0x1f43b78759004e))) (q (q (w 0x18c01782eb01a6 0xb3c014866b0242 0x1ae437d871905a2 0x2b443e940278db6) (w 0x105407d809d0862 0xeec1a581010206 0x1f423284670cfe 0x18c59b82eb01a6)) (q (w 0x9c22c863b0242 0x1ae437d80290cd6 0x1c38c83b70db6 0x9e37d802708fa) (w 0xddc0488b4b07ad 0x31c06e815302ae 0x70c0064029823e 0x2545a3855704ca))))) (q (q (q (q (w 0x1552017c2010122 0x2e41f685b1012e 0x8743e88029005e 0x1d42b58523042a) (w 0x29c06e80c7074a 0xb3c3ac876f004e 0x1b6c35c86fb05a2 0x9e3dd873b0e32)) (q (w 0x114a014c1cb0a19 0x100c33e857f04b2 0xe624d87f2805f 0x184c13d822b0841) (w 0xaa420a403b8336 0xfe34285d10c72 0x1c5c386898f0e21 0xf143b3404b8e1e))) (q (q (w 0xa445a0404d846e 0x15e1f9886080ab 0x16e17682c71379 0xe8448a82f50cc9) (w 0x1e643da87d70f9e 0x12841de865080bb 0x1ae35387c680d3 0x1c640188a71589)) (q (w 0x1fe40186731441 0xccc1c68a1b06fd 0x1d4440408b88fe 0x24626a83970322) (w 0x1c62938071108d 0x10ac21883850411 0x25e1c785f2812b 0xe4204cc1910419)))) (q (q (q (w 0x3da04dc3030756 0xb0c09b40a58062 0x29605287048167 0x2d625884b311f9) (w 0x1cfa05bc49b0919 0x211a05dc169041a 0xc8c2fe40bd8952 0x226a060c527104a)) (q (w 0x27c3da40c58ad2 0x10cc23840c98f9e 0xf3a065c007076e 0x37c59e81090516) (w 0x1c1409380c709ea 0x1a9437186c3005a 0x16341df40cd80a6 0x36e293882505de))) (q (q (w 0x229447a82231659 0x38627380c3106e 0x116a072c3330fc9 0x4ac24240e7858e) (w 0x2dc40f984c481d7 0x24a2076c7391126 0x27cc25d40ef8ade 0x3ce40a802681e3)) (q (w 0xd3c161809b0d49 0x1a60b7806881eb 0x74a07bc4a901d9 0x8e4117801705f6) (w 0x9ec3f180f989b6 0x1c8c3b4819b1266 0x17443b7874b0eda 0x176a080c4570cae)))))))) (q (q (q (q (q (q (w 0x4c081c07b089e 0x2a602080a9020f 0x1a406b803b0461 0xbd4309896b12da) (w 0x15ac30585010336 0x231a01dc4570cae 0x1232084c6cf093e 0x2484308410f849a)) (q (w 0x46606b8068822f 0x3ea08fc007076d 0x8453f412189e2 0x21c55c40218146) (w 0x184c4b58118810f 0x12f40a787f08233 0x13b41a285a6824f 0xd3c04d82c28253))) (q (q (w 0x1140834127824e 0x126c5ac84a4825f 0x4ce0a6811e8263 0x4de38f87170e36) (w 0x2a8c16e40bd817a 0x149c37186a500b6 0x4dc05e8093018a 0x2f625484bc80b7)) (q (w 0x3163b6814d0ee1 0x147419a877b1269 0x72416a85130a36 0x54408a87f51152) (w 0x35413a855b02d2 0x182c2ea867901a6 0x115c229866d0c82 0x12a458284590ad6)))) (q (q (q (w 0x4e611b811f000e 0x16c05e811f018a 0x25b40218106817b 0x66c30d880b04f6) (w 0x20f4305811f043a 0x1f5c3e782370ad6 0xdf405e87750e8e 0x1db40998770817b)) (q (w 0x1be409180d0818b 0x47c06a819b0f6e 0x9d40b4845301a6 0x4e411b856b0c16) (w 0x11ca068c05b018a 0x32419b852501aa 0xcd453887b500ba 0x47c380892f05ea))) (q (q (w 0x116432386310c76 0x1f5c3e78b050742 0x3443a387c70f32 0x12a4423805b017a) (w 0x2f6062877480bb 0x174c1cb839b0a91 0x21fc263868905e2 0x1c08f87650b36)) (q (w 0x1dd426c819b043a 0x3161be876d0ee2 0x18a42bf83f105f9 0x3262f385e50cf6) (w 0x10d439b82b9056e 0x10c40a684df09c2 0x48c00e40d18962 0x8ac01889ad0982))))) (q (q (q (q (w 0x1aec45c864501a6 0x34404686fd073e 0x18ec30b860b0af2 0x2c142b5868f08aa) (w 0x47c218837d08b2 0x1c0438271007a 0x76062805d00b6 0x72c26d849904e9)) (q (w 0x18340dc860b039e 0x48c3fe849b0ad6 0xc44d680e304fa 0xf41d2864f0022) (w 0x1afc3808087010a 0x1f3c573821d000e 0x31400e87c70fae 0x7602e805b04e2))) (q (q (w 0x2cac34983f50a19 0x137c21a80d10572 0x25b408c40878862 0x1f3421e8795073e) (w 0x19b43058657010e 0x1a3c22a863b0c2e 0x1164582856b08ae 0x47c2188271017a)) (q (w 0x21e280805d003a 0x195c4b680690c25 0x1dc2b584570c16 0x87408f838100f2) (w 0x1f5c3e78ae70742 0x7404387750f32 0x7602e850104e2 0x6fa02ec7350c25)))) (q (q (q (w 0x135c44d882508da 0x10c422a868f0af2 0x214060839680d3 0x1a400e4087875a) (w 0x1743cc408d823e 0x2343e786bf010e 0x74076849b023e 0x1d42fc401d80b6)) (q (w 0xa9408a82a102ca 0x9d413c80d301ae 0x8642b5860b0336 0x12ac234405b848e) (w 0xdbc005405d916e 0x26ec544408793da 0x1204005405580aa 0x23602e830b0017))) (q (q (w 0x1dc2060c27105a5 0x12bc2b140c583ba 0x45c3e64107896a 0x7540558096822f) (w 0x10c009816b03d2 0x202c448827504f2 0x2122009c19b0c36 0xae444882b70326)) (q (w 0x4c3b68737046e 0x44a04bc21d086a 0x140404b41138e66 0x182c41e8b050c2e) (w 0x115c33c855b0ad6 0x164c25484bd000e 0x182c13880c5003a 0xc2c01e41198ad6)))))) (q (q (q (w 0x6e209cc84b0267 0xc2c02e413b8336 0x135c09d86f9007a 0xaac043849b0272) (w 0x1c00e82710232 0x8740098434810f 0x25a08cc5010027 0x164c28081190f6e)) (q (w 0x185c13880c5003a 0x15ac305883d160a 0x40a04bc4570cf2 0x1c9c17d804312da) (w 0x184430d880b0ec6 0x182c41e819b0c26 0x47c22b86570ad6 0x15dc2228332818b))) (q (w 0x2cac01e851d00ba 0x87406286f90f22 0xaac24d8b050cda 0x126c08b801d04e2) (w 0x47c04380970556 0x7413884570cae 0xbb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,70730683825116388485349511),(3,215),(5,1121525513590120562),(6,98967590600851),(7,6678527585338155761804),(9,792375328036014906303717367863),(11,284758551601791832739608313890),(12,61964200569817425712857222),(14,1117021915640709175),(15,136903090692231),(16,576949579437758370963937960078),(17,14161666199),(19,1917034),(20,32947139713123221101830187),(22,13893034119),(23,289712427268365160154757783574),(25,1085496716705767610),(28,1612416774937829446),(29,71028598223926865468809271),(30,152),(31,127243907144467899847467030),(35,1414163272303001611),(37,69521278372140895469199448),(38,65893319875754501448589363),(39,127004197142634),(40,7822351841237635571851),(41,14698537099),(42,616559427904770183294339956881),(43,19441987904646748472609581715368853510),(44,38884340944657124205303164315441938572),(45,48058601809368489382076471),(46,1080993118621745207),(50,16174653495),(51,936862535705043083),(52,132506922721367),(53,206724829847640),(55,1121528809977520273),(56,614091105937141006585109389427),(57,1121528814138654798),(63,72845898036935740183429178),(68,954876934013198478),(69,72846304022958839898226845),(70,1121525510368862322),(72,747785607533317614725862613051),(73,16175046814),(74,1040445325859299417),(76,166037463900202),(77,1040445326933696657),(79,103367400792108542871592982),(82,527426233402416929304369832074),(84,351299464444698639),(88,747790745615525802462866235440),(89,71032472508619935760752774),(90,202317723639887),(91,134152364900451),(92,8117283551094886260876),(93,166042362265635),(94,1117024664419778618),(96,12483543095),(97,8560329705974331482318),(100,31240902246727872919410604264603706307752577269794),(101,8121098313),(102,990912328437784734),(103,544749838202951158768449142842),(104,465559451732929040347490465124660741259323),(109,1121528814138884241),(112,75264524642109967228846224),(114,109963042463901),(115,9187329823606205292658),(117,986401031759044747),(118,132506923581626),(119,1121513417552896114),(120,9150643533480527052914),(121,1360215734286155790),(122,71032915293537445891784861),(123,1085496718249115763),(124,1282446674325913446501296919814730836045250594),(125,14228750536),(126,124258908258418),(127,235859405758615),(128,4746653355894327899029282692218902),(129,2877845207782632013830),(130,1490998),(131,203417369485362),(132,9187496464489939107954),(135,73752813762583294704238706),(137,4868313150590490742850395346894982),(140,792375328036555339358983217207),(141,2139975449782253600774),(143,86),(144,1121528814004502732),(147,61481561743303711740610094460568494130),(148,9187528014428624224440),(151,2878029864163984162831),(152,916146661986501892092209881143),(153,16711885004),(154,1751943688038268943),(155,136355549855902),(156,136904768585842),(165,1540279456911474758),(168,4828538781645542729975934756489438383936126994),(173,126456119214201),(177,14832853192),(186,98416089710726),(187,124804368777350),(188,282282671486147433461031764002),(189,14905419600110310195234),(195,9187473964635891630194),(198,1117010365935927318),(199,194621209362531),(203,13208413748962376736809),(206,1121526064285843656),(207,50180425894264476946820392258879422498),(209,8892371075658583056529),(212,100066833784966),(213,6752323568832181616776),(214,62129386946608),(217,517967839459205205),(226,136355549880457),(227,1121528813870252205),(233,32342455257716895141478406),(236,1085496717980688557),(237,8892168412026620747834),(239,102266125508746),(240,128655344107691),(241,128654404575370),(242,1302582),(246,490934144315301922),(248,128452353101016640017219596),(250,129207784669357),(251,1396146124410241031),(252,1058470170803470504),(254,8855374001421467893896),(258,12765556775507206553623),(259,6937391256114866212516770131591240),(262,166033839439910),(265,136903762043084),(269,517972787999858726),(271,7890704121567751854611087714009160),(273,101716705247376),(274,1747451637243011144),(275,9187559541275551695048),(276,2332724718724998253256490438705158),(280,47834259308566),(285,1630362445917470779),(286,2312442300355490579888528234397714),(290,1558296054712647754),(291,491568),(292,100617327632498),(296,837768498751094899),(305,9150666051479267647654),(307,972877035583225992),(308,134156257820765),(324,9187564044872695849074),(326,136905372303518),(333,1085497268072161446),(339,1121531013564604623),(344,517972787932479526),(349,30225396254380090575880226),(353,121510733349021),(357,932332544376094865),(368,1769969634775760968),(375,1121530463473434833),(379,63225878470678),(380,1121497472822034493),(389,136903761952921),(404,1058462474557333643),(408,9187564043223227007144),(409,14832697501),(415,55497297290311987246705503494408912910),(418,136905641001160),(424,247603725516224686323537100806),(429,8634067138824910782578),(430,11207573546),(449,1787947744971800582),(451,1504246261309030414),(453,71032915243979706371031154),(455,1823976541990764550),(457,121510599155912),(462,1121499673657581682),(466,716158662683549838),(468,1121516715685077106),(471,7564011833272860573841),(472,986399382491603098),(475,1753174),(481,1630433372470599739),(486,1117024664419942558),(488,3689767698990916796488),(493,1062978719843827884),(497,8855491059270000443406),(500,963886882650996851),(508,72845934799811251266502796),(512,52174227224088951577941800193437548550),(514,517963990900072474),(515,1121508469750571122),(516,116562259992721),(519,1747451636638908488),(521,463918595677175822),(523,581898015048859899945064489075),(524,1540278906820018198),(530,98967590600871),(538,21475762236),(539,1044962122311057585),(540,1121523864255914168),(545,9187437916593593720982),(547,1067469673812541582),(548,75264524642103368145567896),(553,3691397142),(554,8121122904),(555,420),(556,428),(565,8080637785666051260531),(577,50180385232885341968700090921890496518),(580,424),(581,12618090910408166268998),(582,134155586650226),(583,4243233078744013463607),(588,247605841542286926641138581510),(593,15705333875),(594,129208120270962),(595,15705358563),(596,15436898419),(598,1085484071852146845),(603,1085495068377948360),(611,4464580496829713006630),(613,63779392733266),(625,277330306866150144393750085666),(626,13282196226605859799080),(633,136904768463029),(634,5792971277609919979657),(637,1121528264047395029),(642,16107610289),(657,1072086299343593208859802615822),(664,1058458625931321514),(667,1121528812594897041),(668,1098991022443438237),(669,1099010266178748588),(679,12765664863547799822362),(685,1666451723256750181),(687,16712114290),(690,58830449360938),(692,16443416690),(693,432),(694,129208119705714),(699,136905037152370),(701,117110606110834),(703,1675403390463148084),(717,206716307046487),(734,1040445326866129038),(736,8486466158039661658246),(739,14315123789751604543522),(743,15089887040847405711394),(744,3449143),(745,3481969),(746,3547451),(747,58827899101234),(748,3186959),(750,9039972078437486870642),(752,66526628208720),(755,14794739135668052885538),(756,3187043),(759,1040445877024596103),(762,1058466323318284403),(764,56628540162062),(765,517972787932512298),(767,282280554095039643588122443794),(770,4464580488581160943638),(773,3547447),(774,3221569574),(776,1612345298024710199),(777,13208332681419566997559),(780,3547457),(781,56628540211214),(783,3285347),(787,1035908187906162790),(791,3481935),(792,3514703),(797,3514711),(798,32989308600346),(800,3514715),(811,3449191),(812,3481959),(813,1099010266179010764),(814,13318999609771288756258),(816,3416427),(817,3481963),(825,120958427046002),(827,3416435),(828,3449203),(832,15436406921),(839,8121024600),(841,62128581705807),(842,517973337956999210),(843,463919145969901590),(844,1121528264315601077),(846,124259378307186),(871,136904365719666),(874,136905036890226),(875,1117022462577901683),(888,1414189110893436978),(895,129206643695786),(898,86871217619078),(910,7674777866107433869448),(932,9187496482084272898162),(953,517964540790104090),(957,12765664862997775466522),(964,936862535235395729),(971,103371201069098900751310918),(973,111829881547431942942285874),(976,75263048690874751508447377),(979,13355929156955451023419),(980,13873626949019069382708),(993,72846340961487382107504816),(996,1116991675178483832),(1005,1504246261309063238),(1006,136903963148402),(1018,517946396431958042),(1019,129207381893308),(1028,1121525515335155826),(1029,1360143716006101034),(1030,1121528813870317737),(1033,111611974221965),(1034,1360145915297792014),(1035,11142887365098558849038),(1041,16375980203),(1042,132506923630800),(1047,6862904954082770862138),(1049,3481903),(1054,3547439),(1061,136904768684146),(1062,132504909906065),(1067,1053929181941653603),(1068,102814941667462),(1071,131955221053521),(1075,1396179110094872614),(1076,127006882013353),(1080,136351858475181),(1082,1062978718434410635),(1083,990894732963119243),(1084,792720405366407304),(1086,1693419988063027285),(1088,1360145915297710094),(1090,1117021362931564587),(1093,129207784136843),(1095,129207784038539),(1096,1396179110363324454),(1097,132506923581610),(1105,14765433011),(1110,1085494517279621265),(1111,986405980031524979),(1117,136903493386397),(1123,136904365981810),(1126,1058473471284396146),(1130,1058466323049431179),(1131,8043618144497229717562),(1133,977398780709625990),(1142,481935743771099215),(1144,1121523314298642585),(1152,126455716831366),(1158,75264635300050911911919730),(1159,8486466158589753508040),(1162,12618036865563303231567),(1166,8560329705974331457736),(1167,129754990026866),(1169,109412029908202684592807978),(1171,8707921659766699933834),(1173,108203325485551235583762470),(1175,12322934004626561294410),(1177,886435798775119776134854410298),(1181,134155184070813),(1184,132506923532469),(1185,517972784979566618),(1187,58827899101210),(1191,945853786403782744),(1194,517963990832963606),(1204,202317723697232),(1205,463914196288331787),(1206,11437373171306787553299),(1207,990912328639144093),(1211,1058466873409265803),(1213,8634112156672665083962),(1215,11142315362309506523184),(1227,1044962122311057576),(1228,134156593627341),(1229,127558852329543),(1231,1121523315976560841),(1235,134155184070837),(1236,9187564045975429071030),(1238,716157013416091783),(1240,129207381631133),(1246,134156593750204),(1253,1085494517682217105),(1265,1121528814205788361),(1266,1058460275534078091),(1267,1058460275534569670),(1277,1666430276136091730),(1286,1121523315305160857),(1288,1121530463137489065),(1289,12618090910408166268950),(1296,837768498281513018),(1311,1747451634491203618),(1317,134155184021661),(1318,202317723697256),(1330,1040455772025569414),(1336,120410080534685),(1349,8523413693231168536710),(1353,132506923630768),(1358,134156257697949),(1359,1117024663345430617),(1360,1085494518957547689),(1361,1085466478122352785),(1369,9150666051479267508390),(1373,13355924648408021327914),(1378,124806650757288),(1392,9187564043226314096808),(1395,1117019163639873575),(1396,1085495067438088337),(1401,1121528812259319953),(1405,8855373998670809776268),(1410,413),(1411,136903694655641),(1412,1058466873409659027),(1414,1121530463808970936),(1415,129206509478058),(1418,1117010367815032890),(1419,416),(1420,32989308665882),(1425,170427993702441),(1429,202317723697231),(1430,1121528813870317752),(1431,990887036314665105),(1438,990891434361176217),(1443,6789108968389319221384),(1449,1121530463137374361),(1450,103915124400186),(1451,1080962878159519856),(1457,13208386729564038815799),(1459,1080992565912535083),(1471,1040455771018895529),(1474,8671005660219421368459),(1478,16107626608),(1479,120410617389210),(1482,203417369329699),(1486,569517102945257196904988704902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x542043c34f0165 0x182c08f80d301aa 0x16c08f40978baa 0x7401980728167) (w 0x16a2019c37d00ba 0x1ce18580ef0242 0x1d8a062c0f700b9 0xcca07bc76d0c26)) (q (w 0x1adc37c80db09e2 0xec3c680b2822f 0x126c15a80f7022e 0x149c07685770daa) (w 0x17416984570cae 0x31408f8271003a 0x3d4584401d8066 0xe3c02087f48067))) (q (q (w 0x2c8c291817b0416 0x35415c82b71122 0x47c123860b01ae 0x87411b856b08a6) (w 0x1c6c38487030e26 0x49c3b987668077 0x83c3b184950152 0x7a41398b2b12d2)) (q (w 0x35415d848303de 0xfc12d84e101ae 0x1a3c336883d0cf2 0x115c12386ab08aa) (w 0x1bac10e8b050ad6 0x1c8c3b48771162a 0x17608f8007003a 0x1fd416a820b0a45)))) (q (q (q (w 0x5a40a881151632 0x34c06a8891020e 0x114c30585d50cf2 0x8dc08f856b08ae) (w 0x17601d805d0153 0x1dd2059c34f08d5 0xee01d805d0152 0x1dd202ec3ad0f11)) (q (w 0x7da062c11f00d2 0x178c08e40f581ae 0x11c0b580f50706 0x26f415a8b190546) (w 0x4c42b183c90af2 0x182c2ea86790ace 0x8dc08f856b08ae 0xec06280ed0936))) (q (q (w 0x6dc4cb403b803a 0x11e25281c5119a 0x99c43881b50849 0x3fc30440c58222) (w 0x38c13c838b14ca 0x64406280d301ba 0x129407680470ada 0x316138801d0076)) (q (w 0xf6c06e85dd021d 0x98c0c281830222 0x11c2b680c51566 0x7401d84a501da) (w 0x1c078803d04e2 0x2c1a01dc01d0076 0x120452540478616 0xc2c09485a8818b))))) (q (q (q (q (w 0x16e44bb892681bb 0x38e29684790692 0x29345ab80470db9 0x19b4138899709ae) (w 0x6d421c40ed960a 0x3c627784cf099a 0xda427683451045 0x7d40fc89970a26)) (q (w 0x3fe0c481830a5e 0x147429680f101d9 0x3fc01d801d07b6 0x3b600e803b04e2) (w 0x2832078c0470079 0x7401d803d0616 0x168a07fc0070bea 0x48c5c7410f8266))) (q (q (w 0x132c11b83bb0dd6 0x13b408785790ac6 0x3fc562852f033a 0x126c00385f501e2) (w 0x3b416984570cf2 0x3fe01d801d04e2 0x7437581310de5 0x314078410f823e)) (q (w 0x13426540c58b1e 0x13622b86790ac6 0x2d4c562852f1539 0x31401e804d0af2) (w 0x115c33c80ff021e 0x7401d80ed0936 0x38c02640c5823e 0x384111849b01ba)))) (q (q (q (w 0x1a943508579054e 0x2a4c41280db05de 0x31427380650a4e 0x7401d8007023e) (w 0x28341488330809b 0x266a062c30b165a 0x202401d40db8322 0x760268271003a)) (q (w 0x132a01dc19b1121 0x10440e9856704b2 0x136c06b80d5041a 0x1dc4080819b0c22) (w 0x1db44bd89330ede 0x15ac41e82710ed2 0x7422b86790cae 0x1f4400987ca809b))) (q (q (w 0x182c41e8b050c2e 0x1c5a070c01d0ad6 0xbdc05d8115012e 0x3840e889430076) (w 0x47c0268237020e 0x19e42b5860b107a 0x58c113403b88ae 0x5ac05d404d915e)) (q (w 0xff406383e88177 0x38623e8b8f02ae 0x83c2838b2b025d 0x35415d81d30a42) (w 0xfc270857d01ae 0x2c542cd84350b32 0x19b430b84570eea 0x15ac41e8b050d06)))))) (q (q (q (q (q (w 0x1dbc3b48b170cc2 0x162071c21d003a 0xfa403e805f171e 0x2e40678a2103c2) (w 0x12040368b3d165e 0x26b4375800705d2 0x1d8a02cc7090d96 0x1d9c3bd8003067a)) (q (w 0x45441781230102 0x267c3b1405f8ede 0x11b419983c511da 0x28840708b2f0ece) (w 0x11c1858a0d16aa 0x1aac071805f00b2 0x128c38486cb0dd6 0x47c00384590c82))) (q (q (w 0xec3b8801d0ede 0xee2b5883d0176 0xae406a819306a1 0x10417b820d056e) (w 0x3cc0e889430bae 0x19e4083883d004e 0x182c11b80f508ae 0x87408f801d0ad6)) (q (w 0x45404b871a8083 0x1043e8894305ee 0x2ec01d8237020e 0x115c33c856b107a) (w 0x97c34c403b803a 0x7413886cf0212 0x129c05e80418076 0x79c29d4047803a)))) (q (q (q (w 0x96c02cc2b50576 0x91c22a84e10af2 0x1c8c3ba8b150b36 0x1dc410e80070ed2) (w 0x47c00e8b050d06 0x1204276813880fb 0x2d4c5aa87dd0666 0x11c03e80818abe)) (q (w 0x11e01d86cb0dd6 0x2cac349851d04d1 0x10d42bc80d1056a 0x2c42cd843108aa) (w 0x19b430b803b043a 0x15ac41e8b050d06 0x11c08f84590c76 0x25fa03ec01d004e))) (q (q (w 0x1efc3e6805b05aa 0x47c013813700fa 0x74023856b107a 0xfd429f85e080fb) (w 0x19ec0c7857f0476 0xae42e385e70bd2 0x10d42708455056e 0x1c0c389859b0862)) (q (w 0x1a0c30b811f0e3e 0x25e58b8661160a 0x16cc174836b088d 0x2142de83330cb6) (w 0x141c19c83d08173 0x4d205ec1d10f4e 0x103c40a80cf81aa 0x2f428f8541005e))))) (q (q (q (q (w 0x1a3c22a84df07ea 0x2c5c330856b107a 0x115426f80c8805f 0x1a0c218859b00d6) (w 0x64c22c863b160a 0x15ac41e81d1041a 0x185c21a82b9056e 0xbc34940bd960a)) (q (w 0x2c143368431016a 0x47c25f80bb017a 0xbe013856b107a 0x29c403d8abb0f69) (w 0x63c2848335008a 0x173c2e386510bb2 0x1d1c3e382b70572 0x64c0cc8435016b))) (q (q (w 0x1c0410e820d102a 0x19840e88097005e 0x15ac58b8617107a 0x1f425f8047160a) (w 0xbe00e80270076 0x138c1dd82f30295 0x1bc4115822d129e 0x1a3c08f82d5042e)) (q (w 0x114a04bc56b0baa 0x2ee24c85c7019e 0x1dc0c982b70572 0xf8c306824700f2) (w 0x15e405c8795012e 0x11645b384550c76 0x1f5c38d8a9f0d76 0xbc39f87bf0dfa)))) (q (q (q (w 0x74003811f004e 0xec03e84bf008e 0x8b40f682d6805f 0x1b5415a86f102da) (w 0x198411d851d06c6 0x2c5c2b286170baa 0x9c0e88b050ad6 0x7401780410936)) (q (w 0x133a017c0470076 0x843c4403b8786 0x22a010cae9075a 0x214010404188fa) (w 0x28fc15b84008043 0x1e6409a896b00f2 0x1c1db802112da 0x9c457387470f8e))) (q (q (w 0x86410b82150f9e 0xbc402e40478d7e 0x25ec30880f70d56 0x47c01780a90eda) (w 0x85c306405d803a 0x2ac06b823d03a6 0x137413a827904b2 0x2c542cd819b08aa)) (q (w 0x1a0c39187690eda 0x1f62b5860b160a 0x8435b86b300b5 0x47c0038247042a) (w 0xc1438e86268043 0x1e2425683a5064a 0x1adc36c8075075a 0xb542bd897f102a))))))) (q (q (q (q (q (q (w 0x15ac41e8021056a 0x115c32b805d00fa 0x1c08f802f0182 0x1e42045c01d004e) (w 0x47c035805b012e 0x5b41238b050d06 0x9c08f84310bae 0x1dc0c980ba80b7)) (q (w 0x1edc3c8806b802a 0x25fc40a860d0e6e 0x16c16a82b9056e 0x7442b5883d023e) (w 0x25fc37c405b804e 0x16c010808b05aa 0x20f432b805d00fa 0x11642b584570c76))) (q (q (w 0x1c060802f0a7a 0x8600e8027023e 0x299418a8aa1132d 0x17c06989ad0596) (w 0x7413884a3007e 0x10403f403f805e 0x16e01782711396 0xd6c02fc8d70a05)) (q (w 0x247407d851d0936 0x22b42a9884d0666 0x16c3b1802f003a 0x147424d805e80fb) (w 0xb1c48f899708fa 0x1f40ed82210ce6 0x135c01f805b0ec6 0x1bac58a859b0d56)))) (q (q (q (w 0x1c06082710d96 0x190422b8027023e 0x1984582868308b2 0x8400e802f162e) (w 0x8ec11580b6807f 0x16cc15a851d0bae 0xc740a5405b8b6e 0x166c4a784e30776)) (q (w 0x8b458286830862 0x175c10b816d0456 0x17e013811f048e 0x644274803b0535) (w 0xb542bd860d095a 0x198429e805f056a 0x9c0e884bf162e 0x19ec15b87a88077))) (q (q (w 0x154430f824709ae 0x28428e818f042a 0xcd440985070aca 0x1a0c1d68085072a) (w 0x1f658b8661160a 0x17e25f853d00bd 0x183437a86e500d5 0xb5415c82b7102a)) (q (w 0x1a8c03e86ef00be 0xfc0e880a90076 0x3040328021097e 0x116431d8027023e) (w 0x74017856b107a 0x2b9c02388808043 0x182c41e82710162 0x1dd4017856b0baa))))) (q (q (q (q (w 0x1f2201dc01d110a 0xfe02089cb0ce6 0xccc07d856900b5 0x7c2020c8ad109a) (w 0x10041fc851d00c2 0x19cc05a82c7123e 0x1d400a80770326 0x88440a860d0f92)) (q (w 0xfc3cc8041042a 0xf401d84bf0152 0x1f1c44286bf0e02 0x175433080210eea) (w 0x15ac58b8489107a 0x19400e8271004e 0x1392010c0c1005e 0x84c224403b8cba))) (q (q (w 0x14cc40681b501ba 0x133c4d48ae1086e 0x7413884a309ce 0xa3201fc02f0042) (w 0x195c017806500ba 0x1d22023c02108ae 0xfdc12e88a3030e 0x231c3678109121a)) (q (w 0x9c425380470abe 0x760038021003a 0x12dc4cc403f807e 0x157c425813905c6) (w 0x8400e84e7007e 0xb40ad401d805e 0xb4400e81050e3e 0x103a010c01d020a)))) (q (q (q (w 0xd9426f8711043e 0x17840d6808707de 0xe6c1d5840912d2 0x18ec10e871306fa) (w 0xbe582866d08b2 0x177c10781cf0001 0x6c1cb80d900ea 0x1c444aa848b05e2)) (q (w 0x279438280a70066 0xb43528095005e 0x1c2438f84bf0dc6 0x842b6811f0e06) (w 0x20f422c863b043a 0x6e00e87070ad6 0x68c371809300e1 0x7438386c30d4a))) (q (q (w 0x6c38d80210ada 0x28c1cd81ac8037 0x133c5bf803509ae 0x137c170402d9566) (w 0xe6c1f785db035a 0xd8c1ca808900f6 0x159411d8335008a 0x1b0c352802d0936)) (q (w 0x1984389871f06fa 0x1d40c8821d162e 0x74438d820d002a 0x87440b856b107a) (w 0x20f438480210e36 0x1c1c00d87190ad6 0xbc40484015803a 0x2a8a016c4a30916)))))) (q (q (q (q (q (w 0x1c4401680410ce6 0x18ec08f8093019a 0x19842b5883d08b2 0xeb43718719162e) (w 0x1c7c01080950d4a 0x74383801b0e12 0x740f24015802a 0x740f280148037)) (q (w 0x8614780dc802b 0x2e7420489e701f5 0x2d1c0638443006e 0x7c5c2870501be) (w 0xa3c35286e3000e 0x26c40ef402f8d86 0x120458783a700ce 0x1b8c36180150042))) (q (q (w 0x54169802f0d4a 0xde34e84fa8043 0x123201fc2490751 0x14c01f817702ea) (w 0x1d2201fc55f003e 0x1c253803f006e 0x284429c80e6806f 0x157c1ce840711e2)) (q (w 0xde01b803f851e 0x1c5c2fd83350b81 0x1c640e882d3003e 0x20f440b80750e12) (w 0x8400a80070ad6 0x1c42020c71b043a 0x1341cd8497005a 0x267c26784d7035a)))) (q (q (q (w 0x18ec41e81910082 0x128c22c856b0c1a 0x87408f8007002a 0x8438c81d10e36) (w 0x1b0c37180370e12 0x86010801505a6 0x147419a89e3121d 0x1c12016c6950bf6)) (q (w 0xa240338537001a 0x744016807301de 0x7c38b802f0e32 0xeb4361828f000e) (w 0x572006c6a515e6 0xcc4137806d09e6 0x2cb458684b7018a 0x3427381c711e2))) (q (q (w 0x1c2414783ad15e6 0xb4c36186e30d4a 0x740f280150042 0x84406d8386801b) (w 0x7e00683cc802b 0x126c30681b30051 0xbc426984cd0322 0x1dc03c82290296)) (q (w 0x6b41b284d7002a 0x18bc31d821d1656 0x32c2f0866d1066 0x15b4582848908b2) (w 0x1c4c38187090a02 0x10c4006885f0e1a 0xadc1234021823e 0x6b429084e1033e))))) (q (q (q (q (w 0x20cc10e8b2b03a2 0x8438c84890ba6 0x1c2438f801d10be 0x3438687130e06) (w 0x414168801f097e 0x740828b8d003a 0x1a044808878803f 0x1c441dd88d48043)) (q (w 0x18ec17a809f0462 0x3a014c11f08b2 0x34c142825104c2 0x222c44780210052) (w 0x1c5c371800d0e1a 0x7408286c3051e 0x11aa007c7050952 0x17ec38883350256))) (q (q (w 0x3c38c81d11246 0x1c34003870500c6 0x198c38486e3001a 0x21e2007c7170912) (w 0x940d0842501ca 0x1114185828500da 0xc40d5811104a2 0xa3c371800f01d2)) (q (w 0x7c00e81050d86 0x3ec00c8284801f 0x2d1c3d08681006a 0x2406f80c70886) (w 0xa3c371800f000a 0x7c00e81050d86 0x145428e8b2a801f 0x7240e8849b0e32)))) (q (q (q (w 0xbd4384820d0992 0x6608f800d0e1a 0x3f2005c00b080d 0x10ac1dd85a90072) (w 0xa1406986970462 0x86244865905ea 0x2e371800b0d85 0x2c38c82f90bad)) (q (w 0x640c880210456 0x1964007892f066a 0x12242e988330c5e 0x1b8c3848717051e) (w 0x41408f870d0d86 0x2e006801f003a 0x2a2c142849b13f5 0x7242968874801f))) (q (q (w 0xf140078191041a 0x110c07d80eb0e22 0x1224419828f000e 0x3408f84570cf2) (w 0x2c00e810511e2 0x1b8c361801f0e36 0xe840d640198d4a 0xa0c269821d09ae)) (q (w 0xc5438687050032 0x2c00e810511e2 0x1b0c352801f0e36 0x1c4200cc007001a) (w 0x3c05f83c5082e 0x1b8c003800d050a 0x41406f811f051e 0x1fda007c6c3003a)))))))) (q (q (q (q (q (q (w 0x28429881fb0726 0x8340e486ff15f6 0x3ec036800f0322 0x31c0478443021a) (w 0x1b8c00c800901be 0x19e42448833051e 0x414478800d08ae 0x7c38d800b003a)) (q (w 0x942004c6c30d4a 0x3a401882850356 0x740828005034e 0x74404c84d4800b) (w 0xc5400487190946 0x122441988f1000a 0x1b8c352800b000e 0xa3c38d800d0e12))) (q (q (w 0x7c00e81050d86 0x41436186e3007e 0x7c38d800b003a 0x18f2002c01b0d4a) (w 0x83c20982d50092 0x177c00081cf00ee 0x20f448a80ad01b2 0x11642b586970c76)) (q (w 0x10c4008811f003a 0x74383871f02b6 0x3438687030e12 0x1f0a000c717023e) (w 0xb5c26b84a3042a 0x14006868f00d2 0x1c7c2188b050c2e 0x7441ae8a8a8013)))) (q (q (q (w 0x1c00687190946 0x1c004811e8017 0x2c0d384ce8013 0x1a3c03484d70946) (w 0x1c24002800905aa 0x47c218801d0e0e 0x8642ff40098e3e 0x5e412c80af042e)) (q (w 0x1832005c5d7128e 0xadc16a819f035e 0x1154347800b0572 0x13c0e8856b107a) (w 0x1c7c00e84310012 0x47c38987030e12 0xa32000c001097e 0x1b8c352800980de))) (q (q (w 0x600d8001000a 0xafc00040058532 0x3609680008017 0x2007c1250001) (w 0xb1400040198566 0x7616680008037 0x200fc2cf0001 0x25bc0004021855a)) (q (w 0xa600282ba804b 0x2016c0050235 0x21dc000402f90b2 0xe60ec8000806f) (w 0x201fc93b0001 0x1402c4001934e 0x1600280808083 0x1c5a022c00d0dc5))))) (q (q (q (q (w 0x185c41985d10026 0x414582848908ae 0x185c08c871a8027 0x17442448833160a) (w 0x11e082871708ae 0xac410d80f90f35 0xf145ca8047004e 0x3840cd855b0e22)) (q (w 0x1b8c36187170036 0x1c6c082811f000e 0x382013cb170cee 0x1c37186c30036) (w 0x149c01086d6808f 0xea010c4a91126 0x186c2fc81b1039a 0xe414680208077))) (q (q (w 0x74c00b40218952 0x219c0cb827901aa 0x122432c87130e06 0xac417d84570ba2) (w 0xeb435240178336 0x219c01d8075072e 0xc7438682f1002e 0x215c5b1848f0562)) (q (w 0x19642e880210e32 0x1c5c0cd848908ae 0x47c08287030e26 0x183200bc0270a7a) (w 0xdc0f140218336 0x228c000801904de 0x62400580931282 0x4c38d4001802e)))) (q (q (q (w 0x1c7a013c5010002 0x66c38d80131256 0x196400587170d32 0x41400080270912) (w 0x1140234001802e 0x3404d83b08017 0xf6401180a48027 0x14c16180fb004a)) (q (w 0x5e36186e30d4a 0x3400380330165 0x128c28780188047 0xe443828a65001e) (w 0x8ac02884090bde 0x1a9400d84531176 0xbc408286c30dc6 0x3e08f83c50462))) (q (q (w 0x2b12001c0830005 0x28c21b81fd10d2 0xc6c11c80568033 0x15842b3814b0fb6) (w 0x134c24d82f1062a 0x18c41e281a9132e 0x115c33c84590c76 0x236c0318112804b)) (q (w 0x1c00c8afb0146 0x15842bc82ee804f 0xf1400380c30936 0x47c22b86790e22) (w 0xa4c01a80268067 0x1c01281850306 0x1b8c35287130e06 0xcc03a87110d86)))))) (q (q (q (q (q (w 0x15ac41e801500f2 0x2cac28e84590c62 0x6b426b8b050cda 0x217c005821d023e) (w 0x9638d81050e1a 0x64185802b00a9 0x27428281fd00da 0xcc01280310146)) (q (w 0x147436186e30d4a 0x1d4582866d1656 0x18c42b5883d002a 0x2c0d684d708b2) (w 0x1c3438d821d10be 0x89409a833e802b 0x10c42f0887d01aa 0x5438f818d0196))) (q (q (w 0x116458286310d06 0x4140058711078a 0x1c4c381811f000e 0x7442f870d0e36) (w 0x1c44202804a802b 0x47c0038115001a 0x9600e80008033 0xd0c251899f002d)) (q (w 0x1b8c35280130046 0xebc185810a8027 0xbc38280c709ea 0x22ec20483290bde) (w 0x1a9400d800f01a6 0x4c38886c30dc6 0xb41a08244801f 0x35406b8493040a)))) (q (q (q (w 0x299417884190f2e 0x3c25187190006 0x18ec3528703020a 0x1c441e284590c82) (w 0xe00e811f0026 0x18a42a383a305c1 0x1c44014820703de 0x138426f825b0016)) (q (w 0x166c21a859910fa 0x18ec10e87130e06 0x19b42b5861908b2 0x10c41be8b050d06) (w 0x54001811f0e3e 0x92001c71b097e 0x2e00186e30032 0x40c24980d51425))) (q (q (w 0x10c38880110a9e 0x8408a800d005e 0x1c0c08280010c36 0x190431d821d0dc6) (w 0x1c5c08f871b08b2 0x74005837d0006 0xe049803e8003 0x1c7c21885990af2)) (q (w 0x400486e28017 0x2c14341800b0d4a 0x7c08f86e30002 0x2601e808d0003) (w 0x2e29380930b71 0x84440580430205 0x35c06a82f5107a 0x166c30284c70d16))))) (q (q (q (w 0x874218819b09b2 0x1c6c381856d0e2e 0x6c004871f0016 0x47c08280010dc6) (w 0x11f43ee4009803a 0x129c3a4400b8036 0x2c00d857b000a 0x1b8c003803d0002)) (q (w 0x96c02040018012 0x1c0c38d843509c2 0x15e458286170e26 0x10c4004868f08aa) (w 0xc08f80010e3e 0x10c437184550af2 0x7c08f80010e3e 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h23 h28 h32 h48 h55 h59 h61 h95 h96 h97 h112 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u32 (R u16 Z787 16) 32) 48)
  have u14 := (R u48 (R u32 (R u16 Z793 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z796 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z797 16) 32) 48)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1119 82),(R u98 Z2157 98),Z3559⟩,⟨Z331,(R u95 Z1379 95),(R u126 Z2375 126),Z3854⟩,⟨Z593,Z1777,Z2700,(R Z3959 u14 14)⟩,⟨(R u82 Z903 82),Z1962,(R Z2991 u62 62),Z4093⟩⟩,⟨⟨(R u65 Z118 65),Z1227,(R (R Z2217 u111 111) u123 123),Z3635⟩,⟨(R Z403 u80 80),Z1464,Z2512,(R (R Z3895 u8 8) u12 12)⟩,⟨Z646,(R u98 Z1827 98),Z2757,Z3984⟩,⟨Z951,(R u48 Z2019 48),Z3113,Z4118⟩⟩,⟨⟨(R u1 Z205 1),Z1265,Z2259,Z3739⟩,⟨(R u65 Z450 65),Z1534,Z2597,(R (R Z3918 u12 12) u14 14)⟩,⟨Z702,Z1872,Z2872,Z4010⟩,⟨(R u82 Z1010 82),Z2070,Z3318,Z4146⟩⟩,⟨⟨Z247,(R u82 Z1322 82),Z2320,Z3803⟩,⟨Z542,(R u34 (R Z1729 u2 2) 34),Z2665,(R Z3938 u12 12)⟩,⟨(R u95 Z764 95),Z1905,(R (R Z2933 u59 59) u61 61),Z4051⟩,⟨(R Z1071 u87 87),Z2106,Z3428,(R Z1071 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u23 Z1130 23),(R u98 Z2163 98),Z3578⟩,⟨Z344,Z1424,(R u63 (R u48 Z2390 48) 63),Z3862⟩,⟨(R Z612 u80 80),Z1781,(R (R Z2726 u55 55) u61 61),(R Z3965 u15 15)⟩,⟨(R u82 Z910 82),(R Z1984 u55 55),(R u126 Z2997 126),Z4103⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1233 u87 87) u96 96),(R (R Z2222 u111 111) u123 123),Z3644⟩,⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),(R Z2538 u97 97),(R Z3901 u8 8)⟩,⟨Z652,(R u98 Z1837 98),Z2782,Z3994⟩,⟨(R Z964 u87 87),Z2043,(R (R Z3122 u123 123) u128 128),Z4122⟩⟩,⟨⟨(R u1 Z212 1),Z1277,(R Z2271 u112 112),Z3762⟩,⟨Z489,(R u126 Z1546 126),(R (R Z2620 u55 55) u59 59),(R Z3923 u12 12)⟩,⟨Z706,Z1886,(R (R Z2884 u55 55) u64 64),Z4014⟩,⟨Z1023,Z2080,Z3324,Z4150⟩⟩,⟨⟨Z282,(R u82 Z1329 82),(R Z2327 u125 125),Z3817⟩,⟨Z546,(R u98 Z1739 98),Z2679,(R Z3944 u14 14)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z2946,Z4057⟩,⟨(R u18 Z1081 18),(R Z2114 u97 97),Z3493,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2185,Z3596⟩,⟨Z380,Z1436,(R u48 (R u16 Z2444 16) 48),Z3875⟩,⟨(R Z616 u80 80),Z1791,(R (R Z2747 u119 119) u125 125),(R Z3971 u15 15)⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),Z3015,Z4108⟩⟩,⟨⟨Z172,Z1242,(R u48 Z2229 48),Z3686⟩,⟨(R u1 Z424 1),(R u95 Z1484 95),(R u34 (R u18 Z2557 18) 34),(R Z3908 u8 8)⟩,⟨Z659,(R u98 Z1841 98),Z2789,Z4002⟩,⟨(R u18 Z983 18),Z2056,(R u126 Z3223 126),Z4128⟩⟩,⟨⟨(R u65 Z227 65),Z1286,Z2294,Z3774⟩,⟨(R Z510 u66 66),(R u127 (R u95 Z1598 95) 127),(R Z2644 u123 123),(R Z3929 u12 12)⟩,⟨Z717,Z1893,(R (R Z2906 u119 119) u128 128),Z4039⟩,⟨(R u23 Z1038 23),Z2091,Z3333,Z4158⟩⟩,⟨⟨Z293,Z1341,(R u48 Z2331 48),Z3829⟩,⟨Z554,Z1746,Z2690,(R Z3950 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z4061⟩,⟨Z1100,(R u34 Z2125 34),Z3505,Z1100⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 (R u23 Z1187 23) 32),(R Z2196 u59 59),Z3619⟩,⟨Z395,Z1447,(R (R u48 Z2456 48) u64 64),Z3883⟩,⟨Z638,(R Z1796 u97 97),(R Z2751 u125 125),(R Z3976 u15 15)⟩,⟨(R u23 Z934 23),(R (R Z2010 u111 111) u119 119),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4112⟩⟩,⟨⟨Z186,Z1251,Z2252,Z3719⟩,⟨(R u65 Z443 65),(R u32 Z1502 32),(R u98 (R u82 Z2583 82) 98),(R Z3913 u8 8)⟩,⟨Z667,Z1855,(R u126 Z2799 126),Z4006⟩,⟨(R u82 Z1000 82),(R Z2063 u112 112),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4142⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),(R Z2302 u61 61),Z3789⟩,⟨(R (R Z533 u12 12) u15 15),(R u34 (R u1 Z1663 1) 34),Z2652,(R Z3934 u12 12)⟩,⟨(R Z721 u80 80),(R Z1900 u97 97),(R Z2911 u128 128),Z4045⟩,⟨Z1058,Z2097,Z3382,Z1058⟩⟩,⟨⟨(R u23 Z319 23),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u126 Z2363 126),Z3837⟩,⟨Z559,Z1765,Z2695,(R Z3955 u14 14)⟩,⟨(R u18 Z891 18),(R u98 Z1950 98),Z2965,Z4081⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3540,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1120 82),(R u98 Z2158 98),Z3560⟩,⟨Z333,(R u95 Z1384 95),(R Z2377 u112 112),Z3858⟩,⟨Z594,Z1778,(R (R Z2721 u55 55) u61 61),(R Z3961 u15 15)⟩,⟨(R u82 Z906 82),(R Z1979 u55 55),(R u126 Z2992 126),Z4095⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1229 u87 87) u96 96),(R (R Z2219 u111 111) u123 123),Z3639⟩,⟨(R Z404 u80 80),(R (R Z1469 u31 31) u61 61),Z2513,(R (R Z3896 u8 8) u14 14)⟩,⟨Z648,(R u98 Z1828 98),(R Z2778 u62 62),Z3985⟩,⟨Z952,(R u48 Z2025 48),(R (R Z3118 u123 123) u128 128),Z4119⟩⟩,⟨⟨(R u1 Z206 1),Z1267,Z2265,Z3745⟩,⟨(R u65 Z452 65),(R u126 Z1535 126),(R (R Z2615 u55 55) u59 59),(R (R Z3919 u12 12) u15 15)⟩,⟨Z703,Z1880,(R (R Z2880 u55 55) u64 64),Z4011⟩,⟨(R u82 Z1011 82),Z2074,Z3319,Z4147⟩⟩,⟨⟨Z275,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3806⟩,⟨Z543,(R u98 Z1735 98),Z2670,(R (R Z3940 u14 14) u15 15)⟩,⟨(R u95 Z767 95),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),Z4053⟩,⟨(R Z1072 u87 87),Z2109,Z3445,(R Z1072 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u23 Z1141 23),Z2166,Z3579⟩,⟨(R Z347 u87 87),Z1428,(R u63 Z2394 63),Z3864⟩,⟨(R Z613 u80 80),Z1782,Z2733,(R Z3967 u15 15)⟩,⟨(R u82 Z912 82),Z1985,(R u126 Z2998 126),Z4104⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2223,Z3680⟩,⟨(R u1 Z420 1),(R u95 Z1474 95),(R Z2539 u97 97),(R Z3902 u8 8)⟩,⟨Z653,(R u98 Z1838 98),Z2783,Z3995⟩,⟨(R Z966 u87 87),Z2044,(R Z3123 u128 128),Z4125⟩⟩,⟨⟨(R u65 Z221 65),Z1280,(R Z2275 u112 112),Z3763⟩,⟨Z497,(R Z1547 u96 96),Z2623,(R Z3924 u12 12)⟩,⟨Z707,Z1887,Z2897,Z4034⟩,⟨(R u23 Z1025 23),Z2083,Z3325,Z4153⟩⟩,⟨⟨Z287,(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨Z547,(R u98 Z1740 98),Z2680,(R Z3945 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z2947,Z4058⟩,⟨(R u18 Z1087 18),(R Z2115 u97 97),Z3495,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2191 u59 59),Z3602⟩,⟨Z382,Z1440,(R u48 (R u16 Z2448 16) 48),Z3880⟩,⟨(R Z617 u80 80),Z1792,(R (R Z2748 u119 119) u125 125),(R Z3973 u15 15)⟩,⟨(R u23 Z922 23),(R Z2006 u111 111),Z3071,Z4109⟩⟩,⟨⟨Z175,Z1245,Z2231,Z3697⟩,⟨(R u65 Z437 65),(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),(R Z3910 u8 8)⟩,⟨Z660,Z1850,(R u126 Z2793 126),Z4003⟩,⟨(R u82 Z997 82),(R Z2058 u112 112),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4129⟩⟩,⟨⟨(R u65 Z231 65),Z1287,(R Z2297 u61 61),Z3784⟩,⟨Z512,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2645 u119 119) u123 123),(R Z3930 u12 12)⟩,⟨(R Z718 u80 80),Z1894,(R (R Z2907 u119 119) u128 128),Z4040⟩,⟨(R u23 Z1039 23),Z2093,Z3335,Z4160⟩⟩,⟨⟨(R Z298 u66 66),Z1355,(R (R Z2354 u14 14) u62 62),Z3830⟩,⟨Z556,Z1751,Z2691,(R Z3951 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125),Z4062⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),Z3524,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u23 Z1189 23),Z2198,Z3620⟩,⟨(R Z400 u80 80),Z1452,Z2488,Z3884⟩,⟨(R (R Z639 u14 14) u15 15),Z1799,(R (R Z2752 u119 119) u125 125),(R Z3977 u15 15)⟩,⟨(R u23 Z935 23),Z2011,(R (R (R Z3096 u28 28) u59 59) u64 64),Z4114⟩⟩,⟨⟨(R Z190 u66 66),Z1259,Z2253,Z3722⟩,⟨(R u65 Z446 65),(R (R Z1525 u14 14) u62 62),(R u98 (R u82 Z2586 82) 98),(R Z3914 u8 8)⟩,⟨Z668,Z1860,Z2802,Z4007⟩,⟨(R u82 Z1007 82),Z2064,(R (R u126 Z3229 126) u128 128),Z4143⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),Z2307,Z3794⟩,⟨(R (R Z534 u12 12) u15 15),(R u34 (R u1 Z1666 1) 34),Z2654,(R Z3935 u12 12)⟩,⟨Z722,(R Z1901 u97 97),Z2912,Z4046⟩,⟨Z1059,Z2100,Z3384,Z1059⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R (R Z1367 u31 31) u59 59),Z2364,Z3847⟩,⟨Z560,Z1766,Z2696,(R Z3956 u14 14)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1955,Z2968,Z4083⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3542,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1121 82),(R u98 Z2160 98),Z3572⟩,⟨Z335,(R Z1391 u123 123),(R u63 (R u48 Z2385 48) 63),Z3860⟩,⟨Z595,Z1779,(R (R Z2722 u55 55) u61 61),(R Z3962 u15 15)⟩,⟨(R u82 Z907 82),(R Z1982 u55 55),Z2994,Z4097⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1230 u87 87) u96 96),(R Z2220 u123 123),Z3641⟩,⟨(R Z405 u80 80),(R (R Z1470 u31 31) u61 61),Z2525,(R (R Z3897 u8 8) u15 15)⟩,⟨Z650,(R u98 Z1829 98),(R Z2779 u62 62),Z3986⟩,⟨Z953,Z2040,(R (R Z3119 u123 123) u128 128),Z4120⟩⟩,⟨⟨(R u1 Z207 1),Z1268,Z2269,Z3756⟩,⟨Z455,(R u126 Z1536 126),(R (R Z2616 u55 55) u59 59),(R Z3920 u12 12)⟩,⟨Z704,Z1881,(R (R Z2881 u55 55) u64 64),Z4012⟩,⟨(R u82 Z1012 82),Z2076,Z3321,Z4148⟩⟩,⟨⟨Z276,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3810⟩,⟨Z544,(R u98 Z1736 98),Z2673,(R Z3941 u14 14)⟩,⟨(R (R Z772 u80 80) u111 111),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z4054⟩,⟨(R Z1075 u87 87),(R Z2111 u97 97),Z3488,(R Z1075 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u23 Z1151 23) u31 31) u55 55),Z2170,Z3589⟩,⟨(R Z349 u87 87),Z1429,(R u63 Z2396 63),Z3866⟩,⟨(R Z614 u80 80),Z1789,Z2736,(R Z3969 u15 15)⟩,⟨(R u82 Z914 82),Z1988,(R u126 Z3003 126),Z4106⟩⟩,⟨⟨(R u65 Z130 65),Z1236,(R u48 Z2224 48),Z3682⟩,⟨(R u1 Z421 1),(R u95 Z1475 95),Z2541,(R Z3906 u8 8)⟩,⟨Z654,(R u98 Z1839 98),(R u126 Z2787 126),Z3996⟩,⟨Z970,Z2047,(R u126 Z3220 126),Z4126⟩⟩,⟨⟨(R u65 Z225 65),Z1282,Z2276,Z3765⟩,⟨Z498,(R u127 (R u95 Z1592 95) 127),(R (R Z2641 u119 119) u123 123),(R Z3926 u12 12)⟩,⟨Z715,Z1888,Z2898,Z4036⟩,⟨(R u23 Z1027 23),Z2086,Z3327,Z4154⟩⟩,⟨⟨Z288,(R u82 Z1332 82),Z2329,Z3826⟩,⟨Z548,(R u98 Z1742 98),Z2681,(R Z3947 u14 14)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z2948,Z4059⟩,⟨(R u18 Z1089 18),(R Z2116 u97 97),Z3496,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,(R Z2193 u59 59),Z3613⟩,⟨Z383,(R Z1441 u96 96),(R u48 (R u16 Z2450 16) 48),Z3881⟩,⟨Z618,(R Z1794 u97 97),(R Z2749 u119 119),(R Z3974 u15 15)⟩,⟨(R u23 Z924 23),(R (R Z2008 u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4110⟩⟩,⟨⟨Z184,Z1247,(R u48 Z2235 48),Z3704⟩,⟨(R u65 Z440 65),Z1500,(R u34 (R u18 Z2561 18) 34),(R Z3911 u8 8)⟩,⟨Z663,Z1852,(R u126 Z2794 126),Z4004⟩,⟨(R u82 Z998 82),(R Z2061 u112 112),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4131⟩⟩,⟨⟨(R u65 Z232 65),Z1288,(R Z2299 u61 61),Z3786⟩,⟨Z528,(R u32 (R u16 Z1620 16) 32),(R (R Z2646 u119 119) u123 123),(R Z3932 u12 12)⟩,⟨(R Z719 u80 80),Z1898,(R (R Z2909 u119 119) u128 128),Z4043⟩,⟨Z1048,Z2094,Z3339,Z4162⟩⟩,⟨⟨Z300,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u126 Z2361 126),Z3832⟩,⟨Z557,Z1763,Z2692,(R Z3953 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125),Z4063⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3531,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 (R u23 Z1191 23) 32),Z2200,Z3632⟩,⟨(R Z401 u80 80),Z1453,Z2499,Z3885⟩,⟨(R (R Z640 u14 14) u15 15),(R u34 Z1802 34),Z2753,(R Z3978 u15 15)⟩,⟨(R u23 Z936 23),(R u48 Z2013 48),Z3111,Z4116⟩⟩,⟨⟨(R Z191 u66 66),Z1260,Z2257,Z3733⟩,⟨(R u65 Z447 65),Z1532,(R u98 (R u82 Z2587 82) 98),(R Z3915 u8 8)⟩,⟨Z669,Z1866,Z2859,Z4008⟩,⟨(R u82 Z1008 82),Z2065,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4144⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),Z2309,Z3800⟩,⟨Z539,(R u34 (R u1 Z1668 1) 34),Z2656,(R Z3936 u12 12)⟩,⟨(R Z723 u80 80),(R Z1903 u97 97),Z2922,Z4047⟩,⟨Z1069,Z2102,Z3422,Z1069⟩⟩,⟨⟨Z328,(R u95 Z1368 95),(R u126 Z2365 126),Z3848⟩,⟨Z562,Z1769,Z2697,(R Z3957 u14 14)⟩,⟨(R u82 Z901 82),Z1958,Z2969,Z4088⟩,⟨(R u82 Z1114 82),(R u98 Z2152 98),Z3543,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1126,(R u98 Z2161 98),Z3575⟩,⟨Z341,Z1423,(R u63 (R u48 Z2388 48) 63),Z3861⟩,⟨Z606,Z1780,(R (R Z2724 u55 55) u61 61),(R Z3964 u15 15)⟩,⟨(R u82 Z909 82),(R Z1983 u55 55),Z2995,Z4099⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1232 u87 87) u96 96),(R (R Z2221 u111 111) u123 123),Z3642⟩,⟨Z406,(R (R Z1471 u31 31) u61 61),(R Z2537 u97 97),(R Z3899 u8 8)⟩,⟨Z651,(R u98 Z1836 98),(R u126 Z2781 126),Z3993⟩,⟨Z963,Z2041,(R (R Z3120 u123 123) u128 128),Z4121⟩⟩,⟨⟨(R u1 Z211 1),Z1271,(R Z2270 u112 112),Z3758⟩,⟨Z486,(R u126 Z1545 126),(R (R Z2619 u55 55) u59 59),(R Z3921 u12 12)⟩,⟨Z705,Z1882,(R (R Z2883 u55 55) u64 64),Z4013⟩,⟨Z1021,Z2077,Z3323,Z4149⟩⟩,⟨⟨Z277,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3813⟩,⟨Z545,(R u98 Z1737 98),Z2678,(R Z3942 u14 14)⟩,⟨Z830,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z4055⟩,⟨Z1076,(R Z2112 u97 97),Z3489,Z1076⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u23 Z1153 23) u31 31) u55 55),Z2174,Z3591⟩,⟨(R Z352 u87 87),Z1430,(R u63 Z2399 63),Z3868⟩,⟨Z615,Z1790,Z2745,(R Z3970 u15 15)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1997,(R u126 Z3004 126),Z4107⟩⟩,⟨⟨Z139,Z1239,(R u48 Z2228 48),Z3684⟩,⟨(R u1 Z423 1),Z1478,(R u34 (R u18 Z2551 18) 34),(R Z3907 u8 8)⟩,⟨Z657,(R u98 Z1840 98),(R u126 Z2788 126),Z3998⟩,⟨(R u18 Z974 18),Z2053,(R u126 Z3222 126),Z4127⟩⟩,⟨⟨(R u65 Z226 65),Z1285,Z2281,Z3771⟩,⟨(R Z509 u66 66),(R u127 (R u95 Z1595 95) 127),(R (R Z2642 u119 119) u123 123),(R Z3928 u12 12)⟩,⟨Z716,Z1892,Z2901,Z4038⟩,⟨(R u23 Z1037 23),Z2089,Z3328,Z4156⟩⟩,⟨⟨Z289,(R u82 Z1334 82),(R u48 Z2330 48),Z3828⟩,⟨Z551,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2682,(R Z3949 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),Z2958,Z4060⟩,⟨(R u18 Z1094 18),Z2117,Z3498,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 (R u23 Z1184 23) 32),(R Z2195 u59 59),Z3614⟩,⟨Z386,(R Z1442 u96 96),(R u48 (R u16 Z2453 16) 48),Z3882⟩,⟨Z637,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),(R Z3975 u15 15)⟩,⟨Z926,(R (R Z2009 u111 111) u119 119),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4111⟩⟩,⟨⟨Z185,Z1248,(R u48 Z2240 48),Z3718⟩,⟨(R u65 Z441 65),(R u32 Z1501 32),(R u98 (R u82 Z2577 82) 98),(R Z3912 u8 8)⟩,⟨Z664,Z1854,Z2795,Z4005⟩,⟨(R u82 Z999 82),(R Z2062 u112 112),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4141⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R Z2300 u61 61),Z3787⟩,⟨Z532,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2647,(R Z3933 u12 12)⟩,⟨(R Z720 u80 80),(R Z1899 u97 97),(R (R Z2910 u119 119) u128 128),Z4044⟩,⟨Z1057,Z2096,Z3341,Z4163⟩⟩,⟨⟨(R u23 Z316 23),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2362,Z3835⟩,⟨Z558,Z1764,Z2693,(R Z3954 u14 14)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125),Z4079⟩,⟨(R u82 Z1108 82),(R u98 Z2145 98),Z3536,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1224,Z2211,Z3633⟩,⟨Z402,Z1455,Z2511,Z3886⟩,⟨Z645,(R u98 Z1826 98),Z2756,(R Z3979 u15 15)⟩,⟨Z941,(R u48 Z2016 48),Z3112,Z4117⟩⟩,⟨⟨Z194,Z1264,Z2258,Z3735⟩,⟨(R u65 Z449 65),(R u126 Z1533 126),Z2594,(R Z3916 u8 8)⟩,⟨Z670,Z1867,Z2871,Z4009⟩,⟨(R u82 Z1009 82),Z2067,Z3317,Z4145⟩⟩,⟨⟨Z244,(R u82 Z1319 82),Z2311,Z3801⟩,⟨Z541,(R u34 (R u1 Z1669 1) 34),Z2664,(R Z3937 u12 12)⟩,⟨(R u95 Z762 95),(R Z1904 u97 97),Z2932,Z4048⟩,⟨(R Z1070 u87 87),Z2103,Z3427,(R Z1070 u87 87)⟩⟩,⟨⟨Z330,Z1369,(R u126 Z2374 126),Z3849⟩,⟨Z564,Z1770,Z2699,(R Z3958 u14 14)⟩,⟨(R u82 Z902 82),Z1959,(R Z2990 u62 62),Z4091⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3553,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
